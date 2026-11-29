import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1885_aux

private lemma add_mod_sub_cancel {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) :
    (b + (a + n - b) % n) % n = a := by
  by_cases hle : b ≤ a
  · have h1 : (a + n - b) % n = a - b := by
      have he : a + n - b = (a - b) + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : b + (a - b) = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]
  · have h1 : (a + n - b) % n = a + n - b := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : b + (a + n - b) = a + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma sub_mod_add_cancel {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) :
    ((b + a) % n + n - b) % n = a := by
  by_cases hlt : b + a < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : b + a + n - b = a + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (b + a) % n = b + a - n := by
      have he : b + a = (b + a - n) + n := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : b + a - n + n - b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private lemma image_sdiff_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Finset α) :
    (s \ t).image f = s.image f \ t.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, fun ⟨b, hbt, hba⟩ => hat (hf hba ▸ hbt)⟩
  · rintro ⟨⟨a, has, rfl⟩, hnot⟩
    exact ⟨a, ⟨has, fun hat => hnot ⟨a, hat, rfl⟩⟩, rfl⟩

private lemma image_inter_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Finset α) :
    (s ∩ t).image f = s.image f ∩ t.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    exact ⟨⟨a, has, rfl⟩, ⟨a, hat, rfl⟩⟩
  · rintro ⟨⟨a, has, rfl⟩, ⟨b, hbt, hba⟩⟩
    exact ⟨a, ⟨has, hf hba ▸ hbt⟩, rfl⟩

private lemma prop_ne_of_tf {P Q : Prop} (h1 : P) (h2 : ¬ Q) : P ≠ Q :=
  fun h => h2 (h ▸ h1)

private lemma prop_ne_of_ft {P Q : Prop} (h1 : ¬ P) (h2 : Q) : P ≠ Q :=
  fun h => h1 (h.symm ▸ h2)

private def cycNext {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

private def cycPrev {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma cycNext_cycPrev {n : Nat} (hn : 0 < n) (x : Fin n) :
    cycNext hn (cycPrev hn x) = x := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · rw [h0, zero_add]
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (x.val + n - 1) % n = x.val - 1 := by
      have he : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : x.val - 1 + 1 = x.val := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

private lemma cycPrev_cycNext {n : Nat} (hn : 0 < n) (x : Fin n) :
    cycPrev hn (cycNext hn x) = x := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hx := x.isLt
  by_cases hlast : x.val + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x.val + 1 + n - 1 = x.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma cycNext_injective {n : Nat} (hn : 0 < n) : Function.Injective (cycNext hn) := by
  intro a b hab
  have := congrArg (cycPrev hn) hab
  rwa [cycPrev_cycNext, cycPrev_cycNext] at this

private def shiftG {n : Nat} (U : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => ∃ y ∈ U, x.val = (y.val + 1) % n

private lemma mem_shiftG_iff {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) (x : Fin n) :
    x ∈ shiftG U ↔ cycPrev hn x ∈ U := by
  simp only [shiftG, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hnx : cycNext hn y = x := Fin.ext hxy.symm
    have hyx : y = cycPrev hn x := by rw [← hnx, cycPrev_cycNext]
    rwa [← hyx]
  · intro hx
    refine ⟨cycPrev hn x, hx, ?_⟩
    exact (congrArg Fin.val (cycNext_cycPrev hn x)).symm

private lemma shiftG_eq_image {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) :
    shiftG U = U.image (cycNext hn) := by
  ext x
  rw [mem_shiftG_iff hn, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨cycPrev hn x, hx, cycNext_cycPrev hn x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [cycPrev_cycNext]

private lemma shiftG_card {n : Nat} (hn : 0 < n) (U : Finset (Fin n)) :
    (shiftG U).card = U.card := by
  rw [shiftG_eq_image hn, Finset.card_image_of_injective _ (cycNext_injective hn)]

private lemma card_sdiff_shiftG_eq {n : Nat} (hn : 0 < n) (A : Finset (Fin n)) :
    (shiftG A \ A).card = (A \ shiftG A).card := by
  have h1 : (A \ shiftG A).card + (A ∩ shiftG A).card = A.card := by
    rw [Finset.card_sdiff_add_card_inter]
  have h2 : (shiftG A \ A).card + (shiftG A ∩ A).card = (shiftG A).card := by
    rw [Finset.card_sdiff_add_card_inter]
  rw [Finset.inter_comm, shiftG_card hn] at h2
  omega

private def bdry {n : Nat} (hn : 0 < n) (A : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => (x ∈ A) ≠ (cycNext hn x ∈ A)

private lemma bdry_card {n : Nat} (hn : 0 < n) (A : Finset (Fin n)) :
    (bdry hn A).card = 2 * (A \ shiftG A).card := by
  let S1 : Finset (Fin n) := Finset.univ.filter fun x => x ∈ A ∧ cycNext hn x ∉ A
  let S2 : Finset (Fin n) := Finset.univ.filter fun x => x ∉ A ∧ cycNext hn x ∈ A
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hunion : bdry hn A = S1 ∪ S2 := by
    ext x
    simp only [bdry, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : x ∈ A <;> by_cases h2 : cycNext hn x ∈ A <;> simp [h1, h2]
  have h1 : S1.image (cycNext hn) = shiftG A \ A := by
    ext y
    rw [Finset.mem_image, Finset.mem_sdiff, mem_shiftG_iff hn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxa, hnx⟩
      rw [cycPrev_cycNext]
      exact ⟨hxa, hnx⟩
    · rintro ⟨hp, hy⟩
      refine ⟨cycPrev hn y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ?_⟩, cycNext_cycPrev hn y⟩
      rwa [cycNext_cycPrev]
  have h2 : S2.image (cycNext hn) = A \ shiftG A := by
    ext y
    rw [Finset.mem_image, Finset.mem_sdiff, mem_shiftG_iff hn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxa, hnx⟩
      rw [cycPrev_cycNext]
      exact ⟨hnx, hxa⟩
    · rintro ⟨hy, hp⟩
      refine ⟨cycPrev hn y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ?_⟩, cycNext_cycPrev hn y⟩
      rwa [cycNext_cycPrev]
  have hc1 : S1.card = (shiftG A \ A).card := by
    rw [← h1, Finset.card_image_of_injective _ (cycNext_injective hn)]
  have hc2 : S2.card = (A \ shiftG A).card := by
    rw [← h2, Finset.card_image_of_injective _ (cycNext_injective hn)]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2, card_sdiff_shiftG_eq hn]
  omega

private lemma parity_cut_iff_bdry {n : Nat} (hn : 0 < n) (U A : Finset (Fin n)) :
    ((U ∩ A).card % 2 ≠ (shiftG U ∩ A).card % 2) ↔ (U ∩ bdry hn A).card % 2 = 1 := by
  have hshift_eq : (shiftG U ∩ A).card = (U.filter fun x => cycNext hn x ∈ A).card := by
    have him : (U.filter fun x => cycNext hn x ∈ A).image (cycNext hn) = shiftG U ∩ A := by
      ext y
      rw [Finset.mem_image, Finset.mem_inter, mem_shiftG_iff hn]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxu, hxa⟩
        rw [cycPrev_cycNext]
        exact ⟨hxu, hxa⟩
      · rintro ⟨hpu, hya⟩
        refine ⟨cycPrev hn y, Finset.mem_filter.mpr ⟨hpu, ?_⟩, cycNext_cycPrev hn y⟩
        rwa [cycNext_cycPrev]
    rw [← him, Finset.card_image_of_injective _ (cycNext_injective hn)]
  let TT := U.filter fun x => x ∈ A ∧ cycNext hn x ∈ A
  let TF := U.filter fun x => x ∈ A ∧ cycNext hn x ∉ A
  let FT := U.filter fun x => x ∉ A ∧ cycNext hn x ∈ A
  have hd1 : Disjoint TT TF := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hd2 : Disjoint TT FT := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd3 : Disjoint TF FT := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hu1 : U ∩ A = TT ∪ TF := by
    ext x; simp only [TT, TF, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ A <;> by_cases h3 : cycNext hn x ∈ A <;> simp [h1, h2, h3]
  have hu2 : (U.filter fun x => cycNext hn x ∈ A) = TT ∪ FT := by
    ext x; simp only [TT, FT, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ A <;> by_cases h3 : cycNext hn x ∈ A <;> simp [h1, h2, h3]
  have hu3 : U ∩ bdry hn A = TF ∪ FT := by
    ext x; simp only [TF, FT, bdry, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ A <;> by_cases h3 : cycNext hn x ∈ A <;> simp [h1, h2, h3]
  rw [hshift_eq, hu1, hu2, hu3, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
  omega

private lemma parity_cut_singleton {n : Nat} (hn : 0 < n) (x : Fin n) (A : Finset (Fin n)) :
    (({x} ∩ A).card % 2 ≠ (shiftG {x} ∩ A).card % 2) ↔ x ∈ bdry hn A := by
  rw [parity_cut_iff_bdry hn]
  by_cases hx : x ∈ bdry hn A
  · simp [hx]
  · simp [hx]

private lemma parity_cut_compl {n : Nat} (hn : 0 < n) (U A : Finset (Fin n)) :
    ((U ∩ A).card % 2 ≠ (shiftG U ∩ A).card % 2) ↔
    (((Finset.univ \ U) ∩ A).card % 2 ≠ (shiftG (Finset.univ \ U) ∩ A).card % 2) := by
  rw [parity_cut_iff_bdry hn, parity_cut_iff_bdry hn]
  have hdisj : Disjoint (U ∩ bdry hn A) ((Finset.univ \ U) ∩ bdry hn A) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hunion : (U ∩ bdry hn A) ∪ ((Finset.univ \ U) ∩ bdry hn A) = bdry hn A := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have htot : (U ∩ bdry hn A).card + ((Finset.univ \ U) ∩ bdry hn A).card = 2 * (A \ shiftG A).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, bdry_card hn]
  omega

private lemma parity_cut_arc_two {n : Nat} (hn : 0 < n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ U ≠ Finset.univ ∧
      ∀ A : Finset (Fin n),
        ((U ∩ A).card % 2 ≠ (shiftG U ∩ A).card % 2) ↔ ((x ∈ A) ≠ (y ∈ A)) := by
  let d : Nat := (y.val + n - x.val) % n
  have hd_pos : 0 < d := by
    dsimp [d]
    have hx := x.isLt; have hy := y.isLt
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    by_cases hlt : x.val < y.val
    · have h1 : y.val + n - x.val = (y.val - x.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd_lt : d < n := Nat.mod_lt _ hn
  let U : Finset (Fin n) := Finset.univ.filter fun z : Fin n => (z.val + n - x.val) % n < d
  have hxU : x ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have hx := x.isLt
    have h1 : x.val + n - x.val = n := by omega
    rw [h1, Nat.mod_self]
    exact hd_pos
  have hyU : y ∉ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact le_rfl
  have hne : U.Nonempty := ⟨x, hxU⟩
  have hnu : U ≠ Finset.univ := fun h => hyU (h ▸ Finset.mem_univ y)
  have hdist_prev : ∀ z : Fin n,
      ((cycPrev hn z).val + n - x.val) % n =
      if (z.val + n - x.val) % n = 0 then n - 1 else (z.val + n - x.val) % n - 1 := by
    intro z
    have hz := z.isLt; have hx := x.isLt
    dsimp [cycPrev]
    have hprev : (z.val + n - 1) % n = if z.val = 0 then n - 1 else z.val - 1 := by
      by_cases hz0 : z.val = 0
      · simp only [hz0, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      · simp only [hz0, ↓reduceIte]
        have he : z.val + n - 1 = (z.val - 1) + n := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev]
    by_cases hz0 : z.val = 0
    · simp only [hz0, ↓reduceIte]
      by_cases hx0 : x.val = 0
      · simp only [hx0, zero_add, Nat.sub_zero, Nat.mod_self, ↓reduceIte]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have h1 : (0 + n - x.val) % n = n - x.val := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have hne0 : n - x.val ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have h2 : n - 1 + n - x.val = (n - x.val - 1) + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hz0, ↓reduceIte]
      by_cases hzx : z.val = x.val
      · rw [hzx]
        have h2 : (x.val + n - x.val) % n = 0 := by
          have : x.val + n - x.val = n := by omega
          rw [this, Nat.mod_self]
        rw [h2]; simp only [↓reduceIte]
        have h3 : x.val - 1 + n - x.val = n - 1 := by omega
        rw [h3, Nat.mod_eq_of_lt (by omega)]
      · by_cases hlt : x.val < z.val
        · have h2 : (z.val + n - x.val) % n = z.val - x.val := by
            have he : z.val + n - x.val = (z.val - x.val) + n := by omega
            rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2]
          have hne0 : z.val - x.val ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          have h3 : z.val - 1 + n - x.val = (z.val - x.val - 1) + n := by omega
          rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have h2 : (z.val + n - x.val) % n = z.val + n - x.val := Nat.mod_eq_of_lt (by omega)
          rw [h2]
          have hne0 : z.val + n - x.val ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          have h3 : z.val - 1 + n - x.val = z.val + n - x.val - 1 := by omega
          rw [h3, Nat.mod_eq_of_lt (by omega)]
  have hsdiff1 : U \ shiftG U = {x} := by
    ext z
    rw [Finset.mem_sdiff, mem_shiftG_iff hn, Finset.mem_singleton]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hdist_prev]
    constructor
    · rintro ⟨hzlt, hnot⟩
      by_cases hz0 : (z.val + n - x.val) % n = 0
      · have hz := z.isLt; have hx := x.isLt
        apply Fin.ext
        by_cases hlt : x.val ≤ z.val
        · have h1 : z.val + n - x.val = (z.val - x.val) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz0
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hz0
          omega
      · simp only [hz0, ↓reduceIte] at hnot
        omega
    · rintro hzx
      rw [hzx]
      have hx := x.isLt
      have h1 : x.val + n - x.val = n := by omega
      rw [h1, Nat.mod_self]
      simp only [↓reduceIte]
      exact ⟨hd_pos, by omega⟩
  have hsdiff2 : shiftG U \ U = {y} := by
    ext z
    rw [Finset.mem_sdiff, mem_shiftG_iff hn, Finset.mem_singleton]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hdist_prev]
    constructor
    · rintro ⟨hplt, hzge⟩
      by_cases hz0 : (z.val + n - x.val) % n = 0
      · simp only [hz0, ↓reduceIte] at hplt; omega
      · simp only [hz0, ↓reduceIte] at hplt
        have hzeq : (z.val + n - x.val) % n = d := by omega
        have hz := z.isLt; have hx := x.isLt; have hy := y.isLt
        apply Fin.ext
        have hmod_inj : ∀ a b : Nat, a < n → b < n → (a + n - x.val) % n = (b + n - x.val) % n → a = b := by
          intro a b ha hb heq
          by_cases hxa : x.val ≤ a <;> by_cases hxb : x.val ≤ b
          · have h1 : a + n - x.val = (a - x.val) + n := by omega
            have h2 : b + n - x.val = (b - x.val) + n := by omega
            rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · have h1 : a + n - x.val = (a - x.val) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · have h2 : b + n - x.val = (b - x.val) + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            omega
        exact hmod_inj z.val y.val hz hy hzeq
    · rintro rfl
      have hne0 : d ≠ 0 := by omega
      change (if d = 0 then n - 1 else d - 1) < d ∧ ¬ d < d
      simp only [hne0, ↓reduceIte]
      omega
  refine ⟨U, hne, hnu, fun A => ?_⟩
  let M := U ∩ shiftG U
  have hU_eq : U = M ∪ {x} := by
    ext z; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    have hzx : z ∈ U \ shiftG U ↔ z = x := by rw [hsdiff1, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hzx
    by_cases h1 : z ∈ U <;> by_cases h2 : z ∈ shiftG U <;> simp_all
  have hSU_eq : shiftG U = M ∪ {y} := by
    ext z; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    have hzy : z ∈ shiftG U \ U ↔ z = y := by rw [hsdiff2, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hzy
    by_cases h1 : z ∈ U <;> by_cases h2 : z ∈ shiftG U <;> simp_all
  have hxM : x ∉ M := fun h => by
    have : x ∈ U \ shiftG U := by rw [hsdiff1]; exact Finset.mem_singleton_self x
    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_inter.mp h).2
  have hyM : y ∉ M := fun h => hyU (Finset.mem_inter.mp h).1
  have h1 : (U ∩ A).card = (M ∩ A).card + (if x ∈ A then 1 else 0) := by
    rw [hU_eq, Finset.union_inter_distrib_right]
    have hd : Disjoint (M ∩ A) ({x} ∩ A) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzx : z = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hz2).1
      exact hxM (hzx ▸ (Finset.mem_inter.mp hz1).1)
    rw [Finset.card_union_of_disjoint hd]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA]
  have h2 : (shiftG U ∩ A).card = (M ∩ A).card + (if y ∈ A then 1 else 0) := by
    rw [hSU_eq, Finset.union_inter_distrib_right]
    have hd : Disjoint (M ∩ A) ({y} ∩ A) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzy : z = y := Finset.mem_singleton.mp (Finset.mem_inter.mp hz2).1
      exact hyM (hzy ▸ (Finset.mem_inter.mp hz1).1)
    rw [Finset.card_union_of_disjoint hd]
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp [hyA]
  rw [h1, h2]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA] <;> omega

private def windowG {u : Nat} (t : Fin (2 * u + 1)) : Finset (Fin (2 * u + 1)) :=
  Finset.univ.filter fun x : Fin (2 * u + 1) =>
    ∃ j : Fin u, x.val = (t.val + 2 * j.val) % (2 * u + 1)

private def worksG (u k : Nat) (H : Finset (Fin (2 * u + 1))) : Prop :=
  let n := 2 * u + 1
  let r := 2 * k + 1
  let h := (r * n + 1) / 2
  ∃ P : Fin h → Finset (Fin n),
    (∀ j, (P j \ shiftG (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter fun j => x ∈ P j).card ≤ k + 1 + (if x ∈ H then 0 else 1)) ∧
    ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter fun j =>
        (U ∩ P j).card % 2 ≠ (shiftG U ∩ P j).card % 2).card

private lemma h_formula (u k : Nat) :
    ((2 * k + 1) * (2 * u + 1) + 1) / 2 = k * (2 * u + 1) + u + 1 := by
  have h1 : (2 * k + 1) * (2 * u + 1) + 1 = 2 * (k * (2 * u + 1) + u + 1) := by ring
  rw [h1, Nat.mul_div_right _ (by omega)]

private lemma works_imp_window_le_one {u k : Nat} (hu : 2 ≤ u) (_hk : 0 < k)
    (H : Finset (Fin (2 * u + 1))) (hw : worksG u k H) :
    ∃ t : Fin (2 * u + 1), (H ∩ windowG t).card ≤ 1 := by
  let n := 2 * u + 1
  let r := 2 * k + 1
  let h := (r * n + 1) / 2
  have hn : 0 < n := by dsimp [n]; omega
  have h2h : 2 * h = r * n + 1 := by
    have hf : h = k * n + u + 1 := h_formula u k
    rw [hf]
    dsimp [n, r]
    ring
  rcases hw with ⟨P, harc, hcap, hcut⟩
  let degG : Fin n → Nat := fun x => (Finset.univ.filter fun j : Fin h => x ∈ bdry hn (P j)).card
  let degP : Fin n → Nat := fun x => (Finset.univ.filter fun j : Fin h => x ∈ P j).card
  have hdegG_ge : ∀ x : Fin n, r ≤ degG x := by
    intro x
    have hnu : ({x} : Finset (Fin n)) ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have h1 := hcut {x} (Finset.singleton_nonempty x) hnu
    have h2 : (Finset.univ.filter fun j : Fin h => ({x} ∩ P j).card % 2 ≠ (shiftG {x} ∩ P j).card % 2) =
        Finset.univ.filter fun j : Fin h => x ∈ bdry hn (P j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact parity_cut_singleton hn x (P j)
    rw [h2] at h1
    exact h1
  have hsum_degG : ∑ x : Fin n, degG x = ∑ j : Fin h, (bdry hn (P j)).card := by
    simp only [degG, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_even : (∑ x : Fin n, degG x) % 2 = 0 := by
    rw [hsum_degG]
    have heach : ∀ j : Fin h, (bdry hn (P j)).card = 2 * (P j \ shiftG (P j)).card :=
      fun j => bdry_card hn (P j)
    rw [Finset.sum_congr rfl fun j _ => heach j, ← Finset.mul_sum]
    omega
  have hsum_le : ∑ x : Fin n, degG x ≤ r * n + 1 := by
    rw [hsum_degG]
    have hle_each : ∀ j : Fin h, (bdry hn (P j)).card ≤ 2 := fun j => by
      rw [bdry_card hn]; have := harc j; omega
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle_each j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  have hsum_ge : r * n ≤ ∑ x : Fin n, degG x := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hdegG_ge x
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [mul_comm] at h1
    exact h1
  have hrn_odd : (r * n) % 2 = 1 := by
    have h1 : r * n = 2 * (2 * k * u + k + u) + 1 := by dsimp [r, n]; ring
    omega
  have hsum_eq : ∑ x : Fin n, degG x = r * n + 1 := by omega
  have hdiff_sum : ∑ x : Fin n, (degG x - r) = 1 := by
    have h1 : (∑ x : Fin n, (degG x - r)) + ∑ _x : Fin n, r = ∑ x : Fin n, degG x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hdegG_ge x)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [mul_comm n r] at h1
    omega
  have hex_vstar : ∃ vstar : Fin n, degG vstar = r + 1 ∧ ∀ x : Fin n, x ≠ vstar → degG x = r := by
    have hex_pos : ∃ v : Fin n, 0 < degG v - r := by
      by_contra hno
      push Not at hno
      have h0 : ∑ x : Fin n, (degG x - r) = 0 :=
        Finset.sum_eq_zero fun x _ => Nat.eq_zero_of_le_zero (hno x)
      omega
    rcases hex_pos with ⟨vstar, hvpos⟩
    have hsplit : ∑ x : Fin n, (degG x - r) = (degG vstar - r) + ∑ x ∈ Finset.univ.erase vstar, (degG x - r) :=
      (Finset.add_sum_erase Finset.univ (fun x => degG x - r) (Finset.mem_univ vstar)).symm
    have hv_eq : degG vstar - r = 1 := by omega
    have hrest_zero : ∑ x ∈ Finset.univ.erase vstar, (degG x - r) = 0 := by omega
    refine ⟨vstar, ?_, fun x hne => ?_⟩
    · have := hdegG_ge vstar; omega
    · have hx0 : degG x - r = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest_zero) x (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
      have := hdegG_ge x
      omega
  rcases hex_vstar with ⟨vstar, hvstar_eq, hother_eq⟩
  have hparity_step : ∀ x : Fin n, (degP x + degP (cycNext hn x)) % 2 = degG x % 2 := by
    intro x
    have h1 : degP x + degP (cycNext hn x) =
        ∑ j : Fin h, ((if x ∈ P j then 1 else 0) + (if cycNext hn x ∈ P j then 1 else 0)) := by
      simp only [degP, Finset.card_filter, Finset.sum_add_distrib]
    have h2 : degG x = ∑ j : Fin h, (if x ∈ bdry hn (P j) then 1 else 0) := by
      simp only [degG, Finset.card_filter]
    have hmod_sum : ∀ (S : Finset (Fin h)) (f g : Fin h → Nat),
        (∀ j ∈ S, f j % 2 = g j % 2) → (∑ j ∈ S, f j) % 2 = (∑ j ∈ S, g j) % 2 := by
      intro S f g
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hfg
        rw [Finset.sum_insert has, Finset.sum_insert has]
        have ha := hfg a (Finset.mem_insert_self a s)
        have hs := ih fun j hj => hfg j (Finset.mem_insert_of_mem hj)
        omega
    rw [h1, h2]
    refine hmod_sum Finset.univ _ _ fun j _ => ?_
    simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : x ∈ P j <;> by_cases h2 : cycNext hn x ∈ P j <;> simp [h1, h2]
  let y : Nat → Fin n := fun m => ⟨(vstar.val + 1 + m) % n, Nat.mod_lt _ hn⟩
  have hy_step : ∀ m : Nat, y (m + 1) = cycNext hn (y m) := by
    intro m
    apply Fin.ext
    dsimp [y, cycNext]
    rw [Nat.mod_add_mod]
    congr 1
  have hy_parity : ∀ m : Nat, m < n → degP (y m) % 2 = (degP (y 0) + m) % 2 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hne : y m ≠ vstar := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [y] at hv
        have hvs := vstar.isLt
        by_cases hlt : vstar.val + 1 + m < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have h1 : vstar.val + 1 + m = (vstar.val + 1 + m - n) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
          omega
      have hdeg := hother_eq (y m) hne
      have hps := hparity_step (y m)
      rw [← hy_step m, hdeg] at hps
      have hr_odd : r % 2 = 1 := by dsimp [r]; omega
      omega
  have htwo_deg : ∀ x y : Fin n, x ≠ y → r ≤ degP x + degP y := by
    intro x z hxz
    rcases parity_cut_arc_two hn x z hxz with ⟨U, hUne, hUnu, hUiff⟩
    have h1 := hcut U hUne hUnu
    have hsub : (Finset.univ.filter fun j : Fin h => (U ∩ P j).card % 2 ≠ (shiftG U ∩ P j).card % 2) ⊆
        (Finset.univ.filter fun j : Fin h => x ∈ P j) ∪ (Finset.univ.filter fun j : Fin h => z ∈ P j) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hdiff := (hUiff (P j)).mp hj.2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hx : x ∈ P j
      · exact Or.inl ⟨Finset.mem_univ _, hx⟩
      · right
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hz
        exact hdiff (by simp [hx, hz])
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (Finset.univ.filter fun j : Fin h => x ∈ P j)
      (Finset.univ.filter fun j : Fin h => z ∈ P j)
    dsimp only [degP, h, r, n] at h1 hc1 hc2 ⊢
    omega
  have hat_most_one : ∀ S : Finset (Fin n), (∀ x ∈ S, degP x ≤ k) → S.card ≤ 1 := by
    intro S hS
    by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hx, z, hz, hxz⟩
    have h1 := htwo_deg x z hxz
    have h2 := hS x hx
    have h3 := hS z hz
    dsimp [r] at h1
    omega
  by_cases hpar : degP (y 0) % 2 = (k + 2) % 2
  · refine ⟨y 0, hat_most_one (H ∩ windowG (y 0)) fun x hx => ?_⟩
    rcases Finset.mem_inter.mp hx with ⟨hxH, hxW⟩
    rcases (Finset.mem_filter.mp hxW).2 with ⟨j, hj⟩
    have hxe : x = y (2 * j.val) := by
      apply Fin.ext
      rw [hj]
      dsimp [y]
      rw [Nat.add_zero, Nat.mod_add_mod]
    have hxp : degP x % 2 = (k + 2) % 2 := by
      rw [hxe, hy_parity (2 * j.val) (by have := j.isLt; omega)]
      omega
    have hxc := hcap x
    simp only [hxH, ↓reduceIte, add_zero] at hxc
    dsimp only [degP, h, r, n] at hxp hxc ⊢
    omega
  · refine ⟨y 1, hat_most_one (H ∩ windowG (y 1)) fun x hx => ?_⟩
    rcases Finset.mem_inter.mp hx with ⟨hxH, hxW⟩
    rcases (Finset.mem_filter.mp hxW).2 with ⟨j, hj⟩
    have hxe : x = y (1 + 2 * j.val) := by
      apply Fin.ext
      rw [hj]
      dsimp [y]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hxp : degP x % 2 = (k + 2) % 2 := by
      rw [hxe, hy_parity (1 + 2 * j.val) (by have := j.isLt; omega)]
      omega
    have hxc := hcap x
    simp only [hxH, ↓reduceIte, add_zero] at hxc
    dsimp only [degP, h, r, n] at hxp hxc ⊢
    omega

private def arcNat {n : Nat} (l r : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => l ≤ x.val ∧ x.val ≤ r

private lemma arcNat_sdiff_card {n : Nat} (hn : 0 < n) (l r : Nat) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r < n) :
    (arcNat l r \ shiftG (arcNat l r) : Finset (Fin n)).card = 1 := by
  have heq : (arcNat l r \ shiftG (arcNat l r) : Finset (Fin n)) = {⟨l, by omega⟩} := by
    ext x
    rw [Finset.mem_sdiff, mem_shiftG_iff hn, Finset.mem_singleton]
    simp only [arcNat, Finset.mem_filter, Finset.mem_univ, true_and, cycPrev]
    have hx := x.isLt
    constructor
    · rintro ⟨⟨hlx, hxr⟩, hnot⟩
      apply Fin.ext
      dsimp
      by_contra hne
      have hlt : l < x.val := by omega
      have h1 : x.val + n - 1 = (x.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hnot
      exact hnot ⟨by omega, by omega⟩
    · rintro rfl
      dsimp
      have h1 : l + n - 1 = (l - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨⟨le_rfl, hlr⟩, by omega⟩
  rw [heq, Finset.card_singleton]

private lemma arcNat_bdry {n : Nat} (hn : 0 < n) (l r : Nat) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r < n) :
    bdry hn (arcNat l r : Finset (Fin n)) = {⟨l - 1, by omega⟩, ⟨r, hr⟩} := by
  ext x
  simp only [bdry, arcNat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, cycNext]
  have hx := x.isLt
  constructor
  · intro hne
    by_cases hlast : x.val + 1 = n
    · rw [hlast, Nat.mod_self] at hne
      right
      apply Fin.ext
      dsimp
      by_contra hxr
      have h1 : ¬ (l ≤ x.val ∧ x.val ≤ r) := by omega
      have h2 : ¬ (l ≤ 0 ∧ 0 ≤ r) := by omega
      exact hne (by simp only [h1, h2])
    · rw [Nat.mod_eq_of_lt (by omega)] at hne
      by_cases h1 : x.val = l - 1
      · left; exact Fin.ext h1
      · by_cases h2 : x.val = r
        · right; exact Fin.ext h2
        · exfalso
          by_cases hle : l ≤ x.val ∧ x.val ≤ r
          · have h3 : l ≤ x.val + 1 ∧ x.val + 1 ≤ r := by omega
            exact hne (by simp only [hle, h3])
          · have h3 : ¬ (l ≤ x.val + 1 ∧ x.val + 1 ≤ r) := by omega
            exact hne (by simp only [hle, h3])
  · rintro (rfl | rfl)
    · dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      exact prop_ne_of_ft (by omega) (by omega)
    · dsimp
      by_cases hlast : r + 1 = n
      · rw [hlast, Nat.mod_self]
        exact prop_ne_of_tf ⟨hlr, le_rfl⟩ (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact prop_ne_of_tf ⟨hlr, le_rfl⟩ (by omega)

private lemma cut_arcNat_iff {n : Nat} (hn : 0 < n) (V : Finset (Fin n)) (l r : Nat)
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r < n) :
    ((V ∩ arcNat l r).card % 2 ≠ (shiftG V ∩ arcNat l r).card % 2) ↔
    ((⟨l - 1, by omega⟩ : Fin n) ∈ V) ≠ ((⟨r, hr⟩ : Fin n) ∈ V) := by
  rw [parity_cut_iff_bdry hn, arcNat_bdry hn l r hl hlr hr]
  have hne : (⟨l - 1, by omega⟩ : Fin n) ≠ ⟨r, hr⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases ha : (⟨l - 1, by omega⟩ : Fin n) ∈ V <;> by_cases hb : (⟨r, hr⟩ : Fin n) ∈ V
  · have h1 : V ∩ {⟨l - 1, by omega⟩, ⟨r, hr⟩} = {⟨l - 1, by omega⟩, ⟨r, hr⟩} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl) <;> simp [ha, hb]
    rw [h1, Finset.card_pair hne]; simp [ha, hb]
  · have h1 : V ∩ {⟨l - 1, by omega⟩, ⟨r, hr⟩} = {⟨l - 1, by omega⟩} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzV, rfl | rfl⟩
        · rfl
        · exact False.elim (hb hzV)
      · rintro rfl; exact ⟨ha, Or.inl rfl⟩
    rw [h1, Finset.card_singleton]; simp [ha, hb]
  · have h1 : V ∩ {⟨l - 1, by omega⟩, ⟨r, hr⟩} = {⟨r, hr⟩} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzV, rfl | rfl⟩
        · exact False.elim (ha hzV)
        · rfl
      · rintro rfl; exact ⟨hb, Or.inr rfl⟩
    rw [h1, Finset.card_singleton]; simp [ha, hb]
  · have h1 : V ∩ {⟨l - 1, by omega⟩, ⟨r, hr⟩} = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hzV (rfl | rfl)
      · exact ha hzV
      · exact hb hzV
    rw [h1, Finset.card_empty]; simp [ha, hb]

private def blockL (s d i : Nat) : Nat :=
  if d = 0 then s + 1
  else if i = 0 then s + 1
  else s + 2 * i

private def blockR (s d i : Nat) : Nat :=
  if d = 0 then s + 1
  else if i = d then s + 2 * d + 1
  else s + 2 * i + 2

private def blockArc {n : Nat} (s d : Nat) (i : Fin (d + 1)) : Finset (Fin n) :=
  arcNat (blockL s d i.val) (blockR s d i.val)

private lemma block_bounds (s d : Nat) (i : Fin (d + 1)) {n : Nat} (hbd : s + 2 * d + 1 < n) :
    1 ≤ blockL s d i.val ∧ blockL s d i.val ≤ blockR s d i.val ∧ blockR s d i.val < n := by
  have hi := i.isLt
  dsimp [blockL, blockR]
  split_ifs <;> omega

private lemma blockArc_cov {n : Nat} (s d : Nat) (_hbd : s + 2 * d + 1 < n) (x : Fin n) :
    (Finset.univ.filter fun i : Fin (d + 1) => x ∈ blockArc s d i).card =
      if x.val ≤ s ∨ s + 2 * d + 1 < x.val then 0
      else if (x.val - s) % 2 = 1 then 1
      else 2 := by
  have hmem_iff : ∀ i : Fin (d + 1), x ∈ blockArc s d i ↔ blockL s d i.val ≤ x.val ∧ x.val ≤ blockR s d i.val := by
    intro i; simp [blockArc, arcNat]
  by_cases hout : x.val ≤ s ∨ s + 2 * d + 1 < x.val
  · simp only [hout, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [hmem_iff i]
    dsimp only [blockL, blockR]
    have hi := i.isLt
    split_ifs <;> omega
  · simp only [hout, ↓reduceIte]
    have hxin : s + 1 ≤ x.val ∧ x.val ≤ s + 2 * d + 1 := by omega
    by_cases hodd : (x.val - s) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      let q : Nat := (x.val - s - 1) / 2
      have hq_lt : q < d + 1 := by omega
      have hxq : x.val = s + 2 * q + 1 := by omega
      have heq : (Finset.univ.filter fun i : Fin (d + 1) => x ∈ blockArc s d i) = {⟨q, hq_lt⟩} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_singleton, hmem_iff i]
        simp only [Finset.mem_univ, true_and]
        have hi := i.isLt
        constructor
        · intro hmem
          apply Fin.ext
          dsimp only [blockL, blockR] at hmem
          dsimp only
          split_ifs at hmem <;> omega
        · rintro rfl
          dsimp only [blockL, blockR]
          split_ifs <;> omega
      rw [heq, Finset.card_singleton]
    · simp only [hodd, ↓reduceIte]
      have hd_pos : 1 ≤ d := by omega
      let q : Nat := (x.val - s - 2) / 2
      have hq_lt : q < d := by omega
      have hxq : x.val = s + 2 * q + 2 := by omega
      have hne : (⟨q, by omega⟩ : Fin (d + 1)) ≠ ⟨q + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have heq : (Finset.univ.filter fun i : Fin (d + 1) => x ∈ blockArc s d i) =
          {⟨q, by omega⟩, ⟨q + 1, by omega⟩} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem_iff i]
        simp only [Finset.mem_univ, true_and]
        have hi := i.isLt
        constructor
        · intro hmem
          dsimp only [blockL, blockR] at hmem
          by_cases hiq : i.val = q
          · left; exact Fin.ext hiq
          · right; apply Fin.ext; dsimp only; split_ifs at hmem <;> omega
        · rintro (rfl | rfl) <;> dsimp only [blockL, blockR] <;> split_ifs <;> omega
      rw [heq, Finset.card_pair hne]

private lemma blockArc_cross {n : Nat} (hn : 0 < n) (s d : Nat) (hbd : s + 2 * d + 1 < n)
    (a b : Nat) (hab : a ≤ b) (_hb : b < n)
    (hinter : a ≤ s + 2 * d + 1 ∧ s ≤ b)
    (hmiss : s < a ∨ b < s + 2 * d + 1) :
    ∃ i : Fin (d + 1),
      let V : Finset (Fin n) := Finset.univ.filter fun x => a ≤ x.val ∧ x.val ≤ b
      (V ∩ blockArc s d i).card % 2 ≠ (shiftG V ∩ blockArc s d i).card % 2 := by
  let V : Finset (Fin n) := Finset.univ.filter fun x => a ≤ x.val ∧ x.val ≤ b
  let a' := max a s
  let b' := min b (s + 2 * d + 1)
  have ha'b' : s ≤ a' ∧ a' ≤ b' ∧ b' ≤ s + 2 * d + 1 := by dsimp [a', b']; omega
  have hmiss' : s < a' ∨ b' < s + 2 * d + 1 := by dsimp [a', b']; omega
  have heq_in : ∀ t : Nat, s ≤ t → t ≤ s + 2 * d + 1 → ((a ≤ t ∧ t ≤ b) ↔ (a' ≤ t ∧ t ≤ b')) := by
    intro t ht1 ht2; dsimp [a', b']; omega
  have hiff : ∀ i : Fin (d + 1),
      ((V ∩ blockArc s d i).card % 2 ≠ (shiftG V ∩ blockArc s d i).card % 2) ↔
      ((a' ≤ blockL s d i.val - 1 ∧ blockL s d i.val - 1 ≤ b') ≠
       (a' ≤ blockR s d i.val ∧ blockR s d i.val ≤ b')) := fun i => by
    have hbnd := block_bounds s d i hbd
    rw [blockArc, cut_arcNat_iff hn V _ _ hbnd.1 hbnd.2.1 hbnd.2.2]
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    have hb1 : s ≤ blockL s d i.val - 1 ∧ blockL s d i.val - 1 ≤ s + 2 * d + 1 := by
      have := i.isLt; dsimp [blockL]; split_ifs <;> omega
    have hb2 : s ≤ blockR s d i.val ∧ blockR s d i.val ≤ s + 2 * d + 1 := by
      have := i.isLt; dsimp [blockR]; split_ifs <;> omega
    rw [heq_in _ hb1.1 hb1.2, heq_in _ hb2.1 hb2.2]
  by_cases hd0 : d = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [hiff]
    dsimp only [blockL, blockR]
    simp only [hd0, ↓reduceIte]
    by_cases h1 : a' = s
    · exact prop_ne_of_tf (by omega) (by omega)
    · exact prop_ne_of_ft (by omega) (by omega)
  · have hd1 : 1 ≤ d := by omega
    by_cases has : a' = s
    · have hblt : b' < s + 2 * d + 1 := by omega
      by_cases hbs : b' = s
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hiff]
        dsimp only [blockL, blockR]
        have h0d : (0 : Nat) ≠ d := by omega
        simp only [hd0, h0d, ↓reduceIte]
        exact prop_ne_of_tf (by omega) (by omega)
      · let i0 : Nat := (b' - s + 1) / 2
        have hi0_ge : 1 ≤ i0 := by omega
        have hi0_le : i0 ≤ d := by omega
        refine ⟨⟨i0, by omega⟩, ?_⟩
        rw [hiff]
        dsimp only [blockL, blockR]
        simp only [hd0, ↓reduceIte]
        have hne0 : i0 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        split_ifs
        · exact prop_ne_of_tf (by omega) (by omega)
        · exact prop_ne_of_tf (by omega) (by omega)
    · have hagt : s < a' := by omega
      by_cases halast : a' = s + 2 * d + 1
      · refine ⟨⟨d, by omega⟩, ?_⟩
        rw [hiff]
        dsimp only [blockL, blockR]
        simp only [hd0, ↓reduceIte]
        exact prop_ne_of_ft (by omega) (by omega)
      · by_cases heven : (a' - s) % 2 = 0
        · let q : Nat := (a' - s - 2) / 2
          have hq_lt : q < d := by omega
          refine ⟨⟨q, by omega⟩, ?_⟩
          rw [hiff]
          dsimp only [blockL, blockR]
          simp only [hd0, ↓reduceIte]
          split_ifs <;> exact prop_ne_of_ft (by omega) (by omega)
        · let q : Nat := (a' - s - 1) / 2
          have hq_lt : q < d := by omega
          have hq_val : a' = s + 2 * q + 1 := by omega
          by_cases hreach : blockR s d (q + 1) ≤ b'
          · refine ⟨⟨q, by omega⟩, ?_⟩
            rw [hiff]
            dsimp only [blockL, blockR] at hreach ⊢
            simp only [hd0, ↓reduceIte] at hreach ⊢
            split_ifs at hreach ⊢ <;> exact prop_ne_of_ft (by omega) (by omega)
          · refine ⟨⟨q + 1, by omega⟩, ?_⟩
            rw [hiff]
            dsimp only [blockL, blockR] at hreach ⊢
            have hq1_ne0 : q + 1 ≠ 0 := by omega
            simp only [hd0, hq1_ne0, ↓reduceIte] at hreach ⊢
            split_ifs at hreach ⊢ <;> exact prop_ne_of_tf (by omega) (by omega)

private lemma sdiff_card_one_interval {n : Nat} (hn : 0 < n) (V : Finset (Fin n))
    (_hne : V.Nonempty) (hnu : V ≠ Finset.univ) (hs1 : (V \ shiftG V).card = 1) :
    ∃ a b : Nat, a ≤ b ∧ b < n ∧ ¬ (a = 0 ∧ b = n - 1) ∧
      (V = (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val ≤ b) ∨
       (Finset.univ \ V) = (Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val ≤ b)) := by
  rcases Finset.card_eq_one.mp hs1 with ⟨a0, ha0_eq⟩
  have hs2 : (shiftG V \ V).card = 1 := by rw [card_sdiff_shiftG_eq hn, hs1]
  rcases Finset.card_eq_one.mp hs2 with ⟨c0, hc0_eq⟩
  let b0 : Fin n := cycPrev hn c0
  have ha0_mem : a0 ∈ V ∧ cycPrev hn a0 ∉ V := by
    have h : a0 ∈ V \ shiftG V := by rw [ha0_eq]; exact Finset.mem_singleton_self a0
    rw [Finset.mem_sdiff, mem_shiftG_iff hn] at h
    exact h
  have hb0_mem : b0 ∈ V ∧ cycNext hn b0 ∉ V := by
    have h : c0 ∈ shiftG V \ V := by rw [hc0_eq]; exact Finset.mem_singleton_self c0
    rw [Finset.mem_sdiff, mem_shiftG_iff hn] at h
    refine ⟨h.1, ?_⟩
    dsimp [b0]
    rw [cycNext_cycPrev]
    exact h.2
  have hstep_in : ∀ x : Fin n, x ≠ b0 → x ∈ V → cycNext hn x ∈ V := by
    intro x hne_b hxV
    by_contra hnot
    have hmem : cycNext hn x ∈ shiftG V \ V := by
      rw [Finset.mem_sdiff, mem_shiftG_iff hn, cycPrev_cycNext]
      exact ⟨hxV, hnot⟩
    rw [hc0_eq, Finset.mem_singleton] at hmem
    apply hne_b
    have := congrArg (cycPrev hn) hmem
    rwa [cycPrev_cycNext] at this
  have hstep_out : ∀ x : Fin n, cycNext hn x ≠ a0 → x ∉ V → cycNext hn x ∉ V := by
    intro x hne_a hxnot hnx
    have hmem : cycNext hn x ∈ V \ shiftG V := by
      rw [Finset.mem_sdiff, mem_shiftG_iff hn, cycPrev_cycNext]
      exact ⟨hnx, hxnot⟩
    rw [ha0_eq, Finset.mem_singleton] at hmem
    exact hne_a hmem
  let d : Nat := (b0.val + n - a0.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn
  let pt : Nat → Fin n := fun t => ⟨(a0.val + t) % n, Nat.mod_lt _ hn⟩
  have hpt_step : ∀ t : Nat, pt (t + 1) = cycNext hn (pt t) := fun t => by
    apply Fin.ext; dsimp [pt, cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hpt_0 : pt 0 = a0 := by
    apply Fin.ext; dsimp [pt]; rw [Nat.mod_eq_of_lt a0.isLt]
  have hpt_d : pt d = b0 := by
    apply Fin.ext; dsimp [pt, d]
    exact add_mod_sub_cancel b0.val a0.val b0.isLt a0.isLt
  have hpt_inj : ∀ t1 t2 : Nat, t1 < n → t2 < n → pt t1 = pt t2 → t1 = t2 := by
    intro t1 t2 h1 h2 heq
    have hv := congrArg Fin.val heq
    dsimp [pt] at hv
    have ha := a0.isLt
    by_cases ha1 : a0.val + t1 < n <;> by_cases ha2 : a0.val + t2 < n
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hv; omega
    · have hm : a0.val + t2 = (a0.val + t2 - n) + n := by omega
      rw [Nat.mod_eq_of_lt ha1, hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hm : a0.val + t1 = (a0.val + t1 - n) + n := by omega
      rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha2] at hv; omega
    · have hm1 : a0.val + t1 = (a0.val + t1 - n) + n := by omega
      have hm2 : a0.val + t2 = (a0.val + t2 - n) + n := by omega
      rw [hm1, hm2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hin_le : ∀ t : Nat, t ≤ d → pt t ∈ V := by
    intro t
    induction t with
    | zero => intro _; rw [hpt_0]; exact ha0_mem.1
    | succ t ih =>
      intro ht
      have hne_b : pt t ≠ b0 := fun h => by
        rw [← hpt_d] at h
        have := hpt_inj t d (by omega) hd_lt h
        omega
      rw [hpt_step]
      exact hstep_in (pt t) hne_b (ih (by omega))
  have hout_gt : ∀ t : Nat, d < t → t < n → pt t ∉ V := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro hdt htn
      by_cases htd : t = d
      · subst htd
        rw [hpt_step, hpt_d]
        exact hb0_mem.2
      · have hne_a : cycNext hn (pt t) ≠ a0 := fun h => by
          rw [← hpt_step, ← hpt_0] at h
          have := hpt_inj (t + 1) 0 htn hn h
          omega
        rw [hpt_step]
        exact hstep_out (pt t) hne_a (ih (by omega) (by omega))
  have hmem_iff : ∀ x : Fin n, x ∈ V ↔ (x.val + n - a0.val) % n ≤ d := by
    intro x
    let tx := (x.val + n - a0.val) % n
    have htx_lt : tx < n := Nat.mod_lt _ hn
    have hpt_tx : pt tx = x := by
      apply Fin.ext; dsimp [pt, tx]
      exact add_mod_sub_cancel x.val a0.val x.isLt a0.isLt
    have h1 : x ∈ V ↔ pt tx ∈ V := by rw [hpt_tx]
    rw [h1]
    change pt tx ∈ V ↔ tx ≤ d
    constructor
    · intro hxV
      by_contra hgt
      exact hout_gt tx (by omega) htx_lt hxV
    · intro hle
      exact hin_le tx hle
  have hd_lt_nm1 : d < n - 1 := by
    by_contra hge
    have hdeq : d = n - 1 := by omega
    apply hnu
    ext x
    simp only [Finset.mem_univ, iff_true]
    rw [hmem_iff x, hdeq]
    have := Nat.mod_lt (x.val + n - a0.val) hn
    omega
  have ha := a0.isLt; have hb := b0.isLt
  by_cases hab : a0.val ≤ b0.val
  · have hdeq : d = b0.val - a0.val := by
      dsimp [d]
      have h1 : b0.val + n - a0.val = (b0.val - a0.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨a0.val, b0.val, hab, hb, by omega, Or.inl ?_⟩
    ext x
    rw [hmem_iff x, hdeq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hx := x.isLt
    by_cases hax : a0.val ≤ x.val
    · have h1 : x.val + n - a0.val = (x.val - a0.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hdeq : d = b0.val + n - a0.val := by
      dsimp [d]; rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨b0.val + 1, a0.val - 1, by omega, by omega, by omega, Or.inr ?_⟩
    ext x
    rw [Finset.mem_sdiff, hmem_iff x, hdeq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hx := x.isLt
    by_cases hax : a0.val ≤ x.val
    · have h1 : x.val + n - a0.val = (x.val - a0.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma window_le_one_imp_works {u k : Nat} (hu : 2 ≤ u) (hk : 0 < k)
    (H : Finset (Fin (2 * u + 1))) (t : Fin (2 * u + 1)) (hHt : (H ∩ windowG t).card ≤ 1) :
    worksG u k H := by
  let n := 2 * u + 1
  let r := 2 * k + 1
  let h := (r * n + 1) / 2
  have hn : 0 < n := by dsimp [n]; omega
  have hh_eq : h = k * n + u + 1 := h_formula u k
  have hex_j0 : ∃ j0 : Fin u, ∀ x ∈ H ∩ windowG t, x.val = (t.val + 2 * j0.val) % n := by
    by_cases hemp : (H ∩ windowG t) = ∅
    · refine ⟨⟨0, by omega⟩, fun x hx => ?_⟩
      rw [hemp] at hx; exact False.elim (Finset.notMem_empty x hx)
    · have hpos : 0 < (H ∩ windowG t).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hc1 : (H ∩ windowG t).card = 1 := by omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x0, hx0_eq⟩
      have hx0W : x0 ∈ windowG t := (Finset.mem_inter.mp (by rw [hx0_eq]; exact Finset.mem_singleton_self x0)).2
      rcases (Finset.mem_filter.mp hx0W).2 with ⟨j0, hj0⟩
      refine ⟨j0, fun x hx => ?_⟩
      rw [hx0_eq, Finset.mem_singleton] at hx
      rw [hx, hj0]
  rcases hex_j0 with ⟨j0, hj0⟩
  let base : Nat := (t.val + 2 * j0.val) % n
  have hbase_lt : base < n := Nat.mod_lt _ hn
  let rot : Fin n → Fin n := fun i => ⟨(base + i.val) % n, Nat.mod_lt _ hn⟩
  let rotInv : Fin n → Fin n := fun x => ⟨(x.val + n - base) % n, Nat.mod_lt _ hn⟩
  have hrot_left : Function.LeftInverse rotInv rot := fun i => by
    apply Fin.ext; dsimp [rot, rotInv]
    exact sub_mod_add_cancel i.val base i.isLt hbase_lt
  have hrot_right : Function.RightInverse rotInv rot := fun x => by
    apply Fin.ext; dsimp [rot, rotInv]
    exact add_mod_sub_cancel x.val base x.isLt hbase_lt
  have hrot_inj : Function.Injective rot := hrot_left.injective
  have hrot_next : ∀ i : Fin n, rot (cycNext hn i) = cycNext hn (rot i) := by
    intro i; apply Fin.ext; dsimp only [rot, cycNext]
    conv_lhs => rw [Nat.add_mod_mod]
    conv_rhs => rw [Nat.mod_add_mod, Nat.add_assoc]
  have hrot_shift : ∀ A : Finset (Fin n), shiftG (A.image rot) = (shiftG A).image rot := by
    intro A
    rw [shiftG_eq_image hn, shiftG_eq_image hn, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    exact (hrot_next i).symm
  have hrot_sdiff : ∀ A : Finset (Fin n), (A.image rot \ shiftG (A.image rot)).card = (A \ shiftG A).card := by
    intro A
    rw [hrot_shift, ← image_sdiff_inj hrot_inj, Finset.card_image_of_injective _ hrot_inj]
  have hrr : ∀ a : Fin n, rot (rotInv a) = a := hrot_right
  have hrot_cut : ∀ (U A : Finset (Fin n)),
      ((U ∩ A.image rot).card % 2 ≠ (shiftG U ∩ A.image rot).card % 2) ↔
      ((U.image rotInv ∩ A).card % 2 ≠ (shiftG (U.image rotInv) ∩ A).card % 2) := by
    intro U A
    have hU_eq : U = (U.image rotInv).image rot := by
      rw [Finset.image_image]; ext x; simp [hrr]
    have h1 : (U ∩ A.image rot).card = (U.image rotInv ∩ A).card := by
      conv_lhs => rw [hU_eq]
      rw [← image_inter_inj hrot_inj, Finset.card_image_of_injective _ hrot_inj]
    have h2 : (shiftG U ∩ A.image rot).card = (shiftG (U.image rotInv) ∩ A).card := by
      conv_lhs => rw [hU_eq, hrot_shift]
      rw [← image_inter_inj hrot_inj, Finset.card_image_of_injective _ hrot_inj]
    rw [h1, h2]
  let m : Nat := u - 1 - j0.val
  let d2 : Nat := j0.val
  have hmd : m + d2 = u - 1 := by have := j0.isLt; omega
  have hbd1 : 0 + 2 * m + 1 < n := by omega
  have hbd2 : (2 * m + 1) + 2 * d2 + 1 < n := by omega
  have hmd_end : (2 * m + 1) + 2 * d2 + 1 = n - 1 := by omega
  let P : Fin h → Finset (Fin n) := fun idx =>
    if h1 : idx.val < k * n then
      {⟨idx.val % n, Nat.mod_lt _ hn⟩}
    else if h2 : idx.val < k * n + (m + 1) then
      (blockArc 0 m ⟨idx.val - k * n, by omega⟩).image rot
    else
      (blockArc (2 * m + 1) d2 ⟨idx.val - (k * n + (m + 1)), by omega⟩).image rot
  refine ⟨P, ?_, ?_, ?_⟩
  · intro idx
    dsimp only [P]
    split_ifs with h1 h2
    · have hsub : ({⟨idx.val % n, Nat.mod_lt _ hn⟩} \ shiftG {⟨idx.val % n, Nat.mod_lt _ hn⟩} : Finset (Fin n)) ⊆
          {⟨idx.val % n, Nat.mod_lt _ hn⟩} := Finset.sdiff_subset
      have := Finset.card_le_card hsub
      simpa using this
    · rw [hrot_sdiff, blockArc]
      have hb := block_bounds 0 m ⟨idx.val - k * n, by omega⟩ hbd1
      rw [arcNat_sdiff_card hn _ _ hb.1 hb.2.1 hb.2.2]
    · rw [hrot_sdiff, blockArc]
      have hb := block_bounds (2 * m + 1) d2 ⟨idx.val - (k * n + (m + 1)), by omega⟩ hbd2
      rw [arcNat_sdiff_card hn _ _ hb.1 hb.2.1 hb.2.2]
  · intro x
    let S0 := Finset.univ.filter fun idx : Fin h => idx.val < k * n ∧ x ∈ P idx
    let S1 := Finset.univ.filter fun idx : Fin h => k * n ≤ idx.val ∧ idx.val < k * n + (m + 1) ∧ x ∈ P idx
    let S2 := Finset.univ.filter fun idx : Fin h => k * n + (m + 1) ≤ idx.val ∧ x ∈ P idx
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro idx h1 h2
      have a := (Finset.mem_filter.mp h1).2.1
      have b := (Finset.mem_filter.mp h2).2.1
      omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro idx h1 h2
      have c := (Finset.mem_filter.mp h2).2.1
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have a := (Finset.mem_filter.mp h1').2.1; omega
      · have b := (Finset.mem_filter.mp h1').2.2.1; omega
    have hunion : (Finset.univ.filter fun idx : Fin h => x ∈ P idx) = S0 ∪ S1 ∪ S2 := by
      ext idx
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : idx.val < k * n
      · by_cases hx : x ∈ P idx <;> simp [h1, hx]
      · by_cases h2 : idx.val < k * n + (m + 1)
        · by_cases hx : x ∈ P idx
          · simp [h1, h2, hx]; omega
          · simp [h1, h2, hx]
        · by_cases hx : x ∈ P idx
          · simp [h1, h2, hx]; omega
          · simp [h1, h2, hx]
    have hc0 : S0.card = k := by
      have hbij : S0.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun idx hidx => ⟨idx.val / n,
          Nat.div_lt_of_lt_mul (mul_comm k n ▸ (Finset.mem_filter.mp hidx).2.1)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i1 hi1 i2 hi2 heq
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have hdiv : i1.val / n = i2.val / n := congrArg Fin.val heq
          have hx1 : x ∈ ({⟨i1.val % n, Nat.mod_lt _ hn⟩} : Finset (Fin n)) := by
            simpa [P, h1.1] using h1.2
          have hx2 : x ∈ ({⟨i2.val % n, Nat.mod_lt _ hn⟩} : Finset (Fin n)) := by
            simpa [P, h2.1] using h2.2
          have hm1 : x.val = i1.val % n := congrArg Fin.val (Finset.mem_singleton.mp hx1)
          have hm2 : x.val = i2.val % n := congrArg Fin.val (Finset.mem_singleton.mp hx2)
          apply Fin.ext
          have hd1 := Nat.div_add_mod i1.val n
          have hd2 := Nat.div_add_mod i2.val n
          rw [hdiv] at hd1
          omega
        · intro c _
          have hlt : c.val * n + x.val < k * n := by
            have hc := c.isLt; have hx := x.isLt
            have h1 : (c.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hc
            have h2 : (c.val + 1) * n = c.val * n + n := by ring
            omega
          refine ⟨⟨c.val * n + x.val, by omega⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
            simp only [P, hlt, ↓reduceDIte, Finset.mem_singleton]
            apply Fin.ext; dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]
          · apply Fin.ext; dsimp
            rw [mul_comm c.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt x.isLt, add_zero]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    let y : Fin n := rotInv x
    have hy_rot : rot y = x := hrot_right x
    have hmem_rot : ∀ A : Finset (Fin n), x ∈ A.image rot ↔ y ∈ A := fun A => by
      rw [← hy_rot, Finset.mem_image]
      exact ⟨fun ⟨z, hz, hze⟩ => hrot_inj hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    have hc1 : S1.card = (Finset.univ.filter fun i : Fin (m + 1) => y ∈ blockArc 0 m i).card := by
      refine Finset.card_bij (fun idx hidx => ⟨idx.val - k * n, by
          have := (Finset.mem_filter.mp hidx).2; omega⟩) ?_ ?_ ?_
      · intro idx hidx
        rcases (Finset.mem_filter.mp hidx).2 with ⟨hge, hlt, hxP⟩
        have hn1 : ¬ idx.val < k * n := by omega
        simp only [P, hn1, hlt, ↓reduceDIte, hmem_rot] at hxP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩
      · intro i1 hi1 i2 hi2 heq
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro i hi
        have hyA := (Finset.mem_filter.mp hi).2
        have hiLt := i.isLt
        refine ⟨⟨k * n + i.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_⟩
        have hn1 : ¬ (k * n + i.val < k * n) := by omega
        have hlt2 : k * n + i.val < k * n + (m + 1) := by omega
        simp only [P, hn1, hlt2, ↓reduceDIte, hmem_rot]
        have heq : (⟨k * n + i.val - k * n, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        rwa [heq]
    have hc2 : S2.card = (Finset.univ.filter fun i : Fin (d2 + 1) => y ∈ blockArc (2 * m + 1) d2 i).card := by
      refine Finset.card_bij (fun idx hidx => ⟨idx.val - (k * n + (m + 1)), by
          have := (Finset.mem_filter.mp hidx).2; have := idx.isLt; omega⟩) ?_ ?_ ?_
      · intro idx hidx
        rcases (Finset.mem_filter.mp hidx).2 with ⟨hge, hxP⟩
        have hn1 : ¬ idx.val < k * n := by omega
        have hn2 : ¬ idx.val < k * n + (m + 1) := by omega
        simp only [P, hn1, hn2, ↓reduceDIte, hmem_rot] at hxP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩
      · intro i1 hi1 i2 hi2 heq
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)
      · intro i hi
        have hyA := (Finset.mem_filter.mp hi).2
        have hiLt := i.isLt
        refine ⟨⟨k * n + (m + 1) + i.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        have hn1 : ¬ (k * n + (m + 1) + i.val < k * n) := by omega
        have hn2 : ¬ (k * n + (m + 1) + i.val < k * n + (m + 1)) := by omega
        simp only [P, hn1, hn2, ↓reduceDIte, hmem_rot]
        have heq : (⟨k * n + (m + 1) + i.val - (k * n + (m + 1)), by omega⟩ : Fin (d2 + 1)) = i :=
          Fin.ext (by dsimp; omega)
        rwa [heq]
    rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2,
      blockArc_cov 0 m hbd1 y, blockArc_cov (2 * m + 1) d2 hbd2 y]
    have hyLt := y.isLt
    by_cases hy0 : y.val = 0
    · simp only [hy0]
      split_ifs <;> omega
    · by_cases hy1 : y.val ≤ 2 * m + 1
      · have hnot1 : ¬ (y.val ≤ 0 ∨ 0 + 2 * m + 1 < y.val) := by omega
        have hout2 : y.val ≤ 2 * m + 1 ∨ 2 * m + 1 + 2 * d2 + 1 < y.val := Or.inl hy1
        simp only [hnot1, hout2, ↓reduceIte, add_zero]
        by_cases hodd : (y.val - 0) % 2 = 1
        · simp only [hodd, ↓reduceIte]; split_ifs <;> omega
        · simp only [hodd, ↓reduceIte]
          have hxnotH : x ∉ H := by
            intro hxH
            let q : Nat := y.val / 2
            have hq_pos : 1 ≤ q := by omega
            have hq_le : q ≤ m := by omega
            have hyq : y.val = 2 * q := by omega
            have hxW : x ∈ windowG t := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨j0.val + q, by omega⟩, ?_⟩⟩
              have hxv : x.val = (rot y).val := congrArg Fin.val hy_rot.symm
              rw [hxv]
              dsimp [rot, base]
              rw [hyq, Nat.mod_add_mod]
              have : t.val + 2 * j0.val + 2 * q = t.val + 2 * (j0.val + q) := by ring
              rw [this]
            have hx_eq := hj0 x (Finset.mem_inter.mpr ⟨hxH, hxW⟩)
            have hy_zero : y.val = 0 := by
              have h1 : rot y = rot ⟨0, hn⟩ := by
                apply Fin.ext; rw [hy_rot, hx_eq]; dsimp [rot, base]; rw [Nat.mod_mod]
              exact congrArg Fin.val (hrot_inj h1)
            omega
          simp only [hxnotH, ↓reduceIte]
          omega
      · have hout1 : y.val ≤ 0 ∨ 0 + 2 * m + 1 < y.val := Or.inr (by omega)
        have hnot2 : ¬ (y.val ≤ 2 * m + 1 ∨ 2 * m + 1 + 2 * d2 + 1 < y.val) := by omega
        simp only [hout1, hnot2, ↓reduceIte, add_zero]
        by_cases hodd : (y.val - (2 * m + 1)) % 2 = 1
        · simp only [hodd, ↓reduceIte]; split_ifs <;> omega
        · simp only [hodd, ↓reduceIte]
          have hxnotH : x ∉ H := by
            intro hxH
            let q : Nat := (y.val - (2 * m + 1) - 2) / 2
            have hq_lt : q < j0.val := by omega
            have hyq : y.val = 2 * m + 3 + 2 * q := by omega
            have hxW : x ∈ windowG t := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨q, by omega⟩, ?_⟩⟩
              have hxv : x.val = (rot y).val := congrArg Fin.val hy_rot.symm
              rw [hxv]
              dsimp [rot, base]
              rw [hyq, Nat.mod_add_mod]
              have hsum : t.val + 2 * j0.val + (2 * m + 3 + 2 * q) = (t.val + 2 * q) + n := by omega
              rw [hsum, Nat.add_mod_right]
            have hx_eq := hj0 x (Finset.mem_inter.mpr ⟨hxH, hxW⟩)
            have hy_zero : y.val = 0 := by
              have h1 : rot y = rot ⟨0, hn⟩ := by
                apply Fin.ext; rw [hy_rot, hx_eq]; dsimp [rot, base]; rw [Nat.mod_mod]
              exact congrArg Fin.val (hrot_inj h1)
            omega
          simp only [hxnotH, ↓reduceIte]
          omega
  · intro U hUne hUnu
    let C0 := Finset.univ.filter fun idx : Fin h =>
      idx.val < k * n ∧ (U ∩ P idx).card % 2 ≠ (shiftG U ∩ P idx).card % 2
    let C1 := Finset.univ.filter fun idx : Fin h =>
      k * n ≤ idx.val ∧ (U ∩ P idx).card % 2 ≠ (shiftG U ∩ P idx).card % 2
    have hdC : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro idx h1 h2
      have a := (Finset.mem_filter.mp h1).2.1
      have b := (Finset.mem_filter.mp h2).2.1
      omega
    have hsubC : C0 ∪ C1 ⊆ Finset.univ.filter fun idx : Fin h =>
        (U ∩ P idx).card % 2 ≠ (shiftG U ∩ P idx).card % 2 := by
      intro idx hidx
      rcases Finset.mem_union.mp hidx with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.2⟩
    have hC0_card : C0.card = k * (bdry hn U).card := by
      have hsing_cut : ∀ z : Fin n,
          ((U ∩ {z}).card % 2 ≠ (shiftG U ∩ {z}).card % 2) ↔ cycPrev hn z ∈ bdry hn U := by
        intro z
        rw [parity_cut_iff_bdry hn]
        have hbz : bdry hn ({z} : Finset (Fin n)) = {cycPrev hn z, z} := by
          ext w
          simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hne
            by_cases hw : w = z
            · exact Or.inr hw
            · left
              have hnw : cycNext hn w = z := by
                by_contra hnw'; exact hne (by simp [hw, hnw'])
              have := congrArg (cycPrev hn) hnw
              rwa [cycPrev_cycNext] at this
          · rintro (hw | hw)
            · rw [hw, cycNext_cycPrev]
              have hne : cycPrev hn z ≠ z := by
                intro h
                have hv := congrArg Fin.val h; dsimp [cycPrev] at hv
                have hz := z.isLt
                by_cases hz0 : z.val = 0
                · rw [hz0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · have h1 : z.val + n - 1 = (z.val - 1) + n := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
              simp [hne]
            · rw [hw]
              have hne : cycNext hn z ≠ z := by
                intro h
                have hv := congrArg Fin.val h; dsimp [cycNext] at hv
                have hz := z.isLt
                by_cases hlast : z.val + 1 = n
                · rw [hlast, Nat.mod_self] at hv; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
              simp [hne]
        rw [hbz]
        have hne : cycPrev hn z ≠ z := by
          intro h
          have hv := congrArg Fin.val h; dsimp [cycPrev] at hv
          have hz := z.isLt
          by_cases hz0 : z.val = 0
          · rw [hz0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have h1 : z.val + n - 1 = (z.val - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and, cycNext_cycPrev]
        by_cases h1 : cycPrev hn z ∈ U <;> by_cases h2 : z ∈ U
        · have heq : U ∩ {cycPrev hn z, z} = {cycPrev hn z, z} := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨And.right, by rintro (rfl | rfl) <;> simp [h1, h2]⟩
          rw [heq, Finset.card_pair hne]; simp [h1, h2]
        · have heq : U ∩ {cycPrev hn z, z} = {cycPrev hn z} := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (h2 hw), by rintro rfl; exact ⟨h1, Or.inl rfl⟩⟩
          rw [heq, Finset.card_singleton]; simp [h1, h2]
        · have heq : U ∩ {cycPrev hn z, z} = {z} := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨hw, rfl | rfl⟩; exact False.elim (h1 hw); rfl, by rintro rfl; exact ⟨h2, Or.inr rfl⟩⟩
          rw [heq, Finset.card_singleton]; simp [h1, h2]
        · have heq : U ∩ {cycPrev hn z, z} = ∅ := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro hw (rfl | rfl); exact h1 hw; exact h2 hw
          rw [heq, Finset.card_empty]; simp [h1, h2]
      have hbij : C0.card = ((Finset.univ : Finset (Fin k)) ×ˢ bdry hn U).card := by
        refine Finset.card_bij (fun idx hidx =>
            (⟨idx.val / n, Nat.div_lt_of_lt_mul (mul_comm k n ▸ (Finset.mem_filter.mp hidx).2.1)⟩,
             cycPrev hn ⟨idx.val % n, Nat.mod_lt _ hn⟩)) ?_ ?_ ?_
        · intro idx hidx
          rcases (Finset.mem_filter.mp hidx).2 with ⟨hlt, hcutU⟩
          simp only [P, hlt, ↓reduceDIte] at hcutU
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hsing_cut _).mp hcutU⟩
        · intro i1 _ i2 _ heq
          have hd : i1.val / n = i2.val / n := congrArg (fun p => p.1.val) heq
          have hp : cycPrev hn ⟨i1.val % n, Nat.mod_lt _ hn⟩ = cycPrev hn ⟨i2.val % n, Nat.mod_lt _ hn⟩ :=
            congrArg Prod.snd heq
          have hm_fin : (⟨i1.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i2.val % n, Nat.mod_lt _ hn⟩ := by
            have := congrArg (cycNext hn) hp; rwa [cycNext_cycPrev, cycNext_cycPrev] at this
          have hm : i1.val % n = i2.val % n := congrArg Fin.val hm_fin
          apply Fin.ext
          have hd1 := Nat.div_add_mod i1.val n
          have hd2 := Nat.div_add_mod i2.val n
          rw [hd] at hd1
          omega
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨_, hxB⟩
          let z := cycNext hn p.2
          have hlt : p.1.val * n + z.val < k * n := by
            have hc := p.1.isLt; have hz := z.isLt
            have h1 : (p.1.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hc
            have h2 : (p.1.val + 1) * n = p.1.val * n + n := by ring
            omega
          refine ⟨⟨p.1.val * n + z.val, by omega⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
            simp only [P, hlt, ↓reduceDIte]
            have hz_eq : (⟨(p.1.val * n + z.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = z := by
              apply Fin.ext; dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]
            rw [hz_eq, hsing_cut z]
            dsimp [z]; rwa [cycPrev_cycNext]
          · apply Prod.ext
            · apply Fin.ext; dsimp
              rw [mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt z.isLt, add_zero]
            · dsimp only
              have hz_eq : (⟨(p.1.val * n + z.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = z := by
                apply Fin.ext; dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]
              rw [hz_eq]; dsimp [z]; exact cycPrev_cycNext hn p.2
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hU_sdiff_pos : 1 ≤ (U \ shiftG U).card := by
      by_contra h0
      have heq0 : (U \ shiftG U).card = 0 := by omega
      have hsub : U ⊆ shiftG U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp heq0)
      have hU_eq_s : U = shiftG U := Finset.eq_of_subset_of_card_le hsub (by rw [shiftG_card hn])
      have hstep : ∀ x : Fin n, x ∈ U → cycNext hn x ∈ U := fun x hx => by
        rw [hU_eq_s, mem_shiftG_iff hn, cycPrev_cycNext]; exact hx
      rcases hUne with ⟨x0, hx0⟩
      have hall : ∀ d : Nat, (⟨(x0.val + d) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ U := by
        intro d
        induction d with
        | zero =>
          have h0 : (⟨(x0.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = x0 :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt x0.isLt])
          rwa [h0]
        | succ d ih =>
          have h1 := hstep _ ih
          have heq : cycNext hn ⟨(x0.val + d) % n, Nat.mod_lt _ hn⟩ =
              ⟨(x0.val + (d + 1)) % n, Nat.mod_lt _ hn⟩ := by
            apply Fin.ext; dsimp [cycNext]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [heq] at h1
      apply hUnu
      ext y
      simp only [Finset.mem_univ, iff_true]
      have h1 := hall ((y.val + n - x0.val) % n)
      have heq : (⟨(x0.val + (y.val + n - x0.val) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = y := by
        apply Fin.ext; dsimp
        exact add_mod_sub_cancel y.val x0.val y.isLt x0.isLt
      rwa [heq] at h1
    have hcard_ge : C0.card + C1.card ≤ (Finset.univ.filter fun idx : Fin h =>
        (U ∩ P idx).card % 2 ≠ (shiftG U ∩ P idx).card % 2).card := by
      rw [← Finset.card_union_of_disjoint hdC]
      exact Finset.card_le_card hsubC
    rw [bdry_card hn] at hC0_card
    by_cases hge2 : 2 ≤ (U \ shiftG U).card
    · have h1 : 4 * k ≤ C0.card := by
        rw [hC0_card]
        have : k * (2 * 2) ≤ k * (2 * (U \ shiftG U).card) := Nat.mul_le_mul_left k (by omega)
        have h2 : k * (2 * 2) = 4 * k := by ring
        omega
      dsimp only [h, r, n] at hcard_ge
      omega
    · have hs1 : (U \ shiftG U).card = 1 := by omega
      have hC0_eq : C0.card = 2 * k := by rw [hC0_card, hs1]; ring
      let V : Finset (Fin n) := U.image rotInv
      have hV_ne : V.Nonempty := hUne.image rotInv
      have hV_nu : V ≠ Finset.univ := by
        intro heq
        apply hUnu
        have : V.image rot = Finset.univ.image rot := congrArg (Finset.image rot) heq
        have h1 : V.image rot = U := by
          dsimp [V]; rw [Finset.image_image]; ext x; simp [hrr]
        have h2 : (Finset.univ : Finset (Fin n)).image rot = Finset.univ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨rotInv x, hrot_right x⟩
        rw [h1, h2] at this
        exact this
      have hV_s1 : (V \ shiftG V).card = 1 := by
        have h1 : V.image rot = U := by
          dsimp [V]; rw [Finset.image_image]; ext x; simp [hrr]
        have h2 := hrot_sdiff V
        rw [h1, hs1] at h2
        exact h2.symm
      rcases sdiff_card_one_interval hn V hV_ne hV_nu hV_s1 with ⟨a, b, hab, hb, hnotall, hV_or⟩
      let W : Finset (Fin n) := Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val ≤ b
      have hVW_cut : ∀ A : Finset (Fin n),
          ((V ∩ A).card % 2 ≠ (shiftG V ∩ A).card % 2) ↔
          ((W ∩ A).card % 2 ≠ (shiftG W ∩ A).card % 2) := fun A => by
        rcases hV_or with hVeq | hVceq
        · rw [hVeq]
        · rw [parity_cut_compl hn V A, hVceq]
      have hex_C1 : ∃ idx : Fin h, idx ∈ C1 := by
        by_cases hsp1 : (a ≤ 2 * m + 1 ∧ 0 ≤ b) ∧ (0 < a ∨ b < 2 * m + 1)
        · rcases blockArc_cross hn 0 m hbd1 a b hab hb (by omega) (by omega) with ⟨i, hi⟩
          refine ⟨⟨k * n + i.val, by have := i.isLt; omega⟩, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
          have hn1 : ¬ (k * n + i.val < k * n) := by omega
          have hlt2 : k * n + i.val < k * n + (m + 1) := by have := i.isLt; omega
          simp only [P, hn1, hlt2, ↓reduceDIte]
          have heq : (⟨k * n + i.val - k * n, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
          rw [heq, hrot_cut U (blockArc 0 m i), hVW_cut]
          exact hi
        · have hsp2 : (a ≤ (2 * m + 1) + 2 * d2 + 1 ∧ 2 * m + 1 ≤ b) ∧
              (2 * m + 1 < a ∨ b < (2 * m + 1) + 2 * d2 + 1) := by omega
          rcases blockArc_cross hn (2 * m + 1) d2 hbd2 a b hab hb hsp2.1 hsp2.2 with ⟨i, hi⟩
          refine ⟨⟨k * n + (m + 1) + i.val, by have := i.isLt; omega⟩, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
          have hn1 : ¬ (k * n + (m + 1) + i.val < k * n) := by omega
          have hn2 : ¬ (k * n + (m + 1) + i.val < k * n + (m + 1)) := by omega
          simp only [P, hn1, hn2, ↓reduceDIte]
          have heq : (⟨k * n + (m + 1) + i.val - (k * n + (m + 1)), by omega⟩ : Fin (d2 + 1)) = i :=
            Fin.ext (by dsimp; omega)
          rw [heq, hrot_cut U (blockArc (2 * m + 1) d2 i), hVW_cut]
          exact hi
      have hC1_pos : 1 ≤ C1.card := Finset.card_pos.mpr hex_C1
      dsimp only [h, r, n] at hcard_ge
      omega

private lemma worksG_iff_exists_window_le_one {u k : Nat} (hu : 2 ≤ u) (hk : 0 < k)
    (H : Finset (Fin (2 * u + 1))) :
    worksG u k H ↔ ∃ t : Fin (2 * u + 1), (H ∩ windowG t).card ≤ 1 :=
  ⟨works_imp_window_le_one hu hk H, fun ⟨t, ht⟩ => window_le_one_imp_works hu hk H t ht⟩

private def stepTwoFun (u : Nat) (i : Fin (2 * u + 1)) : Fin (2 * u + 1) :=
  ⟨(2 * i.val) % (2 * u + 1), Nat.mod_lt _ (by omega)⟩

private def stepTwoInv (u : Nat) (x : Fin (2 * u + 1)) : Fin (2 * u + 1) :=
  ⟨((u + 1) * x.val) % (2 * u + 1), Nat.mod_lt _ (by omega)⟩

private lemma stepTwo_left (u : Nat) : Function.LeftInverse (stepTwoInv u) (stepTwoFun u) := by
  intro i
  apply Fin.ext; dsimp [stepTwoFun, stepTwoInv]
  rw [Nat.mul_mod_mod]
  have h1 : (u + 1) * (2 * i.val) = i.val + i.val * (2 * u + 1) := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private lemma stepTwo_right (u : Nat) : Function.RightInverse (stepTwoInv u) (stepTwoFun u) := by
  intro x
  apply Fin.ext; dsimp [stepTwoFun, stepTwoInv]
  rw [Nat.mul_mod_mod]
  have h1 : 2 * ((u + 1) * x.val) = x.val + x.val * (2 * u + 1) := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private def stepTwo (u : Nat) : Fin (2 * u + 1) ≃ Fin (2 * u + 1) :=
  ⟨stepTwoFun u, stepTwoInv u, stepTwo_left u, stepTwo_right u⟩

private def arcU (u : Nat) (s : Fin (2 * u + 1)) : Finset (Fin (2 * u + 1)) :=
  Finset.univ.filter fun x : Fin (2 * u + 1) =>
    ∃ j : Fin u, x.val = (s.val + j.val) % (2 * u + 1)

private lemma mem_windowG_iff_arcU (u : Nat) (s x : Fin (2 * u + 1)) :
    x ∈ windowG (stepTwo u s) ↔ (stepTwo u).symm x ∈ arcU u s := by
  simp only [windowG, arcU, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hx : x = stepTwo u ⟨(s.val + j.val) % (2 * u + 1), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [hj]
      dsimp [stepTwo, stepTwoFun]
      rw [Nat.mul_mod_mod, Nat.mod_add_mod]
      have : 2 * (s.val + j.val) = 2 * s.val + 2 * j.val := by ring
      rw [this]
    have hinv := congrArg (stepTwo u).symm hx
    rw [Equiv.symm_apply_apply] at hinv
    exact congrArg Fin.val hinv
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hy : (stepTwo u).symm x = ⟨(s.val + j.val) % (2 * u + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext hj
    have hfx := congrArg (stepTwo u) hy
    rw [Equiv.apply_symm_apply] at hfx
    have hv := congrArg Fin.val hfx
    rw [hv]
    dsimp [stepTwo, stepTwoFun]
    rw [Nat.mul_mod_mod, Nat.mod_add_mod]
    have : 2 * (s.val + j.val) = 2 * s.val + 2 * j.val := by ring
    rw [this]

private lemma card_inter_windowG_eq_arcU (u : Nat) (B : Finset (Fin (2 * u + 1))) (s : Fin (2 * u + 1)) :
    (B ∩ windowG (stepTwo u s)).card = (B.image (stepTwo u).symm ∩ arcU u s).card := by
  have him : (B ∩ windowG (stepTwo u s)).image (stepTwo u).symm = B.image (stepTwo u).symm ∩ arcU u s := by
    ext y
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hxB, hxW⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, (mem_windowG_iff_arcU u s x).mp hxW⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hyA⟩
      exact ⟨x, ⟨hxB, (mem_windowG_iff_arcU u s x).mpr hyA⟩, rfl⟩
  rw [← him, Finset.card_image_of_injective _ (stepTwo u).symm.injective]

private lemma arcU_hitting_card_ge_five {u : Nat} (hu : 2 ≤ u) (A : Finset (Fin (2 * u + 1)))
    (hhit : ∀ s : Fin (2 * u + 1), 2 ≤ (A ∩ arcU u s).card) : 5 ≤ A.card := by
  let n := 2 * u + 1
  have hsum_ge : 2 * n ≤ ∑ s : Fin n, (A ∩ arcU u s).card := by
    have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hhit s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [mul_comm] at h1
    exact h1
  have hdeg_x : ∀ x : Fin n, (Finset.univ.filter fun s : Fin n => x ∈ arcU u s).card = u := by
    intro x
    have hbij : (Finset.univ.filter fun s : Fin n => x ∈ arcU u s).card =
        (Finset.univ : Finset (Fin u)).card := by
      refine Finset.card_bij (fun s hs => ⟨(x.val + n - s.val) % n, by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2 with ⟨j, hj⟩
        have hjeq : (x.val + n - s.val) % n = j.val := by
          rw [hj]
          exact sub_mod_add_cancel j.val s.val (by have := j.isLt; omega) s.isLt
        rw [hjeq]; exact j.isLt⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s1 _ s2 _ heq
        have hv := congrArg Fin.val heq; dsimp at hv
        have hx := x.isLt; have h1 := s1.isLt; have h2 := s2.isLt
        apply Fin.ext
        by_cases ha : s1.val ≤ x.val <;> by_cases hb : s2.val ≤ x.val
        · have e1 : x.val + n - s1.val = (x.val - s1.val) + n := by omega
          have e2 : x.val + n - s2.val = (x.val - s2.val) + n := by omega
          rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have e1 : x.val + n - s1.val = (x.val - s1.val) + n := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have e2 : x.val + n - s2.val = (x.val - s2.val) + n := by omega
          rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · intro j _
        let s : Fin n := ⟨(x.val + n - j.val) % n, Nat.mod_lt _ (by omega)⟩
        have hjLt : j.val < n := by have := j.isLt; dsimp [n]; omega
        have hs_mem : x ∈ arcU u s := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, ?_⟩⟩
          dsimp [s]
          rw [add_comm ((x.val + n - j.val) % n) j.val]
          exact (add_mod_sub_cancel x.val j.val x.isLt hjLt).symm
        refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_mem⟩, ?_⟩
        apply Fin.ext; dsimp [s]
        have hx := x.isLt; have hj := j.isLt
        by_cases hle : j.val ≤ x.val
        · have h1 : (x.val + n - j.val) % n = x.val - j.val := by
            have e1 : x.val + n - j.val = (x.val - j.val) + n := by omega
            rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have e2 : x.val + n - (x.val - j.val) = j.val + n := by omega
          rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hjLt]
        · have h1 : (x.val + n - j.val) % n = x.val + n - j.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have e2 : x.val + n - (x.val + n - j.val) = j.val := by omega
          rw [e2, Nat.mod_eq_of_lt hjLt]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hdouble : ∑ s : Fin n, (A ∩ arcU u s).card = A.card * u := by
    have h1 : ∑ s : Fin n, (A ∩ arcU u s).card = ∑ s : Fin n, ∑ x ∈ A, if x ∈ arcU u s then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.card_filter]
      congr 1
    rw [h1, Finset.sum_comm]
    have h2 : ∀ x ∈ A, (∑ s : Fin n, if x ∈ arcU u s then 1 else 0) = u := fun x _ => by
      rw [← Finset.card_filter]; exact hdeg_x x
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  rw [hdouble] at hsum_ge
  have h4u : 4 * u + 2 ≤ A.card * u := by dsimp [n] at hsum_ge; omega
  by_contra hlt
  have hle4 : A.card ≤ 4 := by omega
  have : A.card * u ≤ 4 * u := Nat.mul_le_mul_right u hle4
  omega

private lemma arcU_minimal_card_le_six {u : Nat} (hu : 2 ≤ u) (A : Finset (Fin (2 * u + 1)))
    (hhit : ∀ s : Fin (2 * u + 1), 2 ≤ (A ∩ arcU u s).card)
    (hmin : ∀ x ∈ A, ∃ s : Fin (2 * u + 1), (A.erase x ∩ arcU u s).card ≤ 1) :
    A.card ≤ 6 := by
  let n := 2 * u + 1
  have hge5 : 5 ≤ A.card := arcU_hitting_card_ge_five hu A hhit
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨x0, hx0⟩
  rcases hmin x0 hx0 with ⟨s0, hs0⟩
  have hcard_s0 : (A ∩ arcU u s0).card = 2 := by
    have hge2 := hhit s0
    have hsub : A ∩ arcU u s0 ⊆ insert x0 (A.erase x0 ∩ arcU u s0) := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyA, hyW⟩
      by_cases hyx : y = x0
      · exact Finset.mem_insert.mpr (Or.inl hyx)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyA⟩, hyW⟩))
    have hc := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le x0 (A.erase x0 ∩ arcU u s0)
    omega
  let shiftBack : Fin n → Fin n := fun x => ⟨(x.val + n - s0.val) % n, Nat.mod_lt _ (by omega)⟩
  let shiftFwd : Fin n → Fin n := fun y => ⟨(s0.val + y.val) % n, Nat.mod_lt _ (by omega)⟩
  have hsb_left : Function.LeftInverse shiftFwd shiftBack := fun x => by
    apply Fin.ext; dsimp [shiftBack, shiftFwd]
    exact add_mod_sub_cancel x.val s0.val x.isLt s0.isLt
  have hsb_right : Function.RightInverse shiftFwd shiftBack := fun y => by
    apply Fin.ext; dsimp [shiftBack, shiftFwd]
    exact sub_mod_add_cancel y.val s0.val y.isLt s0.isLt
  have hsb_inj : Function.Injective shiftBack := hsb_left.injective
  let A' : Finset (Fin n) := A.image shiftBack
  have hA'_card : A'.card = A.card := Finset.card_image_of_injective A hsb_inj
  have harc_shift : ∀ s : Fin n, (arcU u (shiftFwd s)).image shiftBack = arcU u s := by
    intro s
    ext y
    rw [Finset.mem_image]
    simp only [arcU, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨j, hj⟩, rfl⟩
      refine ⟨j, ?_⟩
      have hx : x = shiftFwd ⟨(s.val + j.val) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; rw [hj]; dsimp [shiftFwd]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [hx, hsb_right]
    · rintro ⟨j, hj⟩
      refine ⟨shiftFwd y, ⟨j, ?_⟩, hsb_right y⟩
      dsimp [shiftFwd]
      rw [hj, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hA'_inter : ∀ s : Fin n, (A' ∩ arcU u s).card = (A ∩ arcU u (shiftFwd s)).card := fun s => by
    rw [← harc_shift s, ← image_inter_inj hsb_inj, Finset.card_image_of_injective _ hsb_inj]
  have hA'_zero : (A' ∩ arcU u ⟨0, by omega⟩).card = 2 := by
    rw [hA'_inter]
    have h0 : shiftFwd ⟨0, by omega⟩ = s0 := by
      apply Fin.ext; dsimp [shiftFwd]; rw [Nat.mod_eq_of_lt s0.isLt]
    rw [h0, hcard_s0]
  have hA'_min : ∀ y ∈ A', ∃ s : Fin n, (A'.erase y ∩ arcU u s).card ≤ 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
    rcases hmin x hxA with ⟨s, hs⟩
    refine ⟨shiftBack s, ?_⟩
    have her : A'.erase (shiftBack x) = (A.erase x).image shiftBack := by
      ext z; simp only [A', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hne (congrArg shiftBack h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h => hne (hsb_inj h), a, ha, rfl⟩
    rw [her, ← harc_shift (shiftBack s), hsb_left s, ← image_inter_inj hsb_inj,
      Finset.card_image_of_injective _ hsb_inj]
    exact hs
  have hA'_hit : ∀ s : Fin n, 2 ≤ (A' ∩ arcU u s).card := fun s => by
    rw [hA'_inter]; exact hhit _
  let C : Finset (Fin n) := A' \ arcU u ⟨0, by omega⟩
  have hAC : A'.card = (A' ∩ arcU u ⟨0, by omega⟩).card + C.card := by
    have := Finset.card_sdiff_add_card_inter A' (arcU u ⟨0, by omega⟩)
    dsimp only [C]
    omega
  have hC_ge_u : ∀ x ∈ C, u ≤ x.val := by
    intro x hx
    have hnot : x ∉ arcU u ⟨0, by omega⟩ := (Finset.mem_sdiff.mp hx).2
    by_contra hlt
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x.val, by omega⟩, ?_⟩⟩
    dsimp; rw [zero_add, Nat.mod_eq_of_lt x.isLt]
  have hC_le4 : C.card ≤ 4 := by
    by_contra hgt
    have hge5' : 5 ≤ C.card := by omega
    rcases Finset.exists_subset_card_eq hge5' with ⟨S5, hS5sub, hS5card⟩
    let emb : Fin 5 ↪o Fin n := S5.orderEmbOfFin hS5card
    let c0 := emb ⟨0, by omega⟩
    let c1 := emb ⟨1, by omega⟩
    let c2 := emb ⟨2, by omega⟩
    let c3 := emb ⟨3, by omega⟩
    let c4 := emb ⟨4, by omega⟩
    have hc_mem : c0 ∈ C ∧ c1 ∈ C ∧ c2 ∈ C ∧ c3 ∈ C ∧ c4 ∈ C :=
      ⟨hS5sub (Finset.orderEmbOfFin_mem S5 hS5card _),
       hS5sub (Finset.orderEmbOfFin_mem S5 hS5card _),
       hS5sub (Finset.orderEmbOfFin_mem S5 hS5card _),
       hS5sub (Finset.orderEmbOfFin_mem S5 hS5card _),
       hS5sub (Finset.orderEmbOfFin_mem S5 hS5card _)⟩
    have hc_lt01 : c0.val < c1.val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc_lt12 : c1.val < c2.val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc_lt23 : c2.val < c3.val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc_lt34 : c3.val < c4.val := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hc0_ge : u ≤ c0.val := hC_ge_u c0 hc_mem.1
    have hc4_lt : c4.val < n := c4.isLt
    have hc2_A' : c2 ∈ A' := (Finset.mem_sdiff.mp hc_mem.2.2.1).1
    rcases hA'_min c2 hc2_A' with ⟨s, hs⟩
    by_cases hc2_in : c2 ∈ arcU u s
    · rcases (Finset.mem_filter.mp hc2_in).2 with ⟨j, hj⟩
      have hsL := s.isLt; have hjL := j.isLt
      have hsj_lt : s.val + j.val < n := by
        by_contra hge
        have h1 : s.val + j.val = (s.val + j.val - n) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj
        omega
      rw [Nat.mod_eq_of_lt hsj_lt] at hj
      have hmem_arc : ∀ x : Fin n, s.val ≤ x.val → x.val < s.val + u → x ∈ arcU u s := by
        intro x hx1 hx2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x.val - s.val, by omega⟩, ?_⟩⟩
        dsimp
        have h1 : s.val + (x.val - s.val) = x.val := by omega
        rw [h1, Nat.mod_eq_of_lt x.isLt]
      by_cases hsu : s.val ≤ u
      · have h0in : c0 ∈ A'.erase c2 ∩ arcU u s := Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, (Finset.mem_sdiff.mp hc_mem.1).1⟩,
           hmem_arc c0 (by omega) (by omega)⟩
        have h1in : c1 ∈ A'.erase c2 ∩ arcU u s := Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, (Finset.mem_sdiff.mp hc_mem.2.1).1⟩,
           hmem_arc c1 (by omega) (by omega)⟩
        have hne01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; omega
        have hsub : ({c0, c1} : Finset (Fin n)) ⊆ A'.erase c2 ∩ arcU u s := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne01] at hc
        omega
      · have h3in : c3 ∈ A'.erase c2 ∩ arcU u s := Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, (Finset.mem_sdiff.mp hc_mem.2.2.2.1).1⟩,
           hmem_arc c3 (by omega) (by omega)⟩
        have h4in : c4 ∈ A'.erase c2 ∩ arcU u s := Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; omega, (Finset.mem_sdiff.mp hc_mem.2.2.2.2).1⟩,
           hmem_arc c4 (by omega) (by omega)⟩
        have hne34 : c3 ≠ c4 := fun h => by have := congrArg Fin.val h; omega
        have hsub : ({c3, c4} : Finset (Fin n)) ⊆ A'.erase c2 ∩ arcU u s := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne34] at hc
        omega
    · have heq : A'.erase c2 ∩ arcU u s = A' ∩ arcU u s := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hzA⟩, hzW⟩; exact ⟨hzA, hzW⟩
        · rintro ⟨hzA, hzW⟩; exact ⟨⟨fun h => hc2_in (h ▸ hzW), hzA⟩, hzW⟩
      rw [heq] at hs
      have hge2 := hA'_hit s
      omega
  omega

private lemma exists_minimal_six_arcU {u : Nat} (hu : 4 ≤ u) :
    ∃ A : Finset (Fin (2 * u + 1)),
      A.card = 6 ∧
      (∀ s : Fin (2 * u + 1), 2 ≤ (A ∩ arcU u s).card) ∧
      (∀ x ∈ A, ∃ s : Fin (2 * u + 1), (A.erase x ∩ arcU u s).card ≤ 1) := by
  let n := 2 * u + 1
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨u - 1, by omega⟩
  let a3 : Fin n := ⟨u, by omega⟩
  let a4 : Fin n := ⟨2 * u - 2, by omega⟩
  let a5 : Fin n := ⟨2 * u - 1, by omega⟩
  let A : Finset (Fin n) := {a0, a1, a2, a3, a4, a5}
  have hcard : A.card = 6 := by
    have h01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h03 : a0 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a0, a3] at this; omega
    have h04 : a0 ≠ a4 := fun h => by have := congrArg Fin.val h; dsimp [a0, a4] at this; omega
    have h05 : a0 ≠ a5 := fun h => by have := congrArg Fin.val h; dsimp [a0, a5] at this; omega
    have h12 : a1 ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have h13 : a1 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a1, a3] at this; omega
    have h14 : a1 ≠ a4 := fun h => by have := congrArg Fin.val h; dsimp [a1, a4] at this; omega
    have h15 : a1 ≠ a5 := fun h => by have := congrArg Fin.val h; dsimp [a1, a5] at this; omega
    have h23 : a2 ≠ a3 := fun h => by have := congrArg Fin.val h; dsimp [a2, a3] at this; omega
    have h24 : a2 ≠ a4 := fun h => by have := congrArg Fin.val h; dsimp [a2, a4] at this; omega
    have h25 : a2 ≠ a5 := fun h => by have := congrArg Fin.val h; dsimp [a2, a5] at this; omega
    have h34 : a3 ≠ a4 := fun h => by have := congrArg Fin.val h; dsimp [a3, a4] at this; omega
    have h35 : a3 ≠ a5 := fun h => by have := congrArg Fin.val h; dsimp [a3, a5] at this; omega
    have h45 : a4 ≠ a5 := fun h => by have := congrArg Fin.val h; dsimp [a4, a5] at this; omega
    simp [A, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hmem_arc_lin : ∀ (s x : Fin n), s.val ≤ x.val → x.val < s.val + u → x ∈ arcU u s := by
    intro s x h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x.val - s.val, by omega⟩, ?_⟩⟩
    dsimp
    have : s.val + (x.val - s.val) = x.val := by omega
    rw [this, Nat.mod_eq_of_lt x.isLt]
  have hmem_arc_wrap : ∀ (s x : Fin n), x.val + n < s.val + u → x ∈ arcU u s := by
    intro s x h1
    have hs := s.isLt; have hx := x.isLt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x.val + n - s.val, by omega⟩, ?_⟩⟩
    dsimp
    have : s.val + (x.val + n - s.val) = x.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hpair_ge2 : ∀ (s x y : Fin n), x ≠ y → x ∈ A → y ∈ A → x ∈ arcU u s → y ∈ arcU u s →
      2 ≤ (A ∩ arcU u s).card := by
    intro s x y hne hxA hyA hxW hyW
    have hsub : ({x, y} : Finset (Fin n)) ⊆ A ∩ arcU u s := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxW⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyW⟩
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hc
  refine ⟨A, hcard, ?_, ?_⟩
  · intro s
    have hs := s.isLt
    by_cases h0 : s.val = 0
    · exact hpair_ge2 s a0 a1 (fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega)
        (by simp [A]) (by simp [A])
        (hmem_arc_lin s a0 (by dsimp [a0]; omega) (by dsimp [a0]; omega))
        (hmem_arc_lin s a1 (by dsimp [a1]; omega) (by dsimp [a1]; omega))
    · by_cases h1 : s.val ≤ u - 1
      · exact hpair_ge2 s a2 a3 (fun h => by have := congrArg Fin.val h; dsimp [a2, a3] at this; omega)
          (by simp [A]) (by simp [A])
          (hmem_arc_lin s a2 (by dsimp [a2]; omega) (by dsimp [a2]; omega))
          (hmem_arc_lin s a3 (by dsimp [a3]; omega) (by dsimp [a3]; omega))
      · by_cases h2 : s.val = u
        · exact hpair_ge2 s a3 a4 (fun h => by have := congrArg Fin.val h; dsimp [a3, a4] at this; omega)
            (by simp [A]) (by simp [A])
            (hmem_arc_lin s a3 (by dsimp [a3]; omega) (by dsimp [a3]; omega))
            (hmem_arc_lin s a4 (by dsimp [a4]; omega) (by dsimp [a4]; omega))
        · by_cases h3 : s.val ≤ 2 * u - 2
          · exact hpair_ge2 s a4 a5 (fun h => by have := congrArg Fin.val h; dsimp [a4, a5] at this; omega)
              (by simp [A]) (by simp [A])
              (hmem_arc_lin s a4 (by dsimp [a4]; omega) (by dsimp [a4]; omega))
              (hmem_arc_lin s a5 (by dsimp [a5]; omega) (by dsimp [a5]; omega))
          · exact hpair_ge2 s a0 a1 (fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega)
              (by simp [A]) (by simp [A])
              (hmem_arc_wrap s a0 (by dsimp [a0, n]; omega))
              (hmem_arc_wrap s a1 (by dsimp [a1, n]; omega))
  · have hnot_arc : ∀ (s x : Fin n), (∀ j : Nat, j < u → x.val ≠ (s.val + j) % n) → x ∉ arcU u s := by
      intro s x h hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨j, hj⟩
      exact h j.val j.isLt hj
    have hmod_ne : ∀ (sv j xv : Nat), sv < n → j < u → xv < n →
        (sv + j < n → xv ≠ sv + j) → (n ≤ sv + j → xv ≠ sv + j - n) → xv ≠ (sv + j) % n := by
      intro sv j xv _ _ _ h1 h2
      by_cases hlt : sv + j < n
      · rw [Nat.mod_eq_of_lt hlt]; exact h1 hlt
      · have he : sv + j = (sv + j - n) + n := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact h2 (by omega)
    have hI0 : A ∩ arcU u ⟨2 * u, by omega⟩ ⊆ {a0, a1} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hnot_arc ⟨2 * u, by omega⟩ a2 (fun j hj =>
          hmod_ne (2 * u) j a2.val (by omega) hj a2.isLt (by dsimp [a2, n]; omega) (by dsimp [a2, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨2 * u, by omega⟩ a3 (fun j hj =>
          hmod_ne (2 * u) j a3.val (by omega) hj a3.isLt (by dsimp [a3, n]; omega) (by dsimp [a3, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨2 * u, by omega⟩ a4 (fun j hj =>
          hmod_ne (2 * u) j a4.val (by omega) hj a4.isLt (by dsimp [a4, n]; omega) (by dsimp [a4, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨2 * u, by omega⟩ a5 (fun j hj =>
          hmod_ne (2 * u) j a5.val (by omega) hj a5.isLt (by dsimp [a5, n]; omega) (by dsimp [a5, n]; omega)) hxW)
    have hI1 : A ∩ arcU u ⟨2, by omega⟩ ⊆ {a2, a3} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnot_arc ⟨2, by omega⟩ a0 (fun j hj =>
          hmod_ne 2 j a0.val (by omega) hj a0.isLt (by dsimp [a0, n]; omega) (by dsimp [a0, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨2, by omega⟩ a1 (fun j hj =>
          hmod_ne 2 j a1.val (by omega) hj a1.isLt (by dsimp [a1, n]; omega) (by dsimp [a1, n]; omega)) hxW)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hnot_arc ⟨2, by omega⟩ a4 (fun j hj =>
          hmod_ne 2 j a4.val (by omega) hj a4.isLt (by dsimp [a4, n]; omega) (by dsimp [a4, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨2, by omega⟩ a5 (fun j hj =>
          hmod_ne 2 j a5.val (by omega) hj a5.isLt (by dsimp [a5, n]; omega) (by dsimp [a5, n]; omega)) hxW)
    have hI2 : A ∩ arcU u ⟨u + 1, by omega⟩ ⊆ {a4, a5} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnot_arc ⟨u + 1, by omega⟩ a0 (fun j hj =>
          hmod_ne (u + 1) j a0.val (by omega) hj a0.isLt (by dsimp [a0, n]; omega) (by dsimp [a0, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨u + 1, by omega⟩ a1 (fun j hj =>
          hmod_ne (u + 1) j a1.val (by omega) hj a1.isLt (by dsimp [a1, n]; omega) (by dsimp [a1, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨u + 1, by omega⟩ a2 (fun j hj =>
          hmod_ne (u + 1) j a2.val (by omega) hj a2.isLt (by dsimp [a2, n]; omega) (by dsimp [a2, n]; omega)) hxW)
      · exact False.elim (hnot_arc ⟨u + 1, by omega⟩ a3 (fun j hj =>
          hmod_ne (u + 1) j a3.val (by omega) hj a3.isLt (by dsimp [a3, n]; omega) (by dsimp [a3, n]; omega)) hxW)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have her_le1 : ∀ (s p q : Fin n), A ∩ arcU u s ⊆ {p, q} →
        (A.erase p ∩ arcU u s).card ≤ 1 ∧ (A.erase q ∩ arcU u s).card ≤ 1 := by
      intro s p q hsub
      constructor
      · have h1 : A.erase p ∩ arcU u s ⊆ {q} := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hze, hzW⟩
          rcases Finset.mem_erase.mp hze with ⟨hzp, hzA⟩
          have := hsub (Finset.mem_inter.mpr ⟨hzA, hzW⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_left hzp
        have := Finset.card_le_card h1
        simpa using this
      · have h1 : A.erase q ∩ arcU u s ⊆ {p} := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hze, hzW⟩
          rcases Finset.mem_erase.mp hze with ⟨hzq, hzA⟩
          have := hsub (Finset.mem_inter.mpr ⟨hzA, hzW⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact this.resolve_right hzq
        have := Finset.card_le_card h1
        simpa using this
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2 * u, by omega⟩, (her_le1 _ _ _ hI0).1⟩
    · exact ⟨⟨2 * u, by omega⟩, (her_le1 _ _ _ hI0).2⟩
    · exact ⟨⟨2, by omega⟩, (her_le1 _ _ _ hI1).1⟩
    · exact ⟨⟨2, by omega⟩, (her_le1 _ _ _ hI1).2⟩
    · exact ⟨⟨u + 1, by omega⟩, (her_le1 _ _ _ hI2).1⟩
    · exact ⟨⟨u + 1, by omega⟩, (her_le1 _ _ _ hI2).2⟩

private lemma windowG_blocking_iff_cert {u : Nat} (hu : 2 ≤ u) (H : Finset (Fin (2 * u + 1))) :
    (∀ t : Fin (2 * u + 1), 2 ≤ (H ∩ windowG t).card) ↔
    ∃ B ∈ H.powerset, (B.card = 5 ∨ B.card = 6) ∧ ∀ t : Fin (2 * u + 1), 2 ≤ (B ∩ windowG t).card := by
  constructor
  · intro hblock
    classical
    let ℱ : Finset (Finset (Fin (2 * u + 1))) :=
      H.powerset.filter fun B => ∀ t : Fin (2 * u + 1), 2 ≤ (B ∩ windowG t).card
    have hne : ℱ.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hblock⟩⟩
    rcases Finset.exists_min_image ℱ Finset.card hne with ⟨B, hBmem, hBmin⟩
    rcases Finset.mem_filter.mp hBmem with ⟨hBpow, hBblock⟩
    have hBsub : B ⊆ H := Finset.mem_powerset.mp hBpow
    have hB_min_er : ∀ x ∈ B, ∃ t : Fin (2 * u + 1), (B.erase x ∩ windowG t).card ≤ 1 := by
      intro x hx
      by_contra hno
      push Not at hno
      have hge2 : ∀ t : Fin (2 * u + 1), 2 ≤ (B.erase x ∩ windowG t).card := fun t => by
        have := hno t; omega
      have her_mem : B.erase x ∈ ℱ := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset x B) hBsub), hge2⟩
      have hle := hBmin (B.erase x) her_mem
      have hlt : (B.erase x).card < B.card := Finset.card_erase_lt_of_mem hx
      omega
    let A := B.image (stepTwo u).symm
    have hA_card : A.card = B.card := Finset.card_image_of_injective B (stepTwo u).symm.injective
    have hA_hit : ∀ s : Fin (2 * u + 1), 2 ≤ (A ∩ arcU u s).card := fun s => by
      rw [← card_inter_windowG_eq_arcU u B s]; exact hBblock _
    have hA_min : ∀ y ∈ A, ∃ s : Fin (2 * u + 1), (A.erase y ∩ arcU u s).card ≤ 1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxB, rfl⟩
      rcases hB_min_er x hxB with ⟨t, ht⟩
      refine ⟨(stepTwo u).symm t, ?_⟩
      have her : A.erase ((stepTwo u).symm x) = (B.erase x).image (stepTwo u).symm := by
        ext z; simp only [A, Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, a, ha, rfl⟩
          exact ⟨a, ⟨fun h => hne (congrArg (stepTwo u).symm h), ha⟩, rfl⟩
        · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
          exact ⟨fun h => hne ((stepTwo u).symm.injective h), a, ha, rfl⟩
      rw [her, ← card_inter_windowG_eq_arcU u (B.erase x), Equiv.apply_symm_apply]
      exact ht
    have hge5 := arcU_hitting_card_ge_five hu A hA_hit
    have hle6 := arcU_minimal_card_le_six hu A hA_hit hA_min
    refine ⟨B, hBpow, by omega, hBblock⟩
  · rintro ⟨B, hBpow, _, hBblock⟩ t
    have hsub : B ∩ windowG t ⊆ H ∩ windowG t :=
      Finset.inter_subset_inter (Finset.mem_powerset.mp hBpow) (Finset.Subset.refl _)
    exact le_trans (hBblock t) (Finset.card_le_card hsub)

private lemma exists_minimal_six_windowG {u : Nat} (hu : 4 ≤ u) :
    ∃ H : Finset (Fin (2 * u + 1)),
      H.card = 6 ∧
      (∀ t : Fin (2 * u + 1), 2 ≤ (H ∩ windowG t).card) ∧
      (∀ x ∈ H, ∃ t : Fin (2 * u + 1), (H.erase x ∩ windowG t).card ≤ 1) := by
  rcases exists_minimal_six_arcU hu with ⟨A, hAcard, hAhit, hAmin⟩
  let H := A.image (stepTwo u)
  have hH_im : H.image (stepTwo u).symm = A := by
    dsimp [H]; rw [Finset.image_image]; ext x; simp
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective A (stepTwo u).injective, hAcard]
  · intro t
    have ht : t = stepTwo u ((stepTwo u).symm t) := (Equiv.apply_symm_apply _ _).symm
    rw [ht, card_inter_windowG_eq_arcU u H, hH_im]
    exact hAhit _
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyA, rfl⟩
    rcases hAmin y hyA with ⟨s, hs⟩
    refine ⟨stepTwo u s, ?_⟩
    have her : (H.erase (stepTwo u y)).image (stepTwo u).symm = A.erase y := by
      ext z; simp only [H, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨w, ⟨hne, a, ha, rfl⟩, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact ⟨fun h => hne (congrArg (stepTwo u) h), ha⟩
      · rintro ⟨hne, hzA⟩
        exact ⟨stepTwo u z, ⟨fun h => hne ((stepTwo u).injective h), z, hzA, rfl⟩,
          Equiv.symm_apply_apply _ _⟩
    rw [card_inter_windowG_eq_arcU u (H.erase (stepTwo u y)) s, her]
    exact hs

private theorem main_proof :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (u k : Nat), 2 ≤ u → 0 < k →
  let n := 2*u+1
  let r := 2*k+1
  let h := (r*n+1)/2
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun H : Col => ∃ P : Fin h → Col,
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ H then 0 else 1)) ∧
    ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  let window := fun t : Fin n => Finset.univ.filter (fun x : Fin n =>
    ∃ j : Fin u, x.val = (t.val+2*j.val) % n)
  (∀ H : Col, ¬ works H ↔ ∃ B ∈ H.powerset,
    (B.card = 5 ∨ B.card = 6) ∧ ∀ t, 2 ≤ (B ∩ window t).card) ∧
  (9 ≤ n → ∃ H : Col, H.card = 6 ∧ ¬ works H ∧ ∀ x ∈ H, works (H.erase x)) := by
  intro u k hu hk n r h Col shift works window
  have hshift_eq : ∀ U : Col, shift U = shiftG U := fun U => by
    ext x; simp [shift, shiftG, n]
  have hwindow_eq : ∀ t : Fin n, window t = windowG t := fun t => by
    ext x; simp [window, windowG, n]
  have hworks_iff : ∀ H : Col, works H ↔ worksG u k H := by
    intro H
    dsimp only [works, worksG]
    constructor
    · rintro ⟨P, h1, h2, h3⟩
      refine ⟨P, fun j => ?_, fun x => ?_, fun U hne hnu => ?_⟩
      · convert h1 j using 2
        ext y; simp only [hshift_eq]
        rw [Finset.mem_sdiff, @Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b))]
      · convert h2 x using 2
        · ext j; simp
        · by_cases hH : x ∈ H <;> simp [hH]
      · convert h3 U hne hnu using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply iff_of_eq
        refine congrArg₂ (fun (a b : Finset (Fin n)) => a.card % 2 ≠ b.card % 2) ?_ ?_
        · ext y; rw [Finset.mem_inter, @Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b))]
        · rw [hshift_eq]; ext y; rw [Finset.mem_inter, @Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b))]
    · rintro ⟨P, h1, h2, h3⟩
      refine ⟨P, fun j => ?_, fun x => ?_, fun U hne hnu => ?_⟩
      · convert h1 j using 2
        ext y; simp only [hshift_eq]
        rw [@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_sdiff]
      · convert h2 x using 2
        · ext j; simp
        · by_cases hH : x ∈ H <;> simp [hH]
      · convert h3 U hne hnu using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply iff_of_eq
        refine congrArg₂ (fun (a b : Finset (Fin n)) => a.card % 2 ≠ b.card % 2) ?_ ?_
        · ext y; rw [@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_inter]
        · rw [hshift_eq]; ext y; rw [@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_inter]
  constructor
  · intro H
    rw [hworks_iff H, worksG_iff_exists_window_le_one hu hk H]
    have hnot : (¬ ∃ t : Fin (2 * u + 1), (H ∩ windowG t).card ≤ 1) ↔
        ∀ t : Fin (2 * u + 1), 2 ≤ (H ∩ windowG t).card := by
      constructor
      · intro h0 t; push Not at h0; have := h0 t; omega
      · intro h0 ⟨t, ht⟩; have := h0 t; omega
    rw [hnot, windowG_blocking_iff_cert hu H]
    refine ⟨fun ⟨B, hBp, hBc, hBb⟩ => ⟨B, hBp, hBc, fun t => ?_⟩,
            fun ⟨B, hBp, hBc, hBb⟩ => ⟨B, hBp, hBc, fun t => ?_⟩⟩
    · convert hBb t using 2; rw [hwindow_eq]; ext y; simp only [Finset.mem_inter]
    · convert hBb t using 2; rw [hwindow_eq]; ext y; simp only [Finset.mem_inter]
  · intro h9
    have hu4 : 4 ≤ u := by dsimp [n] at h9; omega
    rcases exists_minimal_six_windowG hu4 with ⟨H, hHcard, hHblock, hHmin⟩
    refine ⟨H, hHcard, ?_, fun x hx => ?_⟩
    · rw [hworks_iff H, worksG_iff_exists_window_le_one hu hk H]
      rintro ⟨t, ht⟩
      have := hHblock t
      omega
    · rw [hworks_iff, worksG_iff_exists_window_le_one hu hk]
      rcases hHmin x hx with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      convert ht using 2
      ext y; simp only [Finset.mem_inter, Finset.mem_erase, and_assoc]

end PEqualNP.Outside.L_lib_1885_aux

theorem PEqualNP.Outside.L_lib_1885 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (u k : Nat), 2 ≤ u → 0 < k →
  let n := 2*u+1
  let r := 2*k+1
  let h := (r*n+1)/2
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let works := fun H : Col => ∃ P : Fin h → Col,
    (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ H then 0 else 1)) ∧
    ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
      r ≤ (Finset.univ.filter (fun j =>
        (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  let window := fun t : Fin n => Finset.univ.filter (fun x : Fin n =>
    ∃ j : Fin u, x.val = (t.val+2*j.val) % n)
  (∀ H : Col, ¬ works H ↔ ∃ B ∈ H.powerset,
    (B.card = 5 ∨ B.card = 6) ∧ ∀ t, 2 ≤ (B ∩ window t).card) ∧
  (9 ≤ n → ∃ H : Col, H.card = 6 ∧ ¬ works H ∧ ∀ x ∈ H, works (H.erase x)) := by
  exact PEqualNP.Outside.L_lib_1885_aux.main_proof
