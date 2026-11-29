import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2431_aux

private def allHist : Nat → Finset (List Bool)
  | 0 => ∅
  | h + 1 => insert [] ((allHist h).image (List.cons false) ∪ (allHist h).image (List.cons true))

private lemma mem_allHist (h : Nat) (l : List Bool) : l ∈ allHist h ↔ l.length < h := by
  induction h generalizing l with
  | zero => simp [allHist]
  | succ h ih =>
    simp only [allHist, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    cases l with
    | nil => simp
    | cons b t =>
      cases b <;> simp [ih]

private lemma card_allHist (h : Nat) : (allHist h).card = 2 ^ h - 1 := by
  induction h with
  | zero => simp [allHist]
  | succ h ih =>
    have hnot : ([] : List Bool) ∉ (allHist h).image (List.cons false) ∪ (allHist h).image (List.cons true) := by
      simp
    have hdisj : Disjoint ((allHist h).image (List.cons false)) ((allHist h).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp h2
      cases heq
    have h1 : ((allHist h).image (List.cons false)).card = (allHist h).card :=
      Finset.card_image_of_injective _ (fun _ _ heq => (List.cons.inj heq).2)
    have h2 : ((allHist h).image (List.cons true)).card = (allHist h).card :=
      Finset.card_image_of_injective _ (fun _ _ heq => (List.cons.inj heq).2)
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    simp only [allHist]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, h1, h2, ih]
    rw [Nat.pow_succ]
    omega

private lemma ideal_path_exists_iff {n h : Nat} (P : List Bool → Fin n × Fin n) (y : Fin h → Bool) :
    (∃ I : Finset (Fin n × Fin n),
      (∀ x u : Fin n × Fin n, x.1 ≤ u.1 → x.2 ≤ u.2 → u ∈ I → x ∈ I) ∧
      (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ I))) ↔
    (∀ i j : Fin h, y i = false → y j = true →
      ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
         (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2)) := by
  let q : Fin h → Fin n × Fin n := fun i => P ((List.ofFn y).take i.val)
  constructor
  · rintro ⟨I, hideal, hpath⟩ i j hfi htj ⟨h1, h2⟩
    have hqi : q i ∉ I := by
      have hi := hpath i; rw [hfi] at hi; exact of_decide_eq_false hi.symm
    have hqj : q j ∈ I := by
      have hj := hpath j; rw [htj] at hj; exact of_decide_eq_true hj.symm
    exact hqi (hideal (q i) (q j) h1 h2 hqj)
  · intro hcons
    let Imin : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun x : Fin n × Fin n => ∃ j : Fin h, y j = true ∧ x.1 ≤ (q j).1 ∧ x.2 ≤ (q j).2)
    refine ⟨Imin, ?_, ?_⟩
    · intro x u h1 h2 hu
      simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨j, htj, hu1, hu2⟩ := hu
      exact ⟨j, htj, le_trans h1 hu1, le_trans h2 hu2⟩
    · intro i
      cases hy : y i
      · symm; rw [decide_eq_false_iff_not]
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨j, htj, h1, h2⟩
        exact hcons i j hy htj ⟨h1, h2⟩
      · symm; rw [decide_eq_true_iff]
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hy, le_refl _, le_refl _⟩

private lemma varying_cells_eq {n h : Nat} (P : List Bool → Fin n × Fin n)
    (I : Finset (Fin n × Fin n))
    (hI : ∀ x u : Fin n × Fin n, x.1 ≤ u.1 → x.2 ≤ u.2 → u ∈ I → x ∈ I)
    (y : Fin h → Bool)
    (hpath : ∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ I))
    (d : DecidablePred (fun x : Fin n × Fin n =>
      ∃ J : Finset (Fin n × Fin n),
        (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
        (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ J)) ∧
        ¬ (x ∈ I ↔ x ∈ J))) :
    let q : Fin h → Fin n × Fin n := fun i => P ((List.ofFn y).take i.val)
    @Finset.filter (Fin n × Fin n) (fun x : Fin n × Fin n =>
      ∃ J : Finset (Fin n × Fin n),
        (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
        (∀ i : Fin h, y i = decide (q i ∈ J)) ∧
        ¬ (x ∈ I ↔ x ∈ J)) d Finset.univ =
    Finset.univ.filter (fun x : Fin n × Fin n =>
      ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (q i).1 ∧ x.2 ≤ (q i).2)) ∧
                   (y i = false → ¬ ((q i).1 ≤ x.1 ∧ (q i).2 ≤ x.2))) := by
  intro q
  have hcons : ∀ i j : Fin h, y i = false → y j = true →
      ¬ ((q i).1 ≤ (q j).1 ∧ (q i).2 ≤ (q j).2) :=
    (ideal_path_exists_iff P y).mp ⟨I, hI, hpath⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ, hpJ, hdiff⟩ i
    constructor
    · rintro hti ⟨h1, h2⟩
      have hqiI : q i ∈ I := of_decide_eq_true (by rw [← hpath i, hti])
      have hqiJ : q i ∈ J := of_decide_eq_true (by rw [← hpJ i, hti])
      exact hdiff ⟨fun _ => hJ x (q i) h1 h2 hqiJ, fun _ => hI x (q i) h1 h2 hqiI⟩
    · rintro hfi ⟨h1, h2⟩
      have hqiI : q i ∉ I := of_decide_eq_false (by rw [← hpath i, hfi])
      have hqiJ : q i ∉ J := of_decide_eq_false (by rw [← hpJ i, hfi])
      exact hdiff ⟨fun hxI => (hqiI (hI (q i) x h1 h2 hxI)).elim,
        fun hxJ => (hqiJ (hJ (q i) x h1 h2 hxJ)).elim⟩
  · intro hv
    by_cases hxI : x ∈ I
    · let Imin : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun u : Fin n × Fin n => ∃ j : Fin h, y j = true ∧ u.1 ≤ (q j).1 ∧ u.2 ≤ (q j).2)
      refine ⟨Imin, ?_, ?_, ?_⟩
      · intro a b h1 h2 hb
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        obtain ⟨j, htj, hb1, hb2⟩ := hb
        exact ⟨j, htj, le_trans h1 hb1, le_trans h2 hb2⟩
      · intro i
        cases hy : y i
        · symm; rw [decide_eq_false_iff_not]
          simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨j, htj, h1, h2⟩; exact hcons i j hy htj ⟨h1, h2⟩
        · symm; rw [decide_eq_true_iff]
          simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hy, le_refl _, le_refl _⟩
      · intro hiff
        have hxMin := hiff.mp hxI
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hxMin
        obtain ⟨j, htj, h1, h2⟩ := hxMin
        exact (hv j).1 htj ⟨h1, h2⟩
    · let Imax : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun u : Fin n × Fin n => ∀ j : Fin h, y j = false → ¬ ((q j).1 ≤ u.1 ∧ (q j).2 ≤ u.2))
      refine ⟨Imax, ?_, ?_, ?_⟩
      · intro a b h1 h2 hb
        simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro j hfj ⟨ha1, ha2⟩
        exact hb j hfj ⟨le_trans ha1 h1, le_trans ha2 h2⟩
      · intro i
        cases hy : y i
        · symm; rw [decide_eq_false_iff_not]
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hall; exact hall i hy ⟨le_refl _, le_refl _⟩
        · symm; rw [decide_eq_true_iff]
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hfj ⟨h1, h2⟩; exact hcons j i hfj hy ⟨h1, h2⟩
      · intro hiff
        have hxMax : x ∈ Imax := by
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun j hfj => (hv j).2 hfj
        exact hxI (hiff.mpr hxMax)

private lemma nat_sum_le_iff_real {m : Nat} (P : Fin m → Fin m → Prop) [∀ a b, Decidable (P a b)]
    (r c : Fin m → Nat) (q : Nat) :
    (∑ a : Fin m, ∑ b : Fin m, if P a b then (r a : ℝ) * (c b : ℝ) else 0) ≤ (q : ℝ) ↔
    (∑ a : Fin m, ∑ b : Fin m, if P a b then r a * c b else 0) ≤ q := by
  have heq : (∑ a : Fin m, ∑ b : Fin m, if P a b then (r a : ℝ) * (c b : ℝ) else 0) =
      ((∑ a : Fin m, ∑ b : Fin m, if P a b then r a * c b else 0 : Nat) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp
  rw [heq]
  exact Nat.cast_le

private def bandOf {n k : Nat} (f : Fin k ↪o Fin n) (x : Fin n) : Fin (2 * k + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin k => f j < x)).card +
   (Finset.univ.filter (fun j : Fin k => f j ≤ x)).card, by
    have h1 : (Finset.univ.filter (fun j : Fin k => f j < x)).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    have h2 : (Finset.univ.filter (fun j : Fin k => f j ≤ x)).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    omega⟩

private lemma band_from_emb {n k : Nat} (f : Fin k ↪o Fin n) :
    (∀ x : Fin n, ∀ j : Fin k, x ≤ f j ↔ (bandOf f x).val ≤ 2 * j.val + 1) ∧
    (∀ x : Fin n, ∀ j : Fin k, f j ≤ x ↔ 2 * j.val + 1 ≤ (bandOf f x).val) ∧
    (∀ j : Fin k, (bandOf f (f j)).val = 2 * j.val + 1) := by
  let bFun := bandOf f
  have hlt_le : ∀ x : Fin n, ∀ j : Fin k, x ≤ f j →
      (Finset.univ.filter (fun t : Fin k => f t < x)).card ≤ j.val ∧
      (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card ≤ j.val + 1 := by
    intro x j hxj
    constructor
    · have hsub : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
          Finset.univ.filter (fun t : Fin k => t.val < j.val) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hlt : f t < f j := lt_of_lt_of_le ht hxj
        exact f.lt_iff_lt.mp hlt
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
        let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    · have hsub : Finset.univ.filter (fun t : Fin k => f t ≤ x) ⊆
          Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hle : f t ≤ f j := le_trans ht hxj
        have htlt : t ≤ j := f.le_iff_le.mp hle
        exact Nat.lt_succ_of_le htlt
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
        let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  have hgt_ge : ∀ x : Fin n, ∀ j : Fin k, f j < x →
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t < x)).card ∧
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card := by
    intro x j hfj
    have hsub1 : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) ⊆
        Finset.univ.filter (fun t : Fin k => f t < x) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hle : t ≤ j := Nat.le_of_lt_succ ht
      exact lt_of_le_of_lt (f.le_iff_le.mpr hle) hfj
    have hsub2 : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
        Finset.univ.filter (fun t : Fin k => f t ≤ x) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp ht).2⟩
    have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
      let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
      have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩; exact u.isLt
      rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
      simp
    have h1 := le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub1)
    exact ⟨h1, le_trans h1 (Finset.card_le_card hsub2)⟩
  have hge_ge : ∀ x : Fin n, ∀ j : Fin k, f j ≤ x →
      j.val ≤ (Finset.univ.filter (fun t : Fin k => f t < x)).card ∧
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card := by
    intro x j hfj
    constructor
    · have hsub : Finset.univ.filter (fun t : Fin k => t.val < j.val) ⊆
          Finset.univ.filter (fun t : Fin k => f t < x) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact lt_of_lt_of_le (f.lt_iff_lt.mpr ht) hfj
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
        let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
    · have hsub : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) ⊆
          Finset.univ.filter (fun t : Fin k => f t ≤ x) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact le_trans (f.le_iff_le.mpr (Nat.le_of_lt_succ ht)) hfj
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
        let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
  have hlt_lt : ∀ x : Fin n, ∀ j : Fin k, x < f j →
      (Finset.univ.filter (fun t : Fin k => f t < x)).card ≤ j.val ∧
      (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card ≤ j.val := by
    intro x j hxj
    have hsub : Finset.univ.filter (fun t : Fin k => f t ≤ x) ⊆
        Finset.univ.filter (fun t : Fin k => t.val < j.val) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact f.lt_iff_lt.mp (lt_of_le_of_lt ht hxj)
    have hsub0 : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
        Finset.univ.filter (fun t : Fin k => f t ≤ x) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp ht).2⟩
    have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
      let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
      have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩; exact u.isLt
      rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
      simp
    have h2 := le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    exact ⟨le_trans (Finset.card_le_card hsub0) h2, h2⟩
  have hle_iff : ∀ x : Fin n, ∀ j : Fin k, x ≤ f j ↔ (bFun x).val ≤ 2 * j.val + 1 := by
    intro x j
    constructor
    · intro h; obtain ⟨h1, h2⟩ := hlt_le x j h; dsimp [bFun, bandOf]; omega
    · intro h; by_contra hgt; push Not at hgt
      obtain ⟨h1, h2⟩ := hgt_ge x j hgt; dsimp [bFun, bandOf] at h; omega
  have hge_iff : ∀ x : Fin n, ∀ j : Fin k, f j ≤ x ↔ 2 * j.val + 1 ≤ (bFun x).val := by
    intro x j
    constructor
    · intro h; obtain ⟨h1, h2⟩ := hge_ge x j h; dsimp [bFun, bandOf]; omega
    · intro h; by_contra hlt; push Not at hlt
      obtain ⟨h1, h2⟩ := hlt_lt x j hlt; dsimp [bFun, bandOf] at h; omega
  refine ⟨hle_iff, hge_iff, fun j => ?_⟩
  have h1 := (hle_iff (f j) j).mp (le_refl _)
  have h2 := (hge_iff (f j) j).mp (le_refl _)
  dsimp [bFun] at h1 h2
  omega

private lemma expand_from_good {n k : Nat} (v : Fin (2 * k + 1) → Nat)
    (hsum : (∑ i : Fin (2 * k + 1), v i) = n)
    (hodd : ∀ i : Fin (2 * k + 1), i.val % 2 = 1 → v i = 1) :
    ∃ (bFun : Fin n → Fin (2 * k + 1)) (pt : Fin k → Fin n),
      (∀ a : Fin (2 * k + 1), (Finset.univ.filter (fun x : Fin n => bFun x = a)).card = v a) ∧
      (∀ x : Fin n, ∀ j : Fin k, x ≤ pt j ↔ (bFun x).val ≤ 2 * j.val + 1) ∧
      (∀ x : Fin n, ∀ j : Fin k, pt j ≤ x ↔ 2 * j.val + 1 ≤ (bFun x).val) ∧
      (∀ j : Fin k, (bFun (pt j)).val = 2 * j.val + 1) := by
  let off : Fin (2 * k + 1) → Nat := fun a =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val), v i
  have hoff_step : ∀ a : Fin (2 * k + 1), ∀ b : Fin (2 * k + 1), a.val < b.val →
      off a + v a ≤ off b := by
    intro a b hab
    have hsub : insert a (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val)) ⊆
        Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < b.val) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hlt; exact hab; exact lt_trans hlt hab
    have hnot : a ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) := by simp
    have hle := Finset.sum_le_sum_of_subset hsub (f := v)
    rw [Finset.sum_insert hnot] at hle
    dsimp [off]; omega
  have hoff_le_n : ∀ a : Fin (2 * k + 1), off a + v a ≤ n := by
    intro a
    have hsub : insert a (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : a ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) := by simp
    have hle := Finset.sum_le_sum_of_subset hsub (f := v)
    rw [Finset.sum_insert hnot, hsum] at hle
    dsimp [off]; omega
  have hex_band : ∀ x : Fin n, ∃ a : Fin (2 * k + 1), off a ≤ x.val ∧ x.val < off a + v a := by
    intro x
    let S : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun a => x.val < off a + v a)
    have hS_ne : S.Nonempty := by
      refine ⟨Fin.last (2 * k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have htot : off (Fin.last (2 * k)) + v (Fin.last (2 * k)) = n := by
        have hnot : Fin.last (2 * k) ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < 2 * k) := by
          simp [Fin.last]
        have hall : insert (Fin.last (2 * k))
            (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < 2 * k)) = Finset.univ := by
          ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.last, Fin.ext_iff]
          have := i.isLt; omega
        dsimp [off]
        rw [add_comm, ← Finset.sum_insert hnot, hall, hsum]
      rw [htot]; exact x.isLt
    let a := S.min' hS_ne
    have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have ha_lt : x.val < off a + v a := (Finset.mem_filter.mp ha_mem).2
    have ha_ge : off a ≤ x.val := by
      by_cases ha0 : a.val = 0
      · have hemp : Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) = ∅ := by
          ext i; simp [ha0]
        dsimp [off]; rw [hemp, Finset.sum_empty]; omega
      · let prev : Fin (2 * k + 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
        have hprev_lt : prev < a := by change a.val - 1 < a.val; omega
        have hprev_not : prev ∉ S := fun hm => not_le_of_gt hprev_lt (Finset.min'_le S prev hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
        have heq : off a = off prev + v prev := by
          have hnot : prev ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < prev.val) := by simp
          have hset : Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) =
              insert prev (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < prev.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, prev]; omega
          dsimp [off]; rw [hset, Finset.sum_insert hnot]; ring
        omega
    exact ⟨a, ha_ge, ha_lt⟩
  have hband_uniq : ∀ (x : Fin n) (a1 a2 : Fin (2 * k + 1)),
      off a1 ≤ x.val → x.val < off a1 + v a1 → off a2 ≤ x.val → x.val < off a2 + v a2 → a1 = a2 := by
    intro x a1 a2 h1l h1u h2l h2u
    rcases lt_trichotomy a1.val a2.val with hlt | heq | hgt
    · have := hoff_step a1 a2 hlt; omega
    · exact Fin.ext heq
    · have := hoff_step a2 a1 hgt; omega
  let bFun : Fin n → Fin (2 * k + 1) := fun x => Classical.choose (hex_band x)
  have hbFun_spec : ∀ x : Fin n, off (bFun x) ≤ x.val ∧ x.val < off (bFun x) + v (bFun x) :=
    fun x => Classical.choose_spec (hex_band x)
  have hbFun_eq_iff : ∀ (x : Fin n) (a : Fin (2 * k + 1)),
      bFun x = a ↔ off a ≤ x.val ∧ x.val < off a + v a := by
    intro x a
    constructor
    · rintro rfl; exact hbFun_spec x
    · rintro ⟨hl, hu⟩; exact hband_uniq x (bFun x) a (hbFun_spec x).1 (hbFun_spec x).2 hl hu
  let pt : Fin k → Fin n := fun j =>
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    ⟨off idx, by
      have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
      have hle := hoff_le_n idx
      omega⟩
  refine ⟨bFun, pt, ?_, ?_, ?_, ?_⟩
  · intro a
    let g : Fin (v a) → Fin n := fun t => ⟨off a + t.val, by have := t.isLt; have := hoff_le_n a; omega⟩
    have him : Finset.univ.filter (fun x : Fin n => bFun x = a) = Finset.univ.image g := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbFun_eq_iff, Finset.mem_image, g]
      constructor
      · rintro ⟨hl, hu⟩; exact ⟨⟨x.val - off a, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, rfl⟩; dsimp only; have := t.isLt; omega
    rw [him, Finset.card_image_of_injective _ (fun t1 t2 h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [g] at this; omega))]
    simp
  · intro x j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hsp := hbFun_spec x
    constructor
    · intro hle
      by_contra hgt
      have hlt : idx.val < (bFun x).val := by dsimp [idx]; omega
      have hst := hoff_step idx (bFun x) hlt
      have hxv : x.val ≤ off idx := hle
      omega
    · intro hle
      by_cases heq : (bFun x).val = idx.val
      · have : bFun x = idx := Fin.ext heq
        rw [this] at hsp
        change x.val ≤ off idx; omega
      · have hlt : (bFun x).val < idx.val := by dsimp [idx] at *; omega
        have hst := hoff_step (bFun x) idx hlt
        change x.val ≤ off idx; omega
  · intro x j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hsp := hbFun_spec x
    constructor
    · intro hge
      by_contra hlt
      have hlt' : (bFun x).val < idx.val := by dsimp [idx]; omega
      have hst := hoff_step (bFun x) idx hlt'
      have hxv : off idx ≤ x.val := hge
      omega
    · intro hge
      by_cases heq : (bFun x).val = idx.val
      · have : bFun x = idx := Fin.ext heq
        rw [this] at hsp
        change off idx ≤ x.val; omega
      · have hlt : idx.val < (bFun x).val := by dsimp [idx] at *; omega
        have hst := hoff_step idx (bFun x) hlt
        change off idx ≤ x.val; omega
  · intro j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hptv : (pt j).val = off idx := rfl
    have hmem : bFun (pt j) = idx := (hbFun_eq_iff (pt j) idx).mpr (by rw [hptv, hv1]; omega)
    rw [hmem]

private lemma fiber_card_prod {n m : Nat} (bRow bCol : Fin n → Fin m)
    (r c : Fin m → Nat)
    (hr : ∀ a : Fin m, (Finset.univ.filter (fun x : Fin n => bRow x = a)).card = r a)
    (hc : ∀ b : Fin m, (Finset.univ.filter (fun y : Fin n => bCol y = b)).card = c b)
    (Q : Fin m → Fin m → Prop) [∀ a b, Decidable (Q a b)] :
    (Finset.univ.filter (fun p : Fin n × Fin n => Q (bRow p.1) (bCol p.2))).card =
    ∑ a : Fin m, ∑ b : Fin m, if Q a b then r a * c b else 0 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => Q (bRow p.1) (bCol p.2))
  have hpart : S.card = ∑ ab : Fin m × Fin m, (S.filter (fun p => (bRow p.1, bCol p.2) = ab)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hp => ⟨(bRow p.1, bCol p.2), hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    · intro ab1 _ ab2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hpart, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hQ : Q a b
  · rw [if_pos hQ]
    have hprod : S.filter (fun p => (bRow p.1, bCol p.2) = (a, b)) =
        (Finset.univ.filter (fun x : Fin n => bRow x = a)) ×ˢ
        (Finset.univ.filter (fun y : Fin n => bCol y = b)) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_product]
      constructor
      · rintro ⟨_, hx, hy⟩; exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩; refine ⟨?_, hx, hy⟩; rw [hx, hy]; exact hQ
    rw [hprod, Finset.card_product, hr a, hc b]
  · rw [if_neg hQ]
    have hemp : S.filter (fun p => (bRow p.1, bCol p.2) = (a, b)) = ∅ := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.notMem_empty, iff_false]
      rintro ⟨h1, hx, hy⟩; rw [hx, hy] at h1; exact hQ h1
    rw [hemp, Finset.card_empty]

lemma main_2431 (n h q : Nat) (hn : 0 < n) (hh : 0 < h) :
    let works := fun (n h k : Nat) =>
      let X := Fin n × Fin n
      let U := Finset X
      let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
      ∃ P : List Bool → X,
        let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
          let hist := (List.ofFn y).take i.val
          y i = decide (P hist ∈ I)
        ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
          (@Finset.filter X (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
            ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card ≤ k
    let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
    let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
        (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
      ∀ y : Fin h → Bool,
        let pt := fun i : Fin h =>
          let u := P ((List.ofFn y).take i.val)
          (2*u.1.val+1, 2*u.2.val+1)
        (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
          (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
            if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
                  (y i = false → ¬ below (pt i) (a.val,b.val))
            then r a * c b else 0) ≤ price
    let k := min n (2^h-1)
    let good := fun (v : Fin (2*k+1) → Nat) =>
      (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
    works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
      good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ) := by
  intro works below masks k good
  have hpow : 1 ≤ 2 ^ h - 1 := by
    have : 2 ≤ 2 ^ h := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hk_le_n : k ≤ n := Nat.min_le_left _ _
  constructor
  · rintro ⟨P, hP⟩
    let R0 : Finset (Fin n) := (allHist h).image (fun l => (P l).1)
    let C0 : Finset (Fin n) := (allHist h).image (fun l => (P l).2)
    have hR0_le : R0.card ≤ k := by
      have h1 : R0.card ≤ n := by
        calc R0.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have h2 : R0.card ≤ 2 ^ h - 1 := by
        calc R0.card ≤ (allHist h).card := Finset.card_image_le
          _ = 2 ^ h - 1 := card_allHist h
      dsimp [k]; omega
    have hC0_le : C0.card ≤ k := by
      have h1 : C0.card ≤ n := by
        calc C0.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have h2 : C0.card ≤ 2 ^ h - 1 := by
        calc C0.card ≤ (allHist h).card := Finset.card_image_le
          _ = 2 ^ h - 1 := card_allHist h
      dsimp [k]; omega
    have hpadR : k - R0.card ≤ (Finset.univ \ R0).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ R0), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨PR, hPR_sub, hPR_card⟩ := Finset.exists_subset_card_eq hpadR
    have hdisjR : Disjoint R0 PR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hPR_sub hx2)).2 hx1
    let R : Finset (Fin n) := R0 ∪ PR
    have hR_card : R.card = k := by rw [Finset.card_union_of_disjoint hdisjR, hPR_card]; omega
    have hpadC : k - C0.card ≤ (Finset.univ \ C0).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C0), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨PC, hPC_sub, hPC_card⟩ := Finset.exists_subset_card_eq hpadC
    have hdisjC : Disjoint C0 PC := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hPC_sub hx2)).2 hx1
    let C : Finset (Fin n) := C0 ∪ PC
    have hC_card : C.card = k := by rw [Finset.card_union_of_disjoint hdisjC, hPC_card]; omega
    let fR : Fin k ↪o Fin n := R.orderEmbOfFin hR_card
    let fC : Fin k ↪o Fin n := C.orderEmbOfFin hC_card
    let bRow : Fin n → Fin (2 * k + 1) := bandOf fR
    let bCol : Fin n → Fin (2 * k + 1) := bandOf fC
    obtain ⟨hbR_le, hbR_ge, hbR_eq⟩ := band_from_emb fR
    obtain ⟨hbC_le, hbC_ge, hbC_eq⟩ := band_from_emb fC
    let r : Fin (2 * k + 1) → Nat := fun a => (Finset.univ.filter (fun x : Fin n => bRow x = a)).card
    let c : Fin (2 * k + 1) → Nat := fun b => (Finset.univ.filter (fun y : Fin n => bCol y = b)).card
    have hgood_r : good r := by
      refine ⟨?_, ?_⟩
      · have hpart := Finset.card_eq_sum_card_fiberwise (f := bRow) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [r] using hpart.symm
      · intro a ha
        let j : Fin k := ⟨a.val / 2, by have := a.isLt; omega⟩
        have haj : a.val = 2 * j.val + 1 := by dsimp [j]; omega
        have hsing : Finset.univ.filter (fun x : Fin n => bRow x = a) = {fR j} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hxa
            dsimp [bRow] at hxa
            have h1 : x ≤ fR j := (hbR_le x j).mpr (by rw [hxa, haj])
            have h2 : fR j ≤ x := (hbR_ge x j).mpr (by rw [hxa, haj])
            exact le_antisymm h1 h2
          · rintro rfl; apply Fin.ext; dsimp [bRow]; rw [hbR_eq j, haj]
        dsimp [r]; rw [hsing, Finset.card_singleton]
    have hgood_c : good c := by
      refine ⟨?_, ?_⟩
      · have hpart := Finset.card_eq_sum_card_fiberwise (f := bCol) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [c] using hpart.symm
      · intro a ha
        let j : Fin k := ⟨a.val / 2, by have := a.isLt; omega⟩
        have haj : a.val = 2 * j.val + 1 := by dsimp [j]; omega
        have hsing : Finset.univ.filter (fun y : Fin n => bCol y = a) = {fC j} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hya
            dsimp [bCol] at hya
            have h1 : y ≤ fC j := (hbC_le y j).mpr (by rw [hya, haj])
            have h2 : fC j ≤ y := (hbC_ge y j).mpr (by rw [hya, haj])
            exact le_antisymm h1 h2
          · rintro rfl; apply Fin.ext; dsimp [bCol]; rw [hbC_eq j, haj]
        dsimp [c]; rw [hsing, Finset.card_singleton]
    have hmemR : ∀ l : List Bool, l.length < h → ∃ j : Fin k, fR j = (P l).1 := by
      intro l hl
      have hm : (P l).1 ∈ R := Finset.mem_union_left PR (Finset.mem_image.mpr ⟨l, (mem_allHist h l).mpr hl, rfl⟩)
      have hrng : (P l).1 ∈ Set.range fR := by rw [Finset.range_orderEmbOfFin]; exact hm
      exact hrng
    have hmemC : ∀ l : List Bool, l.length < h → ∃ j : Fin k, fC j = (P l).2 := by
      intro l hl
      have hm : (P l).2 ∈ C := Finset.mem_union_left PC (Finset.mem_image.mpr ⟨l, (mem_allHist h l).mpr hl, rfl⟩)
      have hrng : (P l).2 ∈ Set.range fC := by rw [Finset.range_orderEmbOfFin]; exact hm
      exact hrng
    let P' : List Bool → Fin k × Fin k := fun l =>
      if hl : l.length < h then (Classical.choose (hmemR l hl), Classical.choose (hmemC l hl))
      else (⟨0, hk_pos⟩, ⟨0, hk_pos⟩)
    have hP'_eq : ∀ l : List Bool, l.length < h → fR (P' l).1 = (P l).1 ∧ fC (P' l).2 = (P l).2 := by
      intro l hl
      dsimp [P']; rw [dif_pos hl]
      exact ⟨Classical.choose_spec (hmemR l hl), Classical.choose_spec (hmemC l hl)⟩
    refine ⟨r, c, P', hgood_r, hgood_c, ?_⟩
    intro y pt hcons'
    have hlen : ∀ i : Fin h, ((List.ofFn y).take i.val).length < h := by
      intro i; simp [List.length_take]
    have hcons : ∀ i j : Fin h, y i = false → y j = true →
        ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
           (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2) := by
      intro i j hfi htj ⟨h1, h2⟩
      apply hcons' i j hfi htj
      obtain ⟨eR1, eC1⟩ := hP'_eq _ (hlen i)
      obtain ⟨eR2, eC2⟩ := hP'_eq _ (hlen j)
      rw [← eR1, ← eR2] at h1; rw [← eC1, ← eC2] at h2
      have h1' : (P' ((List.ofFn y).take i.val)).1 ≤ (P' ((List.ofFn y).take j.val)).1 := fR.le_iff_le.mp h1
      have h2' : (P' ((List.ofFn y).take i.val)).2 ≤ (P' ((List.ofFn y).take j.val)).2 := fC.le_iff_le.mp h2
      dsimp [below, pt]; constructor <;> omega
    obtain ⟨I, hI, hpath⟩ := (ideal_path_exists_iff P y).mpr hcons
    have hcard_le := hP I hI y hpath
    rw [varying_cells_eq P I hI y hpath (fun _ => Classical.propDecidable _)] at hcard_le
    rw [nat_sum_le_iff_real]
    let Q : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun a b =>
      ∀ i : Fin h, (y i = true → ¬ below (a.val, b.val) (pt i)) ∧
                   (y i = false → ¬ below (pt i) (a.val, b.val))
    have hfilt_eq : Finset.univ.filter (fun x : Fin n × Fin n => Q (bRow x.1) (bCol x.2)) =
        Finset.univ.filter (fun x : Fin n × Fin n =>
          ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (P ((List.ofFn y).take i.val)).1 ∧ x.2 ≤ (P ((List.ofFn y).take i.val)).2)) ∧
                       (y i = false → ¬ ((P ((List.ofFn y).take i.val)).1 ≤ x.1 ∧ (P ((List.ofFn y).take i.val)).2 ≤ x.2))) := by
      ext ⟨x1, x2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, below, pt]
      apply forall_congr'; intro i
      obtain ⟨eR, eC⟩ := hP'_eq _ (hlen i)
      rw [← eR, ← eC, hbR_le, hbC_le, hbR_ge, hbC_ge]
    have hfib := fiber_card_prod bRow bCol r c (fun _ => rfl) (fun _ => rfl) Q
    rw [hfilt_eq] at hfib
    rw [← hfib]
    exact hcard_le
  · rintro ⟨r, c, P', hgr, hgc, hmasks⟩
    obtain ⟨bRow, ptR, hr_fib, hbR_le, hbR_ge, hbR_eq⟩ := expand_from_good r hgr.1 hgr.2
    obtain ⟨bCol, ptC, hc_fib, hbC_le, hbC_ge, hbC_eq⟩ := expand_from_good c hgc.1 hgc.2
    let P : List Bool → Fin n × Fin n := fun l => (ptR (P' l).1, ptC (P' l).2)
    refine ⟨P, fun I hI y hpath => ?_⟩
    have hcons : ∀ i j : Fin h, y i = false → y j = true →
        ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
           (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2) :=
      (ideal_path_exists_iff P y).mp ⟨I, hI, hpath⟩
    have hcons' : ∀ i j : Fin h, y i = false → y j = true →
        ¬ below (2 * (P' ((List.ofFn y).take i.val)).1.val + 1, 2 * (P' ((List.ofFn y).take i.val)).2.val + 1)
                (2 * (P' ((List.ofFn y).take j.val)).1.val + 1, 2 * (P' ((List.ofFn y).take j.val)).2.val + 1) := by
      intro i j hfi htj ⟨h1, h2⟩
      apply hcons i j hfi htj
      dsimp [P]
      constructor
      · rw [hbR_le, hbR_eq]; exact h1
      · rw [hbC_le, hbC_eq]; exact h2
    have hmask_y := hmasks y hcons'
    rw [nat_sum_le_iff_real] at hmask_y
    let Q : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun a b =>
      ∀ i : Fin h,
        (y i = true → ¬ below (a.val, b.val) (2 * (P' ((List.ofFn y).take i.val)).1.val + 1,
                                              2 * (P' ((List.ofFn y).take i.val)).2.val + 1)) ∧
        (y i = false → ¬ below (2 * (P' ((List.ofFn y).take i.val)).1.val + 1,
                                2 * (P' ((List.ofFn y).take i.val)).2.val + 1) (a.val, b.val))
    have hfilt_eq : Finset.univ.filter (fun x : Fin n × Fin n => Q (bRow x.1) (bCol x.2)) =
        Finset.univ.filter (fun x : Fin n × Fin n =>
          ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (P ((List.ofFn y).take i.val)).1 ∧ x.2 ≤ (P ((List.ofFn y).take i.val)).2)) ∧
                       (y i = false → ¬ ((P ((List.ofFn y).take i.val)).1 ≤ x.1 ∧ (P ((List.ofFn y).take i.val)).2 ≤ x.2))) := by
      ext ⟨x1, x2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, below, P]
      apply forall_congr'; intro i
      rw [hbR_le, hbC_le, hbR_ge, hbC_ge]
    have hfib := fiber_card_prod bRow bCol r c hr_fib hc_fib Q
    rw [varying_cells_eq P I hI y hpath (fun _ => Classical.propDecidable _), ← hfilt_eq, hfib]
    exact hmask_y

lemma main_2431_classical : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ n h q : Nat, 0 < n → 0 < h →
  let k := min n (2^h-1)
  let good := fun (v : Fin (2*k+1) → Nat) =>
    (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
  works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
    good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ)) := by
  have hdec : ∀ {P : Prop} (d1 d2 : Decidable P), @decide P d1 = @decide P d2 :=
    fun d1 d2 => congrArg (fun d => @decide _ d) (Subsingleton.elim d1 d2)
  have hite : ∀ {α : Type} {P : Prop} (d1 d2 : Decidable P) (x y : α),
      @ite α P d1 x y = @ite α P d2 x y :=
    fun d1 d2 _ _ => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim d1 d2)
  have hfilt : ∀ {α : Type} {P : α → Prop} (d1 d2 : DecidablePred P) (s : Finset α),
      @Finset.filter α P d1 s = @Finset.filter α P d2 s :=
    fun d1 d2 s => by ext a; simp
  have h1 : ∀ (n : Nat) (x : Fin n × Fin n) (I : Finset (Fin n × Fin n)),
      @decide (x ∈ I) (Classical.propDecidable _) = decide (x ∈ I) := fun _ _ _ => hdec _ _
  have h3 : ∀ (P : Prop) [Decidable P] (x y : ℝ),
      @ite ℝ P (Classical.propDecidable _) x y = if P then x else y := fun _ _ _ _ => hite _ _ _ _
  intro works below masks n h q hn hh
  have hm := main_2431 n h q hn hh
  dsimp only [works, below, masks] at hm ⊢
  have hfilter_eq : ∀ (P : List Bool → Fin n × Fin n) (I : Finset (Fin n × Fin n)) (y : Fin h → Bool),
      (@Finset.filter (Fin n × Fin n)
        (fun x => ∃ J : Finset (Fin n × Fin n),
          (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
          (∀ i : Fin h, y i = @decide (P ((List.ofFn y).take i.val) ∈ J) (Classical.propDecidable _)) ∧
          ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card =
      (@Finset.filter (Fin n × Fin n)
        (fun x => ∃ J : Finset (Fin n × Fin n),
          (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
          (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ J)) ∧
          ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card := by
    intro P I y; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]
  simp only [hfilter_eq, h1, h3]
  exact hm

end PEqualNP.Outside.L_lib_2431_aux

theorem PEqualNP.Outside.L_lib_2431 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ n h q : Nat, 0 < n → 0 < h →
  let k := min n (2^h-1)
  let good := fun (v : Fin (2*k+1) → Nat) =>
    (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
  works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
    good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ)) :=
  PEqualNP.Outside.L_lib_2431_aux.main_2431_classical
