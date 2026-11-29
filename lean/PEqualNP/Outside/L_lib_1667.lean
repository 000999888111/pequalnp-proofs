import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1667

private def hitG {n : ℕ} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def joinedG {p n t : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : ℕ) : Prop :=
  ∃ C I, hitG G C ∧ hitG F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

private def idealG {p q n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (b : ℕ) : Prop :=
  (∃ C, hitG G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hitG G C ∧ C.sum w + q ≤ b)

private def eligibleG {p n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (a : Fin p → ℕ) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i

private def safeOnG {p q n t : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : ℕ) : Prop :=
  ∀ b, joinedG G s w A F b → idealG (q := q) G s w (b + r)

open Classical in
private def noisyG {m : ℕ} (v : Fin m → ℕ) (o : Fin m → Option ℕ) (e z : ℕ) : Prop :=
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e

private def PhysicalSpec (p q m d e z : ℕ) (bounded : Bool) : Prop :=
  ∃ (n : Fin m → ℕ) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → ℕ)
    (dec : (Fin m → Option ℕ) → ℕ),
    (∀ j, eligibleG (G j) (s j) (w j) (fun _ => 1)) ∧
    (bounded = true → ∀ j, n j ≤ 5 * d + 4 * p + 2 + (3 * p + 1) * 2 ^ d) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ edge ∈ G j,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
    ∀ (t : ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ v : Fin m → ℕ,
        (∀ j b, joinedG (G j) (s j) (w j) A F b ↔ v j ≤ b) →
        ∀ o, noisyG v o e z → ∀ r : ℕ,
          (dec o ≤ r ↔
           ∀ (h : ℕ) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h) (c : Fin h → ℕ),
             eligibleG H ports c (fun _ => 1) → safeOnG (q := q) H ports c A F r)

open Classical in
private def GroupedSpec (p q m d e z : ℕ) : Prop :=
  ∃ (shore : Fin m → Finset (Fin p)) (f : Fin m → Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin m → Fin (2 ^ d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      2 * e + z + 1 ≤
        (Finset.univ.filter (fun j => ∃ v, ∀ i : Fin p,
          if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X))).card

private noncomputable def optCover {n : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.find (⟨(Finset.univ : Finset (Fin n)).sum w, Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _), le_refl _⟩ :
    ∃ b, ∃ C : Finset (Fin n), hitG G C ∧ C.sum w ≤ b)

private lemma optCover_spec {n : ℕ} (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) :
    (∃ C : Finset (Fin n), hitG G C ∧ C.sum w = optCover G w) ∧
    (∀ C : Finset (Fin n), hitG G C → optCover G w ≤ C.sum w) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hex : ∃ b, ∃ C : Finset (Fin n), hitG G C ∧ C.sum w ≤ b :=
    ⟨(Finset.univ : Finset (Fin n)).sum w, Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _), le_refl _⟩
  have h1 := Nat.find_spec hex
  have hmin : ∀ C : Finset (Fin n), hitG G C → optCover G w ≤ C.sum w := fun C hC =>
    Nat.find_min' hex ⟨C, hC, le_refl _⟩
  rcases h1 with ⟨C, hC, hle⟩
  exact ⟨⟨C, hC, le_antisymm hle (hmin C hC)⟩, hmin⟩

private noncomputable def idealCost {p q n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.find (⟨(Finset.univ : Finset (Fin n)).sum w, Or.inl ⟨Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _),
    fun _ => Finset.mem_univ _, le_refl _⟩⟩ : ∃ b, idealG (q := q) G s w b)

private lemma idealG_mono {p q n : ℕ} {G : Finset (Fin n × Fin n)} {s : Fin p → Fin n}
    {w : Fin n → ℕ} {b1 b2 : ℕ} (h : idealG (q := q) G s w b1) (hle : b1 ≤ b2) :
    idealG (q := q) G s w b2 := by
  rcases h with ⟨C, hC, hs, hw⟩ | ⟨C, hC, hw⟩
  · exact Or.inl ⟨C, hC, hs, le_trans hw hle⟩
  · exact Or.inr ⟨C, hC, le_trans hw hle⟩

private lemma idealG_iff {p q n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (b : ℕ) :
    idealG (q := q) G s w b ↔ idealCost (q := q) G s w ≤ b := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hex : ∃ b, idealG (q := q) G s w b :=
    ⟨(Finset.univ : Finset (Fin n)).sum w, Or.inl ⟨Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _),
      fun _ => Finset.mem_univ _, le_refl _⟩⟩
  constructor
  · intro hb; exact Nat.find_min' hex hb
  · intro hle; exact idealG_mono (Nat.find_spec hex) hle

private noncomputable def joinedCost {p n t : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.find (⟨(Finset.univ : Finset (Fin n)).sum w + (Finset.univ : Finset (Fin t)).card,
    Finset.univ, Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _),
    fun _ _ => Or.inl (Finset.mem_univ _), fun _ _ => Or.inl (Finset.mem_univ _), le_refl _⟩ :
    ∃ b, joinedG G s w A F b)

private lemma joinedG_iff {p n t : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : ℕ) :
    joinedG G s w A F b ↔ joinedCost G s w A F ≤ b := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hex : ∃ b, joinedG G s w A F b :=
    ⟨(Finset.univ : Finset (Fin n)).sum w + (Finset.univ : Finset (Fin t)).card,
      Finset.univ, Finset.univ, fun _ _ => Or.inl (Finset.mem_univ _),
      fun _ _ => Or.inl (Finset.mem_univ _), fun _ _ => Or.inl (Finset.mem_univ _), le_refl _⟩
  constructor
  · intro hb; exact Nat.find_min' hex hb
  · intro hle
    rcases Nat.find_spec hex with ⟨C, I, hC, hI, hA, hw⟩
    exact ⟨C, I, hC, hI, hA, le_trans hw hle⟩

private noncomputable def probeCost {p t : ℕ} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (Y : Finset (Fin p)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.find (⟨(Finset.univ : Finset (Fin t)).card, Finset.univ,
    fun _ _ => Or.inl (Finset.mem_univ _), fun _ _ _ => Finset.mem_univ _, le_refl _⟩ :
    ∃ b, ∃ I : Finset (Fin t), hitG F I ∧ (∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I) ∧ I.card ≤ b)

private lemma probeCost_spec {p t : ℕ} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (Y : Finset (Fin p)) :
    (∃ I : Finset (Fin t), hitG F I ∧ (∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I) ∧ I.card = probeCost A F Y) ∧
    (∀ I : Finset (Fin t), hitG F I → (∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I) → probeCost A F Y ≤ I.card) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hex : ∃ b, ∃ I : Finset (Fin t), hitG F I ∧ (∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I) ∧ I.card ≤ b :=
    ⟨(Finset.univ : Finset (Fin t)).card, Finset.univ,
      fun _ _ => Or.inl (Finset.mem_univ _), fun _ _ _ => Finset.mem_univ _, le_refl _⟩
  have h1 := Nat.find_spec hex
  have hmin : ∀ I : Finset (Fin t), hitG F I → (∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I) → probeCost A F Y ≤ I.card :=
    fun I hI hA => Nat.find_min' hex ⟨I, hI, hA, le_refl _⟩
  rcases h1 with ⟨I, hI, hA, hle⟩
  exact ⟨⟨I, hI, hA, le_antisymm hle (hmin I hI hA)⟩, hmin⟩

private lemma probeCost_mono {p t : ℕ} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    {Y1 Y2 : Finset (Fin p)} (hsub : Y1 ⊆ Y2) :
    probeCost A F Y1 ≤ probeCost A F Y2 := by
  obtain ⟨⟨I2, hI2, hA2, hcard2⟩, _⟩ := probeCost_spec A F Y2
  rw [← hcard2]
  exact (probeCost_spec A F Y1).2 I2 hI2 (fun e he hy1 => hA2 e he (hsub hy1))

private noncomputable def sf {p q t : ℕ} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (Y : Finset (Fin p)) : ℕ :=
  min Y.card q - probeCost A F Y

private lemma ideal_le_cover_add_omitted {p q n : ℕ} {G : Finset (Fin n × Fin n)}
    {s : Fin p → Fin n} {w : Fin n → ℕ}
    (hel : eligibleG G s w (fun _ => 1))
    (C : Finset (Fin n)) (hC : hitG G C) :
    let Y := Finset.univ.filter (fun i : Fin p => s i ∉ C)
    idealCost (q := q) G s w ≤ C.sum w + min Y.card q := by
  classical
  intro Y
  rw [← idealG_iff]
  by_cases hYq : Y.card ≤ q
  · rw [min_eq_left hYq]
    left
    refine ⟨C ∪ Y.image s, ?_, ?_, ?_⟩
    · intro e he
      rcases hC e he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    · intro i
      by_cases hi : s i ∈ C
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    · have hdisj : Disjoint C (Y.image s) := by
        rw [Finset.disjoint_left]
        intro x hxC hxI
        rcases Finset.mem_image.mp hxI with ⟨i, hiY, rfl⟩
        exact (Finset.mem_filter.mp hiY).2 hxC
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hel.2.1 h)]
      have hsumY : Y.sum (fun i => w (s i)) = Y.card := by
        calc Y.sum (fun i => w (s i)) = Y.sum (fun _ => 1) :=
              Finset.sum_congr rfl (fun i _ => hel.2.2 i)
          _ = Y.card := by simp
      rw [hsumY]
  · rw [min_eq_right (by omega)]
    exact Or.inr ⟨C, hC, le_refl _⟩

private lemma safeOn_all_iff {p q t : ℕ} (_hq : 0 < q) (hqp : q ≤ p)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : ℕ) :
    (∀ (h : ℕ) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h) (c : Fin h → ℕ),
      eligibleG H ports c (fun _ => 1) → safeOnG (q := q) H ports c A F r) ↔
    (∀ Y : Finset (Fin p), Y.card ≤ q → sf (q := q) A F Y ≤ r) := by
  classical
  constructor
  · intro hall Y hYq
    let h := 2 * p
    let ports : Fin p → Fin h := fun i => ⟨i.val, by omega⟩
    let leaf : Fin p → Fin h := fun i => ⟨p + i.val, by omega⟩
    let H : Finset (Fin h × Fin h) := (Finset.univ.filter (fun i : Fin p => i ∉ Y)).image (fun i => (ports i, leaf i))
    let c : Fin h → ℕ := fun u => if u.val < p then 1 else p + 1
    have hel : eligibleG H ports c (fun _ => 1) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        simp only [ports, leaf, Fin.lt_def]; omega
      · intro i j hij
        exact Fin.ext (by simpa [ports] using congrArg Fin.val hij)
      · intro i
        simp [ports, c, i.isLt]
    have hsafe := hall h H ports c hel
    let C0 : Finset (Fin h) := (Finset.univ.filter (fun i : Fin p => i ∉ Y)).image ports
    have hC0_hit : hitG H C0 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hC0_sum : C0.sum c = p - Y.card := by
      rw [Finset.sum_image (fun _ _ _ _ h => hel.2.1 h)]
      have h1 : (Finset.univ.filter (fun i : Fin p => i ∉ Y)).sum (fun i => c (ports i)) =
          (Finset.univ.filter (fun i : Fin p => i ∉ Y)).card := by
        calc _ = (Finset.univ.filter (fun i : Fin p => i ∉ Y)).sum (fun _ => 1) :=
              Finset.sum_congr rfl (fun i _ => hel.2.2 i)
          _ = _ := by simp
      rw [h1]
      have hcomp : (Finset.univ.filter (fun i : Fin p => i ∉ Y)).card + Y.card = p := by
        have hu : Finset.univ.filter (fun i : Fin p => i ∉ Y) ∪ Y = Finset.univ := by
          ext i; simp; tauto
        have hd : Disjoint (Finset.univ.filter (fun i : Fin p => i ∉ Y)) Y := by
          rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp h1).2 h2
        rw [← Finset.card_union_of_disjoint hd, hu]; simp
      omega
    obtain ⟨⟨I0, hI0, hA0, hI0c⟩, _⟩ := probeCost_spec A F Y
    have hj : joinedG H ports c A F (p - Y.card + probeCost A F Y) := by
      refine ⟨C0, I0, hC0_hit, hI0, ?_, by rw [hC0_sum, hI0c]⟩
      intro e he
      by_cases hy : e.1 ∈ Y
      · exact Or.inr (hA0 e he hy)
      · exact Or.inl (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
    have hid := hsafe _ hj
    have hge_p : ∀ C : Finset (Fin h), hitG H C →
        (∀ i : Fin p, ports i ∈ C) → p ≤ C.sum c := by
      intro C _ hallP
      have hsub : (Finset.univ : Finset (Fin p)).image ports ⊆ C := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hallP i
      calc p = (Finset.univ : Finset (Fin p)).sum (fun i => c (ports i)) := by
            simp [hel.2.2]
        _ = ((Finset.univ : Finset (Fin p)).image ports).sum c :=
            (Finset.sum_image (fun _ _ _ _ h => hel.2.1 h)).symm
        _ ≤ C.sum c := Finset.sum_le_sum_of_subset hsub
    have hge_pq : ∀ C : Finset (Fin h), hitG H C → p ≤ C.sum c + q := by
      intro C hC
      by_cases hallC : ∀ i : Fin p, i ∉ Y → ports i ∈ C
      · have hsub : C0 ⊆ C := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact hallC i (Finset.mem_filter.mp hi).2
        have hle : C0.sum c ≤ C.sum c := Finset.sum_le_sum_of_subset hsub
        rw [hC0_sum] at hle
        omega
      · push Not at hallC
        rcases hallC with ⟨i, hiY, hni⟩
        have he : (ports i, leaf i) ∈ H :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiY⟩, rfl⟩
        have hli : leaf i ∈ C := (hC _ he).resolve_left hni
        have hle : c (leaf i) ≤ C.sum c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hli
        have hcl : c (leaf i) = p + 1 := by simp [c, leaf]
        omega
    have hp_le : p ≤ p - Y.card + probeCost A F Y + r := by
      rcases hid with ⟨C, hC, hallP, hsum⟩ | ⟨C, hC, hsum⟩
      · exact le_trans (hge_p C hC hallP) hsum
      · exact le_trans (hge_pq C hC) hsum
    have hYle_p : Y.card ≤ p := by
      calc Y.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ Y
        _ = p := by simp
    unfold sf
    rw [min_eq_left hYq]
    omega
  · intro hsf h H ports c hel b ⟨C, I, hC, hI, hA, hle⟩
    rw [idealG_iff]
    let Y := Finset.univ.filter (fun i : Fin p => ports i ∉ C)
    have hid : idealCost (q := q) H ports c ≤ C.sum c + min Y.card q :=
      ideal_le_cover_add_omitted (q := q) hel C hC
    have hpc : probeCost A F Y ≤ I.card := by
      apply (probeCost_spec A F Y).2 I hI
      intro e he hy
      exact (hA e he).resolve_left (Finset.mem_filter.mp hy).2
    have hsfY : sf (q := q) A F Y ≤ r := by
      by_cases hYq : Y.card ≤ q
      · exact hsf Y hYq
      · obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq (by omega : q ≤ Y.card)
        have hmono := probeCost_mono A F hY'sub
        have h1 := hsf Y' (le_of_eq hY'card)
        unfold sf at h1 ⊢
        rw [min_eq_left (le_of_eq hY'card), hY'card] at h1
        rw [min_eq_right (by omega)]
        omega
    unfold sf at hsfY
    omega

private lemma exists_subset_of_card_q {p q : ℕ} (hqp : q ≤ p) (Y : Finset (Fin p)) (hYq : Y.card ≤ q) :
    ∃ X : Finset (Fin p), X.card = q ∧ Y ⊆ X := by
  classical
  have hcomp : (Finset.univ \ Y).card = p - Y.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, Fintype.card_fin]
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (by omega : q - Y.card ≤ (Finset.univ \ Y).card)
  refine ⟨Y ∪ Z, ?_, Finset.subset_union_left⟩
  have hdisj : Disjoint Y Z :=
    Finset.disjoint_of_subset_right hZsub Finset.disjoint_sdiff
  rw [Finset.card_union_of_disjoint hdisj, hZcard]
  omega

private def detectsHost {p q n : ℕ} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (X : Finset (Fin p)) : Prop :=
  idealCost (q := q) G s w = optCover G w + q ∧
  ∃ C : Finset (Fin n), hitG G C ∧ C.sum w = optCover G w ∧
    ∀ i : Fin p, i ∈ X ↔ s i ∉ C

private lemma probe_exact_and_save {p q n : ℕ} (hq : 0 < q) (_hqp : q ≤ p)
    (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (hel : eligibleG G s w (fun _ => 1)) (X : Finset (Fin p)) (hXq : X.card = q) :
    let A0 : Finset (Fin p × Fin q) := Finset.univ
    let AX : Finset (Fin p × Fin q) := Finset.univ.filter (fun e => e.1 ∉ X ∨ e.2.val < q - 1)
    joinedCost G s w A0 ∅ = idealCost (q := q) G s w ∧
    (∀ b, joinedG G s w A0 ∅ b ↔ idealCost (q := q) G s w ≤ b) ∧
    (detectsHost (q := q) G s w X → joinedCost G s w AX ∅ + 1 = idealCost (q := q) G s w) ∧
    (¬ detectsHost (q := q) G s w X → joinedCost G s w AX ∅ = idealCost (q := q) G s w) := by
  classical
  intro A0 AX
  have hA0_eq : ∀ b, joinedG G s w A0 ∅ b ↔ idealG (q := q) G s w b := by
    intro b
    constructor
    · rintro ⟨C, I, hC, _, hA, hw⟩
      by_cases hall : ∀ i : Fin p, s i ∈ C
      · exact Or.inl ⟨C, hC, hall, by omega⟩
      · push Not at hall
        rcases hall with ⟨i, hi⟩
        have hIuniv : ∀ u : Fin q, u ∈ I := fun u =>
          (hA (i, u) (Finset.mem_univ _)).resolve_left hi
        have hIc : q ≤ I.card := by
          calc q = (Finset.univ : Finset (Fin q)).card := by simp
            _ ≤ I.card := Finset.card_le_card (fun u _ => hIuniv u)
        exact Or.inr ⟨C, hC, by omega⟩
    · rintro (⟨C, hC, hall, hw⟩ | ⟨C, hC, hw⟩)
      · exact ⟨C, ∅, hC, fun _ h => by simp at h, fun e _ => Or.inl (hall e.1), by simpa using hw⟩
      · exact ⟨C, Finset.univ, hC, fun _ h => by simp at h, fun _ _ => Or.inr (Finset.mem_univ _), by simpa using hw⟩
  have hjc0 : joinedCost G s w A0 ∅ = idealCost (q := q) G s w := by
    apply le_antisymm
    · rw [← joinedG_iff, hA0_eq, idealG_iff]
    · rw [← idealG_iff, ← hA0_eq, joinedG_iff]
  have hjb0 : ∀ b, joinedG G s w A0 ∅ b ↔ idealCost (q := q) G s w ≤ b := fun b => by
    rw [joinedG_iff, hjc0]
  have hAX_le : joinedCost G s w AX ∅ ≤ idealCost (q := q) G s w := by
    rw [← hjc0, ← joinedG_iff]
    obtain ⟨C, I, hC, hI, hA, hw⟩ := (joinedG_iff G s w A0 ∅ _).mpr (le_refl _)
    exact ⟨C, I, hC, hI, fun e he => hA e (Finset.mem_univ _), hw⟩
  have hAX_ge : idealCost (q := q) G s w ≤ joinedCost G s w AX ∅ + 1 := by
    obtain ⟨C, I, hC, _, hA, hw⟩ := (joinedG_iff G s w AX ∅ _).mpr (le_refl _)
    rw [← idealG_iff]
    by_cases hall : ∀ i : Fin p, s i ∈ C
    · exact Or.inl ⟨C, hC, hall, by omega⟩
    · push Not at hall
      rcases hall with ⟨i, hi⟩
      have hsub : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)) ⊆ I := by
        intro u hu
        have he : (i, u) ∈ AX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hu).2⟩
        exact (hA _ he).resolve_left hi
      have hcard_lt : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)).card = q - 1 := by
        have hbij : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)).card =
            (Finset.univ : Finset (Fin (q - 1))).card := by
          refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      have hIc : q - 1 ≤ I.card := hcard_lt ▸ Finset.card_le_card hsub
      exact Or.inr ⟨C, hC, by omega⟩
  have hsave_iff : joinedCost G s w AX ∅ + 1 ≤ idealCost (q := q) G s w ↔ detectsHost (q := q) G s w X := by
    constructor
    · intro hlt
      obtain ⟨C, I, hC, _, hA, hw⟩ := (joinedG_iff G s w AX ∅ _).mpr (le_refl _)
      have hopt_le : optCover G w ≤ C.sum w := (optCover_spec G w).2 C hC
      have hid_le_optq : idealCost (q := q) G s w ≤ optCover G w + q := by
        rw [← idealG_iff]
        obtain ⟨Copt, hCopt, hCoptw⟩ := (optCover_spec G w).1
        exact Or.inr ⟨Copt, hCopt, by rw [hCoptw]⟩
      let Y := Finset.univ.filter (fun i : Fin p => s i ∉ C)
      have hYne : Y.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall : ∀ i : Fin p, s i ∈ C := by
          intro i; by_contra hni
          have : i ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        have hidC : idealCost (q := q) G s w ≤ C.sum w := by
          rw [← idealG_iff]; exact Or.inl ⟨C, hC, hall, le_refl _⟩
        omega
      have hYsub : Y ⊆ X := by
        intro i hiY
        by_contra hniX
        have hniC : s i ∉ C := (Finset.mem_filter.mp hiY).2
        have hIu : ∀ u : Fin q, u ∈ I := fun u =>
          (hA (i, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hniX⟩)).resolve_left hniC
        have hIc : q ≤ I.card := by
          calc q = (Finset.univ : Finset (Fin q)).card := by simp
            _ ≤ I.card := Finset.card_le_card (fun u _ => hIu u)
        have hidC : idealCost (q := q) G s w ≤ C.sum w + q := by
          rw [← idealG_iff]; exact Or.inr ⟨C, hC, le_refl _⟩
        omega
      obtain ⟨i0, hi0Y⟩ := hYne
      have hsubI : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)) ⊆ I := by
        intro u hu
        have he : (i0, u) ∈ AX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hu).2⟩
        exact (hA _ he).resolve_left (Finset.mem_filter.mp hi0Y).2
      have hcard_lt : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)).card = q - 1 := by
        have hbij : (Finset.univ.filter (fun u : Fin q => u.val < q - 1)).card =
            (Finset.univ : Finset (Fin (q - 1))).card := by
          refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      have hIc : q - 1 ≤ I.card := hcard_lt ▸ Finset.card_le_card hsubI
      have hCw_eq : C.sum w = optCover G w := by omega
      have hid_eq : idealCost (q := q) G s w = optCover G w + q := by omega
      have hid_om := ideal_le_cover_add_omitted (q := q) hel C hC
      have hYq : q ≤ Y.card := by
        change idealCost (q := q) G s w ≤ C.sum w + min Y.card q at hid_om
        omega
      have hYX : Y = X := Finset.eq_of_subset_of_card_le hYsub (by omega)
      refine ⟨hid_eq, C, hC, hCw_eq, fun i => ?_⟩
      rw [← hYX]
      simp [Y]
    · rintro ⟨hid_eq, C, hC, hCw, hCX⟩
      let I0 : Finset (Fin q) := Finset.univ.filter (fun u => u.val < q - 1)
      have hI0c : I0.card = q - 1 := by
        have hbij : I0.card = (Finset.univ : Finset (Fin (q - 1))).card := by
          refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      have hj : joinedG G s w AX ∅ (optCover G w + (q - 1)) := by
        refine ⟨C, I0, hC, fun _ h => by simp at h, ?_, by rw [hCw, hI0c]⟩
        intro e he
        rcases (Finset.mem_filter.mp he).2 with hniX | hlt
        · left
          by_contra hniC
          exact hniX ((hCX e.1).mpr hniC)
        · right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := (joinedG_iff G s w AX ∅ _).mp hj
      omega
  refine ⟨hjc0, hjb0, fun hdet => ?_, fun hndet => ?_⟩
  · have h1 := hsave_iff.mpr hdet
    omega
  · have h1 : ¬ (joinedCost G s w AX ∅ + 1 ≤ idealCost (q := q) G s w) := fun h => hndet (hsave_iff.mp h)
    omega

private def meetP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private def joinP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private def flipP {α : Type*} [DecidableEq α] (P X : Finset α) : Finset α :=
  (X \ P) ∪ (P \ X)

private lemma mem_flipP {α : Type*} [DecidableEq α] (P X : Finset α) (c : α) :
    c ∈ flipP P X ↔ (c ∈ X ∧ c ∉ P) ∨ (c ∈ P ∧ c ∉ X) := by
  simp [flipP]

private lemma flipP_meetP {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flipP P (meetP P X Y) = flipP P X ∩ flipP P Y := by
  ext c; by_cases hc : c ∈ P <;> simp [flipP, meetP, hc]

private lemma flipP_joinP {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flipP P (joinP P X Y) = flipP P X ∪ flipP P Y := by
  ext c
  by_cases hc : c ∈ P
  · simp [flipP, joinP, hc]; tauto
  · simp [flipP, joinP, hc]

private lemma exists_min_max_P {α : Type*} [DecidableEq α] (P : Finset α)
    (F : Finset (Finset α)) (hne : F.Nonempty)
    (hmeet : ∀ X ∈ F, ∀ Y ∈ F, meetP P X Y ∈ F)
    (hjoin : ∀ X ∈ F, ∀ Y ∈ F, joinP P X Y ∈ F) :
    ∃ Xmin ∈ F, ∃ Xmax ∈ F, ∀ X ∈ F,
      flipP P Xmin ⊆ flipP P X ∧ flipP P X ⊆ flipP P Xmax := by
  classical
  have hgen : ∀ S : Finset (Finset α), S ⊆ F → S.Nonempty →
      ∃ A ∈ F, ∃ B ∈ F, ∀ X ∈ S, flipP P A ⊆ flipP P X ∧ flipP P X ⊆ flipP P B := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ hne; exact absurd hne (by simp)
    | insert X0 S' hX0 ih =>
      intro hsub _
      have hX0F : X0 ∈ F := hsub (Finset.mem_insert_self X0 S')
      by_cases hS' : S'.Nonempty
      · obtain ⟨A', hA'F, B', hB'F, hAB'⟩ := ih (fun X hX => hsub (Finset.mem_insert_of_mem hX)) hS'
        refine ⟨meetP P X0 A', hmeet X0 hX0F A' hA'F, joinP P X0 B', hjoin X0 hX0F B' hB'F, ?_⟩
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXS'
        · rw [flipP_meetP, flipP_joinP]
          exact ⟨Finset.inter_subset_left, Finset.subset_union_left⟩
        · rw [flipP_meetP, flipP_joinP]
          have h := hAB' X hXS'
          exact ⟨Finset.inter_subset_right.trans h.1, h.2.trans Finset.subset_union_right⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        subst hS'
        refine ⟨X0, hX0F, X0, hX0F, ?_⟩
        intro X hX
        rw [Finset.mem_singleton.mp hX]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  exact hgen F Finset.Subset.rfl hne

private lemma lattice_pairing {p q : ℕ} (P : Finset (Fin p))
    (F : Finset (Finset (Fin p))) (hne : F.Nonempty)
    (hcard : ∀ X ∈ F, X.card = q)
    (hmeet : ∀ X ∈ F, ∀ Y ∈ F, meetP P X Y ∈ F)
    (hjoin : ∀ X ∈ F, ∀ Y ∈ F, joinP P X Y ∈ F) :
    ∃ (f : Fin p → Fin p) (anchor : Finset (Fin p)),
      anchor.card = q ∧
      (∀ i, f (f i) = i) ∧
      (∀ i, f i ≠ i → (i ∈ P ↔ f i ∉ P) ∧ (i ∈ anchor ↔ f i ∉ anchor)) ∧
      (∀ X ∈ F, ∀ i : Fin p,
        if f i = i then (i ∈ X ↔ i ∈ anchor) else (i ∈ X ↔ f i ∉ X)) := by
  classical
  obtain ⟨Xmin, hXminF, Xmax, hXmaxF, hminmax⟩ := exists_min_max_P P F hne hmeet hjoin
  let A : Finset (Fin p) := Xmin \ Xmax
  let B : Finset (Fin p) := Xmax \ Xmin
  have hAP : A ⊆ P := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨h1, h2⟩
    by_contra hiP
    have hm : i ∈ flipP P Xmin := (mem_flipP P Xmin i).mpr (Or.inl ⟨h1, hiP⟩)
    rcases (mem_flipP P Xmax i).mp ((hminmax Xmax hXmaxF).1 hm) with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact h2 hx
    · exact hiP hx
  have hBP : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro i hi hiP
    rcases Finset.mem_sdiff.mp hi with ⟨h1, h2⟩
    have hm : i ∈ flipP P Xmin := (mem_flipP P Xmin i).mpr (Or.inr ⟨hiP, h2⟩)
    rcases (mem_flipP P Xmax i).mp ((hminmax Xmax hXmaxF).1 hm) with ⟨_, hx⟩ | ⟨_, hx⟩
    · exact hx hiP
    · exact hx h1
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hbetween : ∀ X ∈ F, Xmin ∩ Xmax ⊆ X ∧ X ⊆ Xmin ∪ Xmax := by
    intro X hXF
    have h1 := (hminmax X hXF).1
    have h2 := (hminmax X hXF).2
    constructor
    · intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
      by_cases hiP : i ∈ P
      · by_contra hiX
        have hm : i ∈ flipP P X := (mem_flipP P X i).mpr (Or.inr ⟨hiP, hiX⟩)
        rcases (mem_flipP P Xmax i).mp (h2 hm) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h hiP
        · exact h hi2
      · have hm : i ∈ flipP P Xmin := (mem_flipP P Xmin i).mpr (Or.inl ⟨hi1, hiP⟩)
        rcases (mem_flipP P X i).mp (h1 hm) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hiP
    · intro i hi
      rw [Finset.mem_union]
      by_cases hiP : i ∈ P
      · left; by_contra hi1
        have hm : i ∈ flipP P Xmin := (mem_flipP P Xmin i).mpr (Or.inr ⟨hiP, hi1⟩)
        rcases (mem_flipP P X i).mp (h1 hm) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h hiP
        · exact h hi
      · right
        have hm : i ∈ flipP P X := (mem_flipP P X i).mpr (Or.inl ⟨hi, hiP⟩)
        rcases (mem_flipP P Xmax i).mp (h2 hm) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hiP
  let U : Finset (Fin p) := A ∪ B
  let phi : Finset (Fin p) → Finset (Fin p) := fun X => (X ∩ B) ∪ (A \ X)
  let L : Finset (Finset (Fin p)) := F.image phi
  have hL_sub : ∀ Z ∈ L, Z ⊆ U := by
    intro Z hZ
    rcases Finset.mem_image.mp hZ with ⟨X, _, rfl⟩
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_inter.mp h1).2
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h2).1
  have hphi_meet : ∀ X Y : Finset (Fin p), phi (meetP P X Y) = phi X ∩ phi Y := by
    intro X Y
    ext i
    by_cases hiA : i ∈ A
    · have hiP : i ∈ P := hAP hiA
      have hniB : i ∉ B := Finset.disjoint_left.mp hdisjAB hiA
      simp [phi, meetP, hiA, hniB, hiP]
    · by_cases hiB : i ∈ B
      · have hniP : i ∉ P := Finset.disjoint_left.mp hBP hiB
        simp [phi, meetP, hiA, hiB, hniP]
      · simp [phi, hiA, hiB]
  have hphi_join : ∀ X Y : Finset (Fin p), phi (joinP P X Y) = phi X ∪ phi Y := by
    intro X Y
    ext i
    by_cases hiA : i ∈ A
    · have hiP : i ∈ P := hAP hiA
      have hniB : i ∉ B := Finset.disjoint_left.mp hdisjAB hiA
      simp [phi, joinP, hiA, hniB, hiP]; tauto
    · by_cases hiB : i ∈ B
      · have hniP : i ∉ P := Finset.disjoint_left.mp hBP hiB
        simp [phi, joinP, hiA, hiB, hniP]
      · simp [phi, hiA, hiB]
  have hL_empty : ∅ ∈ L := by
    refine Finset.mem_image.mpr ⟨Xmin, hXminF, ?_⟩
    ext i
    simp only [phi, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto
  have hL_U : U ∈ L := by
    refine Finset.mem_image.mpr ⟨Xmax, hXmaxF, ?_⟩
    ext i
    simp only [phi, U, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hL_inter : ∀ Z1 ∈ L, ∀ Z2 ∈ L, Z1 ∩ Z2 ∈ L := by
    intro Z1 h1 Z2 h2
    rcases Finset.mem_image.mp h1 with ⟨X1, hX1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨X2, hX2, rfl⟩
    exact Finset.mem_image.mpr ⟨meetP P X1 X2, hmeet X1 hX1 X2 hX2, hphi_meet X1 X2⟩
  have hL_union : ∀ Z1 ∈ L, ∀ Z2 ∈ L, Z1 ∪ Z2 ∈ L := by
    intro Z1 h1 Z2 h2
    rcases Finset.mem_image.mp h1 with ⟨X1, hX1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨X2, hX2, rfl⟩
    exact Finset.mem_image.mpr ⟨joinP P X1 X2, hjoin X1 hX1 X2 hX2, hphi_join X1 X2⟩
  have hL_bal : ∀ Z ∈ L, (Z ∩ A).card = (Z ∩ B).card := by
    intro Z hZ
    rcases Finset.mem_image.mp hZ with ⟨X, hXF, rfl⟩
    have hZA : phi X ∩ A = A \ X := by
      ext i
      by_cases hiA : i ∈ A
      · have hniB : i ∉ B := Finset.disjoint_left.mp hdisjAB hiA
        simp [phi, hiA, hniB]
      · simp [phi, hiA]
    have hZB : phi X ∩ B = X ∩ B := by
      ext i
      by_cases hiB : i ∈ B
      · have hniA : i ∉ A := Finset.disjoint_right.mp hdisjAB hiB
        simp [phi, hiB, hniA]
      · simp [phi, hiB]
    rw [hZA, hZB]
    have hXsplit : X = (Xmin ∩ Xmax) ∪ (X ∩ A) ∪ (X ∩ B) := by
      ext i
      have hb := hbetween X hXF
      simp only [Finset.mem_union, Finset.mem_inter, A, B, Finset.mem_sdiff]
      constructor
      · intro hiX
        have hu := hb.2 hiX
        rw [Finset.mem_union] at hu
        by_cases h1 : i ∈ Xmin <;> by_cases h2 : i ∈ Xmax <;> tauto
      · rintro ((⟨h1, h2⟩ | ⟨h1, _⟩) | ⟨h1, _⟩)
        · exact hb.1 (Finset.mem_inter.mpr ⟨h1, h2⟩)
        · exact h1
        · exact h1
    have hd1 : Disjoint (Xmin ∩ Xmax) (X ∩ A) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((Xmin ∩ Xmax) ∪ (X ∩ A)) (X ∩ B) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hni := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
      rcases Finset.mem_union.mp h1 with hm | ha
      · exact hni (Finset.mem_inter.mp hm).1
      · exact hni (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1
    have hXc : X.card = (Xmin ∩ Xmax).card + (X ∩ A).card + (X ∩ B).card := by
      conv_lhs => rw [hXsplit]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hXmin_split : Xmin = (Xmin ∩ Xmax) ∪ A := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, A, Finset.mem_sdiff]; tauto
    have hdmin : Disjoint (Xmin ∩ Xmax) A := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hXminc : Xmin.card = (Xmin ∩ Xmax).card + A.card := by
      conv_lhs => rw [hXmin_split]
      rw [Finset.card_union_of_disjoint hdmin]
    have hAsplit : (X ∩ A).card + (A \ X).card = A.card := by
      have hu : (X ∩ A) ∪ (A \ X) = A := by ext i; simp; tauto
      have hd : Disjoint (X ∩ A) (A \ X) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hq1 := hcard X hXF
    have hq2 := hcard Xmin hXminF
    omega
  have hL_iInter : ∀ S : Finset (Finset (Fin p)), S ⊆ L → S.Nonempty →
      ∃ W ∈ L, ∀ i, i ∈ W ↔ ∀ Z ∈ S, i ∈ Z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ hne; exact absurd hne (by simp)
    | insert Z0 S' hZ0 ih =>
      intro hsub _
      have hZ0L : Z0 ∈ L := hsub (Finset.mem_insert_self _ _)
      by_cases hS' : S'.Nonempty
      · obtain ⟨W', hW'L, hW'⟩ := ih (fun Z hZ => hsub (Finset.mem_insert_of_mem hZ)) hS'
        refine ⟨Z0 ∩ W', hL_inter Z0 hZ0L W' hW'L, fun i => ?_⟩
        simp only [Finset.mem_inter, hW', Finset.mem_insert, forall_eq_or_imp]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        subst hS'
        exact ⟨Z0, hZ0L, fun i => by simp⟩
  have hL_iUnion : ∀ S : Finset (Finset (Fin p)), S ⊆ L →
      ∃ W ∈ L, ∀ i, i ∈ W ↔ ∃ Z ∈ S, i ∈ Z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨∅, hL_empty, fun i => by simp⟩
    | insert Z0 S' hZ0 ih =>
      intro hsub
      have hZ0L : Z0 ∈ L := hsub (Finset.mem_insert_self _ _)
      obtain ⟨W', hW'L, hW'⟩ := ih (fun Z hZ => hsub (Finset.mem_insert_of_mem hZ))
      refine ⟨Z0 ∪ W', hL_union Z0 hZ0L W' hW'L, fun i => ?_⟩
      simp only [Finset.mem_union, hW', Finset.mem_insert, exists_eq_or_imp]
  let cls : Fin p → Finset (Fin p) := fun x =>
    U.filter (fun y => ∀ Z ∈ L, x ∈ Z ↔ y ∈ Z)
  have hcls_bal : ∀ x ∈ U, (cls x ∩ A).card = (cls x ∩ B).card := by
    intro x hxU
    let Sx := L.filter (fun Z => x ∈ Z)
    have hSx_sub : Sx ⊆ L := Finset.filter_subset _ _
    have hSx_ne : Sx.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨hL_U, hxU⟩⟩
    obtain ⟨Dx, hDxL, hDx⟩ := hL_iInter Sx hSx_sub hSx_ne
    let Snot := L.filter (fun Z => x ∉ Z)
    have hSnot_sub : Snot ⊆ L := Finset.filter_subset _ _
    obtain ⟨Ex, hExL, hEx⟩ := hL_iUnion Snot hSnot_sub
    let Dx' := Dx ∩ Ex
    have hDx'L : Dx' ∈ L := hL_inter Dx hDxL Ex hExL
    have hDx_part : Dx = Dx' ∪ cls x := by
      ext y
      simp only [Dx', cls, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, hDx, hEx, Sx, Snot]
      constructor
      · intro hyDx
        by_cases hyEx : ∃ Z ∈ L, x ∉ Z ∧ y ∈ Z
        · left; exact ⟨hyDx, by rcases hyEx with ⟨Z, hZL, hnx, hyZ⟩; exact ⟨Z, ⟨hZL, hnx⟩, hyZ⟩⟩
        · right
          refine ⟨hL_sub Dx hDxL ((hDx y).mpr (fun Z hZ => hyDx Z (Finset.mem_filter.mp hZ))), fun Z hZL => ?_⟩
          constructor
          · intro hxZ; exact hyDx Z ⟨hZL, hxZ⟩
          · intro hyZ; by_contra hnx; exact hyEx ⟨Z, hZL, hnx, hyZ⟩
      · rintro (⟨hyDx, _⟩ | ⟨_, heqv⟩)
        · exact hyDx
        · intro Z ⟨hZL, hxZ⟩; exact (heqv Z hZL).mp hxZ
    have hDx_disj : Disjoint Dx' (cls x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyEx := (hEx y).mp (Finset.mem_inter.mp hy1).2
      rcases hyEx with ⟨Z, hZS, hyZ⟩
      rcases Finset.mem_filter.mp hZS with ⟨hZL, hnx⟩
      have heqv := (Finset.mem_filter.mp hy2).2 Z hZL
      exact hnx (heqv.mpr hyZ)
    have hbal1 := hL_bal Dx hDxL
    have hbal2 := hL_bal Dx' hDx'L
    have hDA : (Dx ∩ A).card = (Dx' ∩ A).card + (cls x ∩ A).card := by
      have hu : Dx ∩ A = (Dx' ∩ A) ∪ (cls x ∩ A) := by rw [hDx_part, Finset.union_inter_distrib_right]
      have hd : Disjoint (Dx' ∩ A) (cls x ∩ A) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left hDx_disj)
      rw [hu, Finset.card_union_of_disjoint hd]
    have hDB : (Dx ∩ B).card = (Dx' ∩ B).card + (cls x ∩ B).card := by
      have hu : Dx ∩ B = (Dx' ∩ B) ∪ (cls x ∩ B) := by rw [hDx_part, Finset.union_inter_distrib_right]
      have hd : Disjoint (Dx' ∩ B) (cls x ∩ B) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left hDx_disj)
      rw [hu, Finset.card_union_of_disjoint hd]
    omega
  have hcls_eq : ∀ x y : Fin p, y ∈ cls x → cls y = cls x := by
    intro x y hy
    have heqv := (Finset.mem_filter.mp hy).2
    ext z
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hzU, hz⟩; exact ⟨hzU, fun Z hZL => (heqv Z hZL).trans (hz Z hZL)⟩
    · rintro ⟨hzU, hz⟩; exact ⟨hzU, fun Z hZL => (heqv Z hZL).symm.trans (hz Z hZL)⟩
  let eqvClass : Finset (Fin p) → Prop := fun C => ∃ x ∈ U, C = cls x
  have hex_bij : ∀ C : Finset (Fin p), eqvClass C →
      Nonempty ({x // x ∈ C ∩ A} ≃ {y // y ∈ C ∩ B}) := by
    rintro C ⟨x, hxU, rfl⟩
    apply Fintype.card_eq.mp
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcls_bal x hxU
  let bijC : ∀ C : Finset (Fin p), eqvClass C → ({x // x ∈ C ∩ A} ≃ {y // y ∈ C ∩ B}) :=
    fun C hC => Classical.choice (hex_bij C hC)
  let f : Fin p → Fin p := fun i =>
    if hiA : i ∈ A then
      have hiU : i ∈ U := Finset.mem_union_left _ hiA
      have hci : i ∈ cls i ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hiU, fun _ _ => Iff.rfl⟩, hiA⟩
      (bijC (cls i) ⟨i, hiU, rfl⟩ ⟨i, hci⟩).1
    else if hiB : i ∈ B then
      have hiU : i ∈ U := Finset.mem_union_right _ hiB
      have hci : i ∈ cls i ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hiU, fun _ _ => Iff.rfl⟩, hiB⟩
      ((bijC (cls i) ⟨i, hiU, rfl⟩).symm ⟨i, hci⟩).1
    else i
  have hf_mem_cls : ∀ i ∈ U, f i ∈ cls i := by
    intro i hiU
    by_cases hiA : i ∈ A
    · simp only [f, hiA, dite_true]
      exact (Finset.mem_inter.mp (bijC (cls i) ⟨i, hiU, rfl⟩ _).2).1
    · have hiB : i ∈ B := (Finset.mem_union.mp hiU).resolve_left hiA
      simp only [f, hiA, hiB, dite_false, dite_true]
      exact (Finset.mem_inter.mp ((bijC (cls i) ⟨i, hiU, rfl⟩).symm _).2).1
  have hf_A_to_B : ∀ i ∈ A, f i ∈ B := by
    intro i hiA
    simp only [f, hiA, dite_true]
    exact (Finset.mem_inter.mp (bijC (cls i) ⟨i, Finset.mem_union_left _ hiA, rfl⟩ _).2).2
  have hf_B_to_A : ∀ i ∈ B, f i ∈ A := by
    intro i hiB
    have hniA : i ∉ A := Finset.disjoint_right.mp hdisjAB hiB
    simp only [f, hniA, hiB, dite_false, dite_true]
    exact (Finset.mem_inter.mp ((bijC (cls i) ⟨i, Finset.mem_union_right _ hiB, rfl⟩).symm _).2).2
  have hf_invol : ∀ i : Fin p, f (f i) = i := by
    intro i
    by_cases hiA : i ∈ A
    · have hjB : f i ∈ B := hf_A_to_B i hiA
      have hnjA : f i ∉ A := Finset.disjoint_right.mp hdisjAB hjB
      have hcl : cls (f i) = cls i := hcls_eq i (f i) (hf_mem_cls i (Finset.mem_union_left _ hiA))
      have hci : i ∈ cls i ∩ A := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hiA, fun _ _ => Iff.rfl⟩, hiA⟩
      have hfi : f i = (bijC (cls i) ⟨i, Finset.mem_union_left _ hiA, rfl⟩ ⟨i, hci⟩).1 := by
        simp [f, hiA]
      simp only [f, hnjA, hjB, dite_false, dite_true]
      have hcast : ∀ (C1 C2 : Finset (Fin p)) (hC1 : eqvClass C1) (hC2 : eqvClass C2) (hEq : C1 = C2)
          (y1 : {y // y ∈ C1 ∩ B}) (y2 : {y // y ∈ C2 ∩ B}), y1.1 = y2.1 →
          ((bijC C1 hC1).symm y1).1 = ((bijC C2 hC2).symm y2).1 := by
        intro C1 C2 hC1 hC2 hEq
        subst hEq
        intro y1 y2 hy
        have : y1 = y2 := Subtype.ext hy
        rw [this]
      rw [hcast (cls (f i)) (cls i) ⟨f i, Finset.mem_union_right _ hjB, rfl⟩ ⟨i, Finset.mem_union_left _ hiA, rfl⟩ hcl _ (bijC (cls i) ⟨i, Finset.mem_union_left _ hiA, rfl⟩ ⟨i, hci⟩) hfi]
      simp
    · by_cases hiB : i ∈ B
      · have hjA : f i ∈ A := hf_B_to_A i hiB
        have hcl : cls (f i) = cls i := hcls_eq i (f i) (hf_mem_cls i (Finset.mem_union_right _ hiB))
        have hci : i ∈ cls i ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hiB, fun _ _ => Iff.rfl⟩, hiB⟩
        have hfi : f i = ((bijC (cls i) ⟨i, Finset.mem_union_right _ hiB, rfl⟩).symm ⟨i, hci⟩).1 := by
          simp [f, hiA, hiB]
        simp only [f, hjA, dite_true]
        have hcast : ∀ (C1 C2 : Finset (Fin p)) (hC1 : eqvClass C1) (hC2 : eqvClass C2) (hEq : C1 = C2)
            (x1 : {x // x ∈ C1 ∩ A}) (x2 : {x // x ∈ C2 ∩ A}), x1.1 = x2.1 →
            (bijC C1 hC1 x1).1 = (bijC C2 hC2 x2).1 := by
          intro C1 C2 hC1 hC2 hEq
          subst hEq
          intro x1 x2 hx
          have : x1 = x2 := Subtype.ext hx
          rw [this]
        rw [hcast (cls (f i)) (cls i) ⟨f i, Finset.mem_union_left _ hjA, rfl⟩ ⟨i, Finset.mem_union_right _ hiB, rfl⟩ hcl _ ((bijC (cls i) ⟨i, Finset.mem_union_right _ hiB, rfl⟩).symm ⟨i, hci⟩) hfi]
        simp
      · simp [f, hiA, hiB]
  refine ⟨f, Xmin, hcard Xmin hXminF, hf_invol, ?_, ?_⟩
  · intro i hne
    by_cases hiA : i ∈ A
    · have hjB : f i ∈ B := hf_A_to_B i hiA
      have hiP : i ∈ P := hAP hiA
      have hjP : f i ∉ P := Finset.disjoint_left.mp hBP hjB
      have hiMin : i ∈ Xmin := (Finset.mem_sdiff.mp hiA).1
      have hjMin : f i ∉ Xmin := (Finset.mem_sdiff.mp hjB).2
      simp [hiP, hjP, hiMin, hjMin]
    · by_cases hiB : i ∈ B
      · have hjA : f i ∈ A := hf_B_to_A i hiB
        have hiP : i ∉ P := Finset.disjoint_left.mp hBP hiB
        have hjP : f i ∈ P := hAP hjA
        have hiMin : i ∉ Xmin := (Finset.mem_sdiff.mp hiB).2
        have hjMin : f i ∈ Xmin := (Finset.mem_sdiff.mp hjA).1
        simp [hiP, hjP, hiMin, hjMin]
      · exfalso; apply hne; simp [f, hiA, hiB]
  · intro X hXF i
    have hphiL : phi X ∈ L := Finset.mem_image.mpr ⟨X, hXF, rfl⟩
    by_cases hiA : i ∈ A
    · have hjB : f i ∈ B := hf_A_to_B i hiA
      have hne : f i ≠ i := fun h => Finset.disjoint_left.mp hdisjAB hiA (h ▸ hjB)
      simp only [hne, ite_false]
      have hcl := (Finset.mem_filter.mp (hf_mem_cls i (Finset.mem_union_left _ hiA))).2 (phi X) hphiL
      have h1 : i ∈ phi X ↔ i ∉ X := by
        have hniB : i ∉ B := Finset.disjoint_left.mp hdisjAB hiA
        simp [phi, hiA, hniB]
      have h2 : f i ∈ phi X ↔ f i ∈ X := by
        have hnjA : f i ∉ A := Finset.disjoint_right.mp hdisjAB hjB
        simp [phi, hjB, hnjA]
      rw [h1, h2] at hcl
      tauto
    · by_cases hiB : i ∈ B
      · have hjA : f i ∈ A := hf_B_to_A i hiB
        have hne : f i ≠ i := fun h => Finset.disjoint_left.mp hdisjAB hjA (h.symm ▸ hiB)
        simp only [hne, ite_false]
        have hcl := (Finset.mem_filter.mp (hf_mem_cls i (Finset.mem_union_right _ hiB))).2 (phi X) hphiL
        have h1 : i ∈ phi X ↔ i ∈ X := by
          simp [phi, hiA, hiB]
        have h2 : f i ∈ phi X ↔ f i ∉ X := by
          have hnjB : f i ∉ B := Finset.disjoint_left.mp hdisjAB hjA
          simp [phi, hjA, hnjB]
        rw [h1, h2] at hcl
        tauto
      · have hfix : f i = i := by simp [f, hiA, hiB]
        simp only [hfix, ite_true]
        have hb := hbetween X hXF
        constructor
        · intro hiX
          have hu := hb.2 hiX
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact h1
          · by_contra hni; exact hiB (Finset.mem_sdiff.mpr ⟨h2, hni⟩)
        · intro hiMin
          by_cases hiMax : i ∈ Xmax
          · exact hb.1 (Finset.mem_inter.mpr ⟨hiMin, hiMax⟩)
          · exact absurd (Finset.mem_sdiff.mpr ⟨hiMin, hiMax⟩) hiA

private lemma physical_imp_grouped {p q m d e z : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    PhysicalSpec p q m d e z false → GroupedSpec p q m d e z := by
  classical
  rintro ⟨n, G, s, w, dec, hel, _, hbipart, hdec⟩
  have hdet_cnt : ∀ X : Finset (Fin p), X.card = q →
      2 * e + z + 1 ≤ (Finset.univ.filter (fun j : Fin m => detectsHost (q := q) (G j) (s j) (w j) X)).card := by
    intro X hXq
    by_contra hlt
    push Not at hlt
    let Det := Finset.univ.filter (fun j : Fin m => detectsHost (q := q) (G j) (s j) (w j) X)
    have hDet_le : Det.card ≤ 2 * e + z := by dsimp only [Det]; omega
    let A0 : Finset (Fin p × Fin q) := Finset.univ
    let AX : Finset (Fin p × Fin q) := Finset.univ.filter (fun p0 => p0.1 ∉ X ∨ p0.2.val < q - 1)
    let v0 : Fin m → ℕ := fun j => idealCost (q := q) (G j) (s j) (w j)
    let v1 : Fin m → ℕ := fun j => joinedCost (G j) (s j) (w j) AX ∅
    have hv0_spec : ∀ j b, joinedG (G j) (s j) (w j) A0 ∅ b ↔ v0 j ≤ b := fun j b =>
      (probe_exact_and_save hq hqp (G j) (s j) (w j) (hel j) X hXq).2.1 b
    have hv1_spec : ∀ j b, joinedG (G j) (s j) (w j) AX ∅ b ↔ v1 j ≤ b := fun j b =>
      joinedG_iff (G j) (s j) (w j) AX ∅ b
    have hdiff : ∀ j : Fin m, j ∉ Det → v1 j = v0 j := fun j hj =>
      (probe_exact_and_save hq hqp (G j) (s j) (w j) (hel j) X hXq).2.2.2
        (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨Z, hZsub, hZcard⟩ : ∃ Z ⊆ Det, Z.card = min Det.card z :=
      Finset.exists_subset_card_eq (Nat.min_le_left _ _)
    let Rem := Det \ Z
    have hRem_card : Rem.card ≤ 2 * e := by
      have h1 : Rem.card + Z.card = Det.card := Finset.card_sdiff_add_card_eq_card hZsub
      omega
    obtain ⟨E0, hE0sub, hE0card⟩ : ∃ E0 ⊆ Rem, E0.card = min Rem.card e :=
      Finset.exists_subset_card_eq (Nat.min_le_left _ _)
    let E1 := Rem \ E0
    have hE1_card : E1.card ≤ e := by
      have h1 : E1.card + E0.card = Rem.card := Finset.card_sdiff_add_card_eq_card hE0sub
      omega
    let o : Fin m → Option ℕ := fun j =>
      if j ∈ Z then none
      else if j ∈ E0 then some (v1 j)
      else some (v0 j)
    have hnoisy0 : noisyG v0 o e z := by
      constructor
      · have hsub : Finset.univ.filter (fun j => o j = none) ⊆ Z := by
          intro j hj
          have ho := (Finset.mem_filter.mp hj).2
          by_contra hnj
          dsimp only [o] at ho
          simp only [hnj, ite_false] at ho
          split_ifs at ho
        calc (Finset.univ.filter (fun j => o j = none)).card ≤ Z.card := Finset.card_le_card hsub
          _ ≤ z := by rw [hZcard]; exact Nat.min_le_right _ _
      · have hsub : Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v0 j)) ⊆ E0 := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
          by_contra hne0
          dsimp only [o] at h1 h2
          by_cases hjZ : j ∈ Z
          · simp [hjZ] at h1
          · simp [hjZ, hne0] at h2
        calc (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v0 j))).card ≤ E0.card := Finset.card_le_card hsub
          _ ≤ e := by rw [hE0card]; exact Nat.min_le_right _ _
    have hnoisy1 : noisyG v1 o e z := by
      constructor
      · have hsub : Finset.univ.filter (fun j => o j = none) ⊆ Z := by
          intro j hj
          have ho := (Finset.mem_filter.mp hj).2
          by_contra hnj
          dsimp only [o] at ho
          simp only [hnj, ite_false] at ho
          split_ifs at ho
        calc (Finset.univ.filter (fun j => o j = none)).card ≤ Z.card := Finset.card_le_card hsub
          _ ≤ z := by rw [hZcard]; exact Nat.min_le_right _ _
      · have hsub : Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v1 j)) ⊆ E1 := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
          dsimp only [o] at h1 h2
          by_cases hjZ : j ∈ Z
          · simp [hjZ] at h1
          · by_cases hjE0 : j ∈ E0
            · simp [hjZ, hjE0] at h2
            · simp only [hjZ, hjE0, ite_false] at h2
              have hjDet : j ∈ Det := by
                by_contra hnd
                exact h2 (congrArg some (hdiff j hnd).symm)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hjDet, hjZ⟩, hjE0⟩
        calc (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v1 j))).card ≤ E1.card := Finset.card_le_card hsub
          _ ≤ e := hE1_card
    have h0safe : dec o ≤ 0 := by
      rw [hdec q A0 ∅ (fun _ h => by simp at h) v0 hv0_spec o hnoisy0 0]
      rw [safeOn_all_iff hq hqp A0 ∅ 0]
      intro Y hYq
      unfold sf
      by_cases hYe : Y = ∅
      · subst hYe; simp
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
        have hpc : q ≤ probeCost A0 ∅ Y := by
          obtain ⟨⟨I, _, hA, hIc⟩, _⟩ := probeCost_spec A0 ∅ Y
          rw [← hIc]
          calc q = (Finset.univ : Finset (Fin q)).card := by simp
            _ ≤ I.card := Finset.card_le_card (fun u _ => hA (i0, u) (Finset.mem_univ _) hi0)
        omega
    have h1safe := (hdec q AX ∅ (fun _ h => by simp at h) v1 hv1_spec o hnoisy1 0).mp h0safe
    have h1sf := (safeOn_all_iff hq hqp AX ∅ 0).mp h1safe X (le_of_eq hXq)
    have hpcX : probeCost AX ∅ X ≤ q - 1 := by
      let I0 : Finset (Fin q) := Finset.univ.filter (fun u => u.val < q - 1)
      have hI0c : I0.card = q - 1 := by
        have hbij : I0.card = (Finset.univ : Finset (Fin (q - 1))).card := by
          refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun v _ => ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      rw [← hI0c]
      apply (probeCost_spec AX ∅ X).2 I0 (fun _ h => by simp at h)
      intro e he hX1
      rcases (Finset.mem_filter.mp he).2 with hni | hlt
      · exact absurd hX1 hni
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    unfold sf at h1sf
    rw [hXq, min_self] at h1sf
    omega
  let defAnc : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => i.val < q)
  have hdefAnc_card : defAnc.card = q := by
    have hbij : defAnc.card = (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun v _ => ⟨⟨v.val, lt_of_lt_of_le v.isLt hqp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hhost_decomp : ∀ j : Fin m,
      ∃ (shore_j : Finset (Fin p)) (f_j : Fin (2 ^ d) → Fin p → Fin p)
        (anchor_j : Fin (2 ^ d) → Finset (Fin p)),
        (∀ v, (anchor_j v).card = q) ∧
        (∀ v i, f_j v (f_j v i) = i) ∧
        (∀ v i, f_j v i ≠ i →
          (i ∈ shore_j ↔ f_j v i ∉ shore_j) ∧ (i ∈ anchor_j v ↔ f_j v i ∉ anchor_j v)) ∧
        (∀ X : Finset (Fin p), X.card = q → detectsHost (q := q) (G j) (s j) (w j) X →
          ∃ v, ∀ i : Fin p, if f_j v i = i then (i ∈ X ↔ i ∈ anchor_j v) else (i ∈ X ↔ f_j v i ∉ X)) := by
    intro j
    obtain ⟨D, S, hDd, hbip⟩ := hbipart j
    let shore_j : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => s j i ∈ S)
    have hpow_le : (D.powerset).card ≤ Fintype.card (Fin (2 ^ d)) := by
      rw [Finset.card_powerset, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) hDd
    obtain ⟨ePow⟩ := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact hpow_le : Fintype.card {T // T ∈ D.powerset} ≤ Fintype.card (Fin (2 ^ d)))
    let FamT : Finset (Fin (n j)) → Finset (Finset (Fin p)) := fun T =>
      Finset.univ.filter (fun X : Finset (Fin p) =>
        X.card = q ∧ idealCost (q := q) (G j) (s j) (w j) = optCover (G j) (w j) + q ∧
        ∃ C : Finset (Fin (n j)), hitG (G j) C ∧ C.sum (w j) = optCover (G j) (w j) ∧
          C ∩ D = T ∧ ∀ i : Fin p, i ∈ X ↔ s j i ∉ C)
    have hFamT_closed : ∀ T : Finset (Fin (n j)),
        ∀ X1 ∈ FamT T, ∀ X2 ∈ FamT T,
          meetP shore_j X1 X2 ∈ FamT T ∧ joinP shore_j X1 X2 ∈ FamT T := by
      intro T X1 hX1 X2 hX2
      rcases (Finset.mem_filter.mp hX1).2 with ⟨hX1q, hid_eq, C1, hC1, hC1w, hC1D, hC1X⟩
      rcases (Finset.mem_filter.mp hX2).2 with ⟨hX2q, _, C2, hC2, hC2w, hC2D, hC2X⟩
      let CL : Finset (Fin (n j)) :=
        T ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ ((C1 ∪ C2) \ (S ∪ D))
      let CR : Finset (Fin (n j)) :=
        T ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ ((C1 ∩ C2) \ (S ∪ D))
      have hmem_D : ∀ u ∈ D, (u ∈ CL ↔ u ∈ T) ∧ (u ∈ CR ↔ u ∈ T) ∧ (u ∈ C1 ↔ u ∈ T) ∧ (u ∈ C2 ↔ u ∈ T) := by
        intro u huD
        have h1 : u ∈ C1 ↔ u ∈ T := by rw [← hC1D]; simp [huD]
        have h2 : u ∈ C2 ↔ u ∈ T := by rw [← hC2D]; simp [huD]
        simp [CL, CR, huD, h1, h2]
      have hmem_SD : ∀ u, u ∈ S → u ∉ D →
          (u ∈ CL ↔ u ∈ C1 ∧ u ∈ C2) ∧ (u ∈ CR ↔ u ∈ C1 ∨ u ∈ C2) := by
        intro u huS huD
        have huT : u ∉ T := fun h => huD (Finset.mem_inter.mp (hC1D.symm ▸ h)).2
        simp [CL, CR, huS, huD, huT]
      have hmem_nSD : ∀ u, u ∉ S → u ∉ D →
          (u ∈ CL ↔ u ∈ C1 ∨ u ∈ C2) ∧ (u ∈ CR ↔ u ∈ C1 ∧ u ∈ C2) := by
        intro u huS huD
        have huT : u ∉ T := fun h => huD (Finset.mem_inter.mp (hC1D.symm ▸ h)).2
        simp [CL, CR, huS, huD, huT]
      have hCL_hit : hitG (G j) CL := by
        intro edge hedge
        by_cases h1D : edge.1 ∈ D
        · by_cases h1T : edge.1 ∈ T
          · exact Or.inl ((hmem_D edge.1 h1D).1.mpr h1T)
          · have h1n1 : edge.1 ∉ C1 := fun h => h1T ((hmem_D edge.1 h1D).2.2.1.mp h)
            have h1n2 : edge.1 ∉ C2 := fun h => h1T ((hmem_D edge.1 h1D).2.2.2.mp h)
            have h21 : edge.2 ∈ C1 := (hC1 edge hedge).resolve_left h1n1
            have h22 : edge.2 ∈ C2 := (hC2 edge hedge).resolve_left h1n2
            right
            by_cases h2D : edge.2 ∈ D
            · exact (hmem_D edge.2 h2D).1.mpr ((hmem_D edge.2 h2D).2.2.1.mp h21)
            · by_cases h2S : edge.2 ∈ S
              · exact (hmem_SD edge.2 h2S h2D).1.mpr ⟨h21, h22⟩
              · exact (hmem_nSD edge.2 h2S h2D).1.mpr (Or.inl h21)
        · by_cases h2D : edge.2 ∈ D
          · by_cases h2T : edge.2 ∈ T
            · exact Or.inr ((hmem_D edge.2 h2D).1.mpr h2T)
            · have h2n1 : edge.2 ∉ C1 := fun h => h2T ((hmem_D edge.2 h2D).2.2.1.mp h)
              have h2n2 : edge.2 ∉ C2 := fun h => h2T ((hmem_D edge.2 h2D).2.2.2.mp h)
              have h11 : edge.1 ∈ C1 := (hC1 edge hedge).resolve_right h2n1
              have h12 : edge.1 ∈ C2 := (hC2 edge hedge).resolve_right h2n2
              left
              by_cases h1S : edge.1 ∈ S
              · exact (hmem_SD edge.1 h1S h1D).1.mpr ⟨h11, h12⟩
              · exact (hmem_nSD edge.1 h1S h1D).1.mpr (Or.inl h11)
          · have hbi := hbip edge hedge h1D h2D
            by_cases h1S : edge.1 ∈ S
            · have h2S : edge.2 ∉ S := hbi.mp h1S
              by_cases h1both : edge.1 ∈ C1 ∧ edge.1 ∈ C2
              · exact Or.inl ((hmem_SD edge.1 h1S h1D).1.mpr h1both)
              · right; apply (hmem_nSD edge.2 h2S h2D).1.mpr
                by_cases h11 : edge.1 ∈ C1
                · exact Or.inr ((hC2 edge hedge).resolve_left (fun h => h1both ⟨h11, h⟩))
                · exact Or.inl ((hC1 edge hedge).resolve_left h11)
            · have h2S : edge.2 ∈ S := by_contra fun h => h1S (hbi.mpr h)
              by_cases h2both : edge.2 ∈ C1 ∧ edge.2 ∈ C2
              · exact Or.inr ((hmem_SD edge.2 h2S h2D).1.mpr h2both)
              · left; apply (hmem_nSD edge.1 h1S h1D).1.mpr
                by_cases h21 : edge.2 ∈ C1
                · exact Or.inr ((hC2 edge hedge).resolve_right (fun h => h2both ⟨h21, h⟩))
                · exact Or.inl ((hC1 edge hedge).resolve_right h21)
      have hCR_hit : hitG (G j) CR := by
        intro edge hedge
        by_cases h1D : edge.1 ∈ D
        · by_cases h1T : edge.1 ∈ T
          · exact Or.inl ((hmem_D edge.1 h1D).2.1.mpr h1T)
          · have h1n1 : edge.1 ∉ C1 := fun h => h1T ((hmem_D edge.1 h1D).2.2.1.mp h)
            have h1n2 : edge.1 ∉ C2 := fun h => h1T ((hmem_D edge.1 h1D).2.2.2.mp h)
            have h21 : edge.2 ∈ C1 := (hC1 edge hedge).resolve_left h1n1
            have h22 : edge.2 ∈ C2 := (hC2 edge hedge).resolve_left h1n2
            right
            by_cases h2D : edge.2 ∈ D
            · exact (hmem_D edge.2 h2D).2.1.mpr ((hmem_D edge.2 h2D).2.2.1.mp h21)
            · by_cases h2S : edge.2 ∈ S
              · exact (hmem_SD edge.2 h2S h2D).2.mpr (Or.inl h21)
              · exact (hmem_nSD edge.2 h2S h2D).2.mpr ⟨h21, h22⟩
        · by_cases h2D : edge.2 ∈ D
          · by_cases h2T : edge.2 ∈ T
            · exact Or.inr ((hmem_D edge.2 h2D).2.1.mpr h2T)
            · have h2n1 : edge.2 ∉ C1 := fun h => h2T ((hmem_D edge.2 h2D).2.2.1.mp h)
              have h2n2 : edge.2 ∉ C2 := fun h => h2T ((hmem_D edge.2 h2D).2.2.2.mp h)
              have h11 : edge.1 ∈ C1 := (hC1 edge hedge).resolve_right h2n1
              have h12 : edge.1 ∈ C2 := (hC2 edge hedge).resolve_right h2n2
              left
              by_cases h1S : edge.1 ∈ S
              · exact (hmem_SD edge.1 h1S h1D).2.mpr (Or.inl h11)
              · exact (hmem_nSD edge.1 h1S h1D).2.mpr ⟨h11, h12⟩
          · have hbi := hbip edge hedge h1D h2D
            by_cases h1S : edge.1 ∈ S
            · have h2S : edge.2 ∉ S := hbi.mp h1S
              by_cases h2both : edge.2 ∈ C1 ∧ edge.2 ∈ C2
              · exact Or.inr ((hmem_nSD edge.2 h2S h2D).2.mpr h2both)
              · left; apply (hmem_SD edge.1 h1S h1D).2.mpr
                by_cases h21 : edge.2 ∈ C1
                · exact Or.inr ((hC2 edge hedge).resolve_right (fun h => h2both ⟨h21, h⟩))
                · exact Or.inl ((hC1 edge hedge).resolve_right h21)
            · have h2S : edge.2 ∈ S := by_contra fun h => h1S (hbi.mpr h)
              by_cases h1both : edge.1 ∈ C1 ∧ edge.1 ∈ C2
              · exact Or.inl ((hmem_nSD edge.1 h1S h1D).2.mpr h1both)
              · right; apply (hmem_SD edge.2 h2S h2D).2.mpr
                by_cases h11 : edge.1 ∈ C1
                · exact Or.inr ((hC2 edge hedge).resolve_left (fun h => h1both ⟨h11, h⟩))
                · exact Or.inl ((hC1 edge hedge).resolve_left h11)
      have hsum_eq : CL.sum (w j) + CR.sum (w j) = C1.sum (w j) + C2.sum (w j) := by
        have hrew : ∀ C : Finset (Fin (n j)), C.sum (w j) = ∑ u : Fin (n j), if u ∈ C then w j u else 0 :=
          fun C => by simp
        rw [hrew CL, hrew CR, hrew C1, hrew C2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        by_cases huD : u ∈ D
        · have h := hmem_D u huD
          by_cases huT : u ∈ T <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2, huT]
        · by_cases huS : u ∈ S
          · have h := hmem_SD u huS huD
            by_cases h1 : u ∈ C1 <;> by_cases h2 : u ∈ C2 <;> simp [h.1, h.2, h1, h2]
          · have h := hmem_nSD u huS huD
            by_cases h1 : u ∈ C1 <;> by_cases h2 : u ∈ C2 <;> simp [h.1, h.2, h1, h2]
      have hCL_ge := (optCover_spec (G j) (w j)).2 CL hCL_hit
      have hCR_ge := (optCover_spec (G j) (w j)).2 CR hCR_hit
      have hCLw : CL.sum (w j) = optCover (G j) (w j) := by omega
      have hCRw : CR.sum (w j) = optCover (G j) (w j) := by omega
      have hCLD : CL ∩ D = T := by
        ext u; simp only [Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact (hmem_D u h2).1.mp h1
        · intro huT
          have huD : u ∈ D := (Finset.mem_inter.mp (hC1D.symm ▸ huT)).2
          exact ⟨(hmem_D u huD).1.mpr huT, huD⟩
      have hCRD : CR ∩ D = T := by
        ext u; simp only [Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact (hmem_D u h2).2.1.mp h1
        · intro huT
          have huD : u ∈ D := (Finset.mem_inter.mp (hC1D.symm ▸ huT)).2
          exact ⟨(hmem_D u huD).2.1.mpr huT, huD⟩
      have hCL_om : ∀ i : Fin p, i ∈ meetP shore_j X1 X2 ↔ s j i ∉ CL := by
        intro i
        by_cases hiD : s j i ∈ D
        · have h := hmem_D (s j i) hiD
          have h1 : i ∈ X1 ↔ s j i ∉ T := by rw [hC1X i, h.2.2.1]
          have h2 : i ∈ X2 ↔ s j i ∉ T := by rw [hC2X i, h.2.2.2]
          by_cases hS : i ∈ shore_j <;> simp [meetP, hS, h1, h2, h.1]
        · by_cases hS : s j i ∈ S
          · have hiSh : i ∈ shore_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
            have h := (hmem_SD (s j i) hS hiD).1
            by_cases hc1 : s j i ∈ C1 <;> by_cases hc2 : s j i ∈ C2 <;>
              simp [meetP, hiSh, hC1X, hC2X, h, hc1, hc2]
          · have hiSh : i ∉ shore_j := fun hm => hS (Finset.mem_filter.mp hm).2
            have h := (hmem_nSD (s j i) hS hiD).1
            by_cases hc1 : s j i ∈ C1 <;> by_cases hc2 : s j i ∈ C2 <;>
              simp [meetP, hiSh, hC1X, hC2X, h, hc1, hc2]
      have hCR_om : ∀ i : Fin p, i ∈ joinP shore_j X1 X2 ↔ s j i ∉ CR := by
        intro i
        by_cases hiD : s j i ∈ D
        · have h := hmem_D (s j i) hiD
          have h1 : i ∈ X1 ↔ s j i ∉ T := by rw [hC1X i, h.2.2.1]
          have h2 : i ∈ X2 ↔ s j i ∉ T := by rw [hC2X i, h.2.2.2]
          by_cases hS : i ∈ shore_j <;> simp [joinP, hS, h1, h2, h.2.1]
        · by_cases hS : s j i ∈ S
          · have hiSh : i ∈ shore_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
            have h := (hmem_SD (s j i) hS hiD).2
            by_cases hc1 : s j i ∈ C1 <;> by_cases hc2 : s j i ∈ C2 <;>
              simp [joinP, hiSh, hC1X, hC2X, h, hc1, hc2]
          · have hiSh : i ∉ shore_j := fun hm => hS (Finset.mem_filter.mp hm).2
            have h := (hmem_nSD (s j i) hS hiD).2
            by_cases hc1 : s j i ∈ C1 <;> by_cases hc2 : s j i ∈ C2 <;>
              simp [joinP, hiSh, hC1X, hC2X, h, hc1, hc2]
      have hCL_ge_q : q ≤ (meetP shore_j X1 X2).card := by
        have h := ideal_le_cover_add_omitted (q := q) (hel j) CL hCL_hit
        have hfeq : Finset.univ.filter (fun i : Fin p => s j i ∉ CL) = meetP shore_j X1 X2 := by
          ext i; simp [hCL_om]
        rw [hfeq, hCLw, hid_eq] at h
        omega
      have hCR_ge_q : q ≤ (joinP shore_j X1 X2).card := by
        have h := ideal_le_cover_add_omitted (q := q) (hel j) CR hCR_hit
        have hfeq : Finset.univ.filter (fun i : Fin p => s j i ∉ CR) = joinP shore_j X1 X2 := by
          ext i; simp [hCR_om]
        rw [hfeq, hCRw, hid_eq] at h
        omega
      have hcard_sum : (meetP shore_j X1 X2).card + (joinP shore_j X1 X2).card = X1.card + X2.card := by
        have hrew : ∀ Z : Finset (Fin p), Z.card = ∑ i : Fin p, if i ∈ Z then 1 else 0 :=
          fun Z => by simp
        rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hP : i ∈ shore_j <;> by_cases h1 : i ∈ X1 <;> by_cases h2 : i ∈ X2 <;>
          simp [meetP, joinP, hP, h1, h2]
      have hCL_q : (meetP shore_j X1 X2).card = q := by omega
      have hCR_q : (joinP shore_j X1 X2).card = q := by omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCL_q, hid_eq, CL, hCL_hit, hCLw, hCLD, hCL_om⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCR_q, hid_eq, CR, hCR_hit, hCRw, hCRD, hCR_om⟩⟩
    have hex_v : ∀ v : Fin (2 ^ d),
        ∃ (fv : Fin p → Fin p) (av : Finset (Fin p)),
          av.card = q ∧ (∀ i, fv (fv i) = i) ∧
          (∀ i, fv i ≠ i → (i ∈ shore_j ↔ fv i ∉ shore_j) ∧ (i ∈ av ↔ fv i ∉ av)) ∧
          (∀ T : {T // T ∈ D.powerset}, ePow T = v → ∀ X ∈ FamT T.1,
            ∀ i : Fin p, if fv i = i then (i ∈ X ↔ i ∈ av) else (i ∈ X ↔ fv i ∉ X)) := by
      intro v
      by_cases hexT : ∃ T : {T // T ∈ D.powerset}, ePow T = v ∧ (FamT T.1).Nonempty
      · obtain ⟨T0, hT0v, hT0ne⟩ := hexT
        obtain ⟨fv, av, havc, hfvinv, hfvsh, hfvX⟩ :=
          lattice_pairing shore_j (FamT T0.1) hT0ne
            (fun X hX => (Finset.mem_filter.mp hX).2.1)
            (fun X hX Y hY => (hFamT_closed T0.1 X hX Y hY).1)
            (fun X hX Y hY => (hFamT_closed T0.1 X hX Y hY).2)
        refine ⟨fv, av, havc, hfvinv, hfvsh, ?_⟩
        intro T hTv X hX
        have hTT0 : T = T0 := ePow.injective (hTv.trans hT0v.symm)
        subst hTT0
        exact hfvX X hX
      · refine ⟨id, defAnc, hdefAnc_card, fun _ => rfl, fun _ h => absurd rfl h, ?_⟩
        intro T hTv X hX
        exfalso
        exact hexT ⟨T, hTv, ⟨X, hX⟩⟩
    let f_j : Fin (2 ^ d) → Fin p → Fin p := fun v => Classical.choose (hex_v v)
    let anchor_j : Fin (2 ^ d) → Finset (Fin p) := fun v => Classical.choose (Classical.choose_spec (hex_v v))
    have hspec_v : ∀ v, (anchor_j v).card = q ∧ (∀ i, f_j v (f_j v i) = i) ∧
        (∀ i, f_j v i ≠ i → (i ∈ shore_j ↔ f_j v i ∉ shore_j) ∧ (i ∈ anchor_j v ↔ f_j v i ∉ anchor_j v)) ∧
        (∀ T : {T // T ∈ D.powerset}, ePow T = v → ∀ X ∈ FamT T.1,
          ∀ i : Fin p, if f_j v i = i then (i ∈ X ↔ i ∈ anchor_j v) else (i ∈ X ↔ f_j v i ∉ X)) :=
      fun v => Classical.choose_spec (Classical.choose_spec (hex_v v))
    refine ⟨shore_j, f_j, anchor_j, fun v => (hspec_v v).1, fun v => (hspec_v v).2.1,
      fun v => (hspec_v v).2.2.1, ?_⟩
    intro X hXq ⟨hid_eq, C, hC, hCw, hCX⟩
    have hCD : C ∩ D ∈ D.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
    let T0 : {T // T ∈ D.powerset} := ⟨C ∩ D, hCD⟩
    refine ⟨ePow T0, (hspec_v (ePow T0)).2.2.2 T0 rfl X ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXq, hid_eq, C, hC, hCw, rfl, hCX⟩
  let shore : Fin m → Finset (Fin p) := fun j => Classical.choose (hhost_decomp j)
  let f : Fin m → Fin (2 ^ d) → Fin p → Fin p := fun j => Classical.choose (Classical.choose_spec (hhost_decomp j))
  let anchor : Fin m → Fin (2 ^ d) → Finset (Fin p) :=
    fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hhost_decomp j)))
  have hhs : ∀ j,
      (∀ v, (anchor j v).card = q) ∧
      (∀ v i, f j v (f j v i) = i) ∧
      (∀ v i, f j v i ≠ i →
        (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
      (∀ X : Finset (Fin p), X.card = q → detectsHost (q := q) (G j) (s j) (w j) X →
        ∃ v, ∀ i : Fin p, if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X)) :=
    fun j => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hhost_decomp j)))
  refine ⟨shore, f, anchor, fun j => (hhs j).1, fun j => (hhs j).2.1, fun j => (hhs j).2.2.1, ?_⟩
  intro X hXq
  calc 2 * e + z + 1
      ≤ (Finset.univ.filter (fun j : Fin m => detectsHost (q := q) (G j) (s j) (w j) X)).card := hdet_cnt X hXq
    _ ≤ (Finset.univ.filter (fun j : Fin m => ∃ v, ∀ i : Fin p,
          if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X))).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hhs j).2.2.2 X hXq hj.2⟩

private inductive HV (p d : ℕ) where
  | port (i : Fin p)
  | mid (i : Fin p)
  | inPort (i : Fin p)
  | comp (i : Fin p)
  | dPos (b : Fin d)
  | dNegT (b : Fin d)
  | dNegF (b : Fin d)
  | actT (v : Fin (2 ^ d))
  | auxF (v : Fin (2 ^ d))
  | actF (v : Fin (2 ^ d))
  | auxT (v : Fin (2 ^ d))
  | chk (v : Fin (2 ^ d)) (i : Fin p)
  deriving DecidableEq

private def hvEquiv (p d : ℕ) :
    HV p d ≃
      (Fin p ⊕ Fin p ⊕ Fin p ⊕ Fin p) ⊕
      (Fin d ⊕ Fin d ⊕ Fin d) ⊕
      (Fin (2 ^ d) ⊕ Fin (2 ^ d) ⊕ Fin (2 ^ d) ⊕ Fin (2 ^ d)) ⊕
      (Fin (2 ^ d) × Fin p) where
  toFun := fun x => match x with
    | .port i => .inl (.inl i)
    | .mid i => .inl (.inr (.inl i))
    | .inPort i => .inl (.inr (.inr (.inl i)))
    | .comp i => .inl (.inr (.inr (.inr i)))
    | .dPos b => .inr (.inl (.inl b))
    | .dNegT b => .inr (.inl (.inr (.inl b)))
    | .dNegF b => .inr (.inl (.inr (.inr b)))
    | .actT v => .inr (.inr (.inl (.inl v)))
    | .auxF v => .inr (.inr (.inl (.inr (.inl v))))
    | .actF v => .inr (.inr (.inl (.inr (.inr (.inl v)))))
    | .auxT v => .inr (.inr (.inl (.inr (.inr (.inr v)))))
    | .chk v i => .inr (.inr (.inr (v, i)))
  invFun := fun y => match y with
    | .inl (.inl i) => .port i
    | .inl (.inr (.inl i)) => .mid i
    | .inl (.inr (.inr (.inl i))) => .inPort i
    | .inl (.inr (.inr (.inr i))) => .comp i
    | .inr (.inl (.inl b)) => .dPos b
    | .inr (.inl (.inr (.inl b))) => .dNegT b
    | .inr (.inl (.inr (.inr b))) => .dNegF b
    | .inr (.inr (.inl (.inl v))) => .actT v
    | .inr (.inr (.inl (.inr (.inl v)))) => .auxF v
    | .inr (.inr (.inl (.inr (.inr (.inl v))))) => .actF v
    | .inr (.inr (.inl (.inr (.inr (.inr v))))) => .auxT v
    | .inr (.inr (.inr (v, i))) => .chk v i
  left_inv := by rintro (i | i | i | i | b | b | b | v | v | v | v | ⟨v, i⟩) <;> rfl
  right_inv := by
    rintro (((i | i | i | i) | (b | b | b) | (v | v | v | v) | ⟨v, i⟩)) <;> rfl

private instance instFintypeHV (p d : ℕ) : Fintype (HV p d) :=
  Fintype.ofEquiv _ (hvEquiv p d).symm

private lemma card_HV (p d : ℕ) :
    Fintype.card (HV p d) = 4 * p + 3 * d + (p + 4) * 2 ^ d := by
  rw [Fintype.card_congr (hvEquiv p d)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma match_card_eq_q {p q : ℕ} (shore : Finset (Fin p)) (f : Fin p → Fin p)
    (anchor : Finset (Fin p)) (hanc : anchor.card = q)
    (hinv : ∀ i, f (f i) = i)
    (hsh : ∀ i, f i ≠ i → (i ∈ shore ↔ f i ∉ shore) ∧ (i ∈ anchor ↔ f i ∉ anchor))
    (X : Finset (Fin p))
    (hmatch : ∀ i : Fin p, if f i = i then (i ∈ X ↔ i ∈ anchor) else (i ∈ X ↔ f i ∉ X)) :
    X.card = q := by
  classical
  have h2 : 2 * X.card = 2 * anchor.card := by
    have hrew : ∀ Z : Finset (Fin p), Z.card = ∑ i : Fin p, if i ∈ Z then 1 else 0 :=
      fun Z => by simp
    have hsum_f : ∀ Z : Finset (Fin p), ∑ i : Fin p, (if f i ∈ Z then 1 else 0) = Z.card := by
      intro Z
      let e : Fin p ≃ Fin p := ⟨f, f, hinv, hinv⟩
      rw [hrew Z]
      exact Fintype.sum_equiv e (fun i => if f i ∈ Z then 1 else 0) (fun i => if i ∈ Z then 1 else 0) (fun _ => rfl)
    calc 2 * X.card
        = (∑ i : Fin p, if i ∈ X then 1 else 0) + (∑ i : Fin p, if f i ∈ X then 1 else 0) := by
            rw [← hrew X, hsum_f X]; ring
      _ = ∑ i : Fin p, ((if i ∈ X then 1 else 0) + (if f i ∈ X then 1 else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin p, ((if i ∈ anchor then 1 else 0) + (if f i ∈ anchor then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            have hm := hmatch i
            by_cases hfix : f i = i
            · simp only [hfix, ite_true] at hm ⊢
              by_cases hi : i ∈ anchor <;> simp [hm, hi]
            · simp only [hfix, ite_false] at hm ⊢
              have ha := (hsh i hfix).2
              by_cases hfx : f i ∈ X <;> by_cases hfa : f i ∈ anchor <;> simp [hm, ha, hfx, hfa]
      _ = (∑ i : Fin p, if i ∈ anchor then 1 else 0) + (∑ i : Fin p, if f i ∈ anchor then 1 else 0) := by
            rw [Finset.sum_add_distrib]
      _ = 2 * anchor.card := by rw [← hrew anchor, hsum_f anchor]; ring
  omega

private lemma exists_fin_testBit (d : ℕ) :
    ∀ P : Fin d → Bool, ∃ v : Fin (2 ^ d), ∀ b : Fin d, v.val.testBit b.val = P b := by
  induction d with
  | zero =>
    intro P
    exact ⟨⟨0, by simp⟩, fun b => Fin.elim0 b⟩
  | succ d ih =>
    intro P
    obtain ⟨v0, hv0⟩ := ih (fun b : Fin d => P ⟨b.val + 1, by omega⟩)
    let bit0 : ℕ := if P ⟨0, by omega⟩ then 1 else 0
    have hlt : 2 * v0.val + bit0 < 2 ^ (d + 1) := by
      have h1 := v0.isLt
      have h2 : bit0 ≤ 1 := by dsimp only [bit0]; split_ifs <;> omega
      rw [pow_succ']
      omega
    refine ⟨⟨2 * v0.val + bit0, hlt⟩, fun b => ?_⟩
    rcases b with ⟨k, hk⟩
    cases k with
    | zero =>
      dsimp only [bit0]
      cases hP : P ⟨0, by omega⟩
      · simp
      · simp
    | succ k' =>
      have hbit : (2 * v0.val + bit0).testBit (k' + 1) = v0.val.testBit k' := by
        dsimp only [bit0]
        cases P ⟨0, by omega⟩
        · simp [Nat.testBit_succ]
        · simp only [ite_true]
          rw [Nat.testBit_succ]
          have hdiv : (2 * v0.val + 1) / 2 = v0.val := by omega
          rw [hdiv]
      rw [hbit]
      exact hv0 ⟨k', by omega⟩

private lemma exists_testBit_ne_of_ne {d : ℕ} (v w : Fin (2 ^ d)) (hne : v ≠ w) :
    ∃ b : Fin d, v.val.testBit b.val ≠ w.val.testBit b.val := by
  by_contra hall
  push Not at hall
  apply hne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · exact hall ⟨k, hk⟩
  · have hpow : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : v.val.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hpow)
    have h2 : w.val.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt hpow)
    rw [h1, h2]

private def hostM (p : ℕ) : ℕ := p + 2
private def hostB0 (p : ℕ) : ℕ := (2 * p + 4) * hostM p
private def hostWbit (p d : ℕ) : ℕ := 2 * (2 ^ d + 1) * (4 * hostB0 p)
private def hostOpt0 (p d : ℕ) : ℕ :=
  d * hostWbit p d + 2 * p * hostM p + 2 ^ d * (2 * hostB0 p + p * hostM p) - (p + 2) * hostM p

open Classical in
private def hostSv {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (v : Fin (2 ^ d)) : ℕ :=
  (Finset.univ.filter (fun i : Fin p => f v i = i)).card +
  (Finset.univ.filter (fun i : Fin p => f v i ≠ i ∧ i ∈ shore)).card

private lemma hostSv_le {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (v : Fin (2 ^ d)) : hostSv shore f v ≤ p := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin p => f v i = i))
      (Finset.univ.filter (fun i : Fin p => f v i ≠ i ∧ i ∈ shore)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  calc hostSv shore f v
      = (Finset.univ.filter (fun i : Fin p => f v i = i) ∪
         Finset.univ.filter (fun i : Fin p => f v i ≠ i ∧ i ∈ shore)).card :=
           (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
    _ = p := by simp

open Classical in
private def hostChkShore {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p)) (v : Fin (2 ^ d)) (i : Fin p) : Bool :=
  if f v i = i then
    if i ∈ anchor v then decide (i ∈ shore) else decide (i ∉ shore)
  else
    decide (i ∉ shore)

open Classical in
private def hostShoreV {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p)) : HV p d → Bool
  | .port i => decide (i ∈ shore)
  | .mid i => decide (i ∉ shore)
  | .inPort i => decide (i ∈ shore)
  | .comp i => decide (i ∉ shore)
  | .dPos _ => true
  | .dNegT _ => true
  | .dNegF _ => false
  | .actT _ => true
  | .auxF _ => false
  | .actF _ => false
  | .auxT _ => true
  | .chk v i => hostChkShore shore f anchor v i

open Classical in
private def hostW {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p) : HV p d → ℕ
  | .port _ => 1
  | .mid _ => hostM p
  | .inPort _ => 2 * hostM p - 1
  | .comp _ => hostM p
  | .dPos _ => hostWbit p d
  | .dNegT _ => hostWbit p d / 2
  | .dNegF _ => hostWbit p d / 2
  | .actT _ => hostB0 p - hostM p
  | .auxF _ => hostB0 p
  | .actF v => hostB0 p - (p + 1 - hostSv shore f v) * hostM p
  | .auxT _ => hostB0 p
  | .chk _ _ => hostM p

private def hostRawEdge {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p)) (u v : HV p d) : Prop :=
  (∃ i, u = .port i ∧ v = .mid i) ∨
  (∃ i, u = .mid i ∧ v = .inPort i) ∨
  (∃ i, u = .inPort i ∧ v = .comp i) ∨
  (∃ b, u = .dPos b ∧ v = .dNegT b) ∨
  (∃ b, u = .dPos b ∧ v = .dNegF b) ∨
  (∃ w b, w.val.testBit b.val = true ∧ u = .dPos b ∧ v = .auxF w) ∨
  (∃ w b, w.val.testBit b.val = false ∧ u = .dNegT b ∧ v = .auxF w) ∨
  (∃ w b, w.val.testBit b.val = true ∧ u = .dPos b ∧ v = .auxT w) ∨
  (∃ w b, w.val.testBit b.val = false ∧ u = .dNegF b ∧ v = .auxT w) ∨
  (∃ w, u = .actT w ∧ v = .auxF w) ∨
  (∃ w, u = .actF w ∧ v = .auxT w) ∨
  (∃ w i, hostChkShore shore f anchor w i = false ∧ u = .actT w ∧ v = .chk w i) ∨
  (∃ w i, hostChkShore shore f anchor w i = true ∧ u = .actF w ∧ v = .chk w i) ∨
  (∃ w i, f w i = i ∧ i ∈ anchor w ∧ u = .comp i ∧ v = .chk w i) ∨
  (∃ w i, f w i = i ∧ i ∉ anchor w ∧ u = .inPort i ∧ v = .chk w i) ∨
  (∃ w i, f w i ≠ i ∧ i ∈ shore ∧ u = .inPort i ∧ v = .chk w i) ∨
  (∃ w i, f w i ≠ i ∧ i ∈ shore ∧ u = .comp (f w i) ∧ v = .chk w i) ∨
  (∃ w i, f w i ≠ i ∧ i ∉ shore ∧ u = .inPort i ∧ v = .chk w i) ∨
  (∃ w i, f w i ≠ i ∧ i ∉ shore ∧ u = .comp (f w i) ∧ v = .chk w i)

private lemma host_rawEdge_bip {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p))
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v))
    (u v : HV p d) (hr : hostRawEdge shore f anchor u v)
    (huD : ∀ b, u ≠ .dPos b) (hvD : ∀ b, v ≠ .dPos b) :
    hostShoreV shore f anchor u ≠ hostShoreV shore f anchor v := by
  classical
  rcases hr with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
    ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨w, b, _, rfl, rfl⟩ | ⟨w, b, _, rfl, rfl⟩ |
    ⟨w, b, _, rfl, rfl⟩ | ⟨w, b, _, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ |
    ⟨w, i, hc, rfl, rfl⟩ | ⟨w, i, hc, rfl, rfl⟩ |
    ⟨w, i, hfix, hanc_i, rfl, rfl⟩ | ⟨w, i, hfix, hanc_i, rfl, rfl⟩ |
    ⟨w, i, hne, hish, rfl, rfl⟩ | ⟨w, i, hne, hish, rfl, rfl⟩ |
    ⟨w, i, hne, hish, rfl, rfl⟩ | ⟨w, i, hne, hish, rfl, rfl⟩
  · by_cases hi : i ∈ shore <;> simp [hostShoreV, hi]
  · by_cases hi : i ∈ shore <;> simp [hostShoreV, hi]
  · by_cases hi : i ∈ shore <;> simp [hostShoreV, hi]
  · exact absurd rfl (huD b)
  · exact absurd rfl (huD b)
  · exact absurd rfl (huD b)
  · simp [hostShoreV]
  · exact absurd rfl (huD b)
  · simp [hostShoreV]
  · simp [hostShoreV]
  · simp [hostShoreV]
  · simp [hostShoreV, hc]
  · simp [hostShoreV, hc]
  · by_cases hi : i ∈ shore <;> simp [hostShoreV, hostChkShore, hfix, hanc_i, hi]
  · by_cases hi : i ∈ shore <;> simp [hostShoreV, hostChkShore, hfix, hanc_i, hi]
  · simp [hostShoreV, hostChkShore, hne, hish]
  · have hfn : f w i ∉ shore := (hsh w i hne).1.mp hish
    simp [hostShoreV, hostChkShore, hne, hish, hfn]
  · simp [hostShoreV, hostChkShore, hne, hish]
  · have hfn : f w i ∈ shore := by_contra fun h => hish ((hsh w i hne).1.mpr h)
    simp [hostShoreV, hostChkShore, hne, hish, hfn]

private lemma host_rawEdge_irrefl {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p)) (x : HV p d) :
    ¬ hostRawEdge shore f anchor x x := by
  intro hr
  rcases hr with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ |
    ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨w, b, _, h1, h2⟩ | ⟨w, b, _, h1, h2⟩ |
    ⟨w, b, _, h1, h2⟩ | ⟨w, b, _, h1, h2⟩ | ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩ |
    ⟨w, i, _, h1, h2⟩ | ⟨w, i, _, h1, h2⟩ |
    ⟨w, i, _, _, h1, h2⟩ | ⟨w, i, _, _, h1, h2⟩ |
    ⟨w, i, _, _, h1, h2⟩ | ⟨w, i, _, _, h1, h2⟩ |
    ⟨w, i, _, _, h1, h2⟩ | ⟨w, i, _, _, h1, h2⟩ <;>
    exact absurd (h1.symm.trans h2) (by intro heq; cases heq)

private lemma host_sum_decomp {p d : ℕ} (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (C : Finset (HV p d)) :
    C.sum (hostW shore f) =
      (∑ i : Fin p, ((if HV.port i ∈ C then 1 else 0) + (if HV.mid i ∈ C then hostM p else 0) +
        (if HV.inPort i ∈ C then 2 * hostM p - 1 else 0) + (if HV.comp i ∈ C then hostM p else 0))) +
      (∑ b : Fin d, ((if HV.dPos b ∈ C then hostWbit p d else 0) +
        (if HV.dNegT b ∈ C then hostWbit p d / 2 else 0) + (if HV.dNegF b ∈ C then hostWbit p d / 2 else 0))) +
      (∑ v : Fin (2 ^ d), ((if HV.actT v ∈ C then hostB0 p - hostM p else 0) +
        (if HV.auxF v ∈ C then hostB0 p else 0) +
        (if HV.actF v ∈ C then hostB0 p - (p + 1 - hostSv shore f v) * hostM p else 0) +
        (if HV.auxT v ∈ C then hostB0 p else 0) +
        (∑ i : Fin p, if HV.chk v i ∈ C then hostM p else 0))) := by
  classical
  have h1 : C.sum (hostW shore f) = ∑ x : HV p d, if x ∈ C then hostW shore f x else 0 := by simp
  rw [h1]
  rw [Fintype.sum_equiv (hvEquiv p d) _ (fun y => if (hvEquiv p d).symm y ∈ C then hostW shore f ((hvEquiv p d).symm y) else 0) (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hvEquiv, Equiv.coe_fn_symm_mk, hostW,
    Finset.sum_add_distrib]
  ac_rfl

private lemma host_canon_cov {p q d : ℕ}
    (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p))
    (hanc : ∀ v, (anchor v).card = q)
    (hinv : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v))
    (v0 : Fin (2 ^ d)) (X : Finset (Fin p))
    (hmatch : ∀ i : Fin p, if f v0 i = i then (i ∈ X ↔ i ∈ anchor v0) else (i ∈ X ↔ f v0 i ∉ X))
    (Y : Finset (Fin p)) (hYX : Y ⊆ X) :
    ∃ CV : Finset (HV p d),
      (∀ u v : HV p d, hostRawEdge shore f anchor u v → u ∈ CV ∨ v ∈ CV) ∧
      CV.sum (hostW shore f) = hostOpt0 p d + (q - Y.card) ∧
      ∀ i : Fin p, HV.port i ∉ CV ↔ i ∈ Y := by
  classical
  let V := HV p d
  let M : ℕ := hostM p
  let B0 : ℕ := hostB0 p
  let Wbit : ℕ := hostWbit p d
  let Sv : Fin (2 ^ d) → ℕ := hostSv shore f
  let opt0 : ℕ := hostOpt0 p d
  have hM_le_B0 : M ≤ B0 := by
    calc M = 1 * M := by ring
      _ ≤ (2 * p + 4) * M := Nat.mul_le_mul_right M (by omega)
  have hp1M_le_B0 : (p + 1) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
  have hp2M_le_B0 : (p + 2) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
  have hopt0_sub : (p + 2) * M ≤ 2 ^ d * (2 * B0 + p * M) := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hB0 : (p + 2) * M ≤ 2 * B0 + p * M := by omega
    calc (p + 2) * M ≤ 2 * B0 + p * M := hB0
      _ = 1 * (2 * B0 + p * M) := by ring
      _ ≤ 2 ^ d * (2 * B0 + p * M) := Nat.mul_le_mul_right _ h2d
  have hSv_le : ∀ v : Fin (2 ^ d), Sv v ≤ p := hostSv_le shore f
  have hXq : X.card = q := match_card_eq_q shore (f v0) (anchor v0) (hanc v0) (hinv v0) (hsh v0) X hmatch
  let CV : Finset V := Finset.univ.filter (fun x => match x with
    | .port i => i ∉ Y
    | .mid i => i ∈ X
    | .inPort i => i ∉ X
    | .comp i => i ∈ X
    | .dPos b => v0.val.testBit b.val = true
    | .dNegT b => v0.val.testBit b.val = false
    | .dNegF b => v0.val.testBit b.val = false
    | .actT v => v = v0
    | .auxF v => v ≠ v0
    | .actF v => v = v0
    | .auxT v => v ≠ v0
    | .chk v i => v ≠ v0 ∨ (f v i ≠ i ∧ i ∈ X))
  refine ⟨CV, ?_, ?_, ?_⟩
  · intro u v hr
    rcases hr with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨v, b, ht, rfl, rfl⟩ | ⟨v, b, hf, rfl, rfl⟩ |
      ⟨v, b, ht, rfl, rfl⟩ | ⟨v, b, hf, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ |
      ⟨v, i, _, rfl, rfl⟩ | ⟨v, i, _, rfl, rfl⟩ |
      ⟨v, i, hfix, hanc_i, rfl, rfl⟩ | ⟨v, i, hfix, hanc_i, rfl, rfl⟩ |
      ⟨v, i, hne, hish, rfl, rfl⟩ | ⟨v, i, hne, hish, rfl, rfl⟩ |
      ⟨v, i, hne, hish, rfl, rfl⟩ | ⟨v, i, hne, hish, rfl, rfl⟩
    · by_cases hi : i ∈ Y
      · right; simp [CV, hYX hi]
      · left; simp [CV, hi]
    · by_cases hi : i ∈ X <;> simp [CV, hi]
    · by_cases hi : i ∈ X <;> simp [CV, hi]
    · cases htb : v0.val.testBit b.val <;> simp [CV, htb]
    · cases htb : v0.val.testBit b.val <;> simp [CV, htb]
    · by_cases hvv : v = v0
      · subst hvv; left; simp [CV, ht]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv; left; simp [CV, hf]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv; left; simp [CV, ht]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv; left; simp [CV, hf]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0 <;> simp [CV, hvv]
    · by_cases hvv : v = v0 <;> simp [CV, hvv]
    · by_cases hvv : v = v0 <;> simp [CV, hvv]
    · by_cases hvv : v = v0 <;> simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv; left
        have hm0 := hmatch i; simp only [hfix, ite_true] at hm0
        simp [CV, hm0.mpr hanc_i]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv; left
        have hm0 := hmatch i; simp only [hfix, ite_true] at hm0
        simp [CV, show i ∉ X from fun h => hanc_i (hm0.mp h)]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv
        by_cases hi : i ∈ X
        · right; simp [CV, hne, hi]
        · left; simp [CV, hi]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv
        by_cases hi : i ∈ X
        · right; simp [CV, hne, hi]
        · left
          have hm0 := hmatch i; simp only [hne, ite_false] at hm0
          have hfiX : f v i ∈ X := by_contra fun h => hi (hm0.mpr h)
          simp [CV, hfiX]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv
        by_cases hi : i ∈ X
        · right; simp [CV, hne, hi]
        · left; simp [CV, hi]
      · right; simp [CV, hvv]
    · by_cases hvv : v = v0
      · subst hvv
        by_cases hi : i ∈ X
        · right; simp [CV, hne, hi]
        · left
          have hm0 := hmatch i; simp only [hne, ite_false] at hm0
          have hfiX : f v i ∈ X := by_contra fun h => hi (hm0.mpr h)
          simp [CV, hfiX]
      · right; simp [CV, hvv]
  · rw [host_sum_decomp]
    have hport_sum : (∑ i : Fin p, ((if HV.port i ∈ CV then 1 else 0) + (if HV.mid i ∈ CV then M else 0) +
        (if HV.inPort i ∈ CV then 2 * M - 1 else 0) + (if HV.comp i ∈ CV then M else 0))) =
        2 * p * M + (q - Y.card) := by
      have h1 : ∀ i : Fin p,
          ((if HV.port i ∈ CV then 1 else 0) + (if HV.mid i ∈ CV then M else 0) +
           (if HV.inPort i ∈ CV then 2 * M - 1 else 0) + (if HV.comp i ∈ CV then M else 0)) =
          2 * M + (if i ∈ X \ Y then 1 else 0) := by
        intro i
        by_cases hiX : i ∈ X
        · by_cases hiY : i ∈ Y
          · simp [CV, hiX, hiY]; omega
          · simp [CV, hiX, hiY]; omega
        · have hniY : i ∉ Y := fun h => hiX (hYX h)
          simp [CV, hiX, hniY]; dsimp only [M, hostM]; omega
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      have hc1 : (∑ _i : Fin p, 2 * M) = 2 * p * M := by simp; ring
      have hc2 : (∑ i : Fin p, if i ∈ X \ Y then 1 else 0) = (X \ Y).card := by
        simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hc1, hc2, Finset.card_sdiff_of_subset hYX, hXq]
    have hbit_sum : (∑ b : Fin d, ((if HV.dPos b ∈ CV then Wbit else 0) +
        (if HV.dNegT b ∈ CV then Wbit / 2 else 0) + (if HV.dNegF b ∈ CV then Wbit / 2 else 0))) =
        d * Wbit := by
      have h1 : ∀ b : Fin d,
          ((if HV.dPos b ∈ CV then Wbit else 0) +
           (if HV.dNegT b ∈ CV then Wbit / 2 else 0) + (if HV.dNegF b ∈ CV then Wbit / 2 else 0)) = Wbit := by
        intro b
        have heven : Wbit / 2 + Wbit / 2 = Wbit := by
          have hW : Wbit = 2 * ((2 ^ d + 1) * (4 * B0)) := by dsimp only [Wbit, hostWbit]; ring
          omega
        cases htb : v0.val.testBit b.val <;> simp [CV, htb, heven]
      simp [h1]
    have hchk0 : (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0) = (p - Sv v0) * M := by
      have h1 : ∀ i : Fin p, (if HV.chk v0 i ∈ CV then M else 0) =
          if (f v0 i ≠ i ∧ i ∈ X) then M else 0 := by
        intro i; simp [CV]
      simp_rw [h1]
      have hcard_eq : (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ X)).card =
          (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore)).card := by
        refine Finset.card_bij (fun i _ => if i ∈ shore then i else f v0 i) ?_ ?_ ?_
        · intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨hne, _⟩
          by_cases hish : i ∈ shore
          · simp [hish, hne]
          · have hfsh : f v0 i ∈ shore := by_contra fun h => hish ((hsh v0 i hne).1.mpr h)
            have hfne : f v0 (f v0 i) ≠ f v0 i := by rw [hinv v0 i]; exact hne.symm
            simp [hish, hfsh, hfne]
        · intro i1 h1 i2 h2 hEq
          rcases (Finset.mem_filter.mp h1).2 with ⟨hne1, hx1⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨hne2, hx2⟩
          by_cases hs1 : i1 ∈ shore <;> by_cases hs2 : i2 ∈ shore
          · simpa [hs1, hs2] using hEq
          · simp only [hs1, hs2, ite_true, ite_false] at hEq
            have hm2 := hmatch i2; simp only [hne2, ite_false] at hm2
            exact absurd (hEq ▸ hx1) (hm2.mp hx2)
          · simp only [hs1, hs2, ite_true, ite_false] at hEq
            have hm1 := hmatch i1; simp only [hne1, ite_false] at hm1
            exact absurd (hEq.symm ▸ hx2) (hm1.mp hx1)
          · simp only [hs1, hs2, ite_false] at hEq
            have := congrArg (f v0) hEq
            simpa [hinv v0] using this
        · intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨hne, hshj⟩
          by_cases hjX : j ∈ X
          · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hjX⟩, by simp [hshj]⟩
          · have hfjSh : f v0 j ∉ shore := (hsh v0 j hne).1.mp hshj
            have hm := hmatch j; simp only [hne, ite_false] at hm
            have hfjX : f v0 j ∈ X := by_contra fun h => hjX (hm.mpr h)
            have hfne : f v0 (f v0 j) ≠ f v0 j := by rw [hinv v0 j]; exact hne.symm
            exact ⟨f v0 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfne, hfjX⟩, by simp [hfjSh, hinv v0]⟩
      have htot : (Finset.univ.filter (fun i : Fin p => f v0 i = i)).card +
          2 * (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore)).card = p := by
        have hpair : (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∉ shore)).card =
            (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore)).card := by
          refine Finset.card_bij (fun i _ => f v0 i) ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨hne, hns⟩
            have hfsh : f v0 i ∈ shore := by_contra fun h => hns ((hsh v0 i hne).1.mpr h)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv v0 i]; exact hne.symm, hfsh⟩
          · intro a _ b _ h; have := congrArg (f v0) h; simpa [hinv v0] using this
          · intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨hne, hshj⟩
            exact ⟨f v0 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv v0 j]; exact hne.symm, (hsh v0 j hne).1.mp hshj⟩, hinv v0 j⟩
        have hu1 : Finset.univ.filter (fun i : Fin p => f v0 i ≠ i) =
            Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore) ∪
            Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∉ shore) := by
          ext i; simp; tauto
        have hd1 : Disjoint (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore))
            (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∉ shore)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hu2 : Finset.univ.filter (fun i : Fin p => f v0 i = i) ∪
            Finset.univ.filter (fun i : Fin p => f v0 i ≠ i) = Finset.univ := by
          ext i; simp [em]
        have hd2 : Disjoint (Finset.univ.filter (fun i : Fin p => f v0 i = i))
            (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hc : (Finset.univ.filter (fun i : Fin p => f v0 i = i)).card +
            (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i)).card = p := by
          rw [← Finset.card_union_of_disjoint hd2, hu2]; simp
        rw [hu1, Finset.card_union_of_disjoint hd1, hpair] at hc
        omega
      have hsum_chk : (∑ i : Fin p, if (f v0 i ≠ i ∧ i ∈ X) then M else 0) =
          (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ X)).card * M := by
        simp [Finset.sum_ite]
      rw [hsum_chk, hcard_eq]
      have hdiff : p - Sv v0 = (Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore)).card := by
        dsimp only [Sv, hostSv]; omega
      rw [hdiff]
    have hpat_sum : (∑ v : Fin (2 ^ d), ((if HV.actT v ∈ CV then B0 - M else 0) +
        (if HV.auxF v ∈ CV then B0 else 0) +
        (if HV.actF v ∈ CV then B0 - (p + 1 - Sv v) * M else 0) +
        (if HV.auxT v ∈ CV then B0 else 0) +
        (∑ i : Fin p, if HV.chk v i ∈ CV then M else 0))) =
        2 ^ d * (2 * B0 + p * M) - (p + 2) * M := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
      have hv0_term : ((if HV.actT v0 ∈ CV then B0 - M else 0) +
          (if HV.auxF v0 ∈ CV then B0 else 0) +
          (if HV.actF v0 ∈ CV then B0 - (p + 1 - Sv v0) * M else 0) +
          (if HV.auxT v0 ∈ CV then B0 else 0) +
          (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0)) =
          2 * B0 - 2 * M := by
        simp only [CV, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
          ite_true, ite_false, add_zero] at hchk0 ⊢
        rw [hchk0]
        have hSv := hSv_le v0
        have h1 : (p + 1 - Sv v0) * M ≤ B0 :=
          le_trans (Nat.mul_le_mul_right M (by omega)) hp1M_le_B0
        have h3 : (p + 1 - Sv v0) * M = (p - Sv v0) * M + M := by
          have : p + 1 - Sv v0 = (p - Sv v0) + 1 := by omega
          rw [this]; ring
        omega
      have hrest : (∑ v ∈ Finset.univ.erase v0, ((if HV.actT v ∈ CV then B0 - M else 0) +
          (if HV.auxF v ∈ CV then B0 else 0) +
          (if HV.actF v ∈ CV then B0 - (p + 1 - Sv v) * M else 0) +
          (if HV.auxT v ∈ CV then B0 else 0) +
          (∑ i : Fin p, if HV.chk v i ∈ CV then M else 0))) =
          (2 ^ d - 1) * (2 * B0 + p * M) := by
        have h1 : ∀ v ∈ Finset.univ.erase v0,
            ((if HV.actT v ∈ CV then B0 - M else 0) +
             (if HV.auxF v ∈ CV then B0 else 0) +
             (if HV.actF v ∈ CV then B0 - (p + 1 - Sv v) * M else 0) +
             (if HV.auxT v ∈ CV then B0 else 0) +
             (∑ i : Fin p, if HV.chk v i ∈ CV then M else 0)) = 2 * B0 + p * M := by
          intro v hv
          have hne : v ≠ v0 := (Finset.mem_erase.mp hv).1
          simp [CV, hne]
          ring
        rw [Finset.sum_congr rfl h1]
        simp
      rw [hv0_term, hrest]
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hpm : (p + 2) * M = p * M + 2 * M := by ring
      have hsplit : 2 ^ d * (2 * B0 + p * M) = (2 ^ d - 1) * (2 * B0 + p * M) + (2 * B0 + p * M) := by
        have : 2 ^ d = (2 ^ d - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      omega
    rw [hport_sum, hbit_sum, hpat_sum]
    change _ = d * Wbit + 2 * p * M + 2 ^ d * (2 * B0 + p * M) - (p + 2) * M + (q - Y.card)
    omega
  · intro i
    simp [CV]

private lemma host_cover_lb {p q d : ℕ} (hqp : q ≤ p)
    (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p))
    (hanc : ∀ v, (anchor v).card = q)
    (hinv : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v))
    (CV : Finset (HV p d))
    (hhitV : ∀ u v : HV p d, hostRawEdge shore f anchor u v → u ∈ CV ∨ v ∈ CV) :
    hostOpt0 p d ≤ CV.sum (hostW shore f) ∧
    ((∀ i : Fin p, HV.port i ∈ CV) → hostOpt0 p d + q ≤ CV.sum (hostW shore f)) := by
  classical
  let V := HV p d
  let M : ℕ := hostM p
  let B0 : ℕ := hostB0 p
  let Wbit : ℕ := hostWbit p d
  let Sv : Fin (2 ^ d) → ℕ := hostSv shore f
  let chkShore : Fin (2 ^ d) → Fin p → Bool := hostChkShore shore f anchor
  let opt0 : ℕ := hostOpt0 p d
  have hM_le_B0 : M ≤ B0 := by
    calc M = 1 * M := by ring
      _ ≤ (2 * p + 4) * M := Nat.mul_le_mul_right M (by omega)
  have hp1M_le_B0 : (p + 1) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
  have hp2M_le_B0 : (p + 2) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
  have h2p2M_le_B0 : (2 * p + 2) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
  have hWbit_half : Wbit / 2 = (2 ^ d + 1) * (4 * B0) := by
    have hW : Wbit = 2 * ((2 ^ d + 1) * (4 * B0)) := by dsimp only [Wbit, hostWbit]; ring
    omega
  have hSv_le : ∀ v : Fin (2 ^ d), Sv v ≤ p := hostSv_le shore f
  have hopt0_sub : (p + 2) * M ≤ 2 ^ d * (2 * B0 + p * M) := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hB0 : (p + 2) * M ≤ 2 * B0 + p * M := by omega
    calc (p + 2) * M ≤ 2 * B0 + p * M := hB0
      _ = 1 * (2 * B0 + p * M) := by ring
      _ ≤ 2 ^ d * (2 * B0 + p * M) := Nat.mul_le_mul_right _ h2d
  let portCost : Fin p → ℕ := fun i =>
      (if HV.port i ∈ CV then 1 else 0) + (if HV.mid i ∈ CV then M else 0) +
      (if HV.inPort i ∈ CV then 2 * M - 1 else 0) + (if HV.comp i ∈ CV then M else 0)
  have hport_i : ∀ i : Fin p, 2 * M ≤ portCost i := by
    intro i
    dsimp only [portCost]
    have he1 := hhitV _ _ (Or.inl ⟨i, rfl, rfl⟩)
    have he2 := hhitV _ _ (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
    have he3 := hhitV _ _ (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))
    by_cases hp : HV.port i ∈ CV <;> by_cases hm : HV.mid i ∈ CV <;>
    by_cases hi : HV.inPort i ∈ CV <;> by_cases hc : HV.comp i ∈ CV <;>
    simp only [hp, hm, hi, hc, ite_true, ite_false, or_false, false_or] at he1 he2 he3 ⊢ <;>
    try omega
    all_goals exact False.elim (by tauto)
  let excessPort : Fin p → ℕ := fun i => portCost i - 2 * M
  have hport_sum_eq : (∑ i : Fin p, portCost i) = 2 * p * M + ∑ i : Fin p, excessPort i := by
    have h1 : ∀ i : Fin p, portCost i = 2 * M + excessPort i := fun i => by
      have := hport_i i; dsimp only [excessPort]; omega
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    have hc : (∑ _i : Fin p, 2 * M) = 2 * p * M := by simp; ring
    rw [hc]
  have hexcess_both : ∀ i : Fin p, HV.inPort i ∈ CV → HV.comp i ∈ CV → M ≤ excessPort i := by
    intro i hi hc
    have he1 := hhitV _ _ (Or.inl ⟨i, rfl, rfl⟩)
    dsimp only [excessPort, portCost]
    by_cases hp : HV.port i ∈ CV <;> by_cases hm : HV.mid i ∈ CV <;>
      simp only [hp, hm, hi, hc, ite_true, ite_false, or_false, false_or] at he1 ⊢ <;>
      try omega
    all_goals exact False.elim (by tauto)
  have hexcess_out : ∀ i : Fin p, HV.port i ∈ CV → HV.inPort i ∉ CV → 1 ≤ excessPort i := by
    intro i hp hni
    have he2 := hhitV _ _ (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
    have he3 := hhitV _ _ (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))
    have hm : HV.mid i ∈ CV := he2.resolve_right hni
    have hc : HV.comp i ∈ CV := he3.resolve_left hni
    dsimp only [excessPort, portCost]
    simp only [hp, hm, hni, hc, ite_true, ite_false]
    omega
  let bitCost : Fin d → ℕ := fun b =>
    (if HV.dPos b ∈ CV then Wbit else 0) +
    (if HV.dNegT b ∈ CV then Wbit / 2 else 0) +
    (if HV.dNegF b ∈ CV then Wbit / 2 else 0)
  have hbit_b : ∀ b : Fin d, Wbit ≤ bitCost b := by
    intro b
    dsimp only [bitCost]
    have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩))))
    have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩)))))
    have heven : Wbit / 2 + Wbit / 2 = Wbit := by
      have hW : Wbit = 2 * ((2 ^ d + 1) * (4 * B0)) := by dsimp only [Wbit, hostWbit]; ring
      omega
    by_cases h1 : HV.dPos b ∈ CV <;> by_cases h2 : HV.dNegT b ∈ CV <;> by_cases h3 : HV.dNegF b ∈ CV <;>
    simp only [h1, h2, h3, ite_true, ite_false, or_false, false_or] at he1 he2 ⊢ <;>
    try omega
    all_goals exact False.elim (by tauto)
  have hbit_sum_ge : d * Wbit ≤ ∑ b : Fin d, bitCost b := by
    calc d * Wbit = ∑ _b : Fin d, Wbit := by simp
      _ ≤ _ := Finset.sum_le_sum (fun b _ => hbit_b b)
  let patCost : Fin (2 ^ d) → ℕ := fun v =>
    (if HV.actT v ∈ CV then B0 - M else 0) +
    (if HV.auxF v ∈ CV then B0 else 0) +
    (if HV.actF v ∈ CV then B0 - (p + 1 - Sv v) * M else 0) +
    (if HV.auxT v ∈ CV then B0 else 0) +
    (∑ i : Fin p, if HV.chk v i ∈ CV then M else 0)
  have hpat_min : ∀ v : Fin (2 ^ d), 2 * B0 - (p + 2) * M ≤ patCost v := by
    intro v
    dsimp only [patCost]
    have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩))))))))))
    have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩)))))))))))
    have hSv := hSv_le v
    have hle1 : (p + 1 - Sv v) * M ≤ (p + 1) * M := Nat.mul_le_mul_right M (by omega)
    have hle2 : (p + 1) * M + M = (p + 2) * M := by ring
    have h1 : B0 - M ≤ (if HV.actT v ∈ CV then B0 - M else 0) + (if HV.auxF v ∈ CV then B0 else 0) := by
      rcases he1 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
    have h2 : B0 - (p + 1 - Sv v) * M ≤
        (if HV.actF v ∈ CV then B0 - (p + 1 - Sv v) * M else 0) + (if HV.auxT v ∈ CV then B0 else 0) := by
      rcases he2 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
    omega
  have hsum_CV : CV.sum (hostW shore f) = (2 * p * M + ∑ i : Fin p, excessPort i) +
      (∑ b : Fin d, bitCost b) + (∑ v : Fin (2 ^ d), patCost v) := by
    rw [host_sum_decomp]
    change (∑ i : Fin p, portCost i) + (∑ b : Fin d, bitCost b) + (∑ v : Fin (2 ^ d), patCost v) = _
    rw [hport_sum_eq]
  by_cases hbad_bit : ∃ b0 : Fin d, Wbit + Wbit / 2 ≤ bitCost b0
  · obtain ⟨b0, hb0⟩ := hbad_bit
    have hbit_big : d * Wbit + Wbit / 2 ≤ ∑ b : Fin d, bitCost b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
      have hrest : (d - 1) * Wbit ≤ ∑ b ∈ Finset.univ.erase b0, bitCost b := by
        calc (d - 1) * Wbit = ∑ _b ∈ Finset.univ.erase b0, Wbit := by simp
          _ ≤ _ := Finset.sum_le_sum (fun b _ => hbit_b b)
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 b0)
      have hds : d * Wbit = (d - 1) * Wbit + Wbit := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      omega
    have hpat_sum_ge : 2 ^ d * (2 * B0 - (p + 2) * M) ≤ ∑ v : Fin (2 ^ d), patCost v := by
      calc 2 ^ d * (2 * B0 - (p + 2) * M) = ∑ _v : Fin (2 ^ d), (2 * B0 - (p + 2) * M) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun v _ => hpat_min v)
    have hW_big : 2 ^ d * (2 * B0 + p * M) + q ≤ Wbit / 2 + 2 ^ d * (2 * B0 - (p + 2) * M) := by
      have hsub : 2 ^ d * (2 * B0 - (p + 2) * M) + 2 ^ d * ((p + 2) * M) = 2 ^ d * (2 * B0) := by
        rw [← Nat.mul_add]
        congr 1; omega
      have hqM : q ≤ M := by dsimp only [M, hostM]; omega
      have hmul1 : 2 ^ d * (2 * B0 + p * M) + 2 ^ d * ((p + 2) * M) = 2 ^ d * (2 * B0) + 2 ^ d * ((2 * p + 2) * M) := by ring
      have hmul3 : 2 ^ d * ((2 * p + 2) * M) ≤ 2 ^ d * B0 := Nat.mul_le_mul_left _ h2p2M_le_B0
      have hWexp : Wbit / 2 = 2 ^ d * (4 * B0) + 4 * B0 := by rw [hWbit_half]; ring
      have h4B : 2 ^ d * B0 ≤ 2 ^ d * (4 * B0) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hfinal : hostOpt0 p d + q ≤ CV.sum (hostW shore f) := by
      rw [hsum_CV]
      change d * Wbit + 2 * p * M + 2 ^ d * (2 * B0 + p * M) - (p + 2) * M + q ≤ _
      omega
    exact ⟨by omega, fun _ => hfinal⟩
  · push Not at hbad_bit
    have hbit_exact : ∀ b : Fin d,
        (HV.dPos b ∈ CV → HV.dNegT b ∉ CV ∧ HV.dNegF b ∉ CV) ∧
        (HV.dPos b ∉ CV → HV.dNegT b ∈ CV ∧ HV.dNegF b ∈ CV) := by
      intro b
      have hlt := hbad_bit b
      have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩))))
      have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩)))))
      have hWpos : 0 < Wbit / 2 := by
        rw [hWbit_half]
        have hMpos : 0 < M := by dsimp only [M, hostM]; omega
        have hBpos : 0 < B0 := lt_of_lt_of_le hMpos hM_le_B0
        exact Nat.mul_pos (Nat.succ_pos (2 ^ d)) (by omega)
      dsimp only [bitCost] at hlt
      constructor
      · intro hpos
        exact ⟨fun ht => by simp only [hpos, ht, ite_true] at hlt; omega,
               fun hf => by simp only [hpos, hf, ite_true] at hlt; omega⟩
      · intro hnpos
        exact ⟨he1.resolve_left hnpos, he2.resolve_left hnpos⟩
    obtain ⟨v0, hv0⟩ := exists_fin_testBit d (fun b : Fin d => decide (HV.dPos b ∈ CV))
    have hpat_ne : ∀ v : Fin (2 ^ d), v ≠ v0 → 2 * B0 + p * M ≤ patCost v := by
      intro v hne
      obtain ⟨b, hb⟩ := exists_testBit_ne_of_ne v v0 hne
      have haux : HV.auxF v ∈ CV ∧ HV.auxT v ∈ CV := by
        cases htb : v.val.testBit b.val
        · have htb0 : v0.val.testBit b.val = true := by
            cases h0 : v0.val.testBit b.val
            · exact absurd (htb.trans h0.symm) hb
            · rfl
          have hpos : HV.dPos b ∈ CV := of_decide_eq_true (by rw [← hv0 b, htb0])
          obtain ⟨hnT, hnF⟩ := (hbit_exact b).1 hpos
          have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, b, htb, rfl, rfl⟩)))))))
          have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, b, htb, rfl, rfl⟩)))))))))
          exact ⟨he1.resolve_left hnT, he2.resolve_left hnF⟩
        · have htb0 : v0.val.testBit b.val = false := by
            cases h0 : v0.val.testBit b.val
            · rfl
            · exact absurd (htb.trans h0.symm) hb
          have hnpos : HV.dPos b ∉ CV := of_decide_eq_false (by rw [← hv0 b, htb0])
          have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, b, htb, rfl, rfl⟩))))))
          have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, b, htb, rfl, rfl⟩))))))))
          exact ⟨he1.resolve_left hnpos, he2.resolve_left hnpos⟩
      dsimp only [patCost]
      by_cases hact : HV.actT v ∈ CV ∨ HV.actF v ∈ CV
      · have hSv := hSv_le v
        have h1 : (p + 1 - Sv v) * M ≤ (p + 1) * M := Nat.mul_le_mul_right M (by omega)
        have hsum_p : p * M + (p + 1) * M = (2 * p + 1) * M := by ring
        have h2p1_le : (2 * p + 1) * M ≤ B0 := Nat.mul_le_mul_right M (by omega)
        have hB0_big : p * M ≤ B0 - (p + 1) * M := by omega
        have hB0_big2 : p * M ≤ B0 - M := by
          have : M ≤ (p + 1) * M := by
            calc M = 1 * M := by ring
              _ ≤ (p + 1) * M := Nat.mul_le_mul_right M (by omega)
          omega
        rcases hact with haT | haF
        · simp only [haT, haux.1, haux.2, ite_true]; omega
        · simp only [haF, haux.1, haux.2, ite_true]; omega
      · push Not at hact
        have hall_chk : ∀ i : Fin p, HV.chk v i ∈ CV := by
          intro i
          cases hc : chkShore v i
          · exact (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, i, hc, rfl, rfl⟩))))))))))))).resolve_left hact.1
          · exact (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, i, hc, rfl, rfl⟩)))))))))))))).resolve_left hact.2
        have hsum_chk : (∑ i : Fin p, if HV.chk v i ∈ CV then M else 0) = p * M := by
          simp [hall_chk]
        simp only [hact.1, hact.2, haux.1, haux.2, ite_true, ite_false, hsum_chk]
        omega
    have hrest_pat : (2 ^ d - 1) * (2 * B0 + p * M) ≤ ∑ v ∈ Finset.univ.erase v0, patCost v := by
      calc (2 ^ d - 1) * (2 * B0 + p * M)
          = ∑ _v ∈ Finset.univ.erase v0, (2 * B0 + p * M) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun v hv => hpat_ne v (Finset.mem_erase.mp hv).1)
    let Fix : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => f v0 i = i)
    let Sp : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∈ shore)
    let Sm : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => f v0 i ≠ i ∧ i ∉ shore)
    have hSm_eq : Sm = Sp.image (f v0) := by
      ext j
      simp only [Sm, Sp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hne, hns⟩
        refine ⟨f v0 j, ⟨by rw [hinv v0 j]; exact hne.symm, ?_⟩, hinv v0 j⟩
        by_contra h
        exact hns ((hsh v0 j hne).1.mpr h)
      · rintro ⟨i, ⟨hne, hish⟩, rfl⟩
        exact ⟨by rw [hinv v0 i]; exact hne.symm, (hsh v0 i hne).1.mp hish⟩
    have hSp_card : Sp.card = p - Sv v0 := by
      have hpair : Sm.card = Sp.card := by
        rw [hSm_eq, Finset.card_image_of_injective _ (fun a b h => by have := congrArg (f v0) h; simpa [hinv v0] using this)]
      have hu1 : Fix ∪ (Sp ∪ Sm) = Finset.univ := by
        ext i; simp only [Fix, Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hd1 : Disjoint Sp Sm := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hd2 : Disjoint Fix (Sp ∪ Sm) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hf := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h
        · exact (Finset.mem_filter.mp h).2.1 hf
        · exact (Finset.mem_filter.mp h).2.1 hf
      have htot : Fix.card + (Sp.card + Sm.card) = p := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu1]; simp
      dsimp only [Sv]
      change Sp.card = p - (Fix.card + Sp.card)
      omega
    let Efix : Fin p → ℕ := fun i => excessPort i + (if HV.chk v0 i ∈ CV then M else 0)
    let Epair : Fin p → ℕ := fun i =>
      excessPort i + excessPort (f v0 i) +
      (if HV.chk v0 i ∈ CV then M else 0) + (if HV.chk v0 (f v0 i) ∈ CV then M else 0)
    have hdecomp_Ex : (∑ i : Fin p, excessPort i) + (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0) =
        (∑ i ∈ Fix, Efix i) + (∑ i ∈ Sp, Epair i) := by
      have hu1 : Fix ∪ (Sp ∪ Sm) = Finset.univ := by
        ext i; simp only [Fix, Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hd1 : Disjoint Sp Sm := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hd2 : Disjoint Fix (Sp ∪ Sm) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hf := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h
        · exact (Finset.mem_filter.mp h).2.1 hf
        · exact (Finset.mem_filter.mp h).2.1 hf
      have hsplit_sum : ∀ g : Fin p → ℕ,
          (∑ i : Fin p, g i) = (∑ i ∈ Fix, g i) + (∑ i ∈ Sp, (g i + g (f v0 i))) := by
        intro g
        rw [← hu1, Finset.sum_union hd2, Finset.sum_union hd1, hSm_eq]
        rw [Finset.sum_image (fun a _ b _ h => by have := congrArg (f v0) h; simpa [hinv v0] using this)]
        rw [Finset.sum_add_distrib]
      rw [hsplit_sum excessPort, hsplit_sum (fun i => if HV.chk v0 i ∈ CV then M else 0)]
      have h1 : (∑ i ∈ Fix, excessPort i) + (∑ i ∈ Fix, if HV.chk v0 i ∈ CV then M else 0) =
          ∑ i ∈ Fix, Efix i := by rw [← Finset.sum_add_distrib]
      have h2 : (∑ i ∈ Sp, (excessPort i + excessPort (f v0 i))) +
          (∑ i ∈ Sp, ((if HV.chk v0 i ∈ CV then M else 0) + (if HV.chk v0 (f v0 i) ∈ CV then M else 0))) =
          ∑ i ∈ Sp, Epair i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; dsimp only [Epair]; ring
      omega
    have hEpair_ge : ∀ i ∈ Sp, M ≤ Epair i := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hne, hish⟩
      have hfn : f v0 i ∉ shore := (hsh v0 i hne).1.mp hish
      have hfine : f v0 (f v0 i) ≠ f v0 i := by rw [hinv v0 i]; exact hne.symm
      by_cases hk1 : HV.chk v0 i ∈ CV
      · dsimp only [Epair]; simp [hk1]; omega
      · by_cases hk2 : HV.chk v0 (f v0 i) ∈ CV
        · dsimp only [Epair]; simp [hk2]
        · have hc1 : HV.inPort i ∈ CV :=
            (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, i, hne, hish, rfl, rfl⟩))))))))))))))))).resolve_right hk1
          have hc4 : HV.comp i ∈ CV := by
            have h := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, f v0 i, hfine, hfn, rfl, rfl⟩))))))))))))))))))
            rw [hinv v0 i] at h
            exact h.resolve_right hk2
          have hex1 := hexcess_both i hc1 hc4
          dsimp only [Epair]; omega
    have hEx_ge : (p - Sv v0) * M ≤ (∑ i : Fin p, excessPort i) + (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0) := by
      rw [hdecomp_Ex, ← hSp_card]
      have h1 : Sp.card * M ≤ ∑ i ∈ Sp, Epair i := by
        calc Sp.card * M = ∑ _i ∈ Sp, M := by simp
          _ ≤ _ := Finset.sum_le_sum hEpair_ge
      omega
    have hv0_base : 2 * B0 - 2 * M ≤ (∑ i : Fin p, excessPort i) + patCost v0 := by
      dsimp only [patCost]
      have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩))))))))))
      have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩)))))))))))
      have hSv := hSv_le v0
      have h1 : (p + 1 - Sv v0) * M = (p - Sv v0) * M + M := by
        have : p + 1 - Sv v0 = (p - Sv v0) + 1 := by omega
        rw [this]; ring
      have h2 : (p + 1 - Sv v0) * M ≤ B0 := le_trans (Nat.mul_le_mul_right M (by omega)) hp1M_le_B0
      have ha : B0 - M ≤ (if HV.actT v0 ∈ CV then B0 - M else 0) + (if HV.auxF v0 ∈ CV then B0 else 0) := by
        rcases he1 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
      have hb : B0 - (p + 1 - Sv v0) * M ≤
          (if HV.actF v0 ∈ CV then B0 - (p + 1 - Sv v0) * M else 0) + (if HV.auxT v0 ∈ CV then B0 else 0) := by
        rcases he2 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
      omega
    have hsplit2d : 2 ^ d * (2 * B0 + p * M) = (2 ^ d - 1) * (2 * B0 + p * M) + (2 * B0 + p * M) := by
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have : 2 ^ d = (2 ^ d - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hpm : (p + 2) * M = p * M + 2 * M := by ring
    have hpat_split : ∑ v : Fin (2 ^ d), patCost v = patCost v0 + ∑ v ∈ Finset.univ.erase v0, patCost v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v0)).symm
    constructor
    · rw [hsum_CV, hpat_split]
      change d * Wbit + 2 * p * M + 2 ^ d * (2 * B0 + p * M) - (p + 2) * M ≤ _
      omega
    · intro hall_CV
      have hv0_plus_q : 2 * B0 - 2 * M + q ≤ (∑ i : Fin p, excessPort i) + patCost v0 := by
        have hqM : q ≤ M := by dsimp only [M, hostM]; omega
        by_cases haux0 : HV.auxF v0 ∈ CV ∨ HV.auxT v0 ∈ CV
        · dsimp only [patCost]
          have he1 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩))))))))))
          have he2 := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩)))))))))))
          have hSv := hSv_le v0
          have h1 : (p + 1 - Sv v0) * M = (p - Sv v0) * M + M := by
            have : p + 1 - Sv v0 = (p - Sv v0) + 1 := by omega
            rw [this]; ring
          have h2 : (p + 1 - Sv v0) * M ≤ B0 := le_trans (Nat.mul_le_mul_right M (by omega)) hp1M_le_B0
          rcases haux0 with hauxF | hauxT
          · have hb : B0 - (p + 1 - Sv v0) * M ≤
                (if HV.actF v0 ∈ CV then B0 - (p + 1 - Sv v0) * M else 0) + (if HV.auxT v0 ∈ CV then B0 else 0) := by
              rcases he2 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
            simp only [hauxF, ite_true]
            omega
          · have ha : B0 - M ≤ (if HV.actT v0 ∈ CV then B0 - M else 0) + (if HV.auxF v0 ∈ CV then B0 else 0) := by
              rcases he1 with h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega
            simp only [hauxT, ite_true]
            omega
        · push Not at haux0
          have ha1 : HV.actT v0 ∈ CV :=
            (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩))))))))))).resolve_right haux0.1
          have ha3 : HV.actF v0 ∈ CV :=
            (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, rfl, rfl⟩)))))))))))).resolve_right haux0.2
          have hpat0_eq : patCost v0 = (B0 - M) + (B0 - (p + 1 - Sv v0) * M) +
              (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0) := by
            dsimp only [patCost]
            simp only [ha1, ha3, haux0.1, haux0.2, ite_true, ite_false, add_zero]
          have hSv := hSv_le v0
          have h1 : (p + 1 - Sv v0) * M = (p - Sv v0) * M + M := by
            have : p + 1 - Sv v0 = (p - Sv v0) + 1 := by omega
            rw [this]; ring
          have h2 : (p + 1 - Sv v0) * M ≤ B0 := le_trans (Nat.mul_le_mul_right M (by omega)) hp1M_le_B0
          by_cases hextra : (p - Sv v0) * M + M ≤ (∑ i : Fin p, excessPort i) + (∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0)
          · rw [hpat0_eq]; omega
          · push Not at hextra
            have hfix_lt : ∀ i ∈ Fix, Efix i < M := by
              intro i hi
              by_contra hge; push Not at hge
              have hsum_fix : M ≤ ∑ k ∈ Fix, Efix k :=
                le_trans hge (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
              have hsum_sp : (p - Sv v0) * M ≤ ∑ k ∈ Sp, Epair k := by
                rw [← hSp_card]
                calc Sp.card * M = ∑ _k ∈ Sp, M := by simp
                  _ ≤ _ := Finset.sum_le_sum hEpair_ge
              rw [hdecomp_Ex] at hextra
              omega
            have hpair_lt : ∀ i ∈ Sp, Epair i < 2 * M := by
              intro i hi
              by_contra hge; push Not at hge
              have hsum_sp : (p - Sv v0) * M + M ≤ ∑ k ∈ Sp, Epair k := by
                rw [← hSp_card, ← Finset.add_sum_erase _ _ hi]
                have hrest : (Sp.card - 1) * M ≤ ∑ k ∈ Sp.erase i, Epair k := by
                  calc (Sp.card - 1) * M = ∑ _k ∈ Sp.erase i, M := by
                        rw [Finset.sum_const, Finset.card_erase_of_mem hi]; rfl
                    _ ≤ _ := Finset.sum_le_sum (fun k hk => hEpair_ge k (Finset.mem_of_mem_erase hk))
                have hpos : 1 ≤ Sp.card := Finset.card_pos.mpr ⟨i, hi⟩
                have hcs : Sp.card * M = (Sp.card - 1) * M + M := by
                  have : Sp.card = (Sp.card - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  ring
                omega
              rw [hdecomp_Ex] at hextra
              omega
            let X : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => HV.inPort i ∉ CV)
            have hX_match : ∀ i : Fin p,
                if f v0 i = i then (i ∈ X ↔ i ∈ anchor v0) else (i ∈ X ↔ f v0 i ∉ X) := by
              intro i
              by_cases hfix : f v0 i = i
              · simp only [hfix, ite_true]
                have hlt := hfix_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩)
                have hnk : HV.chk v0 i ∉ CV := by
                  intro hk; dsimp only [Efix] at hlt; simp [hk] at hlt
                have hex_lt : excessPort i < M := by dsimp only [Efix] at hlt; omega
                have hcomp_iff : HV.comp i ∈ CV ↔ HV.inPort i ∉ CV := by
                  have he3 := hhitV _ _ (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))
                  constructor
                  · intro hc hi; exact absurd (hexcess_both i hi hc) (by omega)
                  · intro hni; exact he3.resolve_left hni
                simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hni
                  by_contra hna
                  have he := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, i, hfix, hna, rfl, rfl⟩)))))))))))))))
                  exact hni (he.resolve_right hnk)
                · intro ha
                  have he := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, i, hfix, ha, rfl, rfl⟩))))))))))))))
                  exact hcomp_iff.mp (he.resolve_right hnk)
              · simp only [hfix, ite_false]
                have hpair_prop : ∀ a : Fin p, f v0 a ≠ a → a ∈ shore →
                    (a ∈ X ↔ f v0 a ∉ X) := by
                  intro a hne hish
                  have hfn : f v0 a ∉ shore := (hsh v0 a hne).1.mp hish
                  have hfine : f v0 (f v0 a) ≠ f v0 a := by rw [hinv v0 a]; exact hne.symm
                  have hlt := hpair_lt a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hish⟩)
                  have hnot_both_in : ¬ (HV.chk v0 a ∈ CV ∧ HV.chk v0 (f v0 a) ∈ CV) := by
                    rintro ⟨h1, h2⟩; dsimp only [Epair] at hlt; simp [h1, h2] at hlt; omega
                  have hnot_both_out : ¬ (HV.chk v0 a ∉ CV ∧ HV.chk v0 (f v0 a) ∉ CV) := by
                    rintro ⟨hk1, hk2⟩
                    have hc1 : HV.inPort a ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩))))))))))))))))).resolve_right hk1
                    have hc2 : HV.comp (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩)))))))))))))))))).resolve_right hk1
                    have hc3 : HV.inPort (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))).resolve_right hk2
                    have hc4 : HV.comp a ∈ CV := by
                      have h := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))
                      rw [hinv v0 a] at h
                      exact h.resolve_right hk2
                    have hex1 := hexcess_both a hc1 hc4
                    have hex2 := hexcess_both (f v0 a) hc3 hc2
                    dsimp only [Epair] at hlt; omega
                  have hex_a_lt : excessPort a < M := by
                    by_contra hge; push Not at hge
                    by_cases hk1 : HV.chk v0 a ∈ CV
                    · dsimp only [Epair] at hlt; simp [hk1] at hlt; omega
                    · by_cases hk2 : HV.chk v0 (f v0 a) ∈ CV
                      · dsimp only [Epair] at hlt; simp [hk2] at hlt; omega
                      · exact hnot_both_out ⟨hk1, hk2⟩
                  have hex_b_lt : excessPort (f v0 a) < M := by
                    by_contra hge; push Not at hge
                    by_cases hk1 : HV.chk v0 a ∈ CV
                    · dsimp only [Epair] at hlt; simp [hk1] at hlt; omega
                    · by_cases hk2 : HV.chk v0 (f v0 a) ∈ CV
                      · dsimp only [Epair] at hlt; simp [hk2] at hlt; omega
                      · exact hnot_both_out ⟨hk1, hk2⟩
                  have hcomp_a : HV.comp a ∈ CV → HV.inPort a ∉ CV := fun hc hi =>
                    absurd (hexcess_both a hi hc) (by omega)
                  have hcomp_b : HV.comp (f v0 a) ∈ CV → HV.inPort (f v0 a) ∉ CV := fun hc hi =>
                    absurd (hexcess_both (f v0 a) hi hc) (by omega)
                  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hk1 : HV.chk v0 a ∈ CV
                  · have hk2 : HV.chk v0 (f v0 a) ∉ CV := fun h => hnot_both_in ⟨hk1, h⟩
                    have hc3 : HV.inPort (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))).resolve_right hk2
                    have hc4 : HV.comp a ∈ CV := by
                      have h := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))
                      rw [hinv v0 a] at h
                      exact h.resolve_right hk2
                    have hna := hcomp_a hc4
                    simp [hna, hc3]
                  · have hc1 : HV.inPort a ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩))))))))))))))))).resolve_right hk1
                    have hc2 : HV.comp (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩)))))))))))))))))).resolve_right hk1
                    have hnb := hcomp_b hc2
                    simp [hc1, hnb]
                by_cases hish : i ∈ shore
                · exact hpair_prop i hfix hish
                · have hfsh : f v0 i ∈ shore := by_contra fun h => hish ((hsh v0 i hfix).1.mpr h)
                  have hfine : f v0 (f v0 i) ≠ f v0 i := by rw [hinv v0 i]; exact Ne.symm hfix
                  have hp' := hpair_prop (f v0 i) hfine hfsh
                  rw [hinv v0 i] at hp'
                  tauto
            have hXq : X.card = q := match_card_eq_q shore (f v0) (anchor v0) (hanc v0) (hinv v0) (hsh v0) X hX_match
            have hex_sum_q : q ≤ ∑ i : Fin p, excessPort i := by
              rw [← hXq]
              calc X.card = ∑ _i ∈ X, 1 := by simp
                _ ≤ ∑ i ∈ X, excessPort i := Finset.sum_le_sum (fun i hi =>
                    hexcess_out i (hall_CV i) (Finset.mem_filter.mp hi).2)
                _ ≤ ∑ i : Fin p, excessPort i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            have hchk_sum_ge : (p - Sv v0) * M ≤ ∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0 := by
              rw [← hSp_card]
              have hdisj : Disjoint Sp Sm := by
                rw [Finset.disjoint_left]; intro i h1 h2
                exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
              have hpair_chk : ∀ a ∈ Sp, M ≤ (if HV.chk v0 a ∈ CV then M else 0) + (if HV.chk v0 (f v0 a) ∈ CV then M else 0) := by
                intro a ha
                rcases (Finset.mem_filter.mp ha).2 with ⟨hne, hish⟩
                have hfn : f v0 a ∉ shore := (hsh v0 a hne).1.mp hish
                have hfine : f v0 (f v0 a) ≠ f v0 a := by rw [hinv v0 a]; exact hne.symm
                have hlt := hpair_lt a ha
                by_cases hk1 : HV.chk v0 a ∈ CV
                · simp [hk1]
                · by_cases hk2 : HV.chk v0 (f v0 a) ∈ CV
                  · simp [hk2]
                  · exfalso
                    have hc1 : HV.inPort a ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩))))))))))))))))).resolve_right hk1
                    have hc2 : HV.comp (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, a, hne, hish, rfl, rfl⟩)))))))))))))))))).resolve_right hk1
                    have hc3 : HV.inPort (f v0 a) ∈ CV :=
                      (hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))).resolve_right hk2
                    have hc4 : HV.comp a ∈ CV := by
                      have h := hhitV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v0, f v0 a, hfine, hfn, rfl, rfl⟩))))))))))))))))))
                      rw [hinv v0 a] at h
                      exact h.resolve_right hk2
                    have hex1 := hexcess_both a hc1 hc4
                    have hex2 := hexcess_both (f v0 a) hc3 hc2
                    dsimp only [Epair] at hlt; omega
              calc Sp.card * M = ∑ _a ∈ Sp, M := by simp
                _ ≤ ∑ a ∈ Sp, ((if HV.chk v0 a ∈ CV then M else 0) + (if HV.chk v0 (f v0 a) ∈ CV then M else 0)) :=
                    Finset.sum_le_sum hpair_chk
                _ = (∑ a ∈ Sp, if HV.chk v0 a ∈ CV then M else 0) + (∑ a ∈ Sm, if HV.chk v0 a ∈ CV then M else 0) := by
                    rw [Finset.sum_add_distrib, hSm_eq,
                      Finset.sum_image (fun a _ b _ h => by have := congrArg (f v0) h; simpa [hinv v0] using this)]
                _ = ∑ a ∈ Sp ∪ Sm, if HV.chk v0 a ∈ CV then M else 0 := (Finset.sum_union hdisj).symm
                _ ≤ ∑ i : Fin p, if HV.chk v0 i ∈ CV then M else 0 :=
                    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            rw [hpat0_eq]
            omega
      rw [hsum_CV, hpat_split]
      change d * Wbit + 2 * p * M + 2 ^ d * (2 * B0 + p * M) - (p + 2) * M + q ≤ _
      omega

private lemma build_single_host {p q d : ℕ} (hqp : q ≤ p) (hp2 : 2 ≤ p)
    (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p))
    (hanc : ∀ v, (anchor v).card = q)
    (hinv : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) :
    ∃ (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → ℕ) (opt0 : ℕ),
      eligibleG G s w (fun _ => 1) ∧
      n ≤ 5 * d + 4 * p + 2 + (3 * p + 1) * 2 ^ d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      idealCost (q := q) G s w = opt0 + q ∧
      ∀ (t : ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ X : Finset (Fin p), ∀ v : Fin (2 ^ d),
          (∀ i : Fin p, if f v i = i then (i ∈ X ↔ i ∈ anchor v) else (i ∈ X ↔ f v i ∉ X)) →
          ∀ Y ⊆ X, sf (q := q) A F Y ≤ (opt0 + q) - joinedCost G s w A F) := by
  classical
  let V := HV p d
  let adjV : V → V → Prop := fun u v => hostRawEdge shore f anchor u v ∨ hostRawEdge shore f anchor v u
  have hadj_irrefl : ∀ u : V, ¬ adjV u u := fun u h =>
    h.elim (host_rawEdge_irrefl shore f anchor u) (host_rawEdge_irrefl shore f anchor u)
  let N := Fintype.card V
  let eV : V ≃ Fin N := Fintype.equivFin V
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun e => e.1 < e.2 ∧ adjV (eV.symm e.1) (eV.symm e.2))
  let s : Fin p → Fin N := fun i => eV (.port i)
  let w : Fin N → ℕ := fun x => hostW shore f (eV.symm x)
  have hhit_iff : ∀ C : Finset (Fin N),
      hitG G C ↔ ∀ u v : V, hostRawEdge shore f anchor u v → eV u ∈ C ∨ eV v ∈ C := by
    intro C
    constructor
    · intro hC u v huv
      have hne : eV u ≠ eV v := fun h => hadj_irrefl u (Or.inl (eV.injective h ▸ huv))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : (eV u, eV v) ∈ G := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hlt, ?_⟩
          simp [adjV, huv]
        exact hC _ he
      · have he : (eV v, eV u) ∈ G := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hgt, ?_⟩
          simp [adjV, huv]
        exact (hC _ he).symm
    · intro hC e he
      rcases (Finset.mem_filter.mp he).2 with ⟨_, hadj⟩
      rcases hadj with h1 | h2
      · simpa using hC (eV.symm e.1) (eV.symm e.2) h1
      · simpa using (hC (eV.symm e.2) (eV.symm e.1) h2).symm
  refine ⟨N, G, s, w, hostOpt0 p d, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun e he => (Finset.mem_filter.mp he).2.1,
      fun i j h => HV.port.inj (eV.injective h),
      fun i => by simp [s, w, hostW]⟩
  · dsimp only [N]
    rw [card_HV]
    have hmul : (p + 4) * 2 ^ d ≤ (3 * p + 1) * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) (by omega)
    omega
  · refine ⟨(Finset.univ.image (fun b : Fin d => eV (.dPos b))),
      (Finset.univ.filter (fun x : V => hostShoreV shore f anchor x = true)).image eV, ?_, ?_⟩
    · calc (Finset.univ.image (fun b : Fin d => eV (.dPos b))).card ≤ (Finset.univ : Finset (Fin d)).card :=
            Finset.card_image_le
        _ = d := by simp
    · intro edge hedge h1D h2D
      have huD : ∀ b : Fin d, eV.symm edge.1 ≠ .dPos b := fun b h =>
        h1D (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [← h, eV.apply_symm_apply]⟩)
      have hvD : ∀ b : Fin d, eV.symm edge.2 ≠ .dPos b := fun b h =>
        h2D (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by rw [← h, eV.apply_symm_apply]⟩)
      have hne_sh : hostShoreV shore f anchor (eV.symm edge.1) ≠ hostShoreV shore f anchor (eV.symm edge.2) := by
        rcases (Finset.mem_filter.mp hedge).2.2 with hr | hr
        · exact host_rawEdge_bip shore f anchor hsh _ _ hr huD hvD
        · exact (host_rawEdge_bip shore f anchor hsh _ _ hr hvD huD).symm
      have hmemS : ∀ x : Fin N, x ∈ (Finset.univ.filter (fun u : V => hostShoreV shore f anchor u = true)).image eV ↔
          hostShoreV shore f anchor (eV.symm x) = true := fun x => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, hux⟩ => by rw [← hux, eV.symm_apply_apply]; exact hu,
               fun h => ⟨eV.symm x, h, eV.apply_symm_apply x⟩⟩
      rw [hmemS, hmemS]
      cases h1 : hostShoreV shore f anchor (eV.symm edge.1) <;>
      cases h2 : hostShoreV shore f anchor (eV.symm edge.2) <;>
        simp [h1, h2] at hne_sh ⊢
  · apply le_antisymm
    · rw [← idealG_iff]
      let v0 : Fin (2 ^ d) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
      have hanc0 : ∀ i : Fin p, if f v0 i = i then (i ∈ anchor v0 ↔ i ∈ anchor v0) else (i ∈ anchor v0 ↔ f v0 i ∉ anchor v0) := by
        intro i; by_cases hf : f v0 i = i <;> simp [hf]
        exact (hsh v0 i hf).2
      obtain ⟨CV, hCV_hit, hCV_sum, hCV_port⟩ :=
        host_canon_cov shore f anchor hanc hinv hsh v0 (anchor v0) hanc0 ∅ (Finset.empty_subset _)
      refine Or.inl ⟨CV.image eV, ?_, fun i => ?_, ?_⟩
      · rw [hhit_iff]; intro u v hr
        rcases hCV_hit u v hr with h | h
        · exact Or.inl (Finset.mem_image_of_mem eV h)
        · exact Or.inr (Finset.mem_image_of_mem eV h)
      · have hpi : HV.port i ∈ CV := by by_contra hni; exact absurd ((hCV_port i).mp hni) (by simp)
        exact Finset.mem_image_of_mem eV hpi
      · have htr : (CV.image eV).sum w = CV.sum (hostW shore f) := by
          rw [Finset.sum_image (fun _ _ _ _ h => eV.injective h)]
          apply Finset.sum_congr rfl; intro x _; simp
        rw [htr, hCV_sum]; simp
    · have hid := (idealG_iff (q := q) G s w (idealCost (q := q) G s w)).mpr (le_refl _)
      have hC_lb : ∀ C : Finset (Fin N), hitG G C →
          hostOpt0 p d ≤ C.sum w ∧ ((∀ i : Fin p, s i ∈ C) → hostOpt0 p d + q ≤ C.sum w) := by
        intro C hC
        let CV : Finset V := C.image eV.symm
        have htr : C.sum w = CV.sum (hostW shore f) :=
          (Finset.sum_image (fun _ _ _ _ h => eV.symm.injective h)).symm
        have hmem_CV : ∀ x : V, x ∈ CV ↔ eV x ∈ C := fun x => by
          simp only [CV, Finset.mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, eV.apply_symm_apply]; exact hy,
                 fun h => ⟨eV x, h, eV.symm_apply_apply x⟩⟩
        have hhitV : ∀ u v : V, hostRawEdge shore f anchor u v → u ∈ CV ∨ v ∈ CV := fun u v hr => by
          rw [hmem_CV, hmem_CV]; exact (hhit_iff C).mp hC u v hr
        have hlb := host_cover_lb hqp shore f anchor hanc hinv hsh CV hhitV
        rw [htr]
        exact ⟨hlb.1, fun hall => hlb.2 (fun i => (hmem_CV (.port i)).mpr (hall i))⟩
      rcases hid with ⟨C, hC, hall, hle⟩ | ⟨C, hC, hle⟩
      · exact le_trans ((hC_lb C hC).2 hall) hle
      · have h1 := (hC_lb C hC).1; omega
  · intro t A F X v hmatch Y hYX
    obtain ⟨CV, hCV_hit, hCV_sum, hCV_port⟩ := host_canon_cov shore f anchor hanc hinv hsh v X hmatch Y hYX
    obtain ⟨⟨I, hI, hAI, hIc⟩, _⟩ := probeCost_spec A F Y
    have hj : joinedG G s w A F (hostOpt0 p d + (q - Y.card) + probeCost A F Y) := by
      refine ⟨CV.image eV, I, ?_, hI, ?_, ?_⟩
      · rw [hhit_iff]; intro u v hr
        rcases hCV_hit u v hr with h | h
        · exact Or.inl (Finset.mem_image_of_mem eV h)
        · exact Or.inr (Finset.mem_image_of_mem eV h)
      · intro e he
        by_cases hy : e.1 ∈ Y
        · exact Or.inr (hAI e he hy)
        · left
          have hpi : HV.port e.1 ∈ CV := by by_contra hni; exact hy ((hCV_port e.1).mp hni)
          exact Finset.mem_image_of_mem eV hpi
      · have htr : (CV.image eV).sum w = CV.sum (hostW shore f) := by
          rw [Finset.sum_image (fun _ _ _ _ h => eV.injective h)]
          apply Finset.sum_congr rfl; intro x _; simp
        rw [htr, hCV_sum, hIc]
    have hjc := (joinedG_iff G s w A F _).mp hj
    have hXq : X.card = q := match_card_eq_q shore (f v) (anchor v) (hanc v) (hinv v) (hsh v) X hmatch
    have hYq : Y.card ≤ q := hXq ▸ Finset.card_le_card hYX
    unfold sf
    rw [min_eq_left hYq]
    omega

private lemma build_single_host_any {p q d : ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (shore : Finset (Fin p)) (f : Fin (2 ^ d) → Fin p → Fin p)
    (anchor : Fin (2 ^ d) → Finset (Fin p))
    (hanc : ∀ v, (anchor v).card = q)
    (hinv : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) :
    ∃ (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → ℕ) (opt0 : ℕ),
      eligibleG G s w (fun _ => 1) ∧
      n ≤ 5 * d + 4 * p + 2 + (3 * p + 1) * 2 ^ d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      idealCost (q := q) G s w = opt0 + q ∧
      ∀ (t : ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ X : Finset (Fin p), ∀ v : Fin (2 ^ d),
          (∀ i : Fin p, if f v i = i then (i ∈ X ↔ i ∈ anchor v) else (i ∈ X ↔ f v i ∉ X)) →
          ∀ Y ⊆ X, sf (q := q) A F Y ≤ (opt0 + q) - joinedCost G s w A F) := by
  classical
  by_cases hp2 : 2 ≤ p
  · exact build_single_host hqp hp2 shore f anchor hanc hinv hsh
  · have hp1 : p = 1 := by omega
    have hq1 : q = 1 := by omega
    subst hp1
    subst hq1
    refine ⟨1, ∅, fun _ => (0 : Fin 1), fun _ => 1, 0, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ h => by simp at h, fun a b _ => Subsingleton.elim a b, fun _ => rfl⟩
    · have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    · exact ⟨∅, ∅, by simp, fun _ h => by simp at h⟩
    · apply le_antisymm
      · rw [← idealG_iff]
        exact Or.inr ⟨∅, fun _ h => by simp at h, by simp⟩
      · have hid := (idealG_iff (q := 1) (∅ : Finset (Fin 1 × Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1)
          (idealCost (q := 1) (∅ : Finset (Fin 1 × Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1))).mpr (le_refl _)
        rcases hid with ⟨C, _, hall, hle⟩ | ⟨C, _, hle⟩
        · have h0 : (0 : Fin 1) ∈ C := hall 0
          have h1 : 1 ≤ C.sum (fun _ : Fin 1 => 1) := by
            simpa using Finset.single_le_sum (fun _ _ => Nat.zero_le 1) h0
          omega
        · omega
    · intro t A F X _ _ Y _
      obtain ⟨⟨I, hI, hAI, hIc⟩, _⟩ := probeCost_spec A F Y
      let C : Finset (Fin 1) := if Y = ∅ then {0} else ∅
      have hj : joinedG (∅ : Finset (Fin 1 × Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1) A F
          ((1 - Y.card) + probeCost A F Y) := by
        refine ⟨C, I, fun _ h => by simp at h, hI, ?_, ?_⟩
        · intro e he
          by_cases hYe : Y = ∅
          · left; simp [C, hYe]
          · right
            obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
            have hEq : e.1 = i0 := Subsingleton.elim e.1 i0
            exact hAI e he (hEq ▸ hi0)
        · rw [hIc]
          by_cases hYe : Y = ∅
          · simp [C, hYe]
          · have hYp : 1 ≤ Y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hYe)
            simp [C, hYe]
      have hjc := (joinedG_iff (∅ : Finset (Fin 1 × Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 1) A F _).mp hj
      have hYle : Y.card ≤ 1 := by
        calc Y.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ _
          _ = 1 := by simp
      unfold sf
      rw [min_eq_left hYle]
      omega

private lemma grouped_imp_physical_true {p q m d e z : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    GroupedSpec p q m d e z → PhysicalSpec p q m d e z true := by
  classical
  rintro ⟨shore, f, anchor, hanc, hinv, hsh, hcov⟩
  have hbuild : ∀ j : Fin m,
      ∃ (nj : ℕ) (Gj : Finset (Fin nj × Fin nj)) (sj : Fin p → Fin nj) (wj : Fin nj → ℕ) (opt0j : ℕ),
        eligibleG Gj sj wj (fun _ => 1) ∧
        nj ≤ 5 * d + 4 * p + 2 + (3 * p + 1) * 2 ^ d ∧
        (∃ D S : Finset (Fin nj), D.card ≤ d ∧ ∀ edge ∈ Gj,
          edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
        idealCost (q := q) Gj sj wj = opt0j + q ∧
        ∀ (t : ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
          (∀ X : Finset (Fin p), ∀ v : Fin (2 ^ d),
            (∀ i : Fin p, if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X)) →
            ∀ Y ⊆ X, sf (q := q) A F Y ≤ (opt0j + q) - joinedCost Gj sj wj A F) :=
    fun j => build_single_host_any hq hqp (shore j) (f j) (anchor j) (hanc j) (hinv j) (hsh j)
  choose n G s w opt0 hel hsz hbip hid hsf using hbuild
  let dec : (Fin m → Option ℕ) → ℕ := fun o =>
    ((Finset.range (q + 1)).filter (fun r =>
      e + 1 ≤ (Finset.univ.filter (fun j : Fin m =>
        ∃ val, o j = some val ∧ r ≤ (opt0 j + q) - val)).card)).sup id
  refine ⟨n, G, s, w, dec, hel, fun _ => hsz, hbip, ?_⟩
  intro t A F _ v hv o hnoisy r
  rw [safeOn_all_iff hq hqp A F r]
  have hv_eq : ∀ j : Fin m, v j = joinedCost (G j) (s j) (w j) A F := fun j => by
    apply le_antisymm
    · exact (hv j _).mp ((joinedG_iff (G j) (s j) (w j) A F _).mpr (le_refl _))
    · exact (joinedG_iff (G j) (s j) (w j) A F _).mp ((hv j _).mpr (le_refl _))
  constructor
  · intro hdec_le Y hYq
    let r0 := sf (q := q) A F Y
    have hr0_le : r0 ≤ q := by
      dsimp only [r0, sf]
      exact le_trans (Nat.sub_le _ _) (min_le_right _ _)
    obtain ⟨X, hXq, hYX⟩ := exists_subset_of_card_q hqp Y hYq
    have hDet_ge := hcov X hXq
    let Det := Finset.univ.filter (fun j : Fin m => ∃ u, ∀ i : Fin p,
      if f j u i = i then (i ∈ X ↔ i ∈ anchor j u) else (i ∈ X ↔ f j u i ∉ X))
    let Good := Det.filter (fun j : Fin m => o j = some (v j))
    have hbad_le : (Det \ Good).card ≤ z + e := by
      have hsub : Det \ Good ⊆
          (Finset.univ.filter (fun j : Fin m => o j = none)) ∪
          (Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (v j))) := by
        intro j hj
        rcases Finset.mem_sdiff.mp hj with ⟨hjD, hnjG⟩
        have hne : o j ≠ some (v j) := fun h => hnjG (Finset.mem_filter.mpr ⟨hjD, h⟩)
        by_cases hn : o j = none
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hne⟩)
      calc (Det \ Good).card
          ≤ ((Finset.univ.filter (fun j : Fin m => o j = none)) ∪
             (Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (v j)))).card :=
               Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun j : Fin m => o j = none)).card +
            (Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (v j))).card :=
              Finset.card_union_le _ _
        _ ≤ z + e := Nat.add_le_add hnoisy.1 hnoisy.2
    have hGood_ge : e + 1 ≤ Good.card := by
      have h1 : (Det \ Good).card + Good.card = Det.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun j : Fin m => o j = some (v j)) Det)
      have hDet_ge' : 2 * e + z + 1 ≤ Det.card := hDet_ge
      omega
    have hGood_sub : Good ⊆ Finset.univ.filter (fun j : Fin m =>
        ∃ val, o j = some val ∧ r0 ≤ (opt0 j + q) - val) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjD, hoj⟩
      rcases (Finset.mem_filter.mp hjD).2 with ⟨u, hmatch⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v j, hoj, ?_⟩
      rw [hv_eq j]
      exact hsf j t A F X u hmatch Y hYX
    have hr0_mem : r0 ∈ (Finset.range (q + 1)).filter (fun k =>
        e + 1 ≤ (Finset.univ.filter (fun j : Fin m =>
          ∃ val, o j = some val ∧ k ≤ (opt0 j + q) - val)).card) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact le_trans hGood_ge (Finset.card_le_card hGood_sub)
    have h1 : r0 ≤ dec o := Finset.le_sup (f := id) hr0_mem
    exact le_trans h1 hdec_le
  · intro hall
    dsimp only [dec]
    rw [Finset.sup_le_iff]
    intro k hk
    have hcard := (Finset.mem_filter.mp hk).2
    let Supp := Finset.univ.filter (fun j : Fin m =>
      ∃ val, o j = some val ∧ k ≤ (opt0 j + q) - val)
    have hex_good : ∃ j0 ∈ Supp, o j0 = some (v j0) := by
      by_contra hnone
      push Not at hnone
      have hsub : Supp ⊆ Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (v j)) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨val, hoj, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnone j hj⟩
        rw [hoj]; simp
      have hle := le_trans (Finset.card_le_card hsub) hnoisy.2
      have hcard' : e + 1 ≤ Supp.card := hcard
      omega
    obtain ⟨j0, hj0S, hoj0⟩ := hex_good
    rcases (Finset.mem_filter.mp hj0S).2 with ⟨val, hoj0', hk_le⟩
    have hval : val = v j0 := Option.some.inj (hoj0'.symm.trans hoj0)
    rw [hval] at hk_le
    have hsafe_j0 : safeOnG (q := q) (G j0) (s j0) (w j0) A F r :=
      (safeOn_all_iff hq hqp A F r).mpr hall (n j0) (G j0) (s j0) (w j0) (hel j0)
    have hjoined_j0 : joinedG (G j0) (s j0) (w j0) A F (v j0) := (hv j0 (v j0)).mpr (le_refl _)
    have hideal_j0 : idealG (q := q) (G j0) (s j0) (w j0) (v j0 + r) := hsafe_j0 (v j0) hjoined_j0
    have hid_le : idealCost (q := q) (G j0) (s j0) (w j0) ≤ v j0 + r :=
      (idealG_iff (q := q) (G j0) (s j0) (w j0) _).mp hideal_j0
    rw [hid j0] at hid_le
    dsimp only [id]
    omega

private lemma physical_true_imp_false {p q m d e z : ℕ} :
    PhysicalSpec p q m d e z true → PhysicalSpec p q m d e z false := by
  rintro ⟨n, G, s, w, dec, hel, _, hbip, hdec⟩
  exact ⟨n, G, s, w, dec, hel, fun h => Bool.noConfusion h, hbip, hdec⟩

end PEqualNP.Outside.L_lib_1667

open PEqualNP.Outside.L_lib_1667 in
theorem PEqualNP.Outside.L_lib_1667 :
letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
q ≤ p →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
∀ (m d e z : Nat),
let noisy := fun (v : Fin m → Nat) (o : Fin m → Option Nat) =>
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e
let physical := fun (bounded : Bool) =>
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat)
    (dec : (Fin m → Option Nat) → Nat),
    (∀ j, eligible (G j) (s j) (w j) (fun _ => 1)) ∧
    (bounded = true → ∀ j, n j ≤ 5*d+4*p+2+(3*p+1)*2^d) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ edge ∈ G j,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ v : Fin m → Nat,
        (∀ j b, joined (G j) (s j) (w j) A F b ↔ v j ≤ b) →
        ∀ o, noisy v o → ∀ r : Nat,
          (dec o ≤ r ↔
           ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h) (c : Fin h → Nat),
             eligible H ports c (fun _ => 1) → safeOn H ports c A F r)
let grouped :=
  ∃ (shore : Fin m → Finset (Fin p)) (f : Fin m → Fin (2^d) → Fin p → Fin p)
    (anchor : Fin m → Fin (2^d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      2*e+z+1 ≤ (Finset.univ.filter (fun j => ∃ v, ∀ i : Fin p,
        if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X))).card
(physical false ↔ grouped) ∧ (grouped → physical true) := by
  dsimp only
  intro p q hq hqp m d e z
  have h1 : PhysicalSpec p q m d e z false ↔ GroupedSpec p q m d e z :=
    ⟨physical_imp_grouped hq hqp, fun hg => physical_true_imp_false (grouped_imp_physical_true hq hqp hg)⟩
  have h2 : GroupedSpec p q m d e z → PhysicalSpec p q m d e z true :=
    grouped_imp_physical_true hq hqp
  unfold PhysicalSpec GroupedSpec noisyG safeOnG eligibleG idealG joinedG hitG at h1 h2
  convert And.intro h1 h2
