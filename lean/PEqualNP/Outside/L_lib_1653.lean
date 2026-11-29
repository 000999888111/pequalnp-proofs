import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1653_aux

private def hitG {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def joinedG {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hitG G C ∧ hitG F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

private def idealG {p n : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hitG G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hitG G C ∧ C.sum w + q ≤ b)

private def eligibleG {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i

private def safeOnG {p n t : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) : Prop :=
  ∀ b, joinedG G s w A F b → idealG q G s w (b + r)

private def suitesG (p q m d : Nat) : Prop :=
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat),
    (∀ j, eligibleG (G j) (s j) (w j) (fun _ => 1)) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ e ∈ G j,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, safeOnG q (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         eligibleG H z c (fun _ => 1) → safeOnG q H z c A F r)

private def matchingsG (p q k : Nat) : Prop :=
  ∃ f : Fin k → Fin p → Fin p,
    (∀ j i, f j (f j i) = i ∧ f j i ≠ i) ∧
    ∀ X : Finset (Fin p), X.card = q → ∃ j, ∀ i, i ∈ X ↔ f j i ∉ X

private def matchingEdges {p : Nat} (f : Fin p → Fin p) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun e : Fin p × Fin p => e.1 < e.2 ∧ f e.1 = e.2

private lemma filter_card_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (s.filter p) ∪ (s.filter fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma matchingEdges_bip {p : Nat} (f : Fin p → Fin p)
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) :
    ∃ D S : Finset (Fin p), D.card ≤ 0 ∧
      ∀ e ∈ matchingEdges f, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S) := by
  refine ⟨∅, Finset.univ.filter (fun i : Fin p => i < f i), by simp, ?_⟩
  intro e he _ _
  simp only [matchingEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨hlt, hfe⟩
  have h1 : e.1 < f e.1 := by rw [hfe]; exact hlt
  have h2 : ¬ e.2 < f e.2 := by
    rw [← hfe, (hf e.1).1]
    exact not_lt.mpr (le_of_lt h1)
  simp [h1, h2]

private lemma matching_cover_card_ge {p q : Nat} (hp : p = 2 * q) (f : Fin p → Fin p)
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) (C : Finset (Fin p)) (hC : hitG (matchingEdges f) C) :
    q ≤ C.card := by
  have hcov : ∀ i : Fin p, i ∈ C ∨ f i ∈ C := by
    intro i
    rcases lt_or_gt_of_ne (hf i).2.symm with hlt | hgt
    · exact hC (i, f i) (by simp [matchingEdges, hlt])
    · have h := hC (f i, i) (by simp [matchingEdges, hgt, (hf i).1])
      exact h.symm
  have htot : (Finset.univ : Finset (Fin p)) ⊆ C ∪ C.image f := by
    intro i _
    rcases hcov i with hi | hfi
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f i, hfi, (hf i).1⟩)
  have h1 := Finset.card_le_card htot
  have h2 : (C ∪ C.image f).card ≤ C.card + (C.image f).card := Finset.card_union_le _ _
  have h3 : (C.image f).card ≤ C.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

private lemma matching_ideal_ge {p q : Nat} (hp : p = 2 * q) (f : Fin p → Fin p)
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) (b : Nat)
    (hid : idealG q (matchingEdges f) id (fun _ => 1) b) : p ≤ b := by
  rcases hid with ⟨C, _, hall, hsum⟩ | ⟨C, hC, hsum⟩
  · have hsub : (Finset.univ : Finset (Fin p)) ⊆ C := fun i _ => hall i
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega
  · have h1 := matching_cover_card_ge hp f hf C hC
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega

private lemma transversal_hits {p : Nat} (f : Fin p → Fin p)
    (X : Finset (Fin p)) (hX : ∀ i, i ∈ X ↔ f i ∉ X) :
    hitG (matchingEdges f) X := by
  intro e he
  simp only [matchingEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  by_cases h1 : e.1 ∈ X
  · exact Or.inl h1
  · right
    rw [← he.2]
    exact (hX e.1).not.mp h1 |> of_not_not

private lemma transversal_card {p q : Nat} (hp : p = 2 * q) (f : Fin p → Fin p)
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) (X : Finset (Fin p)) (hX : ∀ i, i ∈ X ↔ f i ∉ X) :
    X.card = q := by
  have hdisj : Disjoint X (X.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hfx
    rcases Finset.mem_image.mp hfx with ⟨y, hy, rfl⟩
    exact (hX y).mp hy hx
  have hunion : X ∪ X.image f = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ X
    · exact Or.inl hi
    · right
      refine ⟨f i, ?_, (hf i).1⟩
      exact (hX i).not.mp hi |> of_not_not
  have hfinj : Function.Injective f := fun a b hab => by
    have := congrArg f hab; simpa [(hf a).1, (hf b).1] using this
  have hcard_im : (X.image f).card = X.card := Finset.card_image_of_injective X hfinj
  have hcard_u : (X ∪ X.image f).card = p := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, hcard_im] at hcard_u
  omega

private lemma matchings_to_suites {p q m : Nat} (hp : p = 2 * q) (hm : matchingsG p q m) :
    suitesG p q m 0 := by
  rcases hm with ⟨f, hf, hcov⟩
  refine ⟨fun _ => p, fun j => matchingEdges (f j), fun _ => id, fun _ _ => 1, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun e he => (Finset.mem_filter.mp he).2.1, Function.injective_id, fun _ => rfl⟩
  · intro j
    exact matchingEdges_bip (f j) (hf j)
  · intro t A F _ r
    constructor
    · intro hsafe h H z c helig b hjoin
      rcases hjoin with ⟨C, I, hHC, hFI, hA, hle⟩
      let Y : Finset (Fin p) := Finset.univ.filter fun i => z i ∈ C
      by_cases hYq : q ≤ Y.card
      · rcases Finset.exists_subset_card_eq hYq with ⟨X, hXY, hXcard⟩
        rcases hcov X hXcard with ⟨j, hj⟩
        have hGY : hitG (matchingEdges (f j)) Y := fun e he => by
          rcases transversal_hits (f j) X hj e he with h1 | h2
          · exact Or.inl (hXY h1)
          · exact Or.inr (hXY h2)
        have hj_join : joinedG (matchingEdges (f j)) id (fun _ => 1) A F (Y.card + I.card) := by
          refine ⟨Y, I, hGY, hFI, fun e he => ?_, by simp⟩
          rcases hA e he with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Or.inr h2
        have hj_id := hsafe j (Y.card + I.card) hj_join
        have hp_le := matching_ideal_ge hp (f j) (hf j) (Y.card + I.card + r) hj_id
        left
        let miss : Finset (Fin p) := Finset.univ.filter fun i => z i ∉ C
        let C' : Finset (Fin h) := C ∪ miss.image z
        have hdisj : Disjoint C (miss.image z) := by
          rw [Finset.disjoint_left]
          intro x hx hmx
          rcases Finset.mem_image.mp hmx with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2 hx
        have hmiss_sum : (miss.image z).sum c = miss.card := by
          rw [Finset.sum_image (fun a _ b _ hab => helig.2.1 hab)]
          simp [helig.2.2]
        have hYmiss : Y.card + miss.card = p := by
          have h1 := filter_card_add_not (Finset.univ : Finset (Fin p)) (fun i => z i ∈ C)
          simpa [Y, miss] using h1
        refine ⟨C', fun e he => ?_, fun i => ?_, ?_⟩
        · rcases hHC e he with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ h1)
          · exact Or.inr (Finset.mem_union_left _ h2)
        · by_cases hi : z i ∈ C
          · exact Finset.mem_union_left _ hi
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        · rw [Finset.sum_union hdisj, hmiss_sum]
          change C.sum c + miss.card ≤ b + r
          omega
      · have hcompl_ge : q - Y.card ≤ (Finset.univ \ Y).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.exists_subset_card_eq hcompl_ge with ⟨Z, hZsub, hZcard⟩
        let X := Y ∪ Z
        have hdisj : Disjoint Y Z := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (hZsub hx)).2
        have hXcard : X.card = q := by
          rw [Finset.card_union_of_disjoint hdisj, hZcard]
          omega
        rcases hcov X hXcard with ⟨j, hj⟩
        have hj_join : joinedG (matchingEdges (f j)) id (fun _ => 1) A F (q + I.card) := by
          refine ⟨X, I, transversal_hits (f j) X hj, hFI, fun e he => ?_, by simp [hXcard]⟩
          rcases hA e he with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
          · exact Or.inr h2
        have hj_id := hsafe j (q + I.card) hj_join
        have hp_le := matching_ideal_ge hp (f j) (hf j) (q + I.card + r) hj_id
        right
        exact ⟨C, hHC, by omega⟩
    · intro hall j
      exact hall p (matchingEdges (f j)) id (fun _ => 1)
        ⟨fun e he => (Finset.mem_filter.mp he).2.1, Function.injective_id, fun _ => rfl⟩

private lemma exists_matching_for_set {p q : Nat} (hp : p = 2 * q) (X : Finset (Fin p))
    (hX : X.card = q) :
    ∃ f : Fin p → Fin p, (∀ i, f (f i) = i ∧ f i ≠ i) ∧ ∀ i, i ∈ X ↔ f i ∉ X := by
  classical
  have hXc : (Finset.univ \ X).card = q := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have heq_card : Fintype.card ↥X = Fintype.card ↥(Finset.univ \ X) := by
    rw [Fintype.card_coe, Fintype.card_coe, hX, hXc]
  let e : ↥X ≃ ↥(Finset.univ \ X) :=
    Fintype.equivOfCardEq heq_card
  let f : Fin p → Fin p := fun i =>
    if h : i ∈ X then (e ⟨i, h⟩).1
    else (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
  have hfin : ∀ i (hi : i ∈ X), f i ∉ X := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact (Finset.mem_sdiff.mp (e ⟨i, hi⟩).2).2
  have hfout : ∀ i (hi : i ∉ X), f i ∈ X := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact (e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).2
  refine ⟨f, fun i => ⟨?_, ?_⟩, fun i => ⟨hfin i, fun hnot => by
    by_contra hi; exact hnot (hfout i hi)⟩⟩
  · by_cases hi : i ∈ X
    · have h1 : f i ∉ X := hfin i hi
      simp only [f, h1, ↓reduceDIte]
      have h2 : (⟨f i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩ : ↥(Finset.univ \ X)) =
          e ⟨i, hi⟩ := by
        apply Subtype.ext; simp [f, hi]
      rw [h2, Equiv.symm_apply_apply]
    · have h1 : f i ∈ X := hfout i hi
      simp only [f, h1, ↓reduceDIte]
      have h2 : (⟨f i, h1⟩ : ↥X) =
          e.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ := by
        apply Subtype.ext; simp [f, hi]
      rw [h2, Equiv.apply_symm_apply]
  · intro heq
    by_cases hi : i ∈ X
    · have h1 := hfin i hi; rw [heq] at h1; exact h1 hi
    · have h1 := hfout i hi; rw [heq] at h1; exact hi h1

private lemma exists_any_matching {p q : Nat} (hq : 0 < q) (hp : p = 2 * q) :
    ∃ f : Fin p → Fin p, ∀ i, f (f i) = i ∧ f i ≠ i := by
  let f : Fin p → Fin p := fun i => ⟨(i.val + q) % p, Nat.mod_lt _ (by omega)⟩
  refine ⟨f, fun i => ⟨?_, ?_⟩⟩
  · apply Fin.ext
    dsimp [f]
    have hi := i.isLt
    by_cases hlt : i.val < q
    · have h1 : (i.val + q) % p = i.val + q := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : i.val + q + q = i.val + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (i.val + q) % p = i.val - q := by
        have ha : i.val + q = (i.val - q) + p := by omega
        rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : i.val - q + q = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  · intro heq
    have hv : (i.val + q) % p = i.val := congrArg Fin.val heq
    have hi := i.isLt
    by_cases hlt : i.val < q
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have h1 : i.val + q = (i.val - q) + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega

private lemma probe_extract {p q m : Nat} (hq : 0 < q) (hp : p = 2 * q)
    (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat)
    (huniv : ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, safeOnG q (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         eligibleG H z c (fun _ => 1) → safeOnG q H z c A F r))
    (helig : ∀ j, eligibleG (G j) (s j) (w j) (fun _ => 1))
    (X : Finset (Fin p)) (hX : X.card = q) :
    ∃ (j : Fin m) (C : Finset (Fin (n j))),
      hitG (G j) C ∧
      (∀ C', hitG (G j) C' → C.sum (w j) ≤ C'.sum (w j)) ∧
      (∀ C', hitG (G j) C' → (∀ i, s j i ∈ C') → C.sum (w j) + q ≤ C'.sum (w j)) ∧
      (∀ i : Fin p, s j i ∈ C ↔ i ∈ X) := by
  let F : Finset (Fin q × Fin q) := Finset.univ.filter fun e => e.1 < e.2
  let A : Finset (Fin p × Fin q) := X ×ˢ Finset.univ
  have hF_ord : ∀ e ∈ F, e.1 < e.2 := fun e he => (Finset.mem_filter.mp he).2
  have hF_cover : ∀ I : Finset (Fin q), hitG F I → q - 1 ≤ I.card := by
    intro I hI
    by_contra hlt
    have hge : 2 ≤ (Finset.univ \ I).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ I).card) with ⟨u, hu, v, hv, huv⟩
    have huI : u ∉ I := (Finset.mem_sdiff.mp hu).2
    have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
    rcases lt_or_gt_of_ne huv with hlt' | hgt'
    · rcases hI (u, v) (by simp [F, hlt']) with h1 | h2
      · exact huI h1
      · exact hvI h2
    · rcases hI (v, u) (by simp [F, hgt']) with h1 | h2
      · exact hvI h1
      · exact huI h2
  have hnot_all : ¬ ∀ j, safeOnG q (G j) (s j) (w j) A F 0 := by
    rw [huniv q A F hF_ord 0]
    intro hall
    rcases exists_matching_for_set hp X hX with ⟨f, hf, hfX⟩
    have hsafe := hall p (matchingEdges f) id (fun _ => 1)
      ⟨fun e he => (Finset.mem_filter.mp he).2.1, Function.injective_id, fun _ => rfl⟩
    let I0 : Finset (Fin q) := Finset.univ.erase ⟨0, hq⟩
    have hI0_hit : hitG F I0 := by
      intro e he
      have hne : e.1 ≠ e.2 := ne_of_lt (hF_ord e he)
      by_cases h1 : e.1 = ⟨0, hq⟩
      · right; exact Finset.mem_erase.mpr ⟨fun h2 => hne (h1.trans h2.symm), Finset.mem_univ _⟩
      · left; exact Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
    have hI0_card : I0.card = q - 1 := by
      simp [I0]
    have hjoin : joinedG (matchingEdges f) id (fun _ => 1) A F (2 * q - 1) := by
      refine ⟨X, I0, transversal_hits f X hfX, hI0_hit, fun e he => Or.inl (Finset.mem_product.mp he).1, ?_⟩
      simp [hX, hI0_card]
      omega
    have hid := hsafe (2 * q - 1) hjoin
    have hp_le := matching_ideal_ge hp f hf (2 * q - 1 + 0) hid
    omega
  push Not at hnot_all
  rcases hnot_all with ⟨j, hj⟩
  unfold safeOnG at hj
  push Not at hj
  rcases hj with ⟨b, ⟨C, I, hGC, hFI, hA, hle⟩, hnid⟩
  have hI_ge := hF_cover I hFI
  have hI_lt_q : I.card < q := by
    by_contra hge
    exact hnid (Or.inr ⟨C, hGC, by omega⟩)
  have hI_eq : I.card = q - 1 := by omega
  have hX_sub : ∀ i ∈ X, s j i ∈ C := by
    intro i hi
    by_contra hni
    have hI_all : ∀ u : Fin q, u ∈ I := by
      intro u
      rcases hA (i, u) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ u⟩) with h1 | h2
      · exact False.elim (hni h1)
      · exact h2
    have hcard : q ≤ I.card := by
      have hsub : (Finset.univ : Finset (Fin q)) ⊆ I := fun u _ => hI_all u
      have := Finset.card_le_card hsub
      simpa using this
    omega
  have hC_min : ∀ C', hitG (G j) C' → C.sum (w j) ≤ C'.sum (w j) := by
    intro C' hC'
    by_contra hlt
    exact hnid (Or.inr ⟨C', hC', by omega⟩)
  have hC_all : ∀ C', hitG (G j) C' → (∀ i, s j i ∈ C') → C.sum (w j) + q ≤ C'.sum (w j) := by
    intro C' hC' hall
    by_contra hlt
    exact hnid (Or.inl ⟨C', hC', hall, by omega⟩)
  have hY_eq_X : ∀ i : Fin p, s j i ∈ C ↔ i ∈ X := by
    let Y : Finset (Fin p) := Finset.univ.filter fun i => s j i ∈ C
    have hXY : X ⊆ Y := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_sub i hi⟩
    let miss : Finset (Fin p) := Finset.univ.filter fun i => s j i ∉ C
    let C' : Finset (Fin (n j)) := C ∪ miss.image (s j)
    have hdisj : Disjoint C (miss.image (s j)) := by
      rw [Finset.disjoint_left]
      intro x hx hmx
      rcases Finset.mem_image.mp hmx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2 hx
    have hmiss_sum : (miss.image (s j)).sum (w j) = miss.card := by
      rw [Finset.sum_image (fun a _ b _ hab => (helig j).2.1 hab)]
      simp [(helig j).2.2]
    have hYmiss : Y.card + miss.card = p := by
      have h1 := filter_card_add_not (Finset.univ : Finset (Fin p)) (fun i => s j i ∈ C)
      simpa [Y, miss] using h1
    have hC'_hit : hitG (G j) C' := fun e he => by
      rcases hGC e he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    have hC'_all : ∀ i, s j i ∈ C' := fun i => by
      by_cases hi : s j i ∈ C
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    have hC'_ge := hC_all C' hC'_hit hC'_all
    rw [Finset.sum_union hdisj, hmiss_sum] at hC'_ge
    change C.sum (w j) + q ≤ C.sum (w j) + miss.card at hC'_ge
    have hY_le : Y.card ≤ q := by omega
    have hY_eq : Y = X := (Finset.eq_of_subset_of_card_le hXY (by omega)).symm
    intro i
    have : i ∈ Y ↔ i ∈ X := by rw [hY_eq]
    simpa [Y] using this
  exact ⟨j, C, hGC, hC_min, hC_all, hY_eq_X⟩

private lemma ring_balanced_bijection {p : Nat} (VL VR : Finset (Fin p)) (_hdisj : Disjoint VL VR)
    (𝒰 : Finset (Finset (Fin p)))
    (hEmpty : ∅ ∈ 𝒰) (hFull : VL ∪ VR ∈ 𝒰)
    (hSub : ∀ U ∈ 𝒰, U ⊆ VL ∪ VR)
    (hInter : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰)
    (hUnion : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰)
    (hBal : ∀ U ∈ 𝒰, (U ∩ VL).card = (U ∩ VR).card) :
    ∃ e : { x : Fin p // x ∈ VL } ≃ { y : Fin p // y ∈ VR },
      ∀ (x : { x : Fin p // x ∈ VL }) (U : Finset (Fin p)), U ∈ 𝒰 →
        (x.1 ∈ U ↔ (e x).1 ∈ U) := by
  classical
  have hbiInter : ∀ (ℱ : Finset (Finset (Fin p))) (hne : ℱ.Nonempty), (∀ U ∈ ℱ, U ∈ 𝒰) →
      ℱ.inf' hne id ∈ 𝒰 := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      intro hne
      rcases hne with ⟨x, hx⟩
      exact False.elim (Finset.notMem_empty x hx)
    | insert a s has ih =>
      intro hne hmem
      rcases s.eq_empty_or_nonempty with rfl | hs
      · have hsing : (insert a (∅ : Finset (Finset (Fin p)))).inf' hne id = a := by
          apply le_antisymm
          · exact Finset.inf'_le (f := id) (Finset.mem_insert_self a ∅)
          · exact Finset.le_inf' hne _ fun b hb => by
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
              subst hb; exact le_rfl
        rw [hsing]
        exact hmem a (Finset.mem_insert_self a ∅)
      · have hins : (insert a s).inf' hne id = a ∩ s.inf' hs id := by
          apply le_antisymm
          · exact le_inf (Finset.inf'_le (f := id) (Finset.mem_insert_self a s))
              (Finset.le_inf' hs _ fun b hb => Finset.inf'_le (f := id) (Finset.mem_insert_of_mem hb))
          · refine Finset.le_inf' hne _ fun b hb => ?_
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact inf_le_left
            · exact le_trans inf_le_right (Finset.inf'_le (f := id) hbs)
        rw [hins]
        exact hInter a (hmem a (Finset.mem_insert_self a s)) _
          (ih hs fun U hU => hmem U (Finset.mem_insert_of_mem hU))
  have hbiUnion : ∀ (ℱ : Finset (Finset (Fin p))), (∀ U ∈ ℱ, U ∈ 𝒰) →
      ℱ.biUnion id ∈ 𝒰 := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty => intro _; simpa using hEmpty
    | insert a s has ih =>
      intro hsub
      rw [Finset.biUnion_insert]
      exact hUnion a (hsub a (by simp)) _ (ih fun U hU => hsub U (by simp [hU]))
  let K : Fin p → Finset (Fin p) := fun x =>
    if hx : x ∈ VL ∪ VR then
      let ℱ := 𝒰.filter (fun U => x ∈ U)
      ℱ.inf' ⟨VL ∪ VR, Finset.mem_filter.mpr ⟨hFull, hx⟩⟩ id
    else ∅
  have hK_mem : ∀ x ∈ VL ∪ VR, K x ∈ 𝒰 := by
    intro x hx
    simp only [K, hx, ↓reduceDIte]
    exact hbiInter _ _ fun U hU => (Finset.mem_filter.mp hU).1
  have hK_self : ∀ x ∈ VL ∪ VR, x ∈ K x := by
    intro x hx
    simp only [K, hx, ↓reduceDIte]
    have hsub : {x} ⊆ (𝒰.filter (fun U => x ∈ U)).inf' ⟨VL ∪ VR, Finset.mem_filter.mpr ⟨hFull, hx⟩⟩ id :=
      Finset.le_inf' _ _ fun U hU => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hU).2
    exact hsub (Finset.mem_singleton_self x)
  have hK_sub : ∀ x ∈ VL ∪ VR, ∀ U ∈ 𝒰, x ∈ U → K x ⊆ U := by
    intro x hx U hU hxU
    simp only [K, hx, ↓reduceDIte]
    exact Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨hU, hxU⟩)
  have hK_iff : ∀ x ∈ VL ∪ VR, ∀ U ∈ 𝒰, x ∈ U ↔ K x ⊆ U := fun x hx U hU =>
    ⟨hK_sub x hx U hU, fun hsub => hsub (hK_self x hx)⟩
  have hclass_bal : ∀ c ∈ 𝒰,
      (VL.filter fun x => K x = c).card = (VR.filter fun y => K y = c).card := by
    intro c hc
    let B : Finset (Fin p) := (c.filter fun y => K y ≠ c).biUnion K
    have hB_mem : B ∈ 𝒰 := by
      have h1 : B = ((c.filter fun y => K y ≠ c).image K).biUnion id := by
        ext z; simp [B]
      rw [h1]
      refine hbiUnion _ fun U hU => ?_
      rcases Finset.mem_image.mp hU with ⟨y, hy, rfl⟩
      exact hK_mem y (hSub c hc (Finset.mem_filter.mp hy).1)
    have hB_sub : B ⊆ c := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hzy⟩
      have hyc : y ∈ c := (Finset.mem_filter.mp hy).1
      exact hK_sub y (hSub c hc hyc) c hc hyc hzy
    have hEL : VL.filter (fun x => K x = c) = (c ∩ VL) \ (B ∩ VL) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hxL, hKeq⟩
        have hxU : x ∈ VL ∪ VR := Finset.mem_union_left _ hxL
        have hxc : x ∈ c := hKeq ▸ hK_self x hxU
        refine ⟨⟨hxc, hxL⟩, fun ⟨hxB, _⟩ => ?_⟩
        rcases Finset.mem_biUnion.mp hxB with ⟨y, hy, hxy⟩
        have hyc : y ∈ c := (Finset.mem_filter.mp hy).1
        have hyn : K y ≠ c := (Finset.mem_filter.mp hy).2
        have hyU : y ∈ VL ∪ VR := hSub c hc hyc
        have h1 : K x ⊆ K y := hK_sub x hxU (K y) (hK_mem y hyU) hxy
        have h2 : K y ⊆ c := hK_sub y hyU c hc hyc
        rw [hKeq] at h1
        exact hyn (Finset.Subset.antisymm h2 h1)
      · rintro ⟨⟨hxc, hxL⟩, hnotB⟩
        refine ⟨hxL, ?_⟩
        by_contra hne
        exact hnotB ⟨Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxc, hne⟩,
          hK_self x (Finset.mem_union_left _ hxL)⟩, hxL⟩
    have hER : VR.filter (fun y => K y = c) = (c ∩ VR) \ (B ∩ VR) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hyR, hKeq⟩
        have hyU : y ∈ VL ∪ VR := Finset.mem_union_right _ hyR
        have hyc : y ∈ c := hKeq ▸ hK_self y hyU
        refine ⟨⟨hyc, hyR⟩, fun ⟨hyB, _⟩ => ?_⟩
        rcases Finset.mem_biUnion.mp hyB with ⟨z, hz, hyz⟩
        have hzc : z ∈ c := (Finset.mem_filter.mp hz).1
        have hzn : K z ≠ c := (Finset.mem_filter.mp hz).2
        have hzU : z ∈ VL ∪ VR := hSub c hc hzc
        have h1 : K y ⊆ K z := hK_sub y hyU (K z) (hK_mem z hzU) hyz
        have h2 : K z ⊆ c := hK_sub z hzU c hc hzc
        rw [hKeq] at h1
        exact hzn (Finset.Subset.antisymm h2 h1)
      · rintro ⟨⟨hyc, hyR⟩, hnotB⟩
        refine ⟨hyR, ?_⟩
        by_contra hne
        exact hnotB ⟨Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hyc, hne⟩,
          hK_self y (Finset.mem_union_right _ hyR)⟩, hyR⟩
    have hsubL : B ∩ VL ⊆ c ∩ VL := Finset.inter_subset_inter hB_sub (Finset.Subset.refl _)
    have hsubR : B ∩ VR ⊆ c ∩ VR := Finset.inter_subset_inter hB_sub (Finset.Subset.refl _)
    rw [hEL, hER, Finset.card_sdiff_of_subset hsubL, Finset.card_sdiff_of_subset hsubR,
      hBal c hc, hBal B hB_mem]
  have hclass_equiv : ∀ c : Finset (Fin p), c ∈ 𝒰 →
      ↥(VL.filter fun x => K x = c) ≃ ↥(VR.filter fun y => K y = c) := fun c hc =>
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hclass_bal c hc)
  let toFun : { x : Fin p // x ∈ VL } → { y : Fin p // y ∈ VR } := fun x =>
    have hc : K x.1 ∈ 𝒰 := hK_mem x.1 (Finset.mem_union_left _ x.2)
    let res := hclass_equiv (K x.1) hc ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩
    ⟨res.1, (Finset.mem_filter.mp res.2).1⟩
  let invFun : { y : Fin p // y ∈ VR } → { x : Fin p // x ∈ VL } := fun y =>
    have hc : K y.1 ∈ 𝒰 := hK_mem y.1 (Finset.mem_union_right _ y.2)
    let res := (hclass_equiv (K y.1) hc).symm ⟨y.1, Finset.mem_filter.mpr ⟨y.2, rfl⟩⟩
    ⟨res.1, (Finset.mem_filter.mp res.2).1⟩
  have hK_to : ∀ x : { x : Fin p // x ∈ VL }, K (toFun x).1 = K x.1 := fun x =>
    (Finset.mem_filter.mp (hclass_equiv (K x.1) (hK_mem x.1 (Finset.mem_union_left _ x.2))
      ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩).2).2
  have hK_inv : ∀ y : { y : Fin p // y ∈ VR }, K (invFun y).1 = K y.1 := fun y =>
    (Finset.mem_filter.mp ((hclass_equiv (K y.1) (hK_mem y.1 (Finset.mem_union_right _ y.2))).symm
      ⟨y.1, Finset.mem_filter.mpr ⟨y.2, rfl⟩⟩).2).2
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    dsimp [invFun]
    have hKc : K (toFun x).1 = K x.1 := hK_to x
    have h1 : ∀ (c1 c2 : Finset (Fin p)) (hc1 : c1 ∈ 𝒰) (hc2 : c2 ∈ 𝒰) (heq : c1 = c2)
        (a : { y : Fin p // y ∈ VR.filter fun y => K y = c1 })
        (b : { y : Fin p // y ∈ VR.filter fun y => K y = c2 }),
        a.1 = b.1 → ((hclass_equiv c1 hc1).symm a).1 = ((hclass_equiv c2 hc2).symm b).1 := by
      intro c1 c2 hc1 hc2 heq a b hab
      subst heq
      have : a = b := Subtype.ext hab
      rw [this]
    have hc1 := hK_mem (toFun x).1 (Finset.mem_union_right _ (toFun x).2)
    have hc2 := hK_mem x.1 (Finset.mem_union_left _ x.2)
    rw [h1 (K (toFun x).1) (K x.1) hc1 hc2 hKc _
      (hclass_equiv (K x.1) hc2 ⟨x.1, Finset.mem_filter.mpr ⟨x.2, rfl⟩⟩) rfl]
    rw [Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp [toFun]
    have hKc : K (invFun y).1 = K y.1 := hK_inv y
    have h1 : ∀ (c1 c2 : Finset (Fin p)) (hc1 : c1 ∈ 𝒰) (hc2 : c2 ∈ 𝒰) (heq : c1 = c2)
        (a : { x : Fin p // x ∈ VL.filter fun x => K x = c1 })
        (b : { x : Fin p // x ∈ VL.filter fun x => K x = c2 }),
        a.1 = b.1 → (hclass_equiv c1 hc1 a).1 = (hclass_equiv c2 hc2 b).1 := by
      intro c1 c2 hc1 hc2 heq a b hab
      subst heq
      have : a = b := Subtype.ext hab
      rw [this]
    have hc1 := hK_mem (invFun y).1 (Finset.mem_union_left _ (invFun y).2)
    have hc2 := hK_mem y.1 (Finset.mem_union_right _ y.2)
    rw [h1 (K (invFun y).1) (K y.1) hc1 hc2 hKc _
      ((hclass_equiv (K y.1) hc2).symm ⟨y.1, Finset.mem_filter.mpr ⟨y.2, rfl⟩⟩) rfl]
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun x U hU => ?_⟩
  simp only [Equiv.coe_fn_mk]
  rw [hK_iff x.1 (Finset.mem_union_left _ x.2) U hU,
    hK_iff (toFun x).1 (Finset.mem_union_right _ (toFun x).2) U hU, hK_to x]

private lemma branch_matching {p q n : Nat} (hq : 0 < q) (hp : p = 2 * q)
    (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (helig : eligibleG G s w (fun _ => 1))
    (D S : Finset (Fin n))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (T : Finset (Fin n)) (hTD : T ⊆ D) :
    ∃ f : Fin p → Fin p, (∀ i, f (f i) = i ∧ f i ≠ i) ∧
      ∀ C : Finset (Fin n),
        hitG G C →
        C ∩ D = T →
        (∀ C', hitG G C' → C.sum w ≤ C'.sum w) →
        (∀ C', hitG G C' → (∀ i, s i ∈ C') → C.sum w + q ≤ C'.sum w) →
        (Finset.univ.filter fun i : Fin p => s i ∈ C).card = q →
        ∀ i : Fin p, s i ∈ C ↔ s (f i) ∉ C := by
  classical
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.filter fun C =>
    hitG G C ∧ C ∩ D = T ∧
    (∀ C', hitG G C' → C.sum w ≤ C'.sum w) ∧
    (∀ C', hitG G C' → (∀ i, s i ∈ C') → C.sum w + q ≤ C'.sum w) ∧
    (Finset.univ.filter fun i : Fin p => s i ∈ C).card = q
  by_cases hne : ℱ.Nonempty
  · let L : Finset (Fin n) := S \ D
    let R : Finset (Fin n) := (Finset.univ \ S) \ D
    have hL_disj_D : Disjoint L D := Finset.sdiff_disjoint
    have hR_disj_D : Disjoint R D := Finset.sdiff_disjoint
    have hL_disj_R : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 (Finset.mem_sdiff.mp hxL).1
    have hpart_v : ∀ x : Fin n, x ∈ D ∨ x ∈ L ∨ x ∈ R := by
      intro x
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxS, hxD⟩))
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩, hxD⟩))
    let meetC : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) := fun C1 C2 =>
      T ∪ ((C1 ∩ C2) ∩ L) ∪ ((C1 ∪ C2) ∩ R)
    let joinC : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) := fun C1 C2 =>
      T ∪ ((C1 ∪ C2) ∩ L) ∪ ((C1 ∩ C2) ∩ R)
    have hmeet_mem : ∀ C1 C2 x, C1 ∩ D = T → C2 ∩ D = T →
        (x ∈ meetC C1 C2 ↔ (x ∈ D ∧ x ∈ T) ∨ (x ∈ L ∧ x ∈ C1 ∧ x ∈ C2) ∨ (x ∈ R ∧ (x ∈ C1 ∨ x ∈ C2))) := by
      intro C1 C2 x _ _
      simp only [meetC, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((hxT | ⟨⟨h1, h2⟩, hxL⟩) | ⟨h12, hxR⟩)
        · exact Or.inl ⟨hTD hxT, hxT⟩
        · exact Or.inr (Or.inl ⟨hxL, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hxR, h12⟩)
      · rintro (⟨_, hxT⟩ | ⟨hxL, h1, h2⟩ | ⟨hxR, h12⟩)
        · exact Or.inl (Or.inl hxT)
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hxL⟩)
        · exact Or.inr ⟨h12, hxR⟩
    have hjoin_mem : ∀ C1 C2 x, C1 ∩ D = T → C2 ∩ D = T →
        (x ∈ joinC C1 C2 ↔ (x ∈ D ∧ x ∈ T) ∨ (x ∈ L ∧ (x ∈ C1 ∨ x ∈ C2)) ∨ (x ∈ R ∧ x ∈ C1 ∧ x ∈ C2)) := by
      intro C1 C2 x _ _
      simp only [joinC, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((hxT | ⟨h12, hxL⟩) | ⟨⟨h1, h2⟩, hxR⟩)
        · exact Or.inl ⟨hTD hxT, hxT⟩
        · exact Or.inr (Or.inl ⟨hxL, h12⟩)
        · exact Or.inr (Or.inr ⟨hxR, h1, h2⟩)
      · rintro (⟨_, hxT⟩ | ⟨hxL, h12⟩ | ⟨hxR, h1, h2⟩)
        · exact Or.inl (Or.inl hxT)
        · exact Or.inl (Or.inr ⟨h12, hxL⟩)
        · exact Or.inr ⟨⟨h1, h2⟩, hxR⟩
    have hmeet_D : ∀ C1 C2, C1 ∩ D = T → C2 ∩ D = T → meetC C1 C2 ∩ D = T := by
      intro C1 C2 h1 h2
      ext x
      rw [Finset.mem_inter, hmeet_mem C1 C2 x h1 h2]
      constructor
      · rintro ⟨(⟨_, hxT⟩ | ⟨hxL, _, _⟩ | ⟨hxR, _⟩), hxD⟩
        · exact hxT
        · exact False.elim (Finset.disjoint_left.mp hL_disj_D hxL hxD)
        · exact False.elim (Finset.disjoint_left.mp hR_disj_D hxR hxD)
      · intro hxT; exact ⟨Or.inl ⟨hTD hxT, hxT⟩, hTD hxT⟩
    have hjoin_D : ∀ C1 C2, C1 ∩ D = T → C2 ∩ D = T → joinC C1 C2 ∩ D = T := by
      intro C1 C2 h1 h2
      ext x
      rw [Finset.mem_inter, hjoin_mem C1 C2 x h1 h2]
      constructor
      · rintro ⟨(⟨_, hxT⟩ | ⟨hxL, _⟩ | ⟨hxR, _, _⟩), hxD⟩
        · exact hxT
        · exact False.elim (Finset.disjoint_left.mp hL_disj_D hxL hxD)
        · exact False.elim (Finset.disjoint_left.mp hR_disj_D hxR hxD)
      · intro hxT; exact ⟨Or.inl ⟨hTD hxT, hxT⟩, hTD hxT⟩
    have hboth_in : ∀ C1 C2 x, C1 ∩ D = T → C2 ∩ D = T → x ∈ C1 → x ∈ C2 →
        x ∈ meetC C1 C2 ∧ x ∈ joinC C1 C2 := by
      intro C1 C2 x h1 h2 hx1 hx2
      rw [hmeet_mem C1 C2 x h1 h2, hjoin_mem C1 C2 x h1 h2]
      rcases hpart_v x with hxD | hxL | hxR
      · have hxT : x ∈ T := by rw [← h1]; exact Finset.mem_inter.mpr ⟨hx1, hxD⟩
        exact ⟨Or.inl ⟨hxD, hxT⟩, Or.inl ⟨hxD, hxT⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨hxL, hx1, hx2⟩), Or.inr (Or.inl ⟨hxL, Or.inl hx1⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨hxR, Or.inl hx1⟩), Or.inr (Or.inr ⟨hxR, hx1, hx2⟩)⟩
    have hmeet_hit : ∀ C1 C2, hitG G C1 → hitG G C2 → C1 ∩ D = T → C2 ∩ D = T → hitG G (meetC C1 C2) := by
      intro C1 C2 hG1 hG2 hD1 hD2 e he
      by_cases h1D : e.1 ∈ D
      · by_cases h1T : e.1 ∈ T
        · exact Or.inl ((hmeet_mem C1 C2 e.1 hD1 hD2).mpr (Or.inl ⟨h1D, h1T⟩))
        · have h1n1 : e.1 ∉ C1 := fun h => h1T (by rw [← hD1]; exact Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h1n2 : e.1 ∉ C2 := fun h => h1T (by rw [← hD2]; exact Finset.mem_inter.mpr ⟨h, h1D⟩)
          exact Or.inr (hboth_in C1 C2 e.2 hD1 hD2 ((hG1 e he).resolve_left h1n1) ((hG2 e he).resolve_left h1n2)).1
      · by_cases h2D : e.2 ∈ D
        · by_cases h2T : e.2 ∈ T
          · exact Or.inr ((hmeet_mem C1 C2 e.2 hD1 hD2).mpr (Or.inl ⟨h2D, h2T⟩))
          · have h2n1 : e.2 ∉ C1 := fun h => h2T (by rw [← hD1]; exact Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h2n2 : e.2 ∉ C2 := fun h => h2T (by rw [← hD2]; exact Finset.mem_inter.mpr ⟨h, h2D⟩)
            exact Or.inl (hboth_in C1 C2 e.1 hD1 hD2 ((hG1 e he).resolve_right h2n1) ((hG2 e he).resolve_right h2n2)).1
        · have hlr := hbip e he h1D h2D
          by_cases h1S : e.1 ∈ S
          · have h1L : e.1 ∈ L := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
            have h2R : e.2 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlr.mp h1S⟩, h2D⟩
            by_cases h11 : e.1 ∈ C1 ∧ e.1 ∈ C2
            · exact Or.inl ((hmeet_mem C1 C2 e.1 hD1 hD2).mpr (Or.inr (Or.inl ⟨h1L, h11.1, h11.2⟩)))
            · right
              rw [hmeet_mem C1 C2 e.2 hD1 hD2]
              refine Or.inr (Or.inr ⟨h2R, ?_⟩)
              by_cases hc1 : e.1 ∈ C1
              · exact Or.inr ((hG2 e he).resolve_left fun h => h11 ⟨hc1, h⟩)
              · exact Or.inl ((hG1 e he).resolve_left hc1)
          · have h2S : e.2 ∈ S := of_not_not (hlr.not.mp h1S)
            have h2L : e.2 ∈ L := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
            have h1R : e.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩, h1D⟩
            by_cases h22 : e.2 ∈ C1 ∧ e.2 ∈ C2
            · exact Or.inr ((hmeet_mem C1 C2 e.2 hD1 hD2).mpr (Or.inr (Or.inl ⟨h2L, h22.1, h22.2⟩)))
            · left
              rw [hmeet_mem C1 C2 e.1 hD1 hD2]
              refine Or.inr (Or.inr ⟨h1R, ?_⟩)
              by_cases hc1 : e.2 ∈ C1
              · exact Or.inr ((hG2 e he).resolve_right fun h => h22 ⟨hc1, h⟩)
              · exact Or.inl ((hG1 e he).resolve_right hc1)
    have hjoin_hit : ∀ C1 C2, hitG G C1 → hitG G C2 → C1 ∩ D = T → C2 ∩ D = T → hitG G (joinC C1 C2) := by
      intro C1 C2 hG1 hG2 hD1 hD2 e he
      by_cases h1D : e.1 ∈ D
      · by_cases h1T : e.1 ∈ T
        · exact Or.inl ((hjoin_mem C1 C2 e.1 hD1 hD2).mpr (Or.inl ⟨h1D, h1T⟩))
        · have h1n1 : e.1 ∉ C1 := fun h => h1T (by rw [← hD1]; exact Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h1n2 : e.1 ∉ C2 := fun h => h1T (by rw [← hD2]; exact Finset.mem_inter.mpr ⟨h, h1D⟩)
          exact Or.inr (hboth_in C1 C2 e.2 hD1 hD2 ((hG1 e he).resolve_left h1n1) ((hG2 e he).resolve_left h1n2)).2
      · by_cases h2D : e.2 ∈ D
        · by_cases h2T : e.2 ∈ T
          · exact Or.inr ((hjoin_mem C1 C2 e.2 hD1 hD2).mpr (Or.inl ⟨h2D, h2T⟩))
          · have h2n1 : e.2 ∉ C1 := fun h => h2T (by rw [← hD1]; exact Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h2n2 : e.2 ∉ C2 := fun h => h2T (by rw [← hD2]; exact Finset.mem_inter.mpr ⟨h, h2D⟩)
            exact Or.inl (hboth_in C1 C2 e.1 hD1 hD2 ((hG1 e he).resolve_right h2n1) ((hG2 e he).resolve_right h2n2)).2
        · have hlr := hbip e he h1D h2D
          by_cases h1S : e.1 ∈ S
          · have h1L : e.1 ∈ L := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
            have h2R : e.2 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlr.mp h1S⟩, h2D⟩
            by_cases h22 : e.2 ∈ C1 ∧ e.2 ∈ C2
            · exact Or.inr ((hjoin_mem C1 C2 e.2 hD1 hD2).mpr (Or.inr (Or.inr ⟨h2R, h22.1, h22.2⟩)))
            · left
              rw [hjoin_mem C1 C2 e.1 hD1 hD2]
              refine Or.inr (Or.inl ⟨h1L, ?_⟩)
              by_cases hc1 : e.2 ∈ C1
              · exact Or.inr ((hG2 e he).resolve_right fun h => h22 ⟨hc1, h⟩)
              · exact Or.inl ((hG1 e he).resolve_right hc1)
          · have h2S : e.2 ∈ S := of_not_not (hlr.not.mp h1S)
            have h2L : e.2 ∈ L := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
            have h1R : e.1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩, h1D⟩
            by_cases h11 : e.1 ∈ C1 ∧ e.1 ∈ C2
            · exact Or.inl ((hjoin_mem C1 C2 e.1 hD1 hD2).mpr (Or.inr (Or.inr ⟨h1R, h11.1, h11.2⟩)))
            · right
              rw [hjoin_mem C1 C2 e.2 hD1 hD2]
              refine Or.inr (Or.inl ⟨h2L, ?_⟩)
              by_cases hc1 : e.1 ∈ C1
              · exact Or.inr ((hG2 e he).resolve_left fun h => h11 ⟨hc1, h⟩)
              · exact Or.inl ((hG1 e he).resolve_left hc1)
    have hmod_ind : ∀ C1 C2 x, C1 ∩ D = T → C2 ∩ D = T →
        (if x ∈ meetC C1 C2 then (1 : Nat) else 0) + (if x ∈ joinC C1 C2 then 1 else 0) =
        (if x ∈ C1 then 1 else 0) + (if x ∈ C2 then 1 else 0) := by
      intro C1 C2 x hD1 hD2
      simp only [hmeet_mem C1 C2 x hD1 hD2, hjoin_mem C1 C2 x hD1 hD2]
      rcases hpart_v x with hxD | hxL | hxR
      · have hL' : x ∉ L := fun h => Finset.disjoint_left.mp hL_disj_D h hxD
        have hR' : x ∉ R := fun h => Finset.disjoint_left.mp hR_disj_D h hxD
        have h1 : x ∈ C1 ↔ x ∈ T := ⟨fun h => by rw [← hD1]; exact Finset.mem_inter.mpr ⟨h, hxD⟩,
          fun h => (Finset.mem_inter.mp (hD1.symm ▸ h)).1⟩
        have h2 : x ∈ C2 ↔ x ∈ T := ⟨fun h => by rw [← hD2]; exact Finset.mem_inter.mpr ⟨h, hxD⟩,
          fun h => (Finset.mem_inter.mp (hD2.symm ▸ h)).1⟩
        by_cases hxT : x ∈ T <;> simp [hxD, hL', hR', hxT, h1, h2]
      · have hD' : x ∉ D := fun h => Finset.disjoint_left.mp hL_disj_D hxL h
        have hR' : x ∉ R := fun h => Finset.disjoint_left.mp hL_disj_R hxL h
        by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hD', hxL, hR', h1, h2]
      · have hD' : x ∉ D := fun h => Finset.disjoint_left.mp hR_disj_D hxR h
        have hL' : x ∉ L := fun h => Finset.disjoint_left.mp hL_disj_R h hxR
        by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hD', hL', hxR, h1, h2]
    have hmod_sum : ∀ C1 C2, C1 ∩ D = T → C2 ∩ D = T →
        (meetC C1 C2).sum w + (joinC C1 C2).sum w = C1.sum w + C2.sum w := by
      intro C1 C2 hD1 hD2
      have hrew : ∀ A : Finset (Fin n), A.sum w =
          ∑ x : Fin n, (if x ∈ A then (1 : Nat) else 0) * w x := by
        intro A
        have h1 : (∑ x : Fin n, (if x ∈ A then (1 : Nat) else 0) * w x) =
            ∑ x : Fin n, if x ∈ A then w x else 0 :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hi := hmod_ind C1 C2 x hD1 hD2
      calc (if x ∈ meetC C1 C2 then 1 else 0) * w x + (if x ∈ joinC C1 C2 then 1 else 0) * w x
          = ((if x ∈ meetC C1 C2 then 1 else 0) + (if x ∈ joinC C1 C2 then 1 else 0)) * w x := by ring
        _ = ((if x ∈ C1 then 1 else 0) + (if x ∈ C2 then 1 else 0)) * w x := by rw [hi]
        _ = (if x ∈ C1 then 1 else 0) * w x + (if x ∈ C2 then 1 else 0) * w x := by ring
    have hmod_term : ∀ C1 C2, C1 ∩ D = T → C2 ∩ D = T →
        (Finset.univ.filter fun i : Fin p => s i ∈ meetC C1 C2).card +
        (Finset.univ.filter fun i : Fin p => s i ∈ joinC C1 C2).card =
        (Finset.univ.filter fun i : Fin p => s i ∈ C1).card +
        (Finset.univ.filter fun i : Fin p => s i ∈ C2).card := by
      intro C1 C2 hD1 hD2
      have hrew : ∀ A : Finset (Fin n), (Finset.univ.filter fun i : Fin p => s i ∈ A).card =
          ∑ i : Fin p, if s i ∈ A then (1 : Nat) else 0 := by
        intro A; rw [Finset.card_filter]
      rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => hmod_ind C1 C2 (s i) hD1 hD2
    have hterm_le_q : ∀ C : Finset (Fin n), hitG G C →
        (∀ C', hitG G C' → (∀ i, s i ∈ C') → C.sum w + q ≤ C'.sum w) →
        (Finset.univ.filter fun i : Fin p => s i ∈ C).card ≤ q := by
      intro C hGC hCall
      let Y := Finset.univ.filter fun i : Fin p => s i ∈ C
      let miss := Finset.univ.filter fun i : Fin p => s i ∉ C
      let C' := C ∪ miss.image s
      have hdisj : Disjoint C (miss.image s) := by
        rw [Finset.disjoint_left]
        intro x hx hmx
        rcases Finset.mem_image.mp hmx with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2 hx
      have hms : (miss.image s).sum w = miss.card := by
        rw [Finset.sum_image (fun a _ b _ hab => helig.2.1 hab)]
        simp [helig.2.2]
      have hYm : Y.card + miss.card = p := by
        have h1 := filter_card_add_not (Finset.univ : Finset (Fin p)) (fun i => s i ∈ C)
        simpa [Y, miss] using h1
      have hC'_hit : hitG G C' := fun e he => by
        rcases hGC e he with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr (Finset.mem_union_left _ h2)
      have hC'_all : ∀ i, s i ∈ C' := fun i => by
        by_cases hi : s i ∈ C
        · exact Finset.mem_union_left _ hi
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      have hle := hCall C' hC'_hit hC'_all
      rw [Finset.sum_union hdisj, hms] at hle
      change C.sum w + q ≤ C.sum w + miss.card at hle
      change Y.card ≤ q
      omega
    have hclosed : ∀ C1 ∈ ℱ, ∀ C2 ∈ ℱ, meetC C1 C2 ∈ ℱ ∧ joinC C1 C2 ∈ ℱ := by
      intro C1 h1 C2 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hG1, hD1, hmin1, hall1, hq1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hG2, hD2, hmin2, _, hq2⟩
      have hGm := hmeet_hit C1 C2 hG1 hG2 hD1 hD2
      have hGj := hjoin_hit C1 C2 hG1 hG2 hD1 hD2
      have hDm := hmeet_D C1 C2 hD1 hD2
      have hDj := hjoin_D C1 C2 hD1 hD2
      have hs12 : C1.sum w = C2.sum w := le_antisymm (hmin1 C2 hG2) (hmin2 C1 hG1)
      have hsum := hmod_sum C1 C2 hD1 hD2
      have hle_m : C1.sum w ≤ (meetC C1 C2).sum w := hmin1 _ hGm
      have hle_j : C1.sum w ≤ (joinC C1 C2).sum w := hmin1 _ hGj
      have hsm : (meetC C1 C2).sum w = C1.sum w := by omega
      have hsj : (joinC C1 C2).sum w = C1.sum w := by omega
      have hmin_m : ∀ C', hitG G C' → (meetC C1 C2).sum w ≤ C'.sum w := fun C' h => by rw [hsm]; exact hmin1 C' h
      have hmin_j : ∀ C', hitG G C' → (joinC C1 C2).sum w ≤ C'.sum w := fun C' h => by rw [hsj]; exact hmin1 C' h
      have hall_m : ∀ C', hitG G C' → (∀ i, s i ∈ C') → (meetC C1 C2).sum w + q ≤ C'.sum w :=
        fun C' h ha => by rw [hsm]; exact hall1 C' h ha
      have hall_j : ∀ C', hitG G C' → (∀ i, s i ∈ C') → (joinC C1 C2).sum w + q ≤ C'.sum w :=
        fun C' h ha => by rw [hsj]; exact hall1 C' h ha
      have htm_le := hterm_le_q _ hGm hall_m
      have htj_le := hterm_le_q _ hGj hall_j
      have htsum := hmod_term C1 C2 hD1 hD2
      have htm : (Finset.univ.filter fun i : Fin p => s i ∈ meetC C1 C2).card = q := by omega
      have htj : (Finset.univ.filter fun i : Fin p => s i ∈ joinC C1 C2).card = q := by omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGm, hDm, hmin_m, hall_m, htm⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGj, hDj, hmin_j, hall_j, htj⟩⟩
    have hex_min_max : (∃ Cmin ∈ ℱ, ∀ C ∈ ℱ, (∀ x ∈ L, x ∈ Cmin → x ∈ C) ∧ (∀ x ∈ R, x ∈ C → x ∈ Cmin)) ∧
        (∃ Cmax ∈ ℱ, ∀ C ∈ ℱ, (∀ x ∈ L, x ∈ C → x ∈ Cmax) ∧ (∀ x ∈ R, x ∈ Cmax → x ∈ C)) := by
      have hgen : ∀ (𝒜 : Finset (Finset (Fin n))), 𝒜.Nonempty → 𝒜 ⊆ ℱ →
          (∃ M ∈ ℱ, ∀ C ∈ 𝒜, (∀ x ∈ L, x ∈ M → x ∈ C) ∧ (∀ x ∈ R, x ∈ C → x ∈ M)) ∧
          (∃ J ∈ ℱ, ∀ C ∈ 𝒜, (∀ x ∈ L, x ∈ C → x ∈ J) ∧ (∀ x ∈ R, x ∈ J → x ∈ C)) := by
        intro 𝒜
        induction 𝒜 using Finset.induction_on with
        | empty =>
          intro hAne
          rcases hAne with ⟨x, hx⟩
          exact False.elim (Finset.notMem_empty x hx)
        | insert a s has ih =>
          intro _ hsub
          have haF : a ∈ ℱ := hsub (Finset.mem_insert_self a s)
          rcases s.eq_empty_or_nonempty with rfl | hs
          · exact ⟨⟨a, haF, fun C hC => by simp at hC; subst hC; exact ⟨fun _ _ h => h, fun _ _ h => h⟩⟩,
                   ⟨a, haF, fun C hC => by simp at hC; subst hC; exact ⟨fun _ _ h => h, fun _ _ h => h⟩⟩⟩
          · rcases ih hs (fun C hC => hsub (Finset.mem_insert_of_mem hC)) with ⟨⟨M, hMF, hM⟩, ⟨J, hJF, hJ⟩⟩
            have hDa : a ∩ D = T := (Finset.mem_filter.mp haF).2.2.1
            have hDM : M ∩ D = T := (Finset.mem_filter.mp hMF).2.2.1
            have hDJ : J ∩ D = T := (Finset.mem_filter.mp hJF).2.2.1
            refine ⟨⟨meetC a M, (hclosed a haF M hMF).1, fun C hC => ?_⟩,
                    ⟨joinC a J, (hclosed a haF J hJF).2, fun C hC => ?_⟩⟩
            · simp only [Finset.mem_insert] at hC
              rcases hC with hCa | hCs
              · rw [hCa]
                refine ⟨fun x hxL hx => ?_, fun x hxR hx => ?_⟩
                · rw [hmeet_mem a M x hDa hDM] at hx
                  rcases hx with ⟨hxD, _⟩ | ⟨_, h1, _⟩ | ⟨hxR, _⟩
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_D hxL hxD)
                  · exact h1
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_R hxL hxR)
                · exact (hmeet_mem a M x hDa hDM).mpr (Or.inr (Or.inr ⟨hxR, Or.inl hx⟩))
              · refine ⟨fun x hxL hx => ?_, fun x hxR hx => ?_⟩
                · rw [hmeet_mem a M x hDa hDM] at hx
                  rcases hx with ⟨hxD, _⟩ | ⟨_, _, h2⟩ | ⟨hxR, _⟩
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_D hxL hxD)
                  · exact (hM C hCs).1 x hxL h2
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_R hxL hxR)
                · exact (hmeet_mem a M x hDa hDM).mpr (Or.inr (Or.inr ⟨hxR, Or.inr ((hM C hCs).2 x hxR hx)⟩))
            · simp only [Finset.mem_insert] at hC
              rcases hC with hCa | hCs
              · rw [hCa]
                refine ⟨fun x hxL hx => ?_, fun x hxR hx => ?_⟩
                · exact (hjoin_mem a J x hDa hDJ).mpr (Or.inr (Or.inl ⟨hxL, Or.inl hx⟩))
                · rw [hjoin_mem a J x hDa hDJ] at hx
                  rcases hx with ⟨hxD, _⟩ | ⟨hxL, _⟩ | ⟨_, h1, _⟩
                  · exact False.elim (Finset.disjoint_left.mp hR_disj_D hxR hxD)
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_R hxL hxR)
                  · exact h1
              · refine ⟨fun x hxL hx => ?_, fun x hxR hx => ?_⟩
                · exact (hjoin_mem a J x hDa hDJ).mpr (Or.inr (Or.inl ⟨hxL, Or.inr ((hJ C hCs).1 x hxL hx)⟩))
                · rw [hjoin_mem a J x hDa hDJ] at hx
                  rcases hx with ⟨hxD, _⟩ | ⟨hxL, _⟩ | ⟨_, _, h2⟩
                  · exact False.elim (Finset.disjoint_left.mp hR_disj_D hxR hxD)
                  · exact False.elim (Finset.disjoint_left.mp hL_disj_R hxL hxR)
                  · exact (hJ C hCs).2 x hxR h2
      exact hgen ℱ hne (Finset.Subset.refl ℱ)
    rcases hex_min_max with ⟨⟨Cmin, hCminF, hCmin⟩, ⟨Cmax, hCmaxF, hCmax⟩⟩
    let F1 : Finset (Fin p) := Finset.univ.filter fun i => ∀ C ∈ ℱ, s i ∈ C
    let F0 : Finset (Fin p) := Finset.univ.filter fun i => ∀ C ∈ ℱ, s i ∉ C
    let VL : Finset (Fin p) := Finset.univ.filter fun i => s i ∈ L ∧ i ∉ F1 ∧ i ∉ F0
    let VR : Finset (Fin p) := Finset.univ.filter fun i => s i ∈ R ∧ i ∉ F1 ∧ i ∉ F0
    have hdisj_LR : Disjoint VL VR := by
      rw [Finset.disjoint_left]
      intro i hiL hiR
      exact Finset.disjoint_left.mp hL_disj_R (Finset.mem_filter.mp hiL).2.1 (Finset.mem_filter.mp hiR).2.1
    have hdisj_F10 : Disjoint F1 F0 := by
      rw [Finset.disjoint_left]
      intro i h1 h0
      rcases hne with ⟨C0, hC0⟩
      exact (Finset.mem_filter.mp h0).2 C0 hC0 ((Finset.mem_filter.mp h1).2 C0 hC0)
    have hpart_p : ∀ i : Fin p, i ∈ F1 ∨ i ∈ F0 ∨ i ∈ VL ∨ i ∈ VR := by
      intro i
      by_cases h1 : i ∈ F1
      · exact Or.inl h1
      · by_cases h0 : i ∈ F0
        · exact Or.inr (Or.inl h0)
        · rcases hpart_v (s i) with hiD | hiL | hiR
          · exfalso
            by_cases hiT : s i ∈ T
            · apply h1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hCF => ?_⟩
              have hCD : C ∩ D = T := (Finset.mem_filter.mp hCF).2.2.1
              exact (Finset.mem_inter.mp (hCD.symm ▸ hiT)).1
            · apply h0
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hCF hmem => ?_⟩
              have hCD : C ∩ D = T := (Finset.mem_filter.mp hCF).2.2.1
              exact hiT (by rw [← hCD]; exact Finset.mem_inter.mpr ⟨hmem, hiD⟩)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL, h1, h0⟩)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR, h1, h0⟩)))
    have hY_split : ∀ C ∈ ℱ,
        (Finset.univ.filter fun i : Fin p => s i ∈ C) =
          F1 ∪ (VL.filter fun i => s i ∈ C) ∪ (VR.filter fun i => s i ∈ C) := by
      intro C hCF
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro hiC
        rcases hpart_p i with h1 | h0 | hL' | hR'
        · exact Or.inl (Or.inl h1)
        · exact False.elim ((Finset.mem_filter.mp h0).2 C hCF hiC)
        · exact Or.inl (Or.inr ⟨hL', hiC⟩)
        · exact Or.inr ⟨hR', hiC⟩
      · rintro ((h1 | ⟨_, hiC⟩) | ⟨_, hiC⟩)
        · exact (Finset.mem_filter.mp h1).2 C hCF
        · exact hiC
        · exact hiC
    have hY_card_split : ∀ C ∈ ℱ,
        F1.card + (VL.filter fun i => s i ∈ C).card + (VR.filter fun i => s i ∈ C).card = q := by
      intro C hCF
      have hqC : (Finset.univ.filter fun i : Fin p => s i ∈ C).card = q := (Finset.mem_filter.mp hCF).2.2.2.2.2
      rw [hY_split C hCF] at hqC
      have hd1 : Disjoint F1 (VL.filter fun i => s i ∈ C) := by
        rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.1 h1
      have hd2 : Disjoint (F1 ∪ (VL.filter fun i => s i ∈ C)) (VR.filter fun i => s i ∈ C) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hiR := (Finset.mem_filter.mp h2).1
        rcases Finset.mem_union.mp h1 with hF1 | hVL
        · exact (Finset.mem_filter.mp hiR).2.2.1 hF1
        · exact Finset.disjoint_left.mp hdisj_LR (Finset.mem_filter.mp hVL).1 hiR
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hqC
      exact hqC
    have hCmin_L : (VL.filter fun i => s i ∈ Cmin) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hiL hiC
      have hnotF1 : i ∉ F1 := (Finset.mem_filter.mp hiL).2.2.1
      have hsL : s i ∈ L := (Finset.mem_filter.mp hiL).2.1
      exact hnotF1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hCF => (hCmin C hCF).1 (s i) hsL hiC⟩)
    have hCmin_R : (VR.filter fun i => s i ∈ Cmin) = VR := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hiR
      have hnotF0 : i ∉ F0 := (Finset.mem_filter.mp hiR).2.2.2
      have hsR : s i ∈ R := (Finset.mem_filter.mp hiR).2.1
      have hexC : ∃ C ∈ ℱ, s i ∈ C := by
        by_contra hno
        push Not at hno
        exact hnotF0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
      rcases hexC with ⟨C, hCF, hiC⟩
      exact (hCmin C hCF).2 (s i) hsR hiC
    have hCmax_L : (VL.filter fun i => s i ∈ Cmax) = VL := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hiL
      have hnotF0 : i ∉ F0 := (Finset.mem_filter.mp hiL).2.2.2
      have hsL : s i ∈ L := (Finset.mem_filter.mp hiL).2.1
      have hexC : ∃ C ∈ ℱ, s i ∈ C := by
        by_contra hno
        push Not at hno
        exact hnotF0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
      rcases hexC with ⟨C, hCF, hiC⟩
      exact (hCmax C hCF).1 (s i) hsL hiC
    have hCmax_R : (VR.filter fun i => s i ∈ Cmax) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hiR hiC
      have hnotF1 : i ∉ F1 := (Finset.mem_filter.mp hiR).2.2.1
      have hsR : s i ∈ R := (Finset.mem_filter.mp hiR).2.1
      exact hnotF1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hCF => (hCmax C hCF).2 (s i) hsR hiC⟩)
    have hVR_card : F1.card + VR.card = q := by
      have := hY_card_split Cmin hCminF
      rw [hCmin_L, hCmin_R, Finset.card_empty, add_zero] at this
      exact this
    have hVL_card : F1.card + VL.card = q := by
      have := hY_card_split Cmax hCmaxF
      rw [hCmax_L, hCmax_R, Finset.card_empty, add_zero] at this
      exact this
    have hF0_card : F0.card = F1.card := by
      have hunion : F1 ∪ F0 ∪ VL ∪ VR = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart_p i with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hd_F_L : Disjoint (F1 ∪ F0) VL := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_filter.mp h2).2.2.1 h
        · exact (Finset.mem_filter.mp h2).2.2.2 h
      have hd_FL_R : Disjoint (F1 ∪ F0 ∪ VL) VR := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_union.mp h1 with h12 | hL'
        · rcases Finset.mem_union.mp h12 with h | h
          · exact (Finset.mem_filter.mp h2).2.2.1 h
          · exact (Finset.mem_filter.mp h2).2.2.2 h
        · exact Finset.disjoint_left.mp hdisj_LR hL' h2
      have htot : (F1 ∪ F0 ∪ VL ∪ VR).card = p := by
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hd_FL_R, Finset.card_union_of_disjoint hd_F_L,
        Finset.card_union_of_disjoint hdisj_F10] at htot
      omega
    let phi : Finset (Fin n) → Finset (Fin p) := fun C =>
      (VL.filter fun i => s i ∈ C) ∪ (VR.filter fun i => s i ∉ C)
    let 𝒰 : Finset (Finset (Fin p)) := ℱ.image phi
    have hphi_min : phi Cmin = ∅ := by
      simp only [phi, hCmin_L, Finset.empty_union]
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hiR
      have : i ∈ VR.filter fun i => s i ∈ Cmin := hCmin_R.symm ▸ hiR
      exact (Finset.mem_filter.mp this).2
    have hphi_max : phi Cmax = VL ∪ VR := by
      simp only [phi, hCmax_L]
      congr 1
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hiR hiC
      have : i ∈ (∅ : Finset (Fin p)) := hCmax_R ▸ Finset.mem_filter.mpr ⟨hiR, hiC⟩
      exact Finset.notMem_empty i this
    have hphi_meet : ∀ C1 ∈ ℱ, ∀ C2 ∈ ℱ, phi (meetC C1 C2) = phi C1 ∩ phi C2 := by
      intro C1 h1 C2 h2
      have hD1 : C1 ∩ D = T := (Finset.mem_filter.mp h1).2.2.1
      have hD2 : C2 ∩ D = T := (Finset.mem_filter.mp h2).2.2.1
      ext i
      simp only [phi, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      by_cases hiL : i ∈ VL
      · have hiR : i ∉ VR := Finset.disjoint_left.mp hdisj_LR hiL
        have hsL : s i ∈ L := (Finset.mem_filter.mp hiL).2.1
        have hsD : s i ∉ D := fun h => Finset.disjoint_left.mp hL_disj_D hsL h
        have hsR : s i ∉ R := fun h => Finset.disjoint_left.mp hL_disj_R hsL h
        simp [hiL, hiR, hmeet_mem C1 C2 (s i) hD1 hD2, hsL, hsD, hsR]
      · by_cases hiR : i ∈ VR
        · have hsR : s i ∈ R := (Finset.mem_filter.mp hiR).2.1
          have hsD : s i ∉ D := fun h => Finset.disjoint_left.mp hR_disj_D hsR h
          have hsL : s i ∉ L := fun h => Finset.disjoint_left.mp hL_disj_R h hsR
          simp [hiL, hiR, hmeet_mem C1 C2 (s i) hD1 hD2, hsR, hsD, hsL]
        · simp [hiL, hiR]
    have hphi_join : ∀ C1 ∈ ℱ, ∀ C2 ∈ ℱ, phi (joinC C1 C2) = phi C1 ∪ phi C2 := by
      intro C1 h1 C2 h2
      have hD1 : C1 ∩ D = T := (Finset.mem_filter.mp h1).2.2.1
      have hD2 : C2 ∩ D = T := (Finset.mem_filter.mp h2).2.2.1
      ext i
      simp only [phi, Finset.mem_union, Finset.mem_filter]
      by_cases hiL : i ∈ VL
      · have hiR : i ∉ VR := Finset.disjoint_left.mp hdisj_LR hiL
        have hsL : s i ∈ L := (Finset.mem_filter.mp hiL).2.1
        have hsD : s i ∉ D := fun h => Finset.disjoint_left.mp hL_disj_D hsL h
        have hsR : s i ∉ R := fun h => Finset.disjoint_left.mp hL_disj_R hsL h
        simp [hiL, hiR, hjoin_mem C1 C2 (s i) hD1 hD2, hsL, hsD, hsR]
      · by_cases hiR : i ∈ VR
        · have hsR : s i ∈ R := (Finset.mem_filter.mp hiR).2.1
          have hsD : s i ∉ D := fun h => Finset.disjoint_left.mp hR_disj_D hsR h
          have hsL : s i ∉ L := fun h => Finset.disjoint_left.mp hL_disj_R h hsR
          simp only [hiL, hiR, false_and, false_or, true_and, hjoin_mem C1 C2 (s i) hD1 hD2,
            hsR, hsD, hsL, not_and]
          tauto
        · simp [hiL, hiR]
    have hU_empty : ∅ ∈ 𝒰 := Finset.mem_image.mpr ⟨Cmin, hCminF, hphi_min⟩
    have hU_full : VL ∪ VR ∈ 𝒰 := Finset.mem_image.mpr ⟨Cmax, hCmaxF, hphi_max⟩
    have hU_sub : ∀ U ∈ 𝒰, U ⊆ VL ∪ VR := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
    have hU_inter : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰 := by
      intro U hU V hV
      rcases Finset.mem_image.mp hU with ⟨C1, h1, rfl⟩
      rcases Finset.mem_image.mp hV with ⟨C2, h2, rfl⟩
      exact Finset.mem_image.mpr ⟨meetC C1 C2, (hclosed C1 h1 C2 h2).1, hphi_meet C1 h1 C2 h2⟩
    have hU_union : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∪ V ∈ 𝒰 := by
      intro U hU V hV
      rcases Finset.mem_image.mp hU with ⟨C1, h1, rfl⟩
      rcases Finset.mem_image.mp hV with ⟨C2, h2, rfl⟩
      exact Finset.mem_image.mpr ⟨joinC C1 C2, (hclosed C1 h1 C2 h2).2, hphi_join C1 h1 C2 h2⟩
    have hU_bal : ∀ U ∈ 𝒰, (U ∩ VL).card = (U ∩ VR).card := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨C, hCF, rfl⟩
      have hL_eq : phi C ∩ VL = VL.filter fun i => s i ∈ C := by
        ext i; simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨(⟨h1, h2⟩ | ⟨h1, _⟩), h3⟩
          · exact ⟨h3, h2⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_LR h3 h1)
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h1⟩
      have hR_eq : phi C ∩ VR = VR.filter fun i => s i ∉ C := by
        ext i; simp only [phi, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨(⟨h1, _⟩ | ⟨h1, h2⟩), h3⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_LR h1 h3)
          · exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr ⟨h1, h2⟩, h1⟩
      rw [hL_eq, hR_eq]
      have hRsum := filter_card_add_not VR (fun i => s i ∈ C)
      have hCsum := hY_card_split C hCF
      omega
    rcases ring_balanced_bijection VL VR hdisj_LR 𝒰 hU_empty hU_full hU_sub hU_inter hU_union hU_bal with
      ⟨eV, heV⟩
    let eF : { x : Fin p // x ∈ F1 } ≃ { y : Fin p // y ∈ F0 } :=
      Fintype.equivOfCardEq (by simp [hF0_card])
    let f : Fin p → Fin p := fun i =>
      if h1 : i ∈ F1 then (eF ⟨i, h1⟩).1
      else if h0 : i ∈ F0 then (eF.symm ⟨i, h0⟩).1
      else if hL' : i ∈ VL then (eV ⟨i, hL'⟩).1
      else if hR' : i ∈ VR then (eV.symm ⟨i, hR'⟩).1
      else i
    have hF1_notL : ∀ i ∈ F1, i ∉ VL := fun i h1 hL' => (Finset.mem_filter.mp hL').2.2.1 h1
    have hF1_notR : ∀ i ∈ F1, i ∉ VR := fun i h1 hR' => (Finset.mem_filter.mp hR').2.2.1 h1
    have hF0_notL : ∀ i ∈ F0, i ∉ VL := fun i h0 hL' => (Finset.mem_filter.mp hL').2.2.2 h0
    have hF0_notR : ∀ i ∈ F0, i ∉ VR := fun i h0 hR' => (Finset.mem_filter.mp hR').2.2.2 h0
    refine ⟨f, fun i => ⟨?_, ?_⟩, fun C hGC hCD hCmin' hCall' hCq i => ?_⟩
    · rcases hpart_p i with h1 | h0 | hL' | hR'
      · have h0' : (eF ⟨i, h1⟩).1 ∈ F0 := (eF ⟨i, h1⟩).2
        have hn1 : (eF ⟨i, h1⟩).1 ∉ F1 := fun h => Finset.disjoint_left.mp hdisj_F10 h h0'
        simp only [f, h1, ↓reduceDIte, hn1, h0']
        exact congrArg Subtype.val (Equiv.symm_apply_apply eF ⟨i, h1⟩)
      · have hn1 : i ∉ F1 := fun h => Finset.disjoint_left.mp hdisj_F10 h h0
        have h1' : (eF.symm ⟨i, h0⟩).1 ∈ F1 := (eF.symm ⟨i, h0⟩).2
        simp only [f, hn1, h0, ↓reduceDIte, h1']
        exact congrArg Subtype.val (Equiv.apply_symm_apply eF ⟨i, h0⟩)
      · have hn1 : i ∉ F1 := fun h => hF1_notL i h hL'
        have hn0 : i ∉ F0 := fun h => hF0_notL i h hL'
        have hR' : (eV ⟨i, hL'⟩).1 ∈ VR := (eV ⟨i, hL'⟩).2
        have hn1' : (eV ⟨i, hL'⟩).1 ∉ F1 := fun h => hF1_notR _ h hR'
        have hn0' : (eV ⟨i, hL'⟩).1 ∉ F0 := fun h => hF0_notR _ h hR'
        have hnL' : (eV ⟨i, hL'⟩).1 ∉ VL := fun h => Finset.disjoint_left.mp hdisj_LR h hR'
        simp only [f, hn1, hn0, hL', ↓reduceDIte, hn1', hn0', hnL', hR']
        exact congrArg Subtype.val (Equiv.symm_apply_apply eV ⟨i, hL'⟩)
      · have hn1 : i ∉ F1 := fun h => hF1_notR i h hR'
        have hn0 : i ∉ F0 := fun h => hF0_notR i h hR'
        have hnL : i ∉ VL := fun h => Finset.disjoint_left.mp hdisj_LR h hR'
        have hL' : (eV.symm ⟨i, hR'⟩).1 ∈ VL := (eV.symm ⟨i, hR'⟩).2
        have hn1' : (eV.symm ⟨i, hR'⟩).1 ∉ F1 := fun h => hF1_notL _ h hL'
        have hn0' : (eV.symm ⟨i, hR'⟩).1 ∉ F0 := fun h => hF0_notL _ h hL'
        simp only [f, hn1, hn0, hnL, hR', ↓reduceDIte, hn1', hn0', hL']
        exact congrArg Subtype.val (Equiv.apply_symm_apply eV ⟨i, hR'⟩)
    · intro heq
      rcases hpart_p i with h1 | h0 | hL' | hR'
      · have h0' : f i ∈ F0 := by simp only [f, h1, ↓reduceDIte]; exact (eF ⟨i, h1⟩).2
        exact Finset.disjoint_left.mp hdisj_F10 h1 (heq ▸ h0')
      · have hn1 : i ∉ F1 := fun h => Finset.disjoint_left.mp hdisj_F10 h h0
        have h1' : f i ∈ F1 := by simp only [f, hn1, h0, ↓reduceDIte]; exact (eF.symm ⟨i, h0⟩).2
        exact Finset.disjoint_left.mp hdisj_F10 (heq ▸ h1') h0
      · have hn1 : i ∉ F1 := fun h => hF1_notL i h hL'
        have hn0 : i ∉ F0 := fun h => hF0_notL i h hL'
        have hR' : f i ∈ VR := by simp only [f, hn1, hn0, hL', ↓reduceDIte]; exact (eV ⟨i, hL'⟩).2
        exact Finset.disjoint_left.mp hdisj_LR hL' (heq ▸ hR')
      · have hn1 : i ∉ F1 := fun h => hF1_notR i h hR'
        have hn0 : i ∉ F0 := fun h => hF0_notR i h hR'
        have hnL : i ∉ VL := fun h => Finset.disjoint_left.mp hdisj_LR h hR'
        have hL' : f i ∈ VL := by simp only [f, hn1, hn0, hnL, hR', ↓reduceDIte]; exact (eV.symm ⟨i, hR'⟩).2
        exact Finset.disjoint_left.mp hdisj_LR (heq ▸ hL') hR'
    · have hCF : C ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGC, hCD, hCmin', hCall', hCq⟩
      have hphiU : phi C ∈ 𝒰 := Finset.mem_image.mpr ⟨C, hCF, rfl⟩
      rcases hpart_p i with h1 | h0 | hL' | hR'
      · have hfi : f i ∈ F0 := by simp only [f, h1, ↓reduceDIte]; exact (eF ⟨i, h1⟩).2
        have hl : s i ∈ C := (Finset.mem_filter.mp h1).2 C hCF
        have hr : s (f i) ∉ C := (Finset.mem_filter.mp hfi).2 C hCF
        simp [hl, hr]
      · have hn1 : i ∉ F1 := fun h => Finset.disjoint_left.mp hdisj_F10 h h0
        have hfi : f i ∈ F1 := by simp only [f, hn1, h0, ↓reduceDIte]; exact (eF.symm ⟨i, h0⟩).2
        have hl : s i ∉ C := (Finset.mem_filter.mp h0).2 C hCF
        have hr : s (f i) ∈ C := (Finset.mem_filter.mp hfi).2 C hCF
        simp [hl, hr]
      · have hn1 : i ∉ F1 := fun h => hF1_notL i h hL'
        have hn0 : i ∉ F0 := fun h => hF0_notL i h hL'
        have hfeq : f i = (eV ⟨i, hL'⟩).1 := by simp only [f, hn1, hn0, hL', ↓reduceDIte]
        have hR' : (eV ⟨i, hL'⟩).1 ∈ VR := (eV ⟨i, hL'⟩).2
        have hiff := heV ⟨i, hL'⟩ (phi C) hphiU
        have hL_in : i ∈ phi C ↔ s i ∈ C := by
          simp only [phi, Finset.mem_union, Finset.mem_filter, hL', true_and]
          exact ⟨fun h => h.resolve_right (fun hr => Finset.disjoint_left.mp hdisj_LR hL' hr.1), Or.inl⟩
        have hR_in : (eV ⟨i, hL'⟩).1 ∈ phi C ↔ s (eV ⟨i, hL'⟩).1 ∉ C := by
          simp only [phi, Finset.mem_union, Finset.mem_filter, hR', true_and]
          exact ⟨fun h => h.resolve_left (fun hl => Finset.disjoint_left.mp hdisj_LR hl.1 hR'), Or.inr⟩
        rw [hfeq, ← hR_in, ← hiff, hL_in]
      · have hn1 : i ∉ F1 := fun h => hF1_notR i h hR'
        have hn0 : i ∉ F0 := fun h => hF0_notR i h hR'
        have hnL : i ∉ VL := fun h => Finset.disjoint_left.mp hdisj_LR h hR'
        have hfeq : f i = (eV.symm ⟨i, hR'⟩).1 := by simp only [f, hn1, hn0, hnL, hR', ↓reduceDIte]
        let x : { x : Fin p // x ∈ VL } := eV.symm ⟨i, hR'⟩
        have hxR : (eV x).1 = i := congrArg Subtype.val (Equiv.apply_symm_apply eV ⟨i, hR'⟩)
        have hiff := heV x (phi C) hphiU
        rw [hxR] at hiff
        have hL_in : x.1 ∈ phi C ↔ s x.1 ∈ C := by
          simp only [phi, Finset.mem_union, Finset.mem_filter, x.2, true_and]
          exact ⟨fun h => h.resolve_right (fun hr => Finset.disjoint_left.mp hdisj_LR x.2 hr.1), Or.inl⟩
        have hR_in : i ∈ phi C ↔ s i ∉ C := by
          simp only [phi, Finset.mem_union, Finset.mem_filter, hR', true_and]
          exact ⟨fun h => h.resolve_left (fun hl => Finset.disjoint_left.mp hdisj_LR hl.1 hR'), Or.inr⟩
        rw [hfeq]
        change s i ∈ C ↔ s x.1 ∉ C
        rw [← hL_in, hiff, hR_in, not_not]
  · rcases exists_any_matching hq hp with ⟨f0, hf0⟩
    refine ⟨f0, hf0, fun C hGC hCD hCmin' hCall' hCq => ?_⟩
    exact False.elim (hne ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGC, hCD, hCmin', hCall', hCq⟩⟩)

private lemma suites_to_matchings {p q m d : Nat} (hq : 0 < q) (hp : p = 2 * q)
    (hs : suitesG p q m d) : matchingsG p q (m * 2 ^ d) := by
  classical
  rcases hs with ⟨n, G, s, w, helig, hdel, huniv⟩
  choose D S hD_card hbip using hdel
  have hbranch : ∀ (j : Fin m) (T : Finset (Fin (n j))), T ⊆ D j →
      ∃ f : Fin p → Fin p, (∀ i, f (f i) = i ∧ f i ≠ i) ∧
        ∀ C : Finset (Fin (n j)),
          hitG (G j) C → C ∩ D j = T →
          (∀ C', hitG (G j) C' → C.sum (w j) ≤ C'.sum (w j)) →
          (∀ C', hitG (G j) C' → (∀ i, s j i ∈ C') → C.sum (w j) + q ≤ C'.sum (w j)) →
          (Finset.univ.filter fun i : Fin p => s j i ∈ C).card = q →
          ∀ i : Fin p, s j i ∈ C ↔ s j (f i) ∉ C :=
    fun j T hTD => branch_matching hq hp (G j) (s j) (w j) (helig j) (D j) (S j) (hbip j) T hTD
  choose fBranch hfBranch_inv hfBranch_cov using hbranch
  have h2d_pos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
  have hpow_le : ∀ j : Fin m, (D j).powerset.card ≤ 2 ^ d := fun j => by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by omega) (hD_card j)
  let eqP : (j : Fin m) → ↥(D j).powerset ≃ Fin (D j).powerset.card :=
    fun j => Fintype.equivFinOfCardEq (Fintype.card_coe (D j).powerset)
  let decT : (j : Fin m) → Fin (2 ^ d) → { T : Finset (Fin (n j)) // T ⊆ D j } := fun j idx =>
    if h : idx.val < (D j).powerset.card then
      let res := (eqP j).symm ⟨idx.val, h⟩
      ⟨res.1, Finset.mem_powerset.mp res.2⟩
    else ⟨∅, Finset.empty_subset _⟩
  let F_all : Fin (m * 2 ^ d) → Fin p → Fin p := fun k =>
    let j : Fin m := ⟨k.val / 2 ^ d, Nat.div_lt_of_lt_mul (mul_comm m (2 ^ d) ▸ k.isLt)⟩
    let idx : Fin (2 ^ d) := ⟨k.val % 2 ^ d, Nat.mod_lt _ h2d_pos⟩
    let T := decT j idx
    fBranch j T.1 T.2
  refine ⟨F_all, fun k => hfBranch_inv _ _ _, fun X hX => ?_⟩
  rcases probe_extract hq hp n G s w huniv helig X hX with ⟨j, C, hGC, hCmin, hCall, hCY⟩
  let T : Finset (Fin (n j)) := C ∩ D j
  have hTD : T ⊆ D j := Finset.inter_subset_right
  have hTmem : T ∈ (D j).powerset := Finset.mem_powerset.mpr hTD
  let r0 : Fin (D j).powerset.card := eqP j ⟨T, hTmem⟩
  have hr0_lt : r0.val < 2 ^ d := lt_of_lt_of_le r0.isLt (hpow_le j)
  let k : Fin (m * 2 ^ d) := ⟨j.val * 2 ^ d + r0.val, by
    have hj := j.isLt
    have h1 : (j.val + 1) * 2 ^ d ≤ m * 2 ^ d := Nat.mul_le_mul_right _ hj
    have h2 : (j.val + 1) * 2 ^ d = j.val * 2 ^ d + 2 ^ d := by ring
    omega⟩
  have hk_div : k.val / 2 ^ d = j.val := by
    dsimp [k]
    rw [mul_comm j.val (2 ^ d), Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hr0_lt, add_zero]
  have hk_mod : k.val % 2 ^ d = r0.val := by
    dsimp [k]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr0_lt]
  have hj_eq : (⟨k.val / 2 ^ d, Nat.div_lt_of_lt_mul (mul_comm m (2 ^ d) ▸ k.isLt)⟩ : Fin m) = j :=
    Fin.ext hk_div
  have hdec_eq : (decT j ⟨r0.val, hr0_lt⟩).1 = T := by
    dsimp [decT]
    simp only [r0.isLt, ↓reduceDIte]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (eqP j) ⟨T, hTmem⟩)
  have hF_eq : F_all k = fBranch j T hTD := by
    dsimp [F_all]
    have haux : ∀ (j1 : Fin m) (hj1 : j1 = j) (idx1 : Fin (2 ^ d)) (hidx1 : idx1.val = r0.val),
        fBranch j1 (decT j1 idx1).1 (decT j1 idx1).2 = fBranch j T hTD := by
      intro j1 hj1 idx1 hidx1
      subst hj1
      have hidx_eq : idx1 = ⟨r0.val, hr0_lt⟩ := Fin.ext hidx1
      subst hidx_eq
      have hTeq : decT j1 ⟨r0.val, hr0_lt⟩ = ⟨T, hTD⟩ := Subtype.ext hdec_eq
      rw [hTeq]
    exact haux _ hj_eq _ hk_mod
  have hYq : (Finset.univ.filter fun i : Fin p => s j i ∈ C).card = q := by
    have : (Finset.univ.filter fun i : Fin p => s j i ∈ C) = X := by
      ext i; simp [hCY i]
    rw [this, hX]
  refine ⟨k, fun i => ?_⟩
  rw [hF_eq, ← hCY i, ← hCY (fBranch j T hTD i)]
  exact hfBranch_cov j T hTD C hGC rfl hCmin hCall hYq i

private lemma two_involution_bicoloring {p : Nat} (f0 f1 : Fin p → Fin p)
    (hf0 : ∀ i, f0 (f0 i) = i ∧ f0 i ≠ i) (hf1 : ∀ i, f1 (f1 i) = i ∧ f1 i ≠ i) :
    ∃ X : Finset (Fin p), (∀ i, i ∈ X ↔ f0 i ∉ X) ∧ (∀ i, i ∈ X ↔ f1 i ∉ X) := by
  classical
  let h : Fin p → Fin p := fun x => f1 (f0 x)
  have hbij : Function.Bijective h := by
    have hlinv : Function.LeftInverse (fun x => f0 (f1 x)) h := fun x => by
      dsimp [h]; rw [(hf1 _).1, (hf0 _).1]
    have hrinv : Function.RightInverse (fun x => f0 (f1 x)) h := fun x => by
      dsimp [h]; rw [(hf0 _).1, (hf1 _).1]
    exact ⟨hlinv.injective, hrinv.surjective⟩
  let hPerm : Equiv.Perm (Fin p) := Equiv.ofBijective h hbij
  have hno_odd : ∀ r : Nat, ∀ x : Fin p, h^[r] x ≠ f0 x := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro x heq
      match r with
      | 0 => exact (hf0 x).2 heq.symm
      | 1 => exact (hf1 (f0 x)).2 heq
      | r + 2 =>
        have h1 : f1 (f0 (h^[r] (f1 (f0 x)))) = f0 x := by
          have : h^[r + 2] x = h (h^[r] (h x)) := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
          rw [this] at heq
          exact heq
        have h2 : f0 (h^[r] (f1 (f0 x))) = f1 (f0 x) := by
          have := congrArg f1 h1
          simpa [(hf1 _).1] using this
        have h3 : h^[r] (f1 (f0 x)) = f0 (f1 (f0 x)) := by
          have := congrArg f0 h2
          simpa [(hf0 _).1] using this
        exact ih r (by omega) (f1 (f0 x)) h3
  let EvenR : Fin p → Fin p → Prop := fun x y => ∃ r : Nat, h^[r] x = y
  have hEven_refl : ∀ x, EvenR x x := fun x => ⟨0, rfl⟩
  have hEven_trans : ∀ x y z, EvenR x y → EvenR y z → EvenR x z := by
    rintro x y z ⟨r1, rfl⟩ ⟨r2, rfl⟩
    exact ⟨r2 + r1, by rw [Function.iterate_add_apply]⟩
  have hEven_symm : ∀ x y, EvenR x y → EvenR y x := by
    rintro x y ⟨r, rfl⟩
    have hpow : ∀ (n : Nat) (z : Fin p), (hPerm ^ n) z = h^[n] z := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
        rfl
    have hord := isOfFinOrder_of_finite hPerm
    rcases isOfFinOrder_iff_pow_eq_one.mp hord with ⟨N, hNpos, hN1⟩
    have hmod : r % N < N := Nat.mod_lt r hNpos
    refine ⟨N - r % N, ?_⟩
    rw [← hpow r x, ← hpow (N - r % N) ((hPerm ^ r) x), ← Equiv.Perm.mul_apply, ← pow_add]
    have hadd : (N - r % N) + r = (r / N + 1) * N := by
      have hdm := Nat.div_add_mod r N
      have hcm : (r / N) * N = N * (r / N) := mul_comm _ _
      have hmul : (r / N + 1) * N = (r / N) * N + N := by ring
      omega
    rw [hadd, pow_mul', hN1, one_pow]
    rfl
  have hEven_conj : ∀ x y, EvenR x y → EvenR (f0 y) (f0 x) := by
    rintro x y ⟨r, rfl⟩
    have haux : ∀ n : Nat, ∀ a : Fin p, h^[n] (f0 (h^[n] a)) = f0 a := by
      intro n
      induction n with
      | zero => intro a; rfl
      | succ n ih =>
        intro a
        have hstep : ∀ z : Fin p, h (f0 (h z)) = f0 z := fun z => by
          dsimp [h]; rw [(hf0 _).1, (hf1 _).1]
        have h1 : h^[n + 1] (f0 (h^[n + 1] a)) = h^[n] (h (f0 (h (h^[n] a)))) := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        rw [h1, hstep]
        exact ih a
    exact ⟨r, haux r x⟩
  have hEven_f0_f1 : ∀ x y, EvenR x (f1 y) ↔ EvenR x (f0 y) := by
    intro x y
    have hstep : h (f0 y) = f1 y := by dsimp [h]; rw [(hf0 y).1]
    constructor
    · intro h1
      exact hEven_trans x (f1 y) (f0 y) h1 (hEven_symm (f0 y) (f1 y) ⟨1, hstep⟩)
    · intro h1
      exact hEven_trans x (f0 y) (f1 y) h1 ⟨1, hstep⟩
  let Orb : Fin p → Fin p → Prop := fun x y => EvenR x y ∨ EvenR x (f0 y)
  have hOrb_refl : ∀ x, Orb x x := fun x => Or.inl (hEven_refl x)
  have hOrb_symm : ∀ x y, Orb x y → Orb y x := by
    intro x y hxy
    rcases hxy with he | ho
    · exact Or.inl (hEven_symm x y he)
    · right
      have h1 := hEven_conj x (f0 y) ho
      rw [(hf0 y).1] at h1
      exact h1
  have hOrb_trans : ∀ x y z, Orb x y → Orb y z → Orb x z := by
    intro x y z hxy hyz
    rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
    · exact Or.inl (hEven_trans x y z h1 h2)
    · exact Or.inr (hEven_trans x y (f0 z) h1 h2)
    · right
      have h2' := hEven_symm _ _ (hEven_conj y z h2)
      exact hEven_trans x (f0 y) (f0 z) h1 h2'
    · left
      have h2' := hEven_symm _ _ (hEven_conj y (f0 z) h2)
      rw [(hf0 z).1] at h2'
      exact hEven_trans x (f0 y) z h1 h2'
  have hOrb_f0 : ∀ x, Orb x (f0 x) := fun x => Or.inr (by rw [(hf0 x).1]; exact hEven_refl x)
  have hOrb_f1 : ∀ x, Orb x (f1 x) := fun x => Or.inr ((hEven_f0_f1 x (f1 x)).mp (by rw [(hf1 x).1]; exact hEven_refl x))
  let rep : Fin p → Fin p := fun x =>
    (Finset.univ.filter (Orb x)).min' ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOrb_refl x⟩⟩
  have hrep_eq : ∀ x y, Orb x y → rep x = rep y := by
    intro x y hxy
    have hset : Finset.univ.filter (Orb x) = Finset.univ.filter (Orb y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxz => hOrb_trans y x z (hOrb_symm x y hxy) hxz, fun hyz => hOrb_trans x y z hxy hyz⟩
    simp only [rep]
    congr 1
  have hrep_orb : ∀ x, Orb (rep x) x := fun x =>
    hOrb_symm x (rep x) (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  let X : Finset (Fin p) := Finset.univ.filter fun y => EvenR (rep y) y
  have hnot_both : ∀ x y, ¬ (EvenR x y ∧ EvenR x (f0 y)) := by
    rintro x y ⟨h1, h2⟩
    rcases hEven_trans y x (f0 y) (hEven_symm x y h1) h2 with ⟨r, hr⟩
    exact hno_odd r y hr
  refine ⟨X, fun y => ?_, fun y => ?_⟩
  · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrep_eq (f0 y) y (hOrb_symm y (f0 y) (hOrb_f0 y))]
    constructor
    · intro h1 h2; exact hnot_both (rep y) y ⟨h1, h2⟩
    · intro hnot
      rcases hrep_orb y with h1 | h2
      · exact h1
      · exact False.elim (hnot h2)
  · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrep_eq (f1 y) y (hOrb_symm y (f1 y) (hOrb_f1 y)), hEven_f0_f1]
    constructor
    · intro h1 h2; exact hnot_both (rep y) y ⟨h1, h2⟩
    · intro hnot
      rcases hrep_orb y with h1 | h2
      · exact h1
      · exact False.elim (hnot h2)

private lemma trans_card_eq_two_pow {p q : Nat} (hp : p = 2 * q) (f : Fin p → Fin p)
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) :
    ((Finset.powersetCard q (Finset.univ : Finset (Fin p))).filter
      (fun X => ∀ i, i ∈ X ↔ f i ∉ X)).card = 2 ^ q := by
  classical
  let S : Finset (Fin p) := Finset.univ.filter fun i => i < f i
  have hS_trans : ∀ i, i ∈ S ↔ f i ∉ S := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, (hf i).1, not_lt]
    constructor
    · exact le_of_lt
    · intro hle
      exact lt_of_le_of_ne hle (hf i).2.symm
  have hS_card : S.card = q := transversal_card hp f hf S hS_trans
  let U := (Finset.powersetCard q (Finset.univ : Finset (Fin p))).filter
    (fun X => ∀ i, i ∈ X ↔ f i ∉ X)
  let toB : { X : Finset (Fin p) // X ∈ U } → ({ i : Fin p // i ∈ S } → Bool) :=
    fun X i => decide (i.1 ∈ X.1)
  let ofB : ({ i : Fin p // i ∈ S } → Bool) → { X : Finset (Fin p) // X ∈ U } := fun b =>
    let X : Finset (Fin p) := Finset.univ.filter fun i =>
      if h : i ∈ S then b ⟨i, h⟩ = true
      else b ⟨f i, (hS_trans i).not.mp h |> of_not_not⟩ = false
    have hX_tr : ∀ i, i ∈ X ↔ f i ∉ X := by
      intro i
      by_cases hi : i ∈ S
      · have hfi : f i ∉ S := (hS_trans i).mp hi
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hi, hfi, ↓reduceDIte]
        have hsub : (⟨f (f i), (hS_trans (f i)).not.mp hfi |> of_not_not⟩ : { x : Fin p // x ∈ S }) =
            ⟨i, hi⟩ := Subtype.ext (hf i).1
        rw [hsub]
        cases b ⟨i, hi⟩ <;> simp
      · have hfi : f i ∈ S := (hS_trans i).not.mp hi |> of_not_not
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hi, hfi, ↓reduceDIte]
        cases b ⟨f i, hfi⟩ <;> simp
    have hX_card : X.card = q := transversal_card hp f hf X hX_tr
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX_card⟩, hX_tr⟩⟩
  have hleft : Function.LeftInverse ofB toB := by
    intro X
    apply Subtype.ext
    ext i
    have hXtr : ∀ y, y ∈ X.1 ↔ f y ∉ X.1 := (Finset.mem_filter.mp X.2).2
    by_cases hi : i ∈ S
    · simp [ofB, toB, hi]
    · simp only [ofB, toB, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte,
        decide_eq_false_iff_not]
      exact (hXtr i).symm
  have hright : Function.RightInverse ofB toB := by
    intro b
    funext i
    simp [toB, ofB, i.2]
  have heq : Fintype.card ↥U = Fintype.card (↥S → Bool) :=
    Fintype.card_congr ⟨toB, ofB, hleft, hright⟩
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hS_card] at heq
  exact heq

private lemma matchings_lower_bounds {p q k : Nat} (hq : 0 < q) (hp : p = 2 * q)
    (hm : matchingsG p q k) :
    Nat.choose p q ≤ k * 2 ^ q ∧ Nat.choose p q ≤ 2 + k * (2 ^ q - 2) := by
  classical
  rcases hm with ⟨f, hf, hcov⟩
  let U := Finset.powersetCard q (Finset.univ : Finset (Fin p))
  let T : Fin k → Finset (Finset (Fin p)) := fun j =>
    U.filter fun X => ∀ i, i ∈ X ↔ f j i ∉ X
  have hU_card : U.card = Nat.choose p q := by simp [U]
  have hT_card : ∀ j : Fin k, (T j).card = 2 ^ q := fun j =>
    trans_card_eq_two_pow hp (f j) (hf j)
  have hU_sub : U ⊆ Finset.univ.biUnion T := by
    intro X hX
    rcases hcov X (Finset.mem_powersetCard.mp hX).2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hX, hj⟩⟩
  have hbound1 : Nat.choose p q ≤ k * 2 ^ q := by
    have h1 := Finset.card_le_card hU_sub
    have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := T)
    have h3 : (∑ j : Fin k, (T j).card) = k * 2 ^ q := by simp [hT_card]
    omega
  refine ⟨hbound1, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hle : q ≤ (Finset.univ : Finset (Fin p)).card := by rw [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_subset_card_eq hle with ⟨X, _, hX⟩
    rcases hcov X hX with ⟨j, _⟩
    exact Fin.elim0 j
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let j0 : Fin k := ⟨0, hkpos⟩
    have hinter_ge2 : ∀ j : Fin k, 2 ≤ (T j0 ∩ T j).card := by
      intro j
      rcases two_involution_bicoloring (f j0) (f j) (hf j0) (hf j) with ⟨X, hX0, hXj⟩
      let Y := Finset.univ \ X
      have hY0 : ∀ i, i ∈ Y ↔ f j0 i ∉ Y := fun i => by
        simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        exact (hX0 i).not.trans not_not
      have hYj : ∀ i, i ∈ Y ↔ f j i ∉ Y := fun i => by
        simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        exact (hXj i).not.trans not_not
      have hX_mem : X ∈ T j0 ∩ T j := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          transversal_card hp (f j0) (hf j0) X hX0⟩, hX0⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          transversal_card hp (f j) (hf j) X hXj⟩, hXj⟩⟩
      have hY_mem : Y ∈ T j0 ∩ T j := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          transversal_card hp (f j0) (hf j0) Y hY0⟩, hY0⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          transversal_card hp (f j) (hf j) Y hYj⟩, hYj⟩⟩
      have hXY_ne : X ≠ Y := by
        intro heq
        have h0in : (⟨0, by omega⟩ : Fin p) ∈ X ↔ (⟨0, by omega⟩ : Fin p) ∈ Y := by rw [heq]
        simp [Y] at h0in
      have hsub : ({X, Y} : Finset (Finset (Fin p))) ⊆ T j0 ∩ T j := by
        intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hXY_ne] at hc
      exact hc
    have hU_sub2 : U ⊆ T j0 ∪ (Finset.univ.erase j0).biUnion (fun j => T j \ T j0) := by
      intro X hX
      rcases hcov X (Finset.mem_powersetCard.mp hX).2 with ⟨j, hj⟩
      by_cases hX0 : X ∈ T j0
      · exact Finset.mem_union_left _ hX0
      · refine Finset.mem_union_right _ ?_
        have hne : j ≠ j0 := fun h => hX0 (h ▸ Finset.mem_filter.mpr ⟨hX, hj⟩)
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hX, hj⟩, hX0⟩⟩
    have h1 := Finset.card_le_card hU_sub2
    have h2 := Finset.card_union_le (T j0) ((Finset.univ.erase j0).biUnion (fun j => T j \ T j0))
    have h3 := Finset.card_biUnion_le (s := Finset.univ.erase j0) (t := fun j => T j \ T j0)
    have h4 : (∑ j ∈ Finset.univ.erase j0, (T j \ T j0).card) ≤ (k - 1) * (2 ^ q - 2) := by
      have hle_each : ∀ j ∈ Finset.univ.erase j0, (T j \ T j0).card ≤ 2 ^ q - 2 := by
        intro j _
        have hsdiff : (T j \ T j0).card = (T j).card - (T j0 ∩ T j).card := by
          rw [Finset.card_sdiff, Finset.inter_comm]
        have hge2 := hinter_ge2 j
        rw [hsdiff, hT_card j]
        omega
      have hsum := Finset.sum_le_sum hle_each
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin] at hsum
      exact hsum
    have h2q_ge2 : 2 ≤ 2 ^ q := by
      have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
      simpa using this
    have hmul_eq : 2 ^ q + (k - 1) * (2 ^ q - 2) = 2 + k * (2 ^ q - 2) := by
      have hkm : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hkm]
      have : ((k - 1) + 1) * (2 ^ q - 2) = (k - 1) * (2 ^ q - 2) + (2 ^ q - 2) := by ring
      omega
    rw [hU_card] at h1
    rw [hT_card j0] at h2
    omega

private lemma bernoulli_two_pow (K : Nat) (hK : 2 ≤ K) : 2 * (K - 1) ^ K < K ^ K := by
  set a := K - 1
  have ha : 1 ≤ a := by omega
  have hKa : K = a + 1 := by omega
  rw [hKa]
  have hind : ∀ m : Nat, 1 ≤ m → a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1
        have h1 : (a + 1) ^ (m + 1) = (a + 1) * (a + 1) ^ m := by ring
        have h2 : (a + 1) * (a ^ m + m * a ^ (m - 1)) ≤ (a + 1) * (a + 1) ^ m :=
          Nat.mul_le_mul_left _ hih
        have h3 : a * a ^ (m - 1) = a ^ m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have h4 : (a + 1) * (a ^ m + m * a ^ (m - 1)) =
            a ^ (m + 1) + (m + 1) * a ^ m + m * a ^ (m - 1) := by
          have : a * (m * a ^ (m - 1)) = m * (a * a ^ (m - 1)) := by ring
          rw [mul_add, add_mul, add_mul, one_mul, one_mul, this, h3]
          ring
        simp only [Nat.add_sub_cancel]
        omega
  have hmain := hind (a + 1) (by omega)
  have hpow : a * a ^ a = a ^ (a + 1) := by rw [pow_succ']
  have hpos : 0 < a ^ a := Nat.pos_of_ne_zero (by positivity)
  have h4 : a ^ (a + 1) + (a + 1) * a ^ a = 2 * a ^ (a + 1) + a ^ a := by
    have : (a + 1) * a ^ a = a * a ^ a + a ^ a := by ring
    rw [this, hpow]
    ring
  simp only [Nat.add_sub_cancel] at hmain
  omega

private lemma greedy_matchings {p q : Nat} (hq : 0 < q) (hp : p = 2 * q) :
    matchingsG p q ((2 * q + 1) * ((Nat.choose p q + 2 ^ q - 1) / 2 ^ q)) := by
  classical
  let U : Finset (Finset (Fin p)) := Finset.powersetCard q Finset.univ
  let M_all : Finset (Fin p → Fin p) := Finset.univ.filter fun f => ∀ i, f (f i) = i ∧ f i ≠ i
  have hM_ne : M_all.Nonempty := by
    rcases exists_any_matching hq hp with ⟨f0, hf0⟩
    exact ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩⟩
  have hM_pos : 0 < M_all.card := Finset.card_pos.mpr hM_ne
  have hU_card : U.card = Nat.choose p q := by simp [U]
  have hU_pos : 0 < U.card := by
    have hle : q ≤ (Finset.univ : Finset (Fin p)).card := by rw [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_subset_card_eq hle with ⟨X, _, hX⟩
    exact Finset.card_pos.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX⟩⟩
  let deg : Finset (Fin p) → Nat := fun X =>
    (M_all.filter fun f => ∀ i, i ∈ X ↔ f i ∉ X).card
  have hdeg_const : ∀ X ∈ U, ∀ Y ∈ U, deg X = deg Y := by
    intro X hX Y hY
    have hXc : X.card = q := (Finset.mem_powersetCard.mp hX).2
    have hYc : Y.card = q := (Finset.mem_powersetCard.mp hY).2
    have hXcc : (Finset.univ \ X).card = q := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    have hYcc : (Finset.univ \ Y).card = q := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    let e1 : ↥X ≃ ↥Y :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hXc, hYc])
    let e2 : ↥(Finset.univ \ X) ≃ ↥(Finset.univ \ Y) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hXcc, hYcc])
    let σFun : Fin p → Fin p := fun x =>
      if h : x ∈ X then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
    let σInv : Fin p → Fin p := fun y =>
      if h : y ∈ Y then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
    have hσ_mem : ∀ x, σFun x ∈ Y ↔ x ∈ X := by
      intro x
      by_cases hx : x ∈ X
      · simp [σFun, hx, (e1 ⟨x, hx⟩).2]
      · simp [σFun, hx, (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2]
    have hσ_left : Function.LeftInverse σInv σFun := by
      intro x
      by_cases hx : x ∈ X
      · have hy : σFun x ∈ Y := (hσ_mem x).mpr hx
        simp only [σInv, hy, ↓reduceDIte]
        have : (⟨σFun x, hy⟩ : { y : Fin p // y ∈ Y }) = e1 ⟨x, hx⟩ := by
          apply Subtype.ext; simp [σFun, hx]
        rw [this, Equiv.symm_apply_apply]
      · have hy : σFun x ∉ Y := fun h => hx ((hσ_mem x).mp h)
        simp only [σInv, hy, ↓reduceDIte]
        have : (⟨σFun x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ :
            { y : Fin p // y ∈ Finset.univ \ Y }) =
            e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ := by
          apply Subtype.ext; simp [σFun, hx]
        rw [this, Equiv.symm_apply_apply]
    have hσ_right : Function.RightInverse σInv σFun := by
      intro y
      by_cases hy : y ∈ Y
      · have hx : σInv y ∈ X := by simp only [σInv, hy, ↓reduceDIte]; exact (e1.symm ⟨y, hy⟩).2
        simp only [σFun, hx, ↓reduceDIte]
        have : (⟨σInv y, hx⟩ : { x : Fin p // x ∈ X }) = e1.symm ⟨y, hy⟩ := by
          apply Subtype.ext; simp [σInv, hy]
        rw [this, Equiv.apply_symm_apply]
      · have hx : σInv y ∉ X := by
          simp only [σInv, hy, ↓reduceDIte]
          exact (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
        simp only [σFun, hx, ↓reduceDIte]
        have : (⟨σInv y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ :
            { x : Fin p // x ∈ Finset.univ \ X }) =
            e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ := by
          apply Subtype.ext; simp [σInv, hy]
        rw [this, Equiv.apply_symm_apply]
    let conj : (Fin p → Fin p) → (Fin p → Fin p) := fun f y => σFun (f (σInv y))
    let conjInv : (Fin p → Fin p) → (Fin p → Fin p) := fun g x => σInv (g (σFun x))
    refine Finset.card_bij (fun f _ => conj f) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfM, hfX⟩
      have hfi : ∀ i, f (f i) = i ∧ f i ≠ i := (Finset.mem_filter.mp hfM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ⟨?_, ?_⟩⟩, fun y => ?_⟩
      · dsimp [conj]; rw [hσ_left, (hfi _).1, hσ_right]
      · intro heq
        have := congrArg σInv heq
        dsimp [conj] at this
        rw [hσ_left] at this
        exact (hfi (σInv y)).2 this
      · dsimp [conj]
        rw [hσ_mem, ← hfX (σInv y), ← hσ_mem, hσ_right]
    · intro f1 _ f2 _ heq
      funext x
      have := congrArg σInv (congrFun heq (σFun x))
      dsimp [conj] at this
      rw [hσ_left, hσ_left, hσ_left] at this
      exact this
    · intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgM, hgY⟩
      have hgi : ∀ i, g (g i) = i ∧ g i ≠ i := (Finset.mem_filter.mp hgM).2
      refine ⟨conjInv g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ⟨?_, ?_⟩⟩,
        fun x => ?_⟩, ?_⟩
      · dsimp [conjInv]; rw [hσ_right, (hgi _).1, hσ_left]
      · intro heq
        have := congrArg σFun heq
        dsimp [conjInv] at this
        rw [hσ_right] at this
        exact (hgi (σFun x)).2 this
      · dsimp [conjInv]
        rw [← hσ_mem x, ← hσ_mem (σInv (g (σFun x))), hσ_right]
        exact hgY (σFun x)
      · funext y
        dsimp [conj, conjInv]
        rw [hσ_right, hσ_right]
  rcases Finset.card_pos.mp hU_pos with ⟨X0, hX0⟩
  set d0 := deg X0
  have hdouble : U.card * d0 = M_all.card * 2 ^ q := by
    have h1 : (∑ X ∈ U, deg X) = U.card * d0 := by
      rw [Finset.sum_congr rfl fun X hX => hdeg_const X hX X0 hX0]
      simp [d0]
    have h2 : (∑ X ∈ U, deg X) =
        ∑ f ∈ M_all, (U.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    have h3 : (∑ f ∈ M_all, (U.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card) = M_all.card * 2 ^ q := by
      have heach : ∀ f ∈ M_all, (U.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card = 2 ^ q :=
        fun f hf => trans_card_eq_two_pow hp f (Finset.mem_filter.mp hf).2
      rw [Finset.sum_congr rfl heach]
      simp
    omega
  have hstep : ∀ R : Finset (Finset (Fin p)), R ⊆ U →
      ∃ f ∈ M_all, U.card * (R.filter fun X => ¬ ∀ i, i ∈ X ↔ f i ∉ X).card ≤
        (U.card - 2 ^ q) * R.card := by
    intro R hRU
    have hsum_R : (∑ f ∈ M_all, (R.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card) = R.card * d0 := by
      have h1 : (∑ f ∈ M_all, (R.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card) =
          ∑ X ∈ R, deg X := by
        simp only [deg, Finset.card_filter]
        exact Finset.sum_comm
      rw [h1, Finset.sum_congr rfl fun X hX => hdeg_const X (hRU hX) X0 hX0]
      simp [d0]
    have hex_f : ∃ f ∈ M_all, R.card * d0 ≤ M_all.card * (R.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card := by
      by_contra hno
      push Not at hno
      have hlt : ∑ f ∈ M_all, M_all.card * (R.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card <
          ∑ _f ∈ M_all, R.card * d0 :=
        Finset.sum_lt_sum_of_nonempty hM_ne hno
      rw [← Finset.mul_sum, hsum_R, Finset.sum_const, smul_eq_mul] at hlt
      omega
    rcases hex_f with ⟨f, hfM, hge⟩
    refine ⟨f, hfM, ?_⟩
    set cov := (R.filter fun X => ∀ i, i ∈ X ↔ f i ∉ X).card
    set rem := (R.filter fun X => ¬ ∀ i, i ∈ X ↔ f i ∉ X).card
    have hcr : cov + rem = R.card :=
      filter_card_add_not R (fun X => ∀ i, i ∈ X ↔ f i ∉ X)
    have hmul : M_all.card * (R.card * 2 ^ q) ≤ M_all.card * (U.card * cov) := by
      have h1 : U.card * (R.card * d0) ≤ U.card * (M_all.card * cov) := Nat.mul_le_mul_left _ hge
      have h2 : U.card * (R.card * d0) = R.card * (U.card * d0) := by ring
      rw [h2, hdouble] at h1
      have h3 : R.card * (M_all.card * 2 ^ q) = M_all.card * (R.card * 2 ^ q) := by ring
      have h4 : U.card * (M_all.card * cov) = M_all.card * (U.card * cov) := by ring
      omega
    have hcov_ge : R.card * 2 ^ q ≤ U.card * cov := Nat.le_of_mul_le_mul_left hmul hM_pos
    by_cases h2q_le : 2 ^ q ≤ U.card
    · have hsub : (U.card - 2 ^ q) * R.card + 2 ^ q * R.card = U.card * R.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2q_le]
      have htot : U.card * cov + U.card * rem = U.card * R.card := by
        rw [← Nat.mul_add, hcr]
      have hcm : R.card * 2 ^ q = 2 ^ q * R.card := mul_comm _ _
      omega
    · have hge_cov : R.card ≤ cov := by
        have : U.card * R.card ≤ U.card * cov := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hU_pos
      have hrem0 : rem = 0 := by omega
      rw [hrem0, mul_zero]
      exact Nat.zero_le _
  set N := Nat.choose p q
  set M2 := 2 ^ q
  set K := (N + M2 - 1) / M2
  have hM2_pos : 0 < M2 := Nat.pos_of_ne_zero (by positivity)
  have hKM2 : N ≤ K * M2 := by
    have h1 : M2 * K + (N + M2 - 1) % M2 = N + M2 - 1 := Nat.div_add_mod _ _
    have h2 : (N + M2 - 1) % M2 < M2 := Nat.mod_lt _ hM2_pos
    have hcm : K * M2 = M2 * K := mul_comm _ _
    omega
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hK0, zero_mul] at hKM2
    omega
  have hstep_K : ∀ R : Finset (Finset (Fin p)), R ⊆ U →
      ∃ f ∈ M_all, K * (R.filter fun X => ¬ ∀ i, i ∈ X ↔ f i ∉ X).card ≤ (K - 1) * R.card := by
    intro R hRU
    rcases hstep R hRU with ⟨f, hfM, hle⟩
    refine ⟨f, hfM, ?_⟩
    set rem := (R.filter fun X => ¬ ∀ i, i ∈ X ↔ f i ∉ X).card
    rw [hU_card] at hle
    by_cases hM2_le : M2 ≤ N
    · have hKN : K * (N - M2) ≤ (K - 1) * N := by
        have h1 : K * (N - M2) + K * M2 = K * N := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hM2_le]
        have h2 : (K - 1) * N + N = K * N := by
          have : (K - 1) + 1 = K := by omega
          calc (K - 1) * N + N = ((K - 1) + 1) * N := by ring
            _ = K * N := by rw [this]
        omega
      have hmul : N * (K * rem) ≤ N * ((K - 1) * R.card) := by
        calc N * (K * rem) = K * (N * rem) := by ring
          _ ≤ K * ((N - M2) * R.card) := Nat.mul_le_mul_left K hle
          _ = (K * (N - M2)) * R.card := by ring
          _ ≤ ((K - 1) * N) * R.card := Nat.mul_le_mul_right R.card hKN
          _ = N * ((K - 1) * R.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · have hsub0 : N - M2 = 0 := by omega
      rw [hsub0, zero_mul] at hle
      have hrem0 : rem = 0 := by
        have : N * rem = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with hN0 | hr0
        · omega
        · exact hr0
      rw [hrem0, mul_zero]
      exact Nat.zero_le _
  have hiter : ∀ (steps : Nat),
      ∃ (fs : Fin steps → Fin p → Fin p),
        (∀ j, fs j ∈ M_all) ∧
        K ^ steps * (U.filter fun X => ∀ j : Fin steps, ¬ ∀ i, i ∈ X ↔ fs j i ∉ X).card ≤
          (K - 1) ^ steps * U.card := by
    intro steps
    induction steps with
    | zero =>
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      simp
    | succ steps ih =>
      rcases ih with ⟨fs, hfsM, hbound⟩
      let R := U.filter fun X => ∀ j : Fin steps, ¬ ∀ i, i ∈ X ↔ fs j i ∉ X
      rcases hstep_K R (Finset.filter_subset _ _) with ⟨fNew, hfNewM, hNew⟩
      let fs' : Fin (steps + 1) → Fin p → Fin p := fun j =>
        if h : j.val < steps then fs ⟨j.val, h⟩ else fNew
      have hR'_eq : (U.filter fun X => ∀ j : Fin (steps + 1), ¬ ∀ i, i ∈ X ↔ fs' j i ∉ X) =
          (R.filter fun X => ¬ ∀ i, i ∈ X ↔ fNew i ∉ X) := by
        ext X
        simp only [R, Finset.mem_filter]
        constructor
        · rintro ⟨hXU, hall⟩
          refine ⟨⟨hXU, fun j => ?_⟩, ?_⟩
          · have h1 := hall ⟨j.val, by omega⟩
            simpa [fs', j.isLt] using h1
          · have h1 := hall ⟨steps, by omega⟩
            simpa [fs'] using h1
        · rintro ⟨⟨hXU, hold⟩, hnew⟩
          refine ⟨hXU, fun j => ?_⟩
          by_cases hj : j.val < steps
          · simpa [fs', hj] using hold ⟨j.val, hj⟩
          · simpa [fs', hj] using hnew
      refine ⟨fs', fun j => ?_, ?_⟩
      · by_cases hj : j.val < steps
        · simp only [fs', hj, ↓reduceDIte]; exact hfsM ⟨j.val, hj⟩
        · simp only [fs', hj, ↓reduceDIte]; exact hfNewM
      · rw [hR'_eq]
        set rem' := (R.filter fun X => ¬ ∀ i, i ∈ X ↔ fNew i ∉ X).card
        calc K ^ (steps + 1) * rem' = K ^ steps * (K * rem') := by rw [pow_succ]; ring
          _ ≤ K ^ steps * ((K - 1) * R.card) := Nat.mul_le_mul_left _ hNew
          _ = (K - 1) * (K ^ steps * R.card) := by ring
          _ ≤ (K - 1) * ((K - 1) ^ steps * U.card) := Nat.mul_le_mul_left _ hbound
          _ = (K - 1) ^ (steps + 1) * U.card := by rw [pow_succ]; ring
  let T := (2 * q + 1) * K
  rcases hiter T with ⟨fs, hfsM, hTbound⟩
  have hrem_zero : (U.filter fun X => ∀ j : Fin T, ¬ ∀ i, i ∈ X ↔ fs j i ∉ X).card = 0 := by
    by_contra hne0
    have hge1 : 1 ≤ (U.filter fun X => ∀ j : Fin T, ¬ ∀ i, i ∈ X ↔ fs j i ∉ X).card := by omega
    have hKT_le : K ^ T ≤ (K - 1) ^ T * U.card :=
      le_trans (by simpa using Nat.mul_le_mul_left (K ^ T) hge1) hTbound
    have hU_lt : U.card < 2 ^ (2 * q + 1) := by
      have hsub : U ⊆ (Finset.univ : Finset (Fin p)).powerset := fun X hX =>
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hX).1
      have hc := Finset.card_le_card hsub
      have h2p : 2 ^ p = 2 ^ (2 * q) := by rw [hp]
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin, h2p] at hc
      have hpow : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; ring
      have hpos2 : 0 < 2 ^ (2 * q) := Nat.pos_of_ne_zero (by positivity)
      omega
    by_cases hK1 : K = 1
    · have hTpos : 0 < T := by dsimp [T]; rw [hK1]; omega
      rw [hK1] at hKT_le
      simp only [one_pow, Nat.sub_self, zero_pow (Nat.ne_of_gt hTpos), zero_mul] at hKT_le
      omega
    · have hK2 : 2 ≤ K := by omega
      have hbern := bernoulli_two_pow K hK2
      have hpow_strict : (2 * (K - 1) ^ K) ^ (2 * q + 1) < (K ^ K) ^ (2 * q + 1) :=
        Nat.pow_lt_pow_left hbern (by omega)
      rw [mul_pow, ← pow_mul, ← pow_mul] at hpow_strict
      have hmul_comm : K * (2 * q + 1) = T := by dsimp [T]; ring
      rw [hmul_comm] at hpow_strict
      have h1 : (K - 1) ^ T * U.card ≤ (K - 1) ^ T * 2 ^ (2 * q + 1) :=
        Nat.mul_le_mul_left _ (le_of_lt hU_lt)
      have h2 : (K - 1) ^ T * 2 ^ (2 * q + 1) = 2 ^ (2 * q + 1) * (K - 1) ^ T := mul_comm _ _
      omega
  refine ⟨fs, fun j => (Finset.mem_filter.mp (hfsM j)).2, fun X hX => ?_⟩
  by_contra hno
  have hno' : ∀ j : Fin T, ¬ ∀ i, i ∈ X ↔ fs j i ∉ X := fun j hj => hno ⟨j, hj⟩
  have hmem : X ∈ U.filter fun Y => ∀ j : Fin T, ¬ ∀ i, i ∈ Y ↔ fs j i ∉ Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX⟩, hno'⟩
  have hpos := Finset.card_pos.mpr ⟨X, hmem⟩
  omega

private theorem main_proof :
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
p=2*q →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
let suites := fun (m d : Nat) =>
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat),
    (∀ j, eligible (G j) (s j) (w j) (fun _ => 1)) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ e ∈ G j,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, safeOn (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         eligible H z c (fun _ => 1) → safeOn H z c A F r)
let matchings := fun (k : Nat) =>
  ∃ f : Fin k → Fin p → Fin p,
    (∀ j i, f j (f j i)=i ∧ f j i ≠ i) ∧
    ∀ X : Finset (Fin p), X.card=q → ∃ j, ∀ i, i ∈ X ↔ f j i ∉ X
(∀ m, suites m 0 ↔ matchings m) ∧
(∀ m d, suites m d → matchings (m*2^d)) ∧
(∀ k, matchings k → Nat.choose p q ≤ k*2^q ∧ Nat.choose p q ≤ 2+k*(2^q-2)) ∧
suites ((2*q+1)*((Nat.choose p q + 2^q-1)/2^q)) 0 := by
  dsimp only
  intro p q hq hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    constructor
    · intro hs
      have h1 : matchingsG p q m := by simpa only [pow_zero, mul_one] using suites_to_matchings hq hp hs
      exact h1
    · exact matchings_to_suites hp
  · intro m d hs
    exact suites_to_matchings hq hp hs
  · intro k hm
    exact matchings_lower_bounds hq hp hm
  · exact matchings_to_suites hp (greedy_matchings hq hp)

end PEqualNP.Outside.L_lib_1653_aux

theorem PEqualNP.Outside.L_lib_1653 :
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
p=2*q →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
let suites := fun (m d : Nat) =>
  ∃ (n : Fin m → Nat) (G : (j : Fin m) → Finset (Fin (n j) × Fin (n j)))
    (s : (j : Fin m) → Fin p → Fin (n j)) (w : (j : Fin m) → Fin (n j) → Nat),
    (∀ j, eligible (G j) (s j) (w j) (fun _ => 1)) ∧
    (∀ j, ∃ D S : Finset (Fin (n j)), D.card ≤ d ∧ ∀ e ∈ G j,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r : Nat,
      ((∀ j, safeOn (G j) (s j) (w j) A F r) ↔
       ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
         eligible H z c (fun _ => 1) → safeOn H z c A F r)
let matchings := fun (k : Nat) =>
  ∃ f : Fin k → Fin p → Fin p,
    (∀ j i, f j (f j i)=i ∧ f j i ≠ i) ∧
    ∀ X : Finset (Fin p), X.card=q → ∃ j, ∀ i, i ∈ X ↔ f j i ∉ X
(∀ m, suites m 0 ↔ matchings m) ∧
(∀ m d, suites m d → matchings (m*2^d)) ∧
(∀ k, matchings k → Nat.choose p q ≤ k*2^q ∧ Nat.choose p q ≤ 2+k*(2^q-2)) ∧
suites ((2*q+1)*((Nat.choose p q + 2^q-1)/2^q)) 0 := by
  exact PEqualNP.Outside.L_lib_1653_aux.main_proof
