import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1632

open Finset

def Fits {p t : ℕ} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : ℕ) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), (∀ e ∈ F, e.1 ∈ I ∨ e.2 ∈ I) ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum (fun _ => (1 : ℕ)) + L.sum (fun _ => (1 : ℕ)) + I.card ≤ (p - X.card) + b

def Far {p t : ℕ} (q : ℕ) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (u : ℕ) : Prop :=
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) (b : Nat),
    ((∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = 1) ∧
    (∃ (C : Finset (Fin n)) (I : Finset (Fin t)),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ e ∈ F, e.1 ∈ I ∨ e.2 ∈ I) ∧
      (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b) ∧
    ¬ ((∃ C : Finset (Fin n),
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b + u - 1) ∨
       (∃ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum w + q ≤ b + u - 1))

theorem sdiff_card_comm {p : ℕ} [iE : DecidableEq (Fin p)] (T Q : Finset (Fin p))
    (h : T.card = Q.card) : (T \ Q).card = (Q \ T).card := by
  have h1 := card_sdiff_add_card_inter T Q
  have h2 := card_sdiff_add_card_inter Q T
  rw [inter_comm] at h2
  omega

theorem norm_one {p : ℕ} [iE : DecidableEq (Fin p)] (q : ℕ) (hqp : q ≤ p)
    (X : Finset (Fin p)) :
    ∃ T : Finset (Fin p), T.card = q ∧ ∀ Q : Finset (Fin p), Q.card = q →
      max (T \ Q).card (Q \ T).card ≤ max (X \ Q).card (Q \ X).card := by
  rcases le_total q X.card with h | h
  · obtain ⟨T, hTX, hT⟩ := exists_subset_card_eq h
    refine ⟨T, hT, fun Q hQ => ?_⟩
    have h1 := sdiff_card_comm T Q (by omega)
    have h2 : (T \ Q).card ≤ (X \ Q).card :=
      card_le_card (sdiff_subset_sdiff hTX (Subset.refl Q))
    omega
  · obtain ⟨T, hXT, -, hT⟩ := exists_subsuperset_card_eq (subset_univ X) h
      (by rw [card_univ, Fintype.card_fin]; exact hqp)
    refine ⟨T, hT, fun Q hQ => ?_⟩
    have h1 := sdiff_card_comm T Q (by omega)
    have h2 : (Q \ T).card ≤ (Q \ X).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl Q) hXT)
    omega

theorem norm {p m : ℕ} [iE : DecidableEq (Fin p)] (q : ℕ) (hqp : q ≤ p)
    (S : Fin m → Finset (Fin p)) :
    ∃ T : Fin m → Finset (Fin p), (∀ j, (T j).card = q) ∧
      ∀ j (Q : Finset (Fin p)), Q.card = q →
        max (T j \ Q).card (Q \ T j).card ≤ max (S j \ Q).card (Q \ S j).card := by
  choose T hT1 hT2 using fun j => norm_one q hqp (S j)
  exact ⟨T, hT1, hT2⟩

theorem bal_lower {p m : ℕ} [iE : DecidableEq (Fin p)] (q u L : ℕ)
    [iLt : ∀ {m : ℕ} (S : Fin m → Finset (Fin p)) (Q : Finset (Fin p)) (j : Fin m),
      Decidable (max (S j \ Q).card (Q \ S j).card < u)] (hp : p = 2 * q)
    (hq : q + 1 = 2 * u) (S : Fin m → Finset (Fin p))
    (hcov : ∀ Q : Finset (Fin p), Q.card = q →
      L ≤ (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)).card) :
    2 * L ≤ m := by
  obtain ⟨Q, -, hQ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p))) (n := q)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hQc : (Qᶜ).card = q := by rw [card_compl, Fintype.card_fin]; omega
  have h1 := hcov Q hQ
  have h2 := hcov Qᶜ hQc
  have hdisj : Disjoint (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u))
      (Finset.univ.filter (fun j => max (S j \ Qᶜ).card (Qᶜ \ S j).card < u)) := by
    rw [disjoint_left]
    intro j hj1 hj2
    simp only [mem_filter, mem_univ, true_and] at hj1 hj2
    have a1 := card_sdiff_add_card_inter Q (S j)
    have a2 : (Q ∩ S j).card ≤ (S j \ Qᶜ).card := by
      apply card_le_card
      intro x hx
      simp only [mem_inter] at hx
      simp only [mem_sdiff, mem_compl, not_not]
      exact ⟨hx.2, hx.1⟩
    omega
  have h3 := card_union_of_disjoint hdisj
  have h4 := card_le_univ ((Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)) ∪
      (Finset.univ.filter (fun j => max (S j \ Qᶜ).card (Qᶜ \ S j).card < u)))
  rw [Fintype.card_fin] at h4
  omega

theorem bal_upper {p : ℕ} [iE : DecidableEq (Fin p)] (q u L : ℕ)
    [iLt : ∀ {m : ℕ} (S : Fin m → Finset (Fin p)) (Q : Finset (Fin p)) (j : Fin m),
      Decidable (max (S j \ Q).card (Q \ S j).card < u)] (hp : p = 2 * q)
    (hq : q + 1 = 2 * u) :
    ∃ S : Fin (2 * L) → Finset (Fin p), (∀ j, (S j).card = q) ∧
      ∀ Q : Finset (Fin p), Q.card = q →
        L ≤ (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)).card := by
  obtain ⟨Q0, -, hQ0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin p))) (n := q)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hQc : (Q0ᶜ).card = q := by rw [card_compl, Fintype.card_fin]; omega
  refine ⟨fun j => if j.val < L then Q0 else Q0ᶜ, fun j => ?_, fun Q hQ => ?_⟩
  · by_cases h : j.val < L
    · simp only [ite_eq_left h]; exact hQ0
    · simp only [ite_eq_right h]; exact hQc
  · beta_reduce
    have a1 := card_sdiff_add_card_inter Q Q0
    have a2 : (Q \ Q0ᶜ).card = (Q ∩ Q0).card := by
      congr 1
      ext x
      simp only [mem_sdiff, mem_compl, not_not, mem_inter]
    have c1 := sdiff_card_comm Q0 Q (by omega)
    have c2 := sdiff_card_comm Q0ᶜ Q (by omega)
    have hL : (univ : Finset (Fin L)).card = L := by rw [card_univ, Fintype.card_fin]
    rcases Nat.lt_or_ge (Q \ Q0).card u with h | h
    · refine hL.symm.le.trans (card_le_card_of_injOn
        (fun i => (⟨i.val, by omega⟩ : Fin (2 * L))) (fun i _ => ?_) (fun a _ b _ hab => ?_))
      · have hi : i.val < L := i.isLt
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ite_eq_left hi]
        omega
      · simp only [Fin.mk.injEq] at hab
        exact Fin.ext hab
    · refine hL.symm.le.trans (card_le_card_of_injOn
        (fun i => (⟨L + i.val, by omega⟩ : Fin (2 * L))) (fun i _ => ?_) (fun a _ b _ hab => ?_))
      · have hi : ¬ (L + i.val < L) := by omega
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ite_eq_right hi]
        omega
      · simp only [Fin.mk.injEq] at hab
        exact Fin.ext (by omega)

theorem deficit {p t : ℕ} [iE : DecidableEq (Fin p)] (q u : ℕ) (hu : 0 < u)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (huniv : ∀ b : ℕ, Fits A F Finset.univ b → q ≤ b) (hfar : Far q A F u) :
    ∃ Q : Finset (Fin p), Q.card = q ∧ ∀ X : Finset (Fin p),
      max (X \ Q).card (Q \ X).card < u → ∃ b, b < min q X.card ∧ Fits A F X b := by
  obtain ⟨n, G, s, w, b, ⟨hG, hs, hw⟩, ⟨C, I, hGC, hFI, hAC, hb⟩, hni⟩ := hfar
  have hni1 : ∀ C' : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C' ∨ e.2 ∈ C') → (∀ i, s i ∈ C') →
      b + u ≤ C'.sum w := by
    intro C' h1 h2
    by_contra hc
    exact hni (Or.inl ⟨C', h1, h2, by omega⟩)
  have hni2 : ∀ C' : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C' ∨ e.2 ∈ C') →
      b + u ≤ C'.sum w + q := by
    intro C' h1
    by_contra hc
    exact hni (Or.inr ⟨C', h1, by omega⟩)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin p), ∀ i, i ∈ P ↔ s i ∈ C :=
    ⟨Finset.univ.filter (fun i => s i ∈ C), fun i => by simp only [mem_filter, mem_univ, true_and]⟩
  have hPc := card_add_card_compl P
  rw [Fintype.card_fin] at hPc
  have f1 : I.card + u ≤ q := by
    have := hni2 C hGC
    omega
  have f2 : P.card + I.card + u ≤ p := by
    have h := hni1 (C ∪ (Pᶜ).image s)
      (fun e he => by
        rcases hGC e he with h | h
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr (mem_union_left _ h))
      (fun i => by
        by_cases hi : i ∈ P
        · exact mem_union_left _ ((hP i).1 hi)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_compl.2 hi)))
    have h2 : (C ∪ (Pᶜ).image s).sum w ≤ C.sum w + ((Pᶜ).image s).sum w := by
      have h0 := sum_union_inter (s₁ := C) (s₂ := (Pᶜ).image s) (f := w)
      exact le_of_le_of_eq (Nat.le_add_right _ _) h0
    have h3 : ((Pᶜ).image s).sum w = (Pᶜ).card := by
      rw [sum_image (fun x _ y _ hxy => hs hxy)]
      simp only [hw, sum_const, smul_eq_mul, mul_one]
    omega
  have hcov : ∀ e ∈ A, e.1 ∈ P ∨ e.2 ∈ I := by
    intro e he
    rcases hAC e he with h | h
    · exact Or.inl ((hP _).2 h)
    · exact Or.inr h
  have f3 : q ≤ P.card + I.card := by
    apply huniv
    refine ⟨P, ∅, I, hFI, fun i hi => absurd (mem_univ i) hi, hcov, ?_⟩
    simp only [sum_const, smul_eq_mul, mul_one, card_empty]
    omega
  obtain ⟨Q1, hQ1P, hQ1⟩ := exists_subset_card_eq (s := P) (n := q - I.card - u) (by omega)
  obtain ⟨Q2, hQ2P, hQ2⟩ := exists_subset_card_eq (s := Pᶜ) (n := I.card + u) (by omega)
  have hQ2P' : ∀ x, x ∈ Q2 → x ∉ P := fun x hx => mem_compl.1 (hQ2P hx)
  have hdisj : Disjoint Q1 Q2 := by
    rw [disjoint_left]
    intro x h1 h2
    exact hQ2P' x h2 (hQ1P h1)
  refine ⟨Q1 ∪ Q2, by rw [card_union_of_disjoint hdisj]; omega, fun X hX => ?_⟩
  have g1 : (P ∩ X).card ≤ Q1.card + (X \ (Q1 ∪ Q2)).card := by
    have hsub : P ∩ X ⊆ Q1 ∪ (X \ (Q1 ∪ Q2)) := by
      intro x hx
      rw [mem_inter] at hx
      by_cases h1 : x ∈ Q1
      · exact mem_union_left _ h1
      · apply mem_union_right
        rw [mem_sdiff, mem_union]
        refine ⟨hx.2, ?_⟩
        rintro (h | h)
        · exact h1 h
        · exact hQ2P' x h hx.1
    exact (card_le_card hsub).trans (card_union_le _ _)
  have g2 : Q2.card ≤ (X \ P).card + ((Q1 ∪ Q2) \ X).card := by
    have hsub : Q2 ⊆ (X \ P) ∪ ((Q1 ∪ Q2) \ X) := by
      intro x hx
      by_cases h1 : x ∈ X
      · exact mem_union_left _ (mem_sdiff.2 ⟨h1, hQ2P' x hx⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_union_right _ hx, h1⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have g3 := card_sdiff_add_card_inter X P
  have g4 : (X ∩ P).card = (P ∩ X).card := by rw [inter_comm]
  refine ⟨(P ∩ X).card + I.card, by omega, ?_⟩
  refine ⟨P, Xᶜ \ P, I, hFI, fun i hi => ?_, hcov, ?_⟩
  · by_cases h : i ∈ P
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.2 ⟨mem_compl.2 hi, h⟩)
  · have k1 := card_sdiff_add_card_inter P X
    have k2 := card_sdiff_add_card_inter Xᶜ P
    have k3 : Xᶜ ∩ P = P \ X := by
      ext x
      simp only [mem_inter, mem_compl, mem_sdiff]
      exact and_comm
    have k4 := card_add_card_compl X
    rw [Fintype.card_fin] at k4
    rw [k3] at k2
    simp only [sum_const, smul_eq_mul, mul_one]
    omega

theorem fwd {p m : ℕ} [iE : DecidableEq (Fin p)] (q u e z : ℕ)
    [iLt : ∀ {m : ℕ} (S : Fin m → Finset (Fin p)) (Q : Finset (Fin p)) (j : Fin m),
      Decidable (max (S j \ Q).card (Q \ S j).card < u)]
    [iN : ∀ x : Option ℕ, Decidable (x = none)]
    [iW : ∀ x y : Option ℕ, Decidable (x ≠ none ∧ x ≠ y)] (hu : 0 < u)
    (S : Fin m → Finset (Fin p))
    (hcov : ∀ Q : Finset (Fin p), Q.card = q →
      2 * e + z + 1 ≤
        (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)).card) :
    ∃ dec : (Fin m → Option Nat) → Bool,
      (∀ o, ((Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
          (Finset.univ.filter
            (fun j => o j ≠ none ∧ o j ≠ some (min q (S j).card))).card ≤ e) →
        dec o = true) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
        (v : Fin m → Nat),
        (∀ f ∈ F, f.1 < f.2) → (∀ b : Nat, Fits A F ∅ b) →
        (∀ b : Nat, Fits A F Finset.univ b ↔ q ≤ b) → Far q A F u →
        (∀ (j : Fin m) (b : Nat), Fits A F (S j) b ↔ v j ≤ b) →
        ∀ o, ((Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
          (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e) →
          dec o = false := by
  refine ⟨fun o => decide ((Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
          (Finset.univ.filter
            (fun j => o j ≠ none ∧ o j ≠ some (min q (S j).card))).card ≤ e),
    fun o ho => decide_eq_true ho, ?_⟩
  intro t A F v _ _ huniv hfar hv o ho
  apply decide_eq_false
  intro ho0
  obtain ⟨Q, hQ, hdef⟩ := deficit q u hu A F (fun b hb => (huniv b).1 hb) hfar
  have hD := hcov Q hQ
  have hsub : (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)) ⊆
      (Finset.univ.filter (fun j => o j = none)) ∪
        ((Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))) ∪
          (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (min q (S j).card)))) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨b, hb, hfit⟩ := hdef (S j) hj
    have hvj : v j ≤ b := (hv j b).1 hfit
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : o j = none
    · exact Or.inl h1
    · right
      by_cases h2 : o j = some (v j)
      · right
        refine ⟨h1, ?_⟩
        rw [h2]
        intro h3
        injection h3 with h3
        omega
      · left
        exact ⟨h1, h2⟩
  have h5 := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  omega

theorem probe_fits {p : ℕ} [iE : DecidableEq (Fin p)] (q u : ℕ)
    (Q : Finset (Fin p)) (hQ : Q.card = q) (I0 : Finset (Fin q)) (hI0 : I0.card = q - u)
    (X : Finset (Fin p)) (b : ℕ) :
    Fits (Finset.univ.filter (fun x : Fin p × Fin q => x.1 ∉ Q ∨ x.2 ∈ I0))
        (∅ : Finset (Fin q × Fin q)) X b ↔
      min q (min X.card (q - u + (X \ Q).card)) ≤ b := by
  have hX := card_le_univ X
  rw [Fintype.card_fin] at hX
  have hXc := card_add_card_compl X
  rw [Fintype.card_fin] at hXc
  constructor
  · rintro ⟨C, L, I, -, hXL, hA, hcost⟩
    have hCX : (C ∩ X).card + (Xᶜ).card ≤ C.card + L.card := by
      have hsub : (C ∩ X) ∪ Xᶜ ⊆ C ∪ L := by
        intro x hx
        rcases mem_union.1 hx with h | h
        · exact mem_union_left _ (mem_inter.1 h).1
        · exact mem_union.2 (hXL x (mem_compl.1 h))
      have hd : Disjoint (C ∩ X) Xᶜ := by
        rw [disjoint_left]
        intro x h1 h2
        exact (mem_compl.1 h2) (mem_inter.1 h1).2
      have h3 := card_le_card hsub
      rw [card_union_of_disjoint hd] at h3
      exact h3.trans (card_union_le _ _)
    simp only [sum_const, smul_eq_mul, mul_one] at hcost
    have hmain : (C ∩ X).card + I.card ≤ b := by omega
    by_cases hI : ∀ k, k ∈ I
    · have h1 : I = univ := eq_univ_iff_forall.2 hI
      have h2 : I.card = q := by rw [h1, card_univ, Fintype.card_fin]
      omega
    · rw [not_forall] at hI
      obtain ⟨k, hk⟩ := hI
      have hQC : ∀ i, i ∉ Q → i ∈ C := by
        intro i hi
        rcases hA (i, k) (mem_filter.2 ⟨mem_univ _, Or.inl hi⟩) with h | h
        · exact h
        · exact absurd h hk
      by_cases hI0I : I0 ⊆ I
      · have h1 := card_le_card hI0I
        have h2 : (X \ Q).card ≤ (C ∩ X).card :=
          card_le_card (fun x hx => by
            rw [mem_sdiff] at hx
            exact mem_inter.2 ⟨hQC x hx.2, hx.1⟩)
        omega
      · rw [not_subset] at hI0I
        obtain ⟨k', hk1, hk2⟩ := hI0I
        have hall : ∀ i, i ∈ C := by
          intro i
          rcases hA (i, k') (mem_filter.2 ⟨mem_univ _, Or.inr hk1⟩) with h | h
          · exact h
          · exact absurd h hk2
        have h3 : C ∩ X = X := by
          ext x
          simp only [mem_inter, hall x, true_and]
        rw [h3] at hmain
        omega
  · intro h
    by_cases h1 : q ≤ b
    · refine ⟨∅, Xᶜ, univ, fun e he => absurd he (notMem_empty e),
        fun i hi => Or.inr (mem_compl.2 hi), fun e _ => Or.inr (mem_univ _), ?_⟩
      simp only [sum_const, smul_eq_mul, mul_one, card_empty, card_univ, Fintype.card_fin]
      omega
    · by_cases h2 : X.card ≤ b
      · refine ⟨univ, ∅, ∅, fun e he => absurd he (notMem_empty e),
          fun i _ => Or.inl (mem_univ _), fun e _ => Or.inl (mem_univ _), ?_⟩
        simp only [sum_const, smul_eq_mul, mul_one, card_empty, card_univ, Fintype.card_fin]
        omega
      · have h3 : q - u + (X \ Q).card ≤ b := by omega
        refine ⟨Qᶜ, Q \ X, I0, fun e he => absurd he (notMem_empty e),
          fun i hi => ?_, fun e he => ?_, ?_⟩
        · by_cases hq : i ∈ Q
          · exact Or.inr (mem_sdiff.2 ⟨hq, hi⟩)
          · exact Or.inl (mem_compl.2 hq)
        · rcases (mem_filter.1 he).2 with h | h
          · exact Or.inl (mem_compl.2 h)
          · exact Or.inr h
        · have a1 := card_sdiff_add_card_inter X Q
          have a2 := card_sdiff_add_card_inter Q X
          rw [inter_comm] at a2
          have a3 := card_add_card_compl Q
          rw [Fintype.card_fin] at a3
          simp only [sum_const, smul_eq_mul, mul_one]
          omega

theorem probe_far {p : ℕ} [iE : DecidableEq (Fin p)] (q u : ℕ) (hu : 0 < u)
    (huq : u ≤ q) (hqu : q + u ≤ p)
    (Q : Finset (Fin p)) (hQ : Q.card = q) (I0 : Finset (Fin q)) (hI0 : I0.card = q - u) :
    Far q (Finset.univ.filter (fun x : Fin p × Fin q => x.1 ∉ Q ∨ x.2 ∈ I0))
        (∅ : Finset (Fin q × Fin q)) u := by
  have hQc := card_add_card_compl Q
  rw [Fintype.card_fin] at hQc
  obtain ⟨w, hw⟩ : ∃ w : Fin (p + 1) → ℕ, w = fun x => if x = Fin.last p then p else 1 :=
    ⟨_, rfl⟩
  have hw1 : ∀ i : Fin p, w (Fin.castSucc i) = 1 := by
    intro i
    rw [hw]
    exact ite_eq_right (Fin.castSucc_lt_last i).ne
  have hwl : w (Fin.last p) = p := by
    rw [hw]
    exact ite_eq_left rfl
  have hsum : ∀ T : Finset (Fin p), (T.image Fin.castSucc).sum w = T.card := by
    intro T
    rw [sum_image (fun x _ y _ h => Fin.castSucc_injective p h)]
    simp only [hw1, sum_const, smul_eq_mul, mul_one]
  refine ⟨p + 1, (Qᶜ).image (fun i => (Fin.castSucc i, Fin.last p)), Fin.castSucc, w, p - u,
    ⟨?_, Fin.castSucc_injective p, hw1⟩, ⟨(Qᶜ).image Fin.castSucc, I0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact Fin.castSucc_lt_last i
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    exact Or.inl (mem_image_of_mem _ hi)
  · intro e he
    exact absurd he (notMem_empty e)
  · intro e he
    rcases (mem_filter.1 he).2 with h | h
    · exact Or.inl (mem_image_of_mem _ (mem_compl.2 h))
    · exact Or.inr h
  · rw [hsum]
    omega
  · rintro (⟨C', hG, hall, hle⟩ | ⟨C', hG, hle⟩)
    · have h1 : ((univ : Finset (Fin p)).image Fin.castSucc).sum w ≤ C'.sum w :=
        sum_le_sum_of_subset (fun x hx => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          exact hall i)
      rw [hsum, card_univ, Fintype.card_fin] at h1
      omega
    · by_cases hl : Fin.last p ∈ C'
      · have h1 : w (Fin.last p) ≤ C'.sum w :=
          single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hl
        rw [hwl] at h1
        omega
      · have hsub : (Qᶜ).image Fin.castSucc ⊆ C' := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
          rcases hG (Fin.castSucc i, Fin.last p) (mem_image_of_mem _ hi) with h | h
          · exact h
          · exact absurd h hl
        have h1 : ((Qᶜ).image Fin.castSucc).sum w ≤ C'.sum w :=
          sum_le_sum_of_subset hsub
        rw [hsum] at h1
        omega

theorem bwd {p m : ℕ} [iE : DecidableEq (Fin p)] (q u e z : ℕ)
    [iLt : ∀ {m : ℕ} (S : Fin m → Finset (Fin p)) (Q : Finset (Fin p)) (j : Fin m),
      Decidable (max (S j \ Q).card (Q \ S j).card < u)]
    [iN : ∀ x : Option ℕ, Decidable (x = none)]
    [iW : ∀ x y : Option ℕ, Decidable (x ≠ none ∧ x ≠ y)] (hu : 0 < u)
    (huq : u ≤ q) (hqu : q + u ≤ p) (S : Fin m → Finset (Fin p))
    (hdec : ∃ dec : (Fin m → Option Nat) → Bool,
      (∀ o, ((Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
          (Finset.univ.filter
            (fun j => o j ≠ none ∧ o j ≠ some (min q (S j).card))).card ≤ e) →
        dec o = true) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
        (v : Fin m → Nat),
        (∀ f ∈ F, f.1 < f.2) → (∀ b : Nat, Fits A F ∅ b) →
        (∀ b : Nat, Fits A F Finset.univ b ↔ q ≤ b) → Far q A F u →
        (∀ (j : Fin m) (b : Nat), Fits A F (S j) b ↔ v j ≤ b) →
        ∀ o, ((Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
          (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e) →
          dec o = false) :
    ∀ Q : Finset (Fin p), Q.card = q →
      2 * e + z + 1 ≤
        (Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u)).card := by
  obtain ⟨dec, hacc, hrej⟩ := hdec
  intro Q hQ
  by_contra hlt
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin m),
      D = Finset.univ.filter (fun j => max (S j \ Q).card (Q \ S j).card < u) := ⟨_, rfl⟩
  rw [← hD] at hlt
  obtain ⟨I0, -, hI0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin q))) (n := q - u)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hfits := probe_fits q u Q hQ I0 hI0
  have hfar := probe_far q u hu huq hqu Q hQ I0 hI0
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℕ,
      v = fun j => min q (min (S j).card (q - u + (S j \ Q).card)) := ⟨_, rfl⟩
  have hv0 : ∀ j, j ∉ D → v j = min q (S j).card := by
    intro j hj
    rw [hD] at hj
    simp only [mem_filter, mem_univ, true_and, not_lt] at hj
    have a1 := card_sdiff_add_card_inter (S j) Q
    have a2 := card_sdiff_add_card_inter Q (S j)
    rw [inter_comm] at a2
    rw [hv]
    show min q (min (S j).card (q - u + (S j \ Q).card)) = min q (S j).card
    omega
  obtain ⟨D1, hD1, hD1c⟩ := exists_subset_card_eq (s := D) (n := min z D.card)
    (min_le_right _ _)
  obtain ⟨D2, hD2, hD2c⟩ := exists_subset_card_eq (s := D \ D1) (n := min e (D \ D1).card)
    (min_le_right _ _)
  have hDD1 := card_sdiff_add_card_eq_card hD1
  have hDD2 := card_sdiff_add_card_eq_card hD2
  obtain ⟨o, ho⟩ : ∃ o : Fin m → Option ℕ, o = fun j =>
      if j ∈ D1 then none else if j ∈ D2 then some (min q (S j).card) else some (v j) :=
    ⟨_, rfl⟩
  have ho1 : ∀ j, j ∈ D1 → o j = none := by
    intro j hj
    rw [ho]
    exact ite_eq_left hj
  have ho2 : ∀ j, j ∉ D1 → j ∈ D2 → o j = some (min q (S j).card) := by
    intro j hj1 hj2
    rw [ho]
    show (if j ∈ D1 then none else if j ∈ D2 then some (min q (S j).card) else some (v j)) = _
    rw [ite_eq_right hj1, ite_eq_left hj2]
  have ho3 : ∀ j, j ∉ D1 → j ∉ D2 → o j = some (v j) := by
    intro j hj1 hj2
    rw [ho]
    show (if j ∈ D1 then none else if j ∈ D2 then some (min q (S j).card) else some (v j)) = _
    rw [ite_eq_right hj1, ite_eq_right hj2]
  have hnone : Finset.univ.filter (fun j => o j = none) ⊆ D1 := by
    intro j hj
    have hj' := (mem_filter.1 hj).2
    by_contra h
    by_cases h2 : j ∈ D2
    · rw [ho2 j h h2] at hj'
      exact absurd hj' (Option.some_ne_none _)
    · rw [ho3 j h h2] at hj'
      exact absurd hj' (Option.some_ne_none _)
  have hn1 : (Finset.univ.filter (fun j => o j = none)).card ≤ z :=
    (card_le_card hnone).trans (by omega)
  have hw1 : Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j)) ⊆ D2 := by
    intro j hj
    have hj' := (mem_filter.1 hj).2
    by_contra h
    by_cases h1 : j ∈ D1
    · exact hj'.1 (ho1 j h1)
    · exact hj'.2 (ho3 j h1 h)
  have hw0 : Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (min q (S j).card)) ⊆
      (D \ D1) \ D2 := by
    intro j hj
    have hj' := (mem_filter.1 hj).2
    have h1 : j ∉ D1 := fun h1 => hj'.1 (ho1 j h1)
    have h2 : j ∉ D2 := fun h2 => hj'.2 (ho2 j h1 h2)
    have h3 : j ∈ D := by
      by_contra h3
      apply hj'.2
      rw [ho3 j h1 h2, hv0 j h3]
    exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨h3, h1⟩, h2⟩
  have htrue := hacc o ⟨hn1, (card_le_card hw0).trans (by omega)⟩
  have hfalse := hrej q (Finset.univ.filter (fun x : Fin p × Fin q => x.1 ∉ Q ∨ x.2 ∈ I0)) ∅ v
    (fun f hf => absurd hf (notMem_empty f))
    (fun b => (hfits ∅ b).2 (by rw [card_empty]; omega))
    (fun b => (hfits univ b).trans (by
      have a1 := card_sdiff_add_card_eq_card (subset_univ Q)
      rw [card_univ, Fintype.card_fin] at a1 ⊢
      constructor
      · intro h
        omega
      · intro h
        omega))
    hfar
    (fun j b => by
      rw [hv]
      exact hfits (S j) b)
    o ⟨hn1, (card_le_card hw1).trans (by omega)⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end PEqualNP.Outside.L_lib_1632

theorem PEqualNP.Outside.L_lib_1632 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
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
let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b
let fits := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) =>
  maskRead (fun _ => 1) X A F ((p-X.card)+b)
let far := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (u : Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) (b : Nat),
    eligible G s w (fun _ => 1) ∧ joined G s w A F b ∧ ¬ideal G s w (b+u-1)
let d := fun (X Q : Finset (Fin p)) => max (X \ Q).card (Q \ X).card
∀ u : Nat, 0 < u → u ≤ q → q+u ≤ p →
∀ e z : Nat,
  let L := 2*e+z+1
  let covers := fun {m : Nat} (S : Fin m → Finset (Fin p)) =>
    ∀ Q : Finset (Fin p), Q.card=q →
      L ≤ (Finset.univ.filter (fun j => d (S j) Q < u)).card
  let noisy := fun {m : Nat} (v : Fin m → Nat) (o : Fin m → Option Nat) =>
    (Finset.univ.filter (fun j => o j=none)).card ≤ z ∧
    (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e
  (∀ (m : Nat) (S : Fin m → Finset (Fin p)),
    ((∃ dec : (Fin m → Option Nat) → Bool,
        (∀ o, noisy (fun j => min q (S j).card) o → dec o=true) ∧
        ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
          (v : Fin m → Nat),
          (∀ f ∈ F, f.1 < f.2) → (∀ b : Nat, fits A F ∅ b) →
          (∀ b : Nat, fits A F Finset.univ b ↔ q ≤ b) → far A F u →
          (∀ (j : Fin m) (b : Nat), fits A F (S j) b ↔ v j ≤ b) →
          ∀ o, noisy v o → dec o=false) ↔ covers S) ∧
    ∃ T : Fin m → Finset (Fin p), (∀ j, (T j).card=q) ∧
      ∀ j (Q : Finset (Fin p)), Q.card=q → d (T j) Q ≤ d (S j) Q) ∧
  (p=2*q → q+1=2*u →
    (∀ (m : Nat) (S : Fin m → Finset (Fin p)), covers S → 2*L ≤ m) ∧
    ∃ S : Fin (2*L) → Finset (Fin p), (∀ j, (S j).card=q) ∧ covers S)) := by
  intro hit p q hq joined ideal eligible maskRead fits far d u hu huq hqu e z L covers noisy
  refine ⟨fun m S => ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩, fun hp hq2 => ⟨fun m S h => ?_, ?_⟩⟩
  · exact PEqualNP.Outside.L_lib_1632.bwd (iE := fun a b => Classical.propDecidable (a = b)) (iLt := fun _ _ _ => Classical.propDecidable _) (iN := fun _ => Classical.propDecidable _) (iW := fun _ _ => Classical.propDecidable _)
      q u e z hu huq hqu S h
  · exact PEqualNP.Outside.L_lib_1632.fwd (iE := fun a b => Classical.propDecidable (a = b)) (iLt := fun _ _ _ => Classical.propDecidable _) (iN := fun _ => Classical.propDecidable _) (iW := fun _ _ => Classical.propDecidable _)
      q u e z hu S h
  · exact PEqualNP.Outside.L_lib_1632.norm (iE := fun a b => Classical.propDecidable (a = b)) q (by omega) S
  · exact PEqualNP.Outside.L_lib_1632.bal_lower (iE := fun a b => Classical.propDecidable (a = b)) (iLt := fun _ _ _ => Classical.propDecidable _)
      q u (2 * e + z + 1) hp hq2 S h
  · exact PEqualNP.Outside.L_lib_1632.bal_upper (iE := fun a b => Classical.propDecidable (a = b)) (iLt := fun _ _ _ => Classical.propDecidable _)
      q u (2 * e + z + 1) hp hq2
