import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1627_aux

private lemma price_iff_attach_of_empty {k q n : Nat}
    (G : Finset (Fin n × Fin n)) (s : Fin k → Fin n) (w : Fin n → Nat)
    (E : Finset (Fin k × Fin k)) (P : Finset (Fin k)) (b : Nat) :
    let hit := fun {u : Nat} (M : Finset (Fin u × Fin u)) (C : Finset (Fin u)) =>
      ∀ e ∈ M, e.1 ∈ C ∨ e.2 ∈ C
    let hostHit := fun (C : Finset (Fin n)) =>
      hit G C ∧ ∀ e ∈ E, s e.1 ∈ C ∨ s e.2 ∈ C
    let pin := fun (Q : Finset (Fin k)) (c : Nat) =>
      ∃ C, hostHit C ∧ (∀ i ∈ Q, s i ∈ C) ∧ C.sum w ≤ c
    (pin P b ∨ ∃ a, pin ∅ a ∧ a + q ≤ b) ↔
    ∃ (C : Finset (Fin n)) (I : Finset (Fin q)),
      hostHit C ∧ hit (∅ : Finset (Fin q × Fin q)) I ∧
      (∀ e ∈ P ×ˢ (Finset.univ : Finset (Fin q)), s e.1 ∈ C ∨ e.2 ∈ I) ∧
      C.sum w + I.card ≤ b := by
  classical
  dsimp only
  constructor
  · rintro (⟨C, hC, hP, hsum⟩ | ⟨a, ⟨C, hC, _, hsum⟩, haq⟩)
    · refine ⟨C, ∅, hC, by simp, ?_, by simpa using hsum⟩
      intro e he
      left
      exact hP e.1 (Finset.mem_product.1 he).1
    · refine ⟨C, Finset.univ, hC, by simp, ?_, ?_⟩
      · intro e _
        right
        exact Finset.mem_univ e.2
      · simp only [Finset.card_univ, Fintype.card_fin]
        omega
  · rintro ⟨C, I, hC, _, hA, hcost⟩
    by_cases hI : I = Finset.univ
    · right
      refine ⟨C.sum w, ⟨C, hC, by simp, le_rfl⟩, ?_⟩
      rw [hI, Finset.card_univ, Fintype.card_fin] at hcost
      exact hcost
    · left
      have hex : ∃ j : Fin q, j ∉ I := by
        by_contra hall
        apply hI
        ext j
        simp only [Finset.mem_univ, iff_true]
        by_contra hnj
        exact hall ⟨j, hnj⟩
      obtain ⟨j, hj⟩ := hex
      refine ⟨C, hC, ?_, by omega⟩
      intro i hi
      have hmem : (i, j) ∈ P ×ˢ (Finset.univ : Finset (Fin q)) :=
        Finset.mem_product.2 ⟨hi, Finset.mem_univ j⟩
      exact (hA (i, j) hmem).resolve_right hj

private lemma attach_imp_of_price_imp {k q n m t : Nat}
    (G : Finset (Fin n × Fin n)) (H : Finset (Fin m × Fin m))
    (s : Fin k → Fin n) (z : Fin k → Fin m) (w : Fin n → Nat) (v : Fin m → Nat)
    (S : Finset (Fin k)) (E : Finset (Fin k × Fin k))
    (ht : t ≤ q) (A : Finset (Fin k × Fin t)) (F : Finset (Fin t × Fin t))
    (hAS : ∀ e ∈ A, e.1 ∈ S) (b : Nat)
    (hprice : ∀ P : Finset (Fin k), P ⊆ S → ∀ c,
      ((∃ C : Finset (Fin n), ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, s e.1 ∈ C ∨ s e.2 ∈ C) ∧
          (∀ i ∈ P, s i ∈ C) ∧ C.sum w ≤ c) ∨
        ∃ a, (∃ C : Finset (Fin n), ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, s e.1 ∈ C ∨ s e.2 ∈ C) ∧
          (∀ i ∈ (∅ : Finset (Fin k)), s i ∈ C) ∧ C.sum w ≤ a) ∧ a + q ≤ c) →
      ((∃ C : Finset (Fin m), ((∀ e ∈ H, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, z e.1 ∈ C ∨ z e.2 ∈ C) ∧
          (∀ i ∈ P, z i ∈ C) ∧ C.sum v ≤ c) ∨
        ∃ a, (∃ C : Finset (Fin m), ((∀ e ∈ H, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, z e.1 ∈ C ∨ z e.2 ∈ C) ∧
          (∀ i ∈ (∅ : Finset (Fin k)), z i ∈ C) ∧ C.sum v ≤ a) ∧ a + q ≤ c))
    (hG : ∃ (C : Finset (Fin n)) (I : Finset (Fin t)),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, s e.1 ∈ C ∨ s e.2 ∈ C) ∧
      (∀ e ∈ F, e.1 ∈ I ∨ e.2 ∈ I) ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧
      C.sum w + I.card ≤ b) :
    ∃ (C : Finset (Fin m)) (I : Finset (Fin t)),
      ((∀ e ∈ H, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ e ∈ E, z e.1 ∈ C ∨ z e.2 ∈ C) ∧
      (∀ e ∈ F, e.1 ∈ I ∨ e.2 ∈ I) ∧ (∀ e ∈ A, z e.1 ∈ C ∨ e.2 ∈ I) ∧
      C.sum v + I.card ≤ b := by
  classical
  obtain ⟨C, I, ⟨hGC, hEC⟩, hFI, hAC, hcost⟩ := hG
  let P : Finset (Fin k) := (A.filter (fun e => e.2 ∉ I)).image Prod.fst
  have hPS : P ⊆ S := by
    intro i hi
    rcases Finset.mem_image.1 hi with ⟨e, he, rfl⟩
    exact hAS e (Finset.mem_filter.1 he).1
  have hPC : ∀ i ∈ P, s i ∈ C := by
    intro i hi
    rcases Finset.mem_image.1 hi with ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    exact (hAC e he.1).resolve_right he.2
  have hGprice := hprice P hPS (C.sum w) (Or.inl ⟨C, ⟨hGC, hEC⟩, hPC, le_rfl⟩)
  rcases hGprice with ⟨C', ⟨hHC', hEC'⟩, hPC', hsum'⟩ | ⟨a, ⟨C', ⟨hHC', hEC'⟩, _, hsum'⟩, haq⟩
  · refine ⟨C', I, ⟨hHC', hEC'⟩, hFI, ?_, by omega⟩
    intro e he
    by_cases heI : e.2 ∈ I
    · exact Or.inr heI
    · left
      apply hPC'
      exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, heI⟩, rfl⟩
  · refine ⟨C', Finset.univ, ⟨hHC', hEC'⟩, ?_, ?_, ?_⟩
    · intro e _
      exact Or.inl (Finset.mem_univ e.1)
    · intro e _
      exact Or.inr (Finset.mem_univ e.2)
    · simp only [Finset.card_univ, Fintype.card_fin]
      omega

end PEqualNP.Outside.L_lib_1627_aux

theorem PEqualNP.Outside.L_lib_1627 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ k r q : Nat,
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let hostHit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin k → Fin n)
    (E : Finset (Fin k × Fin k)) (C : Finset (Fin n)) =>
  hit G C ∧ ∀ e ∈ E, s e.1 ∈ C ∨ s e.2 ∈ C
let pin := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin k → Fin n)
    (w : Fin n → Nat) (E : Finset (Fin k × Fin k)) (P : Finset (Fin k)) (b : Nat) =>
  ∃ C, hostHit G s E C ∧ (∀ i ∈ P, s i ∈ C) ∧ C.sum w ≤ b
let price := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin k → Fin n)
    (w : Fin n → Nat) (E : Finset (Fin k × Fin k)) (P : Finset (Fin k)) (b : Nat) =>
  pin G s w E P b ∨ ∃ a, pin G s w E ∅ a ∧ a+q ≤ b
let attach := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin k → Fin n)
    (w : Fin n → Nat) (E : Finset (Fin k × Fin k)) (A : Finset (Fin k × Fin t))
    (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hostHit G s E C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum w + I.card ≤ b
let allowed := fun (S : Finset (Fin k)) (E : Finset (Fin k × Fin k)) =>
  S.card ≤ r ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S
∀ (n m : Nat) (G : Finset (Fin n × Fin n)) (H : Finset (Fin m × Fin m))
  (s : Fin k → Fin n) (z : Fin k → Fin m) (w : Fin n → Nat) (v : Fin m → Nat),
  (∀ e ∈ G, e.1 < e.2) → (∀ e ∈ H, e.1 < e.2) →
  Function.Injective s → Function.Injective z →
  ((∀ S E, allowed S E → ∀ (P : Finset (Fin k)), P ⊆ S → ∀ b,
    price G s w E P b ↔ price H z v E P b) ↔
  ∀ S E, allowed S E → ∀ t, t ≤ q → ∀ (A : Finset (Fin k × Fin t))
    (F : Finset (Fin t × Fin t)), (∀ e ∈ A, e.1 ∈ S) → (∀ e ∈ F, e.1 < e.2) →
    ∀ b, attach G s w E A F b ↔ attach H z v E A F b)) := by
  dsimp only
  intro k r q n m G H s z w v _ _ _ _
  constructor
  · intro hprice S E hSE t ht A F hAS _ b
    constructor
    · intro hG
      exact PEqualNP.Outside.L_lib_1627_aux.attach_imp_of_price_imp G H s z w v S E ht A F hAS b
        (fun P hPS c hc => (hprice S E hSE P hPS c).1 hc) hG
    · intro hH
      exact PEqualNP.Outside.L_lib_1627_aux.attach_imp_of_price_imp H G z s v w S E ht A F hAS b
        (fun P hPS c hc => (hprice S E hSE P hPS c).2 hc) hH
  · intro hattach S E hSE P hPS b
    have hA : ∀ e ∈ P ×ˢ (Finset.univ : Finset (Fin q)), e.1 ∈ S :=
      fun e he => hPS (Finset.mem_product.1 he).1
    have hF : ∀ e ∈ (∅ : Finset (Fin q × Fin q)), e.1 < e.2 := by simp
    have h1 := PEqualNP.Outside.L_lib_1627_aux.price_iff_attach_of_empty (q := q) G s w E P b
    have h2 := PEqualNP.Outside.L_lib_1627_aux.price_iff_attach_of_empty (q := q) H z v E P b
    have h3 := hattach S E hSE q le_rfl (P ×ˢ (Finset.univ : Finset (Fin q))) ∅ hA hF b
    exact h1.trans (h3.trans h2.symm)
