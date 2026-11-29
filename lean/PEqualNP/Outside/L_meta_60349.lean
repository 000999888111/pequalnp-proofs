import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60349
open scoped BigOperators Classical

noncomputable def load {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  ∑ j ∈ A, min (S ∩ T j).card (S.card - (S ∩ T j).card)

def num (a k s : ℕ) : ℕ :=
  a * (Finset.range (s+1)).sum (fun j => min j (s-j) * Nat.choose k j * Nat.choose k (s-j))

noncomputable def agr {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  (A.filter (fun j => S ⊆ T j ∨ Disjoint S (T j))).card

theorem cnt {α : Type} [DecidableEq α] (U T : Finset α) (r t : ℕ) (ht : t ≤ r) :
    ((Finset.powersetCard r U).filter (fun R => (R ∩ T).card = t)).card =
      Nat.choose (U ∩ T).card t * Nat.choose (U \ T).card (r - t) := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  apply Finset.card_nbij' (fun R => (R ∩ T, R \ T)) (fun p => p.1 ∪ p.2)
  · intro R hR
    obtain ⟨hP, hc⟩ := Finset.mem_filter.mp hR
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_inter_right hsub, hc⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsub le_rfl, ?_⟩⟩
    have := Finset.card_sdiff_add_card_inter R T
    dsimp only
    omega
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨s1, c1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := Finset.mem_powersetCard.mp h2
    have dis : Disjoint p.1 p.2 := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (s2 hy)).2 (Finset.mem_inter.mp (s1 hx)).2
    have e1 : (p.1 ∪ p.2) ∩ T = p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact h
        · exact absurd hT (Finset.mem_sdiff.mp (s2 h)).2
      · intro h; exact ⟨Or.inl h, (Finset.mem_inter.mp (s1 h)).2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (s1.trans Finset.inter_subset_left) (s2.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint dis]; omega
    · dsimp only; rw [e1]; exact c1
  · intro R _
    dsimp only
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨s1, c1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := Finset.mem_powersetCard.mp h2
    dsimp only
    apply Prod.ext
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact h
        · exact absurd hT (Finset.mem_sdiff.mp (s2 h)).2
      · intro h; exact ⟨Or.inl h, (Finset.mem_inter.mp (s1 h)).2⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact absurd (Finset.mem_inter.mp (s1 h)).2 hT
        · exact h
      · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (s2 h)).2⟩

theorem sumCnt {α : Type} [DecidableEq α] (U T : Finset α) (r : ℕ) (F : ℕ → ℕ) :
    ∑ R ∈ Finset.powersetCard r U, F (R ∩ T).card =
      ∑ t ∈ Finset.range (r+1),
        Nat.choose (U ∩ T).card t * Nat.choose (U \ T).card (r - t) * F t := by
  have maps : ∀ R ∈ Finset.powersetCard r U, (fun R => (R ∩ T).card) R ∈ Finset.range (r+1) := by
    intro R hR
    have h1 := (Finset.mem_powersetCard.mp hR).2
    have h2 : (R ∩ T).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun R => F (R ∩ T).card)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← cnt U T r t (by have := Finset.mem_range.mp ht; omega), Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro R hR
  rw [(Finset.mem_filter.mp hR).2, one_mul]

theorem total (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (s : ℕ) :
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), load T A S = num A.card k s := by
  unfold load num
  rw [Finset.sum_comm]
  apply Finset.sum_const_nat
  intro j hj
  have e1 : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))),
      min (S ∩ T j).card (S.card - (S ∩ T j).card) =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))),
        min (S ∩ T j).card (s - (S ∩ T j).card) :=
    Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
  have c1 : ((Finset.univ : Finset (Fin (2*k))) ∩ T j).card = k := by rw [Finset.univ_inter, hT j hj]
  have c2 : ((Finset.univ : Finset (Fin (2*k))) \ T j).card = k := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hT j hj]; omega
  rw [e1, sumCnt _ (T j) s (fun t => min t (s - t)), c1, c2]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem upper (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (s D : ℕ) (hs : s ≤ 2*k)
    (h : ∀ S : Finset (Fin (2*k)), S.card = s → D ≤ load T A S) :
    D * Nat.choose (2*k) s ≤ num A.card k s := by
  have h1 : ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), D ≤
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), load T A S :=
    Finset.sum_le_sum (fun S hS => h S (Finset.mem_powersetCard.mp hS).2)
  rw [total k A T hT s, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at h1
  exact h1

theorem sharpIff (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (s : ℕ) (hs : s ≤ 2*k) :
    (∃ D, (∀ S : Finset (Fin (2*k)), S.card = s → D ≤ load T A S) ∧
      D * Nat.choose (2*k) s = num A.card k s) ↔
    ∀ S U : Finset (Fin (2*k)), S.card = s → U.card = s → load T A S = load T A U := by
  have tot := total k A T hT s
  have cardP : (Finset.powersetCard s (Finset.univ : Finset (Fin (2*k)))).card = Nat.choose (2*k) s := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨D, hD, eq⟩
    have key : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), D = load T A S := by
      apply (Finset.sum_eq_sum_iff_of_le (fun S hS => hD S (Finset.mem_powersetCard.mp hS).2)).mp
      rw [tot, Finset.sum_const, cardP, smul_eq_mul, ← eq, mul_comm]
    intro S U hS hU
    rw [← key S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩),
      ← key U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩)]
  · intro h
    obtain ⟨S0, hS0⟩ : (Finset.powersetCard s (Finset.univ : Finset (Fin (2*k)))).Nonempty := by
      apply Finset.powersetCard_nonempty.mpr
      rw [Finset.card_univ, Fintype.card_fin]; exact hs
    have c0 := (Finset.mem_powersetCard.mp hS0).2
    refine ⟨load T A S0, fun S hS => (h S0 S c0 hS).le, ?_⟩
    rw [← tot, ← cardP, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun S hS => h S0 S c0 (Finset.mem_powersetCard.mp hS).2)

theorem loadCompl (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (S : Finset (Fin (2*k))) (hS : S.card = 4) :
    load T A Sᶜ = A.card * (k-4) + load T A S := by
  unfold load
  rw [show A.card * (k-4) = ∑ _j ∈ A, (k-4) by rw [Finset.sum_const, smul_eq_mul], ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have c1 : Sᶜ.card = 2*k - 4 := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have c2 : (Sᶜ ∩ T j).card + (S ∩ T j).card = k := by
    have h := Finset.card_sdiff_add_card_inter (T j) S
    rw [Finset.sdiff_eq_inter_compl, Finset.inter_comm (T j) Sᶜ, Finset.inter_comm (T j) S, hT j hj] at h
    exact h
  have c3 : (S ∩ T j).card ≤ 4 := hS ▸ Finset.card_le_card Finset.inter_subset_left
  rw [c1, hS]; omega

def mF (a : ℕ) : ℕ := min a (4 - a)
def eF (a : ℕ) : ℕ := if a = 0 ∨ a = 4 then 1 else 0
noncomputable def gen {β : Type} {K : ℕ} (F : ℕ → ℕ) (T : β → Finset (Fin K)) (A : Finset β)
    (S : Finset (Fin K)) : ℕ := ∑ j ∈ A, F (S ∩ T j).card
noncomputable def dd {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (i i' : Fin K) : ℕ :=
  (A.filter (fun j => ¬(i ∈ T j ↔ i' ∈ T j))).card
noncomputable def qq {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  ∑ j ∈ A, (S ∩ T j).card * (4 - (S ∩ T j).card)
def cA (k : ℕ) (F : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range 3, Nat.choose (k-2) t * Nat.choose k (2-t) * F (t+2)
def cS (k : ℕ) (F : ℕ → ℕ) : ℕ :=
  ∑ t ∈ Finset.range 3, Nat.choose (k-1) t * Nat.choose (k-1) (2-t) * F (t+1)

theorem reindex {α : Type} [Fintype α] [DecidableEq α] (i i' : α) (hne : i ≠ i') (G : Finset α → ℕ) :
    ∑ S ∈ (Finset.powersetCard 4 (Finset.univ : Finset α)).filter (fun S => i ∈ S ∧ i' ∈ S), G S =
    ∑ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset α) \ {i, i'}), G (insert i (insert i' R)) := by
  apply Finset.sum_nbij' (fun S => (S.erase i).erase i') (fun R => insert i (insert i' R))
  · intro S hS
    obtain ⟨hP, hi, hi'⟩ := Finset.mem_filter.mp hS
    have hc := (Finset.mem_powersetCard.mp hP).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_erase] at hx
      simp [hx.1, hx.2.1]
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hi'⟩), Finset.card_erase_of_mem hi, hc]
  · intro R hR
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hR
    have n1 : i ∉ R := fun h => by have := hsub h; simp at this
    have n2 : i' ∉ R := fun h => by have := hsub h; simp at this
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by simp, by simp⟩
    rw [Finset.card_insert_of_notMem (by simp [hne, n1]), Finset.card_insert_of_notMem n2, hc]
  · intro S hS
    obtain ⟨hP, hi, hi'⟩ := Finset.mem_filter.mp hS
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hi'⟩), Finset.insert_erase hi]
  · intro R hR
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hR
    have n1 : i ∉ R := fun h => by have := hsub h; simp at this
    have n2 : i' ∉ R := fun h => by have := hsub h; simp at this
    rw [Finset.erase_insert (by simp [hne, n1]), Finset.erase_insert n2]
  · intro S hS
    obtain ⟨hP, hi, hi'⟩ := Finset.mem_filter.mp hS
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hi'⟩), Finset.insert_erase hi]

theorem through (k : ℕ) (hk : 2 ≤ k) (T : Finset (Fin (2*k))) (hT : T.card = k) (i i' : Fin (2*k))
    (hne : i ≠ i') (F : ℕ → ℕ) (h04 : F 0 = F 4) (h13 : F 1 = F 3) :
    ∑ S ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin (2*k)))).filter (fun S => i ∈ S ∧ i' ∈ S),
      F (S ∩ T).card = if (i ∈ T ↔ i' ∈ T) then cA k F else cS k F := by
  rw [reindex i i' hne (fun S => F (S ∩ T).card)]
  have hTc : Tᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  have mem : ∀ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}), i ∉ R ∧ i' ∉ R := by
    intro R hR
    obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hR
    exact ⟨fun h => by have := hsub h; simp at this, fun h => by have := hsub h; simp at this⟩
  have eU : ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}) ∩ T = (T.erase i).erase i' := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, true_and]; tauto
  have eU' : ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}) \ T = (Tᶜ.erase i).erase i' := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, true_and, Finset.mem_compl]; tauto
  by_cases h1 : i ∈ T <;> by_cases h2 : i' ∈ T
  · have hcard : ∀ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}),
        F (insert i (insert i' R) ∩ T).card = F ((R ∩ T).card + 2) := by
      intro R hR
      obtain ⟨n1, n2⟩ := mem R hR
      rw [Finset.insert_inter_of_mem h1, Finset.insert_inter_of_mem h2,
        Finset.card_insert_of_notMem (by simp [hne, n1]), Finset.card_insert_of_notMem (by simp [n2])]
    rw [Finset.sum_congr rfl hcard, sumCnt _ T 2 (fun t => F (t + 2)), eU, eU', Finset.card_erase_of_mem (by simp [h2, hne.symm]),
      Finset.card_erase_of_mem h1, hT, Finset.erase_eq_of_notMem (by simp [h2]),
      Finset.erase_eq_of_notMem (by simp [h1]), hTc]
    simp only [h1, h2, if_true]
    rfl
  · have hcard : ∀ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}),
        F (insert i (insert i' R) ∩ T).card = F ((R ∩ T).card + 1) := by
      intro R hR
      obtain ⟨n1, n2⟩ := mem R hR
      rw [Finset.insert_inter_of_mem h1, Finset.insert_inter_of_notMem h2,
        Finset.card_insert_of_notMem (by simp [n1])]
    rw [Finset.sum_congr rfl hcard, sumCnt _ T 2 (fun t => F (t + 1)), eU, eU', Finset.erase_eq_of_notMem (by simp [h2]),
      Finset.card_erase_of_mem h1, hT, Finset.card_erase_of_mem (by simp [h2, hne.symm]),
      Finset.erase_eq_of_notMem (by simp [h1]), hTc]
    simp only [h1, h2, iff_false, not_true_eq_false, if_false]
    rfl
  · have hcard : ∀ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}),
        F (insert i (insert i' R) ∩ T).card = F ((R ∩ T).card + 1) := by
      intro R hR
      obtain ⟨n1, n2⟩ := mem R hR
      rw [Finset.insert_inter_of_notMem h1, Finset.insert_inter_of_mem h2,
        Finset.card_insert_of_notMem (by simp [n2])]
    rw [Finset.sum_congr rfl hcard, sumCnt _ T 2 (fun t => F (t + 1)), eU, eU', Finset.card_erase_of_mem (by simp [h2, hne.symm]),
      Finset.erase_eq_of_notMem h1, hT, Finset.erase_eq_of_notMem (by simp [h2]),
      Finset.card_erase_of_mem (by simp [h1]), hTc]
    simp only [h1, h2, false_iff, not_true_eq_false, if_false]
    rfl
  · have hcard : ∀ R ∈ Finset.powersetCard 2 ((Finset.univ : Finset (Fin (2*k))) \ {i, i'}),
        F (insert i (insert i' R) ∩ T).card = F (R ∩ T).card := by
      intro R hR
      rw [Finset.insert_inter_of_notMem h1, Finset.insert_inter_of_notMem h2]
    rw [Finset.sum_congr rfl hcard, sumCnt _ T 2 F, eU, eU', Finset.erase_eq_of_notMem (by simp [h2]),
      Finset.erase_eq_of_notMem h1, hT, Finset.card_erase_of_mem (by simp [h2, hne.symm]),
      Finset.card_erase_of_mem (by simp [h1]), hTc]
    simp only [h1, h2, if_true, cA, Finset.sum_range_succ, Finset.sum_range_zero, h04, h13]
    simp only [Nat.sub_sub]
    ring

theorem pairEq (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (F : ℕ → ℕ) (h04 : F 0 = F 4) (h13 : F 1 = F 3) (μ : ℕ)
    (hconst : ∀ S : Finset (Fin (2*k)), S.card = 4 → gen F T A S = μ) (i i' : Fin (2*k)) (hne : i ≠ i') :
    Nat.choose (2*k-2) 2 * μ = (A.card - dd T A i i') * cA k F + dd T A i i' * cS k F := by
  have e1 : ∑ S ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin (2*k)))).filter
      (fun S => i ∈ S ∧ i' ∈ S), gen F T A S = Nat.choose (2*k-2) 2 * μ := by
    rw [Finset.sum_congr rfl (fun S hS => hconst S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2),
      reindex i i' hne (fun _ => μ), Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    congr 2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  rw [← e1]
  unfold gen
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j hj => through k (by omega) (T j) (hT j hj) i i' hne F h04 h13),
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have := Finset.card_filter_add_card_filter_not (s := A) (fun j => (i ∈ T j ↔ i' ∈ T j))
  have e2 : (A.filter (fun j => (i ∈ T j ↔ i' ∈ T j))).card = A.card - dd T A i i' := by
    unfold dd; omega
  rw [e2]
  rfl

theorem ddConst (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (F : ℕ → ℕ) (h04 : F 0 = F 4) (h13 : F 1 = F 3) (μ : ℕ)
    (hconst : ∀ S : Finset (Fin (2*k)), S.card = 4 → gen F T A S = μ) (hne' : cA k F ≠ cS k F)
    (i i' l l' : Fin (2*k)) (h1 : i ≠ i') (h2 : l ≠ l') : dd T A i i' = dd T A l l' := by
  have e1 := pairEq k hk A T hT F h04 h13 μ hconst i i' h1
  have e2 := pairEq k hk A T hT F h04 h13 μ hconst l l' h2
  have b1 : dd T A i i' ≤ A.card := Finset.card_filter_le _ _
  have b2 : dd T A l l' ≤ A.card := Finset.card_filter_le _ _
  have e := e1.symm.trans e2
  zify [b1, b2] at e
  have : ((dd T A i i' : ℤ) - dd T A l l') * ((cS k F : ℤ) - cA k F) = 0 := by linear_combination e
  rcases mul_eq_zero.mp this with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd (by exact_mod_cast (sub_eq_zero.mp h).symm) hne'

theorem xorCount {α : Type} [DecidableEq α] (S T : Finset α) :
    ∑ i ∈ S, ∑ i' ∈ S, (if ¬(i ∈ T ↔ i' ∈ T) then 1 else 0) =
      2 * ((S ∩ T).card * (S.card - (S ∩ T).card)) := by
  have f1 : (S.filter (fun x => x ∈ T)).card = (S ∩ T).card := by rw [Finset.filter_mem_eq_inter]
  have f2 : (S.filter (fun x => ¬ x ∈ T)).card = S.card - (S ∩ T).card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ T)
    omega
  have inner : ∀ i ∈ S, ∑ i' ∈ S, (if ¬(i ∈ T ↔ i' ∈ T) then 1 else 0) =
      if i ∈ T then S.card - (S ∩ T).card else (S ∩ T).card := by
    intro i _
    by_cases h : i ∈ T
    · simp only [h, true_iff, if_true]
      rw [← Finset.card_filter, f2]
    · simp only [h, false_iff, not_not, if_false]
      rw [← Finset.card_filter, f1]
  rw [Finset.sum_congr rfl inner, Finset.sum_ite, Finset.sum_const, Finset.sum_const, f1, f2,
    smul_eq_mul, smul_eq_mul]
  ring

theorem ddSelf {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (i : Fin K) : dd T A i i = 0 := by
  simp [dd]

theorem twoQ {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K))
    (hS : S.card = 4) : 2 * qq T A S = ∑ i ∈ S, ∑ i' ∈ S, dd T A i i' := by
  have e : ∀ i i' : Fin K, dd T A i i' = ∑ j ∈ A, (if ¬(i ∈ T j ↔ i' ∈ T j) then 1 else 0) := by
    intro i i'; unfold dd; rw [Finset.card_filter]
  simp only [e]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
  unfold qq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [xorCount, hS]

theorem qConst {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (d0 : ℕ)
    (hd : ∀ i i' : Fin K, i ≠ i' → dd T A i i' = d0) (S U : Finset (Fin K))
    (hS : S.card = 4) (hU : U.card = 4) : qq T A S = qq T A U := by
  have key : ∀ S : Finset (Fin K), S.card = 4 → 2 * qq T A S = 4 * (3 * d0) := by
    intro S hS
    rw [twoQ T A S hS]
    have : ∀ i ∈ S, ∑ i' ∈ S, dd T A i i' = 3 * d0 := by
      intro i hi
      rw [← Finset.add_sum_erase S _ hi, ddSelf, zero_add,
        Finset.sum_congr rfl (fun i' hi' => hd i i' (Finset.ne_of_mem_erase hi').symm),
        Finset.sum_const, Finset.card_erase_of_mem hi, hS, smul_eq_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hS, smul_eq_mul]
  have := key S hS
  have := key U hU
  omega

theorem agIff {α : Type} [DecidableEq α] (S T : Finset α) (hS : S.card = 4) :
    (S ⊆ T ∨ Disjoint S T) ↔ ((S ∩ T).card = 0 ∨ (S ∩ T).card = 4) := by
  have a1 : S ⊆ T ↔ (S ∩ T).card = 4 := by
    constructor
    · intro h; rw [Finset.inter_eq_left.mpr h, hS]
    · intro h
      exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
  have a2 : Disjoint S T ↔ (S ∩ T).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]
  rw [a1, a2, or_comm]

theorem loadGen {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K))
    (hS : S.card = 4) : load T A S = gen mF T A S := by
  unfold load gen mF; rw [hS]

theorem agrGen {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K))
    (hS : S.card = 4) : agr T A S = gen eF T A S := by
  unfold agr gen eF
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [agIff S (T j) hS]

theorem ident {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K))
    (hS : S.card = 4) : load T A S + 2 * A.card = qq T A S + 2 * agr T A S := by
  rw [loadGen T A S hS, agrGen T A S hS]
  have per : ∀ j ∈ A, mF (S ∩ T j).card + 2 =
      (S ∩ T j).card * (4 - (S ∩ T j).card) + 2 * eF (S ∩ T j).card := by
    intro j _
    have c3 : (S ∩ T j).card ≤ 4 := hS ▸ Finset.card_le_card Finset.inter_subset_left
    generalize (S ∩ T j).card = a at c3
    interval_cases a <;> simp [mF, eF]
  have := Finset.sum_congr (s₁ := A) rfl per
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at this
  unfold gen qq
  linarith

theorem cmp_m (k : ℕ) (hk : 4 ≤ k) : cA k mF ≠ cS k mF := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  have e1 : Nat.choose (q+1) 2 = q + Nat.choose q 2 := by
    rw [Nat.choose_succ_succ' q 1]; simp
  have e2 : Nat.choose (q+2) 2 = (q+1) + Nat.choose (q+1) 2 := by
    rw [Nat.choose_succ_succ' (q+1) 1]; simp
  have hA : cA (q+2) mF = 2 * Nat.choose (q+2) 2 + q * (q+2) := by
    simp [cA, mF, Finset.sum_range_succ]; ring
  have hS : cS (q+2) mF = 2 * Nat.choose (q+1) 2 + 2 * ((q+1) * (q+1)) := by
    simp [cS, mF, Finset.sum_range_succ]; ring
  rw [hA, hS, e2, e1]
  have : 4 ≤ q * q := Nat.mul_le_mul (by omega : 2 ≤ q) (by omega : 2 ≤ q)
  intro h
  nlinarith

theorem cmp_e (k : ℕ) (hk : 4 ≤ k) : cA k eF ≠ cS k eF := by
  have hS : cS k eF = 0 := by simp [cS, eF, Finset.sum_range_succ]
  have hA : cA k eF = Nat.choose (k-2) 2 := by simp [cA, eF, Finset.sum_range_succ]
  rw [hS, hA]
  exact (Nat.choose_pos (by omega)).ne'

theorem constIff4 (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) :
    (∀ S U : Finset (Fin (2*k)), S.card = 4 → U.card = 4 → load T A S = load T A U) ↔
    ∀ S U : Finset (Fin (2*k)), S.card = 4 → U.card = 4 → agr T A S = agr T A U := by
  let z0 : Fin (2*k) := ⟨0, by omega⟩
  let z1 : Fin (2*k) := ⟨1, by omega⟩
  have z01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  obtain ⟨S0, hS0⟩ : (Finset.powersetCard 4 (Finset.univ : Finset (Fin (2*k)))).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have c0 := (Finset.mem_powersetCard.mp hS0).2
  constructor
  · intro h S U hS hU
    have hconst : ∀ S : Finset (Fin (2*k)), S.card = 4 → gen mF T A S = load T A S0 := by
      intro S hS; rw [← loadGen T A S hS]; exact h S S0 hS c0
    have hd : ∀ i i' : Fin (2*k), i ≠ i' → dd T A i i' = dd T A z0 z1 := fun i i' hne =>
      ddConst k hk A T hT mF (by simp [mF]) (by simp [mF]) _ hconst (cmp_m k hk) i i' z0 z1 hne z01
    have q := qConst T A _ hd S U hS hU
    have i1 := ident T A S hS
    have i2 := ident T A U hU
    have := h S U hS hU
    omega
  · intro h S U hS hU
    have hconst : ∀ S : Finset (Fin (2*k)), S.card = 4 → gen eF T A S = agr T A S0 := by
      intro S hS; rw [← agrGen T A S hS]; exact h S S0 hS c0
    have hd : ∀ i i' : Fin (2*k), i ≠ i' → dd T A i i' = dd T A z0 z1 := fun i i' hne =>
      ddConst k hk A T hT eF (by simp [eF]) (by simp [eF]) _ hconst (cmp_e k hk) i i' z0 z1 hne z01
    have q := qConst T A _ hd S U hS hU
    have i1 := ident T A S hS
    have i2 := ident T A U hU
    have := h S U hS hU
    omega

theorem sharp4 (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) :
    (∃ D, (∀ S : Finset (Fin (2*k)), S.card = 4 → D ≤ load T A S) ∧
      D * Nat.choose (2*k) 4 = num A.card k 4) ↔
    ∀ S U : Finset (Fin (2*k)), S.card = 4 → U.card = 4 → agr T A S = agr T A U :=
  (sharpIff k A T hT 4 (by omega)).trans (constIff4 k hk A T hT)

theorem sharpCo4 (k : ℕ) (hk : 4 ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) :
    (∃ D, (∀ S : Finset (Fin (2*k)), S.card = 2*k-4 → D ≤ load T A S) ∧
      D * Nat.choose (2*k) (2*k-4) = num A.card k (2*k-4)) ↔
    ∀ S U : Finset (Fin (2*k)), S.card = 4 → U.card = 4 → agr T A S = agr T A U := by
  refine (sharpIff k A T hT (2*k-4) (by omega)).trans (Iff.trans ?_ (constIff4 k hk A T hT))
  have cc : ∀ S : Finset (Fin (2*k)), S.card = 4 → Sᶜ.card = 2*k-4 := by
    intro S hS; rw [Finset.card_compl, Fintype.card_fin, hS]
  have cc' : ∀ S : Finset (Fin (2*k)), S.card = 2*k-4 → Sᶜ.card = 4 := by
    intro S hS; rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  constructor
  · intro h S U hS hU
    have := h Sᶜ Uᶜ (cc S hS) (cc U hU)
    rw [loadCompl k hk A T hT S hS, loadCompl k hk A T hT U hU] at this
    omega
  · intro h S U hS hU
    have := h Sᶜ Uᶜ (cc' S hS) (cc' U hU)
    have e1 := loadCompl k hk A T hT Sᶜ (cc' S hS)
    have e2 := loadCompl k hk A T hT Uᶜ (cc' U hU)
    rw [compl_compl] at e1 e2
    omega

def at_g {K : ℕ} (S T : Finset (Fin K)) : ℕ := min (S ∩ T).card (S.card - (S ∩ T).card)

theorem at_gcompl {K : ℕ} (S T : Finset (Fin K)) : at_g S Tᶜ = at_g S T := by
  unfold at_g
  have h : (S ∩ Tᶜ).card + (S ∩ T).card = S.card := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter]
  have h2 : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  omega

noncomputable def at_reps (k : ℕ) (z : Fin (2*k)) : Finset (Finset (Fin (2*k))) :=
  (Finset.powersetCard k Finset.univ).filter (fun T => z ∈ T)

theorem at_double (k : ℕ) (z : Fin (2*k)) (f : Finset (Fin (2*k)) → ℕ) (hf : ∀ T, f Tᶜ = f T) :
    2 * ∑ T ∈ at_reps k z, f T
      = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2*k))), f T := by
  unfold at_reps
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard k Finset.univ) (fun T => z ∈ T) f, two_mul]
  congr 1
  apply Finset.sum_nbij' (fun T => Tᶜ) (fun T => Tᶜ)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_compl, hT.1.2, Fintype.card_fin]; omega
    · simpa using hT.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_compl, hT.1.2, Fintype.card_fin]; omega
    · simpa using hT.2
  · intro T _; simp
  · intro T _; simp
  · intro T _; exact (hf T).symm

theorem at_perm (K k : ℕ) (σ : Equiv.Perm (Fin K)) (S : Finset (Fin K)) :
    ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin K)), at_g (S.map σ.toEmbedding) T
      = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin K)), at_g S T := by
  apply Finset.sum_nbij' (fun T => T.map σ.symm.toEmbedding) (fun T => T.map σ.toEmbedding)
  · intro T hT
    simp only [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT.2⟩
  · intro T hT
    simp only [Finset.mem_powersetCard] at hT ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT.2⟩
  · intro T _; ext x; simp
  · intro T _; ext x; simp
  · intro T _
    unfold at_g
    have e : S.map σ.toEmbedding ∩ T = (S ∩ T.map σ.symm.toEmbedding).map σ.toEmbedding := by
      ext x; simp
    rw [e, Finset.card_map, Finset.card_map]

theorem at_exists_perm {K : ℕ} (S S' : Finset (Fin K)) (h : S.card = S'.card) :
    ∃ σ : Equiv.Perm (Fin K), S.map σ.toEmbedding = S' := by
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact e.extendSubtype_mem a ha
  · rw [Finset.card_map, h]

theorem at_choose (k : ℕ) (hk : 1 ≤ k) : Nat.choose (2*k) k = 2 * Nat.choose (2*k-1) (k-1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  have e1 : 2*(k'+1) = (2*k'+1)+1 := by ring
  rw [e1, Nat.choose_succ_succ, Nat.choose_symm_half]
  simp only [Nat.add_sub_cancel]
  ring

theorem at_fibres {β γ : Type} [DecidableEq γ] (A : Finset β) (R : Finset γ) (m : ℕ)
    (hA : A.card = m * R.card) (d : γ) :
    ∃ f : β → γ, (∀ j ∈ A, f j ∈ R) ∧ ∀ r ∈ R, (A.filter (fun j => f j = r)).card = m := by
  let e : {x // x ∈ A} ≃ Fin m × {x // x ∈ R} :=
    Fintype.equivOfCardEq (by simp [hA])
  let f : β → γ := fun j => if h : j ∈ A then ((e ⟨j,h⟩).2 : γ) else d
  have hf : ∀ j (h : j ∈ A), f j = ((e ⟨j,h⟩).2 : γ) := fun j h => dif_pos h
  refine ⟨f, ?_, ?_⟩
  · intro j hj; rw [hf j hj]; exact (e ⟨j,hj⟩).2.2
  · intro r hr
    let slot : Fin m ↪ β := ⟨fun a => (e.symm (a,⟨r,hr⟩)).1, fun a b h => by
      have := e.symm.injective (Subtype.ext h); simpa using this⟩
    have eq : A.filter (fun j => f j = r) = Finset.univ.map slot := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, h⟩
        rw [hf j hj] at h
        refine ⟨(e ⟨j,hj⟩).1, ?_⟩
        show (e.symm ((e ⟨j,hj⟩).1, ⟨r,hr⟩)).1 = j
        have e2 : ((e ⟨j,hj⟩).1, (⟨r,hr⟩ : {x // x ∈ R})) = e ⟨j,hj⟩ :=
          Prod.ext rfl (Subtype.ext h.symm)
        rw [e2]; simp
      · rintro ⟨a, rfl⟩
        refine ⟨(e.symm (a,⟨r,hr⟩)).2, ?_⟩
        show f (e.symm (a,⟨r,hr⟩)).1 = r
        rw [hf _ (e.symm (a,⟨r,hr⟩)).2]
        show ((e (e.symm (a,⟨r,hr⟩))).2 : γ) = r
        simp
    rw [eq]; simp

theorem attain (k : ℕ) (hk : 1 ≤ k) {β : Type} (A : Finset β) (m : ℕ)
    (hA : A.card = m * Nat.choose (2*k-1) (k-1)) :
    ∃ T : β → Finset (Fin (2*k)), (∀ j ∈ A, (T j).card = k) ∧
      ∀ s : ℕ, s ≤ 2*k → ∃ D, (∀ S : Finset (Fin (2*k)), S.card = s → D ≤ load T A S) ∧
        D * Nat.choose (2*k) s = num A.card k s := by
  have hk0 : 0 < 2*k := by omega
  obtain ⟨z⟩ : Nonempty (Fin (2*k)) := ⟨⟨0, hk0⟩⟩
  have hN : (at_reps k z).card = Nat.choose (2*k-1) (k-1) := by
    have h2 := at_double k z (fun _ => 1) (fun _ => rfl)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, at_choose k hk] at h2
    omega
  have hA' : A.card = m * (at_reps k z).card := by rw [hN]; exact hA
  obtain ⟨T, hT1, hT2⟩ := at_fibres A (at_reps k z) m hA' ∅
  have hcard : ∀ j ∈ A, (T j).card = k := fun j hj =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hT1 j hj)).1).2
  have hload : ∀ S, load T A S = m * ∑ R ∈ at_reps k z, at_g S R := by
    intro S
    unfold load
    rw [← Finset.sum_fiberwise_of_maps_to (g := T) (t := at_reps k z) hT1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl :
      ∀ j ∈ A.filter (fun j => T j = R),
        min (S ∩ T j).card (S.card - (S ∩ T j).card) = at_g S R)]
    rw [Finset.sum_const, hT2 R hR, smul_eq_mul]
  have hconst : ∀ S S' : Finset (Fin (2*k)), S.card = S'.card → load T A S = load T A S' := by
    intro S S' h
    rw [hload, hload]
    congr 1
    obtain ⟨σ, rfl⟩ := at_exists_perm S S' h
    have a := at_double k z (at_g S) (at_gcompl S)
    have b := at_double k z (at_g (S.map σ.toEmbedding)) (at_gcompl _)
    have c := at_perm (2*k) k σ S
    omega
  refine ⟨T, hcard, ?_⟩
  intro s hs
  obtain ⟨S0, hS0⟩ : ∃ S0 : Finset (Fin (2*k)), S0.card = s := by
    obtain ⟨S0, _, h⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (2*k)))) (n := s) (by simpa using hs)
    exact ⟨S0, h⟩
  refine ⟨load T A S0, fun S hS => (hconst S0 S (hS0.trans hS.symm)).le, ?_⟩
  rw [← total k A T hcard s]
  rw [Finset.sum_congr rfl (fun S hS =>
    hconst S S0 ((Finset.mem_powersetCard.mp hS).2.trans hS0.symm))]
  simp [Finset.card_powersetCard, mul_comm]

end PEqualNP.Outside.L_meta_60349


namespace PEqualNP.Outside.L_meta_60349.G
open scoped BigOperators Classical
abbrev W (n : ℕ) := Finset (Fin n)
def lows (i : Fin n) := Finset.univ.filter (fun x : W n => i∉x)
theorem lowMem (i : Fin n) (x : W n) : x∈lows i ↔ i∉x := by simp [lows]
theorem splitSum (i : Fin n) (f : W n → ℕ) : ∑x,f x=(lows i).sum (fun x => f x+f (insert i x)) := by
  classical
  let U := (lows i).image (insert i)
  have split : (Finset.univ : Finset (W n))=lows i ∪ U := by
    ext x; simp only [Finset.mem_univ,true_iff,Finset.mem_union,lowMem]
    by_cases h : i∈x
    · exact Or.inr (Finset.mem_image.mpr ⟨x.erase i,(lowMem ..).mpr (by simp),Finset.insert_erase h⟩)
    · exact Or.inl h
  have dis : Disjoint (lows i) U := by
    apply Finset.disjoint_left.mpr; intro x hx h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact (lowMem ..).mp hx (Finset.mem_insert_self ..)
  have inj {x y : W n} (a : x∈lows i) (b : y∈lows i) (eq : insert i x=insert i y) : x=y := by
    simpa [Finset.erase_insert ((lowMem ..).mp a),Finset.erase_insert ((lowMem ..).mp b)] using congrArg (fun z : W n => z.erase i) eq
  rw [split,Finset.sum_union dis,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_image (fun _ => fun a _ b eq => inj a b eq)
def pairs (w : W n → ℕ) (i : Fin n) := (lows i).sum (fun x => min (w x) (w (insert i x)))
def flip (j : Fin n) (x : W n) := if j∈x then x.erase j else insert j x
theorem memFlip {j b : Fin n} (x : W n) : b∈flip j x ↔ (if b=j then b∉x else b∈x) := by
  unfold flip; split_ifs <;> simp_all
def flipPair (A : Finset (W n)) (i : Fin n) := ∃x∈lows i,x∈A ∧ insert i x∈A
end PEqualNP.Outside.L_meta_60349.G

namespace PEqualNP.Outside.L_meta_60349.G
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphSeedSamples
open scoped Classical
noncomputable def L (S : W n) := (bank ∅ S).toList
def Has (A : Finset (W n)) (S : W n) (p : ℕ) := ∃ C : Circuit, Monotone2 C ∧
    NestedCover.ReadsBack (L S).length C ∧ C.output<(L S).length+C.size ∧ C.size≤p ∧
    ∀ i : Fin n, ∃ j<(L S).length+C.size,∀x∈A,(C.wires ((L S).map (fun f => f x))).getD j false=inv i x
theorem budgetless (A : Finset (W n)) (S : W n) :
    (∃p,Has A S p) ↔ fits A (L S) (Finset.univ.image inv) := by
  constructor
  · rintro ⟨p,C,mo,rb,out,_,reads⟩
    refine ⟨C,mo,rb,out,?_⟩
    intro f hf; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf; exact reads i
  · rintro ⟨C,mo,rb,out,reads⟩
    exact ⟨C.size,C,mo,rb,out,le_rfl,fun i => reads _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
theorem emptyCircuit (A : Finset (W n)) (p : ℕ) : Has A Finset.univ p := by
  classical
  let S : W n := Finset.univ
  have zero : (fun _ : W n => false)∈L S := by simp [L,bank]
  refine ⟨⟨[],0⟩,by simp [Monotone2],by simp [NestedCover.ReadsBack],?_,Nat.zero_le _,?_⟩
  · change 0<(L S).length+0
    have := List.length_pos_of_mem zero; omega
  · intro i
    have hi : inv i∈L S := Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
    refine ⟨j,by simpa [Circuit.size,L,S] using hj,?_⟩
    intro x _
    change ((L S).map (fun f => f x)).getD j false=inv i x
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,hj,eq]

theorem detects (A : Finset (W n)) :
    (∀S p,Has A S p ↔ S=Finset.univ) ↔ ∀i,flipPair A i := by
  classical
  let E : Finset (Fin n × Fin n) := ∅
  have cls (V : W n) : (∀ e∈E,e.1∈V ↔ e.2∈V) ↔ ∀i j : Fin n,id i=id j → (i∈V ↔ j∈V) := by simp [E]
  have th := (PEqualNP.GraphSeedSamples.criterion n n E id Function.surjective_id cls (Finset.univ.image inv)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 A
  change preserves A E id (Finset.univ.image inv) ↔ tested A id at th
  have blockEq (i : Fin n) : block id i={i} := by ext j; simp [block]
  have cv (S : W n) : cover id S ↔ S=Finset.univ := by simp [cover,Finset.eq_univ_iff_forall]
  have test : tested A id ↔ ∀i,flipPair A i := by
    simp only [tested,blockEq,Finset.disjoint_singleton_right,Finset.union_singleton,flipPair,lowMem]
    constructor <;> intro H i <;> obtain ⟨x,h1,h2,h3⟩ := H i <;> exact ⟨x,h2,h1,h3⟩
  rw [←test,←th]
  constructor
  · intro h S
    rw [cv]; change fits A (L S) _ ↔ _
    rw [←budgetless]; exact ⟨fun ⟨p,hp⟩ => (h _ _).mp hp,fun eq => ⟨0,(h _ _).mpr eq⟩⟩
  · intro h S p
    constructor
    · intro hh; exact (cv _).mp ((h S).mp ((budgetless ..).mp ⟨p,hh⟩))
    · rintro rfl; exact emptyCircuit .. 
end PEqualNP.Outside.L_meta_60349.G

namespace PEqualNP.Outside.L_meta_60349.G
open PEqualNP.GraphSeedSamples PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def truth (P : Prop) := @decide P (Classical.propDecidable P)
theorem sameTruth (P : Prop) (d : Decidable P) : @decide P d=truth P := by unfold truth; congr 1
noncomputable def chooseF {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem normFilter {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) : @Finset.filter α P d A=chooseF P A := by
  ext j; simp only [chooseF,Finset.mem_filter]
def inserted (i : Fin n) (A : W n) := insert i A
theorem sameInsert (d : DecidableEq (Fin n)) (i : Fin n) (A : W n) :
    @Insert.insert _ _ (@Finset.instInsert _ d) i A=inserted i A := by ext j; simp only [inserted,Finset.mem_insert]
end PEqualNP.Outside.L_meta_60349.G

namespace PEqualNP.Outside.L_meta_60349.G
open scoped BigOperators Classical
theorem validIff (w : W n → ℕ) (D : ℕ) :
    (∀ lost : W n → ℕ, ∑ x, lost x < D →
      ∀ S p, Has (chooseF (fun x => lost x < w x) Finset.univ) S p ↔ S = Finset.univ)
    ↔ ∀ i, D ≤ pairs w i := by
  constructor
  · intro h i
    by_contra lt
    let lost : W n → ℕ := fun x =>
      if i ∈ x then (if w (x.erase i) ≤ w x then 0 else w x)
      else (if w x ≤ w (insert i x) then w x else 0)
    have e (x : W n) (no : i ∉ x) : lost x = (if w x ≤ w (insert i x) then w x else 0) ∧
        lost (insert i x) = (if w x ≤ w (insert i x) then 0 else w (insert i x)) := by
      constructor
      · simp only [lost, no, if_false]
      · simp only [lost, Finset.mem_insert_self, if_true, Finset.erase_insert no]
    have sum : ∑ x, lost x = pairs w i := by
      rw [splitSum i, pairs]
      apply Finset.sum_congr rfl; intro x hx
      have no := (lowMem ..).mp hx
      rw [(e x no).1, (e x no).2]; split_ifs with c <;> omega
    obtain ⟨x, hx, a, c⟩ := (detects _).mp (h lost (by rw [sum]; omega)) i
    have no := (lowMem ..).mp hx
    have a' : lost x < w x := by simpa [chooseF] using a
    have c' : lost (insert i x) < w (insert i x) := by simpa [chooseF] using c
    rw [(e x no).1] at a'; rw [(e x no).2] at c'
    split_ifs at a' c' <;> omega
  · intro h lost small
    apply (detects _).mpr; intro i
    by_contra fail
    have le : pairs w i ≤ ∑ x, lost x := by
      rw [splitSum i, pairs]; apply Finset.sum_le_sum; intro x hx
      by_contra bad
      apply fail; refine ⟨x, hx, ?_, ?_⟩
      · simp only [chooseF, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp only [chooseF, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have := h i; omega

theorem flipFlip (j : Fin n) (x : W n) : flip j (flip j x) = x := by
  ext a; simp only [memFlip]; by_cases h : a = j <;> simp [h]
theorem flipComm {i b : Fin n} (hne : i ≠ b) (x : W n) : flip i (flip b x) = flip b (flip i x) := by
  ext a; simp only [memFlip]; by_cases h : a = i <;> by_cases h' : a = b <;> simp_all
theorem sumFlip (j : Fin n) (F : W n → ℕ) : ∑ x, F (flip j x) = ∑ x, F x :=
  Function.Bijective.sum_comp (Function.Involutive.bijective (flipFlip j)) F
theorem twoPairs (w : W n → ℕ) (i : Fin n) : ∑ x, min (w x) (w (flip i x)) = 2 * pairs w i := by
  rw [splitSum i, pairs, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x hx
  have no := (lowMem ..).mp hx
  have e1 : flip i x = insert i x := by simp [flip, no]
  have e2 : flip i (insert i x) = x := by simp [flip, Finset.erase_insert no]
  rw [e1, e2]; omega
theorem dom (w : W n → ℕ) (s : ℕ) (b : Fin n) (hs : ∀ x, w x + w (flip b x) = s) (i : Fin n) :
    pairs w b ≤ pairs w i := by
  by_cases hne : i = b
  · rw [hne]
  have h1 : ∑ x, (min (w x) (w (flip b x)) + min (w (flip i x)) (w (flip b (flip i x))))
      = 2 * (2 * pairs w b) := by
    have a := sumFlip i (fun x => min (w x) (w (flip b x)))
    rw [Finset.sum_add_distrib, a, twoPairs]; ring
  have h2 : ∑ x, (min (w x) (w (flip i x)) + min (w (flip b x)) (w (flip i (flip b x))))
      = 2 * (2 * pairs w i) := by
    have a := sumFlip b (fun x => min (w x) (w (flip i x)))
    rw [Finset.sum_add_distrib, a, twoPairs]; ring
  have le : ∑ x, (min (w x) (w (flip b x)) + min (w (flip i x)) (w (flip b (flip i x))))
      ≤ ∑ x, (min (w x) (w (flip i x)) + min (w (flip b x)) (w (flip i (flip b x)))) := by
    apply Finset.sum_le_sum; intro x _
    have a := hs x; have c := hs (flip i x)
    rw [flipComm hne x]
    omega
  omega

def idx (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) : Fin P :=
  row.symm ⟨x.erase b, Finset.notMem_erase b x⟩
theorem rowIdx (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) :
    (row (idx b row x)).val = x.erase b := by simp [idx]
theorem idxOf (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (j : Fin P) (x : W n)
    (h : x.erase b = (row j).val) : idx b row x = j := by
  unfold idx; apply (Equiv.symm_apply_eq row).mpr; exact Subtype.ext h
theorem memBlock (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (c : Finset (Fin P)) (x : W n) :
    ((∃ j ∈ c, (row j).val = x) ∨ (∃ j, j ∉ c ∧ inserted b (row j).val = x)) ↔
      (b ∈ x ↔ idx b row x ∉ c) := by
  by_cases hb : b ∈ x
  · simp only [hb, true_iff]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact absurd hb (row j).2
      · rwa [idxOf b row j _ (by simp [inserted, Finset.erase_insert (row j).2])]
    · intro h
      exact Or.inr ⟨_, h, by rw [rowIdx]; simp [inserted, Finset.insert_erase hb]⟩
  · simp only [hb, false_iff, not_not]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩)
      · rwa [idxOf b row j _ (by simp [Finset.erase_eq_of_notMem (row j).2])]
      · exact absurd (by simp [inserted]) hb
    · intro h
      exact Or.inl ⟨_, h, by rw [rowIdx, Finset.erase_eq_of_notMem hb]⟩
theorem rowSum (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (g : Fin P → ℕ) :
    (lows b).sum (fun x => g (idx b row x)) = ∑ j, g j := by
  apply Finset.sum_nbij' (fun x => idx b row x) (fun j => (row j).val)
  · intros; exact Finset.mem_univ _
  · intro j _; exact (lowMem ..).mpr (row j).2
  · intro x hx; rw [rowIdx]; exact Finset.erase_eq_of_notMem ((lowMem ..).mp hx)
  · intro j _; exact idxOf b row j _ (Finset.erase_eq_of_notMem (row j).2)
  · intros; rfl

noncomputable def wt (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) : ℕ :=
  (chooseF (fun i => (b ∈ x ↔ idx b row x ∉ C i)) S).card
noncomputable def cnt (C : Fin K → Finset (Fin P)) (S : Finset (Fin K)) (j : Fin P) : ℕ :=
  (chooseF (fun i => j ∈ C i) S).card
theorem idxFlip (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) :
    idx b row (flip b x) = idx b row x := by
  apply idxOf; rw [rowIdx]
  ext a; by_cases h : a = b <;> simp [memFlip, h]
theorem wtFlip (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) : wt b row C S x + wt b row C S (flip b x) = S.card := by
  unfold wt
  rw [idxFlip]
  have e : (fun i => (b ∈ flip b x ↔ idx b row x ∉ C i)) = fun i => ¬ (b ∈ x ↔ idx b row x ∉ C i) := by
    funext i; apply propext; simp only [memFlip, if_true]; tauto
  rw [e]
  unfold chooseF
  exact @Finset.card_filter_add_card_filter_not _ S _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)
theorem wtLow (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) (hb : b ∉ x) : wt b row C S x = cnt C S (idx b row x) := by
  unfold wt cnt
  apply congrArg Finset.card
  apply congrArg (fun Q => chooseF Q S)
  funext i; simp [hb]
theorem pairsB (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (A : Finset (Fin P)) (hC : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) :
    pairs (wt b row C S) b = load T A S := by
  have step : pairs (wt b row C S) b
      = (lows b).sum (fun x => (fun j => min (cnt C S j) (S.card - cnt C S j)) (idx b row x)) := by
    unfold pairs; apply Finset.sum_congr rfl; intro x hx
    have no := (lowMem ..).mp hx
    have e1 := wtLow b row C S x no
    have e2 := wtFlip b row C S x
    have e3 : flip b x = insert b x := by simp [flip, no]
    rw [e3] at e2
    dsimp only
    rw [← e1]; omega
  rw [step, rowSum b row (fun j => min (cnt C S j) (S.card - cnt C S j))]
  unfold load
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl; intro j hj
    have e : S ∩ T j = chooseF (fun i => j ∈ C i) S := by
      ext i; simp [chooseF, hT j hj]
    rw [e]; rfl
  · intro j _ hj
    have e : cnt C S j = 0 := by
      unfold cnt
      apply Finset.card_eq_zero.mpr
      ext i
      simp only [chooseF, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact hj (hC i h)
    simp [e]
theorem validWt (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (A : Finset (Fin P)) (hC : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) (D : ℕ) :
    (∀ lost : W n → ℕ, ∑ x, lost x < D →
      ∀ S' p, Has (chooseF (fun x => lost x < wt b row C S x) Finset.univ) S' p ↔ S' = Finset.univ)
    ↔ D ≤ load T A S := by
  rw [validIff, ← pairsB b row C A hC T hT S]
  exact ⟨fun h => h b, fun h i => h.trans (dom _ S.card b (wtFlip b row C S) i)⟩
theorem agreeEq (C : Fin K → Finset (Fin P)) (A : Finset (Fin P)) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) :
    (chooseF (fun j => (∀ i ∈ S, j ∈ C i) ∨ (∀ i ∈ S, j ∉ C i)) A).card = agr T A S := by
  unfold agr chooseF
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun hj => ?_
  rw [Finset.subset_iff, Finset.disjoint_left]
  simp only [hT j hj]
end PEqualNP.Outside.L_meta_60349.G
open PEqualNP.Outside.L_meta_60349 PEqualNP.GraphSeedSamples in
theorem PEqualNP.Outside.L_meta_60349 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ (k : Nat) (A : Finset (Fin P)), 4 ≤ k →
        let K := 2*k
        let balanced := fun C : Fin K → Finset (Fin P) =>
          (∀ i, C i ⊆ A) ∧ ∀ j ∈ A, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card = k
        let works := fun (C : Fin K → Finset (Fin P)) (s D : Nat) =>
          ∀ S : Finset (Fin K), S.card = s → valid D (fun x => (S.filter (fun i => x ∈ block (C i))).card)
        let num := fun s : Nat => A.card * (Finset.range (s+1)).sum
          (fun j => min j (s-j) * Nat.choose k j * Nat.choose k (s-j))
        let sharp := fun (C : Fin K → Finset (Fin P)) (s : Nat) =>
          ∃ D : Nat, works C s D ∧ D * Nat.choose K s = num s
        let agree := fun (C : Fin K → Finset (Fin P)) (T : Finset (Fin K)) =>
          (A.filter (fun j => (∀ i ∈ T, j ∈ C i) ∨ (∀ i ∈ T, j ∉ C i))).card
        let design := fun C : Fin K → Finset (Fin P) =>
          ∀ T U : Finset (Fin K), T.card = 4 → U.card = 4 → agree C T = agree C U
        (∀ C : Fin K → Finset (Fin P), balanced C →
          (∀ s D : Nat, s ≤ K → works C s D → D * Nat.choose K s ≤ num s) ∧
          (sharp C 4 ↔ design C) ∧ (sharp C (K-4) ↔ design C)) ∧
        ((∃ m : Nat, A.card = m * Nat.choose (K-1) (k-1)) →
          ∃ C : Fin K → Finset (Fin P), balanced C ∧ ∀ s : Nat, s ≤ K → sharp C s)) := by
  classical
  intro n
  intro W' bit' neg' raw' need' keeps' valid' b P row lo hi block' k A hk K balanced works num' sharp agree design
  have hkeeps (A' : Finset (G.W n)) : keeps' A' ↔ ∀ S p, G.Has A' S p ↔ S = Finset.univ := by
    unfold keeps'
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    refine iff_congr ?_ ?_
    · dsimp only [W', bit', neg', raw', need']
      generalize hl : Finset.toList _ = actual
      have eneg (i : Fin n) (x : G.W n) (h : Decidable (i∈x)) : (!(@decide (i∈x) h))=inv i x := by
        by_cases hit : i∈x <;> simp [hit,inv]
      have eb (i : Fin n) (h : ∀ x : G.W n,Decidable (i∈x)) : (fun x => @decide (i∈x) (h x))=bit i := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [bit]
      have bt (i : Fin n) : bit i=(fun x : G.W n => G.truth (i∈x)) := by
        funext x; simp only [bit,G.sameTruth]
      have eq : actual=G.L S := by
        rw [←hl]
        unfold G.L
        congr 1
        ext f
        simp only [bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.image_empty,
          Finset.notMem_empty,or_false,Finset.mem_univ,true_and,eneg,eb]
        simp only [bt,G.sameTruth]
      rw [eq]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, eneg]
      rfl
    · constructor
      · rintro ⟨h, _⟩; exact Finset.eq_univ_iff_forall.mpr h
      · rintro rfl; exact ⟨fun i => Finset.mem_univ i, by simp⟩
  have hworks (C : Fin K → Finset (Fin P)) (hCA : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
      (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (s D : ℕ) :
      works C s D ↔ ∀ S : Finset (Fin K), S.card = s → D ≤ load T A S := by
    unfold works
    apply forall_congr'; intro S
    apply imp_congr_right; intro _
    rw [← G.validWt b row C A hCA T hT S D]
    unfold valid'
    apply forall_congr'; intro lost
    apply imp_congr_right; intro _
    rw [hkeeps]
    have hw : ∀ x : G.W n, (G.chooseF (fun i => x ∈ block' (C i)) S).card = G.wt b row C S x := by
      intro x
      unfold G.wt
      apply congrArg Finset.card
      apply congrArg (fun Q => G.chooseF Q S)
      funext i
      apply propext
      simp only [W', block', lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
        true_and, G.sameInsert]
      exact G.memBlock b row (C i) x
    simp only [G.normFilter, hw]
    exact Iff.rfl
  have hagree (C : Fin K → Finset (Fin P)) (T : Fin P → Finset (Fin K))
      (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) : agree C S = agr T A S := by
    rw [← G.agreeEq C A T hT S]
    simp only [agree, G.normFilter]
  have hdesign (C : Fin K → Finset (Fin P)) (T : Fin P → Finset (Fin K))
      (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) :
      design C ↔ ∀ S U : Finset (Fin K), S.card = 4 → U.card = 4 → agr T A S = agr T A U := by
    unfold design
    simp only [hagree C T hT]
  refine And.intro (fun C hbal => ?_) ?_
  · obtain ⟨hCA, hcnt⟩ := hbal
    let T : Fin P → Finset (Fin K) := fun j => G.chooseF (fun i : Fin K => j ∈ C i) Finset.univ
    have hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i := by
      intro j _ i; simp [T, G.chooseF]
    have hTk : ∀ j ∈ A, (T j).card = k := by
      intro j hj; have := hcnt j hj; simpa only [G.normFilter] using this
    refine And.intro (fun s D hs hw => ?_) (And.intro ?_ ?_)
    · exact upper k A T hTk s D hs ((hworks C hCA T hT s D).mp hw)
    · exact (exists_congr fun D => and_congr (hworks C hCA T hT 4 D) Iff.rfl).trans
        ((sharp4 k hk A T hTk).trans (hdesign C T hT).symm)
    · exact (exists_congr fun D => and_congr (hworks C hCA T hT (K-4) D) Iff.rfl).trans
        ((sharpCo4 k hk A T hTk).trans (hdesign C T hT).symm)
  · rintro ⟨m, hm⟩
    obtain ⟨T, hTk, hall⟩ := attain k (by omega) A m hm
    let C : Fin K → Finset (Fin P) := fun i => G.chooseF (fun j => i ∈ T j) A
    have hCA : ∀ i, C i ⊆ A := fun i => by
      intro j hj; simp only [C, G.chooseF, Finset.mem_filter] at hj; exact hj.1
    have hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i := by
      intro j hj i; simp [C, G.chooseF, hj]
    refine Exists.intro C (And.intro (And.intro hCA (fun j hj => ?_)) (fun s hs => ?_))
    · rw [← hTk j hj]; apply congrArg Finset.card; ext i; simp [C, G.chooseF, hj]
    · obtain ⟨D, hD, hD2⟩ := hall s hs
      exact Exists.intro D (And.intro ((hworks C hCA T hT s D).mpr hD) hD2)
