import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_667

open Classical

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def Proper {n : ℕ} (G : Finset (Edge n)) (c : Fin n → Fin 3) : Prop :=
  ∀ e ∈ G, c e.val.1 ≠ c e.val.2

def Bank {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ F, S.card ≤ n / 3) ∧ ∀ G : Finset (Edge n),
    (∃ c, Proper G c) →
      ∃ c, Proper G c ∧ (Finset.univ.filter (fun v => c v = 2)) ∈ F

def targetW (n : ℕ) : ℕ :=
  let k := n / 3
  ((Finset.range (k - 1)).sum (fun i => n.choose (i + 1))) +
    (if n % 3 = 0 then (n - 1).choose (k - 1)
     else if n % 3 = 1 then (n - 1).choose k else n.choose k)

noncomputable def smallSets (n : ℕ) : Finset (Finset (Fin n)) :=
  let k := n / 3
  (Finset.range (k - 1)).biUnion (fun i => Finset.powersetCard (i + 1) (Finset.univ : Finset (Fin n)))

lemma mem_smallSets {n : ℕ} {S : Finset (Fin n)} :
    S ∈ smallSets n ↔ 1 ≤ S.card ∧ S.card ≤ n / 3 - 1 := by
  dsimp only [smallSets]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨i, hi, hcard⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨S.card - 1, by omega, by omega⟩

lemma card_smallSets (n : ℕ) :
    (smallSets n).card = (Finset.range (n / 3 - 1)).sum (fun i => n.choose (i + 1)) := by
  dsimp only [smallSets]
  have hdisj : (Finset.range (n / 3 - 1) : Set ℕ).PairwiseDisjoint
      (fun i => Finset.powersetCard (i + 1) (Finset.univ : Finset (Fin n))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    omega
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

noncomputable def topSets (n : ℕ) (hn : 6 ≤ n) : Finset (Finset (Fin n)) :=
  let k := n / 3
  let v0 : Fin n := ⟨0, by omega⟩
  if n % 3 = 0 then
    (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin n)).erase v0)).image (insert v0)
  else if n % 3 = 1 then
    Finset.powersetCard k ((Finset.univ : Finset (Fin n)).erase v0)
  else
    Finset.powersetCard k (Finset.univ : Finset (Fin n))

lemma mem_topSets_mod0 {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 0) {S : Finset (Fin n)} :
    S ∈ topSets n hn ↔ S.card = n / 3 ∧ (⟨0, by omega⟩ : Fin n) ∈ S := by
  let v0 : Fin n := ⟨0, by omega⟩
  dsimp only [topSets]
  rw [ite_eq_left hmod]
  simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨T, ⟨hv0, hT⟩, rfl⟩
    rw [Finset.card_insert_of_notMem hv0]
    exact ⟨by omega, Finset.mem_insert_self v0 T⟩
  · rintro ⟨hS, hv0⟩
    refine ⟨S.erase v0, ⟨by simp [v0], ?_⟩, Finset.insert_erase hv0⟩
    rw [Finset.card_erase_of_mem hv0, hS]

lemma mem_topSets_mod1 {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1) {S : Finset (Fin n)} :
    S ∈ topSets n hn ↔ S.card = n / 3 ∧ (⟨0, by omega⟩ : Fin n) ∉ S := by
  dsimp only [topSets]
  have h0 : n % 3 ≠ 0 := by omega
  rw [ite_eq_right h0, ite_eq_left hmod]
  simp only [Finset.mem_powersetCard, Finset.subset_erase, Finset.subset_univ, true_and]
  tauto

lemma mem_topSets_mod2 {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 2) {S : Finset (Fin n)} :
    S ∈ topSets n hn ↔ S.card = n / 3 := by
  dsimp only [topSets]
  have h0 : n % 3 ≠ 0 := by omega
  have h1 : n % 3 ≠ 1 := by omega
  rw [ite_eq_right h0, ite_eq_right h1]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]

lemma card_of_mem_topSets {n : ℕ} (hn : 6 ≤ n) {S : Finset (Fin n)} (hS : S ∈ topSets n hn) :
    S.card = n / 3 := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · exact ((mem_topSets_mod0 hn h0).mp hS).1
  · exact ((mem_topSets_mod1 hn h1).mp hS).1
  · exact (mem_topSets_mod2 hn h2).mp hS

lemma card_topSets (n : ℕ) (hn : 6 ≤ n) :
    (topSets n hn).card =
      if n % 3 = 0 then (n - 1).choose (n / 3 - 1)
      else if n % 3 = 1 then (n - 1).choose (n / 3)
      else n.choose (n / 3) := by
  let v0 : Fin n := ⟨0, by omega⟩
  have herase : ((Finset.univ : Finset (Fin n)).erase v0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  dsimp only [topSets]
  split_ifs with h0 h1
  · have hinj : Set.InjOn (insert v0)
        (Finset.powersetCard (n / 3 - 1) ((Finset.univ : Finset (Fin n)).erase v0) : Set (Finset (Fin n))) := by
      intro A hA B hB hab
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at hA hB
      have h1' := congrArg (fun X : Finset (Fin n) => X.erase v0) hab
      rwa [Finset.erase_insert hA.1.2, Finset.erase_insert hB.1.2] at h1'
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, herase]
  · rw [Finset.card_powersetCard, herase]
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

noncomputable def optBank (n : ℕ) (hn : 6 ≤ n) : Finset (Finset (Fin n)) :=
  smallSets n ∪ topSets n hn

lemma card_optBank (n : ℕ) (hn : 6 ≤ n) : (optBank n hn).card = targetW n := by
  have hdisj : Disjoint (smallSets n) (topSets n hn) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    have h1 := (mem_smallSets.mp hS1).2
    have h2 := card_of_mem_topSets hn hS2
    omega
  dsimp only [optBank, targetW]
  rw [Finset.card_union_of_disjoint hdisj, card_smallSets, card_topSets]

lemma proper_comp_perm {n : ℕ} {G : Finset (Edge n)} {c : Fin n → Fin 3}
    (hc : Proper G c) (π : Equiv.Perm (Fin 3)) :
    Proper G (fun v => π (c v)) := by
  intro e he h
  exact hc e he (π.injective h)

lemma filter_comp_swap {n : ℕ} (c : Fin n → Fin 3) (a : Fin 3) :
    Finset.univ.filter (fun v => Equiv.swap a 2 (c v) = 2) =
      Finset.univ.filter (fun v => c v = a) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have := congrArg (Equiv.swap a 2) h
    simpa using this
  · intro h
    rw [h, Equiv.swap_apply_left]

lemma sum_color_cards {n : ℕ} (c : Fin n → Fin 3) :
    (Finset.univ.filter (fun v => c v = 0)).card +
    (Finset.univ.filter (fun v => c v = 1)).card +
    (Finset.univ.filter (fun v => c v = 2)).card = n := by
  let C : Fin 3 → Finset (Fin n) := fun a => Finset.univ.filter (fun v => c v = a)
  have hbi : (Finset.univ : Finset (Fin n)) = (Finset.univ : Finset (Fin 3)).biUnion C := by
    ext v; simp [C]
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint C := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro v hva hvb
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
    exact hab (hva.symm.trans hvb)
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj, Fin.sum_univ_three] at hcard
  exact hcard.symm

lemma bank_optBank (n : ℕ) (hn : 6 ≤ n) : Bank (optBank n hn) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · have := (mem_smallSets.mp h1).2; omega
    · have := card_of_mem_topSets hn h2; omega
  · intro G ⟨c0, hc0⟩
    let C : Fin 3 → Finset (Fin n) := fun a => Finset.univ.filter (fun v => c0 v = a)
    have hsum : (C 0).card + (C 1).card + (C 2).card = n := sum_color_cards c0
    let v0 : Fin n := ⟨0, by omega⟩
    by_cases hempty : ∃ a : Fin 3, (C a).card = 0
    · rcases hempty with ⟨a, ha⟩
      let c1 : Fin n → Fin 3 := fun v => Equiv.swap a 2 (c0 v)
      have hc1 : Proper G c1 := proper_comp_perm hc0 (Equiv.swap a 2)
      have hno2 : ∀ v : Fin n, c1 v ≠ 2 := by
        intro v h2
        have hmem : v ∈ C a := by
          dsimp only [C]
          rw [← filter_comp_swap c0 a]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩
        have hpos : 0 < (C a).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      let c2 : Fin n → Fin 3 := fun v => if v = v0 then 2 else c1 v
      have hc2 : Proper G c2 := by
        intro e he heq
        dsimp only [c2] at heq
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.2
        split_ifs at heq with h1 h2 h2
        · exact hne (h1.trans h2.symm)
        · exact hno2 e.val.2 heq.symm
        · exact hno2 e.val.1 heq
        · exact hc1 e he heq
      have hfilt : Finset.univ.filter (fun v => c2 v = 2) = {v0} := by
        ext v
        simp only [c2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        split_ifs with hv
        · simp [hv]
        · simp [hv, hno2 v]
      refine ⟨c2, hc2, ?_⟩
      rw [hfilt]
      apply Finset.mem_union_left
      rw [mem_smallSets, Finset.card_singleton]
      omega
    · push_neg at hempty
      have hpos0 : 1 ≤ (C 0).card := Nat.one_le_iff_ne_zero.mpr (hempty 0)
      have hpos1 : 1 ≤ (C 1).card := Nat.one_le_iff_ne_zero.mpr (hempty 1)
      have hpos2 : 1 ≤ (C 2).card := Nat.one_le_iff_ne_zero.mpr (hempty 2)
      have use_color : ∀ a : Fin 3, C a ∈ optBank n hn →
          ∃ c, Proper G c ∧ (Finset.univ.filter (fun v => c v = 2)) ∈ optBank n hn := by
        intro a ha
        refine ⟨fun v => Equiv.swap a 2 (c0 v), proper_comp_perm hc0 (Equiv.swap a 2), ?_⟩
        rwa [filter_comp_swap]
      by_cases hsmall : ∃ a : Fin 3, (C a).card ≤ n / 3 - 1
      · rcases hsmall with ⟨a, ha⟩
        apply use_color a
        apply Finset.mem_union_left
        rw [mem_smallSets]
        fin_cases a <;> exact ⟨by assumption, ha⟩
      · push_neg at hsmall
        have hk0 : n / 3 ≤ (C 0).card := by have := hsmall 0; omega
        have hk1 : n / 3 ≤ (C 1).card := by have := hsmall 1; omega
        have hk2 : n / 3 ≤ (C 2).card := by have := hsmall 2; omega
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm0 | hm1 | hm2
        · apply use_color (c0 v0)
          apply Finset.mem_union_right
          rw [mem_topSets_mod0 hn hm0]
          refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, rfl⟩⟩
          rcases (show c0 v0 = 0 ∨ c0 v0 = 1 ∨ c0 v0 = 2 by omega) with h | h | h <;> (rw [h]; omega)
        · have hex : ∃ a : Fin 3, a ≠ c0 v0 ∧ (C a).card = n / 3 := by
            rcases (show c0 v0 = 0 ∨ c0 v0 = 1 ∨ c0 v0 = 2 by omega) with h | h | h
            · by_cases h1 : (C 1).card = n / 3
              · exact ⟨1, by omega, h1⟩
              · exact ⟨2, by omega, by omega⟩
            · by_cases h0 : (C 0).card = n / 3
              · exact ⟨0, by omega, h0⟩
              · exact ⟨2, by omega, by omega⟩
            · by_cases h0 : (C 0).card = n / 3
              · exact ⟨0, by omega, h0⟩
              · exact ⟨1, by omega, by omega⟩
          rcases hex with ⟨a, hne, hcard⟩
          apply use_color a
          apply Finset.mem_union_right
          rw [mem_topSets_mod1 hn hm1]
          refine ⟨hcard, ?_⟩
          intro hmem
          have := (Finset.mem_filter.mp hmem).2
          exact hne this.symm
        · have hex : ∃ a : Fin 3, (C a).card = n / 3 := by
            by_cases h0 : (C 0).card = n / 3
            · exact ⟨0, h0⟩
            · by_cases h1 : (C 1).card = n / 3
              · exact ⟨1, h1⟩
              · exact ⟨2, by omega⟩
          rcases hex with ⟨a, hcard⟩
          apply use_color a
          apply Finset.mem_union_right
          rw [mem_topSets_mod2 hn hm2]
          exact hcard

lemma tripartite_mem_F {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Bank F)
    (A B C : Finset (Fin n)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hU : A ∪ B ∪ C = Finset.univ) :
    A ∈ F ∨ B ∈ F ∨ C ∈ F := by
  let c0 : Fin n → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hc0_A : ∀ v ∈ A, c0 v = 0 := fun v hv => by simp [c0, hv]
  have hc0_B : ∀ v ∈ B, c0 v = 1 := fun v hv => by
    have hnotA : v ∉ A := Finset.disjoint_right.mp hAB hv
    simp [c0, hnotA, hv]
  have hc0_C : ∀ v ∈ C, c0 v = 2 := fun v hv => by
    have hnotA : v ∉ A := Finset.disjoint_right.mp hAC hv
    have hnotB : v ∉ B := Finset.disjoint_right.mp hBC hv
    simp [c0, hnotA, hnotB]
  let G : Finset (Edge n) := Finset.univ.filter (fun e : Edge n => c0 e.val.1 ≠ c0 e.val.2)
  have hprop0 : Proper G c0 := fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨c, hc, hmem⟩ := hF.2 G ⟨c0, hprop0⟩
  have hneq : ∀ u v : Fin n, c0 u ≠ c0 v → c u ≠ c v := by
    intro u v hne
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hc ⟨(u, v), hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    · exact (hc ⟨(v, u), hgt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩)).symm
  rcases hA with ⟨a0, ha0⟩
  rcases hB with ⟨b0, hb0⟩
  rcases hC with ⟨d0, hd0⟩
  have h01 : c a0 ≠ c b0 := hneq a0 b0 (by rw [hc0_A a0 ha0, hc0_B b0 hb0]; decide)
  have h02 : c a0 ≠ c d0 := hneq a0 d0 (by rw [hc0_A a0 ha0, hc0_C d0 hd0]; decide)
  have h12 : c b0 ≠ c d0 := hneq b0 d0 (by rw [hc0_B b0 hb0, hc0_C d0 hd0]; decide)
  have hA_eq : ∀ v ∈ A, c v = c a0 := by
    intro v hv
    have hv1 : c v ≠ c b0 := hneq v b0 (by rw [hc0_A v hv, hc0_B b0 hb0]; decide)
    have hv2 : c v ≠ c d0 := hneq v d0 (by rw [hc0_A v hv, hc0_C d0 hd0]; decide)
    omega
  have hB_eq : ∀ v ∈ B, c v = c b0 := by
    intro v hv
    have hv0 : c v ≠ c a0 := hneq v a0 (by rw [hc0_B v hv, hc0_A a0 ha0]; decide)
    have hv2 : c v ≠ c d0 := hneq v d0 (by rw [hc0_B v hv, hc0_C d0 hd0]; decide)
    omega
  have hC_eq : ∀ v ∈ C, c v = c d0 := by
    intro v hv
    have hv0 : c v ≠ c a0 := hneq v a0 (by rw [hc0_C v hv, hc0_A a0 ha0]; decide)
    have hv1 : c v ≠ c b0 := hneq v b0 (by rw [hc0_C v hv, hc0_B b0 hb0]; decide)
    omega
  have hmem_part : ∀ v : Fin n, v ∈ A ∨ v ∈ B ∨ v ∈ C := by
    intro v
    have hv : v ∈ A ∪ B ∪ C := hU.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl h1b)
    · exact Or.inr (Or.inr h2)
  have h2 : c a0 = 2 ∨ c b0 = 2 ∨ c d0 = 2 := by omega
  rcases h2 with h2a | h2b | h2c
  · left
    have hEq : Finset.univ.filter (fun v => c v = 2) = A := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hmem_part v with hv | hv | hv
      · simp [hv, hA_eq v hv, h2a]
      · have hnot : v ∉ A := Finset.disjoint_right.mp hAB hv
        simp [hnot, hB_eq v hv, ← h2a, h01.symm]
      · have hnot : v ∉ A := Finset.disjoint_right.mp hAC hv
        simp [hnot, hC_eq v hv, ← h2a, h02.symm]
    rwa [← hEq]
  · right; left
    have hEq : Finset.univ.filter (fun v => c v = 2) = B := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hmem_part v with hv | hv | hv
      · have hnot : v ∉ B := Finset.disjoint_left.mp hAB hv
        simp [hnot, hA_eq v hv, ← h2b, h01]
      · simp [hv, hB_eq v hv, h2b]
      · have hnot : v ∉ B := Finset.disjoint_right.mp hBC hv
        simp [hnot, hC_eq v hv, ← h2b, h12.symm]
    rwa [← hEq]
  · right; right
    have hEq : Finset.univ.filter (fun v => c v = 2) = C := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hmem_part v with hv | hv | hv
      · have hnot : v ∉ C := Finset.disjoint_left.mp hAC hv
        simp [hnot, hA_eq v hv, ← h2c, h02]
      · have hnot : v ∉ C := Finset.disjoint_left.mp hBC hv
        simp [hnot, hB_eq v hv, ← h2c, h12]
      · simp [hv, hC_eq v hv, h2c]
    rwa [← hEq]

lemma disjoint_pair_mem_F {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Bank F)
    (A B : Finset (Fin n)) (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) (hAB : Disjoint A B)
    (hrem : n / 3 + 1 ≤ n - (A.card + B.card)) :
    A ∈ F ∨ B ∈ F := by
  let C := (Finset.univ : Finset (Fin n)) \ (A ∪ B)
  have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
  have hC_card : C.card = n - (A.card + B.card) := by
    dsimp only [C]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hAB]
  have hC_nonempty : C.Nonempty := Finset.card_pos.mp (by omega)
  have hAC : Disjoint A C :=
    Finset.disjoint_of_subset_left Finset.subset_union_left disjoint_sdiff_self_right
  have hBC : Disjoint B C :=
    Finset.disjoint_of_subset_left Finset.subset_union_right disjoint_sdiff_self_right
  have hU : A ∪ B ∪ C = Finset.univ := Finset.union_sdiff_of_subset hsub
  rcases tripartite_mem_F hF A B C (Finset.card_pos.mp hA) (Finset.card_pos.mp hB) hC_nonempty hAB hAC hBC hU with
    h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have := hF.1 C h; omega

lemma single_mem_F {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Bank F)
    (A : Finset (Fin n)) (hA : 1 ≤ A.card) (hrem : 2 * (n / 3 + 1) ≤ n - A.card) :
    A ∈ F := by
  let R := (Finset.univ : Finset (Fin n)) \ A
  have hR_card : R.card = n - A.card := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hk_le : n / 3 + 1 ≤ R.card := by omega
  obtain ⟨B, hBR, hB_card⟩ := Finset.exists_subset_card_eq hk_le
  have hAB : Disjoint A B :=
    Finset.disjoint_of_subset_right hBR disjoint_sdiff_self_right
  have hA_card : A.card ≤ n := by
    have := Finset.card_le_univ A
    rwa [Fintype.card_fin] at this
  rcases disjoint_pair_mem_F hF A B hA (by omega) hAB (by omega) with h | h
  · exact h
  · have := hF.1 B h; omega

lemma disjoint_triple_mem_F {n : ℕ} {F : Finset (Finset (Fin n))} (hF : Bank F)
    (A B C : Finset (Fin n)) (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) (hC : 1 ≤ C.card)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsum : A.card + B.card + C.card = n) :
    A ∈ F ∨ B ∈ F ∨ C ∈ F := by
  have hU : A ∪ B ∪ C = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
    rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hAB,
      Finset.card_univ, Fintype.card_fin, hsum]
  exact tripartite_mem_F hF A B C (Finset.card_pos.mp hA) (Finset.card_pos.mp hB)
    (Finset.card_pos.mp hC) hAB hAC hBC hU

def cdist {n : ℕ} (i j : Fin n) : ℕ := (j.val + n - i.val) % n

lemma cdist_eq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    cdist i j = if i.val ≤ j.val then j.val - i.val else j.val + n - i.val := by
  dsimp only [cdist]
  have hi := i.isLt; have hj := j.isLt
  split_ifs with h
  · rw [show j.val + n - i.val = (j.val - i.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cdist_lt {n : ℕ} (hn : 0 < n) (i j : Fin n) : cdist i j < n :=
  Nat.mod_lt _ hn

def rot {n : ℕ} (hn : 0 < n) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.val + i.val) % n, Nat.mod_lt _ hn⟩
  invFun y := ⟨cdist i y, cdist_lt hn i y⟩
  left_inv x := by
    apply Fin.ext
    change ((x.val + i.val) % n + n - i.val) % n = x.val
    have hx := x.isLt; have hi := i.isLt
    by_cases h : x.val + i.val < n
    · have h1 : (x.val + i.val) % n = x.val + i.val := Nat.mod_eq_of_lt h
      rw [h1, show x.val + i.val + n - i.val = x.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : (x.val + i.val) % n = x.val + i.val - n := by
        conv_lhs => rw [show x.val + i.val = (x.val + i.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show x.val + i.val - n + n - i.val = x.val by omega, Nat.mod_eq_of_lt hx]
  right_inv y := by
    apply Fin.ext
    change (cdist i y + i.val) % n = y.val
    rw [cdist_eq hn]
    have hy := y.isLt; have hi := i.isLt
    split_ifs with h
    · rw [show y.val - i.val + i.val = y.val by omega, Nat.mod_eq_of_lt hy]
    · rw [show y.val + n - i.val + i.val = y.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]

lemma cdist_rot_self {n : ℕ} (hn : 0 < n) (i d : Fin n) :
    cdist i (rot hn d i) = d.val := by
  change ((i.val + d.val) % n + n - i.val) % n = d.val
  have hi := i.isLt; have hd := d.isLt
  by_cases h : i.val + d.val < n
  · have h1 : (i.val + d.val) % n = i.val + d.val := Nat.mod_eq_of_lt h
    rw [h1, show i.val + d.val + n - i.val = d.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have h1 : (i.val + d.val) % n = i.val + d.val - n := by
      conv_lhs => rw [show i.val + d.val = (i.val + d.val - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val + d.val - n + n - i.val = d.val by omega, Nat.mod_eq_of_lt hd]

lemma cdist_triangle {n : ℕ} (hn : 0 < n) (i j y : Fin n)
    (h : cdist i j + cdist j y < n) :
    cdist i y = cdist i j + cdist j y := by
  have hi := i.isLt; have hj := j.isLt; have hy := y.isLt
  rw [cdist_eq hn i j, cdist_eq hn j y] at h ⊢
  rw [cdist_eq hn i y]
  split_ifs at h ⊢ <;> omega

lemma cdist_add_mod {n : ℕ} (hn : 0 < n) (i j y : Fin n) :
    (cdist i j + cdist j y) % n = cdist i y := by
  have hi := i.isLt; have hj := j.isLt; have hy := y.isLt
  rw [cdist_eq hn i j, cdist_eq hn j y, cdist_eq hn i y]
  split_ifs with h1 h2 h3 h2 h3 h3
  · rw [show j.val - i.val + (y.val - j.val) = y.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
  · omega
  · rw [show j.val - i.val + (y.val + n - j.val) = (y.val - i.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show j.val - i.val + (y.val + n - j.val) = y.val + n - i.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show j.val + n - i.val + (y.val - j.val) = (y.val - i.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show j.val + n - i.val + (y.val - j.val) = y.val + n - i.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · omega
  · rw [show j.val + n - i.val + (y.val + n - j.val) = (y.val + n - i.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

noncomputable def I0 (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < m)

lemma card_I0 {n m : ℕ} (hm : m ≤ n) : (I0 n m).card = m := by
  let f : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (fun z : Fin n => z.val) h)
  have hEq : I0 n m = (Finset.univ : Finset (Fin m)).image f := by
    ext x; simp only [I0, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [hEq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

noncomputable def arc0 (n m : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (I0 n m).image σ

noncomputable def arc (n m : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  arc0 n m ((rot hn i).trans σ)

lemma card_arc0 {n m : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    (arc0 n m σ).card = m := by
  dsimp only [arc0]
  rw [Finset.card_image_of_injective _ σ.injective, card_I0 hm]

lemma card_arc {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (arc n m hn σ i).card = m :=
  card_arc0 hm ((rot hn i).trans σ)

lemma mem_arc_iff {n m : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (i v : Fin n) :
    v ∈ arc n m hn σ i ↔ cdist i (σ.symm v) < m := by
  dsimp only [arc, arc0, I0]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only [Equiv.trans_apply]
    rw [σ.symm_apply_apply]
    have h1 : (rot hn i).symm ((rot hn i) x) = x := (rot hn i).symm_apply_apply x
    have h2 := congrArg Fin.val h1
    change cdist i ((rot hn i) x) = x.val at h2
    rwa [h2]
  · intro h
    refine ⟨(rot hn i).symm (σ.symm v), h, ?_⟩
    simp [Equiv.trans_apply]

lemma disjoint_arc_of_cdist {n m1 m2 : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h1 : m1 ≤ cdist i j) (h2 : cdist i j + m2 ≤ n) :
    Disjoint (arc n m1 hn σ i) (arc n m2 hn σ j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_arc_iff] at hvi hvj
  have htri := cdist_triangle hn i j (σ.symm v) (by omega)
  omega

lemma exists_perm_image_I0 {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) :
    ∃ τ : Equiv.Perm (Fin n), (I0 n m).image τ = S := by
  let A := I0 n m
  have hA : A.card = m := card_I0 hm
  have hAc : (Finset.univ \ A).card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hA]
  have hSc : (Finset.univ \ S).card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let e1 : ↥A ≃ ↥S :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let e2 : ↥(Finset.univ \ A) ≃ ↥(Finset.univ \ S) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hAc)).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hSc)).symm
  let toF : Fin n → Fin n := fun x =>
    if hx : x ∈ A then (e1 ⟨x, hx⟩).val
    else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val
  let invF : Fin n → Fin n := fun y =>
    if hy : y ∈ S then (e1.symm ⟨y, hy⟩).val
    else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).val
  have hleft : Function.LeftInverse invF toF := by
    intro x; dsimp only [toF, invF]
    by_cases hx : x ∈ A
    · have hy : (e1 ⟨x, hx⟩).val ∈ S := (e1 ⟨x, hx⟩).2
      simp [hx, hy]
    · have hy : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).val ∉ S :=
        (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      simp [hx, hy]
  have hright : Function.RightInverse invF toF := by
    intro y; dsimp only [toF, invF]
    by_cases hy : y ∈ S
    · have hx : (e1.symm ⟨y, hy⟩).val ∈ A := (e1.symm ⟨y, hy⟩).2
      simp [hy, hx]
    · have hx : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).val ∉ A :=
        (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      simp [hy, hx]
  let τ : Equiv.Perm (Fin n) := ⟨toF, invF, hleft, hright⟩
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change toF x ∈ S
    dsimp only [toF]
    rw [dif_pos hx]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨invF y, ?_, hright y⟩
    dsimp only [invF]
    rw [dif_pos hy]
    exact (e1.symm ⟨y, hy⟩).2

lemma card_filter_arc0_eq {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = S)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = I0 n m)).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_image_I0 hm S hS
  have himg : ∀ σ : Equiv.Perm (Fin n), arc0 n m (σ.trans τ) = (arc0 n m σ).image τ := by
    intro σ; ext y; simp [arc0]
  have himg_symm : ∀ σ : Equiv.Perm (Fin n), arc0 n m (σ.trans τ.symm) = (arc0 n m σ).image τ.symm := by
    intro σ; ext y; simp [arc0]
  refine Finset.card_bij (fun σ _ => σ.trans τ.symm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [himg_symm, hσ, ← hτ]
    ext y
    simp only [Finset.mem_image]
    exact ⟨fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ => by rw [← hzy, ← hxz, τ.symm_apply_apply]; exact hx,
      fun hy => ⟨τ y, ⟨y, hy, rfl⟩, τ.symm_apply_apply y⟩⟩
  · intro σ1 _ σ2 _ heq
    apply Equiv.ext; intro x
    have h1 := congrArg (fun π : Equiv.Perm (Fin n) => τ (π x)) heq
    simpa [Equiv.trans_apply] using h1
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨σ.trans τ, ?_, ?_⟩
    · rw [himg, hσ, hτ]
    · apply Equiv.ext; intro x; simp [Equiv.trans_apply]

lemma card_filter_arc0_mem {n m : ℕ} (hm : m ≤ n) (H : Finset (Finset (Fin n)))
    (hH : ∀ S ∈ H, S.card = m) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ ∈ H)).card =
      H.card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = I0 n m)).card := by
  have hbi : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ ∈ H) =
      H.biUnion (fun S => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = S)) := by
    ext σ; simp
  have hdisj : (H : Set (Finset (Fin n))).PairwiseDisjoint
      (fun S => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = S)) := by
    intro S1 _ S2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hcongr : ∑ S ∈ H, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = S)).card =
      ∑ _S ∈ H, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = I0 n m)).card :=
    Finset.sum_congr rfl (fun S hS => card_filter_arc0_eq hm S (hH S hS))
  rw [hcongr, Finset.sum_const, smul_eq_mul]

lemma choose_mul_card_arc0_I0 (n m : ℕ) (hm : m ≤ n) :
    n.choose m * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = I0 n m)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  let P := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hP_card : P.card = n.choose m := by
    dsimp only [P]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP_mem : ∀ S ∈ P, S.card = m := fun S hS => (Finset.mem_powersetCard.mp hS).2
  have hall : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ ∈ P) = Finset.univ := by
    ext σ
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, card_arc0 hm σ]
  have h1 := card_filter_arc0_mem hm P hP_mem
  rw [hall, Finset.card_univ, hP_card] at h1
  exact h1.symm

lemma double_count_arc {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (H : Finset (Finset (Fin n)))
    (hH : ∀ S ∈ H, S.card = m) :
    n.choose m * ∑ σ : Equiv.Perm (Fin n),
        ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => arc n m hn σ i ∈ H)).card =
      n * Fintype.card (Equiv.Perm (Fin n)) * H.card := by
  set K := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc0 n m σ = I0 n m)).card
  have hswap : ∑ σ : Equiv.Perm (Fin n),
        ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => arc n m hn σ i ∈ H)).card =
      ∑ i : Fin n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc n m hn σ i ∈ H)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hi_eq : ∀ i : Fin n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => arc n m hn σ i ∈ H)).card = H.card * K := by
    intro i
    rw [← card_filter_arc0_mem hm H hH]
    refine Finset.card_bij (fun σ _ => (rot hn i).trans σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ
    · intro σ1 _ σ2 _ heq
      apply Equiv.ext; intro x
      have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π ((rot hn i).symm x)) heq
      simpa [Equiv.trans_apply] using h1
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨(rot hn i).symm.trans τ, ?_, ?_⟩
      · dsimp only [arc]
        have heq : (rot hn i).trans ((rot hn i).symm.trans τ) = τ := by
          apply Equiv.ext; intro x; simp [Equiv.trans_apply]
        rwa [heq]
      · apply Equiv.ext; intro x; simp [Equiv.trans_apply]
  rw [hswap, Finset.sum_congr rfl (fun i _ => hi_eq i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  calc n.choose m * (n * (H.card * K))
      = n * H.card * (n.choose m * K) := by ring
    _ = n * H.card * Fintype.card (Equiv.Perm (Fin n)) := by rw [choose_mul_card_arc0_I0 n m hm]
    _ = n * Fintype.card (Equiv.Perm (Fin n)) * H.card := by ring

lemma sum_rot_indicator {n : ℕ} (hn : 0 < n) (d : Fin n) (I : Finset (Fin n)) :
    ∑ i : Fin n, (if rot hn d i ∈ I then 1 else 0) = I.card := by
  have h1 : ∑ i : Fin n, (if rot hn d i ∈ I then 1 else 0) =
      ∑ j : Fin n, (if j ∈ I then 1 else 0) :=
    Fintype.sum_equiv (rot hn d)
      (fun i => if rot hn d i ∈ I then 1 else 0)
      (fun j => if j ∈ I then 1 else 0)
      (fun _ => rfl)
  rw [h1, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma card_I_le_k_mod1 {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 1)
    (O : Finset (Finset (Fin n))) (hO : ∀ A ∈ O, ∀ B ∈ O, ¬Disjoint A B)
    (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => arc n (n / 3) (by omega) σ i ∈ O)).card ≤ n / 3 := by
  set k := n / 3
  have hn0 : 0 < n := by omega
  set I := (Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ O)
  let d1 : Fin n := ⟨k, by omega⟩
  let d2 : Fin n := ⟨2 * k, by omega⟩
  have hstep : ∀ i : Fin n,
      (if i ∈ I then 1 else 0) + (if rot hn0 d1 i ∈ I then 1 else 0) + (if rot hn0 d2 i ∈ I then 1 else 0) ≤ 1 := by
    intro i
    have hd01 : cdist i (rot hn0 d1 i) = k := cdist_rot_self hn0 i d1
    have hd02 : cdist i (rot hn0 d2 i) = 2 * k := cdist_rot_self hn0 i d2
    have hd12 : cdist (rot hn0 d1 i) (rot hn0 d2 i) = k := by
      have hadd := cdist_add_mod hn0 i (rot hn0 d1 i) (rot hn0 d2 i)
      have hlt : cdist (rot hn0 d1 i) (rot hn0 d2 i) < n := cdist_lt hn0 _ _
      rw [hd01, hd02] at hadd
      by_cases hlt2 : k + cdist (rot hn0 d1 i) (rot hn0 d2 i) < n
      · rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
      · have hmod2 : (k + cdist (rot hn0 d1 i) (rot hn0 d2 i)) % n =
            k + cdist (rot hn0 d1 i) (rot hn0 d2 i) - n := by
          conv_lhs => rw [show k + cdist (rot hn0 d1 i) (rot hn0 d2 i) =
            (k + cdist (rot hn0 d1 i) (rot hn0 d2 i) - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod2] at hadd; omega
    have hdisj01 : Disjoint (arc n k hn0 σ i) (arc n k hn0 σ (rot hn0 d1 i)) :=
      disjoint_arc_of_cdist hn0 σ i (rot hn0 d1 i) (by omega) (by omega)
    have hdisj02 : Disjoint (arc n k hn0 σ i) (arc n k hn0 σ (rot hn0 d2 i)) :=
      disjoint_arc_of_cdist hn0 σ i (rot hn0 d2 i) (by omega) (by omega)
    have hdisj12 : Disjoint (arc n k hn0 σ (rot hn0 d1 i)) (arc n k hn0 σ (rot hn0 d2 i)) :=
      disjoint_arc_of_cdist hn0 σ (rot hn0 d1 i) (rot hn0 d2 i) (by omega) (by omega)
    by_cases h0 : i ∈ I <;> by_cases h1 : rot hn0 d1 i ∈ I <;> by_cases h2 : rot hn0 d2 i ∈ I
    · exfalso
      exact hO _ (Finset.mem_filter.mp h0).2 _ (Finset.mem_filter.mp h1).2 hdisj01
    · exfalso
      exact hO _ (Finset.mem_filter.mp h0).2 _ (Finset.mem_filter.mp h1).2 hdisj01
    · exfalso
      exact hO _ (Finset.mem_filter.mp h0).2 _ (Finset.mem_filter.mp h2).2 hdisj02
    · simp [h0, h1, h2]
    · exfalso
      exact hO _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2 hdisj12
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hstep i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h0_eq : ∑ i : Fin n, (if i ∈ I then 1 else 0) = I.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1_eq := sum_rot_indicator hn0 d1 I
  have h2_eq := sum_rot_indicator hn0 d2 I
  have hR_eq : ∑ _i : Fin n, 1 = n := by simp
  rw [h0_eq, h1_eq, h2_eq, hR_eq] at hsum
  omega

lemma card_I_sum_le_2k_mod0 {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 0)
    (O1 O2 : Finset (Finset (Fin n)))
    (h11 : ∀ A ∈ O1, ∀ B ∈ O1, ¬Disjoint A B)
    (h12 : ∀ A ∈ O1, ∀ B ∈ O2, ¬Disjoint A B)
    (h222 : ∀ A ∈ O2, ∀ B ∈ O2, ∀ C ∈ O2, ¬(Disjoint A B ∧ Disjoint A C ∧ Disjoint B C))
    (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => arc n (n / 3 - 1) (by omega) σ i ∈ O1)).card +
    ((Finset.univ : Finset (Fin n)).filter (fun i => arc n (n / 3) (by omega) σ i ∈ O2)).card ≤ 2 * (n / 3) := by
  set k := n / 3
  have hn0 : 0 < n := by omega
  set I1 := (Finset.univ : Finset (Fin n)).filter (fun i => arc n (k - 1) hn0 σ i ∈ O1)
  set I2 := (Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ O2)
  by_cases hI1 : I1.Nonempty
  · rcases hI1 with ⟨r, hr⟩
    have hno_gap : ∀ a ∈ I1, ∀ b ∈ I1, ¬(k - 1 ≤ cdist a b ∧ cdist a b ≤ 2 * k + 1) := by
      intro a ha b hb ⟨h1, h2⟩
      have hdisj := disjoint_arc_of_cdist (m1 := k - 1) (m2 := k - 1) hn0 σ a b h1 (by omega)
      exact h11 _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 hdisj
    let dk1 : Fin n := ⟨k - 1, by omega⟩
    let orig : Fin n := rot hn0 dk1 r
    have hdist_ro : cdist r orig = k - 1 := cdist_rot_self hn0 r dk1
    have horig_ge : ∀ i ∈ I1, k + 3 ≤ cdist orig i := by
      intro i hi
      have hadd := cdist_add_mod hn0 r orig i
      have hlt : cdist orig i < n := cdist_lt hn0 orig i
      rw [hdist_ro] at hadd
      by_contra hlt_k3
      have hle : k - 1 + cdist orig i ≤ 2 * k + 1 := by omega
      have hmod_eq : (k - 1 + cdist orig i) % n = k - 1 + cdist orig i :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod_eq] at hadd
      exact hno_gap r hr i hi ⟨by omega, by omega⟩
    let D := I1.image (cdist orig)
    have hD_ne : D.Nonempty := ⟨cdist orig r, Finset.mem_image_of_mem _ hr⟩
    let m0 := D.min' hD_ne
    have hm0_mem : m0 ∈ D := Finset.min'_mem D hD_ne
    obtain ⟨i0, hi0, hi0_eq⟩ := Finset.mem_image.mp hm0_mem
    have hi0_min : ∀ i ∈ I1, cdist orig i0 ≤ cdist orig i := by
      intro i hi
      rw [hi0_eq]
      exact Finset.min'_le D (cdist orig i) (Finset.mem_image_of_mem _ hi)
    have hi0_dist : ∀ i ∈ I1, cdist i0 i ≤ k - 2 := by
      intro i hi
      have hmin := hi0_min i hi
      have hge0 := horig_ge i0 hi0
      have hlt_i := cdist_lt hn0 orig i
      have hadd := cdist_add_mod hn0 orig i0 i
      have hlt0i := cdist_lt hn0 i0 i
      have hdiff : cdist i0 i = cdist orig i - cdist orig i0 := by
        by_cases hlt2 : cdist orig i0 + cdist i0 i < n
        · rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
        · have hmod2 : (cdist orig i0 + cdist i0 i) % n = cdist orig i0 + cdist i0 i - n := by
            conv_lhs => rw [show cdist orig i0 + cdist i0 i = (cdist orig i0 + cdist i0 i - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod2] at hadd; omega
      have hng := hno_gap i0 hi0 i hi
      omega
    let d2k : Fin n := ⟨2 * k, by omega⟩
    let U1 := I1.image (rot hn0 d2k)
    have hU1_card : U1.card = I1.card :=
      Finset.card_image_of_injective _ (rot hn0 d2k).injective
    have hU1_sub : U1 ⊆ Finset.univ \ I2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hx2 => ?_⟩
      have hd : cdist i (rot hn0 d2k i) = 2 * k := cdist_rot_self hn0 i d2k
      have hdisj := disjoint_arc_of_cdist (m1 := k - 1) (m2 := k) hn0 σ i (rot hn0 d2k i) (by omega) (by omega)
      exact h12 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hx2).2 hdisj
    have hU1_dist : ∀ x ∈ U1, 2 * k ≤ cdist i0 x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hd1 := hi0_dist i hi
      have hd2 : cdist i (rot hn0 d2k i) = 2 * k := cdist_rot_self hn0 i d2k
      have htri := cdist_triangle hn0 i0 i (rot hn0 d2k i) (by omega)
      omega
    let f2 : ℕ → Fin n := fun t => rot hn0 ⟨k - 1 + t % (k + 1), by
      have : t % (k + 1) < k + 1 := Nat.mod_lt t (by omega)
      omega⟩ i0
    have hf2_dist : ∀ t ∈ Finset.range (k + 1), cdist i0 (f2 t) = k - 1 + t := by
      intro t ht
      have hlt : t < k + 1 := Finset.mem_range.mp ht
      dsimp only [f2]
      rw [cdist_rot_self hn0 i0]
      dsimp only
      rw [Nat.mod_eq_of_lt hlt]
    let U2 := (Finset.range (k + 1)).image f2
    have hU2_card : U2.card = k + 1 := by
      have hinj : Set.InjOn f2 (Finset.range (k + 1) : Set ℕ) := by
        intro t1 ht1 t2 ht2 heq
        have h1 := hf2_dist t1 ht1
        have h2 := hf2_dist t2 ht2
        rw [heq] at h1
        omega
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hU2_sub : U2 ⊆ Finset.univ \ I2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hy2 => ?_⟩
      have hd := hf2_dist t ht
      have hlt := Finset.mem_range.mp ht
      have hdisj := disjoint_arc_of_cdist (m1 := k - 1) (m2 := k) hn0 σ i0 (f2 t) (by omega) (by omega)
      exact h12 _ (Finset.mem_filter.mp hi0).2 _ (Finset.mem_filter.mp hy2).2 hdisj
    have hdisj_U12 : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hd1 := hU1_dist x hx1
      rcases Finset.mem_image.mp hx2 with ⟨t, ht, rfl⟩
      have hd2 := hf2_dist t ht
      have hlt := Finset.mem_range.mp ht
      omega
    have hunion_sub : U1 ∪ U2 ⊆ Finset.univ \ I2 := Finset.union_subset hU1_sub hU2_sub
    have hcard_le := Finset.card_le_card hunion_sub
    have hI2_le : I2.card ≤ n := by
      have := Finset.card_le_univ I2; rwa [Fintype.card_fin] at this
    rw [Finset.card_union_of_disjoint hdisj_U12, hU1_card, hU2_card,
      Finset.card_sdiff_of_subset (Finset.subset_univ I2), Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hI1
    have hI1_card : I1.card = 0 := by rw [hI1, Finset.card_empty]
    let d1 : Fin n := ⟨k, by omega⟩
    let d2 : Fin n := ⟨2 * k, by omega⟩
    have hstep : ∀ i : Fin n,
        (if i ∈ I2 then 1 else 0) + (if rot hn0 d1 i ∈ I2 then 1 else 0) + (if rot hn0 d2 i ∈ I2 then 1 else 0) ≤ 2 := by
      intro i
      have hd01 : cdist i (rot hn0 d1 i) = k := cdist_rot_self hn0 i d1
      have hd02 : cdist i (rot hn0 d2 i) = 2 * k := cdist_rot_self hn0 i d2
      have hd12 : cdist (rot hn0 d1 i) (rot hn0 d2 i) = k := by
        have hadd := cdist_add_mod hn0 i (rot hn0 d1 i) (rot hn0 d2 i)
        have hlt : cdist (rot hn0 d1 i) (rot hn0 d2 i) < n := cdist_lt hn0 _ _
        rw [hd01, hd02] at hadd
        by_cases hlt2 : k + cdist (rot hn0 d1 i) (rot hn0 d2 i) < n
        · rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
        · have hmod2 : (k + cdist (rot hn0 d1 i) (rot hn0 d2 i)) % n =
              k + cdist (rot hn0 d1 i) (rot hn0 d2 i) - n := by
            conv_lhs => rw [show k + cdist (rot hn0 d1 i) (rot hn0 d2 i) =
              (k + cdist (rot hn0 d1 i) (rot hn0 d2 i) - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod2] at hadd; omega
      have hdisj01 : Disjoint (arc n k hn0 σ i) (arc n k hn0 σ (rot hn0 d1 i)) :=
        disjoint_arc_of_cdist hn0 σ i (rot hn0 d1 i) (by omega) (by omega)
      have hdisj02 : Disjoint (arc n k hn0 σ i) (arc n k hn0 σ (rot hn0 d2 i)) :=
        disjoint_arc_of_cdist hn0 σ i (rot hn0 d2 i) (by omega) (by omega)
      have hdisj12 : Disjoint (arc n k hn0 σ (rot hn0 d1 i)) (arc n k hn0 σ (rot hn0 d2 i)) :=
        disjoint_arc_of_cdist hn0 σ (rot hn0 d1 i) (rot hn0 d2 i) (by omega) (by omega)
      by_cases h0 : i ∈ I2 <;> by_cases h1 : rot hn0 d1 i ∈ I2 <;> by_cases h2 : rot hn0 d2 i ∈ I2
      · exfalso
        exact h222 _ (Finset.mem_filter.mp h0).2 _ (Finset.mem_filter.mp h1).2
          _ (Finset.mem_filter.mp h2).2 ⟨hdisj01, hdisj02, hdisj12⟩
      all_goals simp [h0, h1, h2]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hstep i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have h0_eq : ∑ i : Fin n, (if i ∈ I2 then 1 else 0) = I2.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h1_eq := sum_rot_indicator hn0 d1 I2
    have h2_eq := sum_rot_indicator hn0 d2 I2
    have hR_eq : ∑ _i : Fin n, 2 = 2 * n := by simp [mul_comm]
    rw [h0_eq, h1_eq, h2_eq, hR_eq] at hsum
    omega

lemma absorb_choose (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial hkn
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hsub] at h1
    have hf1 : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show n - 1 + 1 = n by omega]
    have hf2 : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      rw [show k - 1 + 1 = k by omega]
    set D := (k - 1).factorial * (n - k).factorial
    have hD : 0 < D := by positivity
    have hmul : (n * (n - 1).choose (k - 1)) * D = (n.choose k * k) * D := by
      calc (n * (n - 1).choose (k - 1)) * D
          = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) := by dsimp only [D]; ring
        _ = n * (n - 1).factorial := by rw [h1]
        _ = n.factorial := hf1.symm
        _ = n.choose k * k.factorial * (n - k).factorial := h2.symm
        _ = (n.choose k * k) * D := by rw [hf2]; dsimp only [D]; ring
    exact Nat.eq_of_mul_eq_mul_right hD hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma pascal_choose (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).choose (k - 1) + (n - 1).choose k = n.choose k := by
  have h := (Nat.choose_succ_succ (n - 1) (k - 1)).symm
  change (n - 1).choose (k - 1) + (n - 1).choose (k - 1 + 1) = (n - 1 + 1).choose (k - 1 + 1) at h
  have h1 : n - 1 + 1 = n := by omega
  have h2 : k - 1 + 1 = k := by omega
  rwa [h1, h2] at h

lemma choose_pred_le_choose (n k : ℕ) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    n.choose (k - 1) ≤ n.choose k := by
  have h := Nat.choose_succ_right_eq n (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  rw [h1] at h
  have hle : n.choose (k - 1) * k ≤ n.choose (k - 1) * (n - (k - 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← h] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega)

lemma le_card_of_bank (n : ℕ) (hn : 6 ≤ n) (F : Finset (Finset (Fin n))) (hF : Bank F) :
    targetW n ≤ F.card := by
  set k := n / 3
  have hn0 : 0 < n := by omega
  have hk2 : 2 ≤ k := by omega
  have hfac_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_pos n
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm0 | hm1 | hm2
  · let Small0 : Finset (Finset (Fin n)) :=
      (Finset.range (k - 2)).biUnion (fun i => Finset.powersetCard (i + 1) (Finset.univ : Finset (Fin n)))
    have hSmall0_card : Small0.card = (Finset.range (k - 2)).sum (fun i => n.choose (i + 1)) := by
      dsimp only [Small0]
      have hdisj : (Finset.range (k - 2) : Set ℕ).PairwiseDisjoint
          (fun i => Finset.powersetCard (i + 1) (Finset.univ : Finset (Fin n))) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro S hSi hSj
        have hi := (Finset.mem_powersetCard.mp hSi).2
        have hj := (Finset.mem_powersetCard.mp hSj).2
        omega
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hSmall0_mem : ∀ S ∈ Small0, 1 ≤ S.card ∧ S.card ≤ k - 2 := by
      intro S hS
      simp only [Small0, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hS
      rcases hS with ⟨i, hi, hcard⟩; omega
    have hSmall0_sub : Small0 ⊆ F := by
      intro S hS
      have ⟨h1, h2⟩ := hSmall0_mem S hS
      exact single_mem_F hF S h1 (by omega)
    let P1 := Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n))
    let H1 := P1 ∩ F
    let O1 := P1 \ F
    let P2 := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    let H2 := P2 ∩ F
    let O2 := P2 \ F
    have hP1_card : P1.card = n.choose (k - 1) := by
      dsimp only [P1]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hP2_card : P2.card = n.choose k := by
      dsimp only [P2]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hH1_O1 : H1.card + O1.card = n.choose (k - 1) := by
      rw [← hP1_card]; exact Finset.card_inter_add_card_sdiff P1 F
    have hH2_O2 : H2.card + O2.card = n.choose k := by
      rw [← hP2_card]; exact Finset.card_inter_add_card_sdiff P2 F
    have hdisj_S1 : Disjoint Small0 H1 := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hc1 := (hSmall0_mem S hS1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hS2).1).2
      omega
    have hdisj_S2 : Disjoint Small0 H2 := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hc1 := (hSmall0_mem S hS1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hS2).1).2
      omega
    have hdisj_12 : Disjoint H1 H2 := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hS1).1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hS2).1).2
      omega
    have hunion_sub : Small0 ∪ H1 ∪ H2 ⊆ F :=
      Finset.union_subset (Finset.union_subset hSmall0_sub Finset.inter_subset_right) Finset.inter_subset_right
    have hF_ge : Small0.card + H1.card + H2.card ≤ F.card := by
      have hle := Finset.card_le_card hunion_sub
      have hd12 : Disjoint (Small0 ∪ H1) H2 := Finset.disjoint_union_left.mpr ⟨hdisj_S2, hdisj_12⟩
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hdisj_S1] at hle
      exact hle
    have hO1_card_mem : ∀ S ∈ O1, S.card = k - 1 :=
      fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
    have hO2_card_mem : ∀ S ∈ O2, S.card = k :=
      fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
    have h11 : ∀ A ∈ O1, ∀ B ∈ O1, ¬Disjoint A B := by
      intro A hA B hB hAB
      have hcA := hO1_card_mem A hA; have hcB := hO1_card_mem B hB
      rcases disjoint_pair_mem_F hF A B (by omega) (by omega) hAB (by omega) with h | h
      · exact (Finset.mem_sdiff.mp hA).2 h
      · exact (Finset.mem_sdiff.mp hB).2 h
    have h12 : ∀ A ∈ O1, ∀ B ∈ O2, ¬Disjoint A B := by
      intro A hA B hB hAB
      have hcA := hO1_card_mem A hA; have hcB := hO2_card_mem B hB
      rcases disjoint_pair_mem_F hF A B (by omega) (by omega) hAB (by omega) with h | h
      · exact (Finset.mem_sdiff.mp hA).2 h
      · exact (Finset.mem_sdiff.mp hB).2 h
    have h222 : ∀ A ∈ O2, ∀ B ∈ O2, ∀ C ∈ O2, ¬(Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) := by
      intro A hA B hB C hC ⟨hAB, hAC, hBC⟩
      have hcA := hO2_card_mem A hA; have hcB := hO2_card_mem B hB; have hcC := hO2_card_mem C hC
      rcases disjoint_triple_mem_F hF A B C (by omega) (by omega) (by omega) hAB hAC hBC (by omega) with
        h | h | h
      · exact (Finset.mem_sdiff.mp hA).2 h
      · exact (Finset.mem_sdiff.mp hB).2 h
      · exact (Finset.mem_sdiff.mp hC).2 h
    have hdbl1 := double_count_arc hn0 (show k - 1 ≤ n by omega) O1 hO1_card_mem
    have hdbl2 := double_count_arc hn0 (show k ≤ n by omega) O2 hO2_card_mem
    let c1 : Equiv.Perm (Fin n) → ℕ :=
      fun σ => ((Finset.univ : Finset (Fin n)).filter (fun i => arc n (k - 1) hn0 σ i ∈ O1)).card
    let c2 : Equiv.Perm (Fin n) → ℕ :=
      fun σ => ((Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ O2)).card
    have hsum_2k : ∑ σ : Equiv.Perm (Fin n), (c1 σ + c2 σ) ≤ Fintype.card (Equiv.Perm (Fin n)) * (2 * k) := by
      calc ∑ σ : Equiv.Perm (Fin n), (c1 σ + c2 σ)
          ≤ ∑ _σ : Equiv.Perm (Fin n), (2 * k) :=
            Finset.sum_le_sum (fun σ _ => card_I_sum_le_2k_mod0 hn hm0 O1 O2 h11 h12 h222 σ)
        _ = Fintype.card (Equiv.Perm (Fin n)) * (2 * k) := by simp
    rw [Finset.sum_add_distrib] at hsum_2k
    have hch_le : n.choose (k - 1) ≤ n.choose k := choose_pred_le_choose n k (by omega) (by omega)
    have hO1_bound : n * Fintype.card (Equiv.Perm (Fin n)) * O1.card ≤
        n.choose k * ∑ σ : Equiv.Perm (Fin n), c1 σ := by
      rw [← hdbl1]
      exact Nat.mul_le_mul_right _ hch_le
    have hO12_bound : n * Fintype.card (Equiv.Perm (Fin n)) * (O1.card + O2.card) ≤
        n.choose k * (Fintype.card (Equiv.Perm (Fin n)) * (2 * k)) := by
      calc n * Fintype.card (Equiv.Perm (Fin n)) * (O1.card + O2.card)
          = n * Fintype.card (Equiv.Perm (Fin n)) * O1.card +
            n * Fintype.card (Equiv.Perm (Fin n)) * O2.card := by ring
        _ ≤ n.choose k * (∑ σ : Equiv.Perm (Fin n), c1 σ) +
            n.choose k * (∑ σ : Equiv.Perm (Fin n), c2 σ) := by
              rw [← hdbl2]; exact add_le_add hO1_bound (le_refl _)
        _ = n.choose k * ((∑ σ : Equiv.Perm (Fin n), c1 σ) + (∑ σ : Equiv.Perm (Fin n), c2 σ)) := by ring
        _ ≤ n.choose k * (Fintype.card (Equiv.Perm (Fin n)) * (2 * k)) :=
              Nat.mul_le_mul_left _ hsum_2k
    have habs := absorb_choose n k (by omega) (by omega)
    have hn_3k : n = 3 * k := by omega
    have h3_choose : n.choose k = 3 * (n - 1).choose (k - 1) := by
      have h1 : 3 * (n - 1).choose (k - 1) * k = n.choose k * k := by
        calc 3 * (n - 1).choose (k - 1) * k = (3 * k) * (n - 1).choose (k - 1) := by ring
          _ = n * (n - 1).choose (k - 1) := by rw [← hn_3k]
          _ = n.choose k * k := habs
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1.symm
    have hO12_le : O1.card + O2.card ≤ 2 * (n - 1).choose (k - 1) := by
      have hmul : (O1.card + O2.card) * (n * Fintype.card (Equiv.Perm (Fin n))) ≤
          (2 * (n - 1).choose (k - 1)) * (n * Fintype.card (Equiv.Perm (Fin n))) := by
        calc (O1.card + O2.card) * (n * Fintype.card (Equiv.Perm (Fin n)))
            = n * Fintype.card (Equiv.Perm (Fin n)) * (O1.card + O2.card) := by ring
          _ ≤ n.choose k * (Fintype.card (Equiv.Perm (Fin n)) * (2 * k)) := hO12_bound
          _ = 2 * (n.choose k * k) * Fintype.card (Equiv.Perm (Fin n)) := by ring
          _ = 2 * (n * (n - 1).choose (k - 1)) * Fintype.card (Equiv.Perm (Fin n)) := by rw [← habs]
          _ = (2 * (n - 1).choose (k - 1)) * (n * Fintype.card (Equiv.Perm (Fin n))) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hn0 hfac_pos)
    have hrange_split : (Finset.range (k - 1)).sum (fun i => n.choose (i + 1)) =
        Small0.card + n.choose (k - 1) := by
      rw [hSmall0_card]
      have hk_eq : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]
      rw [show k - 2 + 1 = k - 1 by omega]
    change ((Finset.range (k - 1)).sum (fun i => n.choose (i + 1))) +
      (if n % 3 = 0 then (n - 1).choose (k - 1)
       else if n % 3 = 1 then (n - 1).choose k else n.choose k) ≤ F.card
    rw [ite_eq_left hm0, hrange_split]
    omega
  · have hSmall_sub : smallSets n ⊆ F := by
      intro S hS
      have ⟨h1, h2⟩ := mem_smallSets.mp hS
      exact single_mem_F hF S h1 (by omega)
    let Pk := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    let Hk := Pk ∩ F
    let Ok := Pk \ F
    have hPk_card : Pk.card = n.choose k := by
      dsimp only [Pk]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hHk_Ok : Hk.card + Ok.card = n.choose k := by
      rw [← hPk_card]; exact Finset.card_inter_add_card_sdiff Pk F
    have hdisj : Disjoint (smallSets n) Hk := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hc1 := (mem_smallSets.mp hS1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp hS2).1).2
      omega
    have hunion_sub : smallSets n ∪ Hk ⊆ F := Finset.union_subset hSmall_sub Finset.inter_subset_right
    have hF_ge : (smallSets n).card + Hk.card ≤ F.card := by
      have hle := Finset.card_le_card hunion_sub
      rwa [Finset.card_union_of_disjoint hdisj] at hle
    have hOk_card_mem : ∀ S ∈ Ok, S.card = k :=
      fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
    have hO_disj : ∀ A ∈ Ok, ∀ B ∈ Ok, ¬Disjoint A B := by
      intro A hA B hB hAB
      have hcA := hOk_card_mem A hA; have hcB := hOk_card_mem B hB
      rcases disjoint_pair_mem_F hF A B (by omega) (by omega) hAB (by omega) with h | h
      · exact (Finset.mem_sdiff.mp hA).2 h
      · exact (Finset.mem_sdiff.mp hB).2 h
    have hdbl := double_count_arc hn0 (show k ≤ n by omega) Ok hOk_card_mem
    have hsum_k : ∑ σ : Equiv.Perm (Fin n),
        ((Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ Ok)).card ≤
        Fintype.card (Equiv.Perm (Fin n)) * k := by
      calc ∑ σ : Equiv.Perm (Fin n),
            ((Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ Ok)).card
          ≤ ∑ _σ : Equiv.Perm (Fin n), k :=
            Finset.sum_le_sum (fun σ _ => card_I_le_k_mod1 hn hm1 Ok hO_disj σ)
        _ = Fintype.card (Equiv.Perm (Fin n)) * k := by simp
    have habs := absorb_choose n k (by omega) (by omega)
    have hOk_le : Ok.card ≤ (n - 1).choose (k - 1) := by
      have hmul : Ok.card * (n * Fintype.card (Equiv.Perm (Fin n))) ≤
          (n - 1).choose (k - 1) * (n * Fintype.card (Equiv.Perm (Fin n))) := by
        calc Ok.card * (n * Fintype.card (Equiv.Perm (Fin n)))
            = n * Fintype.card (Equiv.Perm (Fin n)) * Ok.card := by ring
          _ = n.choose k * ∑ σ : Equiv.Perm (Fin n),
                ((Finset.univ : Finset (Fin n)).filter (fun i => arc n k hn0 σ i ∈ Ok)).card := hdbl.symm
          _ ≤ n.choose k * (Fintype.card (Equiv.Perm (Fin n)) * k) := Nat.mul_le_mul_left _ hsum_k
          _ = (n.choose k * k) * Fintype.card (Equiv.Perm (Fin n)) := by ring
          _ = (n * (n - 1).choose (k - 1)) * Fintype.card (Equiv.Perm (Fin n)) := by rw [← habs]
          _ = (n - 1).choose (k - 1) * (n * Fintype.card (Equiv.Perm (Fin n))) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hn0 hfac_pos)
    have hpasc := pascal_choose n k (by omega) (by omega)
    change ((Finset.range (k - 1)).sum (fun i => n.choose (i + 1))) +
      (if n % 3 = 0 then (n - 1).choose (k - 1)
       else if n % 3 = 1 then (n - 1).choose k else n.choose k) ≤ F.card
    have h0 : n % 3 ≠ 0 := by omega
    have hsc := card_smallSets n
    change (smallSets n).card = (Finset.range (k - 1)).sum (fun i => n.choose (i + 1)) at hsc
    rw [ite_eq_right h0, ite_eq_left hm1, ← hsc]
    omega
  · have hSmall_sub : smallSets n ⊆ F := by
      intro S hS
      have ⟨h1, h2⟩ := mem_smallSets.mp hS
      exact single_mem_F hF S h1 (by omega)
    let Pk := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    have hPk_card : Pk.card = n.choose k := by
      dsimp only [Pk]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hPk_sub : Pk ⊆ F := by
      intro S hS
      have hc := (Finset.mem_powersetCard.mp hS).2
      exact single_mem_F hF S (by omega) (by omega)
    have hdisj : Disjoint (smallSets n) Pk := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hc1 := (mem_smallSets.mp hS1).2
      have hc2 := (Finset.mem_powersetCard.mp hS2).2
      omega
    have hunion_sub : smallSets n ∪ Pk ⊆ F := Finset.union_subset hSmall_sub hPk_sub
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, card_smallSets, hPk_card] at hle
    dsimp only [targetW]
    have h0 : n % 3 ≠ 0 := by omega
    have h1 : n % 3 ≠ 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1]
    exact hle

end PEqualNP.Outside.L_pcx_667

theorem PEqualNP.Outside.L_pcx_667 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : ℕ, 6 ≤ n →
  let k := n/3
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let proper := fun (G : Finset E) (c : Fin n → Fin 3) =>
    ∀ e ∈ G, c e.val.1 ≠ c e.val.2
  let bank := fun (F : Finset (Finset (Fin n))) =>
    (∀ S ∈ F, S.card ≤ k) ∧ ∀ G : Finset E,
      (∃ c, proper G c) →
        ∃ c, proper G c ∧ (Finset.univ.filter (fun v => c v = 2)) ∈ F
  let W := ((Finset.range (k-1)).sum (fun i => n.choose (i+1))) +
    (if n % 3 = 0 then (n-1).choose (k-1)
     else if n % 3 = 1 then (n-1).choose k else n.choose k)
  (∃ F, bank F ∧ F.card = W) ∧ (∀ F, bank F → W ≤ F.card) := by
  intro n hn k E proper bank W
  have hbank_iff : ∀ F : Finset (Finset (Fin n)), bank F ↔ PEqualNP.Outside.L_pcx_667.Bank F := by
    intro F
    dsimp only [bank, PEqualNP.Outside.L_pcx_667.Bank, proper, PEqualNP.Outside.L_pcx_667.Proper, k]
    have hflt : ∀ c : Fin n → Fin 3, (∀ (d1 d2 : DecidablePred (fun v : Fin n => c v = 2)),
        @Finset.filter (Fin n) (fun v => c v = 2) d1 Finset.univ =
        @Finset.filter (Fin n) (fun v => c v = 2) d2 Finset.univ) := by
      intro c d1 d2; cases Subsingleton.elim d1 d2; rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun G hG => ?_⟩
      obtain ⟨c, hc, hmem⟩ := h2 G hG
      refine ⟨c, hc, ?_⟩
      rwa [← hflt c _ _]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun G hG => ?_⟩
      obtain ⟨c, hc, hmem⟩ := h2 G hG
      refine ⟨c, hc, ?_⟩
      rwa [hflt c _ _]
  have hW_eq : W = PEqualNP.Outside.L_pcx_667.targetW n := by
    dsimp only [W, PEqualNP.Outside.L_pcx_667.targetW, k]
    split_ifs <;> rfl
  refine ⟨?_, ?_⟩
  · refine ⟨PEqualNP.Outside.L_pcx_667.optBank n hn, ?_, ?_⟩
    · rw [hbank_iff]; exact PEqualNP.Outside.L_pcx_667.bank_optBank n hn
    · rw [hW_eq]; exact PEqualNP.Outside.L_pcx_667.card_optBank n hn
  · intro F hF
    rw [hW_eq]
    exact PEqualNP.Outside.L_pcx_667.le_card_of_bank n hn F ((hbank_iff F).mp hF)
