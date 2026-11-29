import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1755

noncomputable def lbl {n h : Nat} (σ : Equiv.Perm (Fin n))
    (P : Fin h → Finset (Fin n)) (x : Fin n) (j : Fin h) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  xor (decide (x ∈ P j)) (decide (σ x ∈ P j))

def wt {h : Nat} (v : Fin h → Bool) : Nat :=
  (Finset.univ.filter (fun j : Fin h => v j = true)).card

lemma sigma_ne {n : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ x ≠ x := by
  intro hfix
  have hpow : ∀ j : Nat, (σ^[j]) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hall : ∀ y : Fin n, x = y := by
    intro y
    rcases hσ x y with ⟨j, hj⟩
    rw [← hj, hpow j]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  exact h01 ((hall ⟨0, by omega⟩).symm.trans (hall ⟨1, by omega⟩))

lemma sigma_sq_ne {n : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ (σ x) ≠ x := by
  intro hfix
  have hpow : ∀ j : Nat, (σ^[j]) x = x ∨ (σ^[j]) x = σ x := by
    intro j
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h2
      · right; rw [h1]
      · left; rw [h2, hfix]
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x, σ x} := by
    intro y _
    rcases hσ x y with ⟨j, hj⟩
    rcases hpow j with h1 | h2
    · simp [← hj, h1]
    · simp [← hj, h2]
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_fin] at hcard
  have h2 : ({x, σ x} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  omega

lemma good_eq {n : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) : π = 1 ∨ π = σ := by
  by_cases h1 : ∀ i, π i = i
  · left; exact Equiv.ext fun i => h1 i
  · right
    have hex : ∃ i, π i ≠ i := by
      by_contra hnone
      apply h1
      intro i
      by_contra hne
      exact hnone ⟨i, hne⟩
    rcases hex with ⟨i0, hi0⟩
    have hbase : π i0 = σ i0 := (hπ i0).resolve_left hi0
    have hind : ∀ j : Nat, π ((σ^[j]) i0) = σ ((σ^[j]) i0) := by
      intro j
      induction j with
      | zero => exact hbase
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        set x := (σ^[j]) i0
        rcases hπ (σ x) with hbad | hok
        · exfalso
          have hinj : σ x = x := π.injective (hbad.trans ih.symm)
          exact sigma_ne hn σ hσ x hinj
        · exact hok
    apply Equiv.ext
    intro y
    rcases hσ i0 y with ⟨j, hj⟩
    rw [← hj]
    exact hind j

lemma pair_card_eq {n : Nat} (u v : Fin n) (huv : u ≠ v) (M : Finset (Fin n)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (({u, v} : Finset (Fin n)) ∩ M).card = (if u ∈ M then 1 else 0) + (if v ∈ M then 1 else 0) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
  · have : ({u, v} : Finset (Fin n)) ∩ M = {u, v} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [this, Finset.card_pair huv]; simp [hu, hv]
  · have : ({u, v} : Finset (Fin n)) ∩ M = {u} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩; rfl; exact False.elim (hv hz)
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    rw [this, Finset.card_singleton]; simp [hu, hv]
  · have : ({u, v} : Finset (Fin n)) ∩ M = {v} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩; exact False.elim (hu hz); rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
    rw [this, Finset.card_singleton]; simp [hu, hv]
  · have : ({u, v} : Finset (Fin n)) ∩ M = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [this, Finset.card_empty]; simp [hu, hv]

lemma pair_parity_iff_xor {n : Nat} (a b : Fin n) (hab : a ≠ b) (σ : Equiv.Perm (Fin n))
    (h3 : σ a ≠ σ b) (M : Finset (Fin n)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((({a, b} : Finset (Fin n)) ∩ M).card % 2 = (({σ a, σ b} : Finset (Fin n)) ∩ M).card % 2) ↔
    (xor (decide (a ∈ M)) (decide (σ a ∈ M)) = xor (decide (b ∈ M)) (decide (σ b ∈ M))) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  rw [pair_card_eq a b hab M, pair_card_eq (σ a) (σ b) h3 M]
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hsa : σ a ∈ M <;> by_cases hsb : σ b ∈ M <;>
    simp [ha, hb, hsa, hsb]

lemma works_iff_inj {n h : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (P : Fin h → Finset (Fin n)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
    (∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T) ↔
    Function.Injective (lbl σ P) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  constructor
  · intro hworks a b hlab
    by_contra hab
    let U : Finset (Fin n) := {a, b}
    have hUc : U.card = 2 := Finset.card_pair hab
    have hgood1 : ∀ i, (1 : Equiv.Perm (Fin n)) i = i ∨ (1 : Equiv.Perm (Fin n)) i = σ i := fun i => Or.inl rfl
    have hgoodσ : ∀ i, σ i = i ∨ σ i = σ i := fun i => Or.inr rfl
    have hne : U.image (fun i => (1 : Equiv.Perm (Fin n)) i) ≠ U.image (fun i => σ i) := by
      intro heq
      have h1 : U.image (fun i => (1 : Equiv.Perm (Fin n)) i) = U := by simp
      rw [h1] at heq
      have hmem : σ a ∈ U := by
        rw [heq]
        exact Finset.mem_image_of_mem σ (by simp [U])
      have hsa_ne : σ a ≠ a := sigma_ne hn σ hσ a
      have hsa_b : σ a = b := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hsa_ne
      have hmem2 : σ b ∈ U := by
        rw [heq]
        exact Finset.mem_image_of_mem σ (by simp [U])
      have hsb_ne : σ b ≠ b := sigma_ne hn σ hσ b
      have hsb_a : σ b = a := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hmem2
        exact hmem2.resolve_right hsb_ne
      exact sigma_sq_ne hn σ hσ a (by rw [hsa_b, hsb_a])
    have hpar : ∀ j, ((U.image (fun i => (1 : Equiv.Perm (Fin n)) i)) ∩ P j).card % 2 =
        ((U.image (fun i => σ i)) ∩ P j).card % 2 := by
      intro j
      have hj : lbl σ P a j = lbl σ P b j := congrFun hlab j
      have h1 : U.image (fun i => (1 : Equiv.Perm (Fin n)) i) = U := by simp
      rw [h1]
      have h3 : σ a ≠ σ b := fun heq => hab (σ.injective heq)
      have hlt : ({a, b} : Finset (Fin n)).image σ = {σ a, σ b} := by ext z; simp
      have hU0 : U = {a, b} := rfl
      rw [hU0, hlt, pair_parity_iff_xor a b hab σ h3 (P j)]
      exact hj
    exact hne (hworks U 1 σ hUc hgood1 hgoodσ hpar)
  · intro hinj U π ρ hUc hπ hρ
    dsimp only
    intro hpar
    rcases good_eq hn σ hσ π hπ with hpi | hpi <;> rcases good_eq hn σ hσ ρ hρ with hrho | hrho
    · rw [hpi, hrho]
    · exfalso
      rcases Finset.card_eq_two.mp hUc with ⟨a, b, hab, rfl⟩
      have hj_all : ∀ j, lbl σ P a j = lbl σ P b j := by
        intro j
        have hpj := hpar j
        rw [hpi, hrho] at hpj
        have h1 : ({a, b} : Finset (Fin n)).image (fun i => (1 : Equiv.Perm (Fin n)) i) = {a, b} := by simp
        have h2 : ({a, b} : Finset (Fin n)).image (fun i => σ i) = {σ a, σ b} := by ext z; simp
        rw [h1, h2] at hpj
        have h3 : σ a ≠ σ b := fun heq => hab (σ.injective heq)
        exact (pair_parity_iff_xor a b hab σ h3 (P j)).mp hpj
      exact hab (hinj (funext hj_all))
    · exfalso
      rcases Finset.card_eq_two.mp hUc with ⟨a, b, hab, rfl⟩
      have hj_all : ∀ j, lbl σ P a j = lbl σ P b j := by
        intro j
        have hpj := (hpar j).symm
        rw [hpi, hrho] at hpj
        have h1 : ({a, b} : Finset (Fin n)).image (fun i => (1 : Equiv.Perm (Fin n)) i) = {a, b} := by simp
        have h2 : ({a, b} : Finset (Fin n)).image (fun i => σ i) = {σ a, σ b} := by ext z; simp
        rw [h1, h2] at hpj
        have h3 : σ a ≠ σ b := fun heq => hab (σ.injective heq)
        exact (pair_parity_iff_xor a b hab σ h3 (P j)).mp hpj
      exact hab (hinj (funext hj_all))
    · rw [hpi, hrho]

lemma sum_wt_le {n h : Nat} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n)) :
    ∑ x : Fin n, wt (lbl σ P x) ≤ 2 * ∑ j : Fin h, (P j).card := by
  have hswap : ∑ x : Fin n, wt (lbl σ P x) =
      ∑ j : Fin h, (Finset.univ.filter (fun x : Fin n => lbl σ P x j = true)).card := by
    simp only [wt, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  classical
  have hsub : Finset.univ.filter (fun x : Fin n => lbl σ P x j = true) ⊆ P j ∪ (P j).image σ.symm := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lbl] at hx
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases h1 : x ∈ P j
    · left; exact h1
    · right
      refine ⟨σ x, ?_, σ.symm_apply_apply x⟩
      by_contra h2
      simp [h1, h2] at hx
  calc (Finset.univ.filter (fun x : Fin n => lbl σ P x j = true)).card
      ≤ (P j ∪ (P j).image σ.symm).card := Finset.card_le_card hsub
    _ ≤ (P j).card + ((P j).image σ.symm).card := Finset.card_union_le _ _
    _ ≤ (P j).card + (P j).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (P j).card := by omega

lemma two_n_le_h_add_two_cost {n h : Nat} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (hinj : Function.Injective (lbl σ P)) :
    2 * n ≤ h + 2 * ∑ j : Fin h, (P j).card + 2 := by
  let Z0 := Finset.univ.filter (fun x : Fin n => wt (lbl σ P x) = 0)
  let Z1 := Finset.univ.filter (fun x : Fin n => wt (lbl σ P x) = 1)
  let Z2 := Finset.univ.filter (fun x : Fin n => 2 ≤ wt (lbl σ P x))
  have hZ0 : Z0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hzx : ∀ j : Fin h, lbl σ P x j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      by_contra hne
      have htr : lbl σ P x j = true := by cases h : lbl σ P x j <;> simp_all
      exact hx.2 (Finset.mem_univ j) htr
    have hzy : ∀ j : Fin h, lbl σ P y j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy
      by_contra hne
      have htr : lbl σ P y j = true := by cases h : lbl σ P y j <;> simp_all
      exact hy.2 (Finset.mem_univ j) htr
    apply hinj; ext j; rw [hzx j, hzy j]
  have hZ1 : Z1.card ≤ h := by
    let p : Fin h → (Fin h → Bool) := fun j k => decide (k = j)
    have hsub : Z1.image (lbl σ P) ⊆ Finset.univ.image p := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxw : wt (lbl σ P x) = 1 := (Finset.mem_filter.mp hx).2
      rcases Finset.card_eq_one.mp hxw with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      ext k
      have hk : (lbl σ P x k = true) ↔ k = j := by
        have := Finset.ext_iff.mp hj k
        simpa using this
      cases hfk : lbl σ P x k <;> simp_all [p]
    calc Z1.card = (Z1.image (lbl σ P)).card := (Finset.card_image_of_injective Z1 hinj).symm
      _ ≤ (Finset.univ.image p).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_image_le
      _ = h := by simp
  have hpart : Z0.card + Z1.card + Z2.card = n := by
    have h12 : Z0.card + Z1.card = (Z0 ∪ Z1).card := by
      symm; apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      omega
    have h123 : (Z0 ∪ Z1).card + Z2.card = (Z0 ∪ Z1 ∪ Z2).card := by
      symm; apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      omega
    have huniv : Z0 ∪ Z1 ∪ Z2 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [h12, h123, huniv, Finset.card_fin]
  have hsum : Z1.card + 2 * Z2.card ≤ ∑ x : Fin n, wt (lbl σ P x) := by
    have hdisj1 : Disjoint Z0 Z1 := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have hdisj2 : Disjoint (Z0 ∪ Z1) Z2 := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have huniv : Z0 ∪ Z1 ∪ Z2 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have s1 : Z1.card = ∑ x ∈ Z1, wt (lbl σ P x) := by
      calc Z1.card = ∑ _x ∈ Z1, 1 := by simp
        _ = ∑ x ∈ Z1, wt (lbl σ P x) := Finset.sum_congr rfl fun x hx => by
            simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.symm
    have s2 : 2 * Z2.card ≤ ∑ x ∈ Z2, wt (lbl σ P x) := by
      calc 2 * Z2.card = ∑ _x ∈ Z2, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ Z2, wt (lbl σ P x) := Finset.sum_le_sum fun x hx => by
            simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    calc Z1.card + 2 * Z2.card
        ≤ (∑ x ∈ Z0, wt (lbl σ P x)) + (∑ x ∈ Z1, wt (lbl σ P x)) + (∑ x ∈ Z2, wt (lbl σ P x)) := by omega
      _ = ∑ x : Fin n, wt (lbl σ P x) := by
          rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, huniv]
  have hwt := sum_wt_le σ P
  omega

lemma c_le_cost {n h : Nat} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (hinj : Function.Injective (lbl σ P)) :
    (2 * n) / 3 ≤ ∑ j : Fin h, (P j).card := by
  classical
  let R := Finset.univ.filter (fun y : Fin n => ∃ j : Fin h, y ∈ P j)
  let U := Finset.univ.filter (fun x : Fin n => ∀ j : Fin h, x ∉ P j)
  have hRU : R.card + U.card = n := by
    have hd : Disjoint R U := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [R, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨j, hj⟩
      exact hy j hj
    have hu : R ∪ U = Finset.univ := by
      ext x
      simp only [Finset.mem_union, R, U, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hex : ∃ j, x ∈ P j
      · left; exact hex
      · right; intro j hj; exact hex ⟨j, hj⟩
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
  have hRcost : R.card ≤ ∑ j : Fin h, (P j).card := by
    have hsub : R ⊆ Finset.univ.biUnion P := by
      intro x hx
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  let U1 := U.filter (fun x : Fin n => σ x ∈ R)
  let U0 := U.filter (fun x : Fin n => σ x ∈ U)
  have hUpart : U1.card + U0.card = U.card := by
    have hd : Disjoint U1 U0 := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [U1, U0, Finset.mem_filter, R, U, Finset.mem_univ, true_and] at hx hy
      rcases hx.2 with ⟨j, hj⟩
      exact hy.2 j hj
    have hu : U1 ∪ U0 = U := by
      ext x
      simp only [Finset.mem_union, U1, U0, Finset.mem_filter, R, U, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hs : ∃ j, σ x ∈ P j
        · left; exact ⟨hx, hs⟩
        · right; exact ⟨hx, fun j hj => hs ⟨j, hj⟩⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hU0 : U0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [U0, Finset.mem_filter, U, Finset.mem_univ, true_and] at hx hy
    apply hinj
    ext j
    simp [lbl, hx.1 j, hx.2 j, hy.1 j, hy.2 j]
  let A := U1.image σ
  let B := A.image σ
  have hAcard : A.card = U1.card := Finset.card_image_of_injective U1 σ.injective
  have hBcard : B.card = U1.card := (Finset.card_image_of_injective A σ.injective).trans hAcard
  have hAR : A ⊆ R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  have hBR : B ⊆ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hsxR : σ x ∈ R := (Finset.mem_filter.mp hx).2
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    have heq : lbl σ P x = lbl σ P (σ x) := by
      ext j
      have h1 : x ∉ P j := (Finset.mem_filter.mp hxU).2 j
      have h2 : σ (σ x) ∉ P j := fun hm => hnot ⟨j, hm⟩
      simp [lbl, h1, h2]
    have hx_eq := hinj heq
    have hcontr : x ∈ R := by rw [hx_eq]; exact hsxR
    simp only [R, U, Finset.mem_filter, Finset.mem_univ, true_and] at hcontr hxU
    rcases hcontr with ⟨j, hj⟩
    exact hxU j hj
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_image.mp hzA with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hzB with ⟨y, hy, heq⟩
    have hxy : x = y := σ.injective heq.symm
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hyR : y ∈ R := hAR hy
    rw [← hxy] at hyR
    simp only [R, U, Finset.mem_filter, Finset.mem_univ, true_and] at hxU hyR
    rcases hyR with ⟨j, hj⟩
    exact hxU j hj
  have hAB : (A ∪ B).card = 2 * U1.card := by
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
  have hRge : 2 * U1.card ≤ R.card := by
    rw [← hAB]
    exact Finset.card_le_card (Finset.union_subset hAR hBR)
  have h3R : 2 * n ≤ 3 * R.card + 2 := by omega
  omega

lemma even_col_sum {n h : Nat} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (j : Fin h) :
    Even (Finset.univ.filter (fun x : Fin n => lbl σ P x j = true)).card := by
  have hev : ∃ k : Nat, (Finset.univ.filter (fun x : Fin n => lbl σ P x j = true)).card = 2 * k := by
    classical
    let A := (P j).filter (fun x : Fin n => σ x ∉ P j)
    let B := Finset.univ.filter (fun x : Fin n => x ∉ P j ∧ σ x ∈ P j)
    let C := (P j).filter (fun x : Fin n => σ x ∈ P j)
    have hP : A.card + C.card = (P j).card := by
      have hd : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [A, C, Finset.mem_filter] at hx hy
        exact hx.2 hy.2
      have hu : A ∪ C = P j := by
        ext x
        simp only [Finset.mem_union, A, C, Finset.mem_filter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro h1
          by_cases h2 : σ x ∈ P j
          · right; exact ⟨h1, h2⟩
          · left; exact ⟨h1, h2⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hPre : B.card + C.card = ((P j).image σ.symm).card := by
      have hd : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hx.1 hy.1
      have hu : B ∪ C = (P j).image σ.symm := by
        ext x
        simp only [Finset.mem_union, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact ⟨σ x, h2, σ.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩
          have hsy : σ (σ.symm y) = y := σ.apply_symm_apply y
          rw [hsy]
          by_cases h1 : σ.symm y ∈ P j
          · right; exact ⟨h1, hy⟩
          · left; exact ⟨h1, hy⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    have himg : ((P j).image σ.symm).card = (P j).card :=
      Finset.card_image_of_injective (P j) σ.symm.injective
    have hAB : A.card = B.card := by omega
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hy.1 hx.1
    have huAB : A ∪ B = Finset.univ.filter (fun x : Fin n => lbl σ P x j = true) := by
      ext x
      simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, lbl]
      by_cases h1 : x ∈ P j <;> by_cases h2 : σ x ∈ P j <;> simp [h1, h2]
    refine ⟨B.card, ?_⟩
    rw [← huAB, Finset.card_union_of_disjoint hdAB, hAB]; omega
  rcases hev with ⟨k, hk⟩
  exact ⟨k, by omega⟩

lemma impossible_6_3 (f : Fin 6 → (Fin 3 → Bool)) (hinj : Function.Injective f)
    (hsum : ∑ x : Fin 6, wt (f x) ≤ 8)
    (heven : ∀ j : Fin 3, Even (Finset.univ.filter (fun x : Fin 6 => f x j = true)).card) :
    False := by
  let Z0 := Finset.univ.filter (fun x : Fin 6 => wt (f x) = 0)
  let Z1 := Finset.univ.filter (fun x : Fin 6 => wt (f x) = 1)
  let Z2 := Finset.univ.filter (fun x : Fin 6 => wt (f x) = 2)
  let Z3 := Finset.univ.filter (fun x : Fin 6 => 3 ≤ wt (f x))
  have hZ0 : Z0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hzx : ∀ j : Fin 3, f x j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      by_contra hne
      have htr : f x j = true := by cases h : f x j <;> simp_all
      exact hx.2 (Finset.mem_univ j) htr
    have hzy : ∀ j : Fin 3, f y j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy
      by_contra hne
      have htr : f y j = true := by cases h : f y j <;> simp_all
      exact hy.2 (Finset.mem_univ j) htr
    apply hinj; ext j; rw [hzx j, hzy j]
  have hZ1 : Z1.card ≤ 3 := by
    let p : Fin 3 → (Fin 3 → Bool) := fun j k => decide (k = j)
    have hsub : Z1.image f ⊆ Finset.univ.image p := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxw : wt (f x) = 1 := (Finset.mem_filter.mp hx).2
      rcases Finset.card_eq_one.mp hxw with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      ext k
      have hk : (f x k = true) ↔ k = j := by
        have := Finset.ext_iff.mp hj k
        simpa using this
      cases hfk : f x k <;> simp_all [p]
    calc Z1.card = (Z1.image f).card := (Finset.card_image_of_injective Z1 hinj).symm
      _ ≤ (Finset.univ.image p).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  have hpart : Z0.card + Z1.card + Z2.card + Z3.card = 6 := by
    have huniv : Z0 ∪ Z1 ∪ Z2 ∪ Z3 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have d1 : Disjoint Z0 Z1 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d2 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d3 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1, Finset.card_fin] at hc
    exact hc
  have hlb : Z1.card + 2 * Z2.card + 3 * Z3.card ≤ 8 := by
    have huniv : Z0 ∪ Z1 ∪ Z2 ∪ Z3 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have d1 : Disjoint Z0 Z1 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d2 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d3 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have s1 : ∑ x ∈ Z1, wt (f x) = Z1.card := by
      calc ∑ x ∈ Z1, wt (f x) = ∑ _x ∈ Z1, 1 := Finset.sum_congr rfl fun x hx => by
            simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
        _ = Z1.card := by simp
    have s2 : ∑ x ∈ Z2, wt (f x) = 2 * Z2.card := by
      calc ∑ x ∈ Z2, wt (f x) = ∑ _x ∈ Z2, 2 := Finset.sum_congr rfl fun x hx => by
            simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
        _ = 2 * Z2.card := by simp [Nat.mul_comm]
    have s3 : 3 * Z3.card ≤ ∑ x ∈ Z3, wt (f x) := by
      calc 3 * Z3.card = ∑ _x ∈ Z3, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ Z3, wt (f x) := Finset.sum_le_sum fun x hx => by
            simp only [Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    have hsplit : ∑ x : Fin 6, wt (f x) =
        (∑ x ∈ Z0, wt (f x)) + (∑ x ∈ Z1, wt (f x)) + (∑ x ∈ Z2, wt (f x)) + (∑ x ∈ Z3, wt (f x)) := by
      rw [← huniv, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    rw [s1, s2] at hsplit
    calc Z1.card + 2 * Z2.card + 3 * Z3.card
        ≤ (∑ x ∈ Z0, wt (f x)) + Z1.card + 2 * Z2.card + (∑ x ∈ Z3, wt (f x)) := by omega
      _ = ∑ x : Fin 6, wt (f x) := hsplit.symm
      _ ≤ 8 := hsum
  have hcases : (Z1.card = 2 ∧ Z2.card = 3 ∧ Z3.card = 0) ∨ (Z1.card = 3 ∧ Z2.card + Z3.card = 2) := by
    omega
  rcases hcases with ⟨_, h2, h3⟩ | ⟨h1, h23⟩
  · have hW2 : (Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 2)).card = 3 := by decide
    have himg2 : Z2.image f = Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 2) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · rw [Finset.card_image_of_injective Z2 hinj, h2, hW2]
    have hZ1pos : Z1.Nonempty := Finset.card_pos.mp (by omega)
    rcases hZ1pos with ⟨x0, hx0⟩
    have hx0w : wt (f x0) = 1 := (Finset.mem_filter.mp hx0).2
    rcases Finset.card_eq_one.mp hx0w with ⟨j0, hj0⟩
    have hj0_true : f x0 j0 = true := by
      have := (Finset.ext_iff.mp hj0 j0).mpr (Finset.mem_singleton_self j0)
      simpa using this
    have hother1 : ∀ x ∈ Z1, x ≠ x0 → f x j0 = false := by
      intro x hx hne
      have hxw : wt (f x) = 1 := (Finset.mem_filter.mp hx).2
      rcases Finset.card_eq_one.mp hxw with ⟨jx, hjx⟩
      by_contra hf
      have hf' : f x j0 = true := by cases h : f x j0 <;> simp_all
      have hj0x : j0 = jx := by
        have := (Finset.ext_iff.mp hjx j0).mp (by simp [hf'])
        exact Finset.mem_singleton.mp this
      subst hj0x
      apply hne
      apply hinj
      ext k
      have hk1 : (f x k = true) ↔ k = j0 := by simpa using Finset.ext_iff.mp hjx k
      have hk0 : (f x0 k = true) ↔ k = j0 := by simpa using Finset.ext_iff.mp hj0 k
      cases a : f x k <;> cases b : f x0 k <;> simp_all
    have hcntZ1 : (Z1.filter (fun x => f x j0 = true)).card = 1 := by
      have : Z1.filter (fun x => f x j0 = true) = {x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hfj⟩
          by_contra hne
          have := hother1 x hx hne
          rw [this] at hfj; cases hfj
        · rintro rfl; exact ⟨hx0, hj0_true⟩
      rw [this, Finset.card_singleton]
    have hcntZ0 : (Z0.filter (fun x => f x j0 = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      exact hx.2 (Finset.mem_univ j0)
    have hcntZ2 : (Z2.filter (fun x => f x j0 = true)).card = 2 := by
      have hmap : (Z2.filter (fun x => f x j0 = true)).image f =
          Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 2 ∧ v j0 = true) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨hx, hfj⟩, rfl⟩
          exact ⟨(Finset.mem_filter.mp hx).2, hfj⟩
        · rintro ⟨hw, hvj⟩
          have hv : v ∈ Z2.image f := by rw [himg2]; simp [hw]
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨hx, hvj⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hinj, hmap]
      fin_cases j0 <;> decide
    have hpart_j0 : (Finset.univ.filter (fun x : Fin 6 => f x j0 = true)).card =
        (Z0.filter (fun x => f x j0 = true)).card +
        (Z1.filter (fun x => f x j0 = true)).card +
        (Z2.filter (fun x => f x j0 = true)).card := by
      have htot : Finset.univ.filter (fun x : Fin 6 => f x j0 = true) =
          Z0.filter (fun x => f x j0 = true) ∪ Z1.filter (fun x => f x j0 = true) ∪ Z2.filter (fun x => f x j0 = true) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Z0, Z1, Z2]
        constructor
        · intro hfj
          have hwt3 : wt (f x) ≤ 2 := by
            by_contra hgt
            have : x ∈ Z3 := by simp [Z3]; omega
            have : 1 ≤ Z3.card := Finset.card_pos.mpr ⟨x, this⟩
            omega
          have hw3 : wt (f x) = 0 ∨ wt (f x) = 1 ∨ wt (f x) = 2 := by omega
          rcases hw3 with hw | hw | hw <;> simp [hw, hfj]
        · rintro ((⟨_, hfj⟩ | ⟨_, hfj⟩) | ⟨_, hfj⟩) <;> exact hfj
      have d1 : Disjoint (Z0.filter (fun x => f x j0 = true)) (Z1.filter (fun x => f x j0 = true)) :=
        Finset.disjoint_left.mpr fun x hx hy => by
          simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
      have d2 : Disjoint (Z0.filter (fun x => f x j0 = true) ∪ Z1.filter (fun x => f x j0 = true))
          (Z2.filter (fun x => f x j0 = true)) :=
        Finset.disjoint_left.mpr fun x hx hy => by
          simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
      rw [htot, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
    rw [hcntZ0, hcntZ1, hcntZ2] at hpart_j0
    rcases heven j0 with ⟨k, hk⟩
    omega
  · have hW1 : (Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 1)).card = 3 := by decide
    have himg1 : Z1.image f = Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · rw [Finset.card_image_of_injective Z1 hinj, h1, hW1]
    let Z23 := Z2 ∪ Z3
    have hd23 : Disjoint Z2 Z3 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have hZ23 : Z23.card = 2 := by rw [Finset.card_union_of_disjoint hd23]; exact h23
    have hcntZ0 : ∀ j : Fin 3, (Z0.filter (fun x => f x j = true)).card = 0 := by
      intro j
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      exact hx.2 (Finset.mem_univ j)
    have hcntZ1 : ∀ j : Fin 3, (Z1.filter (fun x => f x j = true)).card = 1 := by
      intro j
      have hmap : (Z1.filter (fun x => f x j = true)).image f =
          Finset.univ.filter (fun v : Fin 3 → Bool => wt v = 1 ∧ v j = true) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨hx, hfj⟩, rfl⟩; exact ⟨(Finset.mem_filter.mp hx).2, hfj⟩
        · rintro ⟨hw, hvj⟩
          have hv : v ∈ Z1.image f := by rw [himg1]; simp [hw]
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨hx, hvj⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hinj, hmap]
      fin_cases j <;> decide
    have hcnt23 : ∀ j : Fin 3, (Z23.filter (fun x => f x j = true)).card = 1 := by
      intro j
      have htot : (Finset.univ.filter (fun x : Fin 6 => f x j = true)).card =
          (Z0.filter (fun x => f x j = true)).card +
          (Z1.filter (fun x => f x j = true)).card +
          (Z23.filter (fun x => f x j = true)).card := by
        have hset : Finset.univ.filter (fun x : Fin 6 => f x j = true) =
            Z0.filter (fun x => f x j = true) ∪ Z1.filter (fun x => f x j = true) ∪ Z23.filter (fun x => f x j = true) := by
          ext x
          simp only [Z23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Z0, Z1, Z2, Z3]
          constructor
          · intro hfj
            have : wt (f x) = 0 ∨ wt (f x) = 1 ∨ wt (f x) = 2 ∨ 3 ≤ wt (f x) := by omega
            rcases this with hw | hw | hw | hw <;> simp [hw, hfj]
          · rintro ((⟨_, hfj⟩ | ⟨_, hfj⟩) | ⟨_, hfj⟩) <;> exact hfj
        have d1 : Disjoint (Z0.filter (fun x => f x j = true)) (Z1.filter (fun x => f x j = true)) :=
          Finset.disjoint_left.mpr fun x hx hy => by
            simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
        have d2 : Disjoint (Z0.filter (fun x => f x j = true) ∪ Z1.filter (fun x => f x j = true))
            (Z23.filter (fun x => f x j = true)) :=
          Finset.disjoint_left.mpr fun x hx hy => by
            simp only [Z23, Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
        rw [hset, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
      rw [hcntZ0 j, hcntZ1 j] at htot
      have hle : (Z23.filter (fun x => f x j = true)).card ≤ 2 := by
        rw [← hZ23]; exact Finset.card_filter_le _ _
      rcases heven j with ⟨k, hk⟩
      omega
    have hsum23 : ∑ x ∈ Z23, wt (f x) = 3 := by
      calc ∑ x ∈ Z23, wt (f x)
          = ∑ j : Fin 3, (Z23.filter (fun x => f x j = true)).card := by
            simp only [wt, Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ _j : Fin 3, 1 := Finset.sum_congr rfl fun j _ => hcnt23 j
        _ = 3 := by simp
    have hge4 : 4 ≤ ∑ x ∈ Z23, wt (f x) := by
      calc 4 = ∑ _x ∈ Z23, 2 := by simp [hZ23]
        _ ≤ ∑ x ∈ Z23, wt (f x) := Finset.sum_le_sum fun x hx => by
            simp only [Z23, Finset.mem_union, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            omega
    omega

lemma impossible_9_4 (f : Fin 9 → (Fin 4 → Bool)) (hinj : Function.Injective f)
    (hsum : ∑ x : Fin 9, wt (f x) ≤ 12)
    (heven : ∀ j : Fin 4, Even (Finset.univ.filter (fun x : Fin 9 => f x j = true)).card) :
    False := by
  let Z0 := Finset.univ.filter (fun x : Fin 9 => wt (f x) = 0)
  let Z1 := Finset.univ.filter (fun x : Fin 9 => wt (f x) = 1)
  let Z2 := Finset.univ.filter (fun x : Fin 9 => wt (f x) = 2)
  let Z3 := Finset.univ.filter (fun x : Fin 9 => 3 ≤ wt (f x))
  have hZ0 : Z0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hzx : ∀ j : Fin 4, f x j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      by_contra hne
      have htr : f x j = true := by cases h : f x j <;> simp_all
      exact hx.2 (Finset.mem_univ j) htr
    have hzy : ∀ j : Fin 4, f y j = false := fun j => by
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy
      by_contra hne
      have htr : f y j = true := by cases h : f y j <;> simp_all
      exact hy.2 (Finset.mem_univ j) htr
    apply hinj; ext j; rw [hzx j, hzy j]
  have hZ1 : Z1.card ≤ 4 := by
    let p : Fin 4 → (Fin 4 → Bool) := fun j k => decide (k = j)
    have hsub : Z1.image f ⊆ Finset.univ.image p := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxw : wt (f x) = 1 := (Finset.mem_filter.mp hx).2
      rcases Finset.card_eq_one.mp hxw with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      ext k
      have hk : (f x k = true) ↔ k = j := by
        have := Finset.ext_iff.mp hj k
        simpa using this
      cases hfk : f x k <;> simp_all [p]
    calc Z1.card = (Z1.image f).card := (Finset.card_image_of_injective Z1 hinj).symm
      _ ≤ (Finset.univ.image p).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hpart : Z0.card + Z1.card + Z2.card + Z3.card = 9 := by
    have huniv : Z0 ∪ Z1 ∪ Z2 ∪ Z3 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have d1 : Disjoint Z0 Z1 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d2 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d3 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1, Finset.card_fin] at hc
    exact hc
  have hlb : Z1.card + 2 * Z2.card + 3 * Z3.card ≤ 12 := by
    have huniv : Z0 ∪ Z1 ∪ Z2 ∪ Z3 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have d1 : Disjoint Z0 Z1 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d2 : Disjoint (Z0 ∪ Z1) Z2 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have d3 : Disjoint (Z0 ∪ Z1 ∪ Z2) Z3 := Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_union, Z0, Z1, Z2, Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
    have s1 : ∑ x ∈ Z1, wt (f x) = Z1.card := by
      calc ∑ x ∈ Z1, wt (f x) = ∑ _x ∈ Z1, 1 := Finset.sum_congr rfl fun x hx => by
            simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
        _ = Z1.card := by simp
    have s2 : ∑ x ∈ Z2, wt (f x) = 2 * Z2.card := by
      calc ∑ x ∈ Z2, wt (f x) = ∑ _x ∈ Z2, 2 := Finset.sum_congr rfl fun x hx => by
            simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
        _ = 2 * Z2.card := by simp [Nat.mul_comm]
    have s3 : 3 * Z3.card ≤ ∑ x ∈ Z3, wt (f x) := by
      calc 3 * Z3.card = ∑ _x ∈ Z3, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ Z3, wt (f x) := Finset.sum_le_sum fun x hx => by
            simp only [Z3, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    have hsplit : ∑ x : Fin 9, wt (f x) =
        (∑ x ∈ Z0, wt (f x)) + (∑ x ∈ Z1, wt (f x)) + (∑ x ∈ Z2, wt (f x)) + (∑ x ∈ Z3, wt (f x)) := by
      rw [← huniv, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    rw [s1, s2] at hsplit
    calc Z1.card + 2 * Z2.card + 3 * Z3.card
        ≤ (∑ x ∈ Z0, wt (f x)) + Z1.card + 2 * Z2.card + (∑ x ∈ Z3, wt (f x)) := by omega
      _ = ∑ x : Fin 9, wt (f x) := hsplit.symm
      _ ≤ 12 := hsum
  have hZ0e : Z0.card = 1 := by omega
  have hZ1e : Z1.card = 4 := by omega
  have hZ2e : Z2.card = 4 := by omega
  have hZ3e : Z3.card = 0 := by omega
  have hW1 : (Finset.univ.filter (fun v : Fin 4 → Bool => wt v = 1)).card = 4 := by decide
  have himg1 : Z1.image f = Finset.univ.filter (fun v : Fin 4 → Bool => wt v = 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      simp only [Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    · rw [Finset.card_image_of_injective Z1 hinj, hZ1e, hW1]
  let deg : Fin 4 → Nat := fun j => (Z2.filter (fun x => f x j = true)).card
  have hdeg_odd : ∀ j : Fin 4, Odd (deg j) := by
    intro j
    have hcntZ0 : (Z0.filter (fun x => f x j = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Z0, Finset.mem_filter, wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hx
      exact hx.2 (Finset.mem_univ j)
    have hcntZ1 : (Z1.filter (fun x => f x j = true)).card = 1 := by
      have hmap : (Z1.filter (fun x => f x j = true)).image f =
          Finset.univ.filter (fun v : Fin 4 → Bool => wt v = 1 ∧ v j = true) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, ⟨hx, hfj⟩, rfl⟩; exact ⟨(Finset.mem_filter.mp hx).2, hfj⟩
        · rintro ⟨hw, hvj⟩
          have hv : v ∈ Z1.image f := by rw [himg1]; simp [hw]
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨hx, hvj⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hinj, hmap]
      fin_cases j <;> decide
    have htot : (Finset.univ.filter (fun x : Fin 9 => f x j = true)).card =
        (Z0.filter (fun x => f x j = true)).card +
        (Z1.filter (fun x => f x j = true)).card +
        deg j := by
      have hset : Finset.univ.filter (fun x : Fin 9 => f x j = true) =
          Z0.filter (fun x => f x j = true) ∪ Z1.filter (fun x => f x j = true) ∪ Z2.filter (fun x => f x j = true) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Z0, Z1, Z2]
        constructor
        · intro hfj
          have hwt3 : wt (f x) ≤ 2 := by
            by_contra hgt
            have : x ∈ Z3 := by simp [Z3]; omega
            have : 1 ≤ Z3.card := Finset.card_pos.mpr ⟨x, this⟩
            omega
          have hw3 : wt (f x) = 0 ∨ wt (f x) = 1 ∨ wt (f x) = 2 := by omega
          rcases hw3 with hw | hw | hw <;> simp [hw, hfj]
        · rintro ((⟨_, hfj⟩ | ⟨_, hfj⟩) | ⟨_, hfj⟩) <;> exact hfj
      have d1 : Disjoint (Z0.filter (fun x => f x j = true)) (Z1.filter (fun x => f x j = true)) :=
        Finset.disjoint_left.mpr fun x hx hy => by
          simp only [Z0, Z1, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
      have d2 : Disjoint (Z0.filter (fun x => f x j = true) ∪ Z1.filter (fun x => f x j = true))
          (Z2.filter (fun x => f x j = true)) :=
        Finset.disjoint_left.mpr fun x hx hy => by
          simp only [Finset.mem_union, Z0, Z1, Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy; omega
      rw [hset, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
    rw [hcntZ0, hcntZ1] at htot
    rcases heven j with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have : 1 ≤ (Finset.univ.filter (fun x : Fin 9 => f x j = true)).card := by omega
    omega
  have hdeg_le : ∀ j : Fin 4, deg j ≤ 3 := by
    intro j
    let T := Finset.univ.filter (fun v : Fin 4 → Bool => wt v = 2 ∧ v j = true)
    have hsub : (Z2.filter (fun x => f x j = true)).image f ⊆ T := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, Z2, Finset.mem_univ, true_and] at hx
      simp [T, hx]
    have hT : T.card = 3 := by fin_cases j <;> decide
    calc deg j = ((Z2.filter (fun x => f x j = true)).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = 3 := hT
  have hsum_deg : ∑ j : Fin 4, deg j = 8 := by
    calc ∑ j : Fin 4, deg j
        = ∑ x ∈ Z2, wt (f x) := by
          simp only [deg, wt, Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _x ∈ Z2, 2 := Finset.sum_congr rfl fun x hx => by
          simp only [Z2, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
      _ = 8 := by simp [hZ2e]
  have h3s : ∃ u v : Fin 4, u ≠ v ∧ deg u = 3 ∧ deg v = 3 := by
    have h0 := hdeg_odd 0; have h1 := hdeg_odd 1; have h2 := hdeg_odd 2; have h3 := hdeg_odd 3
    have l0 := hdeg_le 0; have l1 := hdeg_le 1; have l2 := hdeg_le 2; have l3 := hdeg_le 3
    rw [Fin.sum_univ_four] at hsum_deg
    have c0 : deg 0 = 1 ∨ deg 0 = 3 := by rcases h0 with ⟨k, hk⟩; omega
    have c1 : deg 1 = 1 ∨ deg 1 = 3 := by rcases h1 with ⟨k, hk⟩; omega
    have c2 : deg 2 = 1 ∨ deg 2 = 3 := by rcases h2 with ⟨k, hk⟩; omega
    have c3 : deg 3 = 1 ∨ deg 3 = 3 := by rcases h3 with ⟨k, hk⟩; omega
    rcases c0 with d0 | d0 <;> rcases c1 with d1 | d1 <;> rcases c2 with d2 | d2 <;> rcases c3 with d3 | d3 <;>
      first | omega | exact ⟨2, 3, by decide, d2, d3⟩ | exact ⟨1, 3, by decide, d1, d3⟩ |
        exact ⟨1, 2, by decide, d1, d2⟩ | exact ⟨0, 3, by decide, d0, d3⟩ |
        exact ⟨0, 2, by decide, d0, d2⟩ | exact ⟨0, 1, by decide, d0, d1⟩
  rcases h3s with ⟨u, v, huv, hdu, hdv⟩
  let Au := Z2.filter (fun x => f x u = true)
  let Av := Z2.filter (fun x => f x v = true)
  have hinter : (Au ∩ Av).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Au, Av, Finset.mem_inter, Finset.mem_filter, Z2, Finset.mem_univ, true_and] at hx hy
    have hfx : f x = fun k => decide (k = u ∨ k = v) := by
      ext k
      have hwx : (Finset.univ.filter (fun m => f x m = true)).card = 2 := hx.1.1
      have hsub : {u, v} ⊆ Finset.univ.filter (fun m => f x m = true) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hm with rfl | rfl
        · exact hx.1.2
        · exact hx.2.2
      have heqset : {u, v} = Finset.univ.filter (fun m => f x m = true) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hwx, Finset.card_pair huv])
      have hk : (f x k = true) ↔ (k = u ∨ k = v) := by
        have := Finset.ext_iff.mp heqset k
        simpa [or_comm] using this.symm
      cases h : f x k <;> simp_all
    have hfy : f y = fun k => decide (k = u ∨ k = v) := by
      ext k
      have hwy : (Finset.univ.filter (fun m => f y m = true)).card = 2 := hy.1.1
      have hsub : {u, v} ⊆ Finset.univ.filter (fun m => f y m = true) := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hm with rfl | rfl
        · exact hy.1.2
        · exact hy.2.2
      have heqset : {u, v} = Finset.univ.filter (fun m => f y m = true) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hwy, Finset.card_pair huv])
      have hk : (f y k = true) ↔ (k = u ∨ k = v) := by
        have := Finset.ext_iff.mp heqset k
        simpa [or_comm] using this.symm
      cases h : f y k <;> simp_all
    exact hinj (hfx.trans hfy.symm)
  have hunion : (Au ∪ Av).card ≤ Z2.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinc := Finset.card_union_add_card_inter Au Av
  change Au.card = 3 at hdu
  change Av.card = 3 at hdv
  omega

lemma w_le_h_of_works {n h : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (P : Fin h → Finset (Fin n))
    (hinj : Function.Injective (lbl σ P))
    (hcost : ∑ j : Fin h, (P j).card = (2 * n) / 3) :
    (if n ≤ 6 then (2 * n) / 3 else 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)) ≤ h := by
  have h2n := two_n_le_h_add_two_cost σ P hinj
  rw [hcost] at h2n
  have hcard : n ≤ 2 ^ h := by
    calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ Fintype.card (Fin h → Bool) := Fintype.card_le_of_injective (lbl σ P) hinj
      _ = 2 ^ h := by simp
  by_cases hn6 : n ≤ 6
  · simp only [hn6, ite_true]
    have hn36 : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hn36 with rfl | rfl | rfl | rfl
    · have : ¬ (h ≤ 1) := by
        intro hh
        have : 2 ^ h ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hh
        omega
      omega
    · have : ¬ (h ≤ 1) := by
        intro hh
        have : 2 ^ h ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hh
        omega
      omega
    · have : ¬ (h ≤ 2) := by
        intro hh
        have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hh
        omega
      omega
    · have hh3 : 3 ≤ h := by
        by_contra hh
        have hh2 : h ≤ 2 := by omega
        have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hh2
        omega
      by_cases heq3 : h = 3
      · subst heq3
        exfalso
        have hsum := sum_wt_le σ P
        rw [hcost] at hsum
        exact impossible_6_3 (lbl σ P) hinj (by omega) (even_col_sum σ P)
      · omega
  · simp only [hn6, ite_false]
    by_cases hn9 : n = 9
    · subst hn9
      simp only [ite_true]
      have hh4 : 4 ≤ h := by omega
      by_cases heq4 : h = 4
      · subst heq4
        exfalso
        have hsum := sum_wt_le σ P
        rw [hcost] at hsum
        exact impossible_9_4 (lbl σ P) hinj (by omega) (even_col_sum σ P)
      · omega
    · simp only [hn9, ite_false]
      omega

lemma cycle_equiv {n : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, σ (e k) = e ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  let x0 : Fin n := ⟨0, by omega⟩
  let f : Fin n → Fin n := fun k => (σ^[k.val]) x0
  have hinj_lt : ∀ i j : Fin n, i.val < j.val → f i ≠ f j := by
    intro i j hlt hij
    let d := j.val - i.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < n := by omega
    have hpow_d : (σ^[d]) x0 = x0 := by
      have hid : i.val + d = j.val := by omega
      have h1 : (σ^[i.val]) ((σ^[d]) x0) = (σ^[j.val]) x0 := by
        rw [← Function.iterate_add_apply, hid]
      exact (Function.Injective.iterate σ.injective i.val) (by simpa [f] using h1.trans hij.symm)
    have hmod : ∀ m : Nat, (σ^[m]) x0 = (σ^[m % d]) x0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm : m < d
        · rw [Nat.mod_eq_of_lt hm]
        · have hmd : m - d < m := by omega
          have h1 : (σ^[m]) x0 = (σ^[m - d]) ((σ^[d]) x0) := by
            rw [← Function.iterate_add_apply]
            congr 1; omega
          rw [h1, hpow_d, ih (m - d) hmd]
          congr 1
          symm
          exact Nat.mod_eq_sub_mod (by omega)
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ (Finset.univ : Finset (Fin d)).image (fun m => (σ^[m.val]) x0) := by
      intro y _
      rcases hσ x0 y with ⟨m, hm⟩
      rw [hmod m] at hm
      exact Finset.mem_image.mpr ⟨⟨m % d, Nat.mod_lt m hd_pos⟩, Finset.mem_univ _, hm⟩
    have hcard := Finset.card_le_card hsub
    have hle : ((Finset.univ : Finset (Fin d)).image (fun m => (σ^[m.val]) x0)).card ≤ d :=
      Finset.card_image_le.trans (by simp)
    simp only [Finset.card_fin] at hcard
    omega
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (hinj_lt i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hinj_lt j i hgt hij.symm)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hbij
  refine ⟨e, ?_⟩
  intro k
  by_cases hkn : k.val + 1 < n
  · have hmod : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hkn
    simp only [e, Equiv.ofBijective_apply, f, hmod, Function.iterate_succ_apply']
  · have hkn_eq : k.val + 1 = n := by omega
    have hmod : (k.val + 1) % n = 0 := by rw [hkn_eq, Nat.mod_self]
    have he0 : e ⟨0, by omega⟩ = x0 := by simp [e, f]
    rw [show (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ by
      ext; exact hmod]
    rw [he0]
    have hsurj : ∃ m : Fin n, e m = σ (e k) := e.surjective (σ (e k))
    rcases hsurj with ⟨m, hm⟩
    by_cases hm0 : m.val = 0
    · have hm_eq : m = ⟨0, by omega⟩ := by ext; exact hm0
      rw [hm_eq, he0] at hm
      exact hm.symm
    · exfalso
      let m1 : Fin n := ⟨m.val - 1, by omega⟩
      have hm1_succ : m1.val + 1 = m.val := by simp [m1]; omega
      have hsm1 : σ (e m1) = e m := by
        simp only [e, Equiv.ofBijective_apply, f]
        rw [← Function.iterate_succ_apply' σ m1.val x0, Nat.succ_eq_add_one, hm1_succ]
      have hkm1 : e k = e m1 := σ.injective (hm.symm.trans hsm1.symm)
      have hkm1' : k = m1 := e.injective hkm1
      have hval : k.val = m.val - 1 := congrArg Fin.val hkm1'
      have hm_lt : m.val < n := m.isLt
      omega

def bigLabel (n : Nat) (k : Nat) : Option Nat :=
  let q := (n + 2) / 3
  let extra := n - (3 * q - 2)
  let b0 := 2 + extra
  if k = 0 then some 0
  else if k = 1 ∧ 1 ≤ extra then some 2
  else if k = 2 ∧ extra = 2 then some 4
  else if k = b0 - 1 then some 1
  else if b0 < k ∧ (k - (b0 + 1)) % 3 < 2 ∧ 1 + (k - (b0 + 1)) / 3 < q - 1 then
    some (2 * (1 + (k - (b0 + 1)) / 3) + (k - (b0 + 1)) % 3)
  else none

lemma bigLabel_lt {n : Nat} (hn : 7 ≤ n) (k : Nat) (m : Nat) (hm : bigLabel n k = some m) :
    m < 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0) := by
  simp only [bigLabel] at hm
  split_ifs at hm with h0 h1 h2 h3 h4
  · injection hm with hmeq; subst hmeq; omega
  · injection hm with hmeq; subst hmeq; omega
  · injection hm with hmeq; subst hmeq; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
  · injection hm with hmeq; subst hmeq; omega
  · injection hm with hmeq; subst hmeq; omega

lemma bigLabel_last_none {n : Nat} (hn : 7 ≤ n) (k : Nat) (hk1 : n - 2 ≤ k) (hk2 : k < n) :
    bigLabel n k = none := by
  simp only [bigLabel]
  split_ifs with h0 h1 h2 h3 h4 <;> try rfl
  all_goals omega

lemma bigLabel_isSome_iff {n : Nat} (hn : 7 ≤ n) (k : Nat) :
    (bigLabel n k).isSome = true ↔
      (k < 2 + (n - (3 * ((n + 2) / 3) - 2)) ∨
       (2 + (n - (3 * ((n + 2) / 3) - 2)) < k ∧
        (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 < 2 ∧
        1 + (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3 < (n + 2) / 3 - 1)) := by
  simp only [bigLabel]
  split_ifs with h0 h1 h2 h3 h4
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp [h4]
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
    constructor <;> omega

lemma bigLabel_isSome_card {n : Nat} (hn : 7 ≤ n) :
    (Finset.univ.filter (fun k : Fin n => (bigLabel n k.val).isSome)).card = (2 * n) / 3 := by
  let S0 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 2 + (n - (3 * ((n + 2) / 3) - 2)))
  let S1 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n =>
    2 + (n - (3 * ((n + 2) / 3) - 2)) < k.val ∧
    (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 < 2 ∧
    1 + (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3 < (n + 2) / 3 - 1)
  have hsub : Finset.univ.filter (fun k : Fin n => (bigLabel n k.val).isSome) = S0 ∪ S1 := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1]
    exact bigLabel_isSome_iff hn k.val
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hk1
    omega
  have hS0 : S0.card = 2 + (n - (3 * ((n + 2) / 3) - 2)) := by
    let g0 : Fin (2 + (n - (3 * ((n + 2) / 3) - 2))) → Fin n := fun i => ⟨i.val, by omega⟩
    have hg0 : Function.Injective g0 := fun a b hab => by
      dsimp [g0] at hab
      exact Fin.ext (Fin.mk.inj hab)
    have himg0 : S0 = Finset.univ.image g0 := by
      ext k
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk; exact ⟨⟨k.val, hk⟩, by ext; rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [himg0, Finset.card_image_of_injective _ hg0, Finset.card_fin]
  have hS1 : S1.card = 2 * ((n + 2) / 3 - 2) := by
    let g : (Fin ((n + 2) / 3 - 2) × Fin 2) → Fin n := fun p =>
      ⟨2 + (n - (3 * ((n + 2) / 3) - 2)) + 1 + 3 * p.1.val + p.2.val, by omega⟩
    have hginj : Function.Injective g := by
      intro a b hab
      dsimp [g] at hab
      have hv := Fin.mk.inj hab
      ext <;> omega
    have himg : S1 = Finset.univ.image g := by
      ext k
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk
        refine ⟨(⟨(k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3, by omega⟩,
                 ⟨(k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3, by omega⟩), ?_⟩
        ext
        simp only [g]
        omega
      · rintro ⟨p, rfl⟩
        simp only [g]
        refine ⟨by omega, ?_, ?_⟩ <;> omega
    rw [himg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    omega
  rw [hsub, Finset.card_union_of_disjoint hdisj, hS0, hS1]
  omega

lemma bigLabel_cases {n : Nat} (hn : 7 ≤ n) (k : Nat) (hk : k < n) :
    (k = 0 ∧ bigLabel n k = some 0) ∨
    (k = 1 ∧ 1 ≤ n - (3 * ((n + 2) / 3) - 2) ∧ bigLabel n k = some 2) ∨
    (k = 2 ∧ n - (3 * ((n + 2) / 3) - 2) = 2 ∧ bigLabel n k = some 4) ∨
    (k = 2 + (n - (3 * ((n + 2) / 3) - 2)) - 1 ∧ bigLabel n k = some 1) ∨
    (k = 2 + (n - (3 * ((n + 2) / 3) - 2)) ∧ bigLabel n k = none) ∨
    (2 + (n - (3 * ((n + 2) / 3) - 2)) < k ∧ k < n - 2 ∧
      (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 < 2 ∧
      bigLabel n k = some (2 * (1 + (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3) +
        (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3)) ∨
    (2 + (n - (3 * ((n + 2) / 3) - 2)) < k ∧ k < n - 2 ∧
      (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 = 2 ∧ bigLabel n k = none) ∨
    (n - 2 ≤ k ∧ bigLabel n k = none) := by
  by_cases hkn2 : n - 2 ≤ k
  · right; right; right; right; right; right; right
    exact ⟨hkn2, bigLabel_last_none hn k hkn2 hk⟩
  · by_cases hk0 : k = 0
    · left; refine ⟨hk0, ?_⟩; subst hk0; simp [bigLabel]
    · by_cases hk1 : k = 1
      · subst hk1
        by_cases he1 : 1 ≤ n - (3 * ((n + 2) / 3) - 2)
        · right; left; refine ⟨rfl, he1, ?_⟩
          simp only [bigLabel, Nat.reduceEqDiff, ite_false, true_and, he1, ite_true]
        · right; right; right; left; refine ⟨by omega, ?_⟩
          simp only [bigLabel, Nat.reduceEqDiff, ite_false, true_and, he1]
          split_ifs <;> first | rfl | omega
      · by_cases hk2 : k = 2
        · subst hk2
          by_cases he2 : n - (3 * ((n + 2) / 3) - 2) = 2
          · right; right; left; refine ⟨rfl, he2, ?_⟩
            simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and, true_and, he2, ite_true]
          · by_cases he1 : n - (3 * ((n + 2) / 3) - 2) = 1
            · right; right; right; left; refine ⟨by omega, ?_⟩
              simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and, true_and, he2]
              split_ifs <;> first | rfl | omega
            · right; right; right; right; left; refine ⟨by omega, ?_⟩
              simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and, true_and, he2]
              split_ifs <;> first | rfl | omega
        · by_cases hk3 : k = 3
          · subst hk3
            by_cases he2 : n - (3 * ((n + 2) / 3) - 2) = 2
            · right; right; right; left; refine ⟨by omega, ?_⟩
              simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and]
              split_ifs <;> first | rfl | omega
            · by_cases he1 : n - (3 * ((n + 2) / 3) - 2) = 1
              · right; right; right; right; left; refine ⟨by omega, ?_⟩
                simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and]
                split_ifs <;> first | rfl | omega
              · right; right; right; right; right; left
                refine ⟨by omega, by omega, by omega, ?_⟩
                simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and]
                split_ifs <;> first | rfl | omega
          · by_cases hk4 : k = 4
            · subst hk4
              by_cases he2 : n - (3 * ((n + 2) / 3) - 2) = 2
              · right; right; right; right; left; refine ⟨by omega, ?_⟩
                simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and]
                split_ifs <;> first | rfl | omega
              · right; right; right; right; right; left
                refine ⟨by omega, by omega, by omega, ?_⟩
                simp only [bigLabel, Nat.reduceEqDiff, ite_false, false_and]
                split_ifs <;> first | rfl | omega
            · have hkb : 2 + (n - (3 * ((n + 2) / 3) - 2)) < k := by omega
              have hklt : k < n - 2 := by omega
              by_cases hmod : (k - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 < 2
              · right; right; right; right; right; left
                refine ⟨hkb, hklt, hmod, ?_⟩
                simp only [bigLabel]
                split_ifs <;> first | rfl | omega
              · right; right; right; right; right; right; left
                refine ⟨hkb, hklt, by omega, ?_⟩
                simp only [bigLabel]
                split_ifs <;> first | rfl | omega

lemma bigLabel_pair_key (n k a b : Nat)
    (hc : (k = 0 ∧ n - (3 * ((n + 2) / 3) - 2) = 0 ∧ a = 0 ∧ b = 1) ∨
          (k = 0 ∧ 1 ≤ n - (3 * ((n + 2) / 3) - 2) ∧ a = 0 ∧ b = 2) ∨
          (k = 1 ∧ n - (3 * ((n + 2) / 3) - 2) = 1 ∧ a = 2 ∧ b = 1) ∨
          (k = 1 ∧ n - (3 * ((n + 2) / 3) - 2) = 2 ∧ a = 2 ∧ b = 4) ∨
          (k = 2 ∧ n - (3 * ((n + 2) / 3) - 2) = 2 ∧ a = 4 ∧ b = 1) ∨
          (∃ c, 1 ≤ c ∧ c < (n + 2) / 3 - 1 ∧ k = 2 + (n - (3 * ((n + 2) / 3) - 2)) + 3 * (c - 1) + 1 ∧ a = 2 * c ∧ b = 2 * c + 1)) :
    a % 2 = 0 ∧ 1 ≤ b ∧ ¬(a = 4 ∧ b = 2) ∧ ¬(a = 2 ∧ b = 0) ∧
    k = (if a = 0 then 0 else if a = 2 ∧ b ≤ 4 ∧ ¬ b = 3 then 1 else if a = 4 ∧ b = 1 then 2 else
      2 + (n - (3 * ((n + 2) / 3) - 2)) + 3 * (a / 2 - 1) + 1) := by
  rcases hc with ⟨hk, _, ha, hb⟩ | ⟨hk, _, ha, hb⟩ | ⟨hk, _, ha, hb⟩ | ⟨hk, _, ha, hb⟩ | ⟨hk, _, ha, hb⟩ |
    ⟨c, hc1, _, hk, ha, hb⟩
  · subst ha hb; simp [hk]
  · subst ha hb; simp [hk]
  · subst ha hb; simp [hk]
  · subst ha hb; simp [hk]
  · subst ha hb; simp [hk]
  · subst ha hb; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    split_ifs <;> omega

lemma bigLabel_shift_inj {n : Nat} (hn : 7 ≤ n) :
    let w := 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)
    let Q : Fin w → Finset (Fin n) := fun j => Finset.univ.filter (fun k : Fin n => bigLabel n k.val = some j.val)
    let L := fun (k : Fin n) (j : Fin w) => xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ Q j))
    Function.Injective L := by
  intro w Q L k₁ k₂ heq
  by_contra hne
  have hw4 : 4 ≤ w := by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
  have hmem : ∀ (k : Fin n) (j : Fin w),
      L k j = true ↔ ((bigLabel n k.val = some j.val) ≠ (bigLabel n ((k.val + 1) % n) = some j.val)) := by
    intro k j
    simp only [L, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : bigLabel n k.val = some j.val <;> by_cases h2 : bigLabel n ((k.val + 1) % n) = some j.val <;>
      simp [h1, h2]
  have hne_iff : ∀ a b c d : Prop, ((a ≠ b) ↔ (c ≠ d)) → ((a ↔ ¬b) ↔ (c ↔ ¬d)) := by
    intro a b c d h; tauto
  have hset_eq : ∀ m : Nat, m < w →
      (((bigLabel n k₁.val = some m) ↔ ¬(bigLabel n ((k₁.val + 1) % n) = some m)) ↔
       ((bigLabel n k₂.val = some m) ↔ ¬(bigLabel n ((k₂.val + 1) % n) = some m))) := by
    intro m hm
    have hj := congrFun heq ⟨m, hm⟩
    have h1 := hmem k₁ ⟨m, hm⟩
    have h2 := hmem k₂ ⟨m, hm⟩
    rw [hj] at h1
    exact hne_iff _ _ _ _ (h1.symm.trans h2)
  have hpair : ∀ k : Fin n,
      (k.val = n - 2 ∧ bigLabel n k.val = none ∧ bigLabel n ((k.val + 1) % n) = none) ∨
      (∃ m, m < w ∧ ((bigLabel n k.val = some m ∧ bigLabel n ((k.val + 1) % n) = none) ∨
                     (bigLabel n k.val = none ∧ bigLabel n ((k.val + 1) % n) = some m)) ∧
        ((k.val = n - 1 ∧ m = 0) ∨
         (k.val = 2 + (n - (3 * ((n + 2) / 3) - 2)) - 1 ∧ m = 1) ∨
         (∃ b, 1 ≤ b ∧ b < (n + 2) / 3 - 1 ∧ k.val = 2 + (n - (3 * ((n + 2) / 3) - 2)) + 3 * (b - 1) ∧ m = 2 * b) ∨
         (∃ b, 1 ≤ b ∧ b < (n + 2) / 3 - 1 ∧ k.val = 2 + (n - (3 * ((n + 2) / 3) - 2)) + 3 * (b - 1) + 2 ∧ m = 2 * b + 1))) ∨
      (∃ a b, a < w ∧ b < w ∧ a ≠ b ∧ bigLabel n k.val = some a ∧ bigLabel n ((k.val + 1) % n) = some b ∧
        ((k.val = 0 ∧ n - (3 * ((n + 2) / 3) - 2) = 0 ∧ a = 0 ∧ b = 1) ∨
         (k.val = 0 ∧ 1 ≤ n - (3 * ((n + 2) / 3) - 2) ∧ a = 0 ∧ b = 2) ∨
         (k.val = 1 ∧ n - (3 * ((n + 2) / 3) - 2) = 1 ∧ a = 2 ∧ b = 1) ∨
         (k.val = 1 ∧ n - (3 * ((n + 2) / 3) - 2) = 2 ∧ a = 2 ∧ b = 4) ∨
         (k.val = 2 ∧ n - (3 * ((n + 2) / 3) - 2) = 2 ∧ a = 4 ∧ b = 1) ∨
         (∃ c, 1 ≤ c ∧ c < (n + 2) / 3 - 1 ∧ k.val = 2 + (n - (3 * ((n + 2) / 3) - 2)) + 3 * (c - 1) + 1 ∧ a = 2 * c ∧ b = 2 * c + 1))) := by
    intro k
    rcases bigLabel_cases hn k.val k.isLt with
      ⟨hk0, ha⟩ | ⟨hk1, he1, ha⟩ | ⟨hk2, he2, ha⟩ | ⟨hkb, ha⟩ | ⟨hkb, ha⟩ |
      ⟨hkb, hklt, hmod3, ha⟩ | ⟨hkb, hklt, hmod3, ha⟩ | ⟨hkn2, ha⟩
    · have hk1lt : 1 < n := by omega
      have hmodn : (k.val + 1) % n = 1 := by rw [hk0]; exact Nat.mod_eq_of_lt hk1lt
      rw [hmodn]
      rcases bigLabel_cases hn 1 hk1lt with
        ⟨_, _⟩ | ⟨_, he1, hb⟩ | ⟨_, _, _⟩ | ⟨hb0, hb⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
      · omega
      · right; right; refine ⟨0, 2, by omega, by omega, by omega, ha, hb, Or.inr (Or.inl ⟨hk0, he1, rfl, rfl⟩)⟩
      · omega
      · right; right; refine ⟨0, 1, by omega, by omega, by omega, ha, hb, Or.inl ⟨hk0, by omega, rfl, rfl⟩⟩
      all_goals omega
    · have hk1lt : 2 < n := by omega
      have hmodn : (k.val + 1) % n = 2 := by rw [hk1]; exact Nat.mod_eq_of_lt hk1lt
      rw [hmodn]
      rcases bigLabel_cases hn 2 hk1lt with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, he2, hb⟩ | ⟨hb0, hb⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
      · omega
      · omega
      · right; right; refine ⟨2, 4, by omega, by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega, by omega, ha, hb,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1, he2, rfl, rfl⟩)))⟩
      · right; right; refine ⟨2, 1, by omega, by omega, by omega, ha, hb,
          Or.inr (Or.inr (Or.inl ⟨hk1, by omega, rfl, rfl⟩))⟩
      all_goals omega
    · have hk1lt : 3 < n := by omega
      have hmodn : (k.val + 1) % n = 3 := by rw [hk2]; exact Nat.mod_eq_of_lt hk1lt
      rw [hmodn]
      rcases bigLabel_cases hn 3 hk1lt with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, hb⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
      all_goals (try omega)
      right; right; refine ⟨4, 1, by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega, by omega, by omega, ha, hb,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk2, he2, rfl, rfl⟩))))⟩
    · have hb_lt : 2 + (n - (3 * ((n + 2) / 3) - 2)) < n := by omega
      have hmodn : (k.val + 1) % n = 2 + (n - (3 * ((n + 2) / 3) - 2)) := by
        rw [hkb, Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt hb_lt
      rw [hmodn]
      have hb_none : bigLabel n (2 + (n - (3 * ((n + 2) / 3) - 2))) = none := by
        rcases bigLabel_cases hn (2 + (n - (3 * ((n + 2) / 3) - 2))) hb_lt with
          ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, hb⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, hb⟩
        all_goals first | omega | exact hb
      right; left; refine ⟨1, by omega, Or.inl ⟨ha, hb_none⟩, Or.inr (Or.inl ⟨hkb, rfl⟩)⟩
    · have hb_lt : 2 + (n - (3 * ((n + 2) / 3) - 2)) + 1 < n := by omega
      have hmodn : (k.val + 1) % n = 2 + (n - (3 * ((n + 2) / 3) - 2)) + 1 := by
        rw [hkb]; exact Nat.mod_eq_of_lt hb_lt
      rw [hmodn]
      rcases bigLabel_cases hn (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1) hb_lt with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
      all_goals (try omega)
      have hb' : bigLabel n (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1) = some 2 := by simpa using hb
      right; left; refine ⟨2, by omega, Or.inr ⟨ha, hb'⟩, Or.inr (Or.inr (Or.inl ⟨1, by omega, by omega, hkb, rfl⟩))⟩
    · have hk1lt : k.val + 1 < n := by omega
      have hmodn : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hk1lt
      rw [hmodn]
      by_cases hm0 : (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 = 0
      · have hsucc_mod : (k.val + 1 - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 = 1 := by omega
        have hsucc_div : (k.val + 1 - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3 =
            (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3 := by omega
        rcases bigLabel_cases hn (k.val + 1) hk1lt with
          ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
        all_goals (try omega)
        set c := 1 + (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3
        have ha' : bigLabel n k.val = some (2 * c) := by rw [ha, hm0]; rfl
        have hb' : bigLabel n (k.val + 1) = some (2 * c + 1) := by rw [hb, hsucc_mod, hsucc_div]
        have hc_lt : c < (n + 2) / 3 - 1 := by omega
        have ha_lt : 2 * c < w := by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
        have hb_lt : 2 * c + 1 < w := by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
        right; right; refine ⟨2 * c, 2 * c + 1, ha_lt, hb_lt, by omega, ha', hb',
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, by omega, hc_lt, by omega, rfl, rfl⟩))))⟩
      · have hm1 : (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 = 1 := by omega
        have hb_none : bigLabel n (k.val + 1) = none := by
          rcases bigLabel_cases hn (k.val + 1) hk1lt with
            ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, hb⟩
          all_goals first | omega | exact hb
        set c := 1 + (k.val - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3
        have ha' : bigLabel n k.val = some (2 * c + 1) := by rw [ha, hm1]
        have hc_lt : c < (n + 2) / 3 - 1 := by omega
        have ha_lt : 2 * c + 1 < w := by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
        right; left; refine ⟨2 * c + 1, ha_lt, Or.inl ⟨ha', hb_none⟩,
          Or.inr (Or.inr (Or.inr ⟨c, by omega, hc_lt, by omega, rfl⟩))⟩
    · have hk1lt : k.val + 1 < n := by omega
      have hmodn : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hk1lt
      rw [hmodn]
      rcases bigLabel_cases hn (k.val + 1) hk1lt with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, hb⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩
      all_goals (try omega)
      have hsucc_mod : (k.val + 1 - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) % 3 = 0 := by omega
      set b := 1 + (k.val + 1 - (2 + (n - (3 * ((n + 2) / 3) - 2)) + 1)) / 3
      have hb' : bigLabel n (k.val + 1) = some (2 * b) := by rw [hb, hsucc_mod]; rfl
      have hb_lt : b < (n + 2) / 3 - 1 := by omega
      have hm_lt : 2 * b < w := by dsimp [w]; by_cases hn9 : n = 9 <;> simp [hn9] <;> omega
      right; left; refine ⟨2 * b, hm_lt, Or.inr ⟨ha, hb'⟩,
        Or.inr (Or.inr (Or.inl ⟨b, by omega, hb_lt, by omega, rfl⟩))⟩
    · by_cases hk_last : k.val = n - 1
      · have hmodn : (k.val + 1) % n = 0 := by rw [hk_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hmodn]
        have h0 : bigLabel n 0 = some 0 := by simp [bigLabel]
        right; left; refine ⟨0, by omega, Or.inr ⟨ha, h0⟩, Or.inl ⟨hk_last, rfl⟩⟩
      · have hk_n2 : k.val = n - 2 := by omega
        have hmodn : (k.val + 1) % n = n - 1 := by rw [hk_n2, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmodn]
        have h_none : bigLabel n (n - 1) = none := bigLabel_last_none hn (n - 1) (by omega) (by omega)
        left; exact ⟨hk_n2, ha, h_none⟩
  rcases hpair k₁ with ⟨hk1_val, h1a, h1b⟩ | ⟨m₁, hm₁, h1m, h1case⟩ | ⟨a₁, b₁, ha₁, hb₁, hab₁, h1a, h1b, h1case⟩ <;>
  rcases hpair k₂ with ⟨hk2_val, h2a, h2b⟩ | ⟨m₂, hm₂, h2m, h2case⟩ | ⟨a₂, b₂, ha₂, hb₂, hab₂, h2a, h2b, h2case⟩
  · exact hne (Fin.ext (hk1_val.trans hk2_val.symm))
  · exfalso
    have := hset_eq m₂ hm₂
    rcases h2m with ⟨p, q'⟩ | ⟨p, q'⟩ <;> simp_all
  · exfalso
    have := hset_eq a₂ ha₂
    simp_all [hab₂]
  · exfalso
    have := hset_eq m₁ hm₁
    rcases h1m with ⟨p, q'⟩ | ⟨p, q'⟩ <;> simp_all
  · have hm_eq : m₁ = m₂ := by
      have h12 := hset_eq m₁ hm₁
      rcases h1m with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases h2m with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;> simp_all
    subst hm_eq
    apply hne; ext
    rcases h1case with ⟨k1v, m0⟩ | ⟨k1v, m1⟩ | ⟨b1, _, _, k1v, m2b1⟩ | ⟨b1, _, _, k1v, m2b1⟩ <;>
    rcases h2case with ⟨k2v, n0⟩ | ⟨k2v, n1⟩ | ⟨b2, _, _, k2v, m2b2⟩ | ⟨b2, _, _, k2v, m2b2⟩ <;> omega
  · exfalso
    have h_a2 := hset_eq a₂ ha₂
    have h_b2 := hset_eq b₂ hb₂
    rcases h1m with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · have ha2 : a₂ = m₁ := by
        by_contra hne_a
        have hs : m₁ ≠ a₂ := fun h => hne_a h.symm
        simp [p1, q1, h2a, h2b, hab₂.symm, hs] at h_a2
      have hb2 : b₂ = m₁ := by
        by_contra hne_b
        have hs : m₁ ≠ b₂ := fun h => hne_b h.symm
        simp [p1, q1, h2a, h2b, hab₂, hs] at h_b2
      exact hab₂ (ha2.trans hb2.symm)
    · have ha2 : a₂ = m₁ := by
        by_contra hne_a
        have hs : m₁ ≠ a₂ := fun h => hne_a h.symm
        simp [p1, q1, h2a, h2b, hab₂.symm, hs] at h_a2
      have hb2 : b₂ = m₁ := by
        by_contra hne_b
        have hs : m₁ ≠ b₂ := fun h => hne_b h.symm
        simp [p1, q1, h2a, h2b, hab₂, hs] at h_b2
      exact hab₂ (ha2.trans hb2.symm)
  · exfalso
    have := hset_eq a₁ ha₁
    simp_all [hab₁.symm]
  · exfalso
    have h_a1 := hset_eq a₁ ha₁
    have h_b1 := hset_eq b₁ hb₁
    rcases h2m with ⟨p2, q2⟩ | ⟨p2, q2⟩
    · have ha1 : a₁ = m₂ := by
        by_contra hne_a
        have hs : m₂ ≠ a₁ := fun h => hne_a h.symm
        simp [p2, q2, h1a, h1b, hab₁.symm, hs] at h_a1
      have hb1 : b₁ = m₂ := by
        by_contra hne_b
        have hs : m₂ ≠ b₁ := fun h => hne_b h.symm
        simp [p2, q2, h1a, h1b, hab₁, hs] at h_b1
      exact hab₁ (ha1.trans hb1.symm)
    · have ha1 : a₁ = m₂ := by
        by_contra hne_a
        have hs : m₂ ≠ a₁ := fun h => hne_a h.symm
        simp [p2, q2, h1a, h1b, hab₁.symm, hs] at h_a1
      have hb1 : b₁ = m₂ := by
        by_contra hne_b
        have hs : m₂ ≠ b₁ := fun h => hne_b h.symm
        simp [p2, q2, h1a, h1b, hab₁, hs] at h_b1
      exact hab₁ (ha1.trans hb1.symm)
  · have hpair_eq : (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
      have ha := hset_eq a₁ ha₁
      have hb := hset_eq b₁ hb₁
      have ha_in : a₁ = a₂ ∨ a₁ = b₂ := by
        by_contra hnot
        have hnot1 : a₂ ≠ a₁ := fun h => hnot (Or.inl h.symm)
        have hnot2 : b₂ ≠ a₁ := fun h => hnot (Or.inr h.symm)
        simp [h1a, h1b, h2a, h2b, hab₁.symm, hnot1, hnot2] at ha
      have hb_in : b₁ = a₂ ∨ b₁ = b₂ := by
        by_contra hnot
        have hnot1 : a₂ ≠ b₁ := fun h => hnot (Or.inl h.symm)
        have hnot2 : b₂ ≠ b₁ := fun h => hnot (Or.inr h.symm)
        simp [h1a, h1b, h2a, h2b, hab₁, hnot1, hnot2] at hb
      rcases ha_in with h1 | h1 <;> rcases hb_in with h2 | h2
      · exact False.elim (hab₁ (h1.trans h2.symm))
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact False.elim (hab₁ (h1.trans h2.symm))
    rcases bigLabel_pair_key n k₁.val a₁ b₁ h1case with ⟨ha1e, hb1p, h1_42, h1_20, hk1_eq⟩
    rcases bigLabel_pair_key n k₂.val a₂ b₂ h2case with ⟨ha2e, hb2p, h2_42, h2_20, hk2_eq⟩
    have hab_same : a₁ = a₂ ∧ b₁ = b₂ := by
      rcases hpair_eq with hsame | ⟨hsw1, hsw2⟩
      · exact hsame
      · exfalso
        rcases h1case with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
          ⟨c1, _, _, _, rfl, rfl⟩ <;> omega
    apply hne; ext
    rw [hk1_eq, hk2_eq, hab_same.1, hab_same.2]

lemma small_ok_3 :
    let Q : Fin 2 → Finset (Fin 3) := fun j => {⟨j.val, by omega⟩}
    (∑ j : Fin 2, (Q j).card = 2) ∧
    Function.Injective (fun (k : Fin 3) (j : Fin 2) =>
      xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∈ Q j))) := by
  decide

lemma small_ok_4 :
    let Q : Fin 2 → Finset (Fin 4) := fun j => {⟨j.val, by omega⟩}
    (∑ j : Fin 2, (Q j).card = 2) ∧
    Function.Injective (fun (k : Fin 4) (j : Fin 2) =>
      xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ ∈ Q j))) := by
  decide

lemma small_ok_5 :
    let Q : Fin 3 → Finset (Fin 5) := fun j => {⟨j.val, by omega⟩}
    (∑ j : Fin 3, (Q j).card = 3) ∧
    Function.Injective (fun (k : Fin 5) (j : Fin 3) =>
      xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∈ Q j))) := by
  decide

lemma small_ok_6 :
    let Q : Fin 4 → Finset (Fin 6) := fun j => {⟨j.val, by omega⟩}
    (∑ j : Fin 4, (Q j).card = 4) ∧
    Function.Injective (fun (k : Fin 6) (j : Fin 4) =>
      xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ ∈ Q j))) := by
  decide

lemma exists_of_w_le_h {n h : Nat} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (hw : (if n ≤ 6 then (2 * n) / 3 else 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)) ≤ h) :
    ∃ P : Fin h → Finset (Fin n),
      Function.Injective (lbl σ P) ∧ ∑ j : Fin h, (P j).card = (2 * n) / 3 := by
  rcases cycle_equiv hn σ hσ with ⟨e, he⟩
  have hexists_Q : ∃ Q : Fin (if n ≤ 6 then (2 * n) / 3 else 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)) → Finset (Fin n),
      (∑ j, (Q j).card = (2 * n) / 3) ∧
      Function.Injective (fun (k : Fin n) j =>
        xor (decide (k ∈ Q j)) (decide (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ Q j))) := by
    by_cases hn6 : n ≤ 6
    · have hn36 : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases hn36 with rfl | rfl | rfl | rfl
      · exact ⟨_, small_ok_3.1, small_ok_3.2⟩
      · exact ⟨_, small_ok_4.1, small_ok_4.2⟩
      · exact ⟨_, small_ok_5.1, small_ok_5.2⟩
      · exact ⟨_, small_ok_6.1, small_ok_6.2⟩
    · have hn7 : 7 ≤ n := by omega
      have hw0_eq : (if n ≤ 6 then (2 * n) / 3 else 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)) =
          2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0) := by
        simp [hn6]
      rw [hw0_eq]
      let Q0 : Fin (2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)) → Finset (Fin n) := fun j =>
        Finset.univ.filter (fun k : Fin n => bigLabel n k.val = some j.val)
      refine ⟨Q0, ?_, ?_⟩
      · have hdisj : ∀ j₁ j₂ : Fin (2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)),
            j₁ ≠ j₂ → Disjoint (Q0 j₁) (Q0 j₂) := by
          intro j₁ j₂ hne
          rw [Finset.disjoint_left]
          intro k h1 h2
          simp only [Q0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          apply hne; ext; exact Option.some.inj (h1.symm.trans h2)
        have hbi : (Finset.univ : Finset (Fin (2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)))).biUnion Q0 =
            Finset.univ.filter (fun k : Fin n => (bigLabel n k.val).isSome) := by
          ext k
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Q0, Finset.mem_filter]
          constructor
          · rintro ⟨j, hj⟩; rw [hj]; rfl
          · intro hsome
            rcases Option.isSome_iff_exists.mp hsome with ⟨m, hm⟩
            have hm_lt : m < 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0) := bigLabel_lt hn7 k.val m hm
            exact ⟨⟨m, hm_lt⟩, hm⟩
        rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne), hbi]
        exact bigLabel_isSome_card hn7
      · exact bigLabel_shift_inj hn7
  rcases hexists_Q with ⟨Q, hQcost, hQinj⟩
  let w := if n ≤ 6 then (2 * n) / 3 else 2 * ((n + 2) / 3) - 2 + (if n = 9 then 1 else 0)
  have hw_lt : ∀ j : Fin w, j.val < h := fun j => lt_of_lt_of_le j.isLt hw
  let P : Fin h → Finset (Fin n) := fun j =>
    if hj : j.val < w then (Q ⟨j.val, hj⟩).image e else ∅
  refine ⟨P, ?_, ?_⟩
  · intro x y hxy
    apply e.symm.injective
    apply hQinj
    ext j
    have hj := congrFun hxy ⟨j.val, hw_lt j⟩
    have hPj : P ⟨j.val, hw_lt j⟩ = (Q j).image e := by
      dsimp [P]
      exact dif_pos j.isLt
    simp only [lbl, hPj] at hj
    have hmem1 : ∀ z : Fin n, z ∈ (Q j).image e ↔ e.symm z ∈ Q j := by
      intro z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro ha; exact ⟨e.symm z, ha, e.apply_symm_apply z⟩
    have hesym : ∀ k : Fin n, e.symm (σ (e k)) = ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro k
      rw [he k, e.symm_apply_apply]
    have h1 : x ∈ (Q j).image e ↔ e.symm x ∈ Q j := hmem1 x
    have h2 : σ x ∈ (Q j).image e ↔ ⟨((e.symm x).val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ Q j := by
      rw [hmem1 (σ x), ← hesym (e.symm x), e.apply_symm_apply]
    have h3 : y ∈ (Q j).image e ↔ e.symm y ∈ Q j := hmem1 y
    have h4 : σ y ∈ (Q j).image e ↔ ⟨((e.symm y).val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ Q j := by
      rw [hmem1 (σ y), ← hesym (e.symm y), e.apply_symm_apply]
    have dec_iff : ∀ (A B : Prop) [dA : Decidable A] [dB : Decidable B], (A ↔ B) → @decide A dA = @decide B dB := by
      intro A B dA dB hab
      cases dA with
      | isTrue ha => cases dB with
        | isTrue hb => rfl
        | isFalse hb => exact False.elim (hb (hab.mp ha))
      | isFalse ha => cases dB with
        | isTrue hb => exact False.elim (ha (hab.mpr hb))
        | isFalse hb => rfl
    have hx1' := dec_iff _ _ h1
    have hx2' := dec_iff _ _ h2
    have hy1' := dec_iff _ _ h3
    have hy2' := dec_iff _ _ h4
    rw [hx1', hx2', hy1', hy2'] at hj
    exact hj
  · calc ∑ j : Fin h, (P j).card
        = ∑ j : Fin h, (if hj : j.val < w then (Q ⟨j.val, hj⟩).card else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j.val < w
          · simp [P, hj, Finset.card_image_of_injective _ e.injective]
          · simp [P, hj]
      _ = ∑ j : Fin w, (Q j).card := by
          let f : Fin w → Fin h := fun j => ⟨j.val, hw_lt j⟩
          have hfinj : Function.Injective f := fun a b hab => by
            dsimp [f] at hab
            exact Fin.ext (Fin.mk.inj hab)
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin h)) (fun j => j.val < w)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ j.val < w),
              (if hj : j.val < w then (Q ⟨j.val, hj⟩).card else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [hj]
          rw [hzero, add_zero]
          have hmap : Finset.univ.filter (fun j : Fin h => j.val < w) = Finset.univ.image f := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [hmap, Finset.sum_image (fun a _ b _ hab => hfinj hab)]
          apply Finset.sum_congr rfl
          intro j _
          simp [f, j.isLt]
      _ = (2 * n) / 3 := hQcost

end PEqualNP.Outside.L_lib_1755

theorem PEqualNP.Outside.L_lib_1755 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  let q := (n+2)/3
  let c := (2*n)/3
  let w := if n ≤ 6 then c else 2*q - 2 + (if n = 9 then 1 else 0)
  (∀ P, works P → c ≤ cost P ∧ 2*n ≤ h + 2*cost P + 2) ∧
  ((∃ P, works P ∧ cost P = c) ↔ w ≤ h)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n h σ hn hσ
  dsimp only
  constructor
  · intro P hP
    have hinj := (PEqualNP.Outside.L_lib_1755.works_iff_inj hn σ hσ P).mp hP
    exact ⟨PEqualNP.Outside.L_lib_1755.c_le_cost σ P hinj,
           PEqualNP.Outside.L_lib_1755.two_n_le_h_add_two_cost σ P hinj⟩
  · constructor
    · rintro ⟨P, hP, hcost⟩
      have hinj := (PEqualNP.Outside.L_lib_1755.works_iff_inj hn σ hσ P).mp hP
      convert PEqualNP.Outside.L_lib_1755.w_le_h_of_works hn σ hσ P hinj hcost
    · intro hw
      rcases PEqualNP.Outside.L_lib_1755.exists_of_w_le_h hn σ hσ (by convert hw) with ⟨P, hinj, hcost⟩
      exact ⟨P, (PEqualNP.Outside.L_lib_1755.works_iff_inj hn σ hσ P).mpr hinj, hcost⟩
