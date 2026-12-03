import Mathlib

namespace PEqualNP.Outside.L_lib_7720

open Finset

private def support {N : ℕ} (u : Fin N → Bool) : Finset (Fin N) :=
  univ.filter (fun i => u i = true)

private def indicator {N : ℕ} (A : Finset (Fin N)) (i : Fin N) : Bool :=
  decide (i ∈ A)

private def minterm {N : ℕ} (A : Finset (Fin N)) (u : Fin N → Bool) : Bool :=
  decide (∀ i ∈ A, u i = true)

private theorem discrepancy {N Q : ℕ} (r : Fin Q → ℕ)
    (z : Fin Q → (Fin N → Bool) → (Fin Q → Bool) → (Fin N → Bool))
    (O : ((Fin N → Bool) → Bool) → (Fin N → Bool) → Fin Q → Bool)
    (out : (Fin N → Bool) → (Fin Q → Bool) → Bool)
    (hz : ∀ (q : Fin Q) (x1 x2 : Fin N → Bool) (o1 o2 : Fin Q → Bool),
      (∀ i, x1 i = true → x2 i = true) →
      (∀ j : Fin Q, j.val < q.val → o1 j = true → o2 j = true) →
      ∀ i, z q x1 o1 i = true → z q x2 o2 i = true)
    (hO : ∀ f x q, O f x q = (decide (r q < (support (z q x (O f x))).card) ||
      (decide ((support (z q x (O f x))).card = r q) && f (z q x (O f x)))))
    (hout : ∀ (x1 x2 : Fin N → Bool) (o1 o2 : Fin Q → Bool),
      (∀ i, x1 i = true → x2 i = true) → (∀ q, o1 q = true → o2 q = true) →
      out x1 o1 = true → out x2 o2 = true)
    (A y : Finset (Fin N)) (hAy : A ⊆ y)
    (hA : out (indicator A) (O (minterm A) (indicator A)) = true)
    (hy : out (indicator y) (O (fun _ => false) (indicator y)) = false) :
    ∃ q, let S := support (z q (indicator A) (O (minterm A) (indicator A)))
         let T := support (z q (indicator y) (O (fun _ => false) (indicator y)))
         A ⊆ S ∧ S.card = r q ∧ S = T := by
  classical
  let a := O (minterm A) (indicator A)
  let b := O (fun _ => false) (indicator y)
  have hx : ∀ i, indicator A i = true → indicator y i = true := by
    intro i hi
    simpa [indicator] using hAy (by simpa [indicator] using hi : i ∈ A)
  let D := univ.filter (fun q : Fin Q => a q = true ∧ b q = false)
  have hD : D.Nonempty := by
    by_contra he
    have hab : ∀ q, a q = true → b q = true := by
      intro q ha
      cases hb : b q with
      | false => exact (he ⟨q, by simp [D, ha, hb]⟩).elim
      | true => rfl
    exact Bool.false_ne_true (hy.symm.trans (hout _ _ _ _ hx hab hA))
  let q := D.min' hD
  have hq : q ∈ D := min'_mem _ _
  have hbad : a q = true ∧ b q = false := by simpa [D] using hq
  have hp : ∀ j : Fin Q, j.val < q.val → a j = true → b j = true := by
    intro j hj ha
    cases hb : b j with
    | false =>
      have hjD : j ∈ D := by simp [D, ha, hb]
      exact (not_le_of_gt (show j < q from hj) (min'_le _ _ hjD)).elim
    | true => rfl
  let S := support (z q (indicator A) a)
  let T := support (z q (indicator y) b)
  have hST : S ⊆ T := by
    intro i hi
    simpa [T, support] using hz q _ _ a b hx hp i (by simpa [S, support] using hi)
  have hle : S.card ≤ T.card := card_le_card hST
  have hT : ¬ r q < T.card := by
    have h := hO (fun _ => false) (indicator y) q
    change b q = (decide (r q < T.card) || (decide (T.card = r q) && false)) at h
    simpa [hbad.2] using h
  have hS : r q < S.card ∨ S.card = r q ∧ minterm A (z q (indicator A) a) = true := by
    have h := hO (minterm A) (indicator A) q
    change a q = (decide (r q < S.card) ||
      (decide (S.card = r q) && minterm A (z q (indicator A) a))) at h
    have hh := h.symm.trans hbad.1
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hh
  obtain ⟨he, hm⟩ := hS.resolve_left (by omega)
  have hsub : A ⊆ S := by
    intro i hi
    simpa [S, support] using (of_decide_eq_true hm) i hi
  have hTS : T.card ≤ S.card := by omega
  exact ⟨q, hsub, he, eq_of_subset_of_card_le hST hTS⟩


private theorem countLeft {N m W r d : ℕ}
    (C : Finset (Finset (Fin N) × Finset (Fin N))) (S : Finset (Fin N) → Finset (Fin N))
    (hC : ∀ A y, (A, y) ∈ C → A.card = m ∧ y.card = m + W ∧ A ⊆ y ∧
      A ⊆ S A ∧ (S A).card = r ∧ ((y ∩ S A) \ A).card = d) :
    C.card ≤ N.choose m * (r - m).choose d * (N - r).choose (W - d) := by
  classical
  let U : Finset (Fin N) := Finset.univ
  let B := (U.powersetCard m).filter (fun A => A ⊆ S A ∧ (S A).card = r)
  let F (A : Finset (Fin N)) :=
    ((S A \ A).powersetCard d) ×ˢ ((U \ S A).powersetCard (W - d))
  let encode (p : Finset (Fin N) × Finset (Fin N)) :
      Σ _ : Finset (Fin N), Finset (Fin N) × Finset (Fin N) :=
    ⟨p.1, ((p.2 ∩ S p.1) \ p.1, p.2 \ S p.1)⟩
  let decode (p : Σ _ : Finset (Fin N), Finset (Fin N) × Finset (Fin N)) :=
    (p.1, (p.1 ∪ p.2.1) ∪ p.2.2)
  have recover (p : Finset (Fin N) × Finset (Fin N)) (hp : p ∈ C) :
      decode (encode p) = p := by
    rcases p with ⟨A, y⟩
    obtain ⟨_, _, hAy, _, _, _⟩ := hC A y hp
    change (A, (A ∪ ((y ∩ S A) \ A)) ∪ (y \ S A)) = (A, y)
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have hx : x ∈ A → x ∈ y := fun hx => hAy hx
    tauto
  have hinj : C.card ≤ (B.sigma F).card := by
    apply Finset.card_le_card_of_injOn encode
    · intro p hp
      rcases p with ⟨A, y⟩
      obtain ⟨hm, hy, hAy, hAS, hr, hd⟩ := hC A y hp
      have hAinter : A ⊆ y ∩ S A := fun _ hx => Finset.mem_inter.mpr ⟨hAy hx, hAS hx⟩
      have hci := Finset.card_sdiff_add_card_eq_card hAinter
      have hout : y \ S A = y \ (y ∩ S A) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hco : (y \ S A).card + (y ∩ S A).card = y.card := by
        rw [hout]
        exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have hW : (y \ S A).card = W - d := by omega
      change (⟨A, ((y ∩ S A) \ A, y \ S A)⟩ :
        Σ _ : Finset (Fin N), Finset (Fin N) × Finset (Fin N)) ∈ B.sigma F
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ A, hm⟩, hAS, hr⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff_left A Finset.inter_subset_right, hd⟩,
          Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff_left (S A) (Finset.subset_univ y), hW⟩⟩
    · intro p hp q hq heq
      exact (recover p hp).symm.trans ((congrArg decode heq).trans (recover q hq))
  have hU : U.card = N := by simp [U]
  have hB : B.card ≤ N.choose m := by
    calc
      B.card ≤ (U.powersetCard m).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = N.choose m := by rw [Finset.card_powersetCard, hU]
  have hF (A : Finset (Fin N)) (hA : A ∈ B) :
      (F A).card = (r - m).choose d * (N - r).choose (W - d) := by
    obtain ⟨hAm, hAS, hr⟩ := Finset.mem_filter.mp hA
    have hm := (Finset.mem_powersetCard.mp hAm).2
    have hinner : (S A \ A).card = r - m := by
      rw [Finset.card_sdiff_of_subset hAS, hr, hm]
    have houter : (U \ S A).card = N - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ (S A)), hU, hr]
    simp only [F, Finset.card_product, Finset.card_powersetCard, hinner, houter]
  calc
    C.card ≤ (B.sigma F).card := hinj
    _ = B.card * ((r - m).choose d * (N - r).choose (W - d)) := by
      rw [Finset.card_sigma, Finset.sum_const_nat hF]
    _ ≤ N.choose m * (r - m).choose d * (N - r).choose (W - d) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hB


open scoped BigOperators

private theorem countRight {N m W d : ℕ}
    (C : Finset (Finset (Fin N) × Finset (Fin N)))
    (T : Finset (Fin N) → Finset (Fin N))
    (hC : ∀ A y, (A, y) ∈ C →
      A.card = m ∧ y.card = m + W ∧ A ⊆ y ∧ A ⊆ T y ∧ ((y ∩ T y) \ A).card = d) :
    C.card ≤ N.choose (m + W) * (m + d).choose d := by
  classical
  let Y := C.image Prod.snd
  have hy : ∀ y ∈ Y, y.card = m + W ∧ (y ∩ T y).card = m + d := by
    intro y hy
    obtain ⟨⟨A, z⟩, haz, hz⟩ := Finset.mem_image.mp hy
    change z = y at hz
    subst z
    obtain ⟨hm, hsize, hay, haT, hd⟩ := hC A y haz
    refine ⟨hsize, ?_⟩
    have hi := Finset.card_sdiff_add_card_eq_card (Finset.subset_inter hay haT)
    rw [hd, hm, Nat.add_comm d m] at hi
    exact hi.symm
  let D (y : Finset (Fin N)) := (y ∩ T y).powersetCard d
  let f (p : Finset (Fin N) × Finset (Fin N)) : Σ _ : Finset (Fin N), Finset (Fin N) :=
    ⟨p.2, (p.2 ∩ T p.2) \ p.1⟩
  have hCD : C.card ≤ (Y.sigma D).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨A, y⟩ hAy
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Prod.snd hAy,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, (hC A y hAy).2.2.2.2⟩⟩
    · rintro ⟨A, y⟩ hAy ⟨B, z⟩ hBz hab
      have hyz : y = z := congrArg Sigma.fst hab
      subst z
      have hd : (y ∩ T y) \ A = (y ∩ T y) \ B :=
        congrArg (fun p : Σ _ : Finset (Fin N), Finset (Fin N) => p.2) hab
      obtain ⟨_, _, hay, haT, _⟩ := hC A y hAy
      obtain ⟨_, _, hby, hbT, _⟩ := hC B y hBz
      have hAB : A = B := by
        calc
          A = (y ∩ T y) \ ((y ∩ T y) \ A) :=
            (Finset.sdiff_sdiff_eq_self (Finset.subset_inter hay haT)).symm
          _ = (y ∩ T y) \ ((y ∩ T y) \ B) := by rw [hd]
          _ = B := Finset.sdiff_sdiff_eq_self (Finset.subset_inter hby hbT)
      exact congrArg (fun X => (X, y)) hAB
  have hY : Y.card ≤ N.choose (m + W) := by
    calc
      Y.card ≤ ((Finset.univ : Finset (Fin N)).powersetCard (m + W)).card :=
        Finset.card_le_card fun y hmem =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hy y hmem).1⟩
      _ = N.choose (m + W) := by simp
  calc
    C.card ≤ (Y.sigma D).card := hCD
    _ = ∑ y ∈ Y, (D y).card := Finset.card_sigma _ _
    _ = Y.card * (m + d).choose d := by
      apply Finset.sum_const_nat
      intro y hmem
      simp [D, (hy y hmem).2]
    _ ≤ N.choose (m + W) * (m + d).choose d := Nat.mul_le_mul_right _ hY

private def extraPairs (N m W : ℕ) : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
  ((univ : Finset (Fin N)).powersetCard m).sigma
    (fun A => (univ \ A).powersetCard W)

private def assemble {N : ℕ} (p : Σ _ : Finset (Fin N), Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) := (p.1, p.1 ∪ p.2)

private theorem unpack {N m W : ℕ} {p} (hp : p ∈ extraPairs N m W) :
    p.1.card = m ∧ p.2.card = W ∧ Disjoint p.1 p.2 := by
  rcases mem_sigma.mp hp with ⟨ha, hb⟩
  rcases mem_powersetCard.mp hb with ⟨hs, hc⟩
  refine ⟨(mem_powersetCard.mp ha).2, hc, disjoint_left.mpr ?_⟩
  exact fun i hi hj => (mem_sdiff.mp (hs hj)).2 hi

private theorem assemble_inj {N m W : ℕ} :
    Set.InjOn (@assemble N) ↑(extraPairs N m W) := by
  intro p hp q hq he
  have ha : p.1 = q.1 := congrArg Prod.fst he
  have hu : p.1 ∪ p.2 = q.1 ∪ q.2 := congrArg Prod.snd he
  have hd₁ := disjoint_left.mp (unpack hp).2.2
  have hd₂ := disjoint_left.mp (unpack hq).2.2
  have hb : p.2 = q.2 := by
    ext i
    constructor
    · intro hi
      have hm : i ∈ q.1 ∪ q.2 := hu ▸ mem_union_right p.1 hi
      exact (mem_union.mp hm).resolve_left (fun h => hd₁ (ha.symm ▸ h) hi)
    · intro hi
      have hm : i ∈ p.1 ∪ p.2 := hu.symm ▸ mem_union_right q.1 hi
      exact (mem_union.mp hm).resolve_left (fun h => hd₂ (ha ▸ h) hi)
  cases p
  cases q
  simp_all

private theorem total_count (N m W : ℕ) :
    ((extraPairs N m W).image assemble).card = N.choose m * (N - m).choose W := by
  rw [card_image_of_injOn assemble_inj]
  unfold extraPairs
  rw [card_sigma]
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin N)).powersetCard m, (N - m).choose W := by
      apply sum_congr rfl
      intro A ha
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ A), (mem_powersetCard.mp ha).2]
      simp
    _ = _ := by simp

private theorem pair_specs {N m W : ℕ} {p : Finset (Fin N) × Finset (Fin N)}
    (hp : p ∈ (extraPairs N m W).image assemble) :
    p.1.card = m ∧ p.2.card = m + W ∧ p.1 ⊆ p.2 := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
  obtain ⟨ha, hb, hd⟩ := unpack hu
  exact ⟨ha, by simp [assemble, card_union_of_disjoint hd, ha, hb],
    fun _ hi => mem_union_left _ hi⟩

end PEqualNP.Outside.L_lib_7720

open Finset PEqualNP.Outside.L_lib_7720 in
theorem PEqualNP.Outside.L_lib_7720 :
∀ (N m W Q : ℕ) (r : Fin Q → ℕ) (z : Fin Q → (Fin N → Bool) → (Fin Q → Bool) → (Fin N → Bool)) (O : ((Fin N → Bool) → Bool) → (Fin N → Bool) → Fin Q → Bool) (out : (Fin N → Bool) → (Fin Q → Bool) → Bool), m + W ≤ N → (∀ q : Fin Q, m ≤ r q ∧ r q ≤ m + W) → (∀ (q : Fin Q) (x1 x2 : Fin N → Bool) (o1 o2 : Fin Q → Bool), (∀ i, x1 i = true → x2 i = true) → (∀ j : Fin Q, j.val < q.val → o1 j = true → o2 j = true) → ∀ i, z q x1 o1 i = true → z q x2 o2 i = true) → (∀ (f : (Fin N → Bool) → Bool) (x : Fin N → Bool) (q : Fin Q), O f x q = (decide (r q < (Finset.univ.filter (fun i => z q x (O f x) i = true)).card) || (decide ((Finset.univ.filter (fun i => z q x (O f x) i = true)).card = r q) && f (z q x (O f x))))) → (∀ (x1 x2 : Fin N → Bool) (o1 o2 : Fin Q → Bool), (∀ i, x1 i = true → x2 i = true) → (∀ q, o1 q = true → o2 q = true) → out x1 o1 = true → out x2 o2 = true) → (∀ A : Finset (Fin N), A.card = m → out (fun i => decide (i ∈ A)) (O (fun u => decide (∀ i ∈ A, u i = true)) (fun i => decide (i ∈ A))) = true) → (∀ y : Finset (Fin N), y.card = m + W → out (fun i => decide (i ∈ y)) (O (fun _ => false) (fun i => decide (i ∈ y))) = false) → Nat.choose N m * Nat.choose (N - m) W ≤ ∑ q : Fin Q, ∑ d ∈ Finset.range (r q - m + 1), min (Nat.choose N m * Nat.choose (r q - m) d * Nat.choose (N - r q) (W - d)) (Nat.choose N (m + W) * Nat.choose (m + d) d) := by
  classical
  intro N m W Q r z O out _ hr hz hO hout hA hy
  let U := (extraPairs N m W).image assemble
  let S := fun q A => support (z q (indicator A) (O (minterm A) (indicator A)))
  let T := fun q y => support (z q (indicator y) (O (fun _ => false) (indicator y)))
  let C := fun q d => U.filter (fun p =>
    p.1 ⊆ S q p.1 ∧ (S q p.1).card = r q ∧ S q p.1 = T q p.2 ∧
      ((p.2 ∩ S q p.1) \ p.1).card = d)
  have hcover : U ⊆ univ.biUnion (fun q => (range (r q - m + 1)).biUnion (C q)) := by
    intro p hp
    obtain ⟨ha, hb, hab⟩ := pair_specs hp
    obtain ⟨q, hs, hc, ht⟩ := discrepancy r z O out hz hO hout p.1 p.2 hab
      (hA _ ha) (hy _ hb)
    change p.1 ⊆ S q p.1 at hs
    change (S q p.1).card = r q at hc
    change S q p.1 = T q p.2 at ht
    let d := ((p.2 ∩ S q p.1) \ p.1).card
    have hd : d ≤ r q - m := by
      rw [← hc, ← ha, ← card_sdiff_of_subset hs]
      apply card_le_card
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).2, (mem_sdiff.mp hi).2⟩
    exact mem_biUnion.mpr ⟨q, mem_univ _, mem_biUnion.mpr
      ⟨d, mem_range.mpr (by omega), mem_filter.mpr ⟨hp, hs, hc, ht, rfl⟩⟩⟩
  rw [← total_count N m W]
  apply (card_le_card hcover).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro q _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro d _
  apply le_min
  · apply countLeft (C q d) (S q)
    intro A y hp
    obtain ⟨hu, hs, hc, _, hd⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, hab⟩ := pair_specs hu
    exact ⟨ha, hb, hab, hs, hc, hd⟩
  · apply countRight (C q d) (T q)
    intro A y hp
    obtain ⟨hu, hs, _, ht, hd⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, hab⟩ := pair_specs hu
    exact ⟨ha, hb, hab, ht ▸ hs, ht ▸ hd⟩
