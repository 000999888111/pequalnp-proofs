import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_58939

private def xorFinset {α : Type} [DecidableEq α] (u v : Finset α) : Finset α :=
  (u \ v) ∪ (v \ u)

private theorem mem_xorFinset {α : Type} [DecidableEq α] (u v : Finset α) (x : α) :
    x ∈ xorFinset u v ↔ (x ∈ u ↔ x ∉ v) := by
  simp only [xorFinset, Finset.mem_union, Finset.mem_sdiff]
  by_cases hu : x ∈ u <;> by_cases hv : x ∈ v <;> simp [hu, hv]

private theorem xorFinset_comm {α : Type} [DecidableEq α] (u v : Finset α) :
    xorFinset u v = xorFinset v u := by
  ext x; simp only [mem_xorFinset]; tauto

private theorem xorFinset_cancel_right {α : Type} [DecidableEq α] (u v : Finset α) :
    xorFinset (xorFinset u v) v = u := by
  ext x; simp only [mem_xorFinset]; by_cases hu : x ∈ u <;> by_cases hv : x ∈ v <;> simp [hu, hv]

private theorem xorFinset_subset {α : Type} [DecidableEq α] {A u v : Finset α}
    (hu : u ⊆ A) (hv : v ⊆ A) : xorFinset u v ⊆ A := by
  intro x hx
  simp only [xorFinset, Finset.mem_union, Finset.mem_sdiff] at hx
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hu h1
  · exact hv h1

private def toggle {α : Type} [DecidableEq α] (j : α) (u : Finset α) : Finset α :=
  if j ∈ u then u.erase j else insert j u

private theorem toggle_eq_xor {α : Type} [DecidableEq α] (j : α) (u : Finset α) :
    toggle j u = xorFinset u {j} := by
  ext x
  simp only [toggle, mem_xorFinset, Finset.mem_singleton]
  by_cases hj : j ∈ u
  · rw [ite_eq_left hj, Finset.mem_erase]
    by_cases hxj : x = j <;> simp [hxj, hj]
  · rw [ite_eq_right hj, Finset.mem_insert]
    by_cases hxj : x = j <;> simp [hxj, hj]

private theorem toggle_toggle {α : Type} [DecidableEq α] (j : α) (u : Finset α) :
    toggle j (toggle j u) = u := by
  rw [toggle_eq_xor, toggle_eq_xor, xorFinset_cancel_right]

private theorem toggle_mem_iff {α : Type} [DecidableEq α] (j x : α) (u : Finset α) :
    x ∈ toggle j u ↔ (if x = j then x ∉ u else x ∈ u) := by
  rw [toggle_eq_xor, mem_xorFinset, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

private theorem toggle_ne {α : Type} [DecidableEq α] (j : α) (u : Finset α) :
    toggle j u ≠ u := by
  intro h
  have := congrArg (fun s => j ∈ s) h
  simp only [toggle_mem_iff, ite_eq_left rfl] at this
  exact absurd this (by by_cases hj : j ∈ u <;> simp [hj])

private theorem toggle_inj {α : Type} [DecidableEq α] {j k : α} {u : Finset α}
    (h : toggle j u = toggle k u) : j = k := by
  by_contra hne
  have := congrArg (fun s => j ∈ s) h
  simp only [toggle_mem_iff, ite_eq_left rfl, ite_eq_right hne] at this
  by_cases hj : j ∈ u <;> simp [hj] at this

private theorem toggle_xor {α : Type} [DecidableEq α] (j : α) (u v : Finset α) :
    xorFinset (toggle j u) v = toggle j (xorFinset u v) := by
  ext x
  simp only [mem_xorFinset, toggle_mem_iff]
  by_cases hxj : x = j
  · subst hxj; by_cases hu : x ∈ u <;> by_cases hv : x ∈ v <;> simp [hu, hv]
  · by_cases hu : x ∈ u <;> by_cases hv : x ∈ v <;> simp [hxj, hu, hv]

private theorem toggle_subset {α : Type} [DecidableEq α] {A u : Finset α} {j : α}
    (hj : j ∈ A) (hu : u ⊆ A) : toggle j u ⊆ A := by
  rw [toggle_eq_xor]
  exact xorFinset_subset hu (Finset.singleton_subset_iff.mpr hj)

private theorem toggle_card_mod2 {α : Type} [DecidableEq α] (j : α) (u : Finset α) :
    (toggle j u).card % 2 ≠ u.card % 2 := by
  dsimp only [toggle]
  by_cases hj : j ∈ u
  · rw [ite_eq_left hj, Finset.card_erase_of_mem hj]
    have hpos : 0 < u.card := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  · rw [ite_eq_right hj, Finset.card_insert_of_notMem hj]
    omega

private def lowCube {α : Type} [DecidableEq α] (A : Finset α) (j : α) : Finset (Finset α) :=
  A.powerset.filter (fun u => j ∉ u)

private def cubeOverlap {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ) (j : α) : ℕ :=
  (lowCube A j).sum (fun u => min (f u) (f (insert j u)))

private def cubeColl {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ) : ℕ :=
  A.powerset.sum (fun u => Nat.choose (f u) 2)

private def cubeSum {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ) : ℕ :=
  A.powerset.sum f

private def isFlat {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ) : Prop :=
  ∀ u ∈ A.powerset, ∀ v ∈ A.powerset, f u ≤ f v + 1

private def edgeCount {α : Type} [DecidableEq α] (A : Finset α) (j : α) (S : Finset (Finset α)) : ℕ :=
  ((lowCube A j).filter (fun u => u ∈ S ∧ insert j u ∈ S)).card

private theorem lowCube_card {α : Type} [DecidableEq α] (A : Finset α) {j : α} (hj : j ∈ A) :
    2 * (lowCube A j).card = 2 ^ A.card := by
  have h1 : lowCube A j = (A.erase j).powerset := by
    ext u
    simp only [lowCube, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [h1, Finset.card_powerset, Finset.card_erase_of_mem hj]
  have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨j, hj⟩
  have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
  omega

private theorem edgeCount_eq_half_directed {α : Type} [DecidableEq α] (A : Finset α)
    {j : α} (hj : j ∈ A) (S : Finset (Finset α)) (hS : S ⊆ A.powerset) :
    2 * edgeCount A j S = (S.filter (fun u => toggle j u ∈ S)).card := by
  have hsplit : S.filter (fun u => toggle j u ∈ S) =
      (S.filter (fun u => j ∉ u ∧ toggle j u ∈ S)) ∪
      (S.filter (fun u => j ∈ u ∧ toggle j u ∈ S)) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hju : j ∈ u <;> tauto
  have hdisj : Disjoint (S.filter (fun u => j ∉ u ∧ toggle j u ∈ S))
      (S.filter (fun u => j ∈ u ∧ toggle j u ∈ S)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hA : S.filter (fun u => j ∉ u ∧ toggle j u ∈ S) =
      (lowCube A j).filter (fun u => u ∈ S ∧ insert j u ∈ S) := by
    ext u
    simp only [Finset.mem_filter, lowCube]
    constructor
    · rintro ⟨huS, hju, htu⟩
      refine ⟨⟨hS huS, hju⟩, huS, ?_⟩
      rwa [toggle, ite_eq_right hju] at htu
    · rintro ⟨⟨_, hju⟩, huS, hins⟩
      refine ⟨huS, hju, ?_⟩
      rwa [toggle, ite_eq_right hju]
  have hB : (S.filter (fun u => j ∈ u ∧ toggle j u ∈ S)).card =
      (S.filter (fun u => j ∉ u ∧ toggle j u ∈ S)).card := by
    refine Finset.card_bij (fun u _ => toggle j u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huS, hju, htu⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨htu, ?_, ?_⟩
      · simp [toggle_mem_iff, hju]
      · rwa [toggle_toggle]
    · intro u1 _ u2 _ heq
      have := congrArg (toggle j) heq
      rwa [toggle_toggle, toggle_toggle] at this
    · intro u hu
      obtain ⟨huS, hju, htu⟩ := Finset.mem_filter.mp hu
      refine ⟨toggle j u, Finset.mem_filter.mpr ⟨htu, ?_, ?_⟩, toggle_toggle j u⟩
      · simp [toggle_mem_iff, hju]
      · rwa [toggle_toggle]
  rw [hB, hA]
  dsimp only [edgeCount]
  omega

private theorem edgeCount_xor {α : Type} [DecidableEq α] (A : Finset α)
    {j : α} (hj : j ∈ A) {S : Finset (Finset α)} (hS : S ⊆ A.powerset)
    {v : Finset α} (hv : v ⊆ A) :
    edgeCount A j (S.image (fun u => xorFinset u v)) = edgeCount A j S := by
  have hSv : S.image (fun u => xorFinset u v) ⊆ A.powerset := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_powerset.mpr (xorFinset_subset (Finset.mem_powerset.mp (hS hu)) hv)
  have h1 := edgeCount_eq_half_directed A hj (S.image (fun u => xorFinset u v)) hSv
  have h2 := edgeCount_eq_half_directed A hj S hS
  have hcard : ((S.image (fun u => xorFinset u v)).filter (fun w => toggle j w ∈ S.image (fun u => xorFinset u v))).card =
      (S.filter (fun u => toggle j u ∈ S)).card := by
    refine Finset.card_bij (fun w _ => xorFinset w v) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwim, htw⟩ := Finset.mem_filter.mp hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hwim
      rw [xorFinset_cancel_right]
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp htw
      rw [← toggle_xor] at heq
      have : toggle j u = u' := by
        have := congrArg (fun z => xorFinset z v) heq
        rw [xorFinset_cancel_right, xorFinset_cancel_right] at this
        exact this.symm
      rwa [this]
    · intro w1 _ w2 _ heq
      have := congrArg (fun z => xorFinset z v) heq
      rwa [xorFinset_cancel_right, xorFinset_cancel_right] at this
    · intro u hu
      obtain ⟨huS, htuS⟩ := Finset.mem_filter.mp hu
      refine ⟨xorFinset u v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huS, ?_⟩, xorFinset_cancel_right u v⟩
      rw [← toggle_xor]
      exact Finset.mem_image_of_mem _ htuS
  omega

private theorem edgeCount_union_inter {α : Type} [DecidableEq α] (A : Finset α) (j : α)
    (X Y : Finset (Finset α)) :
    edgeCount A j X + edgeCount A j Y ≤ edgeCount A j (X ∪ Y) + edgeCount A j (X ∩ Y) := by
  dsimp only [edgeCount]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases h1 : u ∈ X <;> by_cases h2 : insert j u ∈ X <;>
    by_cases h3 : u ∈ Y <;> by_cases h4 : insert j u ∈ Y <;>
    simp [h1, h2, h3, h4]

private theorem min_eq_sum_range (a b K : ℕ) (ha : a ≤ K) :
    min a b = (Finset.range K).sum (fun k => if k < a ∧ k < b then 1 else 0) := by
  have h1 : (Finset.range K).filter (fun k => k < a ∧ k < b) = Finset.range (min a b) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.card_filter, h1, Finset.card_range]

private theorem cubeOverlap_layer {α : Type} [DecidableEq α] (A : Finset α)
    (f : Finset α → ℕ) (K : ℕ) (hK : ∀ u ∈ A.powerset, f u ≤ K) {j : α} (hj : j ∈ A) :
    cubeOverlap A f j = (Finset.range K).sum (fun k => edgeCount A j (A.powerset.filter (fun u => k < f u))) := by
  dsimp only [cubeOverlap, edgeCount]
  have hinner : ∀ u ∈ lowCube A j,
      min (f u) (f (insert j u)) = (Finset.range K).sum (fun k => if k < f u ∧ k < f (insert j u) then 1 else 0) := by
    intro u hu
    exact min_eq_sum_range (f u) (f (insert j u)) K (hK u (Finset.mem_filter.mp hu).1)
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huP : u ∈ A.powerset := (Finset.mem_filter.mp hu).1
  have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
    (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
  simp [huP, hjuP]

private theorem choose_two_succ (n : ℕ) : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem cube_level {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ)
    (hnf : ¬ isFlat A f) :
    ∃ f' : Finset α → ℕ,
      (∀ u ∉ A.powerset, f' u = 0) ∧
      cubeSum A f' = cubeSum A f ∧
      cubeColl A f' < cubeColl A f ∧
      ∀ j ∈ A, cubeOverlap A f j ≤ cubeOverlap A f' j := by
  have hneP : A.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset A)⟩
  obtain ⟨a, haP, hamin⟩ := Finset.exists_min_image A.powerset f hneP
  obtain ⟨b, hbP, hbmax⟩ := Finset.exists_max_image A.powerset f hneP
  have hgap : f a + 2 ≤ f b := by
    by_contra hlt
    apply hnf
    intro u hu v hv
    have h1 := hbmax u hu
    have h2 := hamin v hv
    omega
  let kmin := f a
  let kmax := f b
  let v := xorFinset a b
  have hvA : v ⊆ A := xorFinset_subset (Finset.mem_powerset.mp haP) (Finset.mem_powerset.mp hbP)
  let Up := A.powerset.filter (fun u => kmin + 1 ≤ f u)
  let Top := A.powerset.filter (fun u => kmax ≤ f u)
  let X := Top.image (fun u => xorFinset u v)
  let incSet := X \ Up
  let decSet := Top \ (Up.image (fun u => xorFinset u v))
  have hXsub : X ⊆ A.powerset := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_powerset.mpr (xorFinset_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hw).1) hvA)
  have hinc_sub : incSet ⊆ A.powerset := Finset.Subset.trans Finset.sdiff_subset hXsub
  have hdec_sub : decSet ⊆ A.powerset := Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
  have hdisj_id : Disjoint incSet decSet := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have h1not : u ∉ Up := (Finset.mem_sdiff.mp h1).2
    have h2top : u ∈ Top := (Finset.mem_sdiff.mp h2).1
    have huP : u ∈ A.powerset := (Finset.mem_filter.mp h2top).1
    have hfu : kmax ≤ f u := (Finset.mem_filter.mp h2top).2
    exact h1not (Finset.mem_filter.mpr ⟨huP, by omega⟩)
  have hcard_id : incSet.card = decSet.card := by
    refine Finset.card_bij (fun u _ => xorFinset u v) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huX, huUp⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨w, hwTop, rfl⟩ := Finset.mem_image.mp huX
      rw [xorFinset_cancel_right]
      refine Finset.mem_sdiff.mpr ⟨hwTop, ?_⟩
      intro hwim
      obtain ⟨z, hzUp, heq⟩ := Finset.mem_image.mp hwim
      have : xorFinset w v = z := by
        have := congrArg (fun t => xorFinset t v) heq
        rw [xorFinset_cancel_right] at this
        exact this.symm
      exact huUp (this ▸ hzUp)
    · intro u1 _ u2 _ heq
      have := congrArg (fun t => xorFinset t v) heq
      rwa [xorFinset_cancel_right, xorFinset_cancel_right] at this
    · intro w hw
      obtain ⟨hwTop, hwNot⟩ := Finset.mem_sdiff.mp hw
      refine ⟨xorFinset w v, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hwTop, ?_⟩, xorFinset_cancel_right w v⟩
      intro hmem
      exact hwNot (by
        have hmem2 : xorFinset (xorFinset w v) v ∈ Up.image (fun t => xorFinset t v) :=
          Finset.mem_image_of_mem _ hmem
        rwa [xorFinset_cancel_right] at hmem2)
  have hinc_ne : incSet.Nonempty := by
    refine ⟨a, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbP, le_rfl⟩, ?_⟩
      dsimp only [v]
      rw [xorFinset_comm b (xorFinset a b), xorFinset_cancel_right]
    · intro haUp
      have := (Finset.mem_filter.mp haUp).2
      dsimp only [kmin] at this
      omega
  have hinc_val : ∀ u ∈ incSet, f u = kmin := by
    intro u hu
    have huP := hinc_sub hu
    have hnotUp := (Finset.mem_sdiff.mp hu).2
    have hlo := hamin u huP
    have hlt : ¬ kmin + 1 ≤ f u := fun hle => hnotUp (Finset.mem_filter.mpr ⟨huP, hle⟩)
    dsimp only [kmin] at hlt ⊢
    omega
  have hdec_val : ∀ u ∈ decSet, f u = kmax := by
    intro u hu
    have htop := (Finset.mem_sdiff.mp hu).1
    have huP := (Finset.mem_filter.mp htop).1
    have hge := (Finset.mem_filter.mp htop).2
    have hhi := hbmax u huP
    dsimp only [kmax] at hge ⊢
    omega
  let f' : Finset α → ℕ := fun u =>
    if u ∉ A.powerset then 0
    else if u ∈ incSet then f u + 1
    else if u ∈ decSet then f u - 1
    else f u
  have hf'_out : ∀ u ∉ A.powerset, f' u = 0 := fun u hu => by dsimp only [f']; rw [ite_eq_left hu]
  have hf'_in : ∀ u ∈ A.powerset, f' u = if u ∈ incSet then f u + 1 else if u ∈ decSet then f u - 1 else f u := by
    intro u hu; dsimp only [f']; rw [ite_eq_right (not_not.mpr hu)]
  have hsum : cubeSum A f' = cubeSum A f := by
    dsimp only [cubeSum]
    have hpart2 : ∀ g : Finset α → ℕ, A.powerset.sum g =
        incSet.sum g + decSet.sum g + (A.powerset \ (incSet ∪ decSet)).sum g := by
      intro g
      have hsub : incSet ∪ decSet ⊆ A.powerset := Finset.union_subset hinc_sub hdec_sub
      rw [← Finset.sum_union hdisj_id, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    rw [hpart2 f', hpart2 f]
    have h1 : incSet.sum f' = incSet.sum f + incSet.card := by
      have : incSet.sum f' = incSet.sum (fun u => f u + 1) :=
        Finset.sum_congr rfl fun u hu => by rw [hf'_in u (hinc_sub hu), ite_eq_left hu]
      rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : decSet.sum f' + decSet.card = decSet.sum f := by
      have : decSet.sum f' = decSet.sum (fun u => f u - 1) :=
        Finset.sum_congr rfl fun u hu => by
          have hni : u ∉ incSet := Finset.disjoint_right.mp hdisj_id hu
          rw [hf'_in u (hdec_sub hu), ite_eq_right hni, ite_eq_left hu]
      rw [this]
      have hge1 : ∀ u ∈ decSet, 1 ≤ f u := fun u hu => by have := hdec_val u hu; omega
      have hadd : decSet.sum (fun u => f u - 1) + decSet.sum (fun _ => 1) = decSet.sum f := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => by have := hge1 u hu; omega
      simpa using hadd
    have h3 : (A.powerset \ (incSet ∪ decSet)).sum f' = (A.powerset \ (incSet ∪ decSet)).sum f := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huP, hunot⟩ := Finset.mem_sdiff.mp hu
      have hni : u ∉ incSet := fun h => hunot (Finset.mem_union_left _ h)
      have hnd : u ∉ decSet := fun h => hunot (Finset.mem_union_right _ h)
      rw [hf'_in u huP, ite_eq_right hni, ite_eq_right hnd]
    omega
  have hcoll : cubeColl A f' < cubeColl A f := by
    dsimp only [cubeColl]
    have hpart2 : ∀ g : Finset α → ℕ, A.powerset.sum g =
        incSet.sum g + decSet.sum g + (A.powerset \ (incSet ∪ decSet)).sum g := by
      intro g
      have hsub : incSet ∪ decSet ⊆ A.powerset := Finset.union_subset hinc_sub hdec_sub
      rw [← Finset.sum_union hdisj_id, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    rw [hpart2 (fun u => Nat.choose (f' u) 2), hpart2 (fun u => Nat.choose (f u) 2)]
    have h1 : incSet.sum (fun u => Nat.choose (f' u) 2) =
        incSet.sum (fun u => Nat.choose (f u) 2) + incSet.card * kmin := by
      have : incSet.sum (fun u => Nat.choose (f' u) 2) =
          incSet.sum (fun u => Nat.choose (f u) 2 + kmin) :=
        Finset.sum_congr rfl fun u hu => by
          rw [hf'_in u (hinc_sub hu), ite_eq_left hu, choose_two_succ, hinc_val u hu]
      rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have h2 : decSet.sum (fun u => Nat.choose (f' u) 2) + decSet.card * (kmax - 1) =
        decSet.sum (fun u => Nat.choose (f u) 2) := by
      have : decSet.sum (fun u => Nat.choose (f u) 2) =
          decSet.sum (fun u => Nat.choose (f' u) 2 + (kmax - 1)) :=
        Finset.sum_congr rfl fun u hu => by
          have hni : u ∉ incSet := Finset.disjoint_right.mp hdisj_id hu
          rw [hf'_in u (hdec_sub hu), ite_eq_right hni, ite_eq_left hu, hdec_val u hu]
          have hkm : kmax = (kmax - 1) + 1 := by omega
          conv_lhs => rw [hkm, choose_two_succ]
      rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have h3 : (A.powerset \ (incSet ∪ decSet)).sum (fun u => Nat.choose (f' u) 2) =
        (A.powerset \ (incSet ∪ decSet)).sum (fun u => Nat.choose (f u) 2) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨huP, hunot⟩ := Finset.mem_sdiff.mp hu
      have hni : u ∉ incSet := fun h => hunot (Finset.mem_union_left _ h)
      have hnd : u ∉ decSet := fun h => hunot (Finset.mem_union_right _ h)
      rw [hf'_in u huP, ite_eq_right hni, ite_eq_right hnd]
    have hpos : 0 < incSet.card := Finset.card_pos.mpr hinc_ne
    have hltmul : incSet.card * kmin < incSet.card * (kmax - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [← hcard_id] at h2
    omega
  have hov : ∀ j ∈ A, cubeOverlap A f j ≤ cubeOverlap A f' j := by
    intro j hj
    have hKf : ∀ u ∈ A.powerset, f u ≤ kmax := fun u hu => hbmax u hu
    have hKf' : ∀ u ∈ A.powerset, f' u ≤ kmax := by
      intro u hu
      rw [hf'_in u hu]
      split_ifs with h1 h2
      · have := hinc_val u h1; omega
      · have := hbmax u hu; omega
      · exact hbmax u hu
    rw [cubeOverlap_layer A f kmax hKf hj, cubeOverlap_layer A f' kmax hKf' hj]
    have hkmin_mem : kmin ∈ Finset.range kmax := Finset.mem_range.mpr (by omega)
    have hkmax_mem : kmax - 1 ∈ (Finset.range kmax).erase kmin :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase (Finset.range kmax) _ hkmin_mem,
        ← Finset.add_sum_erase ((Finset.range kmax).erase kmin) _ hkmax_mem,
        ← Finset.add_sum_erase (Finset.range kmax) _ hkmin_mem,
        ← Finset.add_sum_erase ((Finset.range kmax).erase kmin) _ hkmax_mem]
    have hother : ∀ k ∈ ((Finset.range kmax).erase kmin).erase (kmax - 1),
        A.powerset.filter (fun u => k < f' u) = A.powerset.filter (fun u => k < f u) := by
      intro k hk
      have hne1 : k ≠ kmax - 1 := Finset.ne_of_mem_erase hk
      have hne2 : k ≠ kmin := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hlt : k < kmax := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
      ext u
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨huP, h⟩ <;> refine ⟨huP, ?_⟩
      · rw [hf'_in u huP] at h
        split_ifs at h with h1 h2
        · have := hinc_val u h1; omega
        · have := hdec_val u h2; omega
        · exact h
      · rw [hf'_in u huP]
        split_ifs with h1 h2
        · have := hinc_val u h1; omega
        · have := hdec_val u h2; omega
        · exact h
    have hrest : (((Finset.range kmax).erase kmin).erase (kmax - 1)).sum
          (fun k => edgeCount A j (A.powerset.filter (fun u => k < f u))) =
        (((Finset.range kmax).erase kmin).erase (kmax - 1)).sum
          (fun k => edgeCount A j (A.powerset.filter (fun u => k < f' u))) :=
      Finset.sum_congr rfl fun k hk => by rw [hother k hk]
    have hLmin_f : A.powerset.filter (fun u => kmin < f u) = Up := by
      ext u; simp only [Up, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by dsimp only [kmin] at *; omega⟩
    have hLmax_f : A.powerset.filter (fun u => kmax - 1 < f u) = Top := by
      ext u; simp only [Top, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by dsimp only [kmax] at hgap ⊢; omega⟩
    have hLmin_f' : A.powerset.filter (fun u => kmin < f' u) = Up ∪ X := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨huP, h⟩
        rw [hf'_in u huP] at h
        split_ifs at h with h1 h2
        · exact Or.inr (Finset.mem_sdiff.mp h1).1
        · have := hdec_val u h2; exact Or.inl (Finset.mem_filter.mpr ⟨huP, by omega⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨huP, by omega⟩)
      · rintro (huUp | huX)
        · have huP := (Finset.mem_filter.mp huUp).1
          have hge := (Finset.mem_filter.mp huUp).2
          refine ⟨huP, ?_⟩
          rw [hf'_in u huP]
          split_ifs with h1 h2
          · omega
          · have := hdec_val u h2; omega
          · omega
        · have huP := hXsub huX
          refine ⟨huP, ?_⟩
          rw [hf'_in u huP]
          by_cases huUp : u ∈ Up
          · have hge := (Finset.mem_filter.mp huUp).2
            split_ifs with h1 h2
            · omega
            · have := hdec_val u h2; omega
            · omega
          · have h1 : u ∈ incSet := Finset.mem_sdiff.mpr ⟨huX, huUp⟩
            rw [ite_eq_left h1]
            have := hinc_val u h1; omega
    have hLmax_f' : A.powerset.filter (fun u => kmax - 1 < f' u) = (Up ∩ X).image (fun u => xorFinset u v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨huP, h⟩
        rw [hf'_in u huP] at h
        split_ifs at h with h1 h2
        · have := hinc_val u h1; omega
        · have := hdec_val u h2; omega
        · have htop : u ∈ Top := Finset.mem_filter.mpr ⟨huP, by omega⟩
          have huUpim : u ∈ Up.image (fun t => xorFinset t v) := by
            by_contra hnot
            exact h2 (Finset.mem_sdiff.mpr ⟨htop, hnot⟩)
          obtain ⟨z, hzUp, heq⟩ := Finset.mem_image.mp huUpim
          refine ⟨z, ⟨hzUp, ?_⟩, heq⟩
          refine Finset.mem_image.mpr ⟨u, htop, ?_⟩
          rw [← heq, xorFinset_cancel_right]
      · rintro ⟨z, ⟨hzUp, hzX⟩, rfl⟩
        obtain ⟨w, hwTop, hzw⟩ := Finset.mem_image.mp hzX
        have hweq : xorFinset z v = w := by rw [← hzw, xorFinset_cancel_right]
        rw [hweq]
        have hwP := (Finset.mem_filter.mp hwTop).1
        have hfw := (Finset.mem_filter.mp hwTop).2
        refine ⟨hwP, ?_⟩
        have hni : w ∉ incSet := by
          intro h1
          have := hinc_val w h1; omega
        have hnd : w ∉ decSet := by
          intro h2
          exact (Finset.mem_sdiff.mp h2).2 (by rw [← hweq]; exact Finset.mem_image_of_mem _ hzUp)
        rw [hf'_in w hwP, ite_eq_right hni, ite_eq_right hnd]
        omega
    have hpair : edgeCount A j Up + edgeCount A j Top ≤
        edgeCount A j (Up ∪ X) + edgeCount A j ((Up ∩ X).image (fun u => xorFinset u v)) := by
      have h1 := edgeCount_xor A hj (S := Top) (Finset.filter_subset _ _) hvA
      have h2 := edgeCount_xor A hj (S := Up ∩ X) (Finset.Subset.trans Finset.inter_subset_left (Finset.filter_subset _ _)) hvA
      have h3 := edgeCount_union_inter A j Up X
      dsimp only [X] at h1 h2 h3 ⊢
      omega
    rw [hLmin_f, hLmax_f, hLmin_f', hLmax_f', ← hrest]
    omega
  exact ⟨f', hf'_out, hsum, hcoll, hov⟩

private theorem cube_flatten {α : Type} [DecidableEq α] (A : Finset α) :
    ∀ f : Finset α → ℕ,
      ∃ f' : Finset α → ℕ,
        (∀ u ∉ A.powerset, f' u = 0) ∧
        isFlat A f' ∧
        cubeSum A f' = cubeSum A f ∧
        cubeColl A f' ≤ cubeColl A f ∧
        (¬ isFlat A f → cubeColl A f' < cubeColl A f) ∧
        ∀ j ∈ A, cubeOverlap A f j ≤ cubeOverlap A f' j := by
  intro f
  have haux : ∀ n : ℕ, ∀ f : Finset α → ℕ, cubeColl A f = n →
      ∃ f' : Finset α → ℕ,
        (∀ u ∉ A.powerset, f' u = 0) ∧
        isFlat A f' ∧
        cubeSum A f' = cubeSum A f ∧
        cubeColl A f' ≤ cubeColl A f ∧
        (¬ isFlat A f → cubeColl A f' < cubeColl A f) ∧
        ∀ j ∈ A, cubeOverlap A f j ≤ cubeOverlap A f' j := by
    intro n
    refine Nat.strongRecOn n fun n ih f hcn => ?_
    by_cases hfl : isFlat A f
    · let f0 : Finset α → ℕ := fun u => if u ∈ A.powerset then f u else 0
      refine ⟨f0, fun u hu => by dsimp only [f0]; rw [ite_eq_right hu], ?_, ?_, ?_, fun h => absurd hfl h, ?_⟩
      · intro u hu v hv; dsimp only [f0]; rw [ite_eq_left hu, ite_eq_left hv]; exact hfl u hu v hv
      · exact Finset.sum_congr rfl fun u hu => by dsimp only [f0]; rw [ite_eq_left hu]
      · exact le_of_eq (Finset.sum_congr rfl fun u hu => by dsimp only [f0]; rw [ite_eq_left hu])
      · intro j hj
        refine le_of_eq (Finset.sum_congr rfl fun u hu => ?_)
        have huP := (Finset.mem_filter.mp hu).1
        have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
          (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
        dsimp only [f0]; rw [ite_eq_left huP, ite_eq_left hjuP]
    · obtain ⟨f1, _, hsum1, hcoll1, hov1⟩ := cube_level A f hfl
      obtain ⟨f2, hout2, hfl2, hsum2, hcoll2, _, hov2⟩ := ih (cubeColl A f1) (hcn ▸ hcoll1) f1 rfl
      exact ⟨f2, hout2, hfl2, hsum2.trans hsum1, le_trans hcoll2 (le_of_lt hcoll1),
        fun _ => lt_of_le_of_lt hcoll2 hcoll1, fun j hj => le_trans (hov1 j hj) (hov2 j hj)⟩
  exact haux (cubeColl A f) f rfl

private def flatColl (N m : ℕ) : ℕ :=
  (N - m % N) * Nat.choose (m / N) 2 + (m % N) * Nat.choose (m / N + 1) 2

private theorem flat_values {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ)
    (hfl : isFlat A f) :
    let N := 2 ^ A.card
    let m := cubeSum A f
    (∀ u ∈ A.powerset, f u = m / N ∨ f u = m / N + 1) ∧
    (A.powerset.filter (fun u => f u = m / N + 1)).card = m % N := by
  dsimp only
  set N := 2 ^ A.card
  set m := cubeSum A f
  have hNpos : 0 < N := Nat.two_pow_pos A.card
  have hcardP : A.powerset.card = N := Finset.card_powerset A
  have hneP : A.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset A)⟩
  obtain ⟨a, haP, hamin⟩ := Finset.exists_min_image A.powerset f hneP
  set k := f a
  have hval : ∀ u ∈ A.powerset, f u = k ∨ f u = k + 1 := by
    intro u hu
    have h1 := hamin u hu
    have h2 := hfl u hu a haP
    omega
  set hi := A.powerset.filter (fun u => f u = k + 1)
  have hhi_lt : hi.card < N := by
    have hsub : hi ⊆ A.powerset.erase a := by
      intro u hu
      obtain ⟨huP, hfu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨by intro h; subst h; omega, huP⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP, hcardP] at hle
    omega
  have hm_eq : m = N * k + hi.card := by
    have hsplit : A.powerset.sum f = hi.sum f + (A.powerset \ hi).sum f := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : hi.sum f = hi.card * (k + 1) := by
      rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2), Finset.sum_const, smul_eq_mul]
    have h2 : (A.powerset \ hi).sum f = (A.powerset \ hi).card * k := by
      have : ∀ u ∈ A.powerset \ hi, f u = k := by
        intro u hu
        obtain ⟨huP, hnhi⟩ := Finset.mem_sdiff.mp hu
        rcases hval u huP with h | h
        · exact h
        · exact absurd (Finset.mem_filter.mpr ⟨huP, h⟩) hnhi
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hcard_sdiff : (A.powerset \ hi).card = N - hi.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcardP]
    dsimp only [m, cubeSum]
    rw [hsplit, h1, h2, hcard_sdiff]
    have hle : hi.card ≤ N := le_of_lt hhi_lt
    have hmul : (N - hi.card) * k + hi.card * k = N * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have hmul2 : hi.card * (k + 1) = hi.card * k + hi.card := by ring
    omega
  have hdiv : m / N = k := by
    rw [hm_eq, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hhi_lt, Nat.add_zero]
  have hmod : m % N = hi.card := by
    rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hhi_lt]
  rw [hdiv, hmod]
  exact ⟨hval, rfl⟩

private theorem cubeColl_flat {α : Type} [DecidableEq α] (A : Finset α) (f : Finset α → ℕ)
    (hfl : isFlat A f) :
    cubeColl A f = flatColl (2 ^ A.card) (cubeSum A f) := by
  set N := 2 ^ A.card
  set m := cubeSum A f
  obtain ⟨hval, hcard_hi⟩ := flat_values A f hfl
  set hi := A.powerset.filter (fun u => f u = m / N + 1)
  have hsplit : cubeColl A f = hi.sum (fun u => Nat.choose (f u) 2) +
      (A.powerset \ hi).sum (fun u => Nat.choose (f u) 2) := by
    dsimp only [cubeColl]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have h1 : hi.sum (fun u => Nat.choose (f u) 2) = hi.card * Nat.choose (m / N + 1) 2 := by
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, smul_eq_mul]
  have h2 : (A.powerset \ hi).sum (fun u => Nat.choose (f u) 2) = (N - hi.card) * Nat.choose (m / N) 2 := by
    have : ∀ u ∈ A.powerset \ hi, Nat.choose (f u) 2 = Nat.choose (m / N) 2 := by
      intro u hu
      obtain ⟨huP, hnhi⟩ := Finset.mem_sdiff.mp hu
      rcases hval u huP with h | h
      · rw [h]
      · exact absurd (Finset.mem_filter.mpr ⟨huP, h⟩) hnhi
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_powerset]
  rw [hsplit, h1, h2, hcard_hi]
  dsimp only [flatColl, N, m]
  omega

private def edgeDirs {α : Type} [DecidableEq α] (A : Finset α) (S : Finset (Finset α)) : Finset α :=
  A.filter (fun j => 0 < edgeCount A j S)

private theorem edgeCount_le_one {α : Type} [DecidableEq α] (A : Finset α) (j : α)
    {S : Finset (Finset α)} (hcard : S.card ≤ 3) :
    edgeCount A j S ≤ 1 := by
  by_contra hgt
  have h2 : 1 < ((lowCube A j).filter (fun u => u ∈ S ∧ insert j u ∈ S)).card := by
    dsimp only [edgeCount] at hgt; omega
  obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hu1L, hu1S, hju1S⟩ := Finset.mem_filter.mp hu1
  obtain ⟨hu2L, hu2S, hju2S⟩ := Finset.mem_filter.mp hu2
  have hj1 : j ∉ u1 := (Finset.mem_filter.mp hu1L).2
  have hj2 : j ∉ u2 := (Finset.mem_filter.mp hu2L).2
  have hne1 : u1 ≠ insert j u1 := fun h => hj1 (h ▸ Finset.mem_insert_self j u1)
  have hne2 : u1 ≠ insert j u2 := fun h => hj1 (h ▸ Finset.mem_insert_self j u2)
  have hne3 : u2 ≠ insert j u1 := fun h => hj2 (h ▸ Finset.mem_insert_self j u1)
  have hne4 : u2 ≠ insert j u2 := fun h => hj2 (h ▸ Finset.mem_insert_self j u2)
  have hne5 : insert j u1 ≠ insert j u2 := by
    intro h
    apply hne
    have := congrArg (fun s => s.erase j) h
    rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
  have hsub : ({u1, insert j u1, u2, insert j u2} : Finset (Finset α)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : ({u1, insert j u1, u2, insert j u2} : Finset (Finset α)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3.symm, hne5]),
        Finset.card_insert_of_notMem (by simp [hne4]),
        Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

private theorem mem_edgeDirs_iff {α : Type} [DecidableEq α] (A : Finset α)
    {S : Finset (Finset α)} (hS : S ⊆ A.powerset) (j : α) :
    j ∈ edgeDirs A S ↔ j ∈ A ∧ ∃ u ∈ S, toggle j u ∈ S := by
  simp only [edgeDirs, Finset.mem_filter, edgeCount, Finset.card_pos]
  constructor
  · rintro ⟨hjA, u, hu⟩
    obtain ⟨huL, huS, hjuS⟩ := Finset.mem_filter.mp hu
    have hju : j ∉ u := (Finset.mem_filter.mp huL).2
    exact ⟨hjA, u, huS, by rwa [toggle, ite_eq_right hju]⟩
  · rintro ⟨hjA, u, huS, htuS⟩
    refine ⟨hjA, ?_⟩
    by_cases hju : j ∈ u
    · refine ⟨toggle j u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS htuS, ?_⟩, htuS, ?_⟩⟩
      · simp [toggle_mem_iff, hju]
      · have : insert j (toggle j u) = u := by
          dsimp only [toggle]; rw [ite_eq_left hju, Finset.insert_erase hju]
        rwa [this]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS huS, hju⟩, huS, ?_⟩⟩
      rwa [toggle, ite_eq_right hju] at htuS

private theorem edgeDirs_card_le {α : Type} [DecidableEq α] (A : Finset α)
    {S : Finset (Finset α)} (hS : S ⊆ A.powerset) (hcard : S.card ≤ 3) :
    (edgeDirs A S).card ≤ S.card - 1 := by
  by_cases h01 : S.card ≤ 1
  · have hempty : edgeDirs A S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      obtain ⟨_, u, huS, htuS⟩ := (mem_edgeDirs_iff A hS j).mp hj
      have hne : toggle j u ≠ u := toggle_ne j u
      have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨u, huS, toggle j u, htuS, hne.symm⟩
      omega
    rw [hempty, Finset.card_empty]
    omega
  · by_cases h2 : S.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hle1 : (edgeDirs A {x, y}).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j hj k hk
        obtain ⟨_, u1, hu1, htu1⟩ := (mem_edgeDirs_iff A hS j).mp hj
        obtain ⟨_, u2, hu2, htu2⟩ := (mem_edgeDirs_iff A hS k).mp hk
        have htx1 : toggle j x = y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 htu1
          rcases hu1 with h1 | h1
          · rw [h1] at htu1
            rcases htu1 with h | h
            · exact absurd h (toggle_ne j x)
            · exact h
          · rw [h1] at htu1
            rcases htu1 with h | h
            · have := congrArg (toggle j) h; rw [toggle_toggle] at this; exact this.symm
            · exact absurd h (toggle_ne j y)
        have htx2 : toggle k x = y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 htu2
          rcases hu2 with h2 | h2
          · rw [h2] at htu2
            rcases htu2 with h | h
            · exact absurd h (toggle_ne k x)
            · exact h
          · rw [h2] at htu2
            rcases htu2 with h | h
            · have := congrArg (toggle k) h; rw [toggle_toggle] at this; exact this.symm
            · exact absurd h (toggle_ne k y)
        exact toggle_inj (htx1.trans htx2.symm)
      rw [Finset.card_pair hxy]
      omega
    · have h3 : S.card = 3 := by omega
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
      have hle2 : (edgeDirs A {x, y, z}).card ≤ 2 := by
        by_contra hgt
        have h3d : 2 < (edgeDirs A {x, y, z}).card := by omega
        obtain ⟨j1, hj1, j2, hj2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (edgeDirs A {x, y, z}).card)
        have hrem : ((edgeDirs A {x, y, z}).erase j1 |>.erase j2).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hc : ((edgeDirs A {x, y, z}).erase j1 |>.erase j2).card = 0 := by rw [hem]; rfl
          have hj2' : j2 ∈ (edgeDirs A {x, y, z}).erase j1 := Finset.mem_erase.mpr ⟨hne12.symm, hj2⟩
          rw [Finset.card_erase_of_mem hj2', Finset.card_erase_of_mem hj1] at hc
          omega
        obtain ⟨j3, hj3'⟩ := hrem
        have hne32 : j3 ≠ j2 := Finset.ne_of_mem_erase hj3'
        have hne31 : j3 ≠ j1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj3')
        have hj3 : j3 ∈ edgeDirs A {x, y, z} := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj3')
        have hpair : ∀ j ∈ edgeDirs A {x, y, z}, toggle j x = y ∨ toggle j x = z ∨ toggle j y = z := by
          intro j hj
          obtain ⟨_, u, hu, htu⟩ := (mem_edgeDirs_iff A hS j).mp hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu htu
          rcases hu with hu | hu | hu
          · rw [hu] at htu
            rcases htu with h | h | h
            · exact absurd h (toggle_ne j x)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rw [hu] at htu
            rcases htu with h | h | h
            · have := congrArg (toggle j) h; rw [toggle_toggle] at this; exact Or.inl this.symm
            · exact absurd h (toggle_ne j y)
            · exact Or.inr (Or.inr h)
          · rw [hu] at htu
            rcases htu with h | h | h
            · have := congrArg (toggle j) h; rw [toggle_toggle] at this; exact Or.inr (Or.inl this.symm)
            · have := congrArg (toggle j) h; rw [toggle_toggle] at this; exact Or.inr (Or.inr this.symm)
            · exact absurd h (toggle_ne j z)
        have h1 := hpair j1 hj1
        have h2 := hpair j2 hj2
        have h3p := hpair j3 hj3
        have htri : (∃ a, toggle a x = y) ∧ (∃ b, toggle b x = z) ∧ (∃ c, toggle c y = z) := by
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3p with h3p | h3p | h3p
          all_goals first
            | exact absurd (toggle_inj (h1.trans h2.symm)) hne12
            | exact absurd (toggle_inj (h1.trans h3p.symm)) hne31.symm
            | exact absurd (toggle_inj (h2.trans h3p.symm)) hne32.symm
            | exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := htri
        have hp1 := toggle_card_mod2 a x; rw [ha] at hp1
        have hp2 := toggle_card_mod2 b x; rw [hb] at hp2
        have hp3 := toggle_card_mod2 c y; rw [hc] at hp3
        omega
      have hc3 : ({x, y, z} : Finset (Finset α)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      omega

private def flatFromMinority {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    (S : Finset (Finset α)) (u : Finset α) : ℕ :=
  let N := 2 ^ A.card
  let rem := m % N
  if u ∉ A.powerset then 0
  else if rem ≤ N - rem then (if u ∈ S then m / N + 1 else m / N)
  else (if u ∈ S then m / N else m / N + 1)

private def minorityOfFlat {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    (f : Finset α → ℕ) : Finset (Finset α) :=
  let N := 2 ^ A.card
  let rem := m % N
  if rem ≤ N - rem then A.powerset.filter (fun u => f u = m / N + 1)
  else A.powerset.filter (fun u => f u = m / N)

private theorem flatFromMinority_spec {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    {S : Finset (Finset α)} (hS : S ∈ A.powerset.powersetCard (min (m % 2 ^ A.card) (2 ^ A.card - m % 2 ^ A.card))) :
    (∀ u ∉ A.powerset, flatFromMinority A m S u = 0) ∧
    isFlat A (flatFromMinority A m S) ∧
    cubeSum A (flatFromMinority A m S) = m ∧
    minorityOfFlat A m (flatFromMinority A m S) = S := by
  let N := 2 ^ A.card
  let rem := m % N
  let q := m / N
  obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hNpos : 0 < N := Nat.two_pow_pos A.card
  have hrem_lt : rem < N := Nat.mod_lt m hNpos
  have hcardP : A.powerset.card = N := Finset.card_powerset A
  have hout : ∀ u ∉ A.powerset, flatFromMinority A m S u = 0 := fun u hu => by
    dsimp only [flatFromMinority]; rw [ite_eq_left hu]
  have hfl : isFlat A (flatFromMinority A m S) := by
    intro u hu v hv
    dsimp only [flatFromMinority]
    rw [ite_eq_right (not_not.mpr hu), ite_eq_right (not_not.mpr hv)]
    split_ifs <;> omega
  have hsum : cubeSum A (flatFromMinority A m S) = m := by
    dsimp only [cubeSum]
    have hsplit : A.powerset.sum (flatFromMinority A m S) =
        S.sum (flatFromMinority A m S) + (A.powerset \ S).sum (flatFromMinority A m S) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
    rw [hsplit]
    have hdivmod : N * q + rem = m := Nat.div_add_mod m N
    by_cases hle : rem ≤ N - rem
    · have hr : min rem (N - rem) = rem := min_eq_left hle
      rw [hr] at hScard
      have h1 : S.sum (flatFromMinority A m S) = rem * (q + 1) := by
        have hc : S.sum (flatFromMinority A m S) = S.sum (fun _ => q + 1) :=
          Finset.sum_congr rfl fun u hu => by
            dsimp only [flatFromMinority]
            rw [ite_eq_right (not_not.mpr (hSsub hu)), ite_eq_left hle, ite_eq_left hu]
        rw [hc, Finset.sum_const, smul_eq_mul, hScard]
      have h2 : (A.powerset \ S).sum (flatFromMinority A m S) = (N - rem) * q := by
        have hc : (A.powerset \ S).sum (flatFromMinority A m S) = (A.powerset \ S).sum (fun _ => q) :=
          Finset.sum_congr rfl fun u hu => by
            obtain ⟨huP, huS⟩ := Finset.mem_sdiff.mp hu
            dsimp only [flatFromMinority]
            rw [ite_eq_right (not_not.mpr huP), ite_eq_left hle, ite_eq_right huS]
        rw [hc, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hSsub, hcardP, hScard]
      rw [h1, h2]
      have hmul : (N - rem) * q + rem * q = N * q := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hrem_lt)]
      have hmul2 : rem * (q + 1) = rem * q + rem := by ring
      omega
    · have hr : min rem (N - rem) = N - rem := min_eq_right (by omega)
      rw [hr] at hScard
      have h1 : S.sum (flatFromMinority A m S) = (N - rem) * q := by
        have hc : S.sum (flatFromMinority A m S) = S.sum (fun _ => q) :=
          Finset.sum_congr rfl fun u hu => by
            dsimp only [flatFromMinority]
            rw [ite_eq_right (not_not.mpr (hSsub hu)), ite_eq_right hle, ite_eq_left hu]
        rw [hc, Finset.sum_const, smul_eq_mul, hScard]
      have h2 : (A.powerset \ S).sum (flatFromMinority A m S) = rem * (q + 1) := by
        have hc : (A.powerset \ S).sum (flatFromMinority A m S) = (A.powerset \ S).sum (fun _ => q + 1) :=
          Finset.sum_congr rfl fun u hu => by
            obtain ⟨huP, huS⟩ := Finset.mem_sdiff.mp hu
            dsimp only [flatFromMinority]
            rw [ite_eq_right (not_not.mpr huP), ite_eq_right hle, ite_eq_right huS]
        rw [hc, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hSsub, hcardP, hScard]
        have : N - (N - rem) = rem := by omega
        rw [this]
      rw [h1, h2]
      have hmul : (N - rem) * q + rem * q = N * q := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hrem_lt)]
      have hmul2 : rem * (q + 1) = rem * q + rem := by ring
      omega
  have hmin : minorityOfFlat A m (flatFromMinority A m S) = S := by
    ext u
    dsimp only [minorityOfFlat]
    by_cases hle : rem ≤ N - rem
    · dsimp only [N, rem] at hle
      rw [ite_eq_left hle, Finset.mem_filter]
      dsimp only [flatFromMinority]
      constructor
      · rintro ⟨huP, h⟩
        rw [ite_eq_right (not_not.mpr huP), ite_eq_left hle] at h
        by_contra huS
        rw [ite_eq_right huS] at h; omega
      · intro huS
        exact ⟨hSsub huS, by rw [ite_eq_right (not_not.mpr (hSsub huS)), ite_eq_left hle, ite_eq_left huS]⟩
    · dsimp only [N, rem] at hle
      rw [ite_eq_right hle, Finset.mem_filter]
      dsimp only [flatFromMinority]
      constructor
      · rintro ⟨huP, h⟩
        rw [ite_eq_right (not_not.mpr huP), ite_eq_right hle] at h
        by_contra huS
        rw [ite_eq_right huS] at h; omega
      · intro huS
        exact ⟨hSsub huS, by rw [ite_eq_right (not_not.mpr (hSsub huS)), ite_eq_right hle, ite_eq_left huS]⟩
  exact ⟨hout, hfl, hsum, hmin⟩

private theorem minorityOfFlat_spec {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    (f : Finset α → ℕ) (hout : ∀ u ∉ A.powerset, f u = 0)
    (hfl : isFlat A f) (hsum : cubeSum A f = m) :
    minorityOfFlat A m f ∈ A.powerset.powersetCard (min (m % 2 ^ A.card) (2 ^ A.card - m % 2 ^ A.card)) ∧
    flatFromMinority A m (minorityOfFlat A m f) = f := by
  let N := 2 ^ A.card
  let rem := m % N
  let q := m / N
  obtain ⟨hval, hcard_hi⟩ := flat_values A f hfl
  rw [hsum] at hval hcard_hi
  have hNpos : 0 < N := Nat.two_pow_pos A.card
  have hrem_lt : rem < N := Nat.mod_lt m hNpos
  have hcardP : A.powerset.card = N := Finset.card_powerset A
  have hmem : minorityOfFlat A m f ∈ A.powerset.powersetCard (min rem (N - rem)) := by
    rw [Finset.mem_powersetCard]
    dsimp only [minorityOfFlat]
    by_cases hle : rem ≤ N - rem
    · rw [ite_eq_left hle, min_eq_left hle]
      exact ⟨Finset.filter_subset _ _, hcard_hi⟩
    · rw [ite_eq_right hle, min_eq_right (by omega)]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have hcompl : A.powerset.filter (fun u => f u = q) =
          A.powerset \ A.powerset.filter (fun u => f u = q + 1) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨huP, hfu⟩; exact ⟨huP, fun ⟨_, h⟩ => by omega⟩
        · rintro ⟨huP, hnot⟩
          refine ⟨huP, ?_⟩
          rcases hval u huP with h | h
          · exact h
          · exact absurd ⟨huP, h⟩ hnot
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcardP, hcard_hi]
  have hinv : flatFromMinority A m (minorityOfFlat A m f) = f := by
    funext u
    dsimp only [flatFromMinority, minorityOfFlat]
    by_cases huP : u ∈ A.powerset
    · rw [ite_eq_right (not_not.mpr huP)]
      by_cases hle : rem ≤ N - rem
      · rw [ite_eq_left hle, ite_eq_left hle]
        rcases hval u huP with h | h
        · rw [ite_eq_right (by simp [h]), h]
        · rw [ite_eq_left (Finset.mem_filter.mpr ⟨huP, h⟩), h]
      · rw [ite_eq_right hle, ite_eq_right hle]
        rcases hval u huP with h | h
        · rw [ite_eq_left (Finset.mem_filter.mpr ⟨huP, h⟩), h]
        · rw [ite_eq_right (by simp [h]), h]
    · rw [ite_eq_left huP, hout u huP]
  exact ⟨hmem, hinv⟩

private theorem cubeOverlap_flatFromMinority {α : Type} [DecidableEq α] (A : Finset α) (m : ℕ)
    {S : Finset (Finset α)}
    (hS : S ∈ A.powerset.powersetCard (min (m % 2 ^ A.card) (2 ^ A.card - m % 2 ^ A.card)))
    (hr3 : min (m % 2 ^ A.card) (2 ^ A.card - m % 2 ^ A.card) ≤ 3)
    {j : α} (hj : j ∈ A) :
    cubeOverlap A (flatFromMinority A m S) j =
      (m - min (m % 2 ^ A.card) (2 ^ A.card - m % 2 ^ A.card)) / 2 +
        if j ∈ edgeDirs A S then 1 else 0 := by
  let N := 2 ^ A.card
  let rem := m % N
  let r := min rem (N - rem)
  let q := m / N
  obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hlow := lowCube_card A hj
  have hNpos : 0 < N := Nat.two_pow_pos A.card
  have hrem_lt : rem < N := Nat.mod_lt m hNpos
  have hdivmod : N * q + rem = m := Nat.div_add_mod m N
  have hec_le : edgeCount A j S ≤ 1 := edgeCount_le_one A j (hScard.trans_le hr3)
  have hec_eq : edgeCount A j S = if j ∈ edgeDirs A S then 1 else 0 := by
    by_cases hmem : j ∈ edgeDirs A S
    · rw [ite_eq_left hmem]
      have hpos : 0 < edgeCount A j S := (Finset.mem_filter.mp hmem).2
      omega
    · rw [ite_eq_right hmem]
      have hnot : ¬ 0 < edgeCount A j S := fun h => hmem (Finset.mem_filter.mpr ⟨hj, h⟩)
      omega
  dsimp only [cubeOverlap]
  by_cases hle : rem ≤ N - rem
  · have hr_eq : r = rem := min_eq_left hle
    have hterm : ∀ u ∈ lowCube A j,
        min (flatFromMinority A m S u) (flatFromMinority A m S (insert j u)) =
          q + if u ∈ S ∧ insert j u ∈ S then 1 else 0 := by
      intro u hu
      have huP := (Finset.mem_filter.mp hu).1
      have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
      dsimp only [flatFromMinority]
      rw [ite_eq_right (not_not.mpr huP), ite_eq_right (not_not.mpr hjuP), ite_eq_left hle, ite_eq_left hle]
      by_cases h1 : u ∈ S <;> by_cases h2 : insert j u ∈ S <;> simp [h1, h2, q, N]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.card_filter]
    change (lowCube A j).card * q + edgeCount A j S = (m - r) / 2 + if j ∈ edgeDirs A S then 1 else 0
    have hbase : (lowCube A j).card * q = (m - r) / 2 := by
      have : 2 * ((lowCube A j).card * q) = m - r := by
        calc 2 * ((lowCube A j).card * q) = (2 * (lowCube A j).card) * q := by ring
          _ = N * q := by rw [hlow]
          _ = m - r := by omega
      omega
    rw [hbase, hec_eq]
  · have hr_eq : r = N - rem := min_eq_right (by omega)
    have hterm : ∀ u ∈ lowCube A j,
        min (flatFromMinority A m S u) (flatFromMinority A m S (insert j u)) =
          q + if u ∉ S ∧ insert j u ∉ S then 1 else 0 := by
      intro u hu
      have huP := (Finset.mem_filter.mp hu).1
      have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
      dsimp only [flatFromMinority]
      rw [ite_eq_right (not_not.mpr huP), ite_eq_right (not_not.mpr hjuP), ite_eq_right hle, ite_eq_right hle]
      by_cases h1 : u ∈ S <;> by_cases h2 : insert j u ∈ S <;> simp [h1, h2, q, N]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.card_filter]
    have hinc_excl : ((lowCube A j).filter (fun u => u ∉ S ∧ insert j u ∉ S)).card + r =
        (lowCube A j).card + edgeCount A j S := by
      have hcnt : (lowCube A j).sum (fun u => (if u ∈ S then 1 else 0) + (if insert j u ∈ S then 1 else 0)) = r := by
        rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
        have hSsplit : S = (lowCube A j).filter (fun u => u ∈ S) ∪
            (A.powerset.filter (fun u => j ∈ u ∧ u ∈ S)) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, lowCube]
          constructor
          · intro huS; by_cases hju : j ∈ u <;> [exact Or.inr ⟨hSsub huS, hju, huS⟩; exact Or.inl ⟨⟨hSsub huS, hju⟩, huS⟩]
          · rintro (⟨_, huS⟩ | ⟨_, _, huS⟩) <;> exact huS
        have hSdisj : Disjoint ((lowCube A j).filter (fun u => u ∈ S))
            (A.powerset.filter (fun u => j ∈ u ∧ u ∈ S)) := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2.1
        have hbij : ((lowCube A j).filter (fun u => insert j u ∈ S)).card =
            (A.powerset.filter (fun u => j ∈ u ∧ u ∈ S)).card := by
          refine Finset.card_bij (fun u _ => insert j u) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huL, hjuS⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hSsub hjuS, Finset.mem_insert_self j u, hjuS⟩
          · intro u1 hu1 u2 hu2 heq
            have hj1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
            have hj2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
            have := congrArg (fun s => s.erase j) heq
            rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
          · intro w hw
            obtain ⟨hwP, hjw, hwS⟩ := Finset.mem_filter.mp hw
            refine ⟨w.erase j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.Subset.trans (Finset.erase_subset j w) (Finset.mem_powerset.mp hwP)),
              Finset.notMem_erase j w⟩, by rwa [Finset.insert_erase hjw]⟩, Finset.insert_erase hjw⟩
        rw [hbij, ← Finset.card_union_of_disjoint hSdisj, ← hSsplit, hScard]
      have hpoint : (lowCube A j).sum (fun u => (if u ∉ S ∧ insert j u ∉ S then 1 else 0) +
            ((if u ∈ S then 1 else 0) + (if insert j u ∈ S then 1 else 0))) =
          (lowCube A j).sum (fun u => 1 + if u ∈ S ∧ insert j u ∈ S then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h1 : u ∈ S <;> by_cases h2 : insert j u ∈ S <;> simp [h1, h2]
      rw [Finset.sum_add_distrib, ← Finset.card_filter, hcnt,
          Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at hpoint
      exact hpoint
    have hbase : 2 * ((lowCube A j).card * q + ((lowCube A j).card - r)) = m - r := by
      have hge : r ≤ (lowCube A j).card := by omega
      have hsub : 2 * ((lowCube A j).card - r) = N - 2 * r := by omega
      calc 2 * ((lowCube A j).card * q + ((lowCube A j).card - r))
          = (2 * (lowCube A j).card) * q + 2 * ((lowCube A j).card - r) := by ring
        _ = N * q + (N - 2 * r) := by rw [hlow, hsub]
        _ = m - r := by omega
    have hge : r ≤ (lowCube A j).card := by omega
    have hbase2 : (lowCube A j).card * q + ((lowCube A j).card - r) = (m - r) / 2 := by omega
    rw [hec_eq] at hinc_excl
    change (lowCube A j).card * q + ((lowCube A j).filter (fun u => u ∉ S ∧ insert j u ∉ S)).card =
      (m - r) / 2 + if j ∈ edgeDirs A S then 1 else 0
    omega

private def waysCube (t r k : ℕ) : ℕ :=
  let N := 2 ^ t
  let singleEdge := (N / 2) * (N - 2 * t)
  if r = 0 then 1
  else if r = 1 then N
  else if r = 2 then
    if k = 0 then Nat.choose N 2 - t * (N / 2) else N / 2
  else if k = 2 then N
  else if k = 1 then singleEdge
  else Nat.choose N 3 - t * singleEdge - (Nat.choose t 2) * N

private theorem card_r2_single {α : Type} [DecidableEq α] (A : Finset α) {j : α} (hj : j ∈ A) :
    ((A.powerset.powersetCard 2).filter (fun S => edgeDirs A S = {j})).card = 2 ^ A.card / 2 := by
  have hbij : ((A.powerset.powersetCard 2).filter (fun S => edgeDirs A S = {j})).card = (lowCube A j).card := by
    symm
    refine Finset.card_bij (fun u _ => ({u, insert j u} : Finset (Finset α))) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, hju⟩ := Finset.mem_filter.mp hu
      have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
      have hne : u ≠ insert j u := fun h => hju (h ▸ Finset.mem_insert_self j u)
      have hsub : ({u, insert j u} : Finset (Finset α)) ⊆ A.powerset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_pair hne⟩, ?_⟩
      ext k
      rw [mem_edgeDirs_iff A hsub k, Finset.mem_singleton]
      constructor
      · rintro ⟨_, w, hw, htw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw htw
        have htu : toggle k u = insert j u := by
          rcases hw with hw | hw
          · rw [hw] at htw
            rcases htw with h | h
            · exact absurd h (toggle_ne k u)
            · exact h
          · rw [hw] at htw
            rcases htw with h | h
            · have := congrArg (toggle k) h; rw [toggle_toggle] at this; exact this.symm
            · exact absurd h (toggle_ne k (insert j u))
        have htj : toggle j u = insert j u := by dsimp only [toggle]; rw [ite_eq_right hju]
        exact toggle_inj (htu.trans htj.symm)
      · rintro rfl
        exact ⟨hj, u, Finset.mem_insert_self _ _, by rw [toggle, ite_eq_right hju]; simp⟩
    · intro u1 hu1 u2 hu2 heq
      have hj1 := (Finset.mem_filter.mp hu1).2
      have hj2 := (Finset.mem_filter.mp hu2).2
      have hmem : u1 ∈ ({u2, insert j u2} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h
      · rfl
      · exact absurd (h ▸ Finset.mem_insert_self j u2) hj1
    · intro S hS
      obtain ⟨hSp, hdir⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSp
      have hjmem : j ∈ edgeDirs A S := hdir ▸ Finset.mem_singleton_self j
      have hpos : 0 < edgeCount A j S := (Finset.mem_filter.mp hjmem).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨huL, huS, hjuS⟩ := Finset.mem_filter.mp hu
      have hju := (Finset.mem_filter.mp huL).2
      have hne : u ≠ insert j u := fun h => hju (h ▸ Finset.mem_insert_self j u)
      refine ⟨u, huL, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hScard, Finset.card_pair hne]
  have hlow := lowCube_card A hj
  omega

private theorem card_r3_pair {α : Type} [DecidableEq α] (A : Finset α) {j k : α}
    (hj : j ∈ A) (hk : k ∈ A) (hjk : j ≠ k) :
    ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = {j, k})).card = 2 ^ A.card := by
  have hbij : ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = {j, k})).card = A.powerset.card := by
    symm
    refine Finset.card_bij (fun u _ => ({u, toggle j u, toggle k u} : Finset (Finset α))) ?_ ?_ ?_
    · intro u hu
      have huA := Finset.mem_powerset.mp hu
      have hjuP : toggle j u ∈ A.powerset := Finset.mem_powerset.mpr (toggle_subset hj huA)
      have hkuP : toggle k u ∈ A.powerset := Finset.mem_powerset.mpr (toggle_subset hk huA)
      have hne1 : u ≠ toggle j u := (toggle_ne j u).symm
      have hne2 : u ≠ toggle k u := (toggle_ne k u).symm
      have hne3 : toggle j u ≠ toggle k u := fun h => hjk (toggle_inj h)
      have hsub : ({u, toggle j u, toggle k u} : Finset (Finset α)) ⊆ A.powerset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, toggle j u, toggle k u} : Finset (Finset α)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard3⟩, ?_⟩
      ext l
      rw [mem_edgeDirs_iff A hsub l, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, w, hw, htw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw htw
        have hpar_jk : (toggle j u).card % 2 = (toggle k u).card % 2 := by
          have hpj := toggle_card_mod2 j u
          have hpk := toggle_card_mod2 k u
          omega
        rcases hw with hw | hw | hw
        · rw [hw] at htw
          rcases htw with h | h | h
          · exact absurd h (toggle_ne l u)
          · exact Or.inl (toggle_inj h)
          · exact Or.inr (toggle_inj h)
        · rw [hw] at htw
          rcases htw with h | h | h
          · have := congrArg (toggle l) h; rw [toggle_toggle] at this; exact Or.inl (toggle_inj this.symm)
          · exact absurd h (toggle_ne l (toggle j u))
          · have hpl := toggle_card_mod2 l (toggle j u); rw [h] at hpl; omega
        · rw [hw] at htw
          rcases htw with h | h | h
          · have := congrArg (toggle l) h; rw [toggle_toggle] at this; exact Or.inr (toggle_inj this.symm)
          · have hpl := toggle_card_mod2 l (toggle k u); rw [h] at hpl; omega
          · exact absurd h (toggle_ne l (toggle k u))
      · rintro (rfl | rfl)
        · exact ⟨hj, u, by simp, by simp⟩
        · exact ⟨hk, u, by simp, by simp⟩
    · intro u1 _ u2 _ heq
      have hmem : u1 ∈ ({u2, toggle j u2, toggle k u2} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | h1 | h1
      · rfl
      · exfalso
        have hp_u1_eq : (toggle j u1).card % 2 = (toggle k u1).card % 2 := by
          have := toggle_card_mod2 j u1; have := toggle_card_mod2 k u1; omega
        have hp_u2_eq : (toggle j u2).card % 2 = (toggle k u2).card % 2 := by
          have := toggle_card_mod2 j u2; have := toggle_card_mod2 k u2; omega
        have hcnt : ∀ u : Finset α,
            (({u, toggle j u, toggle k u} : Finset (Finset α)).filter (fun x => x.card % 2 = u.card % 2)).card = 1 := by
          intro u
          have hpj := toggle_card_mod2 j u
          have hpk := toggle_card_mod2 k u
          have : ({u, toggle j u, toggle k u} : Finset (Finset α)).filter (fun x => x.card % 2 = u.card % 2) = {u} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hp⟩
              · rfl
              · exact absurd hp hpj
              · exact absurd hp hpk
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [this, Finset.card_singleton]
        have hcnt2 : (({u2, toggle j u2, toggle k u2} : Finset (Finset α)).filter
            (fun x => x.card % 2 = (toggle j u2).card % 2)).card = 2 := by
          have hpj := toggle_card_mod2 j u2
          have hpk := toggle_card_mod2 k u2
          have hne3 : toggle j u2 ≠ toggle k u2 := fun h => hjk (toggle_inj h)
          have : ({u2, toggle j u2, toggle k u2} : Finset (Finset α)).filter
              (fun x => x.card % 2 = (toggle j u2).card % 2) = {toggle j u2, toggle k u2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hp⟩
              · exact absurd hp.symm hpj
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨Or.inr (Or.inr rfl), hp_u2_eq.symm⟩
          rw [this, Finset.card_pair hne3]
        have h1c := hcnt u1
        rw [heq, h1] at h1c
        omega
      · exfalso
        have hp_u2_eq : (toggle j u2).card % 2 = (toggle k u2).card % 2 := by
          have := toggle_card_mod2 j u2; have := toggle_card_mod2 k u2; omega
        have hcnt : ∀ u : Finset α,
            (({u, toggle j u, toggle k u} : Finset (Finset α)).filter (fun x => x.card % 2 = u.card % 2)).card = 1 := by
          intro u
          have hpj := toggle_card_mod2 j u
          have hpk := toggle_card_mod2 k u
          have : ({u, toggle j u, toggle k u} : Finset (Finset α)).filter (fun x => x.card % 2 = u.card % 2) = {u} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hp⟩
              · rfl
              · exact absurd hp hpj
              · exact absurd hp hpk
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [this, Finset.card_singleton]
        have hcnt2 : (({u2, toggle j u2, toggle k u2} : Finset (Finset α)).filter
            (fun x => x.card % 2 = (toggle k u2).card % 2)).card = 2 := by
          have hpj := toggle_card_mod2 j u2
          have hpk := toggle_card_mod2 k u2
          have hne3 : toggle j u2 ≠ toggle k u2 := fun h => hjk (toggle_inj h)
          have : ({u2, toggle j u2, toggle k u2} : Finset (Finset α)).filter
              (fun x => x.card % 2 = (toggle k u2).card % 2) = {toggle j u2, toggle k u2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hp⟩
              · exact absurd hp.symm hpk
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hp_u2_eq⟩
              · exact ⟨Or.inr (Or.inr rfl), rfl⟩
          rw [this, Finset.card_pair hne3]
        have h1c := hcnt u1
        rw [heq, h1] at h1c
        omega
    · intro S hS
      obtain ⟨hSp, hdir⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSp
      have hjmem : j ∈ edgeDirs A S := hdir ▸ Finset.mem_insert_self j {k}
      have hkmem : k ∈ edgeDirs A S := hdir ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
      obtain ⟨_, a, haS, hjaS⟩ := (mem_edgeDirs_iff A hSsub j).mp hjmem
      obtain ⟨_, b, hbS, hkbS⟩ := (mem_edgeDirs_iff A hSsub k).mp hkmem
      have hne_a : a ≠ toggle j a := (toggle_ne j a).symm
      have hne_b : b ≠ toggle k b := (toggle_ne k b).symm
      have hshare : ∃ u ∈ S, toggle j u ∈ S ∧ toggle k u ∈ S := by
        by_cases h1 : b = a
        · exact ⟨a, haS, hjaS, h1 ▸ hkbS⟩
        · by_cases h2 : b = toggle j a
          · exact ⟨toggle j a, hjaS, by rwa [toggle_toggle], h2 ▸ hkbS⟩
          · by_cases h3 : toggle k b = a
            · exact ⟨a, haS, hjaS, by rw [← h3, toggle_toggle]; exact hbS⟩
            · by_cases h4 : toggle k b = toggle j a
              · exact ⟨toggle j a, hjaS, by rwa [toggle_toggle], by rw [← h4, toggle_toggle]; exact hbS⟩
              · exfalso
                have hsub4 : ({a, toggle j a, b, toggle k b} : Finset (Finset α)) ⊆ S := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have h4c : ({a, toggle j a, b, toggle k b} : Finset (Finset α)).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne_a, Ne.symm h1, Ne.symm h3]),
                      Finset.card_insert_of_notMem (by simp [Ne.symm h2, Ne.symm h4]),
                      Finset.card_pair hne_b]
                have := Finset.card_le_card hsub4
                omega
      obtain ⟨u, huS, hjuS, hkuS⟩ := hshare
      have hne1 : u ≠ toggle j u := (toggle_ne j u).symm
      have hne2 : u ≠ toggle k u := (toggle_ne k u).symm
      have hne3 : toggle j u ≠ toggle k u := fun h => hjk (toggle_inj h)
      refine ⟨u, hSsub huS, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hScard, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  rw [hbij, Finset.card_powerset]

private theorem card_r3_single {α : Type} [DecidableEq α] (A : Finset α) {j : α} (hj : j ∈ A) :
    ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = {j})).card =
      (2 ^ A.card / 2) * (2 ^ A.card - 2 * A.card) := by
  let nbrs (u : Finset α) : Finset (Finset α) :=
    A.image (fun k => toggle k u) ∪ A.image (fun k => toggle k (insert j u))
  let dom : Finset (Σ _ : Finset α, Finset α) :=
    (lowCube A j).sigma (fun u => A.powerset \ nbrs u)
  have hbij : ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = {j})).card = dom.card := by
    symm
    refine Finset.card_bij (fun p _ => ({p.1, insert j p.1, p.2} : Finset (Finset α))) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      obtain ⟨huL, hvS⟩ := Finset.mem_sigma.mp hp
      obtain ⟨huP, hju⟩ := Finset.mem_filter.mp huL
      obtain ⟨hvP, hvnbr⟩ := Finset.mem_sdiff.mp hvS
      have hjuP : insert j u ∈ A.powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset hj (Finset.mem_powerset.mp huP))
      have hne_uj : u ≠ insert j u := fun h => hju (h ▸ Finset.mem_insert_self j u)
      have hne_vu : v ≠ u := by
        intro h; subst h
        apply hvnbr
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, ?_⟩)
        dsimp only [toggle]; rw [ite_eq_left (Finset.mem_insert_self j v), Finset.erase_insert hju]
      have hne_vju : v ≠ insert j u := by
        intro h; subst h
        apply hvnbr
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, ?_⟩)
        dsimp only [toggle]; rw [ite_eq_right hju]
      have hsub : ({u, insert j u, v} : Finset (Finset α)) ⊆ A.powerset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, insert j u, v} : Finset (Finset α)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_uj, hne_vu.symm]), Finset.card_pair hne_vju.symm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard3⟩, ?_⟩
      ext k
      rw [mem_edgeDirs_iff A hsub k, Finset.mem_singleton]
      constructor
      · rintro ⟨hkA, w, hw, htw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw htw
        rcases hw with hw | hw | hw
        · rw [hw] at htw
          rcases htw with h | h | h
          · exact absurd h (toggle_ne k u)
          · have htj : toggle j u = insert j u := by dsimp only [toggle]; rw [ite_eq_right hju]
            exact toggle_inj (h.trans htj.symm)
          · exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkA, h⟩)) hvnbr
        · rw [hw] at htw
          rcases htw with h | h | h
          · have htj : toggle j (insert j u) = u := by
              dsimp only [toggle]; rw [ite_eq_left (Finset.mem_insert_self j u), Finset.erase_insert hju]
            exact toggle_inj (h.trans htj.symm)
          · exact absurd h (toggle_ne k (insert j u))
          · exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkA, h⟩)) hvnbr
        · rw [hw] at htw
          rcases htw with h | h | h
          · have := congrArg (toggle k) h; rw [toggle_toggle] at this
            exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkA, this.symm⟩)) hvnbr
          · have := congrArg (toggle k) h; rw [toggle_toggle] at this
            exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkA, this.symm⟩)) hvnbr
          · exact absurd h (toggle_ne k v)
      · rintro rfl
        exact ⟨hj, u, by simp, by rw [toggle, ite_eq_right hju]; simp⟩
    · rintro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
      obtain ⟨hu1L, hv1S⟩ := Finset.mem_sigma.mp hp1
      obtain ⟨hu2L, hv2S⟩ := Finset.mem_sigma.mp hp2
      have hju1 := (Finset.mem_filter.mp hu1L).2
      have hju2 := (Finset.mem_filter.mp hu2L).2
      have hne_v1u1 : v1 ≠ u1 := by
        intro h; subst h
        exact (Finset.mem_sdiff.mp hv1S).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, by
          dsimp only [toggle]; rw [ite_eq_left (Finset.mem_insert_self j v1), Finset.erase_insert hju1]⟩))
      have hne_v1ju1 : v1 ≠ insert j u1 := by
        intro h; subst h
        exact (Finset.mem_sdiff.mp hv1S).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, by
          dsimp only [toggle]; rw [ite_eq_right hju1]⟩))
      have hne_v2u2 : v2 ≠ u2 := by
        intro h; subst h
        exact (Finset.mem_sdiff.mp hv2S).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, by
          dsimp only [toggle]; rw [ite_eq_left (Finset.mem_insert_self j v2), Finset.erase_insert hju2]⟩))
      have hne_v2ju2 : v2 ≠ insert j u2 := by
        intro h; subst h
        exact (Finset.mem_sdiff.mp hv2S).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, by
          dsimp only [toggle]; rw [ite_eq_right hju2]⟩))
      have hS_le3 : ({u1, insert j u1, v1} : Finset (Finset α)).card ≤ 3 := by
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      have hec := edgeCount_le_one A j hS_le3
      have h1in : u1 ∈ (lowCube A j).filter (fun u => u ∈ ({u1, insert j u1, v1} : Finset (Finset α)) ∧
          insert j u ∈ ({u1, insert j u1, v1} : Finset (Finset α))) :=
        Finset.mem_filter.mpr ⟨hu1L, by simp, by simp⟩
      have h2in : u2 ∈ (lowCube A j).filter (fun u => u ∈ ({u1, insert j u1, v1} : Finset (Finset α)) ∧
          insert j u ∈ ({u1, insert j u1, v1} : Finset (Finset α))) :=
        Finset.mem_filter.mpr ⟨hu2L, heq ▸ by simp, heq ▸ by simp⟩
      have hu_eq : u1 = u2 := Finset.card_le_one.mp hec u1 h1in u2 h2in
      subst hu_eq
      have hv1mem : v1 ∈ ({u1, insert j u1, v2} : Finset (Finset α)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1mem
      rcases hv1mem with h | h | h
      · exact absurd h hne_v1u1
      · exact absurd h hne_v1ju1
      · subst h; rfl
    · intro S hS
      obtain ⟨hSp, hdir⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSp
      have hjmem : j ∈ edgeDirs A S := hdir ▸ Finset.mem_singleton_self j
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hjmem).2
      obtain ⟨huL, huS, hjuS⟩ := Finset.mem_filter.mp hu
      have hju := (Finset.mem_filter.mp huL).2
      have hne_uj : u ≠ insert j u := fun h => hju (h ▸ Finset.mem_insert_self j u)
      have hsub2 : ({u, insert j u} : Finset (Finset α)) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hrem1 : (S \ {u, insert j u}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub2, hScard, Finset.card_pair hne_uj]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem1
      have hv_mem : v ∈ S \ {u, insert j u} := hv_eq ▸ Finset.mem_singleton_self v
      obtain ⟨hvS, hvnot2⟩ := Finset.mem_sdiff.mp hv_mem
      have hne_vu : v ≠ u := fun h => hvnot2 (h ▸ Finset.mem_insert_self _ _)
      have hne_vju : v ≠ insert j u := fun h => hvnot2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hvnbr : v ∉ nbrs u := by
        intro hn
        rcases Finset.mem_union.mp hn with h1 | h2
        · obtain ⟨k, hkA, hkv⟩ := Finset.mem_image.mp h1
          have hkmem : k ∈ edgeDirs A S := (mem_edgeDirs_iff A hSsub k).mpr ⟨hkA, u, huS, hkv ▸ hvS⟩
          rw [hdir, Finset.mem_singleton] at hkmem
          subst k
          have htj : toggle j u = insert j u := by dsimp only [toggle]; rw [ite_eq_right hju]
          exact hne_vju (hkv.symm.trans htj)
        · obtain ⟨k, hkA, hkv⟩ := Finset.mem_image.mp h2
          have hkmem : k ∈ edgeDirs A S := (mem_edgeDirs_iff A hSsub k).mpr ⟨hkA, insert j u, hjuS, hkv ▸ hvS⟩
          rw [hdir, Finset.mem_singleton] at hkmem
          subst k
          have htj : toggle j (insert j u) = u := by
            dsimp only [toggle]; rw [ite_eq_left (Finset.mem_insert_self j u), Finset.erase_insert hju]
          exact hne_vu (hkv.symm.trans htj)
      refine ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨huL, Finset.mem_sdiff.mpr ⟨hSsub hvS, hvnbr⟩⟩, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hScard, Finset.card_insert_of_notMem (by simp [hne_uj, hne_vu.symm]), Finset.card_pair hne_vju.symm]
  have hfiber : ∀ u ∈ lowCube A j, (A.powerset \ nbrs u).card = 2 ^ A.card - 2 * A.card := by
    intro u huL
    obtain ⟨huP, hju⟩ := Finset.mem_filter.mp huL
    have huA := Finset.mem_powerset.mp huP
    have hjuA : insert j u ⊆ A := Finset.insert_subset hj huA
    have hsub1 : A.image (fun k => toggle k u) ⊆ A.powerset := by
      intro x hx; obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_powerset.mpr (toggle_subset hkA huA)
    have hsub2 : A.image (fun k => toggle k (insert j u)) ⊆ A.powerset := by
      intro x hx; obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_powerset.mpr (toggle_subset hkA hjuA)
    have hdisj : Disjoint (A.image (fun k => toggle k u)) (A.image (fun k => toggle k (insert j u))) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp h2
      have hp1 := toggle_card_mod2 k1 u
      have hp2 := toggle_card_mod2 k2 (insert j u)
      rw [Finset.card_insert_of_notMem hju] at hp2
      rw [heq] at hp2
      omega
    have hc1 : (A.image (fun k => toggle k u)).card = A.card :=
      Finset.card_image_of_injective A (fun _ _ h => toggle_inj h)
    have hc2 : (A.image (fun k => toggle k (insert j u))).card = A.card :=
      Finset.card_image_of_injective A (fun _ _ h => toggle_inj h)
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hsub1 hsub2), Finset.card_powerset,
        Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hlow := lowCube_card A hj
  have : (lowCube A j).card = 2 ^ A.card / 2 := by omega
  rw [this]

private theorem card_edgeDirs_eq_waysCube {α : Type} [DecidableEq α] (A : Finset α)
    {r : ℕ} (hr3 : r ≤ 3) (hrhalf : 2 * r ≤ 2 ^ A.card)
    {a : Finset α} (haA : a ⊆ A) (hacard : a.card ≤ r - 1) :
    ((A.powerset.powersetCard r).filter (fun S => edgeDirs A S = a)).card =
      waysCube A.card r a.card := by
  let t := A.card
  let N := 2 ^ t
  have hcardP : A.powerset.card = N := Finset.card_powerset A
  by_cases hr0 : r = 0
  · subst hr0
    have ha0 : a = ∅ := Finset.card_eq_zero.mp (by omega)
    subst ha0
    have hfilt : (A.powerset.powersetCard 0).filter (fun S => edgeDirs A S = ∅) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl
        refine ⟨rfl, ?_⟩
        ext j; simp [edgeDirs, edgeCount]
    rw [hfilt, Finset.card_singleton]
    simp [waysCube]
  · by_cases hr1 : r = 1
    · subst hr1
      have ha0 : a = ∅ := Finset.card_eq_zero.mp (by omega)
      subst ha0
      have hfilt : (A.powerset.powersetCard 1).filter (fun S => edgeDirs A S = ∅) = A.powerset.powersetCard 1 := by
        refine Finset.filter_true_of_mem fun S hS => ?_
        obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
        have := edgeDirs_card_le A hSsub (by omega)
        exact Finset.card_eq_zero.mp (by omega)
      rw [hfilt, Finset.card_powersetCard, hcardP, Nat.choose_one_right]
      simp [waysCube, N, t]
    · by_cases hr2 : r = 2
      · subst hr2
        by_cases ha1 : a.card = 1
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ha1
          rw [card_r2_single A (haA (Finset.mem_singleton_self j))]
          simp [waysCube]
        · have ha0 : a.card = 0 := by omega
          have ha_eq : a = ∅ := Finset.card_eq_zero.mp ha0
          subst ha_eq
          let targets : Finset (Finset α) := insert ∅ (A.image singleton)
          have hmaps : ∀ S ∈ A.powerset.powersetCard 2, edgeDirs A S ∈ targets := by
            intro S hS
            obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
            have hle := edgeDirs_card_le A hSsub (by omega)
            by_cases hc0 : (edgeDirs A S).card = 0
            · rw [Finset.card_eq_zero.mp hc0]; exact Finset.mem_insert_self _ _
            · have hc1 : (edgeDirs A S).card = 1 := by omega
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
              have hjA : j ∈ A := (Finset.mem_filter.mp (hj ▸ Finset.mem_singleton_self j)).1
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjA, hj.symm⟩)
          have htot := Finset.card_eq_sum_card_fiberwise hmaps
          rw [Finset.card_powersetCard, hcardP] at htot
          have h0not : (∅ : Finset α) ∉ A.image singleton := by
            intro h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
            exact Finset.singleton_ne_empty j hj
          rw [Finset.sum_insert h0not, Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)] at htot
          have hsum1 : A.sum (fun j => ((A.powerset.powersetCard 2).filter (fun S => edgeDirs A S = {j})).card) =
              t * (N / 2) := by
            rw [Finset.sum_congr rfl (fun j hj => card_r2_single A hj), Finset.sum_const, smul_eq_mul]
          rw [hsum1] at htot
          simp [waysCube]
          dsimp only [t, N] at htot ⊢
          omega
      · have hr3eq : r = 3 := by omega
        subst hr3eq
        by_cases ha2 : a.card = 2
        · obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp ha2
          rw [card_r3_pair A (haA (by simp)) (haA (by simp)) hjk]
          simp [waysCube, Finset.card_pair hjk]
        · by_cases ha1 : a.card = 1
          · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ha1
            rw [card_r3_single A (haA (Finset.mem_singleton_self j))]
            simp [waysCube]
          · have ha0 : a.card = 0 := by omega
            have ha_eq : a = ∅ := Finset.card_eq_zero.mp ha0
            subst ha_eq
            let T1 := A.image (fun j => ({j} : Finset α))
            let T2 := A.powersetCard 2
            let targets := insert (∅ : Finset α) (T1 ∪ T2)
            have hmaps : ∀ S ∈ A.powerset.powersetCard 3, edgeDirs A S ∈ targets := by
              intro S hS
              obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
              have hle := edgeDirs_card_le A hSsub (by omega)
              have hedA : edgeDirs A S ⊆ A := Finset.filter_subset _ _
              by_cases hc0 : (edgeDirs A S).card = 0
              · rw [Finset.card_eq_zero.mp hc0]; exact Finset.mem_insert_self _ _
              · by_cases hc1 : (edgeDirs A S).card = 1
                · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
                  have hjA : j ∈ A := hedA (hj ▸ Finset.mem_singleton_self j)
                  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjA, hj.symm⟩))
                · have hc2 : (edgeDirs A S).card = 2 := by omega
                  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hedA, hc2⟩))
            have htot := Finset.card_eq_sum_card_fiberwise hmaps
            rw [Finset.card_powersetCard, hcardP] at htot
            have h0not : (∅ : Finset α) ∉ T1 ∪ T2 := by
              intro h; rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1; exact Finset.singleton_ne_empty j hj
              · have := (Finset.mem_powersetCard.mp h2).2; simp at this
            have hdisj12 : Disjoint T1 T2 := by
              rw [Finset.disjoint_left]
              intro s h1 h2
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
              have := (Finset.mem_powersetCard.mp h2).2; simp at this
            rw [Finset.sum_insert h0not, Finset.sum_union hdisj12,
                Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)] at htot
            have hsum1 : A.sum (fun j => ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = {j})).card) =
                t * ((N / 2) * (N - 2 * t)) := by
              rw [Finset.sum_congr rfl (fun j hj => card_r3_single A hj), Finset.sum_const, smul_eq_mul]
            have hsum2 : T2.sum (fun p => ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = p)).card) =
                Nat.choose t 2 * N := by
              have : ∀ p ∈ T2, ((A.powerset.powersetCard 3).filter (fun S => edgeDirs A S = p)).card = N := by
                intro p hp
                obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
                obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hp2
                exact card_r3_pair A (hpA (by simp)) (hpA (by simp)) hjk
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
            rw [hsum1, hsum2] at htot
            simp [waysCube]
            dsimp only [t, N] at htot ⊢
            omega

private theorem edge_same_color {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Fin n × Fin n} (he : e ∈ E) : color e.1 = color e.2 := by
  let Z := Finset.univ.filter (fun i : Fin n => color i = color e.1)
  have hZ : ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z) := by
    intro i j hij; simp [Z, hij]
  have hE := (hpart Z).mpr hZ e he
  have h1 : e.1 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact (Finset.mem_filter.mp (hE.mp h1)).2.symm


private def compOf {n c : ℕ} (color : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => color i = j)

private def normOf {n c : ℕ} (color : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ compOf color (color i) ⊆ x)

private def axesOf {n c : ℕ} (color : Fin n → Fin c) (z : Finset (Fin n)) : Finset (Fin c) :=
  Finset.univ.filter (fun j : Fin c => Disjoint z (compOf color j))

private def lowOf {n c : ℕ} (color : Fin n → Fin c) (j : Fin c) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun x : Finset (Fin n) => Disjoint x (compOf color j))

private def overlapOf {n c : ℕ} (color : Fin n → Fin c) (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  (lowOf color j).sum (fun x => min (w x) (w (x ∪ compOf color j)))

private def canonMassOf {n c : ℕ} (color : Fin n → Fin c) (w : Finset (Fin n) → ℕ) (z : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun x : Finset (Fin n) => normOf color x = z)).sum w

private def collisionsOf {n : ℕ} (w : Finset (Fin n) → ℕ) : ℕ :=
  ∑ x : Finset (Fin n), Nat.choose (w x) 2

private def toCubeOf {n c : ℕ} (color : Fin n → Fin c) (z x : Finset (Fin n)) : Finset (Fin c) :=
  (axesOf color z).filter (fun j => compOf color j ⊆ x)

private def fromCubeOf {n c : ℕ} (color : Fin n → Fin c) (z : Finset (Fin n)) (u : Finset (Fin c)) : Finset (Fin n) :=
  z ∪ u.biUnion (compOf color)

private theorem compOf_nonempty {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (j : Fin c) : (compOf color j).Nonempty := by
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private theorem normOf_idem {n c : ℕ} (color : Fin n → Fin c) (x : Finset (Fin n)) :
    normOf color (normOf color x) = normOf color x := by
  ext i
  change i ∈ (normOf color x).filter _ ↔ i ∈ x.filter _
  rw [Finset.mem_filter, Finset.mem_filter]
  change (i ∈ x.filter _ ∧ _) ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, fun hsub => h2 (Finset.Subset.trans hsub (Finset.filter_subset _ _))⟩

private theorem normOf_fixed_iff {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (z : Finset (Fin n)) :
    normOf color z = z ↔ ∀ j : Fin c, ¬ compOf color j ⊆ z := by
  constructor
  · intro hz j hsub
    obtain ⟨i, hi⟩ := compOf_nonempty color hsurj j
    have hcol : color i = j := (Finset.mem_filter.mp hi).2
    have hiz : i ∈ z := hsub hi
    have hnot : i ∉ normOf color z := fun hmem => (Finset.mem_filter.mp hmem).2 (hcol ▸ hsub)
    exact hnot (hz.symm ▸ hiz)
  · intro hno
    ext i
    simp only [normOf, Finset.mem_filter]
    exact ⟨And.left, fun hi => ⟨hi, hno (color i)⟩⟩

private theorem fromCubeOf_norm {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) {z : Finset (Fin n)} (hz : normOf color z = z)
    {u : Finset (Fin c)} (hu : u ⊆ axesOf color z) :
    normOf color (fromCubeOf color z u) = z := by
  have hno := (normOf_fixed_iff color hsurj z).mp hz
  have hcomp_in : ∀ j : Fin c, compOf color j ⊆ fromCubeOf color z u ↔ j ∈ u := by
    intro j
    constructor
    · intro hsub
      by_contra hju
      have hsubz : compOf color j ⊆ z := by
        intro i hi
        rcases Finset.mem_union.mp (hsub hi) with h1 | h2
        · exact h1
        · obtain ⟨k, hku, hik⟩ := Finset.mem_biUnion.mp h2
          have hjk : j = k := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hik).2
          exact absurd (hjk ▸ hku) hju
      exact hno j hsubz
    · intro hju i hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hju, hi⟩)
  ext i
  simp only [normOf, Finset.mem_filter, hcomp_in]
  constructor
  · rintro ⟨hmem, hnot⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact h1
    · obtain ⟨k, hku, hik⟩ := Finset.mem_biUnion.mp h2
      have hcol := (Finset.mem_filter.mp hik).2
      exact absurd (hcol ▸ hku) hnot
  · intro hiz
    refine ⟨Finset.mem_union_left _ hiz, fun hcu => ?_⟩
    have hdisj : Disjoint z (compOf color (color i)) := (Finset.mem_filter.mp (hu hcu)).2
    exact Finset.disjoint_left.mp hdisj hiz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

private theorem toCubeOf_fromCubeOf {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) {z : Finset (Fin n)} (hz : normOf color z = z)
    {u : Finset (Fin c)} (hu : u ⊆ axesOf color z) :
    toCubeOf color z (fromCubeOf color z u) = u := by
  have hno := (normOf_fixed_iff color hsurj z).mp hz
  ext j
  simp only [toCubeOf, Finset.mem_filter]
  constructor
  · rintro ⟨_, hsub⟩
    by_contra hju
    have hsubz : compOf color j ⊆ z := by
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with h1 | h2
      · exact h1
      · obtain ⟨k, hku, hik⟩ := Finset.mem_biUnion.mp h2
        have hjk : j = k := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hik).2
        exact absurd (hjk ▸ hku) hju
    exact hno j hsubz
  · intro hju
    exact ⟨hu hju, fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hju, hi⟩)⟩

private theorem fromCubeOf_toCubeOf {n c : ℕ} (color : Fin n → Fin c) (x : Finset (Fin n)) :
    fromCubeOf color (normOf color x) (toCubeOf color (normOf color x) x) = x := by
  ext i
  simp only [fromCubeOf, toCubeOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro (h1 | ⟨j, ⟨_, hsub⟩, hij⟩)
    · exact (Finset.mem_filter.mp h1).1
    · exact hsub hij
  · intro hix
    by_cases hc : compOf color (color i) ⊆ x
    · refine Or.inr ⟨color i, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hcola := (Finset.mem_filter.mp ha2).2
      exact (Finset.mem_filter.mp ha1).2 (hcola ▸ hc)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hix, hc⟩)

private theorem canonMassOf_eq_cubeSum {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (w : Finset (Fin n) → ℕ)
    {z : Finset (Fin n)} (hz : normOf color z = z) :
    canonMassOf color w z = cubeSum (axesOf color z) (fun u => w (fromCubeOf color z u)) := by
  dsimp only [canonMassOf, cubeSum]
  refine Finset.sum_bij (fun x _ => toCubeOf color z x) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro x1 hx1 x2 hx2 heq
    have hn1 : normOf color x1 = z := (Finset.mem_filter.mp hx1).2
    have hn2 : normOf color x2 = z := (Finset.mem_filter.mp hx2).2
    rw [← fromCubeOf_toCubeOf color x1, ← fromCubeOf_toCubeOf color x2, hn1, hn2, heq]
  · intro u hu
    have huA := Finset.mem_powerset.mp hu
    exact ⟨fromCubeOf color z u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromCubeOf_norm color hsurj hz huA⟩,
      toCubeOf_fromCubeOf color hsurj hz huA⟩
  · intro x hx
    have hn : normOf color x = z := (Finset.mem_filter.mp hx).2
    rw [← hn, fromCubeOf_toCubeOf color x]

private theorem collisionsOf_decomp {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (w : Finset (Fin n) → ℕ) :
    collisionsOf w = (Finset.univ.filter (fun z : Finset (Fin n) => normOf color z = z)).sum
      (fun z => cubeColl (axesOf color z) (fun u => w (fromCubeOf color z u))) := by
  dsimp only [collisionsOf]
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Finset (Fin n))),
      normOf color x ∈ Finset.univ.filter (fun z : Finset (Fin n) => normOf color z = z) :=
    fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, normOf_idem color x⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzfix : normOf color z = z := (Finset.mem_filter.mp hz).2
  dsimp only [cubeColl]
  refine Finset.sum_bij (fun x _ => toCubeOf color z x) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro x1 hx1 x2 hx2 heq
    have hn1 := (Finset.mem_filter.mp hx1).2
    have hn2 := (Finset.mem_filter.mp hx2).2
    rw [← fromCubeOf_toCubeOf color x1, ← fromCubeOf_toCubeOf color x2, hn1, hn2, heq]
  · intro u hu
    have huA := Finset.mem_powerset.mp hu
    exact ⟨fromCubeOf color z u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fromCubeOf_norm color hsurj hzfix huA⟩,
      toCubeOf_fromCubeOf color hsurj hzfix huA⟩
  · intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    rw [← hn, fromCubeOf_toCubeOf color x]

private theorem overlapOf_decomp {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color) (M : Finset (Fin n) → ℕ)
    (hMnorm : ∀ z, normOf color z ≠ z → M z = 0)
    (w : Finset (Fin n) → ℕ) (hwM : canonMassOf color w = M) (j : Fin c) :
    overlapOf color w j =
      ((Finset.univ.filter (fun z => 0 < M z)).filter (fun z => j ∈ axesOf color z)).sum
        (fun z => cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j) := by
  dsimp only [overlapOf]
  let occ := Finset.univ.filter (fun z : Finset (Fin n) => 0 < M z)
  have hmaps : ∀ x ∈ lowOf color j,
      normOf color x ∈ Finset.univ.filter (fun z : Finset (Fin n) => normOf color z = z ∧ j ∈ axesOf color z) := by
    intro x hx
    have hdisj : Disjoint x (compOf color j) := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, normOf_idem color x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsub : occ.filter (fun z => j ∈ axesOf color z) ⊆
      Finset.univ.filter (fun z : Finset (Fin n) => normOf color z = z ∧ j ∈ axesOf color z) := by
    intro z hz
    obtain ⟨hzocc, hjz⟩ := Finset.mem_filter.mp hz
    have hMzpos : 0 < M z := (Finset.mem_filter.mp hzocc).2
    have hfix : normOf color z = z := by by_contra hne; exact absurd (hMnorm z hne) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hfix, hjz⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hzocc, hjz⟩ := Finset.mem_filter.mp hz
    have hzfix : normOf color z = z := by
      by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
    dsimp only [cubeOverlap]
    refine Finset.sum_bij (fun x _ => toCubeOf color z x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxlow, _⟩ := Finset.mem_filter.mp hx
      have hdisj : Disjoint x (compOf color j) := (Finset.mem_filter.mp hxlow).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      intro hjmem
      have hsubc : compOf color j ⊆ x := (Finset.mem_filter.mp hjmem).2
      obtain ⟨i, hi⟩ := compOf_nonempty color hsurj j
      exact Finset.disjoint_left.mp hdisj (hsubc hi) hi
    · intro x1 hx1 x2 hx2 heq
      have hn1 := (Finset.mem_filter.mp hx1).2
      have hn2 := (Finset.mem_filter.mp hx2).2
      rw [← fromCubeOf_toCubeOf color x1, ← fromCubeOf_toCubeOf color x2, hn1, hn2, heq]
    · intro u hu
      obtain ⟨huP, hju⟩ := Finset.mem_filter.mp hu
      have huA := Finset.mem_powerset.mp huP
      refine ⟨fromCubeOf color z u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        fromCubeOf_norm color hsurj hzfix huA⟩, toCubeOf_fromCubeOf color hsurj hzfix huA⟩
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_union.mp h1 with h1z | h1u
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hjz).2 h1z h2
      · obtain ⟨k, hku, hik⟩ := Finset.mem_biUnion.mp h1u
        have hkj : k = j := (Finset.mem_filter.mp hik).2.symm.trans (Finset.mem_filter.mp h2).2
        exact hju (hkj ▸ hku)
    · intro x hx
      have hnx := (Finset.mem_filter.mp hx).2
      have h1 : fromCubeOf color z (toCubeOf color z x) = x := by rw [← hnx, fromCubeOf_toCubeOf color x]
      have h2 : fromCubeOf color z (insert j (toCubeOf color z x)) = x ∪ compOf color j := by
        dsimp only [fromCubeOf]
        rw [Finset.biUnion_insert]
        have : z ∪ (compOf color j ∪ (toCubeOf color z x).biUnion (compOf color)) =
            (z ∪ (toCubeOf color z x).biUnion (compOf color)) ∪ compOf color j := by
          ext i; simp only [Finset.mem_union]; tauto
        rw [this]
        exact congrArg (· ∪ compOf color j) h1
      rw [h1, h2]
  · intro z hz hnot
    have hznocc : z ∉ occ := fun hocc => hnot (Finset.mem_filter.mpr ⟨hocc, (Finset.mem_filter.mp hz).2.2⟩)
    have hMz : M z = 0 := by
      by_contra hne; exact hznocc (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Nat.pos_of_ne_zero hne⟩)
    have hcz : canonMassOf color w z = 0 := by rw [hwM, hMz]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hwx : w x = 0 := by
      have hmem : x ∈ Finset.univ.filter (fun y : Finset (Fin n) => normOf color y = z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
      have hle : w x ≤ canonMassOf color w z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    simp [hwx]

private noncomputable def rawOf {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Finset (Fin n) → Bool) := by
  classical
  exact {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => decide (i ∈ x)) ∪
    E.image (fun e x => decide (e.1 ∈ x) == decide (e.2 ∈ x)) ∪
    E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))

private noncomputable def needOf {n : ℕ} (E : Finset (Fin n × Fin n)) : Finset (Finset (Fin n) → Bool) := by
  classical
  exact Finset.univ.image (fun i x => !decide (i ∈ x)) ∪
    E.image (fun e x => !decide (e.1 ∈ x) && !decide (e.2 ∈ x)) ∪
    E.image (fun e x => decide (e.1 ∈ x) && !decide (e.2 ∈ x)) ∪
    E.image (fun e x => !decide (e.1 ∈ x) && decide (e.2 ∈ x))

private def deltaOf {n c : ℕ} (color : Fin n → Fin c) (f : Finset (Fin n) → Bool) (j : Fin c) : ℤ :=
  ((f (compOf color j)).toNat : ℤ) - ((f ∅).toNat : ℤ)

private def comparableOf {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (f g : Finset (Fin n) → Bool) : Prop :=
  f ∈ needOf E ∧ (g ∈ rawOf E ∨ (g ∈ needOf E ∧ f ≠ g)) ∧ deltaOf color f = deltaOf color g

private def distOf {n : ℕ} (M : Finset (Fin n) → ℕ) (f g : Finset (Fin n) → Bool) : ℕ :=
  (Finset.univ.filter (fun z : Finset (Fin n) => f z ≠ g z)).sum M

private theorem delta_step_of {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {f : Finset (Fin n) → Bool} (hf : f ∈ rawOf E ∨ f ∈ needOf E)
    (j : Fin c) {x : Finset (Fin n)} (hdisj : Disjoint x (compOf color j)) :
    ((f (x ∪ compOf color j)).toNat : ℤ) - ((f x).toNat : ℤ) = deltaOf color f j := by
  classical
  have hbit_disj : ∀ i : Fin n, i ∈ compOf color j → i ∉ x := fun i hi hx =>
    Finset.disjoint_left.mp hdisj hx hi
  have hbit_union : ∀ i : Fin n, decide (i ∈ x ∪ compOf color j) =
      if color i = j then true else decide (i ∈ x) := by
    intro i
    by_cases hc : color i = j
    · rw [ite_eq_left hc]
      have : i ∈ compOf color j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩
      simp [Finset.mem_union_right x this]
    · rw [ite_eq_right hc]
      have hnic : i ∉ compOf color j := fun h => hc (Finset.mem_filter.mp h).2
      by_cases hix : i ∈ x
      · simp [Finset.mem_union_left _ hix, hix]
      · simp [Finset.mem_union, hix, hnic]
  have hbit_comp : ∀ i : Fin n, decide (i ∈ compOf color j) = decide (color i = j) := by
    intro i
    by_cases hc : color i = j
    · simp [compOf, hc]
    · simp [compOf, hc]
  dsimp only [deltaOf]
  rcases hf with hf | hf
  · simp only [rawOf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hf
    rcases hf with (((rfl | rfl) | ⟨i, _, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · simp
    · simp
    · dsimp only; rw [hbit_union, hbit_comp]
      by_cases hc : color i = j
      · have hni : i ∉ x := hbit_disj i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
        simp [hc, hni]
      · simp [hc]
    · have hec := edge_same_color E color hpart he
      dsimp only; rw [hbit_union, hbit_union, hbit_comp, hbit_comp]
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := hec.symm.trans hc
        have hni1 : e.1 ∉ x := hbit_disj e.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hni2 : e.2 ∉ x := hbit_disj e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        simp [hc, hc2, hni1, hni2]
      · have hc2 : color e.2 ≠ j := fun h => hc (hec.trans h)
        simp [hc, hc2]
    · have hec := edge_same_color E color hpart he
      dsimp only; rw [hbit_union, hbit_union, hbit_comp, hbit_comp]
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := hec.symm.trans hc
        have hni1 : e.1 ∉ x := hbit_disj e.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hni2 : e.2 ∉ x := hbit_disj e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        simp [hc, hc2, hni1, hni2]
      · have hc2 : color e.2 ≠ j := fun h => hc (hec.trans h)
        simp [hc, hc2]
  · simp only [needOf, Finset.mem_union, Finset.mem_image] at hf
    rcases hf with ((⟨i, _, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · dsimp only; rw [hbit_union, hbit_comp]
      by_cases hc : color i = j
      · have hni : i ∉ x := hbit_disj i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
        simp [hc, hni]
      · simp [hc]
    · have hec := edge_same_color E color hpart he
      dsimp only; rw [hbit_union, hbit_union, hbit_comp, hbit_comp]
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := hec.symm.trans hc
        have hni1 : e.1 ∉ x := hbit_disj e.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hni2 : e.2 ∉ x := hbit_disj e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        simp [hc, hc2, hni1, hni2]
      · have hc2 : color e.2 ≠ j := fun h => hc (hec.trans h)
        simp [hc, hc2]
    · have hec := edge_same_color E color hpart he
      dsimp only; rw [hbit_union, hbit_union, hbit_comp, hbit_comp]
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := hec.symm.trans hc
        have hni1 : e.1 ∉ x := hbit_disj e.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hni2 : e.2 ∉ x := hbit_disj e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        simp [hc, hc2, hni1, hni2]
      · have hc2 : color e.2 ≠ j := fun h => hc (hec.trans h)
        simp [hc, hc2]
    · have hec := edge_same_color E color hpart he
      dsimp only; rw [hbit_union, hbit_union, hbit_comp, hbit_comp]
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := hec.symm.trans hc
        have hni1 : e.1 ∉ x := hbit_disj e.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hni2 : e.2 ∉ x := hbit_disj e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        simp [hc, hc2, hni1, hni2]
      · have hc2 : color e.2 ≠ j := fun h => hc (hec.trans h)
        simp [hc, hc2]

private theorem same_delta_dist {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (M w : Finset (Fin n) → ℕ) (hwM : canonMassOf color w = M)
    {f g : Finset (Fin n) → Bool} (hf : f ∈ rawOf E ∨ f ∈ needOf E) (hg : g ∈ rawOf E ∨ g ∈ needOf E)
    (hdeq : deltaOf color f = deltaOf color g) :
    (Finset.univ.filter (fun u : Finset (Fin n) => f u ≠ g u)).sum w = distOf M f g := by
  have hinv : ∀ x : Finset (Fin n), (f x ≠ g x) ↔ (f (normOf color x) ≠ g (normOf color x)) := by
    intro x
    have hstep : ∀ (z : Finset (Fin n)) (u : Finset (Fin c)), u ⊆ axesOf color z →
        ((f (fromCubeOf color z u) ≠ g (fromCubeOf color z u)) ↔ (f z ≠ g z)) := by
      intro z u
      induction u using Finset.induction_on with
      | empty => intro _; simp [fromCubeOf]
      | @insert j s hjs ih =>
        intro hins
        have hsA : s ⊆ axesOf color z := Finset.Subset.trans (Finset.subset_insert j s) hins
        have hjA : j ∈ axesOf color z := hins (Finset.mem_insert_self j s)
        have hdisj : Disjoint (fromCubeOf color z s) (compOf color j) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          rcases Finset.mem_union.mp h1 with h1z | h1s
          · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hjA).2 h1z h2
          · obtain ⟨k, hks, hik⟩ := Finset.mem_biUnion.mp h1s
            have hkj : k = j := (Finset.mem_filter.mp hik).2.symm.trans (Finset.mem_filter.mp h2).2
            exact hjs (hkj ▸ hks)
        have hfrom_ins : fromCubeOf color z (insert j s) = fromCubeOf color z s ∪ compOf color j := by
          dsimp only [fromCubeOf]
          rw [Finset.biUnion_insert]
          ext i; simp only [Finset.mem_union]; tauto
        have hdf := delta_step_of E color hpart hf j hdisj
        have hdg := delta_step_of E color hpart hg j hdisj
        have hdj : deltaOf color f j = deltaOf color g j := congrFun hdeq j
        have hiff : (f (fromCubeOf color z s ∪ compOf color j) ≠ g (fromCubeOf color z s ∪ compOf color j)) ↔
            (f (fromCubeOf color z s) ≠ g (fromCubeOf color z s)) := by
          cases h1 : f (fromCubeOf color z s) <;> cases h2 : g (fromCubeOf color z s) <;>
            cases h3 : f (fromCubeOf color z s ∪ compOf color j) <;>
            cases h4 : g (fromCubeOf color z s ∪ compOf color j) <;>
            simp_all <;> omega
        rw [hfrom_ins, hiff, ih hsA]
    have h1 := hstep (normOf color x) (toCubeOf color (normOf color x) x) (Finset.filter_subset _ _)
    rwa [fromCubeOf_toCubeOf color x] at h1
  dsimp only [distOf]
  rw [← hwM]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun u : Finset (Fin n) => f u ≠ g u),
      normOf color x ∈ Finset.univ.filter (fun z : Finset (Fin n) => f z ≠ g z) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv x).mp (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨(hinv x).mpr (h.symm ▸ (Finset.mem_filter.mp hz).2), h⟩⟩

private theorem diff_delta_ge_overlap {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsurj : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (w : Finset (Fin n) → ℕ)
    {f g : Finset (Fin n) → Bool} (hf : f ∈ rawOf E ∨ f ∈ needOf E) (hg : g ∈ rawOf E ∨ g ∈ needOf E)
    (hne : deltaOf color f ≠ deltaOf color g) :
    ∃ j : Fin c, overlapOf color w j ≤ (Finset.univ.filter (fun u : Finset (Fin n) => f u ≠ g u)).sum w := by
  have hex : ∃ j : Fin c, deltaOf color f j ≠ deltaOf color g j := by
    by_contra hall; apply hne; funext j; by_contra hj; exact hall ⟨j, hj⟩
  obtain ⟨j, hjne⟩ := hex
  refine ⟨j, ?_⟩
  dsimp only [overlapOf]
  let S0 := (lowOf color j).filter (fun x => f x ≠ g x)
  let S1 := ((lowOf color j).filter (fun x => f x = g x)).image (fun x => x ∪ compOf color j)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    obtain ⟨h0low, _⟩ := Finset.mem_filter.mp h0
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, hi⟩ := compOf_nonempty color hsurj j
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp h0low).2 (Finset.mem_union_right x hi) hi
  have hsub01 : S0 ∪ S1 ⊆ Finset.univ.filter (fun u : Finset (Fin n) => f u ≠ g u) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h0 | h1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp h0).2⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hxlow, hxeq⟩ := Finset.mem_filter.mp hx
      have hdf := delta_step_of E color hpart hf j (Finset.mem_filter.mp hxlow).2
      have hdg := delta_step_of E color hpart hg j (Finset.mem_filter.mp hxlow).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun huneq => hjne ?_⟩
      rw [← hdf, ← hdg, hxeq, huneq]
  have hsum_le := Finset.sum_le_sum_of_subset (f := w) hsub01
  rw [Finset.sum_union hdisj01] at hsum_le
  have hinj1 : Set.InjOn (fun x => x ∪ compOf color j) ↑((lowOf color j).filter (fun x => f x = g x)) := by
    intro x1 hx1 x2 hx2 heq
    have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
    have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    ext i
    by_cases hic : i ∈ compOf color j
    · exact ⟨fun h => absurd h (Finset.disjoint_right.mp hd1 hic),
        fun h => absurd h (Finset.disjoint_right.mp hd2 hic)⟩
    · dsimp only at heq
      have hmem : i ∈ x1 ∪ compOf color j ↔ i ∈ x2 ∪ compOf color j := by rw [heq]
      simp only [Finset.mem_union, hic, or_false] at hmem
      exact hmem
  rw [Finset.sum_image hinj1] at hsum_le
  have hpart_low : (lowOf color j).sum (fun x => min (w x) (w (x ∪ compOf color j))) =
      S0.sum (fun x => min (w x) (w (x ∪ compOf color j))) +
      ((lowOf color j).filter (fun x => f x = g x)).sum (fun x => min (w x) (w (x ∪ compOf color j))) := by
    have hdisj : Disjoint S0 ((lowOf color j).filter (fun x => f x = g x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : S0 ∪ (lowOf color j).filter (fun x => f x = g x) = lowOf color j := by
      ext x; simp only [S0, Finset.mem_union, Finset.mem_filter]
      by_cases h : f x = g x <;> tauto
    rw [← Finset.sum_union hdisj, hun]
  rw [hpart_low]
  have hle0 : S0.sum (fun x => min (w x) (w (x ∪ compOf color j))) ≤ S0.sum w :=
    Finset.sum_le_sum fun x _ => Nat.min_le_left _ _
  have hle1 : ((lowOf color j).filter (fun x => f x = g x)).sum (fun x => min (w x) (w (x ∪ compOf color j))) ≤
      ((lowOf color j).filter (fun x => f x = g x)).sum (fun x => w (x ∪ compOf color j)) :=
    Finset.sum_le_sum fun x _ => Nat.min_le_right _ _
  exact le_trans (Nat.add_le_add hle0 hle1) hsum_le

private theorem valid_iff_of {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsorted : ∀ e ∈ E, e.1 < e.2) (hsurj : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (M : Finset (Fin n) → ℕ) (D : ℕ) (w : Finset (Fin n) → ℕ) (hwM : canonMassOf color w = M) :
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      ∀ (S : Finset (Fin n)) (p : ℕ),
        let L := (rawOf E ∪ by classical exact S.image (fun i x => !decide (i ∈ x))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ needOf E, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    ((∀ f g, comparableOf E color f g → D ≤ distOf M f g) ∧ ∀ j : Fin c, D ≤ overlapOf color w j) := by
  classical
  cases D with
  | zero =>
    simp
  | succ d =>
    let W := Finset (Fin n)
    let A : Finset W := Finset.univ.filter (fun x => 0 < w x)
    have hposA : ∀ u ∈ A, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
    have hcrit := PEqualNP.GraphSampleDistance.criterion n c E color hsurj hsorted hpart A w d hposA
    dsimp only at hcrit
    let F := (Fin n → Bool) → Bool
    let val : F → W → Bool := fun f u => f (fun i => decide (i ∈ u))
    let rawF : Finset F := {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
      E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))
    let tgtF : Finset F := Finset.univ.image (fun i x => !(x i)) ∪
      E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
      E.image (fun e x => !(x e.1) && x e.2)
    have hval_inj : Function.Injective val := by
      intro f1 f2 h
      funext x
      have hx := congrFun h (Finset.univ.filter (fun i => x i = true))
      dsimp only [val] at hx
      have heq : (fun i => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
        funext i; simp
      rwa [heq] at hx
    have hraw_im : rawF.image val = rawOf E := by
      ext g
      have hxor : ∀ e : Fin n × Fin n, val (fun x => xor (x e.1) (x e.2)) =
          fun u : W => !(decide (e.1 ∈ u) == decide (e.2 ∈ u)) := by
        intro e; funext u; dsimp only [val]
        by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [h1, h2]
      simp only [rawF, rawOf, Finset.image_union, Finset.image_insert, Finset.image_singleton,
        Finset.image_image, Function.comp_def, hxor]
      rfl
    have hneed_im : tgtF.image val = needOf E := by
      ext g
      simp only [tgtF, needOf, Finset.image_union, Finset.image_image, Function.comp_def]
      rfl
    have hbank_eq : ∀ S : W,
        (({fun _ : W => false, fun _ : W => true} : Finset (W → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪
          E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
          S.image (fun i u => decide (i ∉ u))) =
        (rawOf E ∪ S.image (fun i u => !decide (i ∈ u))) := by
      intro S
      have h1 : ∀ e : Fin n × Fin n, (fun u : W => decide (e.1 ∈ u ↔ e.2 ∈ u)) =
          (fun u : W => decide (e.1 ∈ u) == decide (e.2 ∈ u)) := by
        intro e; funext u; by_cases a : e.1 ∈ u <;> by_cases b : e.2 ∈ u <;> simp [a, b]
      have h2 : ∀ e : Fin n × Fin n, (fun u : W => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) =
          (fun u : W => !(decide (e.1 ∈ u) == decide (e.2 ∈ u))) := by
        intro e; funext u; rw [← congrFun (h1 e) u]
      have h3 : ∀ i : Fin n, (fun u : W => decide (i ∉ u)) = (fun u : W => !decide (i ∈ u)) := by
        intro i; funext u; by_cases a : i ∈ u <;> simp [a]
      have hdec : ∀ (i : Fin n) (u : W),
          @decide (i ∈ u) (Classical.propDecidable (i ∈ u)) = decide (i ∈ u) := by
        intro i u; by_cases a : i ∈ u <;> simp [a]
      have hdec_fn : (fun (i : Fin n) (u : W) => @decide (i ∈ u) (Classical.propDecidable (i ∈ u))) =
          (fun (i : Fin n) (u : W) => decide (i ∈ u)) := by funext i u; exact hdec i u
      have hneg_fn : (fun (i : Fin n) (u : W) => !@decide (i ∈ u) (Classical.propDecidable (i ∈ u))) =
          (fun (i : Fin n) (u : W) => !decide (i ∈ u)) := by funext i u; rw [hdec]
      have hsame_fn : (fun (e : Fin n × Fin n) (u : W) =>
          @decide (e.1 ∈ u) (Classical.propDecidable (e.1 ∈ u)) ==
          @decide (e.2 ∈ u) (Classical.propDecidable (e.2 ∈ u))) =
          (fun (e : Fin n × Fin n) (u : W) => decide (e.1 ∈ u) == decide (e.2 ∈ u)) := by
        funext e u; rw [hdec, hdec]
      have hnsame_fn : (fun (e : Fin n × Fin n) (u : W) =>
          !(@decide (e.1 ∈ u) (Classical.propDecidable (e.1 ∈ u)) ==
          @decide (e.2 ∈ u) (Classical.propDecidable (e.2 ∈ u)))) =
          (fun (e : Fin n × Fin n) (u : W) => !(decide (e.1 ∈ u) == decide (e.2 ∈ u))) := by
        funext e u; rw [hdec, hdec]
      ext g
      simp only [rawOf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        h1, h2, h3, hdec_fn, hneg_fn, hsame_fn, hnsame_fn]
      rfl
    have hcrit_lhs : (∀ lost : W → ℕ, (∑ x, lost x) < d + 1 →
        ∀ (S : W) (p : ℕ),
          let L := (rawOf E ∪ S.image (fun i u => !decide (i ∈ u))).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ needOf E, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
        (∀ j, d < (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
            (fun u => min (w u) (w (u ∪ compOf color j)))) ∧
        (∀ f ∈ tgtF, ∀ g ∈ tgtF, f ≠ g → d < (A.filter (fun u => val f u ≠ val g u)).sum w) ∧
        (∀ f ∈ tgtF, ∀ g ∈ rawF, d < (A.filter (fun u => val f u ≠ val g u)).sum w) := by
      have hcomp_eq : ∀ j : Fin c, (Finset.univ.filter (fun i : Fin n => color i = j)) = compOf color j := by
        intro j; ext i; simp [compOf]
      simp_rw [hcomp_eq] at hcrit
      rw [← hcrit]
      have hfilt_eq : ∀ lost : W → ℕ,
          A.filter (fun u => lost u < w u) = Finset.univ.filter (fun u => lost u < w u) := by
        intro lost; ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
      constructor
      · intro h lost hbudget S p
        let lost' : W → ℕ := fun u => if u ∈ A then lost u else 0
        have hsum' : ∑ x : W, lost' x < d + 1 := by
          have : ∑ x : W, lost' x = A.sum lost := by
            rw [← Finset.sum_filter]
            have : Finset.univ.filter (fun x => x ∈ A) = A := by ext x; simp
            rw [this]
          omega
        have hrem : Finset.univ.filter (fun x => lost' x < w x) = A.filter (fun u => lost u < w u) := by
          ext u; simp only [A, lost', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu : 0 < w u <;> simp [hu]
        have hS := h lost' hsum' S p
        rw [hrem, ← hbank_eq S, ← hneed_im] at hS
        exact hS
      · intro h lost hbudget S p
        have hsumA : A.sum lost ≤ d := by
          have hle : A.sum lost ≤ ∑ x : W, lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
          omega
        have hS := h lost hsumA S p
        rw [hfilt_eq lost, hbank_eq S, hneed_im] at hS
        exact hS
    have hov_A : ∀ j : Fin c,
        (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
          (fun u => min (w u) (w (u ∪ compOf color j))) = overlapOf color w j := by
      intro j
      dsimp only [overlapOf, lowOf]
      have hsub : A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A) ⊆
          Finset.univ.filter (fun u : W => Disjoint u (compOf color j)) :=
        fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      refine Finset.sum_subset hsub fun u hu hnot => ?_
      have hdisj := (Finset.mem_filter.mp hu).2
      by_cases h1 : 0 < w u
      · have h2 : ¬ 0 < w (u ∪ compOf color j) := fun h2 => hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩, hdisj,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
        have hw2 : w (u ∪ compOf color j) = 0 := by omega
        simp [hw2]
      · have hw1 : w u = 0 := by omega
        simp [hw1]
    have hgap_A : ∀ f g : W → Bool,
        (A.filter (fun u => f u ≠ g u)).sum w = (Finset.univ.filter (fun u : W => f u ≠ g u)).sum w := by
      intro f g
      have hsub : A.filter (fun u => f u ≠ g u) ⊆ Finset.univ.filter (fun u : W => f u ≠ g u) :=
        fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
      refine Finset.sum_subset hsub fun u hu hnot => ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.pos_of_ne_zero hne⟩,
        (Finset.mem_filter.mp hu).2⟩)
    have hcrit_bridge : (∀ lost : W → ℕ, (∑ x, lost x) < d + 1 →
        ∀ (S : W) (p : ℕ),
          let L := (rawOf E ∪ by classical exact S.image (fun i x => !decide (i ∈ x))).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ needOf E, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
        (∀ j, d < (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
            (fun u => min (w u) (w (u ∪ compOf color j)))) ∧
        (∀ f ∈ tgtF, ∀ g ∈ tgtF, f ≠ g → d < (A.filter (fun u => val f u ≠ val g u)).sum w) ∧
        (∀ f ∈ tgtF, ∀ g ∈ rawF, d < (A.filter (fun u => val f u ≠ val g u)).sum w) := by
      convert hcrit_lhs using 1
    rw [hcrit_bridge]
    constructor
    · rintro ⟨hov, hdiff, hcross⟩
      refine ⟨?_, fun j => by have := hov j; rw [hov_A j] at this; omega⟩
      intro f g ⟨hf, hg, hdeq⟩
      obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp (hneed_im.symm ▸ hf)
      rcases hg with hgr | ⟨hgn, hne⟩
      · obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp (hraw_im.symm ▸ hgr)
        have h := hcross f0 hf0 g0 hg0
        rw [hgap_A, same_delta_dist E color hpart M w hwM (Or.inr hf) (Or.inl hgr) hdeq] at h
        omega
      · obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp (hneed_im.symm ▸ hgn)
        have hne0 : f0 ≠ g0 := fun h => hne (congrArg val h)
        have h := hdiff f0 hf0 g0 hg0 hne0
        rw [hgap_A, same_delta_dist E color hpart M w hwM (Or.inr hf) (Or.inr hgn) hdeq] at h
        omega
    · rintro ⟨hcomp, hov⟩
      refine ⟨fun j => by rw [hov_A j]; have := hov j; omega, ?_, ?_⟩
      · intro f0 hf0 g0 hg0 hne0
        have hf : val f0 ∈ needOf E := hneed_im ▸ Finset.mem_image_of_mem val hf0
        have hg : val g0 ∈ needOf E := hneed_im ▸ Finset.mem_image_of_mem val hg0
        have hne : val f0 ≠ val g0 := fun h => hne0 (hval_inj h)
        rw [hgap_A]
        by_cases hdeq : deltaOf color (val f0) = deltaOf color (val g0)
        · rw [same_delta_dist E color hpart M w hwM (Or.inr hf) (Or.inr hg) hdeq]
          have := hcomp (val f0) (val g0) ⟨hf, Or.inr ⟨hg, hne⟩, hdeq⟩
          omega
        · obtain ⟨j, hj⟩ := diff_delta_ge_overlap E color hsurj hpart w (Or.inr hf) (Or.inr hg) hdeq
          have hfeq : (Finset.univ.filter (fun u : W => val f0 u ≠ val g0 u)).sum w =
              (@Finset.filter W (fun u => val f0 u ≠ val g0 u) (fun u => Classical.propDecidable _) Finset.univ).sum w :=
            Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
          rw [hfeq] at hj
          have := hov j
          omega
      · intro f0 hf0 g0 hg0
        have hf : val f0 ∈ needOf E := hneed_im ▸ Finset.mem_image_of_mem val hf0
        have hg : val g0 ∈ rawOf E := hraw_im ▸ Finset.mem_image_of_mem val hg0
        rw [hgap_A]
        by_cases hdeq : deltaOf color (val f0) = deltaOf color (val g0)
        · rw [same_delta_dist E color hpart M w hwM (Or.inr hf) (Or.inl hg) hdeq]
          have := hcomp (val f0) (val g0) ⟨hf, Or.inl hg, hdeq⟩
          omega
        · obtain ⟨j, hj⟩ := diff_delta_ge_overlap E color hsurj hpart w (Or.inr hf) (Or.inl hg) hdeq
          have hfeq : (Finset.univ.filter (fun u : W => val f0 u ≠ val g0 u)).sum w =
              (@Finset.filter W (fun u => val f0 u ≠ val g0 u) (fun u => Classical.propDecidable _) Finset.univ).sum w :=
            Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
          rw [hfeq] at hj
          have := hov j
          omega

private theorem count_optimal_of {n c : ℕ} (color : Fin n → Fin c)
    (hsurj : Function.Surjective color)
    (M : Finset (Fin n) → ℕ)
    (hMnorm : ∀ z, normOf color z ≠ z → M z = 0)
    (hr3 : ∀ z, 0 < M z →
      let N := 2 ^ (axesOf color z).card
      min (M z % N) (N - M z % N) ≤ 3)
    (D : ℕ) (compCond : Prop) (validP : (Finset (Fin n) → ℕ) → Prop)
    (hvalid : ∀ w, canonMassOf color w = M → (validP w ↔ compCond ∧ ∀ j : Fin c, D ≤ overlapOf color w j)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let occ := Finset.univ.filter (fun z : W => 0 < M z)
    let cubeSize := fun z : W => 2 ^ (axesOf color z).card
    let remSize := fun z : W => M z % cubeSize z
    let r := fun z : W => min (remSize z) (cubeSize z - remSize z)
    let base := fun j : Fin c => (occ.filter (fun z => j ∈ axesOf color z)).sum (fun z => (M z - r z) / 2)
    let mass := ∑ z : W, M z
    let optimal := fun v : W → Fin (mass + 1) =>
      let w := fun x : W => (v x).val
      canonMassOf color w = M ∧ validP w ∧
        ∀ u : W → ℕ, canonMassOf color u = M → validP u → collisionsOf w ≤ collisionsOf u
    let allowed := Finset.univ.filter (fun a : W → Finset (Fin c) =>
      (∀ z, a z ⊆ axesOf color z ∧ (a z).card ≤ r z - 1) ∧
      ∀ j : Fin c, D ≤ base j + (occ.filter (fun z => j ∈ a z)).card)
    (Finset.univ.filter optimal).card =
      if compCond then
        allowed.sum (fun a => occ.prod (fun z => waysCube (axesOf color z).card (r z) (a z).card))
      else 0 := by
  classical
  dsimp only
  let W := Finset (Fin n)
  let occ : Finset W := Finset.univ.filter (fun z : W => 0 < M z)
  let r : W → ℕ := fun z => min (M z % 2 ^ (axesOf color z).card) (2 ^ (axesOf color z).card - M z % 2 ^ (axesOf color z).card)
  let base : Fin c → ℕ := fun j => (occ.filter (fun z => j ∈ axesOf color z)).sum (fun z => (M z - r z) / 2)
  let mass : ℕ := ∑ z : W, M z
  by_cases hcompCond : compCond
  · rw [ite_eq_left hcompCond]
    let fiberFlat (w : W → ℕ) : Prop :=
      ∀ z : W, normOf color z = z → isFlat (axesOf color z) (fun u => w (fromCubeOf color z u))
    have hopt_iff : ∀ v : W → Fin (mass + 1),
        (canonMassOf color (fun x => (v x).val) = M ∧ validP (fun x => (v x).val) ∧
          ∀ u : W → ℕ, canonMassOf color u = M → validP u →
            collisionsOf (fun x => (v x).val) ≤ collisionsOf u) ↔
        (canonMassOf color (fun x => (v x).val) = M ∧ fiberFlat (fun x => (v x).val) ∧
          ∀ j : Fin c, D ≤ overlapOf color (fun x => (v x).val) j) := by
      intro v
      set w := fun x : W => (v x).val
      constructor
      · rintro ⟨hwM, hwval, hwmin⟩
        have hwov := ((hvalid w hwM).mp hwval).2
        refine ⟨hwM, ?_, hwov⟩
        by_contra hnotfl
        have hfl_ex : ∀ z : W, ∃ f' : Finset (Fin c) → ℕ,
            (∀ u ∉ (axesOf color z).powerset, f' u = 0) ∧
            isFlat (axesOf color z) f' ∧
            cubeSum (axesOf color z) f' = cubeSum (axesOf color z) (fun u => w (fromCubeOf color z u)) ∧
            cubeColl (axesOf color z) f' ≤ cubeColl (axesOf color z) (fun u => w (fromCubeOf color z u)) ∧
            (¬ isFlat (axesOf color z) (fun u => w (fromCubeOf color z u)) →
              cubeColl (axesOf color z) f' < cubeColl (axesOf color z) (fun u => w (fromCubeOf color z u))) ∧
            ∀ j ∈ axesOf color z, cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j ≤
              cubeOverlap (axesOf color z) f' j :=
          fun z => cube_flatten (axesOf color z) (fun u => w (fromCubeOf color z u))
        choose fl _ hfl_flat hfl_sum hfl_coll hfl_strict hfl_ov using hfl_ex
        let w' : W → ℕ := fun x => fl (normOf color x) (toCubeOf color (normOf color x) x)
        have hw'_from : ∀ z : W, normOf color z = z → ∀ u ∈ (axesOf color z).powerset,
            w' (fromCubeOf color z u) = fl z u := by
          intro z hz u hu
          have huA := Finset.mem_powerset.mp hu
          dsimp only [w']
          rw [fromCubeOf_norm color hsurj hz huA, toCubeOf_fromCubeOf color hsurj hz huA]
        have hw'M : canonMassOf color w' = M := by
          funext z
          by_cases hz : normOf color z = z
          · rw [canonMassOf_eq_cubeSum color hsurj w' hz, ← hwM, canonMassOf_eq_cubeSum color hsurj w hz]
            have : cubeSum (axesOf color z) (fun u => w' (fromCubeOf color z u)) = cubeSum (axesOf color z) (fl z) :=
              Finset.sum_congr rfl fun u hu => hw'_from z hz u hu
            rw [this, hfl_sum z]
          · rw [hMnorm z hz]
            exact Finset.sum_eq_zero fun x hx => absurd ((Finset.mem_filter.mp hx).2 ▸ normOf_idem color x) hz
        have hw'ov : ∀ j : Fin c, D ≤ overlapOf color w' j := by
          intro j
          rw [overlapOf_decomp color hsurj M hMnorm w' hw'M j]
          have h1 := hwov j
          rw [overlapOf_decomp color hsurj M hMnorm w hwM j] at h1
          refine le_trans h1 (Finset.sum_le_sum fun z hz => ?_)
          obtain ⟨hzocc, hjz⟩ := Finset.mem_filter.mp hz
          have hzfix : normOf color z = z := by
            by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
          have heq : cubeOverlap (axesOf color z) (fun u => w' (fromCubeOf color z u)) j =
              cubeOverlap (axesOf color z) (fl z) j := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huP := (Finset.mem_filter.mp hu).1
            have hjuP : insert j u ∈ (axesOf color z).powerset := Finset.mem_powerset.mpr
              (Finset.insert_subset hjz (Finset.mem_powerset.mp huP))
            dsimp only
            rw [hw'_from z hzfix u huP, hw'_from z hzfix (insert j u) hjuP]
          rw [heq]
          exact hfl_ov z j hjz
        have hlt_coll : collisionsOf w' < collisionsOf w := by
          rw [collisionsOf_decomp color hsurj w', collisionsOf_decomp color hsurj w]
          have hex : ∃ z ∈ Finset.univ.filter (fun z : W => normOf color z = z),
              ¬ isFlat (axesOf color z) (fun u => w (fromCubeOf color z u)) := by
            by_contra hall; apply hnotfl; intro z hz; by_contra hnf
            exact hall ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, hnf⟩
          obtain ⟨z0, hz0mem, hz0nf⟩ := hex
          refine Finset.sum_lt_sum ?_ ⟨z0, hz0mem, ?_⟩
          · intro z hz
            have hzfix := (Finset.mem_filter.mp hz).2
            have heq : cubeColl (axesOf color z) (fun u => w' (fromCubeOf color z u)) = cubeColl (axesOf color z) (fl z) :=
              Finset.sum_congr rfl fun u hu => by dsimp only; rw [hw'_from z hzfix u hu]
            rw [heq]; exact hfl_coll z
          · have hz0fix := (Finset.mem_filter.mp hz0mem).2
            have heq : cubeColl (axesOf color z0) (fun u => w' (fromCubeOf color z0 u)) = cubeColl (axesOf color z0) (fl z0) :=
              Finset.sum_congr rfl fun u hu => by dsimp only; rw [hw'_from z0 hz0fix u hu]
            rw [heq]; exact hfl_strict z0 hz0nf
        have hle := hwmin w' hw'M ((hvalid w' hw'M).mpr ⟨hcompCond, hw'ov⟩)
        omega
      · rintro ⟨hwM, hwfl, hwov⟩
        refine ⟨hwM, (hvalid w hwM).mpr ⟨hcompCond, hwov⟩, fun u huM _ => ?_⟩
        rw [collisionsOf_decomp color hsurj w, collisionsOf_decomp color hsurj u]
        refine Finset.sum_le_sum fun z hz => ?_
        have hzfix := (Finset.mem_filter.mp hz).2
        obtain ⟨f', _, hf'fl, hf'sum, hf'coll, _, _⟩ := cube_flatten (axesOf color z) (fun t => u (fromCubeOf color z t))
        have hsum_eq : cubeSum (axesOf color z) (fun t => w (fromCubeOf color z t)) = cubeSum (axesOf color z) f' := by
          rw [hf'sum, ← canonMassOf_eq_cubeSum color hsurj w hzfix, ← canonMassOf_eq_cubeSum color hsurj u hzfix, hwM, huM]
        rw [cubeColl_flat (axesOf color z) _ (hwfl z hzfix), hsum_eq, ← cubeColl_flat (axesOf color z) f' hf'fl]
        exact hf'coll
    let optSet := Finset.univ.filter (fun v : W → Fin (mass + 1) =>
      canonMassOf color (fun x => (v x).val) = M ∧ fiberFlat (fun x => (v x).val) ∧
      ∀ j : Fin c, D ≤ overlapOf color (fun x => (v x).val) j)
    refine Eq.trans (congrArg Finset.card (show _ = optSet from by
      ext v; simp only [optSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hopt_iff v)) ?_
    let allowedSet := Finset.univ.filter (fun a : W → Finset (Fin c) =>
      (∀ z, a z ⊆ axesOf color z ∧ (a z).card ≤ r z - 1) ∧
      ∀ j : Fin c, D ≤ base j + (occ.filter (fun z => j ∈ a z)).card)
    have hallow_eq : Finset.univ.filter (fun a : W → Finset (Fin c) =>
        (∀ z, a z ⊆ axesOf color z ∧ (a z).card ≤ r z - 1) ∧
        ∀ j : Fin c, D ≤ base j + (occ.filter (fun z => j ∈ a z)).card) = allowedSet := rfl
    let dirOf : (W → Fin (mass + 1)) → (W → Finset (Fin c)) := fun v z =>
      if z ∈ occ then edgeDirs (axesOf color z) (minorityOfFlat (axesOf color z) (M z) (fun u => (v (fromCubeOf color z u)).val))
      else ∅
    have hv_dir_mem : ∀ v ∈ optSet, dirOf v ∈ allowedSet := by
      intro v hv
      obtain ⟨hwM, hwfl, hwov⟩ := (Finset.mem_filter.mp hv).2
      set w := fun x : W => (v x).val
      have hmin_spec : ∀ z ∈ occ,
          minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0) ∈
            (axesOf color z).powerset.powersetCard (r z) ∧
          flatFromMinority (axesOf color z) (M z)
            (minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0)) =
            (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0) := by
        intro z hzocc
        have hzfix : normOf color z = z := by
          by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
        refine minorityOfFlat_spec (axesOf color z) (M z) _ (fun u hu => by rw [ite_eq_right hu]) ?_ ?_
        · intro u hu t ht; dsimp only; rw [ite_eq_left hu, ite_eq_left ht]; exact hwfl z hzfix u hu t ht
        · rw [← hwM, canonMassOf_eq_cubeSum color hsurj w hzfix]
          exact Finset.sum_congr rfl fun u hu => by simp [hu]
      have hmin_eq : ∀ z : W,
          minorityOfFlat (axesOf color z) (M z) (fun u => w (fromCubeOf color z u)) =
          minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0) := by
        intro z; dsimp only [minorityOfFlat]
        by_cases hle : M z % 2 ^ (axesOf color z).card ≤ 2 ^ (axesOf color z).card - M z % 2 ^ (axesOf color z).card
        · rw [ite_eq_left hle, ite_eq_left hle]
          ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
        · rw [ite_eq_right hle, ite_eq_right hle]
          ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro z; dsimp only [dirOf]
        by_cases hzocc : z ∈ occ
        · rw [ite_eq_left hzocc, hmin_eq z]
          obtain ⟨hSm, _⟩ := hmin_spec z hzocc
          obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSm
          exact ⟨Finset.filter_subset _ _, hScard ▸ edgeDirs_card_le (axesOf color z) hSsub (hScard.trans_le (hr3 z (Finset.mem_filter.mp hzocc).2))⟩
        · rw [ite_eq_right hzocc]; exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
      · intro j
        have h1 := hwov j
        rw [overlapOf_decomp color hsurj M hMnorm w hwM j] at h1
        have hsum_eq : (occ.filter (fun z => j ∈ axesOf color z)).sum
              (fun z => cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j) =
            base j + (occ.filter (fun z => j ∈ dirOf v z)).card := by
          have hterm : ∀ z ∈ occ.filter (fun z => j ∈ axesOf color z),
              cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j =
              (M z - r z) / 2 + if j ∈ dirOf v z then 1 else 0 := by
            intro z hz
            obtain ⟨hzocc, hjz⟩ := Finset.mem_filter.mp hz
            obtain ⟨hSm, hSinv⟩ := hmin_spec z hzocc
            have hco_eq : cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j =
                cubeOverlap (axesOf color z) (flatFromMinority (axesOf color z) (M z)
                  (minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0))) j := by
              rw [hSinv]
              refine Finset.sum_congr rfl fun u hu => ?_
              have huP := (Finset.mem_filter.mp hu).1
              have hjuP : insert j u ∈ (axesOf color z).powerset := Finset.mem_powerset.mpr
                (Finset.insert_subset hjz (Finset.mem_powerset.mp huP))
              dsimp only
              rw [ite_eq_left huP, ite_eq_left hjuP]
            rw [hco_eq, cubeOverlap_flatFromMinority (axesOf color z) (M z) hSm (hr3 z (Finset.mem_filter.mp hzocc).2) hjz]
            congr 1
            by_cases hjdir : j ∈ edgeDirs (axesOf color z)
              (minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then w (fromCubeOf color z u) else 0))
            · have hjdir' : j ∈ dirOf v z := by dsimp only [dirOf]; rwa [ite_eq_left hzocc, hmin_eq z]
              rw [ite_eq_left hjdir, ite_eq_left hjdir']
            · have hjdir' : j ∉ dirOf v z := by dsimp only [dirOf]; rwa [ite_eq_left hzocc, hmin_eq z]
              rw [ite_eq_right hjdir, ite_eq_right hjdir']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.card_filter]
          congr 1; congr 1
          ext z; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hzocc, _⟩, hjdir⟩; exact ⟨hzocc, hjdir⟩
          · rintro ⟨hzocc, hjdir⟩
            refine ⟨⟨hzocc, ?_⟩, hjdir⟩
            dsimp only [dirOf] at hjdir
            rw [ite_eq_left hzocc] at hjdir
            exact (Finset.mem_filter.mp hjdir).1
        have h1' : D ≤ (occ.filter (fun z => j ∈ axesOf color z)).sum
            (fun z => cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j) := by
          convert h1 using 2
        omega
    rw [Finset.card_eq_sum_card_fiberwise hv_dir_mem]
    refine Finset.sum_congr (by
      ext a
      simp only [allowedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr Iff.rfl (forall_congr' fun j => ?_)
      have hb : base j =
          (@Finset.filter W (fun z => j ∈ axesOf color z) (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).sum
            (fun z => (M z - r z) / 2) :=
        Finset.sum_congr (by ext z; simp [occ]) (fun _ _ => rfl)
      have hc : (occ.filter (fun z => j ∈ a z)).card =
          (@Finset.filter W (fun z => j ∈ a z) (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).card :=
        congrArg Finset.card (by ext z; simp [occ])
      rw [hb, hc]) fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨ha_bound, ha_ov_raw⟩ := ha
    have ha_ov : ∀ j : Fin c, D ≤ base j + (occ.filter (fun z => j ∈ a z)).card := by
      intro j
      have h := ha_ov_raw j
      have hb : base j =
          (@Finset.filter W (fun z => j ∈ axesOf color z) (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).sum
            (fun z => (M z - r z) / 2) :=
        Finset.sum_congr (by ext z; simp [occ]) (fun _ _ => rfl)
      have hc : (occ.filter (fun z => j ∈ a z)).card =
          (@Finset.filter W (fun z => j ∈ a z) (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).card :=
        congrArg Finset.card (by ext z; simp [occ])
      rwa [hb, hc]
    let fiberS (z : W) : Finset (Finset (Finset (Fin c))) :=
      ((axesOf color z).powerset.powersetCard (r z)).filter (fun S => edgeDirs (axesOf color z) S = a z)
    have hfiber_card : (optSet.filter (fun v => dirOf v = a)).card = (occ.pi fiberS).card := by
      refine Finset.card_bij
        (fun v _ z _ => minorityOfFlat (axesOf color z) (M z) (fun u => (v (fromCubeOf color z u)).val)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvopt, hvdir⟩ := Finset.mem_filter.mp hv
        obtain ⟨hwM, hwfl, _⟩ := (Finset.mem_filter.mp hvopt).2
        refine Finset.mem_pi.mpr fun z hzocc => ?_
        have hzfix : normOf color z = z := by
          by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
        have hmin_eq : minorityOfFlat (axesOf color z) (M z) (fun u => (v (fromCubeOf color z u)).val) =
            minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then (v (fromCubeOf color z u)).val else 0) := by
          dsimp only [minorityOfFlat]
          by_cases hle : M z % 2 ^ (axesOf color z).card ≤ 2 ^ (axesOf color z).card - M z % 2 ^ (axesOf color z).card
          · rw [ite_eq_left hle, ite_eq_left hle]
            ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
          · rw [ite_eq_right hle, ite_eq_right hle]
            ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
        have hSm := (minorityOfFlat_spec (axesOf color z) (M z)
          (fun u => if u ∈ (axesOf color z).powerset then (v (fromCubeOf color z u)).val else 0)
          (fun u hu => by simp [hu])
          (fun u hu t ht => by dsimp only; rw [ite_eq_left hu, ite_eq_left ht]; exact hwfl z hzfix u hu t ht)
          (by rw [← hwM, canonMassOf_eq_cubeSum color hsurj _ hzfix]; exact Finset.sum_congr rfl fun u hu => by simp [hu])).1
        have hdirz : edgeDirs (axesOf color z) (minorityOfFlat (axesOf color z) (M z) (fun u => (v (fromCubeOf color z u)).val)) = a z := by
          have := congrFun hvdir z
          dsimp only [dirOf] at this
          rwa [ite_eq_left hzocc] at this
        exact Finset.mem_filter.mpr ⟨hmin_eq ▸ hSm, hdirz⟩
      · intro v1 hv1 v2 hv2 heq
        obtain ⟨hwM1, hwfl1, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
        obtain ⟨hwM2, hwfl2, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
        funext x; apply Fin.ext
        set z := normOf color x
        have hzfix : normOf color z = z := normOf_idem color x
        by_cases hzocc : z ∈ occ
        · have heqz : minorityOfFlat (axesOf color z) (M z) (fun u => (v1 (fromCubeOf color z u)).val) =
              minorityOfFlat (axesOf color z) (M z) (fun u => (v2 (fromCubeOf color z u)).val) := congrFun (congrFun heq z) hzocc
          have hinv1 := (minorityOfFlat_spec (axesOf color z) (M z)
            (fun u => if u ∈ (axesOf color z).powerset then (v1 (fromCubeOf color z u)).val else 0)
            (fun u hu => by simp [hu])
            (fun u hu t ht => by dsimp only; rw [ite_eq_left hu, ite_eq_left ht]; exact hwfl1 z hzfix u hu t ht)
            (by rw [← hwM1, canonMassOf_eq_cubeSum color hsurj _ hzfix]; exact Finset.sum_congr rfl fun u hu => by simp [hu])).2
          have hinv2 := (minorityOfFlat_spec (axesOf color z) (M z)
            (fun u => if u ∈ (axesOf color z).powerset then (v2 (fromCubeOf color z u)).val else 0)
            (fun u hu => by simp [hu])
            (fun u hu t ht => by dsimp only; rw [ite_eq_left hu, ite_eq_left ht]; exact hwfl2 z hzfix u hu t ht)
            (by rw [← hwM2, canonMassOf_eq_cubeSum color hsurj _ hzfix]; exact Finset.sum_congr rfl fun u hu => by simp [hu])).2
          have hmeq : ∀ v : W → Fin (mass + 1),
              minorityOfFlat (axesOf color z) (M z) (fun u => (v (fromCubeOf color z u)).val) =
              minorityOfFlat (axesOf color z) (M z) (fun u => if u ∈ (axesOf color z).powerset then (v (fromCubeOf color z u)).val else 0) := by
            intro v; dsimp only [minorityOfFlat]
            by_cases hle : M z % 2 ^ (axesOf color z).card ≤ 2 ^ (axesOf color z).card - M z % 2 ^ (axesOf color z).card
            · rw [ite_eq_left hle, ite_eq_left hle]
              ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
            · rw [ite_eq_right hle, ite_eq_right hle]
              ext u; simp only [Finset.mem_filter]; constructor <;> rintro ⟨huP, h⟩ <;> exact ⟨huP, by simpa [huP] using h⟩
          rw [hmeq v1, hmeq v2] at heqz
          have huP : toCubeOf color z x ∈ (axesOf color z).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          have hf1 := congrFun hinv1 (toCubeOf color z x)
          have hf2 := congrFun hinv2 (toCubeOf color z x)
          rw [heqz] at hf1
          have hvals := hf1.symm.trans hf2
          rw [ite_eq_left huP, ite_eq_left huP] at hvals
          have hft : fromCubeOf color z (toCubeOf color z x) = x := fromCubeOf_toCubeOf color x
          rwa [hft] at hvals
        · have hMz : M z = 0 := by
            by_contra hne; exact hzocc (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Nat.pos_of_ne_zero hne⟩)
          have h1 : (v1 x).val = 0 := by
            have hle : (v1 x).val ≤ canonMassOf color (fun y => (v1 y).val) z :=
              Finset.single_le_sum (f := fun y => (v1 y).val) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
            rw [hwM1, hMz] at hle; omega
          have h2 : (v2 x).val = 0 := by
            have hle : (v2 x).val ≤ canonMassOf color (fun y => (v2 y).val) z :=
              Finset.single_le_sum (f := fun y => (v2 y).val) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
            rw [hwM2, hMz] at hle; omega
          omega
      · intro S hS
        have hSmem := Finset.mem_pi.mp hS
        let w : W → ℕ := fun x =>
          if hx : normOf color x ∈ occ then
            flatFromMinority (axesOf color (normOf color x)) (M (normOf color x)) (S (normOf color x) hx) (toCubeOf color (normOf color x) x)
          else 0
        have hw_from : ∀ z : W, normOf color z = z → ∀ u ∈ (axesOf color z).powerset,
            w (fromCubeOf color z u) = if hz : z ∈ occ then flatFromMinority (axesOf color z) (M z) (S z hz) u else 0 := by
          intro z hz u hu
          have huA := Finset.mem_powerset.mp hu
          dsimp only [w]
          simp only [fromCubeOf_norm color hsurj hz huA, toCubeOf_fromCubeOf color hsurj hz huA]
        have hwM : canonMassOf color w = M := by
          funext z
          by_cases hz : normOf color z = z
          · rw [canonMassOf_eq_cubeSum color hsurj w hz]
            by_cases hzocc : z ∈ occ
            · have : cubeSum (axesOf color z) (fun u => w (fromCubeOf color z u)) =
                  cubeSum (axesOf color z) (flatFromMinority (axesOf color z) (M z) (S z hzocc)) :=
                Finset.sum_congr rfl fun u hu => by rw [hw_from z hz u hu, dite_eq_left hzocc]
              rw [this, (flatFromMinority_spec (axesOf color z) (M z) (Finset.mem_filter.mp (hSmem z hzocc)).1).2.2.1]
            · have hMz : M z = 0 := by
                by_contra hne; exact hzocc (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Nat.pos_of_ne_zero hne⟩)
              rw [hMz]
              exact Finset.sum_eq_zero fun u hu => by rw [hw_from z hz u hu, dite_eq_right hzocc]
          · rw [hMnorm z hz]
            exact Finset.sum_eq_zero fun x hx => absurd ((Finset.mem_filter.mp hx).2 ▸ normOf_idem color x) hz
        have hw_le : ∀ x : W, w x < mass + 1 := by
          intro x
          have h1 : w x ≤ canonMassOf color w (normOf color x) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          have h2 : M (normOf color x) ≤ mass :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (normOf color x))
          rw [hwM] at h1; omega
        let v : W → Fin (mass + 1) := fun x => ⟨w x, hw_le x⟩
        have hv_fl : fiberFlat w := by
          intro z hz
          by_cases hzocc : z ∈ occ
          · intro u hu t ht
            dsimp only
            rw [hw_from z hz u hu, hw_from z hz t ht, dite_eq_left hzocc, dite_eq_left hzocc]
            exact (flatFromMinority_spec (axesOf color z) (M z) (Finset.mem_filter.mp (hSmem z hzocc)).1).2.1 u hu t ht
          · intro u hu t ht
            dsimp only
            rw [hw_from z hz u hu, hw_from z hz t ht, dite_eq_right hzocc, dite_eq_right hzocc]; omega
        have hv_min : ∀ z (hzocc : z ∈ occ),
            minorityOfFlat (axesOf color z) (M z) (fun u => w (fromCubeOf color z u)) = S z hzocc := by
          intro z hzocc
          have hzfix : normOf color z = z := by
            by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
          have hmeq : minorityOfFlat (axesOf color z) (M z) (fun u => w (fromCubeOf color z u)) =
              minorityOfFlat (axesOf color z) (M z) (flatFromMinority (axesOf color z) (M z) (S z hzocc)) := by
            dsimp only [minorityOfFlat]
            by_cases hle : M z % 2 ^ (axesOf color z).card ≤ 2 ^ (axesOf color z).card - M z % 2 ^ (axesOf color z).card
            · rw [ite_eq_left hle, ite_eq_left hle]
              ext u; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨huP, h⟩; exact ⟨huP, by rw [hw_from z hzfix u huP, dite_eq_left hzocc] at h; exact h⟩
              · rintro ⟨huP, h⟩; exact ⟨huP, by rw [hw_from z hzfix u huP, dite_eq_left hzocc]; exact h⟩
            · rw [ite_eq_right hle, ite_eq_right hle]
              ext u; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨huP, h⟩; exact ⟨huP, by rw [hw_from z hzfix u huP, dite_eq_left hzocc] at h; exact h⟩
              · rintro ⟨huP, h⟩; exact ⟨huP, by rw [hw_from z hzfix u huP, dite_eq_left hzocc]; exact h⟩
          rw [hmeq, (flatFromMinority_spec (axesOf color z) (M z) (Finset.mem_filter.mp (hSmem z hzocc)).1).2.2.2]
        have hv_dir : dirOf v = a := by
          funext z; dsimp only [dirOf]
          by_cases hzocc : z ∈ occ
          · rw [ite_eq_left hzocc]
            change edgeDirs (axesOf color z) (minorityOfFlat (axesOf color z) (M z) (fun u => w (fromCubeOf color z u))) = a z
            rw [hv_min z hzocc]
            exact (Finset.mem_filter.mp (hSmem z hzocc)).2
          · rw [ite_eq_right hzocc]
            have hMz : M z = 0 := by
              by_contra hne; exact hzocc (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Nat.pos_of_ne_zero hne⟩)
            have hcard0 := (ha_bound z).2
            rw [hMz] at hcard0
            simp at hcard0
            exact hcard0.symm
        have hv_ov : ∀ j : Fin c, D ≤ overlapOf color w j := by
          intro j
          rw [overlapOf_decomp color hsurj M hMnorm w hwM j]
          have hsum_occ : ((Finset.univ.filter (fun z => 0 < M z)).filter (fun z => j ∈ axesOf color z)).sum
                (fun z => cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j) =
              (occ.filter (fun z => j ∈ axesOf color z)).sum
                (fun z => cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j) :=
            Finset.sum_congr (by ext z; simp [occ]) (fun _ _ => rfl)
          rw [hsum_occ]
          have hterm : ∀ z ∈ occ.filter (fun z => j ∈ axesOf color z),
              cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j =
              (M z - r z) / 2 + if j ∈ a z then 1 else 0 := by
            intro z hz
            obtain ⟨hzocc, hjz⟩ := Finset.mem_filter.mp hz
            have hzfix : normOf color z = z := by
              by_contra hne; have := (Finset.mem_filter.mp hzocc).2; have := hMnorm z hne; omega
            have hco : cubeOverlap (axesOf color z) (fun u => w (fromCubeOf color z u)) j =
                cubeOverlap (axesOf color z) (flatFromMinority (axesOf color z) (M z) (S z hzocc)) j := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have huP := (Finset.mem_filter.mp hu).1
              have hjuP : insert j u ∈ (axesOf color z).powerset := Finset.mem_powerset.mpr
                (Finset.insert_subset hjz (Finset.mem_powerset.mp huP))
              dsimp only
              rw [hw_from z hzfix u huP, hw_from z hzfix (insert j u) hjuP, dite_eq_left hzocc, dite_eq_left hzocc]
            rw [hco, cubeOverlap_flatFromMinority (axesOf color z) (M z)
              (Finset.mem_filter.mp (hSmem z hzocc)).1 (hr3 z (Finset.mem_filter.mp hzocc).2) hjz,
              (Finset.mem_filter.mp (hSmem z hzocc)).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.card_filter]
          have hfilt_a : (occ.filter (fun z => j ∈ axesOf color z)).filter (fun z => j ∈ a z) =
              occ.filter (fun z => j ∈ a z) := by
            ext z; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, (ha_bound z).1 h3⟩, h3⟩⟩
          rw [hfilt_a]
          exact ha_ov j
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwM, hv_fl, hv_ov⟩, hv_dir⟩, ?_⟩
        funext z hzocc
        exact hv_min z hzocc
    rw [hfiber_card, Finset.card_pi]
    refine Finset.prod_congr (by ext z; simp [occ]) fun z hzocc => ?_
    have hzpos : 0 < M z := by simpa [occ] using hzocc
    have hrhalf : 2 * r z ≤ 2 ^ (axesOf color z).card := by dsimp only [r]; omega
    exact card_edgeDirs_eq_waysCube (axesOf color z) (hr3 z hzpos) hrhalf (ha_bound z).1 (ha_bound z).2
  · rw [ite_eq_right hcompCond]
    refine Eq.trans (congrArg Finset.card (by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hwM, hv, _⟩
      exact hcompCond ((hvalid _ hwM).mp hv).1)) Finset.card_empty

end PEqualNP.Outside.L_meta_58939

theorem PEqualNP.Outside.L_meta_58939 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  let axes := fun z : W => Finset.univ.filter (fun j : Fin c => Disjoint z (comp j))
  ∀ M : W → Nat, (∀ z, norm z ≠ z → M z = 0) →
    let occ := Finset.univ.filter (fun z : W => 0 < M z)
    let cubeSize := fun z : W => 2^(axes z).card
    let remSize := fun z : W => M z % cubeSize z
    let r := fun z : W => min (remSize z) (cubeSize z - remSize z)
    (∀ z ∈ occ, r z ≤ 3) →
    let base := fun j : Fin c => (occ.filter (fun z => j ∈ axes z)).sum (fun z => (M z-r z)/2)
    let ways := fun (z : W) (a : Finset (Fin c)) =>
      let N := cubeSize z
      let t := (axes z).card
      let singleEdge := (N/2) * (N-2*t)
      if r z = 0 then 1 else if r z = 1 then N else
      if r z = 2 then
        if a.card = 0 then Nat.choose N 2 - t*(N/2) else N/2
      else if a.card = 2 then N else if a.card = 1 then singleEdge
      else Nat.choose N 3 - t*singleEdge - (Nat.choose t 2)*N
    let mass := ∑ z : W, M z
    let collisions := fun w : W → Nat => ∑ x, Nat.choose (w x) 2
    ∀ D : Nat,
      let optimal := fun v : W → Fin (mass+1) =>
        let w := fun x : W => (v x).val
        canonMass w = M ∧ valid D w ∧
          ∀ u : W → Nat, canonMass u = M → valid D u → collisions w ≤ collisions u
      let allowed := Finset.univ.filter (fun a : W → Finset (Fin c) =>
        (∀ z, a z ⊆ axes z ∧ (a z).card ≤ r z-1) ∧
        ∀ j : Fin c, D ≤ base j + (occ.filter (fun z => j ∈ a z)).card)
      (Finset.univ.filter optimal).card =
        if ∀ f g, comparable f g → D ≤ dist M f g then
          allowed.sum (fun a => occ.prod (fun z => ways z (a z)))
        else 0) := by
  intro n c E color hsorted hsurj hpart
  intro W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap axes
    M hMnorm occ cubeSize remSize r hr3 base ways mass collisions D optimal allowed
  classical
  have hdec_mem : ∀ (i : Fin n) (x : W),
      @decide (i ∈ x) (Classical.propDecidable (i ∈ x)) = @decide (i ∈ x) (Finset.decidableMem i x) := by
    intro i x; by_cases h : i ∈ x <;> simp [h]
  have hcomp_eq : ∀ j : Fin c, comp j = PEqualNP.Outside.L_meta_58939.compOf color j := by
    intro j; ext i; simp [comp, PEqualNP.Outside.L_meta_58939.compOf]
  have hnorm_eq : ∀ x : W, norm x = PEqualNP.Outside.L_meta_58939.normOf color x := by
    intro x; ext i; simp [norm, PEqualNP.Outside.L_meta_58939.normOf, hcomp_eq]
  have haxes_eq : ∀ z : W, axes z = PEqualNP.Outside.L_meta_58939.axesOf color z := by
    intro z; ext j; simp [axes, PEqualNP.Outside.L_meta_58939.axesOf, hcomp_eq]
  have hcanon_eq : ∀ w : W → ℕ, canonMass w = PEqualNP.Outside.L_meta_58939.canonMassOf color w := by
    intro w; funext z
    dsimp only [canonMass, PEqualNP.Outside.L_meta_58939.canonMassOf]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [hnorm_eq]
  have hbit_fn : bit = (fun (i : Fin n) (x : W) => @decide (i ∈ x) (Finset.decidableMem i x)) := by
    funext i x; exact hdec_mem i x
  have hneg_fn : neg = (fun (i : Fin n) (x : W) => !@decide (i ∈ x) (Finset.decidableMem i x)) := by
    funext i x; dsimp only [neg]; rw [hbit_fn]
  have hsame_fn : same = (fun (e : Fin n × Fin n) (x : W) =>
      @decide (e.1 ∈ x) (Finset.decidableMem e.1 x) == @decide (e.2 ∈ x) (Finset.decidableMem e.2 x)) := by
    funext e x; by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [same, bit, h1, h2]
  have hraw_eq : raw = PEqualNP.Outside.L_meta_58939.rawOf E := by
    ext g
    simp only [raw, PEqualNP.Outside.L_meta_58939.rawOf, hbit_fn, hsame_fn, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    rfl
  have hneed_eq : need = PEqualNP.Outside.L_meta_58939.needOf E := by
    ext g
    simp only [need, PEqualNP.Outside.L_meta_58939.needOf, hbit_fn, hneg_fn, Finset.mem_union, Finset.mem_image]
    rfl
  have hdelta_eq : ∀ f : W → Bool, delta f = PEqualNP.Outside.L_meta_58939.deltaOf color f := by
    intro f; funext j; simp [delta, PEqualNP.Outside.L_meta_58939.deltaOf, hcomp_eq]
  have hcomp_iff : ∀ f g, comparable f g ↔ PEqualNP.Outside.L_meta_58939.comparableOf E color f g := by
    intro f g; simp [comparable, PEqualNP.Outside.L_meta_58939.comparableOf, hraw_eq, hneed_eq, hdelta_eq]
  have hdist_eq : ∀ f g, dist M f g = PEqualNP.Outside.L_meta_58939.distOf M f g := by
    intro f g; dsimp only [dist, PEqualNP.Outside.L_meta_58939.distOf]
    refine Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
  have hMnorm' : ∀ z, PEqualNP.Outside.L_meta_58939.normOf color z ≠ z → M z = 0 :=
    fun z hz => hMnorm z (by rwa [hnorm_eq])
  have hr3' : ∀ z, 0 < M z →
      let N := 2 ^ (PEqualNP.Outside.L_meta_58939.axesOf color z).card
      min (M z % N) (N - M z % N) ≤ 3 := by
    intro z hzpos
    have hz' : z ∈ occ := by simp [occ, hzpos]
    have h := hr3 z hz'
    dsimp only [r, remSize, cubeSize] at h
    rwa [haxes_eq z] at h
  have hvalid' : ∀ w : Finset (Fin n) → ℕ, PEqualNP.Outside.L_meta_58939.canonMassOf color w = M →
      (valid D w ↔ (∀ f g, PEqualNP.Outside.L_meta_58939.comparableOf E color f g →
        D ≤ PEqualNP.Outside.L_meta_58939.distOf M f g) ∧
        ∀ j : Fin c, D ≤ PEqualNP.Outside.L_meta_58939.overlapOf color w j) := by
    intro w hwM
    have hv := PEqualNP.Outside.L_meta_58939.valid_iff_of E color hsorted hsurj hpart M D w hwM
    rw [← hv]
    have hL_eq : ∀ (A B : Finset (W → Bool)) (R1 R2 : Finset W) (N1 N2 : Finset (W → Bool)) (p : ℕ),
        A = B → R1 = R2 → N1 = N2 →
        ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack A.toList.length C ∧
          C.output < A.toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ N1, ∃ j < A.toList.length + C.size,
            ∀ x ∈ R1, (C.wires (A.toList.map (fun g => g x))).getD j false = f x) ↔
         (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack B.toList.length C ∧
          C.output < B.toList.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ N2, ∃ j < B.toList.length + C.size,
            ∀ x ∈ R2, (C.wires (B.toList.map (fun g => g x))).getD j false = f x)) := by
      rintro A _ R1 _ N1 _ p rfl rfl rfl; exact Iff.rfl
    constructor
    · intro h lost hl S p
      exact (iff_congr (hL_eq _ _ _ _ _ _ p
        (by ext g; simp only [hraw_eq, hneg_fn, Finset.mem_union, Finset.mem_image]; convert Iff.rfl)
        (by ext x; simp) hneed_eq.symm) Iff.rfl).mpr (h lost hl S p)
    · intro h lost hl S p
      exact (iff_congr (hL_eq _ _ _ _ _ _ p
        (by ext g; simp only [hraw_eq, hneg_fn, Finset.mem_union, Finset.mem_image]; convert Iff.rfl)
        (by ext x; simp) hneed_eq.symm) Iff.rfl).mp (h lost hl S p)
  have hmain := PEqualNP.Outside.L_meta_58939.count_optimal_of color hsurj M hMnorm' hr3' D
    (∀ f g, PEqualNP.Outside.L_meta_58939.comparableOf E color f g → D ≤ PEqualNP.Outside.L_meta_58939.distOf M f g)
    (valid D) hvalid'
  dsimp only at hmain
  refine Eq.trans ?_ (hmain.trans ?_)
  · congr 1; ext v
    simp only [optimal, Finset.mem_filter, Finset.mem_univ, true_and, hcanon_eq]
    rfl
  have hcond_iff : (∀ f g, comparable f g → D ≤ dist M f g) ↔
      (∀ f g, PEqualNP.Outside.L_meta_58939.comparableOf E color f g →
        D ≤ PEqualNP.Outside.L_meta_58939.distOf M f g) := by
    constructor <;> intro h f g hfg
    · rw [← hdist_eq]; exact h f g ((hcomp_iff f g).mpr hfg)
    · rw [hdist_eq]; exact h f g ((hcomp_iff f g).mp hfg)
  by_cases hc : ∀ f g, comparable f g → D ≤ dist M f g
  · rw [ite_eq_left hc, ite_eq_left (hcond_iff.mp hc)]
    refine Finset.sum_congr ?_ fun a _ => ?_
    · ext a
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr (forall_congr' fun z => by
        dsimp only [r, remSize, cubeSize]
        rw [haxes_eq z]) (forall_congr' fun j => ?_)
      have hb : (@Finset.filter W (fun z => j ∈ PEqualNP.Outside.L_meta_58939.axesOf color z)
            (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).sum
            (fun z => (M z - min (M z % 2 ^ (PEqualNP.Outside.L_meta_58939.axesOf color z).card)
              (2 ^ (PEqualNP.Outside.L_meta_58939.axesOf color z).card -
                M z % 2 ^ (PEqualNP.Outside.L_meta_58939.axesOf color z).card)) / 2) = base j := by
        dsimp only [base, r, remSize, cubeSize]
        refine Finset.sum_congr (by ext z; simp [occ, haxes_eq]) fun z _ => by rw [haxes_eq z]
      have hcard_a : (@Finset.filter W (fun z => j ∈ a z) (fun _ => Classical.propDecidable _)
            (@Finset.filter W (fun z => 0 < M z) (fun _ => Classical.propDecidable _) Finset.univ)).card =
          (occ.filter (fun z => j ∈ a z)).card :=
        congrArg Finset.card (by ext z; simp [occ])
      rw [hb, hcard_a]
    · refine Finset.prod_congr (by ext z; simp [occ]) fun z _ => ?_
      have hc_eq : (PEqualNP.Outside.L_meta_58939.axesOf color z).card = (axes z).card :=
        congrArg Finset.card (haxes_eq z).symm
      dsimp only [ways, PEqualNP.Outside.L_meta_58939.waysCube, r, remSize, cubeSize]
      generalize (PEqualNP.Outside.L_meta_58939.axesOf color z).card = t1 at hc_eq ⊢
      subst hc_eq
      split_ifs <;> rfl
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond_iff.mpr h))]
