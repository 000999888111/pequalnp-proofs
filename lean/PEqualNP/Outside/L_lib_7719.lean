import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_lib_7719

open scoped BigOperators

noncomputable def rowNeighbors {v : ℕ} (A : Fin v → Fin v → Bool)
    (S : Finset (Fin v)) : Finset (Fin v) := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ S, A i j = true)

private theorem mem_rowNeighbors {v : ℕ} (A : Fin v → Fin v → Bool)
    (S : Finset (Fin v)) (j : Fin v) :
    j ∈ rowNeighbors A S ↔ ∃ i ∈ S, A i j = true := by
  classical
  simp [rowNeighbors]

private theorem high_degree_bound {v W : ℕ} (d : Fin v → ℕ)
    (hpos : ∀ i, 1 ≤ d i) (hsum : (∑ i, d i) ≤ v + W) :
    let B := Finset.univ.filter (fun i => 1 < d i)
    B.card ≤ W ∧ (∑ i ∈ B, d i) ≤ 2 * W := by
  let B : Finset (Fin v) := Finset.univ.filter (fun i => 1 < d i)
  change B.card ≤ W ∧ (∑ i ∈ B, d i) ≤ 2 * W
  have hdecomp (S : Finset (Fin v)) :
      (∑ i ∈ S, d i) = (∑ i ∈ S, (d i - 1)) + S.card := by
    calc
      (∑ i ∈ S, d i) = ∑ i ∈ S, ((d i - 1) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        have := hpos i
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hex : (∑ i : Fin v, (d i - 1)) ≤ W := by
    have h := hdecomp Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hBex : (∑ i ∈ B, (d i - 1)) ≤ W :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun _ _ _ => Nat.zero_le _)).trans hex
  have hBcard : B.card ≤ ∑ i ∈ B, (d i - 1) := by
    calc
      B.card = ∑ _i ∈ B, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have h : 1 < d i := (Finset.mem_filter.mp hi).2
        omega
  have h := hdecomp B
  omega

private theorem unique_of_card_one {v : ℕ} (S : Finset (Fin v)) (h : S.card = 1)
    {i j : Fin v} (hi : i ∈ S) (hj : j ∈ S) : i = j := by
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
  exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm

theorem exceptionalRows {v : ℕ} (A : Fin v → Fin v → Bool) (W : ℕ)
    (hrow : ∀ i, ∃ j, A i j = true) (hcol : ∀ j, ∃ i, A i j = true)
    (htotal : (∑ i : Fin v, (Finset.univ.filter (fun j => A i j = true)).card) ≤ v + W) :
    ∃ E : Finset (Fin v), E.card ≤ 3 * W ∧
      ∀ i ∉ E, ∃ j, A i j = true ∧ (∀ k, A i k = true → k = j) ∧
        ∀ k, A k j = true → k = i := by
  let R (i : Fin v) := Finset.univ.filter (fun j => A i j = true)
  let Q (j : Fin v) := Finset.univ.filter (fun i => A i j = true)
  have hR (i j : Fin v) : j ∈ R i ↔ A i j = true := by simp [R]
  have hQ (i j : Fin v) : i ∈ Q j ↔ A i j = true := by simp [Q]
  let B := Finset.univ.filter (fun i => 1 < (R i).card)
  let D := Finset.univ.filter (fun j => 1 < (Q j).card)
  let E := B ∪ D.biUnion Q
  have hRpos (i : Fin v) : 1 ≤ (R i).card := by
    obtain ⟨j, h⟩ := hrow i
    exact Finset.card_pos.mpr ⟨j, (hR i j).mpr h⟩
  have hQpos (j : Fin v) : 1 ≤ (Q j).card := by
    obtain ⟨i, h⟩ := hcol j
    exact Finset.card_pos.mpr ⟨i, (hQ i j).mpr h⟩
  have hsum : (∑ j, (Q j).card) = ∑ i, (R i).card := by
    calc
      _ = ∑ j : Fin v, ∑ i : Fin v, (if A i j = true then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (Finset.sum_boole (R := ℕ) (fun i => A i j = true) Finset.univ).symm
      _ = ∑ i : Fin v, ∑ j : Fin v, (if A i j = true then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_boole (R := ℕ) (fun j => A i j = true) Finset.univ
  have hB : B.card ≤ W := (high_degree_bound (fun i => (R i).card) hRpos htotal).1
  have hD : (∑ j ∈ D, (Q j).card) ≤ 2 * W :=
    (high_degree_bound (W := W) (fun j => (Q j).card) hQpos (by rw [hsum]; exact htotal)).2
  refine ⟨E, ?_, ?_⟩
  · have h := Finset.card_union_le B (D.biUnion Q)
    have h' : (D.biUnion Q).card ≤ ∑ j ∈ D, (Q j).card := Finset.card_biUnion_le
    change (B ∪ D.biUnion Q).card ≤ 3 * W
    omega
  · intro i hi
    obtain ⟨j, hij⟩ := hrow i
    have hiB : i ∉ B := fun h => hi (Finset.mem_union_left _ h)
    have hjD : j ∉ D := fun h => hi (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, h, (hQ i j).mpr hij⟩))
    have hi1 : (R i).card = 1 := by
      have hn : ¬1 < (R i).card := fun h => hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := hRpos i
      omega
    have hj1 : (Q j).card = 1 := by
      have hn : ¬1 < (Q j).card := fun h => hjD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := hQpos j
      omega
    exact ⟨j, hij,
      fun k hk => unique_of_card_one _ hi1 ((hR i k).mpr hk) ((hR i j).mpr hij),
      fun k hk => unique_of_card_one _ hj1 ((hQ k j).mpr hk) ((hQ i j).mpr hij)⟩

theorem hall_of_agree_on_exceptional {v : ℕ} (A : Fin v → Fin v → Bool)
    (E S T : Finset (Fin v))
    (hE : ∀ i ∉ E, ∃ j, A i j = true ∧ (∀ k, A i k = true → k = j) ∧
        ∀ k, A k j = true → k = i)
    (hagree : ∀ i ∈ E, i ∈ S ↔ i ∈ T)
    (hHall : T.card ≤ (rowNeighbors A T).card) : S.card ≤ (rowNeighbors A S).card := by
  classical
  let p (i : Fin v) : Fin v := if hi : i ∉ E then (hE i hi).choose else i
  have hp (i : Fin v) (hi : i ∉ E) :
      A i (p i) = true ∧ (∀ k, A i k = true → k = p i) ∧
      ∀ k, A k (p i) = true → k = i := by
    simpa only [p, dif_pos hi] using (hE i hi).choose_spec
  have hcount (U : Finset (Fin v)) :
      (rowNeighbors A U).card = (rowNeighbors A (U ∩ E)).card + (U \ E).card := by
    have hsplit : rowNeighbors A U = rowNeighbors A (U ∩ E) ∪ (U \ E).image p := by
      ext j
      simp only [mem_rowNeighbors, Finset.mem_union, Finset.mem_image, Finset.mem_inter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨i, hi, hij⟩
        by_cases h : i ∈ E
        · exact Or.inl ⟨i, ⟨hi, h⟩, hij⟩
        · exact Or.inr ⟨i, ⟨hi, h⟩, ((hp i h).2.1 j hij).symm⟩
      · rintro (⟨i, ⟨hi, _⟩, hij⟩ | ⟨i, ⟨hi, h⟩, rfl⟩)
        · exact ⟨i, hi, hij⟩
        · exact ⟨i, hi, (hp i h).1⟩
    have hd : Disjoint (rowNeighbors A (U ∩ E)) ((U \ E).image p) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hk
      obtain ⟨i, hi, hij⟩ := (mem_rowNeighbors A _ j).mp hj
      obtain ⟨k, hmem, he⟩ := Finset.mem_image.mp hk
      have hn := (Finset.mem_sdiff.mp hmem).2
      have hik := (hp k hn).2.2 i (he.symm ▸ hij)
      exact hn (hik ▸ (Finset.mem_inter.mp hi).2)
    have hinj : Set.InjOn p (↑(U \ E) : Set (Fin v)) := by
      intro i hi k hk h
      have hni := (Finset.mem_sdiff.mp hi).2
      have hnk := (Finset.mem_sdiff.mp hk).2
      exact (hp k hnk).2.2 i (h ▸ (hp i hni).1)
    rw [hsplit, Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj]
  have hcore : S ∩ E = T ∩ E := by
    ext i
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hi, hE'⟩
      exact ⟨(hagree i hE').mp hi, hE'⟩
    · rintro ⟨hi, hE'⟩
      exact ⟨(hagree i hE').mpr hi, hE'⟩
  have hS := hcount S
  have hT := hcount T
  have hs := Finset.card_sdiff_add_card_inter S E
  have ht := Finset.card_sdiff_add_card_inter T E
  rw [hcore] at hS hs
  omega

private def edge7719 {v : ℕ} (x : Fin (v * v) → Bool) (i j : Fin v) : Bool :=
  x (finProdFinEquiv (i,j))

private theorem edge7719_getD {v : ℕ} (x : Fin (v * v) → Bool) (i j : Fin v) :
    (List.ofFn x).getD (i.val * v + j.val) false = edge7719 x i j := by
  have he : (finProdFinEquiv (i,j)).val = i.val * v + j.val := by
    change j.val + v * i.val = i.val * v + j.val
    ac_rfl
  rw [← he]
  have hb : j.val + v * i.val < v*v := (finProdFinEquiv (i,j)).isLt
  simp [edge7719, List.getD_eq_getElem?_getD, hb]
  rfl

private theorem edge7719_count {v : ℕ} (x : Fin (v * v) → Bool) :
    (∑ i : Fin v, (Finset.univ.filter (fun j => edge7719 x i j = true)).card) =
      (Finset.univ.filter (fun e => x e = true)).card := by
  let b (e : Fin (v*v)) : ℕ := if x e = true then 1 else 0
  let a (i j : Fin v) : ℕ := if edge7719 x i j = true then 1 else 0
  calc
    _ = ∑ i : Fin v, ∑ j : Fin v, a i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_boole (R := ℕ) _ _).symm
    _ = ∑ p : Fin v × Fin v, a p.1 p.2 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ e : Fin (v*v), b e := Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)
    _ = _ := Finset.sum_boole (R := ℕ) _ _

-- Use the finite Hall theorem as in
-- 16a583c887cc3502af04c756898dc4557a79c4a3:lean/PEqualNP/Outside/L_lib_3052.lean,
-- specialized to the full vertex set to obtain a permutation.
private theorem hall7719 {v : ℕ} (A : Fin v → Fin v → Bool) :
    (∀ S : Finset (Fin v), S.card ≤ (rowNeighbors A S).card) ↔
      ∃ π : Equiv.Perm (Fin v), ∀ i : Fin v, A i (π i) = true := by
  classical
  constructor
  · intro h
    let t (i : Fin v) := Finset.univ.filter (fun j => A i j = true)
    have eq (S : Finset (Fin v)) : S.biUnion t = rowNeighbors A S := by
      ext j
      simp [t, rowNeighbors, Finset.mem_biUnion]
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
      (fun S => (eq S).symm ▸ h S)
    refine ⟨Equiv.ofBijective f ⟨hinj, (Finite.injective_iff_surjective).mp hinj⟩, ?_⟩
    intro i
    exact (Finset.mem_filter.mp (hf i)).2
  · rintro ⟨π,hπ⟩ S
    rw [← Finset.card_image_of_injective S π.injective]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,hπ i⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The signal compiler and shared threshold bank are adapted from
-- 16a583c887cc3502af04c756898dc4557a79c4a3:lean/PEqualNP/Outside/L_lib_3420.lean,
-- with local names; the evaluation and gate-count models are unchanged.

private def hcBuildStep {α : Type} (v : List (α → Bool)) (g : Gate) : List (α → Bool) :=
  v ++ [fun x => g.op.eval (g.inputs.map fun i => v.getD i (fun _ => false) x)]

private def hcBuild {α : Type} (v : List (α → Bool)) (B : ℕ)
    (P : List (α → Bool) → Prop) : Prop :=
  ∃ G : List Gate, Monotone2 ⟨G, 0⟩ ∧ G.length ≤ B ∧ P (G.foldl hcBuildStep v)

private theorem hcBuildWeaken {α : Type} {v : List (α → Bool)} {a b : ℕ}
    {P : List (α → Bool) → Prop} (h : hcBuild v a P) (hab : a ≤ b) : hcBuild v b P := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn.trans hab, hp⟩

private theorem hcBuildMono {α : Type} {v : List (α → Bool)} {a : ℕ}
    {P Q : List (α → Bool) → Prop} (h : hcBuild v a P)
    (hpq : ∀ w, P w → Q w) : hcBuild v a Q := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn, hpq _ hp⟩

private theorem hcBuildPure {α : Type} {v : List (α → Bool)}
    {P : List (α → Bool) → Prop} (h : P v) : hcBuild v 0 P := by
  refine ⟨[], ?_, by simp, h⟩
  simp [Monotone2]

private theorem hcBuildBind {α : Type} {v : List (α → Bool)} {a b : ℕ}
    {P Q : List (α → Bool) → Prop} (h : hcBuild v a P)
    (j : ∀ w, P w → hcBuild w b Q) : hcBuild v (a + b) Q := by
  obtain ⟨G, hG, hn, hp⟩ := h
  obtain ⟨H, hH, hm, hq⟩ := j _ hp
  refine ⟨G ++ H, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ G ++ H at hg
    exact (List.mem_append.mp hg).elim (hG g) (hH g)
  · simpa only [List.length_append] using Nat.add_le_add hn hm
  · simpa only [List.foldl_append] using hq

private theorem hcBuildFoldKeep {α : Type} (G : List Gate) (v : List (α → Bool))
    (q : α → Bool) (hq : q ∈ v) : q ∈ G.foldl hcBuildStep v := by
  induction G generalizing v with
  | nil => exact hq
  | cons g G ih =>
    exact ih _ (List.mem_append.mpr (Or.inl hq))

private theorem hcBuildKeep {α : Type} {v : List (α → Bool)} {a : ℕ}
    {P : List (α → Bool) → Prop} (h : hcBuild v a P) :
    hcBuild v a (fun w => P w ∧ ∀ q ∈ v, q ∈ w) := by
  obtain ⟨G, hG, hn, hp⟩ := h
  exact ⟨G, hG, hn, hp, fun q hq => hcBuildFoldKeep G v q hq⟩

private theorem hcBuildBin {α : Type} {v : List (α → Bool)} (p q : α → Bool)
    (hp : p ∈ v) (hq : q ∈ v) (isor : Bool) :
    hcBuild v 1 (fun w => (fun x => if isor then p x || q x else p x && q x) ∈ w) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  cases isor
  · refine ⟨[⟨GateOp.and, [i, j]⟩], ?_, by simp, ?_⟩
    · simp [Monotone2]
    · simp [hcBuildStep, GateOp.eval, List.getD_eq_getElem?_getD, hi, hj]
  · refine ⟨[⟨GateOp.or, [i, j]⟩], ?_, by simp, ?_⟩
    · simp [Monotone2]
    · simp [hcBuildStep, GateOp.eval, List.getD_eq_getElem?_getD, hi, hj]

private theorem hcBuildConst {α : Type} {v : List (α → Bool)} (b : Bool) :
    hcBuild v 1 (fun w => (fun _ => b) ∈ w) := by
  cases b
  · exact ⟨[⟨GateOp.or, []⟩], by simp [Monotone2], by simp,
      List.mem_append.mpr (Or.inr (by simp [GateOp.eval]))⟩
  · exact ⟨[⟨GateOp.and, []⟩], by simp [Monotone2], by simp,
      List.mem_append.mpr (Or.inr (by simp [GateOp.eval]))⟩

private theorem hcBuildGetDMap {α : Type} (v : List (α → Bool)) (x : α) (i : ℕ) :
    (v.map (fun f => f x)).getD i false = v.getD i (fun _ => false) x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[i]? <;> rfl

private theorem hcBuildFoldMap {α : Type} (G : List Gate) (v : List (α → Bool)) (x : α) :
    (G.foldl hcBuildStep v).map (fun f => f x) =
      G.foldl (fun (w : List Bool) g =>
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (v.map fun f => f x) := by
  induction G generalizing v with
  | nil => rfl
  | cons g G ih =>
    simp only [List.foldl_cons, ih, hcBuildStep, List.map_append, List.map_cons, List.map_nil,
      hcBuildGetDMap]

private theorem hcBuildCircuit {n a : ℕ} {p : (Fin n → Bool) → Bool}
    (h : hcBuild (List.ofFn (fun i : Fin n => fun x : Fin n → Bool => x i)) a
      (fun w => p ∈ w)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ a ∧ ∀ x, D.eval (List.ofFn x) = p x := by
  let v := List.ofFn (fun i : Fin n => fun x : Fin n → Bool => x i)
  obtain ⟨G, hG, hn, hp⟩ := h
  change p ∈ G.foldl hcBuildStep v at hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  refine ⟨⟨G, i⟩, hG, hn, ?_⟩
  intro x
  have hx : v.map (fun f => f x) = List.ofFn x := by
    simp [v, List.map_ofFn, Function.comp_def]
  change (G.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
    (List.ofFn x)).getD i false = p x
  rw [← hx, ← hcBuildFoldMap, hcBuildGetDMap]
  simp [List.getD_eq_getElem?_getD, hi]

private def hcThresholdSignal {α : Type} (ps : List (α → Bool)) (t : ℕ) : α → Bool :=
  fun x => decide (t ≤ (ps.map (fun p => p x)).count true)

private theorem hcThresholdSignal_zero {α : Type} (ps : List (α → Bool)) :
    hcThresholdSignal ps 0 = (fun _ => true) := by
  funext x
  simp [hcThresholdSignal]

private theorem hcThresholdSignal_large {α : Type} (ps : List (α → Bool)) (t : ℕ)
    (hlt : ps.length < t) : hcThresholdSignal ps t = (fun _ => false) := by
  funext x
  have hc : (ps.map (fun p => p x)).count true ≤ ps.length := by
    simpa only [List.length_map] using
      (List.count_le_length (a := true) (l := ps.map (fun p => p x)))
  exact decide_eq_false (by omega)

private theorem hcThresholdSignal_cons {α : Type} (p : α → Bool)
    (ps : List (α → Bool)) (k : ℕ) :
    (fun x => hcThresholdSignal ps (k + 1) x || (p x && hcThresholdSignal ps k x)) =
      hcThresholdSignal (p :: ps) (k + 1) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  cases hx : p x
  · simp [hcThresholdSignal, hx]
  · simp [hcThresholdSignal, hx]
    omega

-- Extend the first k positive thresholds by two gates for the next one.
private theorem hcBuildThresholdStep {α : Type} {v : List (α → Bool)}
    (p : α → Bool) (ps : List (α → Bool)) (k : ℕ)
    (hp : p ∈ v) (hs : ∀ t, hcThresholdSignal ps t ∈ v) :
    hcBuild v (2 * k) (fun w => ∀ j < k, hcThresholdSignal (p :: ps) (j + 1) ∈ w) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero] using
      (hcBuildPure (v := v) (P := fun w => ∀ j < 0, hcThresholdSignal (p :: ps) (j + 1) ∈ w)
        (fun j hj => (Nat.not_lt_zero j hj).elim))
  | succ k ih =>
    rw [Nat.mul_succ]
    refine hcBuildBind (hcBuildKeep ih) ?_
    intro w hw
    have hAnd := hcBuildKeep (hcBuildBin p (hcThresholdSignal ps k) (hw.2 p hp)
      (hw.2 _ (hs k)) false)
    change hcBuild w 1 (fun u => (fun x => p x && hcThresholdSignal ps k x) ∈ u ∧
      ∀ q ∈ w, q ∈ u) at hAnd
    change hcBuild w (1 + 1) _
    refine hcBuildBind hAnd ?_
    intro u hu
    have hOr := hcBuildKeep (hcBuildBin (hcThresholdSignal ps (k + 1))
      (fun x => p x && hcThresholdSignal ps k x) (hu.2 _ (hw.2 _ (hs (k + 1)))) hu.1 true)
    change hcBuild u 1 (fun z =>
      (fun x => hcThresholdSignal ps (k + 1) x || (p x && hcThresholdSignal ps k x)) ∈ z ∧
      ∀ q ∈ u, q ∈ z) at hOr
    refine hcBuildMono hOr ?_
    intro z hz j hj
    by_cases he : j = k
    · subst j
      rw [← hcThresholdSignal_cons p ps k]
      exact hz.1
    · exact hz.2 _ (hu.2 _ (hw.1 j (by omega)))

private theorem hcBuildThresholds {α : Type} {v : List (α → Bool)}
    (ps : List (α → Bool)) (hp : ∀ p ∈ ps, p ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    hcBuild v (ps.length * (ps.length + 1)) (fun w => ∀ t, hcThresholdSignal ps t ∈ w) := by
  induction ps with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    apply hcBuildPure
    intro t
    cases t with
    | zero => simpa only [hcThresholdSignal_zero] using ht
    | succ t =>
      rw [hcThresholdSignal_large [] (t + 1) (by simp)]
      exact hf
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q ∈ v := fun q hq => hp q (List.mem_cons_of_mem p hq)
    rw [show (p :: ps).length * ((p :: ps).length + 1) =
      ps.length * (ps.length + 1) + 2 * (ps.length + 1) by
        simp only [List.length_cons]
        ring]
    refine hcBuildBind (hcBuildKeep (ih hp')) ?_
    intro w hw
    have hStep := hcBuildKeep (hcBuildThresholdStep p ps (ps.length + 1)
      (hw.2 p (hp p List.mem_cons_self)) hw.1)
    refine hcBuildMono hStep ?_
    intro u hu t
    cases t with
    | zero =>
      rw [hcThresholdSignal_zero]
      exact hu.2 _ (hw.2 _ ht)
    | succ j =>
      by_cases hj : j < ps.length + 1
      · exact hu.1 j hj
      · rw [hcThresholdSignal_large (p :: ps) (j + 1) (by
          simp only [List.length_cons]
          omega)]
        exact hu.2 _ (hw.2 _ hf)

private theorem hcBuildThreshold {α : Type} {v : List (α → Bool)}
    (ps : List (α → Bool)) (t : ℕ) (hp : ∀ p ∈ ps, p ∈ v)
    (hf : (fun _ : α => false) ∈ v) (ht : (fun _ : α => true) ∈ v) :
    hcBuild v (ps.length * (ps.length + 1))
      (fun w => (fun x => decide (t ≤ (ps.map (fun p => p x)).count true)) ∈ w) :=
  hcBuildMono (hcBuildThresholds ps hp hf ht) (fun _ hw => hw t)


private def hcFold {α : Type} (disj : Bool) (ps : List (α → Bool)) : α → Bool :=
  fun x => if disj then (ps.map (fun p => p x)).any id else (ps.map (fun p => p x)).all id

private theorem hcBuildFold {α : Type} {u : List (α → Bool)}
    (disj : Bool) (ps : List (α → Bool)) (hp : ∀ p ∈ ps, p ∈ u)
    (hconst : (fun _ : α => !disj) ∈ u) :
    hcBuild u ps.length (fun w => hcFold disj ps ∈ w) := by
  induction ps with
  | nil =>
    apply hcBuildPure
    have eq : hcFold disj ([] : List (α → Bool)) = (fun _ => !disj) := by
      cases disj <;> rfl
    rwa [eq]
  | cons p ps ih =>
    rw [List.length_cons]
    refine hcBuildBind (hcBuildKeep (ih (fun q hq => hp q (List.mem_cons_of_mem p hq)))) ?_
    intro w hw
    have h := hcBuildBin p (hcFold disj ps) (hw.2 p (hp p List.mem_cons_self)) hw.1 disj
    have eq : (fun x => if disj then p x || hcFold disj ps x else p x && hcFold disj ps x) =
        hcFold disj (p :: ps) := by
      funext x
      cases disj <;> simp [hcFold]
    rw [← eq]
    exact h

private theorem hcBuildBatch {α ι : Type} {u : List (α → Bool)}
    (items : List ι) (f : ι → α → Bool) (k : ℕ)
    (each : ∀ w, (∀ q ∈ u, q ∈ w) → ∀ i ∈ items, hcBuild w k (fun z => f i ∈ z)) :
    hcBuild u (k * items.length) (fun w => ∀ i ∈ items, f i ∈ w) := by
  induction items with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero] using
      (hcBuildPure (v := u) (P := fun w => ∀ i ∈ ([] : List ι), f i ∈ w) (by simp))
  | cons i items ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine hcBuildBind (hcBuildKeep (ih (fun w h j hj => each w h j (List.mem_cons_of_mem i hj)))) ?_
    intro w hw
    refine hcBuildMono (hcBuildKeep (each w hw.2 i List.mem_cons_self)) ?_
    intro z hz j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hz.1
    · exact hz.2 _ (hw.1 j hj)

private theorem hcBuildOfFn {α : Type} {u : List (α → Bool)} {n : ℕ}
    (f : Fin n → α → Bool) (k : ℕ)
    (each : ∀ w, (∀ q ∈ u, q ∈ w) → ∀ i, hcBuild w k (fun z => f i ∈ z)) :
    hcBuild u (k * n) (fun w => ∀ i, f i ∈ w) := by
  have h := hcBuildBatch (u := u) (List.finRange n) f k (fun w hw i _ => each w hw i)
  rw [List.length_finRange] at h
  exact hcBuildMono h (fun _ hw i => hw i (List.mem_finRange i))

noncomputable section HallCircuit7719
private abbrev HCInput (v : ℕ) := Fin (v * v) → Bool

private def hcEdge {v : ℕ} (i j : Fin v) (x : HCInput v) : Bool :=
  x (finProdFinEquiv (i, j))

private def hcRow {v : ℕ} (i : Fin v) : HCInput v → Bool :=
  hcFold true (List.ofFn (fun j => hcEdge i j))

private def hcCol {v : ℕ} (j : Fin v) : HCInput v → Bool :=
  hcFold true (List.ofFn (fun i => hcEdge i j))

private def hcHit {v : ℕ} (S : Finset (Fin v)) (j : Fin v) : HCInput v → Bool :=
  hcFold true (S.toList.map (fun i => hcEdge i j))

private def hcCut {v : ℕ} (S : Finset (Fin v)) : HCInput v → Bool :=
  hcThresholdSignal (List.ofFn (hcHit S)) S.card

private def hcNeighbors {v : ℕ} (x : HCInput v) (S : Finset (Fin v)) : Finset (Fin v) := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ S, hcEdge i j x = true)

private theorem hcRow_iff {v : ℕ} (i : Fin v) (x : HCInput v) :
    hcRow i x = true ↔ ∃ j, hcEdge i j x = true := by
  simp [hcRow, hcFold, List.any_eq_true, List.mem_ofFn]

private theorem hcCol_iff {v : ℕ} (j : Fin v) (x : HCInput v) :
    hcCol j x = true ↔ ∃ i, hcEdge i j x = true := by
  simp [hcCol, hcFold, List.any_eq_true, List.mem_ofFn]

private theorem hcHit_iff {v : ℕ} (S : Finset (Fin v)) (j : Fin v) (x : HCInput v) :
    hcHit S j x = true ↔ ∃ i ∈ S, hcEdge i j x = true := by
  simp [hcHit, hcFold, List.any_eq_true, Finset.mem_toList]

private theorem hcCut_iff {v : ℕ} (S : Finset (Fin v)) (x : HCInput v) :
    hcCut S x = true ↔ S.card ≤ (hcNeighbors x S).card := by
  classical
  have hEq : Finset.univ.filter (fun j => hcHit S j x = true) = hcNeighbors x S := by
    ext j
    simp [hcNeighbors, hcHit_iff]
  simp only [hcCut, hcThresholdSignal, decide_eq_true_eq, List.map_ofFn,
    List.count_ofFn, Function.comp_apply]
  exact iff_of_eq (congrArg (fun T : Finset (Fin v) => S.card ≤ T.card) hEq)

private theorem hcEdge_mem {v : ℕ} (i j : Fin v) :
    hcEdge i j ∈ List.ofFn (fun e : Fin (v * v) => fun x : HCInput v => x e) := by
  exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i, j), rfl⟩

private theorem hcBuildRows {v : ℕ} {u : List (HCInput v → Bool)}
    (he : ∀ i j, hcEdge i j ∈ u) (hf : (fun _ : HCInput v => false) ∈ u) :
    hcBuild u (v * v) (fun w => ∀ i : Fin v, hcRow i ∈ w) := by
  refine hcBuildOfFn hcRow v (fun w hw i => ?_)
  unfold hcRow
  simpa only [List.length_ofFn] using
    (hcBuildFold true (List.ofFn (fun j => hcEdge i j)) (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact hw _ (he i j)) (hw _ hf))

private theorem hcBuildCols {v : ℕ} {u : List (HCInput v → Bool)}
    (he : ∀ i j, hcEdge i j ∈ u) (hf : (fun _ : HCInput v => false) ∈ u) :
    hcBuild u (v * v) (fun w => ∀ j : Fin v, hcCol j ∈ w) := by
  refine hcBuildOfFn hcCol v (fun w hw j => ?_)
  unfold hcCol
  simpa only [List.length_ofFn] using
    (hcBuildFold true (List.ofFn (fun i => hcEdge i j)) (fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hw _ (he i j)) (hw _ hf))

private theorem hcBuildCut {v : ℕ} {u : List (HCInput v → Bool)}
    (S : Finset (Fin v)) (he : ∀ i j, hcEdge i j ∈ u)
    (hf : (fun _ : HCInput v => false) ∈ u) (ht : (fun _ : HCInput v => true) ∈ u) :
    hcBuild u (v * v + v * (v + 1)) (fun w => hcCut S ∈ w) := by
  have hits : hcBuild u (v * v) (fun w => ∀ j : Fin v, hcHit S j ∈ w) := by
    refine hcBuildOfFn (hcHit S) v (fun w hw j => ?_)
    unfold hcHit
    refine hcBuildWeaken (hcBuildFold true _ (fun p hp => ?_) (hw _ hf)) ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact hw _ (he i j)
    · simpa using (Finset.card_le_univ S)
  refine hcBuildBind (hcBuildKeep hits) ?_
  intro w hw
  change hcBuild w (v * (v + 1))
    (fun z => (fun x => decide (S.card ≤ ((List.ofFn (hcHit S)).map (fun p => p x)).count true)) ∈ z)
  simpa only [List.length_ofFn] using
    (hcBuildThreshold (v := w) (List.ofFn (hcHit S)) S.card (fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact hw.1 j) (hw.2 _ hf) (hw.2 _ ht))

private def hcTests {v : ℕ} (cuts : List (Finset (Fin v))) : List (HCInput v → Bool) :=
  List.ofFn hcRow ++ List.ofFn hcCol ++ cuts.map hcCut

private theorem hcTests_length {v : ℕ} (cuts : List (Finset (Fin v))) :
    (hcTests cuts).length = (v + v) + cuts.length := by
  simp [hcTests, Nat.add_assoc]

private theorem hcTests_iff {v : ℕ} (cuts : List (Finset (Fin v))) (x : HCInput v) :
    hcFold false (hcTests cuts) x = true ↔
      (∀ i, ∃ j, hcEdge i j x = true) ∧ (∀ j, ∃ i, hcEdge i j x = true) ∧
      (∀ S ∈ cuts, S.card ≤ (hcNeighbors x S).card) := by
  simp [hcFold, hcTests, List.all_eq_true, List.mem_ofFn, hcRow_iff, hcCol_iff, hcCut_iff]

private theorem hcBuildTests {v : ℕ} {u : List (HCInput v → Bool)}
    (cuts : List (Finset (Fin v))) (he : ∀ i j, hcEdge i j ∈ u)
    (hf : (fun _ : HCInput v => false) ∈ u) (ht : (fun _ : HCInput v => true) ∈ u) :
    hcBuild u (v * v + (v * v + ((v * v + v * (v + 1)) * cuts.length + (v + v + cuts.length))))
      (fun w => hcFold false (hcTests cuts) ∈ w) := by
  refine hcBuildBind (hcBuildKeep (hcBuildRows he hf)) ?_
  intro w hw
  refine hcBuildBind (hcBuildKeep (hcBuildCols (fun i j => hw.2 _ (he i j)) (hw.2 _ hf))) ?_
  intro z hz
  refine hcBuildBind (hcBuildKeep (hcBuildBatch (u := z) cuts hcCut _ (fun y hy S _ =>
    hcBuildCut S (fun i j => hy _ (hz.2 _ (hw.2 _ (he i j))))
      (hy _ (hz.2 _ (hw.2 _ hf))) (hy _ (hz.2 _ (hw.2 _ ht)))))) ?_
  intro y hy
  rw [← hcTests_length cuts]
  refine hcBuildFold false _ (fun p hp => ?_) (hy.2 _ (hz.2 _ (hw.2 _ ht)))
  simp only [hcTests, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hy.2 _ (hz.2 _ (hw.1 i))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hy.2 _ (hz.1 j)
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hp
    exact hy.1 S hS

/-- Compile row and column degree checks and Hall inequalities for the supplied cuts.
The initial constants are shared, as are all counting thresholds within each cut. -/
theorem exists_hallCircuit7719 (v : ℕ) (cuts : List (Finset (Fin v))) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 2 * (v + 1) ^ 2 * (cuts.length + 1) ∧
      ∀ x : Fin (v * v) → Bool, C.eval (List.ofFn x) = true ↔
        (∀ i, ∃ j, hcEdge i j x = true) ∧ (∀ j, ∃ i, hcEdge i j x = true) ∧
        (∀ S ∈ cuts, S.card ≤ (hcNeighbors x S).card) := by
  let u := List.ofFn (fun e : Fin (v * v) => fun x : HCInput v => x e)
  let B := v * v + (v * v + ((v * v + v * (v + 1)) * cuts.length + (v + v + cuts.length)))
  have h : hcBuild u (1 + (1 + B)) (fun w => hcFold false (hcTests cuts) ∈ w) := by
    refine hcBuildBind (hcBuildKeep (hcBuildConst (v := u) false)) ?_
    intro w hw
    refine hcBuildBind (hcBuildKeep (hcBuildConst (v := w) true)) ?_
    intro z hz
    exact hcBuildTests cuts (fun i j => hz.2 _ (hw.2 _ (hcEdge_mem i j))) (hz.2 _ hw.1) hz.1
  have bound : 1 + (1 + B) ≤ 2 * (v + 1)^2 * (cuts.length + 1) := by
    calc
      1 + (1 + B) = (2*v*v + 2*v + 2) + (2*v*v + v + 1) * cuts.length := by dsimp [B]; ring
      _ ≤ 2 * (v + 1)^2 + 2 * (v + 1)^2 * cuts.length := by
        apply Nat.add_le_add
        · nlinarith
        · exact Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  obtain ⟨C, hmono, hsize, heval⟩ := hcBuildCircuit (hcBuildWeaken h bound)
  exact ⟨C, hmono, hsize, fun x => by rw [heval]; exact hcTests_iff cuts x⟩

end HallCircuit7719

private theorem cutPowAux (r n : ℕ) : r ^ n * (r + n + 1) ≤ (r + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      r ^ (n + 1) * (r + (n + 1) + 1) = r ^ n * (r * (r + (n + 1) + 1)) := by
        rw [pow_succ, Nat.mul_assoc]
      _ ≤ r ^ n * ((r + n + 1) * (r + 1)) := by
        apply Nat.mul_le_mul_left
        nlinarith
      _ = (r ^ n * (r + n + 1)) * (r + 1) := by rw [Nat.mul_assoc]
      _ ≤ (r + 1) ^ (n + 1) * (r + 1) := Nat.mul_le_mul_right _ ih
      _ = (r + 1) ^ (n + 1 + 1) := (pow_succ (r + 1) (n + 1)).symm

-- One block of s choices misses a class occupying at least 1/s of the samples
-- in at most half of all cases. The inequality is entirely in ℕ.
private theorem cutPowerHalf (s t : ℕ) (hs : 0 < s) :
    2 * (s * t - t) ^ s ≤ (s * t) ^ s := by
  cases s with
  | zero => omega
  | succ r =>
    have hr : 2 * r ^ (r + 1) ≤ (r + 1) ^ (r + 1) := calc
      _ = r ^ r * (2 * r) := by rw [pow_succ]; ring
      _ ≤ r ^ r * (r + r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := cutPowAux r r
    have hsub : (r + 1) * t - t = r * t := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
    change 2 * ((r + 1) * t - t) ^ (r + 1) ≤ ((r + 1) * t) ^ (r + 1)
    rw [hsub, mul_pow, mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hr

private def cutSupport {v : ℕ} (p : Fin v → Option Bool) : Finset (Fin v) :=
  Finset.univ.filter fun i => p i ≠ none

private def cutFits {v : ℕ} (p : Fin v → Option Bool) (c : Fin v → Bool) : Prop :=
  ∀ i b, p i = some b → c i = b

private theorem cutBadCard {v k n : ℕ} (p : Fin v → Option Bool) (hp : (cutSupport p).card ≤ k) :
    Nat.card {cs : Fin n → Fin v → Bool // ∀ j, ¬ cutFits p (cs j)} ≤
      (2 ^ v - 2 ^ (v - k)) ^ n := by
  classical
  let S := cutSupport p
  let U := {i : Fin v // p i = none}
  let Good := {c : Fin v → Bool // cutFits p c}
  let Bad := {c : Fin v → Bool // ¬ cutFits p c}
  have hU : Nat.card U = v - S.card := calc
    _ = (Sᶜ).card := Nat.subtype_card (Sᶜ) (by intro i; simp [S, cutSupport])
    _ = _ := by simp [Finset.card_compl]
  let extend : (U → Bool) → Good := fun f =>
    ⟨fun i => if h : p i = none then f ⟨i, h⟩ else (p i).getD false, by
      intro i b hi
      simp [hi]⟩
  have hExtend : Function.Injective extend := by
    intro f g h
    funext i
    have hi := congrArg (fun c : Good => c.val i.val) h
    simpa [extend, i.property] using hi
  have hGood : 2 ^ (v - k) ≤ Nat.card Good := calc
    _ ≤ 2 ^ (v - S.card) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hp v)
    _ = Nat.card (U → Bool) := by
      simp only [Nat.card_fun, hU, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    _ ≤ _ := Nat.card_le_card_of_injective extend hExtend
  have hSum : Nat.card Good + Nat.card Bad = 2 ^ v := by
    simpa only [Nat.card_sum, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
        Nat.card_congr (Equiv.sumCompl (cutFits p))
  have hBad : Nat.card Bad ≤ 2 ^ v - 2 ^ (v - k) := by omega
  let pack : {cs : Fin n → Fin v → Bool // ∀ j, ¬ cutFits p (cs j)} → (Fin n → Bad) :=
    fun cs j => ⟨cs.val j, cs.property j⟩
  calc
    _ ≤ Nat.card (Fin n → Bad) := Nat.card_le_card_of_injective pack (by
      intro a b h
      apply Subtype.ext
      funext j
      exact congrArg (fun z : Fin n → Bad => (z j).val) h)
    _ = Nat.card Bad ^ n := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ _ := Nat.pow_le_pow_left hBad _

-- Count all lists which miss some eligible pattern, using a
-- surjection from pairs (missed pattern, list missing it).
private theorem universalCuts (v k : ℕ) (hk : k ≤ v) :
    ∃ n : ℕ, n ≤ (2 * v + 1) * 2 ^ k ∧ ∃ cuts : Fin n → Fin v → Bool,
      ∀ (E : Finset (Fin v)), E.card ≤ k → ∀ a : Fin v → Bool,
        ∃ j : Fin n, ∀ i ∈ E, cuts j i = a i := by
  classical
  let block : ℕ := 2 ^ k
  let blocks : ℕ := 2 * v + 1
  let len := block * blocks
  let total : ℕ := 2 ^ v
  let good : ℕ := 2 ^ (v - k)
  let bound := (total - good) ^ len
  have hTotal : total = block * good := by
    dsimp only [total, block, good]
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hHalf : 2 * (total - good) ^ block ≤ total ^ block := by
    rw [hTotal]
    exact cutPowerHalf block good (by dsimp only [block]; positivity)
  have hTwice : 2 ^ blocks * bound ≤ total ^ len := calc
    _ = (2 * (total - good) ^ block) ^ blocks := by
      simp only [bound, len, pow_mul, mul_pow]
    _ ≤ (total ^ block) ^ blocks := Nat.pow_le_pow_left hHalf _
    _ = _ := by simp only [len, pow_mul]
  have hThree : 3 ^ v ≤ 2 ^ (2 * v) := calc
    3 ^ v ≤ 4 ^ v := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [pow_mul]; rfl
  have hMany : 2 * (3 ^ v * bound) ≤ total ^ len := calc
    _ = (2 * 3 ^ v) * bound := by rw [Nat.mul_assoc]
    _ ≤ (2 * 2 ^ (2 * v)) * bound := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hThree)
    _ = 2 ^ blocks * bound := by simp only [blocks, pow_succ]; ac_rfl
    _ ≤ _ := hTwice
  have hPos : 0 < total ^ len := by dsimp only [total]; positivity
  have hStrict : 3 ^ v * bound < total ^ len := by omega
  let Pat := {p : Fin v → Option Bool // (cutSupport p).card ≤ k}
  let Choices := Fin len → Fin v → Bool
  let Miss (p : Pat) := {cs : Choices // ∀ j, ¬ cutFits p.val (cs j)}
  let Obstruction := Σ p : Pat, Miss p
  letI : Fintype Pat := Fintype.ofFinite Pat
  have hPat : Nat.card Pat ≤ 3 ^ v := calc
    _ ≤ Nat.card (Fin v → Option Bool) :=
      Nat.card_le_card_of_injective (fun p : Pat => p.val) Subtype.coe_injective
    _ = _ := by simp only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Option Bool),
      Fintype.card_option, Fintype.card_bool]
  have hChoices : Nat.card Choices = total ^ len := by
    simp only [Choices, total, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have hObstruction : Nat.card Obstruction ≤ 3 ^ v * bound := calc
    _ = ∑ p : Pat, Nat.card (Miss p) := Nat.card_sigma
    _ ≤ ∑ _p : Pat, bound := Finset.sum_le_sum (fun p _ => cutBadCard p.val p.property)
    _ = Nat.card Pat * bound := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hPat
  have hExists : ∃ cs : Choices, ∀ p : Pat, ∃ j, cutFits p.val (cs j) := by
    by_contra hn
    have hsurj : Function.Surjective (fun z : Obstruction => z.2.val) := by
      intro cs
      have hnot : ¬ ∀ p : Pat, ∃ j, cutFits p.val (cs j) := fun h => hn ⟨cs, h⟩
      obtain ⟨p, hp⟩ := not_forall.mp hnot
      exact ⟨⟨p, ⟨cs, fun j hj => hp ⟨j, hj⟩⟩⟩, rfl⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    rw [hChoices] at hle
    exact (not_le_of_gt hStrict) (hle.trans hObstruction)
  obtain ⟨cs, hcs⟩ := hExists
  refine ⟨len, Nat.le_of_eq (Nat.mul_comm _ _), cs, ?_⟩
  intro E hE a
  let p : Fin v → Option Bool := fun i => if i ∈ E then some (a i) else none
  have hp : cutSupport p = E := by
    ext i
    by_cases hi : i ∈ E <;> simp [cutSupport, p, hi]
  obtain ⟨j, hj⟩ := hcs ⟨p, by simpa only [hp] using hE⟩
  exact ⟨j, fun i hi => hj i (a i) (by simp [p, hi])⟩

private theorem sizeBudget7719 {v k l : ℕ} (h : l ≤ (2*v+1) * 2^k) :
    2 * (v+1)^2 * (l+1) ≤ 8 * (v+1)^4 * 2^k := by
  calc
    _ ≤ 2 * (v+1)^2 * ((2*v+2) * 2^k) := by
      apply Nat.mul_le_mul_left
      calc
        l + 1 ≤ (2*v+1)*2^k + 1 := Nat.succ_le_succ h
        _ ≤ (2*v+1)*2^k + 2^k := by
          exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
        _ = (2*v+2)*2^k := by ring
    _ = 4 * (v+1)^3 * 2^k := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      calc
        4 * (v+1)^3 = (v+1)^3 * 4 := by ring
        _ ≤ (v+1)^3 * (8 * (v+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

private theorem cutList7719 (v W : ℕ) :
    ∃ cuts : List (Finset (Fin v)), cuts.length ≤ (2*v+1)*2^(min v (3*W)) ∧
      ∀ E : Finset (Fin v), E.card ≤ 3*W → ∀ S : Finset (Fin v),
        ∃ T ∈ cuts, ∀ i ∈ E, i ∈ S ↔ i ∈ T := by
  classical
  obtain ⟨n, hn, f, hf⟩ := universalCuts v (min v (3*W)) (min_le_left _ _)
  let cut (j : Fin n) : Finset (Fin v) := Finset.univ.filter (fun i => f j i = true)
  refine ⟨List.ofFn cut, by simpa using hn, ?_⟩
  intro E hE S
  have hEv : E.card ≤ v := by simpa using Finset.card_le_univ E
  obtain ⟨j,hj⟩ := hf E (le_min hEv hE) (fun i => decide (i ∈ S))
  refine ⟨cut j, List.mem_ofFn.mpr ⟨j,rfl⟩, ?_⟩
  intro i hi
  simp [cut, hj i hi]

private theorem main7719 :
    ∀ (v W : ℕ), ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 * (v + 1) ^ 4 * 2 ^ min v (3 * W) ∧ ∀ x : Fin (v * v) → Bool, v ≤ (Finset.univ.filter (fun e : Fin (v * v) => x e = true)).card → (Finset.univ.filter (fun e : Fin (v * v) => x e = true)).card ≤ v + W → (C.eval (List.ofFn x) = true ↔ ∃ π : Equiv.Perm (Fin v), ∀ u : Fin v, (List.ofFn x).getD (u.val * v + (π u).val) false = true) := by
  classical
  intro v W
  obtain ⟨cuts,hc,hu⟩ := cutList7719 v W
  obtain ⟨C, hmono, hsize, heval⟩ := exists_hallCircuit7719 v cuts
  refine ⟨C, hmono, hsize.trans (sizeBudget7719 hc), ?_⟩
  intro x _ hx
  simp only [edge7719_getD]
  rw [heval]
  change ((∀ i, ∃ j, edge7719 x i j = true) ∧
    (∀ j, ∃ i, edge7719 x i j = true) ∧
    (∀ S ∈ cuts, S.card ≤ (rowNeighbors (edge7719 x) S).card)) ↔ _
  constructor
  · rintro ⟨hrow,hcol,hcuts⟩
    obtain ⟨E,hE,hisol⟩ := exceptionalRows (edge7719 x) W hrow hcol
      ((edge7719_count x).le.trans hx)
    apply (hall7719 (edge7719 x)).mp
    intro S
    obtain ⟨T,hT,hag⟩ := hu E hE S
    exact hall_of_agree_on_exceptional (edge7719 x) E S T hisol hag (hcuts T hT)
  · rintro ⟨π,hπ⟩
    refine ⟨fun i => ⟨π i,hπ i⟩, fun j => ⟨π.symm j,?_⟩, ?_⟩
    · simpa using hπ (π.symm j)
    · intro S _
      exact (hall7719 (edge7719 x)).mpr ⟨π,hπ⟩ S

end PEqualNP.Outside.L_lib_7719

theorem PEqualNP.Outside.L_lib_7719 :
    ∀ (v W : ℕ), ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 * (v + 1) ^ 4 * 2 ^ min v (3 * W) ∧ ∀ x : Fin (v * v) → Bool, v ≤ (Finset.univ.filter (fun e : Fin (v * v) => x e = true)).card → (Finset.univ.filter (fun e : Fin (v * v) => x e = true)).card ≤ v + W → (C.eval (List.ofFn x) = true ↔ ∃ π : Equiv.Perm (Fin v), ∀ u : Fin v, (List.ofFn x).getD (u.val * v + (π u).val) false = true) :=
  PEqualNP.Outside.L_lib_7719.main7719
