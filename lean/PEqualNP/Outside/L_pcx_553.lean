import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_553

theorem weighted_ring_bound {β : Type*} [DecidableEq β]
    (v : Finset β → ℕ)
    (hadd : ∀ X Y : Finset β, X ⊆ Y → v (Y \ X) + v X = v Y)
    (m : ℕ) (hm : 0 < m) :
    ∀ (s k : ℕ) (R : Finset (Finset β)), R.card ≤ s →
      (∀ X ∈ R, ∀ Y ∈ R, X ∪ Y ∈ R) → (∀ X ∈ R, ∀ Y ∈ R, X ∩ Y ∈ R) →
      (∀ X ∈ R, ∀ Y ∈ R, X ⊂ Y → m ≤ v (Y \ X)) →
      (∀ X ∈ R, ∀ Y ∈ R, X ⊆ Y → v (Y \ X) ≤ k) → R.card ≤ 2 ^ (k / m) := by
  intro s
  induction s with
  | zero =>
    intro k R hR _ _ _ _
    have : 0 < 2 ^ (k / m) := Nat.two_pow_pos _
    omega
  | succ s ih =>
    intro k R hR hU hI hS hK
    by_cases h1 : R.card ≤ 1
    · exact h1.trans Nat.one_le_two_pow
    push Not at h1
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨X0, hX0, hmin0⟩ := Finset.exists_min_image R Finset.card hne
    have hbot : ∀ Y ∈ R, X0 ⊆ Y := by
      intro Y hY
      have h := hmin0 _ (hI X0 hX0 Y hY)
      have : X0 ∩ Y = X0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h
      rw [← this]
      exact Finset.inter_subset_right
    have hne' : (R.erase X0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hX0]
      omega
    obtain ⟨X1, hX1', hmin1⟩ := Finset.exists_min_image (R.erase X0) Finset.card hne'
    have hX1 : X1 ∈ R := Finset.mem_of_mem_erase hX1'
    have hX10 : X1 ≠ X0 := Finset.ne_of_mem_erase hX1'
    have h01s : X0 ⊆ X1 := hbot X1 hX1
    have h01 : X0 ⊂ X1 := Finset.ssubset_iff_subset_ne.mpr ⟨h01s, hX10.symm⟩
    have hsplit : ∀ Y ∈ R, ¬ X1 ⊆ Y → Y ∩ X1 = X0 := by
      intro Y hY hn
      by_contra hc
      have hm1 := hmin1 _ (Finset.mem_erase.mpr ⟨hc, hI Y hY X1 hX1⟩)
      have : Y ∩ X1 = X1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hm1
      apply hn
      rw [← this]
      exact Finset.inter_subset_left
    have hcard := Finset.card_filter_add_card_filter_not (s := R) (fun Y => X1 ⊆ Y)
    have h01c : (R.filter (fun Y => ¬ X1 ⊆ Y)).card ≤ (R.filter (fun Y => X1 ⊆ Y)).card := by
      apply Finset.card_le_card_of_injOn (fun Y => Y ∪ X1)
      · intro Y hY
        rw [Finset.mem_coe, Finset.mem_filter] at hY
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hU Y hY.1 X1 hX1, Finset.subset_union_right⟩
      · intro Y hY Y' hY' heq
        rw [Finset.mem_coe, Finset.mem_filter] at hY hY'
        have e1 := hsplit Y hY.1 hY.2
        have e2 := hsplit Y' hY'.1 hY'.2
        have heq' : Y ∪ X1 = Y' ∪ X1 := heq
        ext v
        by_cases hv : v ∈ X1
        · have a1 : v ∈ Y ∩ X1 ↔ v ∈ Y' ∩ X1 := by rw [e1, e2]
          simp only [Finset.mem_inter] at a1
          tauto
        · have a1 : v ∈ Y ∪ X1 ↔ v ∈ Y' ∪ X1 := by rw [heq']
          simp only [Finset.mem_union] at a1
          tauto
    have hlt : (R.filter (fun Y => X1 ⊆ Y)).card < R.card := by
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      refine ⟨X0, hX0, fun h => ?_⟩
      exact hX10 (Finset.Subset.antisymm h h01s)
    have hkm : m ≤ k := (hS X0 hX0 X1 hX1 h01).trans (hK X0 hX0 X1 hX1 h01s)
    have hIH := ih (k - m) (R.filter (fun Y => X1 ⊆ Y)) (by omega)
      (by
        intro X hX Y hY
        rw [Finset.mem_filter] at hX hY ⊢
        exact ⟨hU X hX.1 Y hY.1, hX.2.trans Finset.subset_union_left⟩)
      (by
        intro X hX Y hY
        rw [Finset.mem_filter] at hX hY ⊢
        exact ⟨hI X hX.1 Y hY.1, Finset.subset_inter hX.2 hY.2⟩)
      (by
        intro X hX Y hY hXY
        rw [Finset.mem_filter] at hX hY
        exact hS X hX.1 Y hY.1 hXY)
      (by
        intro X hX Y hY hXY
        rw [Finset.mem_filter] at hX hY
        have c1 := hadd X Y hXY
        have c2 := hadd X0 Y (hbot Y hY.1)
        have c3 := hadd X0 X1 h01s
        have c4 := hadd X1 X hX.2
        have c5 := hadd X Y hXY
        have c6 := hadd X0 X1 h01s
        have c7 := hK X0 hX0 Y hY.1 (hbot Y hY.1)
        have c8 := hS X0 hX0 X1 hX1 h01
        omega)
    rw [Nat.div_eq_sub_div hm hkm, pow_succ]
    omega


def flip {α : Type*} [DecidableEq α] (P X : Finset α) : Finset α :=
  (X \ P) ∪ (P \ X)

theorem mem_flip {α : Type*} [DecidableEq α] (P X : Finset α) (a : α) :
    a ∈ flip P X ↔ ¬ (a ∈ X ↔ a ∈ P) := by
  simp only [flip, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem flip_flip {α : Type*} [DecidableEq α] (P X : Finset α) :
    flip P (flip P X) = X := by
  ext a
  simp only [mem_flip]
  tauto

theorem flip_injective {α : Type*} [DecidableEq α] (P : Finset α) :
    Function.Injective (flip P) := by
  intro X Y h
  have := congrArg (flip P) h
  simpa only [flip_flip] using this

theorem flip_meet {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flip P (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) = flip P X ∩ flip P Y := by
  ext a
  simp only [mem_flip, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem flip_join {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flip P (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) = flip P X ∪ flip P Y := by
  ext a
  simp only [mem_flip, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem flip_diff {α : Type*} [DecidableEq α] (P X Y : Finset α)
    (h : flip P X ⊆ flip P Y) :
    flip P Y \ flip P X = (X \ Y) ∪ (Y \ X) := by
  ext a
  have ha := @h a
  simp only [mem_flip, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
  tauto

theorem sum_additive {α : Type*} [DecidableEq α] (w : α → ℕ)
    (X Y : Finset α) (h : X ⊆ Y) :
    (Y \ X).sum w + X.sum w = Y.sum w := by
  exact Finset.sum_sdiff h

theorem twisted_weighted_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (F : Finset (Finset α)) (w : α → ℕ) (m k : ℕ)
    (hm : 0 < m)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F)
    (hsmall : ∀ X ∈ F, ∀ Y ∈ F, flip P X ⊂ flip P Y →
      m ≤ ((X \ Y) ∪ (Y \ X)).sum w)
    (hlarge : ∀ X ∈ F, ∀ Y ∈ F,
      ((X \ Y) ∪ (Y \ X)).sum w ≤ k) :
    F.card ≤ 2 ^ (k / m) := by
  have hc : (F.image (flip P)).card = F.card := Finset.card_image_of_injective _ (flip_injective P)
  rw [← hc]
  apply weighted_ring_bound (fun S => S.sum w) (sum_additive w)
    m hm (F.image (flip P)).card k (F.image (flip P)) le_rfl
  · intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [← flip_join]
    exact Finset.mem_image_of_mem _ (hclosed A hA B hB).2
  · intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [← flip_meet]
    exact Finset.mem_image_of_mem _ (hclosed A hA B hB).1
  · intro X hX Y hY hXY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [flip_diff P A B (Finset.ssubset_iff_subset_ne.mp hXY).1]
    exact hsmall A hA B hB hXY
  · intro X hX Y hY hXY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    rw [flip_diff P A B hXY]
    exact hlarge A hA B hB

def moved {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun i => σ i ≠ τ i)

theorem moved_support {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    moved σ τ = (σ⁻¹ * τ).support := by
  ext i
  simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
  change (σ i ≠ τ i) ↔ (σ.symm (τ i) ≠ i)
  constructor
  · intro h he
    apply h
    have hh := congrArg σ he
    simpa using hh.symm
  · intro h he
    apply h
    rw [← he]
    exact σ.symm_apply_apply i

theorem moved_ge_two {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) (h : σ ≠ τ) : 2 ≤ (moved σ τ).card := by
  rw [moved_support]
  apply Equiv.Perm.two_le_card_support_of_ne_one
  intro he
  apply h
  exact inv_mul_eq_one.mp he

theorem moved_two_sign_ne {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) (h : (moved σ τ).card = 2) :
    Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
  rw [moved_support] at h
  have hs := (Equiv.Perm.card_support_eq_two.mp h).sign_eq
  intro he
  have h1 : Equiv.Perm.sign (σ⁻¹ * τ) = 1 := by
    rw [map_mul, map_inv, he, inv_mul_cancel]
  rw [h1] at hs
  norm_num at hs

def graph {α : Type*} [DecidableEq α] (A : Finset α) (σ : Equiv.Perm α) :
    Finset (Option (α × α)) := A.image (fun i => some (i, σ i))

theorem mem_graph {α : Type*} [DecidableEq α] (A : Finset α) (σ : Equiv.Perm α) (i j : α) :
    some (i,j) ∈ graph A σ ↔ i ∈ A ∧ σ i = j := by
  simp [graph, Prod.mk.injEq]

theorem none_not_graph {α : Type*} [DecidableEq α] (A : Finset α) (σ : Equiv.Perm α) :
    none ∉ graph A σ := by
  simp [graph]

theorem graph_sum {α : Type*} [DecidableEq α] (A : Finset α) (σ : Equiv.Perm α)
    (w : Option (α × α) → ℕ) :
    (graph A σ).sum w = A.sum (fun i => w (some (i, σ i))) := by
  apply Finset.sum_image
  intro i hi j hj he
  exact congrArg Prod.fst (Option.some.inj he)

theorem graph_disjoint {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    Disjoint (graph (moved σ τ) σ) (graph (moved σ τ) τ) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  cases x with
  | none => exact none_not_graph _ _ hx
  | some c =>
    obtain ⟨hm, he⟩ := (mem_graph _ _ _ _).mp hx
    have ht := ((mem_graph _ _ _ _).mp hy).2
    have hn := (Finset.mem_filter.mp hm).2
    exact hn (he.trans ht.symm)

theorem sign_bit_ne {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    (Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ) ↔
      ¬ (Equiv.Perm.sign σ = -1 ↔ Equiv.Perm.sign τ = -1) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h' <;> simp [h,h']

theorem legal_delta_sum {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Finset (Option (α × α))) (σ τ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ τ i = j)
    (hXs : none ∈ X ↔ Equiv.Perm.sign σ = -1)
    (hYs : none ∈ Y ↔ Equiv.Perm.sign τ = -1)
    (w : Option (α × α) → ℕ) :
    ((X \ Y) ∪ (Y \ X)).sum w =
      (moved σ τ).sum (fun i => w (some (i, σ i)) + w (some (i, τ i))) +
      if Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ then w none else 0 := by
  classical
  let S : Finset (Option (α × α)) :=
    if Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ then {none} else ∅
  have hS : ∀ x, x ∈ S ↔ x = none ∧ Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
    intro x
    simp only [S]
    split_ifs <;> simp_all
  have hD : (X \ Y) ∪ (Y \ X) =
      (graph (moved σ τ) σ ∪ graph (moved σ τ) τ) ∪ S := by
    ext x
    cases x with
    | none =>
      simp only [Finset.mem_union, Finset.mem_sdiff, hXs, hYs, hS, none_not_graph,
        false_or, true_and, sign_bit_ne]
      tauto
    | some c =>
      rcases c with ⟨i,j⟩
      simp only [Finset.mem_union, Finset.mem_sdiff, hX, hY, mem_graph, hS,
        Option.some_ne_none, false_and, or_false, moved, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h,h'⟩ | ⟨h,h'⟩)
        · exact Or.inl ⟨fun e => h' (e.symm.trans h), h⟩
        · exact Or.inr ⟨fun e => h' (e.trans h), h⟩
      · rintro (⟨h,h'⟩ | ⟨h,h'⟩)
        · exact Or.inl ⟨h',fun e => h (h'.trans e.symm)⟩
        · exact Or.inr ⟨h',fun e => h (e.trans h'.symm)⟩
  have hdis : Disjoint (graph (moved σ τ) σ ∪ graph (moved σ τ) τ) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨rfl,_⟩ := (hS x).mp hs
    rcases Finset.mem_union.mp hx with h | h
    · exact none_not_graph _ _ h
    · exact none_not_graph _ _ h
  rw [hD, Finset.sum_union hdis, Finset.sum_union (graph_disjoint σ τ),
    graph_sum, graph_sum, ← Finset.sum_add_distrib]
  congr 1
  dsimp only [S]
  split_ifs <;> simp

def Legal {α : Type*} [Fintype α] [DecidableEq α] (X : Finset (Option (α × α))) : Prop :=
  ∃ σ : Equiv.Perm α, (∀ i j, some (i,j) ∈ X ↔ σ i = j) ∧
    (none ∈ X ↔ Equiv.Perm.sign σ = -1)

theorem board_eq {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Finset (Option (α × α))) (σ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ σ i = j)
    (hXs : none ∈ X ↔ Equiv.Perm.sign σ = -1)
    (hYs : none ∈ Y ↔ Equiv.Perm.sign σ = -1) : X = Y := by
  ext x
  cases x with
  | none => exact hXs.trans hYs.symm
  | some c => exact (hX c.1 c.2).trans (hY c.1 c.2).symm

def signWeight {α : Type*} (a : Option (α × α)) : ℕ :=
  match a with | none => 2 | some _ => 1

theorem sign_distance {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Finset (Option (α × α))) (σ τ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ τ i = j)
    (hXs : none ∈ X ↔ Equiv.Perm.sign σ = -1)
    (hYs : none ∈ Y ↔ Equiv.Perm.sign τ = -1) :
    ((X \ Y) ∪ (Y \ X)).sum signWeight =
      2 * (moved σ τ).card + if Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ then 2 else 0 := by
  rw [legal_delta_sum X Y σ τ hX hY hXs hYs]
  simp [signWeight, Nat.mul_comm]

theorem sign_upper_bound {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset (Option (α × α))) (F : Finset (Finset (Option (α × α))))
    (hlegal : ∀ X ∈ F, Legal X)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) :
    F.card ≤ 2 ^ ((Fintype.card α + 1) / 3) := by
  have h := twisted_weighted_bound P F signWeight 6 (2 * Fintype.card α + 2)
    (by omega) hclosed ?_ ?_
  · convert h using 1
    congr 1
    omega
  · intro X hX Y hY hXY
    obtain ⟨σ, hx, hxs⟩ := hlegal X hX
    obtain ⟨τ, hy, hys⟩ := hlegal Y hY
    have hne : σ ≠ τ := by
      intro e
      subst τ
      have he := board_eq X Y σ hx hy hxs hys
      exact (Finset.ssubset_iff_subset_ne.mp hXY).2 (congrArg (flip P) he)
    have hd := moved_ge_two σ τ hne
    rw [sign_distance X Y σ τ hx hy hxs hys]
    by_cases htwo : (moved σ τ).card = 2
    · rw [if_pos (moved_two_sign_ne σ τ htwo)]
      omega
    · split_ifs <;> omega
  · intro X hX Y hY
    obtain ⟨σ, hx, hxs⟩ := hlegal X hX
    obtain ⟨τ, hy, hys⟩ := hlegal Y hY
    rw [sign_distance X Y σ τ hx hy hxs hys]
    have hd := (moved σ τ).card_le_univ
    split_ifs <;> omega

theorem moved_image_subset {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    (moved σ τ).image σ ⊆ (moved σ τ).image τ := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  refine Finset.mem_image.mpr ⟨τ.symm (σ i), ?_, τ.apply_symm_apply (σ i)⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  have hk : τ.symm (σ i) = i := σ.injective (he.trans (τ.apply_symm_apply (σ i)))
  have he' : σ i = τ i := by simpa only [hk] using he
  exact (Finset.mem_filter.mp hi).2 he'

theorem moved_symm {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    moved σ τ = moved τ σ := by
  ext i
  simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]

theorem moved_image_eq {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    (moved σ τ).image σ = (moved σ τ).image τ := by
  apply Finset.Subset.antisymm (moved_image_subset σ τ)
  rw [moved_symm σ τ]
  exact moved_image_subset τ σ

theorem filter_image_card {α : Type*} [DecidableEq α] (D T : Finset α) (σ : Equiv.Perm α) :
    (D.filter (fun i => σ i ∈ T)).card = ((D.image σ).filter (fun j => j ∈ T)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ σ.injective]

theorem comparable_colors {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset (Option (α × α))) (σ τ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ τ i = j)
    (hsub : flip P X ⊆ flip P Y) (i : α) (hi : i ∈ moved σ τ) :
    some (i,σ i) ∈ P ∧ some (i,τ i) ∉ P := by
  have hn := (Finset.mem_filter.mp hi).2
  have h1 := @hsub (some (i,σ i))
  have h2 := @hsub (some (i,τ i))
  simp only [mem_flip, hX, hY] at h1 h2
  constructor <;> tauto

theorem three_hits_exception {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset (Option (α × α))) (σ τ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ τ i = j)
    (hsub : flip P X ⊆ flip P Y)
    (R C U T : Finset α)
    (hnear : ∀ i, i ∉ R → ∀ j, j ∉ C → (some (i,j) ∈ P ↔ (i ∈ U ↔ j ∈ T)))
    (hthree : (moved σ τ).card = 3) :
    0 < ((moved σ τ).filter (fun i => i ∈ R)).card +
      (((moved σ τ).image σ).filter (fun j => j ∈ C)).card := by
  classical
  by_contra hn
  have hzero : ((moved σ τ).filter (fun i => i ∈ R)).card = 0 ∧
      (((moved σ τ).image σ).filter (fun j => j ∈ C)).card = 0 := by omega
  have hR : ∀ i ∈ moved σ τ, i ∉ R := by
    intro i hi hir
    have hp : 0 < ((moved σ τ).filter (fun i => i ∈ R)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,hir⟩⟩
    omega
  have hC : ∀ j ∈ (moved σ τ).image σ, j ∉ C := by
    intro j hj hjc
    have hp : 0 < (((moved σ τ).image σ).filter (fun j => j ∈ C)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,hjc⟩⟩
    omega
  have hcol : ∀ i ∈ moved σ τ,
      (σ i ∈ T ↔ i ∈ U) ∧ (τ i ∈ T ↔ i ∉ U) := by
    intro i hi
    have hcσ := hC (σ i) (Finset.mem_image_of_mem σ hi)
    have hcτ := hC (τ i) (by rw [moved_image_eq σ τ]; exact Finset.mem_image_of_mem τ hi)
    have h1 := hnear i (hR i hi) (σ i) hcσ
    have h2 := hnear i (hR i hi) (τ i) hcτ
    have h3 := comparable_colors P X Y σ τ hX hY hsub i hi
    tauto
  have he1 : (moved σ τ).filter (fun i => σ i ∈ T) =
      (moved σ τ).filter (fun i => i ∈ U) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : i ∈ moved σ τ
    · exact and_congr_right (fun _ => (hcol i hi).1)
    · simp [hi]
  have he2 : (moved σ τ).filter (fun i => τ i ∈ T) =
      (moved σ τ).filter (fun i => i ∉ U) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : i ∈ moved σ τ
    · exact and_congr_right (fun _ => (hcol i hi).2)
    · simp [hi]
  have heq : ((moved σ τ).filter (fun i => σ i ∈ T)).card =
      ((moved σ τ).filter (fun i => τ i ∈ T)).card := by
    rw [filter_image_card, filter_image_card, moved_image_eq σ τ]
  rw [he1,he2] at heq
  have hc := Finset.card_filter_add_card_filter_not (s := moved σ τ) (fun i => i ∈ U)
  omega

def exceptionWeight {α : Type*} [DecidableEq α] (R C : Finset α) (a : Option (α × α)) : ℕ :=
  match a with
  | none => 4
  | some (i,j) => 1 + (if i ∈ R then 1 else 0) + (if j ∈ C then 1 else 0)

theorem exception_distance {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Finset (Option (α × α))) (σ τ : Equiv.Perm α)
    (hX : ∀ i j, some (i,j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, some (i,j) ∈ Y ↔ τ i = j)
    (hXs : none ∈ X ↔ Equiv.Perm.sign σ = -1)
    (hYs : none ∈ Y ↔ Equiv.Perm.sign τ = -1) (R C : Finset α) :
    ((X \ Y) ∪ (Y \ X)).sum (exceptionWeight R C) =
      2 * (moved σ τ).card + 2 * ((moved σ τ).filter (fun i => i ∈ R)).card +
      2 * (((moved σ τ).image σ).filter (fun j => j ∈ C)).card +
      if Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ then 4 else 0 := by
  rw [legal_delta_sum X Y σ τ hX hY hXs hYs]
  simp only [exceptionWeight, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_boole, smul_eq_mul, mul_one, Nat.cast_id]
  rw [filter_image_card, filter_image_card, moved_image_eq σ τ]
  omega

theorem exception_upper_bound {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset (Option (α × α))) (F : Finset (Finset (Option (α × α))))
    (hlegal : ∀ X ∈ F, Legal X)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F)
    (s : ℕ) (R C U T : Finset α) (hsize : R.card + C.card ≤ s)
    (hnear : ∀ i, i ∉ R → ∀ j, j ∉ C → (some (i,j) ∈ P ↔ (i ∈ U ↔ j ∈ T))) :
    F.card ≤ 2 ^ ((Fintype.card α + s + 2) / 4) := by
  have h := twisted_weighted_bound P F (exceptionWeight R C) 8
    (2 * Fintype.card α + 2 * s + 4) (by omega) hclosed ?_ ?_
  · convert h using 1
    congr 1
    omega
  · intro X hX Y hY hXY
    obtain ⟨σ, hx, hxs⟩ := hlegal X hX
    obtain ⟨τ, hy, hys⟩ := hlegal Y hY
    have hne : σ ≠ τ := by
      intro e
      subst τ
      have he := board_eq X Y σ hx hy hxs hys
      exact (Finset.ssubset_iff_subset_ne.mp hXY).2 (congrArg (flip P) he)
    have hd := moved_ge_two σ τ hne
    rw [exception_distance X Y σ τ hx hy hxs hys R C]
    by_cases htwo : (moved σ τ).card = 2
    · rw [ite_eq_left (moved_two_sign_ne σ τ htwo)]
      omega
    by_cases hthree : (moved σ τ).card = 3
    · have hh := three_hits_exception P X Y σ τ hx hy
        (Finset.ssubset_iff_subset_ne.mp hXY).1 R C U T hnear hthree
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro X hX Y hY
    obtain ⟨σ, hx, hxs⟩ := hlegal X hX
    obtain ⟨τ, hy, hys⟩ := hlegal Y hY
    rw [exception_distance X Y σ τ hx hy hxs hys R C]
    have hd := (moved σ τ).card_le_univ
    have hr : ((moved σ τ).filter (fun i => i ∈ R)).card ≤ R.card :=
      Finset.card_le_card (by intro i hi; exact (Finset.mem_filter.mp hi).2)
    have hc : (((moved σ τ).image σ).filter (fun j => j ∈ C)).card ≤ C.card :=
      Finset.card_le_card (by intro j hj; exact (Finset.mem_filter.mp hj).2)
    split_ifs <;> omega

end PEqualNP.Outside.L_pcx_553

namespace PEqualNP.Outside.L_pcx_553

abbrev BlockSpace (q r l : ℕ) :=
  Fin 2 ⊕ ((Fin q × Fin 3) ⊕ ((Fin r × (Fin 2 × Fin 2)) ⊕ Fin l))

abbrev BlockBits (q r : ℕ) := Bool × ((Fin q → Bool) × (Fin r → Bool))

def bTwo (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else 1

def bThree (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then finRotate 3 else 1

def bFour (b : Bool) : Equiv.Perm (Fin 2 × Fin 2) :=
  Equiv.prodCongrRight (fun _ => bTwo b)

def blockPerm {q r l : ℕ} (b : BlockBits q r) : Equiv.Perm (BlockSpace q r l) :=
  Equiv.sumCongr (bTwo b.1)
    (Equiv.sumCongr (Equiv.prodCongrRight (fun i => bThree (b.2.1 i)))
      (Equiv.sumCongr (Equiv.prodCongrRight (fun i => bFour (b.2.2 i))) (Equiv.refl _)))

def blockBit {q r l : ℕ} (b : BlockBits q r) : BlockSpace q r l → Bool
  | Sum.inl _ => b.1
  | Sum.inr (Sum.inl (i,_)) => b.2.1 i
  | Sum.inr (Sum.inr (Sum.inl (i,_))) => b.2.2 i
  | Sum.inr (Sum.inr (Sum.inr _)) => false

def allBits (q r : ℕ) : BlockBits q r := (true, (fun _ => true), (fun _ => true))

def blockNext {q r l : ℕ} : BlockSpace q r l → BlockSpace q r l := blockPerm (allBits q r)

def blockActive {q r l : ℕ} : BlockSpace q r l → Prop
  | Sum.inr (Sum.inr (Sum.inr _)) => False
  | _ => True

def blockColor {q r l : ℕ} : BlockSpace q r l → Prop
  | Sum.inl i => i = 1
  | Sum.inr (Sum.inl (_,i)) => i = 1
  | Sum.inr (Sum.inr (Sum.inl (_,(_,i)))) => i = 1
  | Sum.inr (Sum.inr (Sum.inr _)) => False

def exceptionalRows (q r l : ℕ) : Finset (BlockSpace q r l) :=
  Finset.univ.image (fun i => Sum.inr (Sum.inl (i, (2 : Fin 3))))

def blockMaskRel {q r l : ℕ} (x y : BlockSpace q r l) : Prop :=
  if x ∈ exceptionalRows q r l then x = y else (blockColor x ↔ blockColor y)

theorem bTwo_sign (b : Bool) : Equiv.Perm.sign (bTwo b) = if b then -1 else 1 := by
  cases b <;> simp [bTwo, Equiv.Perm.sign_swap]

theorem bThree_sign (b : Bool) : Equiv.Perm.sign (bThree b) = 1 := by
  cases b <;> simp [bThree, sign_finRotate]

theorem bFour_sign (b : Bool) : Equiv.Perm.sign (bFour b) = 1 := by
  rw [bFour, Equiv.Perm.sign_prodCongrRight]
  simp only [bTwo_sign]
  cases b <;> norm_num

theorem blockPerm_sign {q r l : ℕ} (b : BlockBits q r) :
    Equiv.Perm.sign (blockPerm (l := l) b) = if b.1 then -1 else 1 := by
  simp only [blockPerm, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_prodCongrRight,
    bTwo_sign, bThree_sign, bFour_sign, Finset.prod_const_one, Equiv.Perm.sign_refl, mul_one]

theorem blockPerm_apply {q r l : ℕ} (b : BlockBits q r) (x : BlockSpace q r l) :
    blockPerm b x = if blockBit b x then blockNext x else x := by
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i
  · cases hb : b.1 <;> simp [blockPerm, blockBit, blockNext, allBits, bTwo, hb]
  · cases hb : b.2.1 i <;> simp [blockPerm, blockBit, blockNext, allBits, bThree, hb]
  · cases hb : b.2.2 i <;> simp [blockPerm, blockBit, blockNext, allBits, bFour, bTwo, hb]
  · simp [blockPerm, blockBit, blockNext, allBits]

theorem blockMask_diag {q r l : ℕ} (x : BlockSpace q r l) : blockMaskRel x x := by
  simp only [blockMaskRel]
  split_ifs <;> simp

theorem blockMask_next {q r l : ℕ} (x : BlockSpace q r l) (ha : blockActive x) :
    ¬ blockMaskRel x (blockNext x) := by
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i
  · fin_cases i <;> simp [blockMaskRel, exceptionalRows, blockColor, blockNext,
      blockPerm, allBits, bTwo]
  · fin_cases j <;> simp [blockMaskRel, exceptionalRows, blockColor, blockNext,
      blockPerm, allBits, bThree, finRotate] <;> decide
  · fin_cases k <;> simp [blockMaskRel, exceptionalRows, blockColor, blockNext,
      blockPerm, allBits, bFour, bTwo]
  · exact ha.elim

def bitsAnd {q r : ℕ} (b c : BlockBits q r) : BlockBits q r :=
  (b.1 && c.1, (fun i => b.2.1 i && c.2.1 i), (fun i => b.2.2 i && c.2.2 i))

def bitsOr {q r : ℕ} (b c : BlockBits q r) : BlockBits q r :=
  (b.1 || c.1, (fun i => b.2.1 i || c.2.1 i), (fun i => b.2.2 i || c.2.2 i))

theorem blockBit_and {q r l : ℕ} (b c : BlockBits q r) (x : BlockSpace q r l) :
    blockBit (bitsAnd b c) x = (blockBit b x && blockBit c x) := by
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i <;> rfl

theorem blockBit_or {q r l : ℕ} (b c : BlockBits q r) (x : BlockSpace q r l) :
    blockBit (bitsOr b c) x = (blockBit b x || blockBit c x) := by
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i <;> rfl

theorem switch_meet {α : Type*} (x z y : α) (p : α → Prop) (hx : p x) (hz : ¬ p z)
    (b c : Bool) :
    (if b && c then z else x) = y ↔
      ((((if b then z else x) = y ∧ (if c then z else x) = y) ∧ ¬ p y) ∨
      (((if b then z else x) = y ∨ (if c then z else x) = y) ∧ p y)) := by
  cases b <;> cases c <;> by_cases he : x = y <;> by_cases he' : z = y <;> simp_all

theorem switch_join {α : Type*} (x z y : α) (p : α → Prop) (hx : p x) (hz : ¬ p z)
    (b c : Bool) :
    (if b || c then z else x) = y ↔
      ((((if b then z else x) = y ∨ (if c then z else x) = y) ∧ ¬ p y) ∨
      (((if b then z else x) = y ∧ (if c then z else x) = y) ∧ p y)) := by
  cases b <;> cases c <;> by_cases he : x = y <;> by_cases he' : z = y <;> simp_all

theorem blockBit_inactive {q r l : ℕ} (b : BlockBits q r) (x : BlockSpace q r l)
    (hx : ¬ blockActive x) : blockBit b x = false := by
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i <;> simp_all [blockActive, blockBit]

theorem blockPerm_meet {q r l : ℕ} (b c : BlockBits q r) (x y : BlockSpace q r l) :
    blockPerm (bitsAnd b c) x = y ↔
      (((blockPerm b x = y ∧ blockPerm c x = y) ∧ ¬ blockMaskRel x y) ∨
      ((blockPerm b x = y ∨ blockPerm c x = y) ∧ blockMaskRel x y)) := by
  simp only [blockPerm_apply, blockBit_and]
  by_cases hx : blockActive x
  · exact switch_meet x (blockNext x) y (blockMaskRel x) (blockMask_diag x)
      (blockMask_next x hx) _ _
  · simp only [blockBit_inactive b x hx, blockBit_inactive c x hx,
      Bool.false_and, Bool.false_eq_true, ite_false]
    tauto

theorem blockPerm_join {q r l : ℕ} (b c : BlockBits q r) (x y : BlockSpace q r l) :
    blockPerm (bitsOr b c) x = y ↔
      (((blockPerm b x = y ∨ blockPerm c x = y) ∧ ¬ blockMaskRel x y) ∨
      ((blockPerm b x = y ∧ blockPerm c x = y) ∧ blockMaskRel x y)) := by
  simp only [blockPerm_apply, blockBit_or]
  by_cases hx : blockActive x
  · exact switch_join x (blockNext x) y (blockMaskRel x) (blockMask_diag x)
      (blockMask_next x hx) _ _
  · simp only [blockBit_inactive b x hx, blockBit_inactive c x hx,
      Bool.false_or, Bool.false_eq_true, ite_false]
    tauto

theorem bTwo_zero (b : Bool) : bTwo b 0 = if b then 1 else 0 := by
  cases b <;> rfl

theorem bThree_zero (b : Bool) : bThree b 0 = if b then 1 else 0 := by
  cases b <;> rfl

theorem bFour_zero (b : Bool) : bFour b (0,0) = (0, if b then 1 else 0) := by
  cases b <;> rfl

theorem blockPerm_injective (q r l : ℕ) :
    Function.Injective (blockPerm (q := q) (r := r) (l := l)) := by
  intro b c h
  apply Prod.ext
  · have he := congrArg (fun σ : Equiv.Perm (BlockSpace q r l) => σ (Sum.inl 0)) h
    clear h
    simp only [blockPerm, Equiv.sumCongr_apply, Sum.map_inl, bTwo_zero] at he
    cases hb : b.1 <;> cases hc : c.1 <;> simp_all
  · apply Prod.ext
    · funext i
      have he := congrArg (fun σ : Equiv.Perm (BlockSpace q r l) =>
        σ (Sum.inr (Sum.inl (i,0)))) h
      clear h
      simp only [blockPerm, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        Equiv.prodCongrRight_apply, bThree_zero] at he
      cases hb : b.2.1 i <;> cases hc : c.2.1 i <;> simp_all
    · funext i
      have he := congrArg (fun σ : Equiv.Perm (BlockSpace q r l) =>
        σ (Sum.inr (Sum.inr (Sum.inl (i,0,0))))) h
      clear h
      simp only [blockPerm, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        Equiv.prodCongrRight_apply, bFour_zero] at he
      cases hb : b.2.2 i <;> cases hc : c.2.2 i <;> simp_all

theorem exceptionalRows_card (q r l : ℕ) : (exceptionalRows q r l).card = q := by
  rw [exceptionalRows, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))

theorem blockSpace_card (q r l : ℕ) : Fintype.card (BlockSpace q r l) = 2 + 3*q + 4*r + l := by
  simp [BlockSpace, Nat.mul_comm]
  omega

theorem blockBits_card (q r : ℕ) : Fintype.card (BlockBits q r) = 2 ^ (1+q+r) := by
  simp [BlockBits, pow_add]
  ring

noncomputable def signedBoard {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Finset (Option (α × α)) := by
  classical
  exact Finset.univ.filter (fun a => match a with
    | none => Equiv.Perm.sign σ = -1
    | some (i,j) => σ i = j)

theorem mem_signedBoard {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (i j : α) : some (i,j) ∈ signedBoard σ ↔ σ i = j := by
  simp [signedBoard]

theorem none_signedBoard {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : none ∈ signedBoard σ ↔ Equiv.Perm.sign σ = -1 := by
  simp [signedBoard]

theorem signedBoard_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (signedBoard (α := α)) := by
  intro σ τ h
  ext i
  have he : some (i,σ i) ∈ signedBoard τ := by rw [← h, mem_signedBoard]
  exact ((mem_signedBoard τ i (σ i)).mp he).symm

noncomputable def blockMask (q r l : ℕ) : Finset (Option (BlockSpace q r l × BlockSpace q r l)) := by
  classical
  exact Finset.univ.filter (fun a => match a with | none => False | some (i,j) => blockMaskRel i j)

theorem mem_blockMask {q r l : ℕ} (i j : BlockSpace q r l) :
    some (i,j) ∈ blockMask q r l ↔ blockMaskRel i j := by
  simp [blockMask]

theorem none_blockMask (q r l : ℕ) : none ∉ blockMask q r l := by
  simp [blockMask]

theorem blockPerm_negative {q r l : ℕ} (b : BlockBits q r) :
    Equiv.Perm.sign (blockPerm (l := l) b) = -1 ↔ b.1 = true := by
  rw [blockPerm_sign]
  cases b.1 <;> simp

set_option synthInstance.maxSize 2048 in
theorem signedBlock_meet {q r l : ℕ} (b c : BlockBits q r) :
    (((signedBoard (blockPerm b) ∩ signedBoard (blockPerm c)) \ blockMask q r l) ∪
      ((signedBoard (blockPerm b) ∪ signedBoard (blockPerm c)) ∩ blockMask q r l)) =
      signedBoard (blockPerm (bitsAnd b c)) := by
  ext a
  cases a with
  | none =>
    simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      none_signedBoard, none_blockMask, blockPerm_negative, bitsAnd]
  | some p =>
    rcases p with ⟨i,j⟩
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, mem_signedBoard, mem_blockMask]
    exact (blockPerm_meet b c i j).symm

set_option synthInstance.maxSize 2048 in
theorem signedBlock_join {q r l : ℕ} (b c : BlockBits q r) :
    (((signedBoard (blockPerm b) ∪ signedBoard (blockPerm c)) \ blockMask q r l) ∪
      ((signedBoard (blockPerm b) ∩ signedBoard (blockPerm c)) ∩ blockMask q r l)) =
      signedBoard (blockPerm (bitsOr b c)) := by
  ext a
  cases a with
  | none =>
    simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      none_signedBoard, none_blockMask, blockPerm_negative, bitsOr]
  | some p =>
    rcases p with ⟨i,j⟩
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, mem_signedBoard, mem_blockMask]
    exact (blockPerm_join b c i j).symm

def Family {α : Type*} [Fintype α] [DecidableEq α] (s N : ℕ) : Prop :=
  ∃ (P : Finset (Option (α × α))) (F : Finset (Finset (Option (α × α)))),
    (∃ R C U T : Finset α, R.card + C.card ≤ s ∧
      ∀ i, i ∉ R → ∀ j, j ∉ C → (some (i,j) ∈ P ↔ (i ∈ U ↔ j ∈ T))) ∧
    F.Nonempty ∧ N ≤ F.card ∧
    (∀ X ∈ F, ∃ σ : Equiv.Perm α, (∀ i j, some (i,j) ∈ X ↔ σ i = j) ∧
      (none ∈ X ↔ Equiv.Perm.sign σ = -1)) ∧
    ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F

theorem block_family (q r l : ℕ) : Family (α := BlockSpace q r l) q (2^(1+q+r)) := by
  classical
  let F := (Finset.univ : Finset (BlockBits q r)).image
    (fun b => signedBoard (blockPerm (l := l) b))
  refine ⟨blockMask q r l, F, ?_, ?_, ?_, ?_, ?_⟩
  · let U := (Finset.univ : Finset (BlockSpace q r l)).filter blockColor
    refine ⟨exceptionalRows q r l, ∅, U, U, ?_, ?_⟩
    · simp [exceptionalRows_card]
    · intro i hi j hj
      simp only [mem_blockMask, blockMaskRel, hi, ite_false, U,
        Finset.mem_filter, Finset.mem_univ, true_and]
  · exact Finset.image_nonempty.mpr Finset.univ_nonempty
  · dsimp only [F]
    have hinj : Function.Injective (fun b : BlockBits q r => signedBoard (blockPerm (l := l) b)) := by
      intro b c he
      exact blockPerm_injective q r l (signedBoard_injective he)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, blockBits_card]
  · intro X hX
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hX
    exact ⟨blockPerm b, mem_signedBoard _, none_signedBoard _⟩
  · intro X hX Y hY
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hY
    rw [signedBlock_meet, signedBlock_join]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def portEquiv {α β : Type*} (e : α ≃ β) : Option (α × α) ≃ Option (β × β) :=
  Equiv.optionCongr (Equiv.prodCongr e e)

def relabel {α β : Type*} [DecidableEq β] (e : α ≃ β) (S : Finset (Option (α × α))) :
    Finset (Option (β × β)) := S.image (portEquiv e)

theorem equiv_image_mem {α β : Type*} [DecidableEq β] (e : α ≃ β) (S : Finset α) (a : α) :
    e a ∈ S.image e ↔ a ∈ S := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    exact e.injective he ▸ hb
  · exact Finset.mem_image_of_mem e

theorem relabel_mem {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (S : Finset (Option (α × α))) (a : Option (α × α)) :
    portEquiv e a ∈ relabel e S ↔ a ∈ S := equiv_image_mem (portEquiv e) S a

theorem relabel_injective {α β : Type*} [DecidableEq β] (e : α ≃ β) :
    Function.Injective (relabel e) := by
  intro X Y he
  ext a
  rw [← relabel_mem e X a, ← relabel_mem e Y a, he]

theorem relabel_meet {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P X Y : Finset (Option (α × α))) :
    relabel e (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) =
      (((relabel e X ∩ relabel e Y) \ relabel e P) ∪
      ((relabel e X ∪ relabel e Y) ∩ relabel e P)) := by
  simp only [relabel, Finset.image_union,
    Finset.image_sdiff _ _ (portEquiv e).injective,
    Finset.image_inter _ _ (portEquiv e).injective]

theorem relabel_join {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P X Y : Finset (Option (α × α))) :
    relabel e (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) =
      (((relabel e X ∪ relabel e Y) \ relabel e P) ∪
      ((relabel e X ∩ relabel e Y) ∩ relabel e P)) := by
  simp only [relabel, Finset.image_union,
    Finset.image_sdiff _ _ (portEquiv e).injective,
    Finset.image_inter _ _ (portEquiv e).injective]

theorem family_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (s N : ℕ) (h : Family (α := α) s N) : Family (α := β) s N := by
  classical
  obtain ⟨P,F,⟨R,C,U,T,hsize,hnear⟩,hne,hcard,hlegal,hclosed⟩ := h
  refine ⟨relabel e P, F.image (relabel e), ?_, Finset.image_nonempty.mpr hne, ?_, ?_, ?_⟩
  · refine ⟨R.image e, C.image e, U.image e, T.image e, ?_, ?_⟩
    · simpa only [Finset.card_image_of_injective _ e.injective] using hsize
    · intro i hi j hj
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [equiv_image_mem] at hi hj
      rw [equiv_image_mem, equiv_image_mem]
      change portEquiv e (some (i,j)) ∈ relabel e P ↔ (i ∈ U ↔ j ∈ T)
      rw [relabel_mem]
      exact hnear i hi j hj
  · simpa only [Finset.card_image_of_injective _ (relabel_injective e)] using hcard
  · intro X hX
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σ,hσ,hs⟩ := hlegal A hA
    refine ⟨e.permCongr σ, ?_, ?_⟩
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      change portEquiv e (some (i,j)) ∈ relabel e A ↔ e (σ (e.symm (e i))) = e j
      rw [relabel_mem, hσ, e.symm_apply_apply, e.injective.eq_iff]
    · change portEquiv e none ∈ relabel e A ↔ _
      rw [relabel_mem, hs, Equiv.Perm.sign_permCongr]
  · intro X hX Y hY
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hY
    rw [← relabel_meet, ← relabel_join]
    exact ⟨Finset.mem_image_of_mem _ (hclosed A hA B hB).1,
      Finset.mem_image_of_mem _ (hclosed A hA B hB).2⟩

theorem family_mono {α : Type*} [Fintype α] [DecidableEq α] (s s' N N' : ℕ)
    (hs : s ≤ s') (hN : N' ≤ N) (h : Family (α := α) s N) : Family (α := α) s' N' := by
  obtain ⟨P,F,⟨R,C,U,T,hsize,hnear⟩,hne,hcard,hlegal,hclosed⟩ := h
  exact ⟨P,F,⟨R,C,U,T,hsize.trans hs,hnear⟩,hne,hN.trans hcard,hlegal,hclosed⟩

theorem singleton_family {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) :
    Family (α := α) s 1 := by
  classical
  refine ⟨∅, {signedBoard (1 : Equiv.Perm α)}, ?_, by simp, by simp, ?_, ?_⟩
  · refine ⟨∅,∅,Finset.univ,∅,by simp,?_⟩
    intro i hi j hj
    simp
  · intro X hX
    have he := Finset.mem_singleton.mp hX
    subst X
    exact ⟨1, mem_signedBoard _, none_signedBoard _⟩
  · intro X hX Y hY
    have he := Finset.mem_singleton.mp hX
    have he' := Finset.mem_singleton.mp hY
    subst X
    subst Y
    simp

theorem attainment (n s : ℕ) :
    Family (α := Fin n) s (2 ^ min ((n+1)/3) ((n+s+2)/4)) := by
  classical
  let h := min ((n+1)/3) ((n+s+2)/4)
  have h3 : h ≤ (n+1)/3 := Nat.min_le_left _ _
  have h4 : h ≤ (n+s+2)/4 := Nat.min_le_right _ _
  by_cases hh : h = 0
  · change Family (α := Fin n) s (2^h)
    rw [hh, pow_zero]
    exact singleton_family s
  let q := 4*h-2-n
  let r := h-1-q
  let l := n-(2+3*q+4*r)
  have hq : q ≤ s := by dsimp only [q]; omega
  have hqr : q ≤ h-1 := by dsimp only [q]; omega
  have hsum : 1+q+r = h := by dsimp only [r]; omega
  have hfit : 2+3*q+4*r ≤ n := by dsimp only [r,q]; omega
  have hdim : Fintype.card (BlockSpace q r l) = Fintype.card (Fin n) := by
    rw [blockSpace_card, Fintype.card_fin]
    dsimp only [l]
    omega
  let e : BlockSpace q r l ≃ Fin n := Fintype.equivOfCardEq hdim
  have hf := family_transport e q (2^(1+q+r)) (block_family q r l)
  rw [hsum] at hf
  exact family_mono q s (2^h) (2^h) hq le_rfl hf

end PEqualNP.Outside.L_pcx_553

namespace PEqualNP.Outside.L_pcx_553

theorem family_iff (n s M : ℕ) :
    Family (α := Fin n) s M ↔ M ≤ 2 ^ min ((n+1)/3) ((n+s+2)/4) := by
  classical
  constructor
  · rintro ⟨P,F,⟨R,C,U,T,hsize,hnear⟩,hne,hcard,hlegal,hclosed⟩
    have ha := sign_upper_bound P F hlegal hclosed
    have hb := exception_upper_bound P F hlegal hclosed s R C U T hsize hnear
    simp only [Fintype.card_fin] at ha hb
    rcases le_total ((n+1)/3) ((n+s+2)/4) with h | h
    · rw [Nat.min_eq_left h]
      exact hcard.trans ha
    · rw [Nat.min_eq_right h]
      exact hcard.trans hb
  · intro hM
    exact family_mono s s (2 ^ min ((n+1)/3) ((n+s+2)/4)) M le_rfl hM (attainment n s)

end PEqualNP.Outside.L_pcx_553

theorem PEqualNP.Outside.L_pcx_553 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n s M : Nat,
  let V := Fin n
  let Cell := V × V
  let Port := Option Cell
  let legal := fun (X : Finset Port) =>
    ∃ σ : Equiv.Perm V, (∀ i j, some (i,j) ∈ X ↔ σ i = j) ∧
      (none ∈ X ↔ Equiv.Perm.sign σ = -1)
  let near := fun (P : Finset Port) => ∃ R C U T : Finset V,
    R.card + C.card ≤ s ∧ ∀ i, i ∉ R → ∀ j, j ∉ C →
      (some (i,j) ∈ P ↔ (i ∈ U ↔ j ∈ T))
  (∃ (P : Finset Port) (F : Finset (Finset Port)),
    near P ∧ F.Nonempty ∧ M ≤ F.card ∧ (∀ X ∈ F, legal X) ∧
    ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) ↔
    M ≤ 2^(min ((n+1)/3) ((n+s+2)/4)) := by
  classical
  intro n s M
  have h := PEqualNP.Outside.L_pcx_553.family_iff n s M
  simp only [PEqualNP.Outside.L_pcx_553.Family] at h
  have hd : (instDecidableEqFin n : DecidableEq (Fin n)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hd] at h
  convert h using 1 <;> congr!
