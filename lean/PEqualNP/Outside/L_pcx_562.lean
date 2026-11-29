import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_pcx_562_aux.p553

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

end PEqualNP.Outside.L_pcx_562_aux.p553

namespace PEqualNP.Outside.L_pcx_562_aux.p553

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

end PEqualNP.Outside.L_pcx_562_aux.p553

namespace PEqualNP.Outside.L_pcx_562_aux.p553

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

end PEqualNP.Outside.L_pcx_562_aux.p553

namespace PEqualNP.Outside.L_pcx_562_aux.p553

theorem main :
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
  have h := PEqualNP.Outside.L_pcx_562_aux.p553.family_iff n s M
  simp only [PEqualNP.Outside.L_pcx_562_aux.p553.Family] at h
  have hd : (instDecidableEqFin n : DecidableEq (Fin n)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hd] at h
  convert h using 1 <;> congr!

end PEqualNP.Outside.L_pcx_562_aux.p553

namespace PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget

def threeCycle {n : ℕ} (i0 i1 i2 : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap i0 i1 * Equiv.swap i1 i2

lemma threeCycle_apply_0 {n : ℕ} {i0 i1 i2 : Fin n} (h01 : i0 ≠ i1) (_h12 : i1 ≠ i2) (h02 : i0 ≠ i2) :
    threeCycle i0 i1 i2 i0 = i1 := by
  simp [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02]

lemma threeCycle_apply_1 {n : ℕ} {i0 i1 i2 : Fin n} (_h01 : i0 ≠ i1) (h12 : i1 ≠ i2) (h02 : i0 ≠ i2) :
    threeCycle i0 i1 i2 i1 = i2 := by
  simp [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]

lemma threeCycle_apply_2 {n : ℕ} {i0 i1 i2 : Fin n} (_h01 : i0 ≠ i1) (_h12 : i1 ≠ i2) (_h02 : i0 ≠ i2) :
    threeCycle i0 i1 i2 i2 = i0 := by
  simp [threeCycle, Equiv.Perm.mul_apply]

lemma threeCycle_apply_other {n : ℕ} {i0 i1 i2 i : Fin n} (h0 : i ≠ i0) (h1 : i ≠ i1) (h2 : i ≠ i2) :
    threeCycle i0 i1 i2 i = i := by
  simp [threeCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h0 h1]

lemma sign_threeCycle {n : ℕ} {i0 i1 i2 : Fin n} (h01 : i0 ≠ i1) (h12 : i1 ≠ i2) :
    Equiv.Perm.sign (threeCycle i0 i1 i2) = 1 := by
  simp [threeCycle, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]

structure CubeData (n t : ℕ) (S0 : Fin n → Fin n → Bool) where
  base : Equiv.Perm (Fin n)
  i0 : Fin t → Fin n
  i1 : Fin t → Fin n
  i2 : Fin t → Fin n
  dir : Fin t → Bool
  distinct : ∀ k, i0 k ≠ i1 k ∧ i1 k ≠ i2 k ∧ i0 k ≠ i2 k
  disjoint : ∀ k1 k2, k1 ≠ k2 →
    Disjoint ({i0 k1, i1 k1, i2 k1} : Finset (Fin n)) ({i0 k2, i1 k2, i2 k2} : Finset (Fin n))
  shore_base : ∀ k,
    S0 (i0 k) (base (i0 k)) = dir k ∧
    S0 (i1 k) (base (i1 k)) = dir k ∧
    S0 (i2 k) (base (i2 k)) = dir k
  shore_rot : ∀ k,
    S0 (i0 k) (base (i1 k)) = !(dir k) ∧
    S0 (i1 k) (base (i2 k)) = !(dir k) ∧
    S0 (i2 k) (base (i0 k)) = !(dir k)

def CubeData.cyc {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0) (ε : Fin t → Bool)
    (k : Fin t) : Equiv.Perm (Fin n) :=
  if ε k then threeCycle (Q.i0 k) (Q.i1 k) (Q.i2 k) else 1

def CubeData.evalList {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (l : List (Fin t)) : Equiv.Perm (Fin n) :=
  (l.map (Q.cyc ε)).prod

def CubeData.eval {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) : Equiv.Perm (Fin n) :=
  Q.base * Q.evalList ε (List.finRange t)

lemma CubeData.sign_evalList {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (l : List (Fin t)) :
    Equiv.Perm.sign (Q.evalList ε l) = 1 := by
  induction l with
  | nil => simp [CubeData.evalList]
  | cons k ks ih =>
    change Equiv.Perm.sign (Q.cyc ε k * Q.evalList ε ks) = 1
    rw [map_mul, ih, mul_one]
    by_cases h : ε k
    · simp [CubeData.cyc, h, sign_threeCycle (Q.distinct k).1 (Q.distinct k).2.1]
    · simp [CubeData.cyc, h]

lemma CubeData.sign_eval {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) :
    Equiv.Perm.sign (Q.eval ε) = Equiv.Perm.sign Q.base := by
  simp [CubeData.eval, map_mul, Q.sign_evalList]

lemma CubeData.cyc_apply_notin {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (k : Fin t) {i : Fin n}
    (hi : i ∉ ({Q.i0 k, Q.i1 k, Q.i2 k} : Finset (Fin n))) :
    Q.cyc ε k i = i := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  by_cases h : ε k
  · simp [CubeData.cyc, h, threeCycle_apply_other hi.1 hi.2.1 hi.2.2]
  · simp [CubeData.cyc, h]

lemma CubeData.evalList_apply_notin {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (l : List (Fin t)) {i : Fin n}
    (hi : ∀ k ∈ l, i ∉ ({Q.i0 k, Q.i1 k, Q.i2 k} : Finset (Fin n))) :
    Q.evalList ε l i = i := by
  induction l with
  | nil => simp [CubeData.evalList]
  | cons k ks ih =>
    change (Q.cyc ε k * Q.evalList ε ks) i = i
    rw [Equiv.Perm.mul_apply, ih (fun k' hk' => hi k' (List.mem_cons_of_mem k hk'))]
    exact Q.cyc_apply_notin ε k (hi k (by simp))

lemma CubeData.evalList_apply_mem {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (l : List (Fin t)) (hl : l.Nodup) (k : Fin t) (hk : k ∈ l)
    {i : Fin n} (hi : i ∈ ({Q.i0 k, Q.i1 k, Q.i2 k} : Finset (Fin n))) :
    Q.evalList ε l i = Q.cyc ε k i := by
  induction l with
  | nil => simp at hk
  | cons k' ks ih =>
    simp only [List.nodup_cons] at hl
    change (Q.cyc ε k' * Q.evalList ε ks) i = Q.cyc ε k i
    rw [Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hks
    · have hi_ks : ∀ k'' ∈ ks, i ∉ ({Q.i0 k'', Q.i1 k'', Q.i2 k''} : Finset (Fin n)) := by
        intro k'' hk''
        have hne : k ≠ k'' := fun h => hl.1 (h ▸ hk'')
        exact Finset.disjoint_left.mp (Q.disjoint k k'' hne) hi
      rw [Q.evalList_apply_notin ε ks hi_ks]
    · have hne : k' ≠ k := fun h => hl.1 (h ▸ hks)
      have hsub : Q.cyc ε k i ∈ ({Q.i0 k, Q.i1 k, Q.i2 k} : Finset (Fin n)) := by
        by_cases hε : ε k
        · simp only [CubeData.cyc, hε, ite_true]
          have hd := Q.distinct k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · right; left; exact threeCycle_apply_0 hd.1 hd.2.1 hd.2.2
          · right; right; exact threeCycle_apply_1 hd.1 hd.2.1 hd.2.2
          · left; exact threeCycle_apply_2 hd.1 hd.2.1 hd.2.2
        · simp [CubeData.cyc, hε, hi]
      rw [ih hl.2 hks]
      exact Q.cyc_apply_notin ε k' (Finset.disjoint_right.mp (Q.disjoint k' k hne) hsub)

lemma CubeData.eval_apply_0 {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (k : Fin t) :
    Q.eval ε (Q.i0 k) = if ε k then Q.base (Q.i1 k) else Q.base (Q.i0 k) := by
  simp only [CubeData.eval, Equiv.Perm.mul_apply]
  rw [Q.evalList_apply_mem ε (List.finRange t) (List.nodup_finRange t) k (List.mem_finRange k) (by simp)]
  have hd := Q.distinct k
  by_cases h : ε k
  · simp [CubeData.cyc, h, threeCycle_apply_0 hd.1 hd.2.1 hd.2.2]
  · simp [CubeData.cyc, h]

lemma CubeData.eval_apply_1 {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (k : Fin t) :
    Q.eval ε (Q.i1 k) = if ε k then Q.base (Q.i2 k) else Q.base (Q.i1 k) := by
  simp only [CubeData.eval, Equiv.Perm.mul_apply]
  rw [Q.evalList_apply_mem ε (List.finRange t) (List.nodup_finRange t) k (List.mem_finRange k) (by simp)]
  have hd := Q.distinct k
  by_cases h : ε k
  · simp [CubeData.cyc, h, threeCycle_apply_1 hd.1 hd.2.1 hd.2.2]
  · simp [CubeData.cyc, h]

lemma CubeData.eval_apply_2 {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) (k : Fin t) :
    Q.eval ε (Q.i2 k) = if ε k then Q.base (Q.i0 k) else Q.base (Q.i2 k) := by
  simp only [CubeData.eval, Equiv.Perm.mul_apply]
  rw [Q.evalList_apply_mem ε (List.finRange t) (List.nodup_finRange t) k (List.mem_finRange k) (by simp)]
  have hd := Q.distinct k
  by_cases h : ε k
  · simp [CubeData.cyc, h, threeCycle_apply_2 hd.1 hd.2.1 hd.2.2]
  · simp [CubeData.cyc, h]

lemma CubeData.eval_apply_free {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0)
    (ε : Fin t → Bool) {i : Fin n}
    (hi : ∀ k : Fin t, i ∉ ({Q.i0 k, Q.i1 k, Q.i2 k} : Finset (Fin n))) :
    Q.eval ε i = Q.base i := by
  simp only [CubeData.eval, Equiv.Perm.mul_apply]
  rw [Q.evalList_apply_notin ε (List.finRange t) (fun k _ => hi k)]

lemma CubeData.eval_injective {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CubeData n t S0) :
    Function.Injective Q.eval := by
  intro ε1 ε2 h
  ext k
  have hk := congrArg (fun σ => σ (Q.i0 k)) h
  rw [Q.eval_apply_0, Q.eval_apply_0] at hk
  have hd := Q.distinct k
  cases h1 : ε1 k <;> cases h2 : ε2 k <;> simp_all [Q.base.injective.eq_iff]

section HostGraph

inductive Vtx (n d t : ℕ) : Type
  | port (z : Option (Fin n × Fin n))
  | sel (r : Fin d)
  | selBarPos (r : Fin d)
  | selBarNeg (r : Fin d)
  | mPos (y : Fin d → Bool)
  | mNeg (y : Fin d → Bool)
  | aPos (y : Fin d → Bool)
  | aNeg (y : Fin d → Bool)
  | par (y : Fin d → Bool)
  | uSw (y : Fin d → Bool) (k : Fin t)
  | vSw (y : Fin d → Bool) (k : Fin t)
  deriving DecidableEq

private abbrev vtxSum (n d t : ℕ) : Type :=
  Option (Fin n × Fin n) ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕
  (Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool) ⊕ (Fin d → Bool) ⊕
  ((Fin d → Bool) × Fin t) ⊕ ((Fin d → Bool) × Fin t)

private def vtxEquivSum (n d t : ℕ) : Vtx n d t ≃ vtxSum n d t where
  toFun
    | .port z => Sum.inl z
    | .sel r => Sum.inr (Sum.inl r)
    | .selBarPos r => Sum.inr (Sum.inr (Sum.inl r))
    | .selBarNeg r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
    | .mPos y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))
    | .mNeg y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))
    | .aPos y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))
    | .aNeg y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))
    | .par y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))))
    | .uSw y k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, k))))))))))
    | .vSw y k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (y, k))))))))))
  invFun
    | Sum.inl z => .port z
    | Sum.inr (Sum.inl r) => .sel r
    | Sum.inr (Sum.inr (Sum.inl r)) => .selBarPos r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .selBarNeg r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))) => .mPos y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))) => .mNeg y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))) => .aPos y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))))))) => .aNeg y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl y)))))))) => .par y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (y, k)))))))))) => .uSw y k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (y, k)))))))))) => .vSw y k
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with z | r | r | r | y | y | y | y | y | ⟨y, k⟩ | ⟨y, k⟩ <;> rfl

instance (n d t : ℕ) : Fintype (Vtx n d t) :=
  Fintype.ofEquiv (vtxSum n d t) (vtxEquivSum n d t).symm

def W_sw : ℕ := 4
def W_act (n t : ℕ) : ℕ := 8 * t + n + 2
def W_m (n t : ℕ) : ℕ := W_act n t + n + 2
def W_sel (n d t : ℕ) : ℕ :=
  2 ^ (d + 1) * W_m n t + 2 ^ d * (2 * W_act n t + 8 * t) + n + 2

def wV {n d t : ℕ} : Vtx n d t → ℕ
  | .port _ => 1
  | .par _ => 1
  | .uSw _ _ => W_sw
  | .vSw _ _ => W_sw
  | .aPos _ => W_act n t
  | .aNeg _ => W_act n t
  | .mPos _ => W_m n t
  | .mNeg _ => W_m n t
  | .sel _ => 2 * W_sel n d t
  | .selBarPos _ => W_sel n d t
  | .selBarNeg _ => W_sel n d t

lemma wV_pos {n d t : ℕ} (v : Vtx n d t) : 0 < wV v := by
  cases v <;> simp [wV, W_sw, W_act, W_m, W_sel]

def inDV {n d t : ℕ} : Vtx n d t → Bool
  | .sel _ => true
  | _ => false

def inSV {n d t : ℕ} (S0 : Fin n → Fin n → Bool) (cubes : (Fin d → Bool) → CubeData n t S0) :
    Vtx n d t → Bool
  | .port none => true
  | .port (some (i, j)) => S0 i j
  | .sel _ => false
  | .selBarPos _ => true
  | .selBarNeg _ => false
  | .mPos _ => true
  | .mNeg _ => false
  | .aPos _ => true
  | .aNeg _ => false
  | .par _ => true
  | .uSw y k => !((cubes y).dir k)
  | .vSw y k => (cubes y).dir k

def dirEdge {n d t : ℕ} (S0 : Fin n → Fin n → Bool) (cubes : (Fin d → Bool) → CubeData n t S0) :
    Vtx n d t → Vtx n d t → Bool
  | .sel r, .selBarPos r' => decide (r = r')
  | .sel r, .selBarNeg r' => decide (r = r')
  | .mPos y, .sel r => y r
  | .mNeg y, .sel r => y r
  | .mPos y, .selBarNeg r => !(y r)
  | .mNeg y, .selBarPos r => !(y r)
  | .mPos y, .aNeg y' => decide (y = y')
  | .mNeg y, .aPos y' => decide (y = y')
  | .uSw y k, .vSw y' k' => decide (y = y' ∧ k = k')
  | .uSw y k, .aPos y' => decide (y = y') && (cubes y).dir k
  | .uSw y k, .aNeg y' => decide (y = y') && !((cubes y).dir k)
  | .vSw y k, .aNeg y' => decide (y = y') && (cubes y).dir k
  | .vSw y k, .aPos y' => decide (y = y') && !((cubes y).dir k)
  | .uSw y k, .port (some (i, j)) =>
      decide ((i = (cubes y).i0 k ∧ j = (cubes y).base ((cubes y).i0 k)) ∨
              (i = (cubes y).i1 k ∧ j = (cubes y).base ((cubes y).i1 k)) ∨
              (i = (cubes y).i2 k ∧ j = (cubes y).base ((cubes y).i2 k)))
  | .vSw y k, .port (some (i, j)) =>
      decide ((i = (cubes y).i0 k ∧ j = (cubes y).base ((cubes y).i1 k)) ∨
              (i = (cubes y).i1 k ∧ j = (cubes y).base ((cubes y).i2 k)) ∨
              (i = (cubes y).i2 k ∧ j = (cubes y).base ((cubes y).i0 k)))
  | .port (some (i, j)), .mNeg y =>
      decide ((∀ k : Fin t, i ∉ ({(cubes y).i0 k, (cubes y).i1 k, (cubes y).i2 k} : Finset (Fin n))) ∧
              (cubes y).base i = j ∧ S0 i j = true)
  | .port (some (i, j)), .mPos y =>
      decide ((∀ k : Fin t, i ∉ ({(cubes y).i0 k, (cubes y).i1 k, (cubes y).i2 k} : Finset (Fin n))) ∧
              (cubes y).base i = j ∧ S0 i j = false)
  | .port none, .mNeg y => decide (Equiv.Perm.sign (cubes y).base = -1)
  | .par y, .mNeg y' => decide (y = y' ∧ Equiv.Perm.sign (cubes y).base = 1)
  | _, _ => false

lemma dirEdge_ne {n d t : ℕ} {S0 : Fin n → Fin n → Bool}
    {cubes : (Fin d → Bool) → CubeData n t S0} {u v : Vtx n d t}
    (h : dirEdge S0 cubes u v = true) : u ≠ v := by
  cases u <;> cases v <;> simp [dirEdge] at h ⊢

lemma dirEdge_bipartite {n d t : ℕ} {S0 : Fin n → Fin n → Bool}
    {cubes : (Fin d → Bool) → CubeData n t S0} {u v : Vtx n d t}
    (h : dirEdge S0 cubes u v = true) (hu : inDV u = false) (hv : inDV v = false) :
    (inSV S0 cubes u = true ↔ inSV S0 cubes v = false) := by
  rcases u with (_ | ⟨i, j⟩) | r | r | r | y | y | y | y | y | ⟨y, k⟩ | ⟨y, k⟩ <;>
  rcases v with (_ | ⟨i', j'⟩) | r' | r' | r' | y' | y' | y' | y' | y' | ⟨y', k'⟩ | ⟨y', k'⟩ <;>
  simp only [dirEdge, inDV, inSV] at h hu hv ⊢ <;>
  try contradiction
  all_goals try simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  all_goals first
    | (simp; done)
    | (simp [h.2.2]; done)
    | (rcases h with ⟨h1, h2⟩; subst h1; simp_all; done)
    | (rcases h with ⟨rfl, rfl⟩; cases (cubes y).dir k <;> simp; done)
    | (have hsb := (cubes y).shore_base k
       try simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
       rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hsb.1, hsb.2.1, hsb.2.2]; done)
    | (have hsr := (cubes y).shore_rot k
       try simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
       rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hsr.1, hsr.2.1, hsr.2.2]; done)

def covV {n d t : ℕ} (S0 : Fin n → Fin n → Bool) (cubes : (Fin d → Bool) → CubeData n t S0)
    (C : Finset (Vtx n d t)) : Prop :=
  ∀ u v, dirEdge S0 cubes u v = true → u ∈ C ∨ v ∈ C

def inCanon {n d t : ℕ} {S0 : Fin n → Fin n → Bool} (cubes : (Fin d → Bool) → CubeData n t S0)
    (x : Fin d → Bool) (ε : Fin t → Bool) : Vtx n d t → Bool
  | .port none => decide (Equiv.Perm.sign (cubes x).base = -1)
  | .port (some (i, j)) => decide ((cubes x).eval ε i = j)
  | .sel r => x r
  | .selBarPos r => !(x r)
  | .selBarNeg r => !(x r)
  | .mPos y => decide (y ≠ x)
  | .mNeg y => decide (y ≠ x)
  | .aPos y => decide (y = x)
  | .aNeg y => decide (y = x)
  | .par y => decide (y = x ∧ Equiv.Perm.sign (cubes x).base = 1)
  | .uSw y k => decide (y ≠ x ∨ ε k = true)
  | .vSw y k => decide (y ≠ x ∨ ε k = false)

def canonV {n d t : ℕ} {S0 : Fin n → Fin n → Bool} (cubes : (Fin d → Bool) → CubeData n t S0)
    (x : Fin d → Bool) (ε : Fin t → Bool) : Finset (Vtx n d t) :=
  Finset.univ.filter (fun v => inCanon cubes x ε v = true)

def W_star (n d t : ℕ) : ℕ :=
  2 * d * W_sel n d t + 2 * (2 ^ d - 1) * W_m n t + 2 * W_act n t + (n + 1) + 4 * t + (2 ^ d - 1) * 8 * t

lemma sum_wV_decomp {n d t : ℕ} (C : Finset (Vtx n d t)) :
    C.sum (wV (n := n) (d := d) (t := t)) =
      (∑ i : Fin n, ∑ j : Fin n, if (Vtx.port (some (i, j)) : Vtx n d t) ∈ C then 1 else 0) +
      (if (Vtx.port none : Vtx n d t) ∈ C then 1 else 0) +
      (∑ r : Fin d,
        ((if (Vtx.sel r : Vtx n d t) ∈ C then 2 * W_sel n d t else 0) +
         (if (Vtx.selBarPos r : Vtx n d t) ∈ C then W_sel n d t else 0) +
         (if (Vtx.selBarNeg r : Vtx n d t) ∈ C then W_sel n d t else 0))) +
      (∑ y : Fin d → Bool,
        ((if (Vtx.mPos y : Vtx n d t) ∈ C then W_m n t else 0) +
         (if (Vtx.mNeg y : Vtx n d t) ∈ C then W_m n t else 0))) +
      (∑ y : Fin d → Bool,
        ((if (Vtx.aPos y : Vtx n d t) ∈ C then W_act n t else 0) +
         (if (Vtx.aNeg y : Vtx n d t) ∈ C then W_act n t else 0))) +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0) +
      (∑ y : Fin d → Bool, ∑ k : Fin t,
        ((if (Vtx.uSw y k : Vtx n d t) ∈ C then 4 else 0) +
         (if (Vtx.vSw y k : Vtx n d t) ∈ C then 4 else 0))) := by
  have h1 : C.sum (wV (n := n) (d := d) (t := t)) =
      ∑ v : Vtx n d t, if v ∈ C then wV v else 0 := by
    rw [← Finset.sum_filter (p := fun v => v ∈ C)]
    congr 1; ext v; simp
  rw [h1, Fintype.sum_equiv (vtxEquivSum n d t) _
    (fun s => if (vtxEquivSum n d t).symm s ∈ C then wV ((vtxEquivSum n d t).symm s) else 0)
    (fun v => by simp)]
  simp only [vtxSum, Fintype.sum_sum_type, vtxEquivSum, Equiv.coe_fn_symm_mk,
    Fintype.sum_option, Fintype.sum_prod_type, wV, W_sw]
  simp only [Finset.sum_add_distrib]
  ac_rfl

lemma canonV_cov {n d t : ℕ} {S0 : Fin n → Fin n → Bool}
    (cubes : (Fin d → Bool) → CubeData n t S0) (x : Fin d → Bool) (ε : Fin t → Bool) :
    covV S0 cubes (canonV cubes x ε) := by
  intro u v huv
  rcases u with (_ | ⟨i, j⟩) | r | r | r | y | y | y | y | y | ⟨y, k⟩ | ⟨y, k⟩ <;>
  rcases v with (_ | ⟨i', j'⟩) | r' | r' | r' | y' | y' | y' | y' | y' | ⟨y', k'⟩ | ⟨y', k'⟩ <;>
  simp only [dirEdge] at huv <;>
  try exact absurd huv Bool.false_ne_true
  all_goals simp only [canonV, Finset.mem_filter, Finset.mem_univ, true_and]
  all_goals try simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at huv
  · by_cases hy : y' = x
    · left; subst hy; simp [inCanon, huv]
    · right; simp [inCanon, hy]
  · by_cases hy : y' = x
    · left; subst hy; simp only [inCanon]; rw [(cubes _).eval_apply_free ε huv.1]; simp [huv.2.1]
    · right; simp [inCanon, hy]
  · by_cases hy : y' = x
    · left; subst hy; simp only [inCanon]; rw [(cubes _).eval_apply_free ε huv.1]; simp [huv.2.1]
    · right; simp [inCanon, hy]
  · subst huv; cases hx : x r <;> simp [inCanon, hx]
  · subst huv; cases hx : x r <;> simp [inCanon, hx]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv]
    · left; simp [inCanon, hy]
  · subst huv; by_cases hy : y = x <;> simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv]
    · left; simp [inCanon, hy]
  · subst huv; by_cases hy : y = x <;> simp [inCanon, hy]
  · rcases huv with ⟨rfl, hsign⟩
    by_cases hy : y = x
    · left; subst hy; simp [inCanon, hsign]
    · right; simp [inCanon, hy]
  · by_cases hy : y = x
    · subst hy
      by_cases hε : ε k = true
      · left; simp [inCanon, hε]
      · right
        have hεf : ε k = false := Bool.eq_false_iff.mpr hε
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [inCanon, (cubes y).eval_apply_0 ε k, (cubes y).eval_apply_1 ε k,
            (cubes y).eval_apply_2 ε k, hεf]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv.1.symm]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv.1.symm]
    · left; simp [inCanon, hy]
  · rcases huv with ⟨rfl, rfl⟩
    by_cases hy : y = x
    · cases hε : ε k <;> simp [inCanon, hy, hε]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · subst hy
      by_cases hε : ε k = false
      · left; simp [inCanon, hε]
      · right
        have hεt : ε k = true := Bool.eq_true_of_not_eq_false hε
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [inCanon, (cubes y).eval_apply_0 ε k, (cubes y).eval_apply_1 ε k,
            (cubes y).eval_apply_2 ε k, hεt]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv.1.symm]
    · left; simp [inCanon, hy]
  · by_cases hy : y = x
    · right; subst hy; simp [inCanon, huv.1.symm]
    · left; simp [inCanon, hy]

lemma canonV_sum {n d t : ℕ} {S0 : Fin n → Fin n → Bool}
    (cubes : (Fin d → Bool) → CubeData n t S0) (x : Fin d → Bool) (ε : Fin t → Bool) :
    (canonV cubes x ε).sum wV = W_star n d t := by
  rw [sum_wV_decomp]
  have hports : (∑ i : Fin n, ∑ j : Fin n,
      if (Vtx.port (some (i, j)) : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) = n := by
    simp [canonV, inCanon]
  have hpar_port : (if (Vtx.port none : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) = 1 := by
    have hsum : (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) =
        if Equiv.Perm.sign (cubes x).base = 1 then 1 else 0 := by
      by_cases hs : Equiv.Perm.sign (cubes x).base = 1 <;> simp [canonV, inCanon, hs]
    have hnone : (if (Vtx.port none : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) =
        if Equiv.Perm.sign (cubes x).base = -1 then 1 else 0 := by
      simp [canonV, inCanon]
    rw [hsum, hnone]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (cubes x).base) with h | h <;> simp [h]
  have hsel : (∑ r : Fin d,
      ((if (Vtx.sel r : Vtx n d t) ∈ canonV cubes x ε then 2 * W_sel n d t else 0) +
       (if (Vtx.selBarPos r : Vtx n d t) ∈ canonV cubes x ε then W_sel n d t else 0) +
       (if (Vtx.selBarNeg r : Vtx n d t) ∈ canonV cubes x ε then W_sel n d t else 0))) =
      2 * d * W_sel n d t := by
    have h0 : ∀ r : Fin d,
        (if (Vtx.sel r : Vtx n d t) ∈ canonV cubes x ε then 2 * W_sel n d t else 0) +
        (if (Vtx.selBarPos r : Vtx n d t) ∈ canonV cubes x ε then W_sel n d t else 0) +
        (if (Vtx.selBarNeg r : Vtx n d t) ∈ canonV cubes x ε then W_sel n d t else 0) =
        2 * W_sel n d t := by
      intro r; simp [canonV, inCanon]; cases x r <;> simp <;> omega
    simp [h0]; ring
  have hm : (∑ y : Fin d → Bool,
      ((if (Vtx.mPos y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0) +
       (if (Vtx.mNeg y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0))) =
      2 * (2 ^ d - 1) * W_m n t := by
    have hcard : (Finset.univ.filter (fun y : Fin d → Bool => y ≠ x)).card = 2 ^ d - 1 := by
      have : (Finset.univ.filter (fun y : Fin d → Bool => y ≠ x)) = Finset.univ.erase x := by
        ext y; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have h1 : (∑ y : Fin d → Bool,
        if (Vtx.mPos y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0) =
        (2 ^ d - 1) * W_m n t := by
      have heq : (∑ y : Fin d → Bool,
          if (Vtx.mPos y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0) =
          ∑ y : Fin d → Bool, if y ≠ x then W_m n t else 0 :=
        Finset.sum_congr rfl fun y _ => by by_cases hy : y = x <;> simp [canonV, inCanon, hy]
      rw [heq, ← Finset.sum_filter (p := fun y => y ≠ x), Finset.sum_const, hcard, smul_eq_mul]
    have h2 : (∑ y : Fin d → Bool,
        if (Vtx.mNeg y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0) =
        (2 ^ d - 1) * W_m n t := by
      have heq : (∑ y : Fin d → Bool,
          if (Vtx.mNeg y : Vtx n d t) ∈ canonV cubes x ε then W_m n t else 0) =
          ∑ y : Fin d → Bool, if y ≠ x then W_m n t else 0 :=
        Finset.sum_congr rfl fun y _ => by by_cases hy : y = x <;> simp [canonV, inCanon, hy]
      rw [heq, ← Finset.sum_filter (p := fun y => y ≠ x), Finset.sum_const, hcard, smul_eq_mul]
    rw [Finset.sum_add_distrib, h1, h2]; ring
  have ha : (∑ y : Fin d → Bool,
      ((if (Vtx.aPos y : Vtx n d t) ∈ canonV cubes x ε then W_act n t else 0) +
       (if (Vtx.aNeg y : Vtx n d t) ∈ canonV cubes x ε then W_act n t else 0))) =
      2 * W_act n t := by
    rw [Finset.sum_add_distrib]; simp [canonV, inCanon]; ring
  have hsw : (∑ y : Fin d → Bool, ∑ k : Fin t,
      ((if (Vtx.uSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0) +
       (if (Vtx.vSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0))) =
      4 * t + (2 ^ d - 1) * 8 * t := by
    have hinner : ∀ y : Fin d → Bool,
        (∑ k : Fin t, ((if (Vtx.uSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0) +
          (if (Vtx.vSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0))) =
        if y = x then 4 * t else 8 * t := by
      intro y
      by_cases hy : y = x
      · subst hy
        have hk : ∀ k : Fin t,
            (if (Vtx.uSw y k : Vtx n d t) ∈ canonV cubes y ε then 4 else 0) +
            (if (Vtx.vSw y k : Vtx n d t) ∈ canonV cubes y ε then 4 else 0) = 4 := by
          intro k; simp [canonV, inCanon]; cases ε k <;> simp
        rw [Finset.sum_congr rfl (fun k _ => hk k)]
        simp; ring
      · have hk : ∀ k : Fin t,
            (if (Vtx.uSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0) +
            (if (Vtx.vSw y k : Vtx n d t) ∈ canonV cubes x ε then 4 else 0) = 8 := by
          intro k; simp [canonV, inCanon, hy]
        rw [Finset.sum_congr rfl (fun k _ => hk k)]
        simp [hy]; ring
    simp only [hinner]
    have hcard : (Finset.univ.filter (fun y : Fin d → Bool => y ≠ x)).card = 2 ^ d - 1 := by
      have : (Finset.univ.filter (fun y : Fin d → Bool => y ≠ x)) = Finset.univ.erase x := by
        ext y; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hsplit : (∑ y : Fin d → Bool, if y = x then 4 * t else 8 * t) =
        (∑ y : Fin d → Bool, if y = x then 4 * t else 0) +
        (∑ y : Fin d → Bool, if y ≠ x then 8 * t else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by by_cases hy : y = x <;> simp [hy]
    rw [hsplit]
    have h2 : (∑ y : Fin d → Bool, if y ≠ x then 8 * t else 0) = (2 ^ d - 1) * (8 * t) := by
      rw [← Finset.sum_filter (p := fun y => y ≠ x)]
      simp [Finset.sum_const, hcard, smul_eq_mul]
    rw [h2]; simp; ring
  rw [hports, hsel, hm, ha, hsw]
  have hre : n + (if (Vtx.port none : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) +
      2 * d * W_sel n d t + 2 * (2 ^ d - 1) * W_m n t + 2 * W_act n t +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) +
      (4 * t + (2 ^ d - 1) * 8 * t) =
      2 * d * W_sel n d t + 2 * (2 ^ d - 1) * W_m n t + 2 * W_act n t +
      (n + ((if (Vtx.port none : Vtx n d t) ∈ canonV cubes x ε then 1 else 0) +
        (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ canonV cubes x ε then 1 else 0))) +
      4 * t + (2 ^ d - 1) * 8 * t := by ring
  rw [hre, hpar_port, W_star]

lemma W_star_lt_sel {n d t : ℕ} : W_star n d t < (2 * d + 1) * W_sel n d t := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
  have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  have hm_le : 2 * (2 ^ d - 1) * W_m n t ≤ 2 ^ (d + 1) * W_m n t := by
    rw [h2]; nlinarith [Nat.sub_le (2 ^ d) 1]
  have ha_le : 2 * W_act n t ≤ 2 ^ d * (2 * W_act n t) := by nlinarith
  have hsw_le : 4 * t + (2 ^ d - 1) * 8 * t ≤ 2 ^ d * (8 * t) := by
    have hsub : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel h1
    calc 4 * t + (2 ^ d - 1) * 8 * t
        ≤ 8 * t + (2 ^ d - 1) * 8 * t := by omega
      _ = ((2 ^ d - 1) + 1) * (8 * t) := by ring
      _ = 2 ^ d * (8 * t) := by rw [hsub]
  unfold W_star W_sel
  linarith

lemma optV_eq_canonV {n d t : ℕ} {S0 : Fin n → Fin n → Bool}
    (cubes : (Fin d → Bool) → CubeData n t S0) {C : Finset (Vtx n d t)}
    (hcov : covV S0 cubes C) (hle : C.sum (wV (n := n) (d := d) (t := t)) ≤ W_star n d t) :
    ∃ x ε, C = canonV cubes x ε := by
  let selW : Fin d → ℕ := fun r =>
    (if (Vtx.sel r : Vtx n d t) ∈ C then 2 * W_sel n d t else 0) +
    (if (Vtx.selBarPos r : Vtx n d t) ∈ C then W_sel n d t else 0) +
    (if (Vtx.selBarNeg r : Vtx n d t) ∈ C then W_sel n d t else 0)
  have hsel_ge : ∀ r, 2 * W_sel n d t ≤ selW r := by
    intro r
    have h1 : (Vtx.sel r : Vtx n d t) ∈ C ∨ (Vtx.selBarPos r : Vtx n d t) ∈ C :=
      hcov _ _ (by simp [dirEdge])
    have h2 : (Vtx.sel r : Vtx n d t) ∈ C ∨ (Vtx.selBarNeg r : Vtx n d t) ∈ C :=
      hcov _ _ (by simp [dirEdge])
    by_cases hs : (Vtx.sel r : Vtx n d t) ∈ C <;>
      by_cases hp : (Vtx.selBarPos r : Vtx n d t) ∈ C <;>
      by_cases hn : (Vtx.selBarNeg r : Vtx n d t) ∈ C <;>
      simp [selW, hs, hp, hn] at h1 h2 ⊢ <;> omega
  have hsel_eq : ∀ r, selW r = 2 * W_sel n d t := by
    intro r
    by_contra hne
    have hge3 : 3 * W_sel n d t ≤ selW r := by
      have hge := hsel_ge r
      by_cases hs : (Vtx.sel r : Vtx n d t) ∈ C <;>
        by_cases hp : (Vtx.selBarPos r : Vtx n d t) ∈ C <;>
        by_cases hn : (Vtx.selBarNeg r : Vtx n d t) ∈ C <;>
        simp [selW, hs, hp, hn] at hne hge ⊢ <;>
        omega
    have hsum_sel : (2 * d + 1) * W_sel n d t ≤ ∑ r' : Fin d, selW r' := by
      have hsplit : ∑ r' : Fin d, selW r' = selW r + ∑ r' ∈ Finset.univ.erase r, selW r' := by
        rw [← Finset.add_sum_erase Finset.univ selW (Finset.mem_univ r)]
      have hrest : (d - 1) * (2 * W_sel n d t) ≤ ∑ r' ∈ Finset.univ.erase r, selW r' := by
        calc (d - 1) * (2 * W_sel n d t)
            = ∑ _r' ∈ Finset.univ.erase r, 2 * W_sel n d t := by
              simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), smul_eq_mul]
          _ ≤ ∑ r' ∈ Finset.univ.erase r, selW r' := Finset.sum_le_sum (fun r' _ => hsel_ge r')
      have hdpos : 1 ≤ d := Fin.pos r
      have hmul : (d - 1) * (2 * W_sel n d t) + 3 * W_sel n d t = (2 * d + 1) * W_sel n d t := by
        cases d with
        | zero => omega
        | succ d' => simp; ring
      rw [hsplit]
      linarith
    have hle_sum : ∑ r' : Fin d, selW r' ≤ C.sum (wV (n := n) (d := d) (t := t)) := by
      rw [sum_wV_decomp]
      dsimp only [selW]
      omega
    exact absurd (le_trans hsum_sel (le_trans hle_sum hle)) (not_le_of_gt W_star_lt_sel)
  let x : Fin d → Bool := fun r => decide ((Vtx.sel r : Vtx n d t) ∈ C)
  have hsel_mem : ∀ r, ((Vtx.sel r : Vtx n d t) ∈ C ↔ x r = true) ∧
      ((Vtx.selBarPos r : Vtx n d t) ∈ C ↔ x r = false) ∧
      ((Vtx.selBarNeg r : Vtx n d t) ∈ C ↔ x r = false) := by
    intro r
    have heq := hsel_eq r
    have hW : 0 < W_sel n d t := by unfold W_sel; omega
    by_cases hs : (Vtx.sel r : Vtx n d t) ∈ C <;>
      by_cases hp : (Vtx.selBarPos r : Vtx n d t) ∈ C <;>
      by_cases hn : (Vtx.selBarNeg r : Vtx n d t) ∈ C <;>
      simp [selW, x, hs, hp, hn] at heq ⊢ <;> nlinarith
  have hm_ne : ∀ y : Fin d → Bool, y ≠ x → (Vtx.mPos y : Vtx n d t) ∈ C ∧ (Vtx.mNeg y : Vtx n d t) ∈ C := by
    intro y hy
    rcases Function.ne_iff.mp hy with ⟨r, hr⟩
    cases hyr : y r
    · have hxr : x r = true := by cases hx : x r <;> simp_all
      have hnp : (Vtx.selBarPos r : Vtx n d t) ∉ C := by rw [(hsel_mem r).2.1]; simp [hxr]
      have hnn : (Vtx.selBarNeg r : Vtx n d t) ∉ C := by rw [(hsel_mem r).2.2]; simp [hxr]
      have h1 : (Vtx.mPos y : Vtx n d t) ∈ C ∨ (Vtx.selBarNeg r : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hyr])
      have h2 : (Vtx.mNeg y : Vtx n d t) ∈ C ∨ (Vtx.selBarPos r : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hyr])
      exact ⟨h1.resolve_right hnn, h2.resolve_right hnp⟩
    · have hxr : x r = false := by cases hx : x r <;> simp_all
      have hns : (Vtx.sel r : Vtx n d t) ∉ C := by rw [(hsel_mem r).1]; simp [hxr]
      have h1 : (Vtx.mPos y : Vtx n d t) ∈ C ∨ (Vtx.sel r : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hyr])
      have h2 : (Vtx.mNeg y : Vtx n d t) ∈ C ∨ (Vtx.sel r : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hyr])
      exact ⟨h1.resolve_right hns, h2.resolve_right hns⟩
  let swK : (Fin d → Bool) → Fin t → ℕ := fun y k =>
    (if (Vtx.uSw y k : Vtx n d t) ∈ C then 4 else 0) +
    (if (Vtx.vSw y k : Vtx n d t) ∈ C then 4 else 0)
  have hswK_ge : ∀ y k, 4 ≤ swK y k := by
    intro y k
    have h1 : (Vtx.uSw y k : Vtx n d t) ∈ C ∨ (Vtx.vSw y k : Vtx n d t) ∈ C :=
      hcov _ _ (by simp [dirEdge])
    rcases h1 with h1 | h1 <;> simp [swK, h1] <;> omega
  let mW : (Fin d → Bool) → ℕ := fun y =>
    (if (Vtx.mPos y : Vtx n d t) ∈ C then W_m n t else 0) +
    (if (Vtx.mNeg y : Vtx n d t) ∈ C then W_m n t else 0)
  let aW : (Fin d → Bool) → ℕ := fun y =>
    (if (Vtx.aPos y : Vtx n d t) ∈ C then W_act n t else 0) +
    (if (Vtx.aNeg y : Vtx n d t) ∈ C then W_act n t else 0)
  let swW : (Fin d → Bool) → ℕ := fun y => ∑ k : Fin t, swK y k
  have hne_asw : ∀ y : Fin d → Bool, y ≠ x → 8 * t ≤ aW y + swW y := by
    intro y _hy
    by_cases ha : (Vtx.aPos y : Vtx n d t) ∈ C ∨ (Vtx.aNeg y : Vtx n d t) ∈ C
    · have haW : W_act n t ≤ aW y := by
        rcases ha with h1 | h1 <;> simp [aW, h1] <;> omega
      unfold W_act at haW; omega
    · simp only [not_or] at ha
      have hboth : ∀ k : Fin t, (Vtx.uSw y k : Vtx n d t) ∈ C ∧ (Vtx.vSw y k : Vtx n d t) ∈ C := by
        intro k
        cases hd : (cubes y).dir k
        · have hu : (Vtx.uSw y k : Vtx n d t) ∈ C ∨ (Vtx.aNeg y : Vtx n d t) ∈ C :=
            hcov _ _ (by simp [dirEdge, hd])
          have hv : (Vtx.vSw y k : Vtx n d t) ∈ C ∨ (Vtx.aPos y : Vtx n d t) ∈ C :=
            hcov _ _ (by simp [dirEdge, hd])
          exact ⟨hu.resolve_right ha.2, hv.resolve_right ha.1⟩
        · have hu : (Vtx.uSw y k : Vtx n d t) ∈ C ∨ (Vtx.aPos y : Vtx n d t) ∈ C :=
            hcov _ _ (by simp [dirEdge, hd])
          have hv : (Vtx.vSw y k : Vtx n d t) ∈ C ∨ (Vtx.aNeg y : Vtx n d t) ∈ C :=
            hcov _ _ (by simp [dirEdge, hd])
          exact ⟨hu.resolve_right ha.1, hv.resolve_right ha.2⟩
      have hsw8 : swW y = 8 * t := by
        have hk : ∀ k : Fin t, swK y k = 8 := fun k => by simp [swK, (hboth k).1, (hboth k).2]
        simp [swW, hk]; ring
      omega
  have hm_ne_sum : 2 * (2 ^ d - 1) * W_m n t ≤ ∑ y ∈ Finset.univ.erase x, mW y := by
    have hcard : (Finset.univ.erase x : Finset (Fin d → Bool)).card = 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    calc 2 * (2 ^ d - 1) * W_m n t
        = ∑ _y ∈ Finset.univ.erase x, 2 * W_m n t := by
          simp [Finset.sum_const, hcard, smul_eq_mul]; ring
      _ ≤ ∑ y ∈ Finset.univ.erase x, mW y := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          simp [mW, (hm_ne y hyx).1, (hm_ne y hyx).2]; omega
  have hne_asw_sum : (2 ^ d - 1) * 8 * t ≤ ∑ y ∈ Finset.univ.erase x, (aW y + swW y) := by
    have hcard : (Finset.univ.erase x : Finset (Fin d → Bool)).card = 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    calc (2 ^ d - 1) * 8 * t
        = ∑ _y ∈ Finset.univ.erase x, 8 * t := by
          simp [Finset.sum_const, hcard, smul_eq_mul]; ring
      _ ≤ ∑ y ∈ Finset.univ.erase x, (aW y + swW y) := by
          refine Finset.sum_le_sum fun y hy => hne_asw y (Finset.mem_erase.mp hy).1
  have hsw_x : 4 * t ≤ swW x := by
    calc 4 * t = ∑ _k : Fin t, 4 := by simp [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ swW x := Finset.sum_le_sum fun k _ => hswK_ge x k
  have hsum_rewrite : C.sum (wV (n := n) (d := d) (t := t)) =
      (∑ i : Fin n, ∑ j : Fin n, if (Vtx.port (some (i, j)) : Vtx n d t) ∈ C then 1 else 0) +
      (if (Vtx.port none : Vtx n d t) ∈ C then 1 else 0) +
      (∑ r : Fin d, selW r) +
      (mW x + ∑ y ∈ Finset.univ.erase x, mW y) +
      (aW x + ∑ y ∈ Finset.univ.erase x, aW y) +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0) +
      (swW x + ∑ y ∈ Finset.univ.erase x, swW y) := by
    rw [sum_wV_decomp]
    have hm_sp : (∑ y : Fin d → Bool, ((if (Vtx.mPos y : Vtx n d t) ∈ C then W_m n t else 0) +
        (if (Vtx.mNeg y : Vtx n d t) ∈ C then W_m n t else 0))) =
        mW x + ∑ y ∈ Finset.univ.erase x, mW y :=
      (Finset.add_sum_erase Finset.univ mW (Finset.mem_univ x)).symm
    have ha_sp : (∑ y : Fin d → Bool, ((if (Vtx.aPos y : Vtx n d t) ∈ C then W_act n t else 0) +
        (if (Vtx.aNeg y : Vtx n d t) ∈ C then W_act n t else 0))) =
        aW x + ∑ y ∈ Finset.univ.erase x, aW y :=
      (Finset.add_sum_erase Finset.univ aW (Finset.mem_univ x)).symm
    have hsw_sp : (∑ y : Fin d → Bool, ∑ k : Fin t,
        ((if (Vtx.uSw y k : Vtx n d t) ∈ C then 4 else 0) +
         (if (Vtx.vSw y k : Vtx n d t) ∈ C then 4 else 0))) =
        swW x + ∑ y ∈ Finset.univ.erase x, swW y :=
      (Finset.add_sum_erase Finset.univ swW (Finset.mem_univ x)).symm
    rw [hm_sp, ha_sp, hsw_sp]
  have hsel_tot : ∑ r : Fin d, selW r = 2 * d * W_sel n d t := by
    simp [hsel_eq]; ring
  have hmx_not : (Vtx.mPos x : Vtx n d t) ∉ C ∧ (Vtx.mNeg x : Vtx n d t) ∉ C := by
    by_contra hm_in
    rw [not_and_or, not_not, not_not] at hm_in
    have hma_ge : W_m n t + W_act n t ≤ mW x + aW x := by
      rcases hm_in with hmp | hmn
      · by_cases hmn' : (Vtx.mNeg x : Vtx n d t) ∈ C
        · have : 2 * W_m n t ≤ mW x := by simp [mW, hmp, hmn']; omega
          unfold W_m at this ⊢; omega
        · have hap : (Vtx.aPos x : Vtx n d t) ∈ C :=
            (hcov _ _ (by simp [dirEdge])).resolve_left hmn'
          simp [mW, aW, hmp, hap]; omega
      · by_cases hmp' : (Vtx.mPos x : Vtx n d t) ∈ C
        · have : 2 * W_m n t ≤ mW x := by simp [mW, hmp', hmn]; omega
          unfold W_m at this ⊢; omega
        · have han : (Vtx.aNeg x : Vtx n d t) ∈ C :=
            (hcov _ _ (by simp [dirEdge])).resolve_left hmp'
          simp [mW, aW, hmn, han]; omega
    have hbig : W_star n d t < C.sum (wV (n := n) (d := d) (t := t)) := by
      have h_er : ∑ y ∈ Finset.univ.erase x, (aW y + swW y) =
          (∑ y ∈ Finset.univ.erase x, aW y) + ∑ y ∈ Finset.univ.erase x, swW y :=
        Finset.sum_add_distrib
      have hne_asw_split : (2 ^ d - 1) * 8 * t ≤
          (∑ y ∈ Finset.univ.erase x, aW y) + ∑ y ∈ Finset.univ.erase x, swW y := by
        rw [← h_er]; exact hne_asw_sum
      have hma_unfold : 2 * W_act n t + n + 2 ≤ mW x + aW x := by
        unfold W_m at hma_ge; omega
      rw [hsum_rewrite, hsel_tot]
      have hstar_unfold : W_star n d t = 2 * d * W_sel n d t + 2 * (2 ^ d - 1) * W_m n t +
          (2 * W_act n t + n + 1 + 4 * t) + (2 ^ d - 1) * 8 * t := by
        unfold W_star; ring
      omega
    exact absurd hle (not_le_of_gt hbig)
  have ha_x : (Vtx.aPos x : Vtx n d t) ∈ C ∧ (Vtx.aNeg x : Vtx n d t) ∈ C := by
    have h1 : (Vtx.mNeg x : Vtx n d t) ∈ C ∨ (Vtx.aPos x : Vtx n d t) ∈ C :=
      hcov _ _ (by simp [dirEdge])
    have h2 : (Vtx.mPos x : Vtx n d t) ∈ C ∨ (Vtx.aNeg x : Vtx n d t) ∈ C :=
      hcov _ _ (by simp [dirEdge])
    exact ⟨h1.resolve_left hmx_not.2, h2.resolve_left hmx_not.1⟩
  have hax_eq : aW x = 2 * W_act n t := by simp [aW, ha_x.1, ha_x.2]; ring
  have hne_a_not : ∀ y : Fin d → Bool, y ≠ x →
      (Vtx.aPos y : Vtx n d t) ∉ C ∧ (Vtx.aNeg y : Vtx n d t) ∉ C ∧
      ∀ k : Fin t, (Vtx.uSw y k : Vtx n d t) ∈ C ∧ (Vtx.vSw y k : Vtx n d t) ∈ C := by
    intro y hy
    have ha_not : (Vtx.aPos y : Vtx n d t) ∉ C ∧ (Vtx.aNeg y : Vtx n d t) ∉ C := by
      by_contra ha_in
      rw [not_and_or, not_not, not_not] at ha_in
      have hy_ge : W_act n t ≤ aW y + swW y := by
        rcases ha_in with h1 | h1 <;> simp [aW, h1] <;> omega
      have hsplit_er : ∑ y' ∈ Finset.univ.erase x, (aW y' + swW y') =
          (aW y + swW y) + ∑ y' ∈ (Finset.univ.erase x).erase y, (aW y' + swW y') := by
        rw [← Finset.add_sum_erase (Finset.univ.erase x) (fun y' => aW y' + swW y')
          (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)]
      have hcard_er2 : ((Finset.univ.erase x).erase y : Finset (Fin d → Bool)).card = 2 ^ d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        omega
      have hrest_er2 : (2 ^ d - 2) * (8 * t) ≤
          ∑ y' ∈ (Finset.univ.erase x).erase y, (aW y' + swW y') := by
        calc (2 ^ d - 2) * (8 * t)
            = ∑ _y' ∈ (Finset.univ.erase x).erase y, 8 * t := by
              simp [Finset.sum_const, hcard_er2, smul_eq_mul]
          _ ≤ ∑ y' ∈ (Finset.univ.erase x).erase y, (aW y' + swW y') := by
              refine Finset.sum_le_sum fun y' hy' => ?_
              exact hne_asw y' (Finset.mem_erase.mp (Finset.mem_erase.mp hy').2).1
      have h1_le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have h2_le : 2 ≤ 2 ^ d := by
        have : Finset.Nonempty (Finset.univ.erase x) := ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩
        have hc := Finset.card_pos.mpr this
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin] at hc
        omega
      have hbig : W_star n d t < C.sum (wV (n := n) (d := d) (t := t)) := by
        have h_er : ∑ y' ∈ Finset.univ.erase x, (aW y' + swW y') =
            (∑ y' ∈ Finset.univ.erase x, aW y') + ∑ y' ∈ Finset.univ.erase x, swW y' :=
          Finset.sum_add_distrib
        have hne_asw_split : W_act n t + (2 ^ d - 2) * (8 * t) ≤
            (∑ y' ∈ Finset.univ.erase x, aW y') + ∑ y' ∈ Finset.univ.erase x, swW y' := by
          rw [← h_er, hsplit_er]; omega
        have hmul : (2 ^ d - 1) * 8 * t = 8 * t + (2 ^ d - 2) * (8 * t) := by
          have : 2 ^ d - 1 = 1 + (2 ^ d - 2) := by omega
          rw [this]; ring
        rw [hsum_rewrite, hsel_tot, hax_eq]
        unfold W_star W_act at *
        omega
      exact absurd hle (not_le_of_gt hbig)
    refine ⟨ha_not.1, ha_not.2, fun k => ?_⟩
    cases hd : (cubes y).dir k
    · have hu : (Vtx.uSw y k : Vtx n d t) ∈ C ∨ (Vtx.aNeg y : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hd])
      have hv : (Vtx.vSw y k : Vtx n d t) ∈ C ∨ (Vtx.aPos y : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hd])
      exact ⟨hu.resolve_right ha_not.2, hv.resolve_right ha_not.1⟩
    · have hu : (Vtx.uSw y k : Vtx n d t) ∈ C ∨ (Vtx.aPos y : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hd])
      have hv : (Vtx.vSw y k : Vtx n d t) ∈ C ∨ (Vtx.aNeg y : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hd])
      exact ⟨hu.resolve_right ha_not.1, hv.resolve_right ha_not.2⟩
  let rowPort : Fin n → ℕ := fun i =>
    ∑ j : Fin n, if (Vtx.port (some (i, j)) : Vtx n d t) ∈ C then 1 else 0
  have h_row_mem : ∀ i j : Fin n, (Vtx.port (some (i, j)) : Vtx n d t) ∈ C → 1 ≤ rowPort i := by
    intro i j hij
    have hle1 := Finset.single_le_sum
      (f := fun j' : Fin n => if (Vtx.port (some (i, j')) : Vtx n d t) ∈ C then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simp [hij] : 1 ≤ if (Vtx.port (some (i, j)) : Vtx n d t) ∈ C then 1 else 0).trans hle1
  have hfree_port : ∀ i : Fin n,
      (∀ k : Fin t, i ∉ ({(cubes x).i0 k, (cubes x).i1 k, (cubes x).i2 k} : Finset (Fin n))) →
      (Vtx.port (some (i, (cubes x).base i)) : Vtx n d t) ∈ C := by
    intro i hi
    cases hs0 : S0 i ((cubes x).base i)
    · have h1 : (Vtx.port (some (i, (cubes x).base i)) : Vtx n d t) ∈ C ∨ (Vtx.mPos x : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hi, hs0])
      exact h1.resolve_right hmx_not.1
    · have h1 : (Vtx.port (some (i, (cubes x).base i)) : Vtx n d t) ∈ C ∨ (Vtx.mNeg x : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge, hi, hs0])
      exact h1.resolve_right hmx_not.2
  have hpar_port_ge : 1 ≤ (if (Vtx.port none : Vtx n d t) ∈ C then 1 else 0) +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (cubes x).base) with hs | hs
    · have hp : (Vtx.par x : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge, hs])).resolve_right hmx_not.2
      have h_le : (if (Vtx.par x : Vtx n d t) ∈ C then 1 else 0) ≤
          ∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0 :=
        Finset.single_le_sum
          (f := fun y : Fin d → Bool => if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      simp only [hp, ite_true] at h_le
      omega
    · have hp : (Vtx.port none : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge, hs])).resolve_right hmx_not.2
      simp [hp]
  let swTri : Fin t → Finset (Fin n) := fun k => {(cubes x).i0 k, (cubes x).i1 k, (cubes x).i2 k}
  let swAll : Finset (Fin n) := Finset.univ.biUnion swTri
  let freeRows : Finset (Fin n) := Finset.univ \ swAll
  have htri_card : ∀ k, (swTri k).card = 3 := by
    intro k
    have hd := (cubes x).distinct k
    dsimp only [swTri]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hd.2.1]
    · simp [hd.1, hd.2.2]
  have hswAll_card : swAll.card = 3 * t := by
    rw [Finset.card_biUnion (fun k1 _ k2 _ hne => (cubes x).disjoint k1 k2 hne)]
    rw [Finset.sum_congr rfl (fun k _ => htri_card k)]
    simp; ring
  have hswK_row : ∀ k : Fin t, 7 ≤ (∑ i ∈ swTri k, rowPort i) + swK x k := by
    intro k
    have h4 := hswK_ge x k
    by_cases hu : (Vtx.uSw x k : Vtx n d t) ∈ C <;> by_cases hv : (Vtx.vSw x k : Vtx n d t) ∈ C
    · have : swK x k = 8 := by simp [swK, hu, hv]
      omega
    · have hp0 : (Vtx.port (some ((cubes x).i0 k, (cubes x).base ((cubes x).i1 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hv
      have hp1 : (Vtx.port (some ((cubes x).i1 k, (cubes x).base ((cubes x).i2 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hv
      have hp2 : (Vtx.port (some ((cubes x).i2 k, (cubes x).base ((cubes x).i0 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hv
      have hr0 : 1 ≤ rowPort ((cubes x).i0 k) := h_row_mem _ _ hp0
      have hr1 : 1 ≤ rowPort ((cubes x).i1 k) := h_row_mem _ _ hp1
      have hr2 : 1 ≤ rowPort ((cubes x).i2 k) := h_row_mem _ _ hp2
      have hd := (cubes x).distinct k
      have hsum3 : ∑ i ∈ swTri k, rowPort i = rowPort ((cubes x).i0 k) + rowPort ((cubes x).i1 k) + rowPort ((cubes x).i2 k) := by
        dsimp only [swTri]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [hd.2.1]
        · simp [hd.1, hd.2.2]
      omega
    · have hp0 : (Vtx.port (some ((cubes x).i0 k, (cubes x).base ((cubes x).i0 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hu
      have hp1 : (Vtx.port (some ((cubes x).i1 k, (cubes x).base ((cubes x).i1 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hu
      have hp2 : (Vtx.port (some ((cubes x).i2 k, (cubes x).base ((cubes x).i2 k))) : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge])).resolve_left hu
      have hr0 : 1 ≤ rowPort ((cubes x).i0 k) := h_row_mem _ _ hp0
      have hr1 : 1 ≤ rowPort ((cubes x).i1 k) := h_row_mem _ _ hp1
      have hr2 : 1 ≤ rowPort ((cubes x).i2 k) := h_row_mem _ _ hp2
      have hd := (cubes x).distinct k
      have hsum3 : ∑ i ∈ swTri k, rowPort i = rowPort ((cubes x).i0 k) + rowPort ((cubes x).i1 k) + rowPort ((cubes x).i2 k) := by
        dsimp only [swTri]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [hd.2.1]
        · simp [hd.1, hd.2.2]
      omega
    · have : (Vtx.uSw x k : Vtx n d t) ∈ C ∨ (Vtx.vSw x k : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge])
      tauto
  have hports_split : (∑ i : Fin n, rowPort i) + swW x =
      (∑ i ∈ freeRows, rowPort i) + ∑ k : Fin t, ((∑ i ∈ swTri k, rowPort i) + swK x k) := by
    have hdisj : Disjoint freeRows swAll := Finset.sdiff_disjoint
    have hunion : freeRows ∪ swAll = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have h1 : ∑ i : Fin n, rowPort i = (∑ i ∈ freeRows, rowPort i) + ∑ i ∈ swAll, rowPort i := by
      rw [← hunion, Finset.sum_union hdisj]
    have h2 : ∑ i ∈ swAll, rowPort i = ∑ k : Fin t, ∑ i ∈ swTri k, rowPort i :=
      Finset.sum_biUnion (fun k1 _ k2 _ hne => (cubes x).disjoint k1 k2 hne)
    rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  have hfree_ge : freeRows.card ≤ ∑ i ∈ freeRows, rowPort i := by
    calc freeRows.card = ∑ _i ∈ freeRows, 1 := by simp
      _ ≤ ∑ i ∈ freeRows, rowPort i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hni : ∀ k : Fin t, i ∉ swTri k := by
            intro k hmem
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩)
          have hp := hfree_port i hni
          exact h_row_mem i ((cubes x).base i) hp
  have hfree_card : freeRows.card + 3 * t = n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) swAll
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hswAll_card] at this
    exact this
  have hsw_tot_ge : n + 4 * t ≤ (∑ i : Fin n, rowPort i) + swW x := by
    rw [hports_split]
    have h7 : 7 * t ≤ ∑ k : Fin t, ((∑ i ∈ swTri k, rowPort i) + swK x k) := by
      calc 7 * t = ∑ _k : Fin t, 7 := by simp [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun k _ => hswK_row k
    omega
  have hbudget : (∑ i : Fin n, rowPort i) + swW x +
      ((if (Vtx.port none : Vtx n d t) ∈ C then 1 else 0) +
       ∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0) ≤ n + 1 + 4 * t := by
    have hne_sw : ∑ y ∈ Finset.univ.erase x, swW y = (2 ^ d - 1) * 8 * t := by
      have hcard : (Finset.univ.erase x : Finset (Fin d → Bool)).card = 2 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      have h8 : ∀ y ∈ Finset.univ.erase x, swW y = 8 * t := fun y hy => by
        have hyx := (Finset.mem_erase.mp hy).1
        have hb := (hne_a_not y hyx).2.2
        have hk : ∀ k : Fin t, swK y k = 8 := fun k => by simp [swK, (hb k).1, (hb k).2]
        simp [swW, hk]; ring
      rw [Finset.sum_congr rfl h8, Finset.sum_const, hcard, smul_eq_mul]; ring
    have hne_a : ∑ y ∈ Finset.univ.erase x, aW y = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyx := (Finset.mem_erase.mp hy).1
      have ha := hne_a_not y hyx
      simp [aW, ha.1, ha.2.1]
    rw [hsum_rewrite, hsel_tot, hax_eq, hne_sw, hne_a] at hle
    have hmx_0 : mW x = 0 := by simp [mW, hmx_not.1, hmx_not.2]
    rw [hmx_0] at hle
    unfold W_star at hle
    dsimp only [rowPort]
    omega
  have htight_ps : (∑ i : Fin n, rowPort i) + swW x = n + 4 * t := by omega
  have htight_pp : (if (Vtx.port none : Vtx n d t) ∈ C then 1 else 0) +
      (∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0) = 1 := by omega
  have htight_free : ∀ i ∈ freeRows, rowPort i = 1 := by
    intro i hi
    by_contra hne1
    have h1 : 1 ≤ rowPort i := by
      have hni : ∀ k : Fin t, i ∉ swTri k := fun k hm =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
      have hp := hfree_port i hni
      exact h_row_mem i ((cubes x).base i) hp
    have h2 : 2 ≤ rowPort i := by omega
    have hsum_gt : freeRows.card + 1 ≤ ∑ i' ∈ freeRows, rowPort i' := by
      rw [← Finset.add_sum_erase freeRows rowPort hi]
      have hrest : freeRows.card - 1 ≤ ∑ i' ∈ freeRows.erase i, rowPort i' := by
        calc freeRows.card - 1 = ∑ _i' ∈ freeRows.erase i, 1 := by
              simp [Finset.card_erase_of_mem hi]
          _ ≤ _ := Finset.sum_le_sum fun i' hi' => by
              have hmem := (Finset.mem_erase.mp hi').2
              have hni : ∀ k : Fin t, i' ∉ swTri k := fun k hm =>
                (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
              have hp := hfree_port i' hni
              exact h_row_mem i' ((cubes x).base i') hp
      have hpos : 1 ≤ freeRows.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have h7 : 7 * t ≤ ∑ k : Fin t, ((∑ i ∈ swTri k, rowPort i) + swK x k) := by
      calc 7 * t = ∑ _k : Fin t, 7 := by simp [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun k _ => hswK_row k
    rw [hports_split] at htight_ps
    omega
  have htight_sw : ∀ k : Fin t, (∑ i ∈ swTri k, rowPort i) + swK x k = 7 := by
    intro k
    by_contra hne7
    have h8 : 8 ≤ (∑ i ∈ swTri k, rowPort i) + swK x k := by have := hswK_row k; omega
    have h7 : 7 * t + 1 ≤ ∑ k' : Fin t, ((∑ i ∈ swTri k', rowPort i) + swK x k') := by
      rw [← Finset.add_sum_erase Finset.univ (fun k' => (∑ i ∈ swTri k', rowPort i) + swK x k') (Finset.mem_univ k)]
      have hrest : 7 * (t - 1) ≤ ∑ k' ∈ Finset.univ.erase k, ((∑ i ∈ swTri k', rowPort i) + swK x k') := by
        calc 7 * (t - 1) = ∑ _k' ∈ Finset.univ.erase k, 7 := by
              simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), smul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun k' _ => hswK_row k'
      have htpos : 1 ≤ t := Fin.pos k
      omega
    rw [hports_split] at htight_ps
    omega
  let ε : Fin t → Bool := fun k => decide ((Vtx.uSw x k : Vtx n d t) ∈ C)
  have hsw_mem : ∀ k : Fin t, ((Vtx.uSw x k : Vtx n d t) ∈ C ↔ ε k = true) ∧
      ((Vtx.vSw x k : Vtx n d t) ∈ C ↔ ε k = false) := by
    intro k
    have ht := htight_sw k
    by_cases hu : (Vtx.uSw x k : Vtx n d t) ∈ C <;> by_cases hv : (Vtx.vSw x k : Vtx n d t) ∈ C
    · have : swK x k = 8 := by simp [swK, hu, hv]
      omega
    · simp [ε, hu, hv]
    · simp [ε, hu, hv]
    · have : (Vtx.uSw x k : Vtx n d t) ∈ C ∨ (Vtx.vSw x k : Vtx n d t) ∈ C :=
        hcov _ _ (by simp [dirEdge])
      tauto
  have htri_row1 : ∀ k : Fin t, rowPort ((cubes x).i0 k) = 1 ∧
      rowPort ((cubes x).i1 k) = 1 ∧ rowPort ((cubes x).i2 k) = 1 := by
    intro k
    have ht := htight_sw k
    have h4 : swK x k = 4 := by
      cases hε : ε k
      · have hu : (Vtx.uSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).1]; simp [hε]
        have hv : (Vtx.vSw x k : Vtx n d t) ∈ C := by rw [(hsw_mem k).2]; simp [hε]
        simp [swK, hu, hv]
      · have hu : (Vtx.uSw x k : Vtx n d t) ∈ C := by rw [(hsw_mem k).1]; simp [hε]
        have hv : (Vtx.vSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).2]; simp [hε]
        simp [swK, hu, hv]
    have hsum3_eq : ∑ i ∈ swTri k, rowPort i = 3 := by omega
    have hr_ge : 1 ≤ rowPort ((cubes x).i0 k) ∧ 1 ≤ rowPort ((cubes x).i1 k) ∧ 1 ≤ rowPort ((cubes x).i2 k) := by
      cases hε : ε k
      · have hu : (Vtx.uSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).1]; simp [hε]
        have hp0 : (Vtx.port (some ((cubes x).i0 k, (cubes x).base ((cubes x).i0 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hu
        have hp1 : (Vtx.port (some ((cubes x).i1 k, (cubes x).base ((cubes x).i1 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hu
        have hp2 : (Vtx.port (some ((cubes x).i2 k, (cubes x).base ((cubes x).i2 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hu
        exact ⟨h_row_mem _ _ hp0, h_row_mem _ _ hp1, h_row_mem _ _ hp2⟩
      · have hv : (Vtx.vSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).2]; simp [hε]
        have hp0 : (Vtx.port (some ((cubes x).i0 k, (cubes x).base ((cubes x).i1 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hv
        have hp1 : (Vtx.port (some ((cubes x).i1 k, (cubes x).base ((cubes x).i2 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hv
        have hp2 : (Vtx.port (some ((cubes x).i2 k, (cubes x).base ((cubes x).i0 k))) : Vtx n d t) ∈ C :=
          (hcov _ _ (by simp [dirEdge])).resolve_left hv
        exact ⟨h_row_mem _ _ hp0, h_row_mem _ _ hp1, h_row_mem _ _ hp2⟩
    have hd := (cubes x).distinct k
    have hsum3 : ∑ i ∈ swTri k, rowPort i = rowPort ((cubes x).i0 k) + rowPort ((cubes x).i1 k) + rowPort ((cubes x).i2 k) := by
      simp [swTri, Finset.sum_insert, hd.1, hd.2.1, hd.2.2]; ring
    omega
  have hport_mem : ∀ i j : Fin n,
      (Vtx.port (some (i, j)) : Vtx n d t) ∈ C ↔ (cubes x).eval ε i = j := by
    have h_ev_in : ∀ i : Fin n, (Vtx.port (some (i, (cubes x).eval ε i)) : Vtx n d t) ∈ C := by
      intro i
      by_cases hi : i ∈ swAll
      · rcases Finset.mem_biUnion.mp hi with ⟨k, _, hmem⟩
        simp only [swTri, Finset.mem_insert, Finset.mem_singleton] at hmem
        cases hε : ε k
        · have hu : (Vtx.uSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).1]; simp [hε]
          rcases hmem with rfl | rfl | rfl
          · rw [(cubes x).eval_apply_0 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hu
          · rw [(cubes x).eval_apply_1 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hu
          · rw [(cubes x).eval_apply_2 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hu
        · have hv : (Vtx.vSw x k : Vtx n d t) ∉ C := by rw [(hsw_mem k).2]; simp [hε]
          rcases hmem with rfl | rfl | rfl
          · rw [(cubes x).eval_apply_0 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hv
          · rw [(cubes x).eval_apply_1 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hv
          · rw [(cubes x).eval_apply_2 ε k, hε]; exact (hcov _ _ (by simp [dirEdge])).resolve_left hv
      · have hni : ∀ k : Fin t, i ∉ swTri k := fun k hm => hi (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
        rw [(cubes x).eval_apply_free ε hni]
        exact hfree_port i hni
    have h_row1 : ∀ i : Fin n, rowPort i = 1 := by
      intro i
      by_cases hi : i ∈ swAll
      · rcases Finset.mem_biUnion.mp hi with ⟨k, _, hmem⟩
        simp only [swTri, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact (htri_row1 k).1
        · exact (htri_row1 k).2.1
        · exact (htri_row1 k).2.2
      · exact htight_free i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
    intro i j
    constructor
    · intro hj
      by_contra hne
      have h1 : (if (Vtx.port (some (i, (cubes x).eval ε i)) : Vtx n d t) ∈ C then 1 else 0) +
          (if (Vtx.port (some (i, j)) : Vtx n d t) ∈ C then 1 else 0) ≤ rowPort i := by
        have hsub : ({(cubes x).eval ε i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          (f := fun j' => if (Vtx.port (some (i, j')) : Vtx n d t) ∈ C then 1 else 0)
        rw [Finset.sum_pair hne] at hle2
        exact hle2
      simp [h_ev_in i, hj, h_row1 i] at h1
    · intro heq; subst heq; exact h_ev_in i
  have hpp_mem : ((Vtx.port none : Vtx n d t) ∈ C ↔ Equiv.Perm.sign (cubes x).base = -1) ∧
      (∀ y : Fin d → Bool, (Vtx.par y : Vtx n d t) ∈ C ↔ y = x ∧ Equiv.Perm.sign (cubes x).base = 1) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (cubes x).base) with hs | hs
    · have hp : (Vtx.par x : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge, hs])).resolve_right hmx_not.2
      have hnone : (Vtx.port none : Vtx n d t) ∉ C := by
        intro h
        have h1 : 1 ≤ ∑ y : Fin d → Bool, if (Vtx.par y : Vtx n d t) ∈ C then 1 else 0 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x) |>.trans' (by simp [hp])
        simp only [h, ite_true] at htight_pp; omega
      have hpar_only : ∀ y : Fin d → Bool, (Vtx.par y : Vtx n d t) ∈ C ↔ y = x := by
        intro y
        constructor
        · intro hy
          by_contra hyx
          have h2 : 2 ≤ ∑ y' : Fin d → Bool, if (Vtx.par y' : Vtx n d t) ∈ C then 1 else 0 := by
            have hsub : ({x, y} : Finset (Fin d → Bool)) ⊆ Finset.univ := Finset.subset_univ _
            have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
              (f := fun y' => if (Vtx.par y' : Vtx n d t) ∈ C then 1 else 0)
            rw [Finset.sum_pair (Ne.symm hyx)] at hle2
            simpa [hp, hy] using hle2
          omega
        · rintro rfl; exact hp
      refine ⟨by simp [hnone, hs], fun y => by simp [hpar_only y, hs]⟩
    · have hp : (Vtx.port none : Vtx n d t) ∈ C :=
        (hcov _ _ (by simp [dirEdge, hs])).resolve_right hmx_not.2
      have hpar_none : ∀ y : Fin d → Bool, (Vtx.par y : Vtx n d t) ∉ C := by
        intro y hy
        have h1 : 1 ≤ ∑ y' : Fin d → Bool, if (Vtx.par y' : Vtx n d t) ∈ C then 1 else 0 :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y) |>.trans' (by simp [hy])
        simp only [hp, ite_true] at htight_pp; omega
      refine ⟨by simp [hp, hs], fun y => by simp [hpar_none y, hs]⟩
  refine ⟨x, ε, ?_⟩
  ext v
  simp only [canonV, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with (_ | ⟨i, j⟩) | r | r | r | y | y | y | y | y | ⟨y, k⟩ | ⟨y, k⟩
  · simp [inCanon, hpp_mem.1]
  · simp [inCanon, hport_mem i j]
  · simp [inCanon, (hsel_mem r).1]
  · simp [inCanon, (hsel_mem r).2.1]
  · simp [inCanon, (hsel_mem r).2.2]
  · by_cases hy : y = x <;> simp [inCanon, hy, hmx_not.1, hm_ne]
  · by_cases hy : y = x <;> simp [inCanon, hy, hmx_not.2, hm_ne]
  · by_cases hy : y = x
    · subst hy; simp [inCanon, ha_x.1]
    · simp [inCanon, hy, (hne_a_not y hy).1]
  · by_cases hy : y = x
    · subst hy; simp [inCanon, ha_x.2]
    · simp [inCanon, hy, (hne_a_not y hy).2.1]
  · simp [inCanon, hpp_mem.2 y]
  · by_cases hy : y = x
    · subst hy; simp [inCanon, (hsw_mem k).1]
    · simp [inCanon, hy, ((hne_a_not y hy).2.2 k).1]
  · by_cases hy : y = x
    · subst hy; simp [inCanon, (hsw_mem k).2]
    · simp [inCanon, hy, ((hne_a_not y hy).2.2 k).2]

private theorem host_spec_of_equiv (n d t : ℕ) (S0 : Fin n → Fin n → Bool)
    (cubes : (Fin d → Bool) → CubeData n t S0) {N : ℕ} (eV : Vtx n d t ≃ Fin N) :
    ∃ (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Option (Fin n × Fin n) ↪ Fin N) (D S : Finset (Fin N)),
      (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ z, p z ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      D.card = d ∧
      (∀ i j, p (some (i, j)) ∈ S ↔ S0 i j = true) ∧
      (let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
       let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
       let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
         (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
       (∀ C, opt C → ∃ σ, reads C σ) ∧
       ∀ σ : Equiv.Perm (Fin n),
         let A := Finset.univ.filter (fun C => opt C ∧ reads C σ)
         (∀ C ∈ A, ∀ U ∈ A, C ∩ D = U ∩ D → C = U) ∧
         A.card = (Finset.univ.filter (fun x : Fin d → Bool => ∃ ε : Fin t → Bool, (cubes x).eval ε = σ)).card) := by
  let adj : Vtx n d t → Vtx n d t → Bool := fun u v => dirEdge S0 cubes u v || dirEdge S0 cubes v u
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun e => e.1 < e.2 ∧ adj (eV.symm e.1) (eV.symm e.2) = true)
  let w : Fin N → ℕ := fun v => wV (eV.symm v)
  let p : Option (Fin n × Fin n) ↪ Fin N :=
    ⟨fun z => eV (Vtx.port z), fun z1 z2 h => by
      have h' := eV.injective h
      injection h'⟩
  let D : Finset (Fin N) := Finset.univ.filter (fun v => inDV (eV.symm v) = true)
  let S : Finset (Fin N) := Finset.univ.filter (fun v => inSV S0 cubes (eV.symm v) = true)
  refine ⟨G, w, p, D, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; exact wV_pos (eV.symm v)
  · intro e he; exact (Finset.mem_filter.mp he).2.1
  · intro z hz
    have hpz : p z = eV (Vtx.port z) := rfl
    rw [hpz] at hz
    dsimp only [D] at hz; rw [Finset.mem_filter] at hz; simp [inDV] at hz
  · intro e he h1 h2
    have hadj := (Finset.mem_filter.mp he).2.2
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h1 h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    simp only [adj, Bool.or_eq_true] at hadj
    rcases hadj with hdir | hdir
    · exact dirEdge_bipartite hdir h1 h2
    · have hb := dirEdge_bipartite hdir h2 h1
      cases hS1 : inSV S0 cubes (eV.symm e.1) <;> cases hS2 : inSV S0 cubes (eV.symm e.2) <;> simp_all
  · let fSel : Fin d ↪ Fin N := ⟨fun r => eV (Vtx.sel r),
      fun r1 r2 h => by have h' := eV.injective h; injection h'⟩
    have hfSel : ∀ r, fSel r = eV (Vtx.sel r) := fun _ => rfl
    have hbij : D = Finset.univ.map fSel := by
      ext v
      dsimp only [D]
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, hfSel]
      constructor
      · intro hv
        rcases hvv : eV.symm v with (_ | ⟨_, _⟩) | r | r | r | y | y | y | y | y | ⟨y, k⟩ | ⟨y, k⟩ <;>
          simp [hvv, inDV] at hv
        exact ⟨r, by simp [← hvv]⟩
      · rintro ⟨r, rfl⟩; simp [inDV]
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro i j
    have hpij : p (some (i, j)) = eV (Vtx.port (some (i, j))) := rfl
    rw [hpij]; dsimp only [S]; rw [Finset.mem_filter]; simp [inSV]
  · dsimp only
    let toV : Finset (Fin N) → Finset (Vtx n d t) := fun C =>
      C.map eV.symm.toEmbedding
    let ofV : Finset (Vtx n d t) → Finset (Fin N) := fun C =>
      C.map eV.toEmbedding
    have hto_of : ∀ C : Finset (Vtx n d t), toV (ofV C) = C := by
      intro C; ext v; dsimp only [toV, ofV]
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, h2⟩; simp only [Equiv.symm_apply_apply] at h2; subst h2; exact hu
      · intro hv; exact ⟨eV v, ⟨v, hv, rfl⟩, eV.symm_apply_apply v⟩
    have hof_to : ∀ C : Finset (Fin N), ofV (toV C) = C := by
      intro C; ext v; dsimp only [toV, ofV]
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, h2⟩; simp only [Equiv.apply_symm_apply] at h2; subst h2; exact hu
      · intro hv; exact ⟨eV.symm v, ⟨v, hv, rfl⟩, eV.apply_symm_apply v⟩
    have hsum_to : ∀ C : Finset (Fin N), C.sum w = (toV C).sum (wV (n := n) (d := d) (t := t)) := by
      intro C
      conv_lhs => rw [← hof_to C]
      dsimp only [ofV]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by
        dsimp only [toV] at *; simp [w]
    have hcov_iff : ∀ C : Finset (Fin N),
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covV S0 cubes (toV C) := by
      intro C
      constructor
      · intro hC u v huv
        have hne : u ≠ v := dirEdge_ne huv
        have hne_fin : eV u ≠ eV v := fun h => hne (eV.injective h)
        dsimp only [toV]
        rw [Finset.mem_map, Finset.mem_map]
        rcases lt_or_gt_of_ne hne_fin with hlt | hlt
        · have he : (eV u, eV v) ∈ G := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hlt, ?_⟩
            dsimp only [adj]; simp [huv]
          rcases hC _ he with h1 | h2
          · left; exact ⟨eV u, h1, by simp⟩
          · right; exact ⟨eV v, h2, by simp⟩
        · have he : (eV v, eV u) ∈ G := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hlt, ?_⟩
            dsimp only [adj]; simp [huv]
          rcases hC _ he with h1 | h2
          · right; exact ⟨eV v, h1, by simp⟩
          · left; exact ⟨eV u, h2, by simp⟩
      · intro hV e he
        rw [Finset.mem_filter] at he
        have hadj := he.2.2
        dsimp only [adj] at hadj
        rw [Bool.or_eq_true] at hadj
        rcases hadj with hdir | hdir
        · have h := hV _ _ hdir
          dsimp only [toV] at h; rw [Finset.mem_map, Finset.mem_map] at h
          rcases h with ⟨a, ha, h1⟩ | ⟨b, hb, h2⟩
          · left; have h1' : a = e.1 := eV.symm.injective h1; exact h1' ▸ ha
          · right; have h2' : b = e.2 := eV.symm.injective h2; exact h2' ▸ hb
        · have h := hV _ _ hdir
          dsimp only [toV] at h; rw [Finset.mem_map, Finset.mem_map] at h
          rcases h with ⟨a, ha, h1⟩ | ⟨b, hb, h2⟩
          · right; have h1' : a = e.2 := eV.symm.injective h1; exact h1' ▸ ha
          · left; have h2' : b = e.1 := eV.symm.injective h2; exact h2' ▸ hb
    have hopt_iff : ∀ C : Finset (Fin N),
        ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ↔
        ∃ x ε, C = ofV (canonV cubes x ε) := by
      intro C
      constructor
      · rintro ⟨hcovC, hminC⟩
        have hcovV : covV S0 cubes (toV C) := (hcov_iff C).mp hcovC
        let B0 := ofV (canonV cubes (fun _ => false) (fun _ => false))
        have hcovB0 : ∀ e ∈ G, e.1 ∈ B0 ∨ e.2 ∈ B0 := by
          rw [hcov_iff, hto_of]
          exact canonV_cov cubes _ _
        have hle : (toV C).sum (wV (n := n) (d := d) (t := t)) ≤ W_star n d t := by
          rw [← hsum_to C]
          calc C.sum w ≤ B0.sum w := hminC B0 hcovB0
            _ = (canonV cubes _ _).sum (wV (n := n) (d := d) (t := t)) := by rw [hsum_to, hto_of]
            _ = W_star n d t := canonV_sum cubes _ _
        rcases optV_eq_canonV cubes hcovV hle with ⟨x, ε, hC⟩
        refine ⟨x, ε, ?_⟩
        rw [← hof_to C, hC]
      · rintro ⟨x, ε, rfl⟩
        refine ⟨(hcov_iff _).mpr (by rw [hto_of]; exact canonV_cov cubes x ε), fun B hB => ?_⟩
        have hcovB : covV S0 cubes (toV B) := (hcov_iff B).mp hB
        by_contra hlt
        push_neg at hlt
        have hleB : (toV B).sum (wV (n := n) (d := d) (t := t)) ≤ W_star n d t := by
          rw [← hsum_to B]
          have h1 : (ofV (canonV cubes x ε)).sum w = W_star n d t := by
            rw [hsum_to, hto_of, canonV_sum]
          omega
        rcases optV_eq_canonV cubes hcovB hleB with ⟨x', ε', hB'⟩
        have hsum_eq : B.sum w = (ofV (canonV cubes x ε)).sum w := by
          rw [hsum_to B, hB', canonV_sum, hsum_to, hto_of, canonV_sum]
        omega
    have hreads_canon : ∀ x ε σ,
        ((∀ i j, p (some (i, j)) ∈ ofV (canonV cubes x ε) ↔ σ i = j) ∧
         (p none ∈ ofV (canonV cubes x ε) ↔ Equiv.Perm.sign σ = -1)) ↔
        (cubes x).eval ε = σ := by
      intro x ε σ
      have hp_eq : ∀ z, p z = eV (Vtx.port z) := fun _ => rfl
      have h_map : ∀ z, eV (Vtx.port z) ∈ ofV (canonV cubes x ε) ↔
          (Vtx.port z : Vtx n d t) ∈ canonV cubes x ε := fun z => by
        dsimp only [ofV]; rw [Finset.mem_map]; simp
      have hin_some : ∀ i j, (Vtx.port (some (i, j)) : Vtx n d t) ∈ canonV cubes x ε ↔
          (cubes x).eval ε i = j := fun i j => by simp [canonV, inCanon]
      have hin_none : (Vtx.port none : Vtx n d t) ∈ canonV cubes x ε ↔
          Equiv.Perm.sign (cubes x).base = -1 := by simp [canonV, inCanon]
      simp only [hp_eq, h_map, hin_some, hin_none]
      constructor
      · rintro ⟨h1, _⟩
        exact Equiv.Perm.ext fun i => ((h1 i ((cubes x).eval ε i)).mp rfl).symm
      · rintro rfl
        exact ⟨fun i j => Iff.rfl, by rw [(cubes x).sign_eval ε]⟩
    constructor
    · intro C hopt
      rcases (hopt_iff C).mp hopt with ⟨x, ε, rfl⟩
      exact ⟨(cubes x).eval ε, (hreads_canon x ε _).mpr rfl⟩
    · intro σ
      constructor
      · intro C hC U hU hCD
        rcases Finset.mem_filter.mp hC with ⟨_, hoptC, hreadsC⟩
        rcases Finset.mem_filter.mp hU with ⟨_, hoptU, hreadsU⟩
        rcases (hopt_iff C).mp hoptC with ⟨xC, εC, rfl⟩
        rcases (hopt_iff U).mp hoptU with ⟨xU, εU, rfl⟩
        have hx : xC = xU := by
          ext r
          have hmem : eV (Vtx.sel r) ∈ ofV (canonV cubes xC εC) ∩ D ↔
              eV (Vtx.sel r) ∈ ofV (canonV cubes xU εU) ∩ D := by rw [hCD]
          have hD : eV (Vtx.sel r) ∈ D := by dsimp only [D]; rw [Finset.mem_filter]; simp [inDV]
          simp only [Finset.mem_inter, hD, and_true, ofV, Finset.mem_map, Equiv.toEmbedding_apply,
            eV.apply_eq_iff_eq, exists_eq_right] at hmem
          have hs1 : (Vtx.sel r : Vtx n d t) ∈ canonV cubes xC εC ↔ xC r = true := by
            simp [canonV, inCanon]
          have hs2 : (Vtx.sel r : Vtx n d t) ∈ canonV cubes xU εU ↔ xU r = true := by
            simp [canonV, inCanon]
          rw [hs1, hs2] at hmem
          exact Bool.eq_iff_iff.mpr hmem
        subst hx
        have hevC : (cubes xC).eval εC = σ := (hreads_canon xC εC σ).mp hreadsC
        have hevU : (cubes xC).eval εU = σ := (hreads_canon xC εU σ).mp hreadsU
        have hε : εC = εU := (cubes xC).eval_injective (hevC.trans hevU.symm)
        subst hε
        rfl
      · have h_eq : (Finset.univ.filter (fun C : Finset (Fin N) =>
            ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
            ((∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)))) =
            (Finset.univ.filter (fun x : Fin d → Bool => ∃ ε : Fin t → Bool, (cubes x).eval ε = σ)).attach.map
              ⟨fun ⟨x, hx⟩ => ofV (canonV cubes x (Classical.choose (Finset.mem_filter.mp hx).2)), by
                rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ h
                dsimp only at h
                have hx_eq : x1 = x2 := by
                  ext r
                  have hmem : eV (Vtx.sel r) ∈ ofV (canonV cubes x1 (Classical.choose (Finset.mem_filter.mp hx1).2)) ↔
                      eV (Vtx.sel r) ∈ ofV (canonV cubes x2 (Classical.choose (Finset.mem_filter.mp hx2).2)) := by
                    rw [h]
                  have hs : ∀ x' ε', eV (Vtx.sel r) ∈ ofV (canonV cubes x' ε') ↔ x' r = true :=
                    fun x' ε' => by dsimp only [ofV]; rw [Finset.mem_map]; simp [canonV, inCanon]
                  rw [hs, hs] at hmem
                  exact Bool.eq_iff_iff.mpr hmem
                subst hx_eq; rfl⟩ := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists]
          constructor
          · rintro ⟨hoptC, hreadsC⟩
            rcases (hopt_iff C).mp hoptC with ⟨x, ε, rfl⟩
            have hev : (cubes x).eval ε = σ := (hreads_canon x ε σ).mp hreadsC
            have hex : ∃ ε', (cubes x).eval ε' = σ := ⟨ε, hev⟩
            exact ⟨x, hex, congrArg (fun ε' => ofV (canonV cubes x ε'))
              ((cubes x).eval_injective
                (Eq.trans (Classical.choose_spec (p := fun ε' => (cubes x).eval ε' = σ) _) hev.symm))⟩
          · rintro ⟨x, hex, rfl⟩
            have hev := Classical.choose_spec hex
            exact ⟨(hopt_iff _).mpr ⟨x, _, rfl⟩, (hreads_canon x _ σ).mpr hev⟩
        rw [h_eq, Finset.card_map, Finset.card_attach]

theorem host_spec (n d t : ℕ) (S0 : Fin n → Fin n → Bool)
    (cubes : (Fin d → Bool) → CubeData n t S0) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Option (Fin n × Fin n) ↪ Fin N) (D S : Finset (Fin N)),
      (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ z, p z ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      D.card = d ∧
      (∀ i j, p (some (i, j)) ∈ S ↔ S0 i j = true) ∧
      (let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
       let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
       let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
         (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
       (∀ C, opt C → ∃ σ, reads C σ) ∧
       ∀ σ : Equiv.Perm (Fin n),
         let A := Finset.univ.filter (fun C => opt C ∧ reads C σ)
         (∀ C ∈ A, ∀ U ∈ A, C ∩ D = U ∩ D → C = U) ∧
         A.card = (Finset.univ.filter (fun x : Fin d → Bool => ∃ ε : Fin t → Bool, (cubes x).eval ε = σ)).card) :=
  ⟨Fintype.card (Vtx n d t), host_spec_of_equiv n d t S0 cubes (Fintype.equivFin (Vtx n d t))⟩

end HostGraph

end PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget

namespace PEqualNP.Outside.L_pcx_562_aux.p566.Concentration

def L_param (n : ℕ) : ℕ := 6400 * (1 + Nat.log 2 (n + 2))
def n0 : ℕ := 2 ^ 22

lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 by
    have ht := h |u| (abs_nonneg u)
    rw [Real.cosh_abs, sq_abs] at ht
    have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
    calc Real.cosh u = Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left ht hpos.le
      _ = Real.exp (u ^ 2 / 2) := mul_one _
  intro t ht
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * Real.cosh x) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    convert h1.sub h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hg_deriv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := by
    intro x hx
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  let f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp (-(x ^ 2 / 2)) * (-g x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * (-x)) x :=
      h1.exp
    convert h2.mul (Real.hasDerivAt_cosh x) using 1
    dsimp only [g]; ring
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hf_deriv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr (hg_nonneg x hx0))
  have h0 : f 0 = 1 := by simp [f]
  rw [← h0]
  exact hf_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma bool_mgf_bound : ∀ (M : ℕ) (F : (Fin M → Bool) → ℝ) (c : ℝ), 0 ≤ c →
    (∀ (x : Fin M → Bool) (i : Fin M) (b : Bool), |F x - F (Function.update x i b)| ≤ c) →
    ∀ lam : ℝ,
      let mu : ℝ := (∑ x : Fin M → Bool, F x) / (2 ^ M : ℝ)
      ∑ x : Fin M → Bool, Real.exp (lam * (F x - mu)) ≤
        (2 ^ M : ℝ) * Real.exp (lam ^ 2 * (M : ℝ) * c ^ 2 / 8)
  | 0, F, c, hc, hdiff, lam => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x _
    have hmu : (∑ x : Fin 0 → Bool, F x) / (2 ^ 0 : ℝ) = F (fun i => i.elim0) := by
      rw [huniv]; simp
    dsimp only
    rw [hmu, huniv]; simp
  | M + 1, F, c, hc, hdiff, lam => by
    dsimp only
    let consB : Bool → (Fin M → Bool) → (Fin (M + 1) → Bool) := fun b y => Fin.cons (α := fun _ => Bool) b y
    let G : (Fin M → Bool) → ℝ := fun y => (F (consB false y) + F (consB true y)) / 2
    have hsum_split : ∀ H : (Fin (M + 1) → Bool) → ℝ,
        ∑ x : Fin (M + 1) → Bool, H x =
        ∑ y : Fin M → Bool, (H (consB false y) + H (consB true y)) := by
      intro H
      let e : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
        { toFun := fun p => consB p.1 p.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun ⟨b, y⟩ => by
            ext1
            · simp [consB]
            · ext i; simp [consB, Fin.tail]
          right_inv := fun x => by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [consB, Fin.tail] }
      rw [← Fintype.sum_equiv e (fun p => H (consB p.1 p.2)) H (fun x => by
        dsimp only [e, consB]
        congr 1)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => add_comm _ _
    have hmu_eq : (∑ x : Fin (M + 1) → Bool, F x) / (2 ^ (M + 1) : ℝ) =
        (∑ y : Fin M → Bool, G y) / (2 ^ M : ℝ) := by
      rw [hsum_split F]
      have : ∑ y : Fin M → Bool, (F (consB false y) + F (consB true y)) =
          2 * ∑ y : Fin M → Bool, G y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by dsimp only [G]; ring
      rw [this, pow_succ']
      field_simp
    have hG_diff : ∀ (y : Fin M → Bool) (i : Fin M) (b : Bool),
        |G y - G (Function.update y i b)| ≤ c := by
      intro y i b
      have hf0 : consB false (Function.update y i b) = Function.update (consB false y) i.succ b := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [consB, Function.update, Ne.symm (Fin.succ_ne_zero i)]
        · intro k; simp [consB, Function.update]
      have hf1 : consB true (Function.update y i b) = Function.update (consB true y) i.succ b := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [consB, Function.update, Ne.symm (Fin.succ_ne_zero i)]
        · intro k; simp [consB, Function.update]
      have h1 := hdiff (consB false y) i.succ b
      have h2 := hdiff (consB true y) i.succ b
      rw [← hf0] at h1
      rw [← hf1] at h2
      have htri : |G y - G (Function.update y i b)| ≤
          (|F (consB false y) - F (consB false (Function.update y i b))| +
           |F (consB true y) - F (consB true (Function.update y i b))|) / 2 := by
        dsimp only [G]
        have heq : (F (consB false y) + F (consB true y)) / 2 -
            (F (consB false (Function.update y i b)) + F (consB true (Function.update y i b))) / 2 =
            ((F (consB false y) - F (consB false (Function.update y i b))) +
             (F (consB true y) - F (consB true (Function.update y i b)))) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      linarith
    have hIH := bool_mgf_bound M G c hc hG_diff lam
    dsimp only at hIH
    rw [← hmu_eq] at hIH
    set mu := (∑ x : Fin (M + 1) → Bool, F x) / (2 ^ (M + 1) : ℝ)
    rw [hsum_split (fun x => Real.exp (lam * (F x - mu)))]
    have hstep : ∀ y : Fin M → Bool,
        Real.exp (lam * (F (consB false y) - mu)) + Real.exp (lam * (F (consB true y) - mu)) ≤
        2 * Real.exp (lam ^ 2 * c ^ 2 / 8) * Real.exp (lam * (G y - mu)) := by
      intro y
      let δ := (F (consB true y) - F (consB false y)) / 2
      have hδ_bound : |δ| ≤ c / 2 := by
        have hup : consB true y = Function.update (consB false y) 0 true := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp [consB, Function.update]
        have hd := hdiff (consB false y) 0 true
        rw [← hup] at hd
        rw [abs_sub_comm] at hd
        dsimp only [δ]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hδ2 : δ ^ 2 ≤ c ^ 2 / 4 := by
        calc δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
          _ ≤ (c / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg δ]) hδ_bound
          _ = c ^ 2 / 4 := by ring
      have hF0 : F (consB false y) - mu = (G y - mu) - δ := by dsimp only [G, δ]; ring
      have hF1 : F (consB true y) - mu = (G y - mu) + δ := by dsimp only [G, δ]; ring
      rw [hF0, hF1]
      have hexp : Real.exp (lam * (G y - mu - δ)) + Real.exp (lam * (G y - mu + δ)) =
          2 * Real.cosh (lam * δ) * Real.exp (lam * (G y - mu)) := by
        have he1 : Real.exp (lam * (G y - mu - δ)) = Real.exp (-(lam * δ)) * Real.exp (lam * (G y - mu)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (lam * (G y - mu + δ)) = Real.exp (lam * δ) * Real.exp (lam * (G y - mu)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1, he2, Real.cosh_eq]
        ring
      rw [hexp]
      have hcosh : Real.cosh (lam * δ) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
        calc Real.cosh (lam * δ) ≤ Real.exp ((lam * δ) ^ 2 / 2) := cosh_le_exp_half_sq _
          _ ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
              refine Real.exp_le_exp.mpr ?_
              have : (lam * δ) ^ 2 / 2 = (lam ^ 2 / 2) * δ ^ 2 := by ring
              rw [this]
              have : lam ^ 2 * c ^ 2 / 8 = (lam ^ 2 / 2) * (c ^ 2 / 4) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have hexp_pos : 0 ≤ Real.exp (lam * (G y - mu)) := (Real.exp_pos _).le
      nlinarith
    calc ∑ y : Fin M → Bool,
          (Real.exp (lam * (F (consB false y) - mu)) + Real.exp (lam * (F (consB true y) - mu)))
        ≤ ∑ y : Fin M → Bool, (2 * Real.exp (lam ^ 2 * c ^ 2 / 8) * Real.exp (lam * (G y - mu))) :=
          Finset.sum_le_sum fun y _ => hstep y
      _ = 2 * Real.exp (lam ^ 2 * c ^ 2 / 8) * ∑ y : Fin M → Bool, Real.exp (lam * (G y - mu)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.exp (lam ^ 2 * c ^ 2 / 8) *
            ((2 ^ M : ℝ) * Real.exp (lam ^ 2 * (M : ℝ) * c ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hIH (by positivity)
      _ = (2 ^ (M + 1) : ℝ) * Real.exp (lam ^ 2 * ((M + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
          have hexp_mul : Real.exp (lam ^ 2 * c ^ 2 / 8) * Real.exp (lam ^ 2 * (M : ℝ) * c ^ 2 / 8) =
              Real.exp (lam ^ 2 * ((M + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
            rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring
          rw [← hexp_mul, pow_succ']
          ring

lemma bool_mcdiarmid (M : ℕ) (F : (Fin M → Bool) → ℝ) (c Δ : ℝ) (hM : 0 < M) (hc : 0 < c)
    (hΔ : 0 ≤ Δ)
    (hdiff : ∀ (x : Fin M → Bool) (i : Fin M) (b : Bool), |F x - F (Function.update x i b)| ≤ c) :
    let mu : ℝ := (∑ x : Fin M → Bool, F x) / (2 ^ M : ℝ)
    ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |F x - mu|)).card : ℝ) ≤
      2 * (2 ^ M : ℝ) * Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * c ^ 2))) := by
  intro mu
  have h_one : ∀ (G : (Fin M → Bool) → ℝ),
      (∀ (x : Fin M → Bool) (i : Fin M) (b : Bool), |G x - G (Function.update x i b)| ≤ c) →
      let muG : ℝ := (∑ x : Fin M → Bool, G x) / (2 ^ M : ℝ)
      ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ G x - muG)).card : ℝ) ≤
        (2 ^ M : ℝ) * Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * c ^ 2))) := by
    intro G hGd muG
    let lam := 4 * Δ / ((M : ℝ) * c ^ 2)
    have hlam : 0 ≤ lam := by positivity
    have hmgf := bool_mgf_bound M G c hc.le hGd lam
    dsimp only at hmgf
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hfilt : ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ G x - muG)).card : ℝ) *
        Real.exp (lam * Δ) ≤ ∑ x : Fin M → Bool, Real.exp (lam * (G x - muG)) := by
      have : ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ G x - muG)).card : ℝ) *
          Real.exp (lam * Δ) =
          ∑ _x ∈ Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ G x - muG), Real.exp (lam * Δ) := by
        simp [Finset.sum_const]
      rw [this]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun x : Fin M → Bool => Δ ≤ G x - muG) Finset.univ)
        (fun _ _ _ => (Real.exp_pos _).le) |>.trans' ?_
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hlam)
    have hexp_eq : Real.exp (lam ^ 2 * (M : ℝ) * c ^ 2 / 8) * Real.exp (-(lam * Δ)) =
        Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * c ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [lam]
      field_simp
      ring
    have hpos_e : 0 < Real.exp (lam * Δ) := Real.exp_pos _
    calc ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ G x - muG)).card : ℝ)
        ≤ (∑ x : Fin M → Bool, Real.exp (lam * (G x - muG))) * Real.exp (-(lam * Δ)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos_e]; exact hfilt
      _ ≤ ((2 ^ M : ℝ) * Real.exp (lam ^ 2 * (M : ℝ) * c ^ 2 / 8)) * Real.exp (-(lam * Δ)) :=
          mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = (2 ^ M : ℝ) * Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * c ^ 2))) := by
          rw [mul_assoc, hexp_eq]
  have h1 := h_one F hdiff
  have h2 := h_one (fun x => -F x) (fun x i b => by
    rw [show -F x - -F (Function.update x i b) = -(F x - F (Function.update x i b)) from by ring, abs_neg]
    exact hdiff x i b)
  have hmu_neg : (∑ x : Fin M → Bool, -F x) / (2 ^ M : ℝ) = -mu := by
    simp [mu, Finset.sum_neg_distrib, neg_div]
  dsimp only at h1 h2
  rw [hmu_neg] at h2
  have hsub : Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |F x - mu|) ⊆
      Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ F x - mu) ∪
      Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ -F x - -mu) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases le_abs.mp hx with h | h
    · left; exact h
    · right; linarith
  have hcard_le : ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |F x - mu|)).card : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ F x - mu)).card : ℝ) +
      ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ -F x - -mu)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

section MaskExistence

def hitsMask {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true)).card

lemma card_masks_eq (n : ℕ) :
    (Finset.univ : Finset (Fin n → Fin n → Bool)).card = 2 ^ (n * n) := by
  simp [Fintype.card_bool, Fintype.card_fin, pow_mul]

lemma hit_layer_fibers (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : ℕ) :
    (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool => hitsMask S0 σ = h)).card * 2 ^ n =
    n.choose h * 2 ^ (n * n) := by
  let diag : Fin n → Fin n × Fin n := fun i => (i, σ i)
  let onDiag : Finset (Fin n × Fin n) := Finset.univ.image diag
  have hdiag_inj : Function.Injective diag := fun i1 i2 heq => (Prod.ext_iff.mp heq).1
  have honDiag_card : onDiag.card = n := by
    rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ, Fintype.card_fin]
  let offDiag : Finset (Fin n × Fin n) := Finset.univ \ onDiag
  have hoff_card : offDiag.card + n = n * n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n × Fin n)) onDiag
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      honDiag_card] at this
    exact this
  let eS : (Fin n → Fin n → Bool) ≃ (Fin n → Bool) × (offDiag → Bool) :=
    { toFun := fun S0 => (fun i => S0 i (σ i), fun p => S0 p.1.1 p.1.2)
      invFun := fun ⟨d, o⟩ i j =>
        if hij : (i, j) ∈ onDiag then
          d i
        else
          o ⟨(i, j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hij⟩⟩
      left_inv := fun S0 => by
        ext i j
        by_cases hij : (i, j) ∈ onDiag
        · simp only [hij, ↓reduceDIte]
          rcases Finset.mem_image.mp hij with ⟨i', _, hi'⟩
          have : i' = i := (Prod.ext_iff.mp hi').1
          have : σ i' = j := (Prod.ext_iff.mp hi').2
          subst_vars; rfl
        · simp [hij]
      right_inv := fun ⟨d, o⟩ => by
        ext1
        · ext i
          have hi : (i, σ i) ∈ onDiag := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          simp [hi]
        · ext ⟨⟨i, j⟩, hij⟩
          have hnot : (i, j) ∉ onDiag := (Finset.mem_sdiff.mp hij).2
          simp [hnot] }
  have hcard_d : (Finset.univ.filter (fun d : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => d i = true)).card = h)).card = n.choose h := by
    let eSet : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun d => Finset.univ.filter (fun i => d i = true)
        invFun := fun s i => decide (i ∈ s)
        left_inv := fun d => by ext i; simp
        right_inv := fun s => by ext i; simp }
    have hfilt : (Finset.univ.filter (fun d : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => d i = true)).card = h)) =
        (Finset.powersetCard h (Finset.univ : Finset (Fin n))).map eSet.symm.toEmbedding := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hd; exact ⟨eSet d, hd, eSet.symm_apply_apply d⟩
      · rintro ⟨s, hs, rfl⟩; simpa [eSet] using hs
    rw [hfilt, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbij : (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool => hitsMask S0 σ = h)).card =
      (Finset.univ.filter (fun d : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => d i = true)).card = h)).card *
      (Finset.univ : Finset (offDiag → Bool)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun S0 _ => eS S0) ?_ ?_ ?_
    · intro S0 hS0
      rw [Finset.mem_filter] at hS0
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hS0.2⟩, Finset.mem_univ _⟩
    · intro a _ b _ hab; exact eS.injective hab
    · rintro ⟨d, o⟩ hdo
      rw [Finset.mem_product, Finset.mem_filter] at hdo
      refine ⟨eS.symm (d, o), ?_, eS.apply_symm_apply (d, o)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have he : ∀ i : Fin n, eS.symm (d, o) i (σ i) = d i := fun i =>
        congrArg (fun p => p.1 i) (eS.apply_symm_apply (d, o))
      simp only [hitsMask, he]; exact hdo.1.2
  rw [hbij, hcard_d]
  have hoff_bool : (Finset.univ : Finset (offDiag → Bool)).card = 2 ^ offDiag.card := by
    simp [Fintype.card_bool]
  rw [hoff_bool, mul_assoc, ← pow_add, hoff_card]

def hitBadSet (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  (Finset.range (n + 1)).biUnion fun h =>
    Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
      4 * (n + 1) * n.factorial * n.choose h <
      2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card)

lemma hit_layer_bad_card_range (n : ℕ) :
    4 * (hitBadSet n).card ≤ 2 ^ (n * n) := by
  let badH : ℕ → Finset (Fin n → Fin n → Bool) := fun h =>
    Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
      4 * (n + 1) * n.factorial * n.choose h <
      2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card)
  have hbadH_bound : ∀ h ∈ Finset.range (n + 1), 4 * (n + 1) * (badH h).card ≤ 2 ^ (n * n) := by
    intro h hh
    have hh_le : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hch_pos : 0 < n.choose h := Nat.choose_pos hh_le
    have hfact_pos : 0 < n.factorial := Nat.factorial_pos n
    have hsum_eq : ∑ S0 : Fin n → Fin n → Bool,
        2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card =
        n.factorial * n.choose h * 2 ^ (n * n) := by
      rw [← Finset.mul_sum]
      have hswap : (∑ S0 : Fin n → Fin n → Bool,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card) =
          ∑ σ : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool => hitsMask S0 σ = h)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap, mul_comm (2 ^ n), Finset.sum_mul]
      have hconst : ∀ σ : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool => hitsMask S0 σ = h)).card * 2 ^ n =
          n.choose h * 2 ^ (n * n) := fun σ => hit_layer_fibers n σ h
      rw [Finset.sum_congr rfl (fun σ _ => hconst σ)]
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      ring
    have hmarkov : (badH h).card * (4 * (n + 1) * n.factorial * n.choose h) ≤
        n.factorial * n.choose h * 2 ^ (n * n) := by
      calc (badH h).card * (4 * (n + 1) * n.factorial * n.choose h)
          = ∑ _S0 ∈ badH h, (4 * (n + 1) * n.factorial * n.choose h) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ S0 ∈ badH h,
            2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card := by
            refine Finset.sum_le_sum fun S0 hS0 => ?_
            exact le_of_lt (Finset.mem_filter.mp hS0).2
        _ ≤ ∑ S0 : Fin n → Fin n → Bool,
            2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card := by
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = n.factorial * n.choose h * 2 ^ (n * n) := hsum_eq
    have hmul_pos : 0 < n.factorial * n.choose h := Nat.mul_pos hfact_pos hch_pos
    have hmarkov2 : (4 * (n + 1) * (badH h).card) * (n.factorial * n.choose h) ≤
        2 ^ (n * n) * (n.factorial * n.choose h) := by
      linarith
    exact Nat.le_of_mul_le_mul_right hmarkov2 hmul_pos
  have htot : 4 * (n + 1) * (hitBadSet n).card ≤ (n + 1) * 2 ^ (n * n) := by
    calc 4 * (n + 1) * (hitBadSet n).card
        ≤ 4 * (n + 1) * ∑ h ∈ Finset.range (n + 1), (badH h).card := by
          exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ h ∈ Finset.range (n + 1), 4 * (n + 1) * (badH h).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _h ∈ Finset.range (n + 1), 2 ^ (n * n) :=
          Finset.sum_le_sum fun h hh => hbadH_bound h hh
      _ = (n + 1) * 2 ^ (n * n) := by simp [Finset.sum_const, smul_eq_mul]
  have h_re : 4 * (hitBadSet n).card * (n + 1) ≤ 2 ^ (n * n) * (n + 1) := by linarith
  exact Nat.le_of_mul_le_mul_right h_re (Nat.succ_pos n)

lemma hit_layer_all_of_range {n : ℕ} {S0 : Fin n → Fin n → Bool}
    (h : ∀ h ∈ Finset.range (n + 1),
      2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
        4 * (n + 1) * n.factorial * n.choose h) :
    ∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
      4 * (n + 1) * n.factorial * n.choose h := by
  intro k
  by_cases hk : k ≤ n
  · exact h k (Finset.mem_range.mpr (by omega))
  · have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = k) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have hle : hitsMask S0 σ ≤ n := by
        simpa [hitsMask] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
      omega
    rw [hempty]; simp

lemma hit_layer_of_not_mem {n : ℕ} {S0 : Fin n → Fin n → Bool} (hS0 : S0 ∉ hitBadSet n) :
    ∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
      4 * (n + 1) * n.factorial * n.choose h := by
  refine hit_layer_all_of_range fun h hh => ?_
  by_contra hlt
  push Not at hlt
  exact hS0 (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ S0, hlt⟩⟩)

end MaskExistence

section TriDiscrepancy

def triCount {n : ℕ} (S0 : Fin n → Fin n → Bool) (U : Finset (Fin n)) (f : Fin n → Fin n)
    (c : Bool) : ℕ :=
  ((U ×ˢ U ×ˢ U).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
    S0 t.1 (f t.2.1) = c ∧ S0 t.2.1 (f t.2.2) = c ∧ S0 t.2.2 (f t.1) = c)).card

def triCountSub {n : ℕ} (S0 : Fin n → Fin n → Bool) (U : Finset (Fin n)) (f : U → Fin n)
    (c : Bool) : ℕ :=
  ((U.attach ×ˢ U.attach ×ˢ U.attach).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
    S0 t.1.1 (f t.2.1) = c ∧ S0 t.2.1.1 (f t.2.2) = c ∧ S0 t.2.2.1 (f t.1) = c)).card

lemma triCount_eq_triCountSub {n : ℕ} (S0 : Fin n → Fin n → Bool) (U : Finset (Fin n))
    (f : Fin n → Fin n) (c : Bool) :
    triCount S0 U f c = triCountSub S0 U (fun u => f u.1) c := by
  symm
  dsimp only [triCount, triCountSub]
  refine Finset.card_bij (fun (t : U × U × U) _ => (t.1.1, t.2.1.1, t.2.2.1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at ht ⊢
    rcases ht with ⟨h12, h23, h13, hs1, hs2, hs3⟩
    refine ⟨⟨t.1.2, t.2.1.2, t.2.2.2⟩, ?_, ?_, ?_, hs1, hs2, hs3⟩
    · exact fun h => h12 (Subtype.ext h)
    · exact fun h => h23 (Subtype.ext h)
    · exact fun h => h13 (Subtype.ext h)
  · intro a _ b _ h
    rcases a with ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩
    rcases b with ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨ht1, ht2, ht3⟩, h12, h23, h13, hs1, hs2, hs3⟩
    refine ⟨(⟨t.1, ht1⟩, ⟨t.2.1, ht2⟩, ⟨t.2.2, ht3⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and]
    exact ⟨fun h => h12 (congrArg Subtype.val h),
      fun h => h23 (congrArg Subtype.val h), fun h => h13 (congrArg Subtype.val h), hs1, hs2, hs3⟩

private lemma distinct_triples_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s ×ˢ s ×ˢ s).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card =
    s.card * (s.card - 1) * (s.card - 2) := by
  have h1 : (s ×ˢ s ×ˢ s).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) =
      s.biUnion (fun a => (s.erase a).biUnion (fun b => ((s.erase a).erase b).map
        ⟨fun c => (a, b, c), fun c1 c2 h => by simpa using h⟩)) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hbc, hac⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl⟩
    · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, heq⟩
      change (a', b', c') = (a, b, c) at heq
      rw [Prod.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨ha', hb', hc'⟩, hba'.symm, hcb'.symm, hca'.symm⟩
  rw [h1, Finset.card_biUnion]
  · have h_disj_b : ∀ a ∈ s, (∑ b ∈ s.erase a, (((s.erase a).erase b).map
        ⟨fun c => (a, b, c), fun c1 c2 h => by simpa using h⟩).card) =
        ((s.erase a).biUnion fun b => ((s.erase a).erase b).map
          ⟨fun c => (a, b, c), fun c1 c2 h => by simpa using h⟩).card := by
      intro a _
      symm
      refine Finset.card_biUnion fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      simp only [Finset.mem_map] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩
      rcases ht2 with ⟨_, _, h⟩
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      exact hne h.2.1.symm
    have hinner : ∀ a ∈ s, ∑ b ∈ s.erase a, (((s.erase a).erase b).map
        ⟨fun c => (a, b, c), fun c1 c2 h => by simpa using h⟩).card =
        (s.card - 1) * (s.card - 2) := by
      intro a ha
      have hconst : ∀ b ∈ s.erase a, (((s.erase a).erase b).map
          ⟨fun c => (a, b, c), fun c1 c2 h => by simpa using h⟩).card = s.card - 2 := by
        intro b hb
        rw [Finset.card_map, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun a ha => by rw [← h_disj_b a ha, hinner a ha])]
    simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro a1 _ a2 _ hne
    exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Finset.mem_biUnion, Finset.mem_map] at ht1 ht2
      rcases ht1 with ⟨_, _, _, _, rfl⟩
      rcases ht2 with ⟨_, _, _, _, h⟩
      exact hne (Prod.ext_iff.mp h).1.symm

private lemma bool_three_bits_count (M : ℕ) (k1 k2 k3 : Fin M) (h12 : k1 ≠ k2) (h23 : k2 ≠ k3)
    (h13 : k1 ≠ k3) (c : Bool) :
    (Finset.univ.filter (fun x : Fin M → Bool => x k1 = c ∧ x k2 = c ∧ x k3 = c)).card * 8 =
    2 ^ M := by
  let S3 : Finset (Fin M) := {k1, k2, k3}
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  let R : Finset (Fin M) := Finset.univ \ S3
  have hR_card : R.card + 3 = M := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin M)) S3
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hS3_card] at this
    exact this
  let e : (Fin M → Bool) ≃ (S3 → Bool) × (R → Bool) :=
    { toFun := fun x => (fun k => x k.1, fun k => x k.1)
      invFun := fun ⟨a, b⟩ k =>
        if hk : k ∈ S3 then a ⟨k, hk⟩ else b ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩
      left_inv := fun x => by ext k; by_cases hk : k ∈ S3 <;> simp [hk]
      right_inv := fun ⟨a, b⟩ => by
        ext1
        · ext ⟨k, hk⟩; simp [hk]
        · ext ⟨k, hk⟩; have hns : k ∉ S3 := (Finset.mem_sdiff.mp hk).2; simp [hns] }
  have hbij : (Finset.univ.filter (fun x : Fin M → Bool => x k1 = c ∧ x k2 = c ∧ x k3 = c)).card =
      (Finset.univ : Finset (R → Bool)).card := by
    refine Finset.card_bij (fun x _ => fun k => x k.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 hx1 x2 hx2 h
      rw [Finset.mem_filter] at hx1 hx2
      ext k
      by_cases hk : k ∈ S3
      · simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact hx1.2.1.trans hx2.2.1.symm
        · exact hx1.2.2.1.trans hx2.2.2.1.symm
        · exact hx1.2.2.2.trans hx2.2.2.2.symm
      · have hkR : k ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
        exact congrArg (fun f => f ⟨k, hkR⟩) h
    · intro b _
      refine ⟨e.symm (fun _ => c, b), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : k1 ∈ S3 := by simp [S3]
        have h2 : k2 ∈ S3 := by simp [S3]
        have h3 : k3 ∈ S3 := by simp [S3]
        simp [e, h1, h2, h3]
      · ext ⟨k, hk⟩
        have hns : k ∉ S3 := (Finset.mem_sdiff.mp hk).2
        simp [e, hns]
  rw [hbij]
  have hR_bool : (Finset.univ : Finset (R → Bool)).card = 2 ^ R.card := by
    simp [Fintype.card_bool]
  rw [hR_bool, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, hR_card]

lemma tri_single_bad_card (n : ℕ) (U : Finset (Fin n)) (f : U → Fin n) (c : Bool)
    (hn : 2 ≤ n) (hm : 6 ≤ U.card) (hf : Function.Injective f) :
    let m := U.card
    let mu : ℝ := (m * (m - 1) * (m - 2) : ℝ) / 8
    let Δ : ℝ := 4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ))
    ((Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
      Δ ≤ |((triCountSub S0 U f c : ℝ) - mu)|)).card : ℝ) ≤
      2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by
  intro m mu Δ
  let pairs : Finset (U × U) := U.attach.offDiag
  have hpairs_card : pairs.card = m * (m - 1) := by
    dsimp only [pairs]
    rw [Finset.offDiag_card, Finset.card_attach]
    change m * m - m = m * (m - 1)
    cases m <;> simp [Nat.mul_succ]
  let M : ℕ := m * (m - 1)
  have hM_pos : 0 < M := by
    dsimp only [M]; exact Nat.mul_pos (by omega) (by omega)
  let eP : pairs ≃ Fin M := Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hpairs_card, M])
  let cell : pairs → Fin n × Fin n := fun p => (p.1.1.1, f p.1.2)
  have hcell_inj : Function.Injective cell := by
    intro p1 p2 h
    have hp := Prod.ext_iff.mp h
    have h1 : p1.1.1 = p2.1.1 := Subtype.ext hp.1
    have h2 : p1.1.2 = p2.1.2 := hf hp.2
    exact Subtype.ext (Prod.ext h1 h2)
  let usedCells : Finset (Fin n × Fin n) := Finset.univ.image cell
  have hused_card : usedCells.card = M := by
    rw [Finset.card_image_of_injective _ hcell_inj, Finset.card_univ, Fintype.card_coe, hpairs_card]
  let restCells : Finset (Fin n × Fin n) := Finset.univ \ usedCells
  have hrest_card : restCells.card + M = n * n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n × Fin n)) usedCells
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      hused_card] at this
    exact this
  let eMask : (Fin n → Fin n → Bool) ≃ (Fin M → Bool) × (restCells → Bool) :=
    { toFun := fun S0 => (fun k => S0 (cell (eP.symm k)).1 (cell (eP.symm k)).2,
        fun r => S0 r.1.1 r.1.2)
      invFun := fun ⟨x, r⟩ i j =>
        if hij : (i, j) ∈ usedCells then
          let p := Classical.choose (Finset.mem_image.mp hij)
          x (eP p)
        else
          r ⟨(i, j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hij⟩⟩
      left_inv := fun S0 => by
        ext i j
        by_cases hij : (i, j) ∈ usedCells
        · simp only [hij, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hij)).2
          have heq : cell (eP.symm (eP (Classical.choose (Finset.mem_image.mp hij)))) = (i, j) := by
            simpa using hspec
          exact congrArg (fun p : Fin n × Fin n => S0 p.1 p.2) heq
        · simp [hij]
      right_inv := fun ⟨x, r⟩ => by
        ext1
        · ext k
          have hk : cell (eP.symm k) ∈ usedCells := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp only [hk, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hk)).2
          have hp_eq : Classical.choose (Finset.mem_image.mp hk) = eP.symm k :=
            hcell_inj (by simpa using hspec)
          rw [hp_eq, eP.apply_symm_apply]
        · ext ⟨⟨i, j⟩, hij⟩
          have hnot : (i, j) ∉ usedCells := (Finset.mem_sdiff.mp hij).2
          simp [hnot] }
  have htri_eval : ∀ (x : Fin M → Bool) (r : restCells → Bool) (u v : U) (huv : u ≠ v),
      eMask.symm (x, r) u.1 (f v) = x (eP ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, huv⟩⟩) := by
    intro x r u v huv
    let p : pairs := ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, huv⟩⟩
    have hcell_eq : (u.1, f v) = cell p := rfl
    have hmem : cell p ∈ usedCells := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h_ev := congrArg (fun q => q.1 (eP p)) (eMask.apply_symm_apply (x, r))
    simpa [eMask, cell, p] using h_ev
  let triples := (U.attach ×ˢ U.attach ×ˢ U.attach).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
  have htri_card : triples.card = m * (m - 1) * (m - 2) := by
    dsimp only [triples]
    rw [distinct_triples_card, Finset.card_attach]
  have hmean : ∀ r : restCells → Bool,
      (∑ x : Fin M → Bool, (triCountSub (eMask.symm (x, r)) U f c : ℝ)) / (2 ^ M : ℝ) = mu := by
    intro r
    have hsum_swap : ∑ x : Fin M → Bool, (triCountSub (eMask.symm (x, r)) U f c : ℝ) =
        ∑ t ∈ triples, ((Finset.univ.filter (fun x : Fin M → Bool =>
          eMask.symm (x, r) t.1.1 (f t.2.1) = c ∧
          eMask.symm (x, r) t.2.1.1 (f t.2.2) = c ∧
          eMask.symm (x, r) t.2.2.1 (f t.1) = c)).card : ℝ) := by
      have hnat : ∑ x : Fin M → Bool, triCountSub (eMask.symm (x, r)) U f c =
          ∑ t ∈ triples, (Finset.univ.filter (fun x : Fin M → Bool =>
            eMask.symm (x, r) t.1.1 (f t.2.1) = c ∧
            eMask.symm (x, r) t.2.1.1 (f t.2.2) = c ∧
            eMask.symm (x, r) t.2.2.1 (f t.1) = c)).card := by
        simp only [triCountSub, Finset.card_filter]
        rw [Finset.sum_comm]
        rw [← Finset.sum_subset (Finset.filter_subset (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) (U.attach ×ˢ U.attach ×ˢ U.attach))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at ht
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [ht]
        · intro t _ hnt
          refine Finset.sum_eq_zero fun x _ => ?_
          simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at hnt
          rw [ite_eq_right_iff]
          intro h
          exfalso; exact hnt ⟨h.1, h.2.1, h.2.2.1⟩
      exact_mod_cast hnat
    have hterm : ∀ t ∈ triples, ((Finset.univ.filter (fun x : Fin M → Bool =>
        eMask.symm (x, r) t.1.1 (f t.2.1) = c ∧
        eMask.symm (x, r) t.2.1.1 (f t.2.2) = c ∧
        eMask.symm (x, r) t.2.2.1 (f t.1) = c)).card : ℝ) = (2 ^ M : ℝ) / 8 := by
      intro t ht
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at ht
      rcases ht with ⟨h12, h23, h13⟩
      let p1 : pairs := ⟨(t.1, t.2.1), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, h12⟩⟩
      let p2 : pairs := ⟨(t.2.1, t.2.2), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, h23⟩⟩
      let p3 : pairs := ⟨(t.2.2, t.1), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, h13.symm⟩⟩
      have hp12 : eP p1 ≠ eP p2 := fun h => h12 ((Prod.ext_iff.mp (Subtype.ext_iff.mp (eP.injective h))).1)
      have hp23 : eP p2 ≠ eP p3 := fun h => h23 ((Prod.ext_iff.mp (Subtype.ext_iff.mp (eP.injective h))).1)
      have hp13 : eP p1 ≠ eP p3 := fun h => h13 ((Prod.ext_iff.mp (Subtype.ext_iff.mp (eP.injective h))).1)
      have heq_filt : Finset.univ.filter (fun x : Fin M → Bool =>
          eMask.symm (x, r) t.1.1 (f t.2.1) = c ∧
          eMask.symm (x, r) t.2.1.1 (f t.2.2) = c ∧
          eMask.symm (x, r) t.2.2.1 (f t.1) = c) =
          Finset.univ.filter (fun x : Fin M → Bool => x (eP p1) = c ∧ x (eP p2) = c ∧ x (eP p3) = c) := by
        ext x
        dsimp only [p1, p2, p3]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          htri_eval x r t.1 t.2.1 h12, htri_eval x r t.2.1 t.2.2 h23, htri_eval x r t.2.2 t.1 h13.symm]
      rw [heq_filt]
      have hcnt : (Finset.univ.filter (fun x : Fin M → Bool =>
          x (eP p1) = c ∧ x (eP p2) = c ∧ x (eP p3) = c)).card * 8 = 2 ^ M :=
        bool_three_bits_count M (eP p1) (eP p2) (eP p3) hp12 hp23 hp13 c
      have hcntR : ((Finset.univ.filter (fun x : Fin M → Bool =>
          x (eP p1) = c ∧ x (eP p2) = c ∧ x (eP p3) = c)).card : ℝ) * 8 = (2 ^ M : ℝ) := by
        exact_mod_cast hcnt
      linarith
    rw [hsum_swap, Finset.sum_congr rfl hterm, Finset.sum_const, htri_card, nsmul_eq_mul]
    have h2M : (2 ^ M : ℝ) ≠ 0 := by positivity
    dsimp only [mu]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    field_simp
  have hdiff : ∀ (r : restCells → Bool) (x : Fin M → Bool) (k : Fin M) (b : Bool),
      |(triCountSub (eMask.symm (x, r)) U f c : ℝ) -
       (triCountSub (eMask.symm (Function.update x k b, r)) U f c : ℝ)| ≤ 3 * (m : ℝ) := by
    intro r x k b
    let p0 := eP.symm k
    let u0 := p0.1.1
    let v0 := p0.1.2
    have h_tri_sub : ∀ (x1 x2 : Fin M → Bool), (∀ k' : Fin M, k' ≠ k → x1 k' = x2 k') →
        (triCountSub (eMask.symm (x1, r)) U f c : ℕ) ≤
        triCountSub (eMask.symm (x2, r)) U f c + 3 * m := by
      intro x1 x2 hagree
      let badT := triples.filter (fun t =>
        (t.1 = u0 ∧ t.2.1 = v0) ∨ (t.2.1 = u0 ∧ t.2.2 = v0) ∨ (t.2.2 = u0 ∧ t.1 = v0))
      have hbadT_card : badT.card ≤ 3 * m := by
        let s1 := U.attach.map ⟨fun w => (u0, v0, w), fun _ _ h => by simpa using h⟩
        let s2 := U.attach.map ⟨fun w => (w, u0, v0), fun _ _ h => by simpa using h⟩
        let s3 := U.attach.map ⟨fun w => (v0, w, u0), fun _ _ h => by simpa using h⟩
        have hsub : badT ⊆ s1 ∪ s2 ∪ s3 := by
          intro ⟨t1, t2, t3⟩ ht
          simp only [badT, Finset.mem_filter, triples, Finset.mem_product, Finset.mem_attach,
            true_and] at ht
          simp only [Finset.mem_union, s1, s2, s3, Finset.mem_map, Finset.mem_attach,
            Function.Embedding.coeFn_mk, true_and, Prod.mk.injEq]
          rcases ht.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; left; exact ⟨t3, rfl⟩
          · left; right; exact ⟨t1, rfl⟩
          · right; exact ⟨t2, rfl⟩
        calc badT.card ≤ (s1 ∪ s2 ∪ s3).card := Finset.card_le_card hsub
          _ ≤ s1.card + s2.card + s3.card :=
              (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)
          _ = 3 * m := by simp [s1, s2, s3, m]; ring
      have h_filt_sub : ((U.attach ×ˢ U.attach ×ˢ U.attach).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          eMask.symm (x1, r) t.1.1 (f t.2.1) = c ∧
          eMask.symm (x1, r) t.2.1.1 (f t.2.2) = c ∧
          eMask.symm (x1, r) t.2.2.1 (f t.1) = c)) ⊆
          ((U.attach ×ˢ U.attach ×ˢ U.attach).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          eMask.symm (x2, r) t.1.1 (f t.2.1) = c ∧
          eMask.symm (x2, r) t.2.1.1 (f t.2.2) = c ∧
          eMask.symm (x2, r) t.2.2.1 (f t.1) = c)) ∪ badT := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at ht
        rcases ht with ⟨h12, h23, h13, hs1, hs2, hs3⟩
        by_cases hbad : (t.1 = u0 ∧ t.2.1 = v0) ∨ (t.2.1 = u0 ∧ t.2.2 = v0) ∨ (t.2.2 = u0 ∧ t.1 = v0)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [triples, h12, h23, h13], hbad⟩)
        · apply Finset.mem_union_left
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and]
          have hpair_ne : ∀ (a b : U) (hab : a ≠ b), ¬(a = u0 ∧ b = v0) →
              eP ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _, hab⟩⟩ ≠ k := by
            intro a b hab hnab heq
            have h1 := congrArg eP.symm heq
            rw [eP.symm_apply_apply] at h1
            have h2 := Subtype.ext_iff.mp h1
            exact hnab ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
          refine ⟨h12, h23, h13, ?_, ?_, ?_⟩
          · rw [htri_eval x2 r t.1 t.2.1 h12]
            rw [← hagree _ (hpair_ne t.1 t.2.1 h12 (fun h => hbad (Or.inl h)))]
            rw [← htri_eval x1 r t.1 t.2.1 h12]; exact hs1
          · rw [htri_eval x2 r t.2.1 t.2.2 h23]
            rw [← hagree _ (hpair_ne t.2.1 t.2.2 h23 (fun h => hbad (Or.inr (Or.inl h))))]
            rw [← htri_eval x1 r t.2.1 t.2.2 h23]; exact hs2
          · rw [htri_eval x2 r t.2.2 t.1 h13.symm]
            rw [← hagree _ (hpair_ne t.2.2 t.1 h13.symm (fun h => hbad (Or.inr (Or.inr h))))]
            rw [← htri_eval x1 r t.2.2 t.1 h13.symm]; exact hs3
      change ((U.attach ×ˢ U.attach ×ˢ U.attach).filter _).card ≤ triCountSub (eMask.symm (x2, r)) U f c + 3 * m
      exact (Finset.card_le_card h_filt_sub).trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl hbadT_card))
    have h1 := h_tri_sub x (Function.update x k b) (fun k' hk' => by simp [Function.update, hk'])
    have h2 := h_tri_sub (Function.update x k b) x (fun k' hk' => by simp [Function.update, hk'])
    rw [abs_sub_le_iff]
    constructor <;> [exact_mod_cast (by omega : (triCountSub (eMask.symm (x, r)) U f c : ℤ) - triCountSub (eMask.symm (Function.update x k b, r)) U f c ≤ 3 * m);
      exact_mod_cast (by omega : (triCountSub (eMask.symm (Function.update x k b, r)) U f c : ℤ) - triCountSub (eMask.symm (x, r)) U f c ≤ 3 * m)]
  have hc_pos : (0 : ℝ) < 3 * (m : ℝ) := by positivity
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hfiber : ∀ r : restCells → Bool,
      ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |(triCountSub (eMask.symm (x, r)) U f c : ℝ) - mu|)).card : ℝ) ≤
      2 * (2 ^ M : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by
    intro r
    have hmcd := bool_mcdiarmid M (fun x => (triCountSub (eMask.symm (x, r)) U f c : ℝ)) (3 * (m : ℝ)) Δ
      hM_pos hc_pos hΔ_nonneg (hdiff r)
    dsimp only at hmcd
    rw [hmean r] at hmcd
    have hexp_le : Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * (3 * (m : ℝ)) ^ 2))) ≤
        Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hM_le : (M : ℝ) ≤ (m : ℝ) ^ 2 := by
        dsimp only [M]; exact_mod_cast (Nat.mul_le_mul_left m (Nat.sub_le m 1) : m * (m - 1) ≤ m * m).trans_eq (sq m).symm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsq_sqrt : (Real.sqrt ((m : ℝ) * Real.log (n : ℝ))) ^ 2 = (m : ℝ) * Real.log (n : ℝ) :=
        Real.sq_sqrt (mul_nonneg hm_pos.le hlog_nonneg)
      have hden_le : (M : ℝ) * (3 * (m : ℝ)) ^ 2 ≤ 9 * (m : ℝ) ^ 4 := by
        calc (M : ℝ) * (3 * (m : ℝ)) ^ 2 = (M : ℝ) * (9 * (m : ℝ) ^ 2) := by ring
          _ ≤ (m : ℝ) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = 9 * (m : ℝ) ^ 4 := by ring
      have hnum : 2 * Δ ^ 2 = 32 * (m : ℝ) ^ 5 * Real.log (n : ℝ) := by
        dsimp only [Δ]; rw [mul_pow, mul_pow, hsq_sqrt]; ring
      rw [hnum]
      have hden_pos : 0 < (M : ℝ) * (3 * (m : ℝ)) ^ 2 := by positivity
      have hdiv : (32 / 9 : ℝ) * (m : ℝ) * Real.log (n : ℝ) =
          32 * (m : ℝ) ^ 5 * Real.log (n : ℝ) / (9 * (m : ℝ) ^ 4) := by
        field_simp
      rw [neg_mul, neg_mul, neg_le_neg_iff, hdiv]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    calc ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |(triCountSub (eMask.symm (x, r)) U f c : ℝ) - mu|)).card : ℝ)
        ≤ 2 * (2 ^ M : ℝ) * Real.exp (-(2 * Δ ^ 2 / ((M : ℝ) * (3 * (m : ℝ)) ^ 2))) := hmcd
      _ ≤ 2 * (2 ^ M : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hbij_tot : (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
      Δ ≤ |((triCountSub S0 U f c : ℝ) - mu)|)).card =
      ∑ r : restCells → Bool,
        (Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |(triCountSub (eMask.symm (x, r)) U f c : ℝ) - mu|)).card := by
    have heq : (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
        Δ ≤ |((triCountSub S0 U f c : ℝ) - mu)|)).card =
        ((Finset.univ : Finset (restCells → Bool)).sigma fun r =>
          Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |(triCountSub (eMask.symm (x, r)) U f c : ℝ) - mu|)).card := by
      refine Finset.card_bij (fun S0 _ => ⟨(eMask S0).2, (eMask S0).1⟩) ?_ ?_ ?_
      · intro S0 hS0
        rw [Finset.mem_filter] at hS0
        rw [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        simpa [eMask.symm_apply_apply] using hS0.2
      · intro S1 _ S2 _ h
        have hr : (eMask S1).2 = (eMask S2).2 := congrArg Sigma.fst h
        have hx : (eMask S1).1 = (eMask S2).1 := by
          have := Sigma.ext_iff.mp h
          exact eq_of_heq this.2
        exact eMask.injective (Prod.ext hx hr)
      · rintro ⟨r, x⟩ hrx
        rw [Finset.mem_sigma, Finset.mem_filter] at hrx
        refine ⟨eMask.symm (x, r), ?_, by simp [eMask.apply_symm_apply]⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hrx.2.2⟩
    rw [heq, Finset.card_sigma]
  rw [hbij_tot]
  push_cast
  calc ∑ r : restCells → Bool,
        ((Finset.univ.filter (fun x : Fin M → Bool => Δ ≤ |(triCountSub (eMask.symm (x, r)) U f c : ℝ) - mu|)).card : ℝ)
      ≤ ∑ _r : restCells → Bool, (2 * (2 ^ M : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) :=
        Finset.sum_le_sum fun r _ => hfiber r
    _ = ((Finset.univ : Finset (restCells → Bool)).card : ℝ) *
          (2 * (2 ^ M : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = 2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by
        have hrc : (Finset.univ : Finset (restCells → Bool)).card = 2 ^ restCells.card := by
          simp [Fintype.card_bool]
        rw [hrc]
        have hpow : (2 ^ restCells.card : ℝ) * (2 ^ M : ℝ) = (2 ^ (n * n) : ℝ) := by
          exact_mod_cast (by rw [← pow_add, hrest_card] : 2 ^ restCells.card * 2 ^ M = 2 ^ (n * n))
        push_cast
        calc (2 ^ restCells.card : ℝ) * (2 * (2 ^ M : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))
            = 2 * ((2 ^ restCells.card : ℝ) * (2 ^ M : ℝ)) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by ring
          _ = 2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by rw [hpow]

noncomputable def triBadSet (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  (Finset.Icc (L_param n) n).biUnion fun m =>
    (Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
      (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
        Finset.univ.biUnion fun c : Bool =>
          Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
            4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
            |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)

lemma tri_discrepancy_bad_card (n : ℕ) (hn : n0 ≤ n) :
    4 * (triBadSet n).card < 2 ^ (n * n) := by
  have hn2 : 2 ≤ n := by unfold n0 at hn; omega
  have hL6 : 6 ≤ L_param n := by unfold L_param; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_bound : ∀ m ∈ Finset.Icc (L_param n) n,
      (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
        (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
          Finset.univ.biUnion fun c : Bool =>
            Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
              4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
              |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
      4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm6 : 6 ≤ m := le_trans hL6 hm.1
    have h_inner : ∀ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        ∀ f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
        ∀ c : Bool,
        ((Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
          4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
          |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
        2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) := by
      intro U hU f hf c
      have hU_card : U.card = m := (Finset.mem_powersetCard.mp hU).2
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp hf).2
      have hsingle := tri_single_bad_card n U f c hn2 (by omega) hf_inj
      dsimp only at hsingle
      rw [hU_card] at hsingle
      refine le_trans ?_ hsingle
      exact_mod_cast Finset.card_le_card (fun S0 hS0 => by
        rw [Finset.mem_filter] at hS0 ⊢; exact ⟨hS0.1, le_of_lt hS0.2⟩)
    have hU_card_le : ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).card : ℝ) ≤ (n : ℝ) ^ m := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow n m
    have hf_card_le : ∀ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).card : ℝ) ≤ (n : ℝ) ^ m := by
      intro U hU
      have hU_card : U.card = m := (Finset.mem_powersetCard.mp hU).2
      have hle : (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).card ≤ Fintype.card (U → Fin n) :=
        Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hU_card] at hle
      exact_mod_cast hle
    have hbi_U : (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
        (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
          Finset.univ.biUnion fun c : Bool =>
            Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
              4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
              |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
        (n : ℝ) ^ m * ((n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) *
          Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))))) := by
      have hbi_2 : (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
          (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            (Finset.univ : Finset Bool).biUnion fun c =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) =
          (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
            (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
              Finset.univ.biUnion fun c : Bool =>
                Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                  4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                  |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) := rfl
      have hnat1 : ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
          (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            (Finset.univ : Finset Bool).biUnion fun c =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card ≤
          ∑ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            ((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
              (Finset.univ : Finset Bool).biUnion fun c =>
                Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                  4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                  |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card :=
        Finset.card_biUnion_le
      have h1R : (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
          (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            (Finset.univ : Finset Bool).biUnion fun c =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
          ∑ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
              (Finset.univ : Finset Bool).biUnion fun c =>
                Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                  4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                  |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) := by
        exact_mod_cast hnat1
      refine h1R.trans ?_
      have hU_each : ∀ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
          (((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
          (n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))) := by
        intro U hU
        have hnat2 : ((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card ≤
            ∑ f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
              (Finset.univ.biUnion fun c : Bool =>
                Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                  4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                  |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card :=
          Finset.card_biUnion_le
        have h2R : (((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
            ∑ f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
              ((Finset.univ.biUnion fun c : Bool =>
                Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                  4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                  |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) := by
          exact_mod_cast hnat2
        refine h2R.trans ?_
        have hf_each : ∀ f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
            ((Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
            2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) := by
          intro f hf
          have hnat3 : (Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card ≤
              ∑ c : Bool, (Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card :=
            Finset.card_biUnion_le
          have h3R : ((Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) ≤
              ∑ c : Bool, ((Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) := by
            exact_mod_cast hnat3
          refine h3R.trans ?_
          calc ∑ c : Bool, ((Finset.univ.filter _).card : ℝ)
              ≤ ∑ _c : Bool, (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) :=
                Finset.sum_le_sum fun c _ => h_inner U hU f hf c
            _ = 2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) := by
                simp [Finset.sum_const, smul_eq_mul]
        calc ∑ f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
              ((Finset.univ.biUnion _).card : ℝ)
            ≤ ∑ _f ∈ Finset.univ.filter (fun f : U → Fin n => Function.Injective f),
                (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))) :=
              Finset.sum_le_sum hf_each
          _ = ((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).card : ℝ) *
                (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ (n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))) :=
              mul_le_mul_of_nonneg_right (hf_card_le U hU) (by positivity)
      calc ∑ U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
            (((Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion _).card : ℝ)
          ≤ ∑ _U ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
              ((n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))))) :=
            Finset.sum_le_sum hU_each
        _ = ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).card : ℝ) *
              ((n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))))) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (n : ℝ) ^ m * ((n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) *
              Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))))) :=
            mul_le_mul_of_nonneg_right hU_card_le (by positivity)
    refine hbi_U.trans ?_
    have hpow_exp : (n : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos]
      rw [← Real.exp_nat_mul]
    have hinv_sq : Real.exp (-(2 : ℝ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
      rw [show (-(2 : ℝ) * Real.log (n : ℝ)) = -((2 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    have hm_real : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
    have hexp_bound : (n : ℝ) ^ m * ((n : ℝ) ^ m * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ))) ≤
        1 / (n : ℝ) ^ 2 := by
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add, ← hinv_sq]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (m : ℝ) * Real.log (n : ℝ) + ((m : ℝ) * Real.log (n : ℝ) + -(32 / 9) * (m : ℝ) * Real.log (n : ℝ)) =
          -(14 / 9) * (m : ℝ) * Real.log (n : ℝ) := by ring
      rw [h1]
      nlinarith
    calc (n : ℝ) ^ m * ((n : ℝ) ^ m * (2 * (2 * (2 ^ (n * n) : ℝ) * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))))
        = 4 * (2 ^ (n * n) : ℝ) * ((n : ℝ) ^ m * ((n : ℝ) ^ m * Real.exp (-(32 / 9) * (m : ℝ) * Real.log (n : ℝ)))) := by ring
      _ ≤ 4 * (2 ^ (n * n) : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = 4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2 := by ring
  have htot : ((triBadSet n).card : ℝ) ≤ (n : ℝ) * (4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2) := by
    have hnat : (triBadSet n).card ≤ ∑ m ∈ Finset.Icc (L_param n) n,
        ((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
          (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card :=
      Finset.card_biUnion_le
    have hR : ((triBadSet n).card : ℝ) ≤ ∑ m ∈ Finset.Icc (L_param n) n,
        (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).biUnion fun U =>
          (Finset.univ.filter (fun f : U → Fin n => Function.Injective f)).biUnion fun f =>
            Finset.univ.biUnion fun c : Bool =>
              Finset.univ.filter (fun S0 : Fin n → Fin n → Bool =>
                4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) <
                |((triCountSub S0 U f c : ℝ) - (m * (m - 1) * (m - 2) : ℝ) / 8)|)).card : ℝ) := by
      exact_mod_cast hnat
    refine hR.trans ?_
    have hcard_Icc : ((Finset.Icc (L_param n) n).card : ℝ) ≤ (n : ℝ) := by
      have hsub : Finset.Icc (L_param n) n ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc (by unfold L_param; omega) le_rfl
      have hle : (Finset.Icc (L_param n) n).card ≤ n :=
        (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact_mod_cast hle
    calc ∑ m ∈ Finset.Icc (L_param n) n, _
        ≤ ∑ _m ∈ Finset.Icc (L_param n) n, (4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hm_bound
      _ = ((Finset.Icc (L_param n) n).card : ℝ) * (4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (n : ℝ) * (4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
  have hn16 : (16 : ℝ) < (n : ℝ) := by
    have : 16 < n := by unfold n0 at hn; omega
    exact_mod_cast this
  have h4_lt : 4 * ((triBadSet n).card : ℝ) < (2 ^ (n * n) : ℝ) := by
    calc 4 * ((triBadSet n).card : ℝ)
        ≤ 4 * ((n : ℝ) * (4 * (2 ^ (n * n) : ℝ) / (n : ℝ) ^ 2)) := by linarith
      _ = 16 / (n : ℝ) * (2 ^ (n * n) : ℝ) := by field_simp; ring
      _ < 1 * (2 ^ (n * n) : ℝ) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          rw [div_lt_one hn_pos]
          exact hn16
      _ = (2 ^ (n * n) : ℝ) := one_mul _
  exact_mod_cast h4_lt

theorem exists_good_mask (n : ℕ) :
    ∃ S0 : Fin n → Fin n → Bool,
      (∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
        4 * (n + 1) * n.factorial * n.choose h) ∧
      (n0 ≤ n → ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
        L_param n ≤ U.card → Set.InjOn f U →
        |((triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8)| ≤
          4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) := by
  by_cases hn : n0 ≤ n
  · have h1 := hit_layer_bad_card_range n
    have h2 := tri_discrepancy_bad_card n hn
    have h_lt : (hitBadSet n ∪ triBadSet n).card < (Finset.univ : Finset (Fin n → Fin n → Bool)).card := by
      rw [card_masks_eq]
      have hu := Finset.card_union_le (hitBadSet n) (triBadSet n)
      omega
    have hne : (Finset.univ \ (hitBadSet n ∪ triBadSet n)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ hitBadSet n ∪ triBadSet n := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    rcases hne with ⟨S0, hS0⟩
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hS0
    refine ⟨S0, hit_layer_of_not_mem hS0.2.1, fun _ U f c hL hf => ?_⟩
    rw [triCount_eq_triCountSub]
    have hf_sub : Function.Injective (fun u : U => f u.1) := fun u1 u2 heq =>
      Subtype.ext (hf u1.2 u2.2 heq)
    by_contra hgt
    push Not at hgt
    exact hS0.2.2 (Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hL, by simpa using Finset.card_le_univ U⟩,
      Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩,
        Finset.mem_biUnion.mpr ⟨fun u : U => f u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sub⟩,
          Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ S0, hgt⟩⟩⟩⟩⟩)
  · have h1 := hit_layer_bad_card_range n
    have h_lt : (hitBadSet n).card < (Finset.univ : Finset (Fin n → Fin n → Bool)).card := by
      rw [card_masks_eq]
      have hpos : 0 < 2 ^ (n * n) := pow_pos (by omega) _
      omega
    have hne : (Finset.univ \ hitBadSet n).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ hitBadSet n := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    rcases hne with ⟨S0, hS0⟩
    rw [Finset.mem_sdiff] at hS0
    exact ⟨S0, hit_layer_of_not_mem hS0.2, fun h => absurd h hn⟩

end TriDiscrepancy

end PEqualNP.Outside.L_pcx_562_aux.p566.Concentration

namespace PEqualNP.Outside.L_pcx_562_aux.p566.CubeCounting

open PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget
  (threeCycle threeCycle_apply_0 threeCycle_apply_1 threeCycle_apply_2 threeCycle_apply_other)
open PEqualNP.Outside.L_pcx_562_aux.p566.Concentration
  (L_param n0 hitsMask triCount)

def L0 (n : ℕ) : ℕ := 1 + Nat.log 2 (n + 2)
def S_param (n : ℕ) : ℕ := 1 + Nat.sqrt ((n + 1) * L0 n)
def t_param (n : ℕ) : ℕ := (n - 2 * L_param n - 20) / 3
def r_param (n : ℕ) : ℕ := n - 3 * t_param n
def E_ov (n : ℕ) : ℕ := 15000 * S_param n
def d_param (n : ℕ) : ℕ := E_ov n + Nat.clog 2 n.factorial - t_param n

lemma log2_ge_22 {n : ℕ} (hn : n0 ≤ n) : 22 ≤ Nat.log 2 (n + 2) := by
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  have : n0 = 2 ^ 22 := rfl
  omega

lemma L0_ge_23 {n : ℕ} (hn : n0 ≤ n) : 23 ≤ L0 n := by
  unfold L0
  have := log2_ge_22 hn
  omega

private lemma ind_cube_pow2 : ∀ m : ℕ, (m + 23) ^ 3 ≤ 2 ^ (m + 22) - 1 := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 22) = 2 * 2 ^ (m + 22) := by ring
    have h2 : 1 ≤ 2 ^ (m + 22) := Nat.one_le_two_pow
    have h3 : (m + 1 + 23) ^ 3 ≤ 2 * (m + 23) ^ 3 := by ring_nf; nlinarith
    omega

private lemma ind_mul_pow2 : ∀ m : ℕ, 160000 * (m + 23) ≤ 2 ^ (m + 22) - 1 := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 22) = 2 * 2 ^ (m + 22) := by ring
    have h2 : 1 ≤ 2 ^ (m + 22) := Nat.one_le_two_pow
    omega

lemma L0_cube_le {n : ℕ} (hn : n0 ≤ n) : (L0 n) ^ 3 ≤ n + 1 := by
  have hk : 22 ≤ Nat.log 2 (n + 2) := log2_ge_22 hn
  have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := ind_cube_pow2 m
  have hL0 : L0 n = m + 23 := by unfold L0; omega
  rw [hL0]
  rw [hm] at hpow
  omega

lemma mul_L0_le {n : ℕ} (hn : n0 ≤ n) : 160000 * L0 n ≤ n + 1 := by
  have hk : 22 ≤ Nat.log 2 (n + 2) := log2_ge_22 hn
  have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := ind_mul_pow2 m
  have hL0 : L0 n = m + 23 := by unfold L0; omega
  rw [hL0]
  rw [hm] at hpow
  omega

lemma L0_sq_le_S_param {n : ℕ} (hn : n0 ≤ n) : (L0 n) ^ 2 ≤ S_param n := by
  unfold S_param
  have hc : (L0 n) ^ 3 ≤ n + 1 := L0_cube_le hn
  have hlpos : 1 ≤ L0 n := by have := L0_ge_23 hn; omega
  have hmul : (L0 n) ^ 4 ≤ (n + 1) * L0 n := by
    calc (L0 n) ^ 4 = (L0 n) ^ 3 * L0 n := by ring
      _ ≤ (n + 1) * L0 n := Nat.mul_le_mul_right _ hc
  have hsq : (L0 n) ^ 2 ≤ Nat.sqrt ((n + 1) * L0 n) := by
    rw [Nat.le_sqrt]
    calc (L0 n) ^ 2 * (L0 n) ^ 2 = (L0 n) ^ 4 := by ring
      _ ≤ (n + 1) * L0 n := hmul
  omega

lemma L_param_eq (n : ℕ) : L_param n = 6400 * L0 n := rfl

lemma L_param_le_S_param {n : ℕ} (hn : n0 ≤ n) : L_param n ≤ 280 * S_param n := by
  have h1 : (L0 n) ^ 2 ≤ S_param n := L0_sq_le_S_param hn
  have h2 : 23 ≤ L0 n := L0_ge_23 hn
  have h3 : 23 * L0 n ≤ (L0 n) ^ 2 := by nlinarith
  rw [L_param_eq]
  omega

lemma two_L_param_add_20_le_n {n : ℕ} (hn : n0 ≤ n) : 2 * L_param n + 20 ≤ n := by
  have h := mul_L0_le hn
  have hl := L0_ge_23 hn
  rw [L_param_eq]
  omega

lemma r_param_bounds {n : ℕ} (hn : n0 ≤ n) :
    2 * L_param n + 20 ≤ r_param n ∧ r_param n ≤ 2 * L_param n + 22 ∧ 3 * t_param n ≤ n := by
  have hle := two_L_param_add_20_le_n hn
  unfold r_param t_param
  omega

lemma t_param_le_n {n : ℕ} : t_param n ≤ n := by
  unfold t_param
  omega

lemma two_pow_le_factorial : ∀ n : ℕ, 4 ≤ n → 2 ^ n ≤ n.factorial := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

lemma n_le_clog_factorial {n : ℕ} (hn : n0 ≤ n) : n ≤ Nat.clog 2 n.factorial := by
  have h4 : 4 ≤ n := by have : n0 = 2 ^ 22 := rfl; omega
  have hpow := two_pow_le_factorial n h4
  have hle : 2 ^ n ≤ 2 ^ Nat.clog 2 n.factorial :=
    hpow.trans (Nat.le_pow_clog (by norm_num) n.factorial)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle

lemma d_param_add_t_param {n : ℕ} (hn : n0 ≤ n) :
    d_param n + t_param n = E_ov n + Nat.clog 2 n.factorial := by
  have h1 : t_param n ≤ n := t_param_le_n
  have h2 : n ≤ Nat.clog 2 n.factorial := n_le_clog_factorial hn
  unfold d_param
  omega

lemma two_pow_d_add_t_bounds {n : ℕ} (hn : n0 ≤ n) :
    2 ^ E_ov n * n.factorial ≤ 2 ^ (d_param n + t_param n) ∧
    2 ^ (d_param n + t_param n) ≤ 2 * (2 ^ E_ov n * n.factorial) := by
  rw [d_param_add_t_param hn, pow_add]
  have hfact_pos : 0 < n.factorial := Nat.factorial_pos n
  have h1 : n.factorial ≤ 2 ^ Nat.clog 2 n.factorial := Nat.le_pow_clog (by norm_num) n.factorial
  have h2 : 2 ^ Nat.clog 2 n.factorial ≤ 2 * n.factorial := by
    by_cases hc : Nat.clog 2 n.factorial = 0
    · rw [hc]; omega
    · have hlt : 2 ^ (Nat.clog 2 n.factorial - 1) < n.factorial := by
        by_contra hge
        push Not at hge
        have hcle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
        omega
      have hpeq : 2 ^ Nat.clog 2 n.factorial = 2 * 2 ^ (Nat.clog 2 n.factorial - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
  constructor
  · exact Nat.mul_le_mul_left _ h1
  · calc 2 ^ E_ov n * 2 ^ Nat.clog 2 n.factorial
        ≤ 2 ^ E_ov n * (2 * n.factorial) := Nat.mul_le_mul_left _ h2
      _ = 2 * (2 ^ E_ov n * n.factorial) := by ring

lemma real_log_le_L0 {n : ℕ} (hn : n0 ≤ n) : Real.log (n : ℝ) ≤ (L0 n : ℝ) := by
  have hn_pos_nat : 0 < n := by unfold n0 at hn; omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hpow : n + 2 < 2 ^ (L0 n) := by
    unfold L0
    rw [add_comm 1 (Nat.log 2 (n + 2))]
    exact Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  have hreal : (n : ℝ) < (2 : ℝ) ^ (L0 n) := by exact_mod_cast (by omega : n < 2 ^ L0 n)
  refine le_of_lt ?_
  calc Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (L0 n)) := Real.log_lt_log hnpos hreal
    _ = (L0 n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (L0 n : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith [Real.log_two_lt_d9]
    _ = (L0 n : ℝ) := mul_one _

lemma real_sqrt_n_log_le_S_param {n : ℕ} (hn : n0 ≤ n) :
    Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (S_param n : ℝ) := by
  have hlog : Real.log (n : ℝ) ≤ (L0 n : ℝ) := real_log_le_L0 hn
  have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (L0 n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (L0 n : ℝ) := mul_le_mul_of_nonneg_left hlog hn0
      _ ≤ ((n + 1 : ℕ) : ℝ) * (L0 n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast (Nat.le_succ n)
  have h2 : ((n + 1 : ℕ) : ℝ) * (L0 n : ℝ) < ((S_param n : ℕ) : ℝ) ^ 2 := by
    have hlt : (n + 1) * L0 n < (S_param n) ^ 2 := by
      have hsq := Nat.lt_succ_sqrt ((n + 1) * L0 n)
      unfold S_param
      nlinarith
    exact_mod_cast hlt
  calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
      ≤ Real.sqrt (((S_param n : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2.le)
    _ = (S_param n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

lemma real_exp_C_mul_le_two_pow (C M : ℕ) :
    Real.exp ((C : ℝ) * (M : ℝ)) ≤ (2 : ℝ) ^ (2 * C * M) := by
  have hexp1 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
    have := Real.exp_one_lt_d9
    norm_num at *
    linarith
  have hnat : ((C * M : ℕ) : ℝ) = (C : ℝ) * (M : ℝ) := by push_cast; ring
  calc Real.exp ((C : ℝ) * (M : ℝ))
      = Real.exp ((C * M : ℕ) * (1 : ℝ)) := by rw [← hnat, mul_one]
    _ = (Real.exp 1) ^ (C * M) := by rw [Real.exp_nat_mul]
    _ ≤ ((2 : ℝ) ^ 2) ^ (C * M) := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 _
    _ = (2 : ℝ) ^ (2 * C * M) := by rw [← pow_mul]; ring_nf

lemma choose_cube_mul_le (t r h a : ℕ) (ha : 3 * a ≤ h) (hr : h - 3 * a ≤ r) :
    (t.choose a) ^ 3 * r.choose (h - 3 * a) ≤ (3 * t + r).choose h := by
  have h1 : (t.choose a) ^ 2 ≤ (2 * t).choose (2 * a) := by
    have hadd := Nat.add_choose_eq t t (2 * a)
    have hmem : (a, a) ∈ Finset.HasAntidiagonal.antidiagonal (2 * a) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ => t.choose p.1 * t.choose p.2)
      (fun _ _ => Nat.zero_le _) hmem
    have h2t : t + t = 2 * t := by omega
    rw [← hadd, h2t] at hle
    calc (t.choose a) ^ 2 = t.choose a * t.choose a := by ring
      _ ≤ (2 * t).choose (2 * a) := hle
  have h2 : (t.choose a) ^ 3 ≤ (3 * t).choose (3 * a) := by
    have hadd := Nat.add_choose_eq t (2 * t) (3 * a)
    have hmem : (a, 2 * a) ∈ Finset.HasAntidiagonal.antidiagonal (3 * a) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ => t.choose p.1 * (2 * t).choose p.2)
      (fun _ _ => Nat.zero_le _) hmem
    have h3t : t + 2 * t = 3 * t := by omega
    rw [← hadd, h3t] at hle
    calc (t.choose a) ^ 3 = t.choose a * (t.choose a) ^ 2 := by ring
      _ ≤ t.choose a * (2 * t).choose (2 * a) := Nat.mul_le_mul_left _ h1
      _ ≤ (3 * t).choose (3 * a) := hle
  have hadd := Nat.add_choose_eq (3 * t) r h
  have hmem : (3 * a, h - 3 * a) ∈ Finset.HasAntidiagonal.antidiagonal h := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ => (3 * t).choose p.1 * r.choose p.2)
    (fun _ _ => Nat.zero_le _) hmem
  rw [← hadd] at hle
  calc (t.choose a) ^ 3 * r.choose (h - 3 * a)
      ≤ (3 * t).choose (3 * a) * r.choose (h - 3 * a) := Nat.mul_le_mul_right _ h2
    _ ≤ (3 * t + r).choose h := hle

lemma choose_log_concave (t a b : ℕ) (hab : a + 2 ≤ b) (hb : b ≤ t) :
    t.choose a * t.choose b ≤ t.choose (a + 1) * t.choose (b - 1) := by
  have hb1 : 1 ≤ b := by omega
  have h1 : t.choose a * (t - a) = t.choose (a + 1) * (a + 1) :=
    (Nat.choose_succ_right_eq t a).symm
  have h2 : t.choose (b - 1) * (t - (b - 1)) = t.choose b * b := by
    have := (Nat.choose_succ_right_eq t (b - 1)).symm
    rwa [Nat.sub_add_cancel hb1] at this
  have hpos : 0 < b * (t - a) := by
    have : 0 < b := by omega
    have : 0 < t - a := by omega
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have lhs_eq : t.choose a * t.choose b * (b * (t - a)) =
      (t.choose a * (t - a)) * (t.choose b * b) := by ring
  rw [lhs_eq, h1, ← h2]
  have hcmp : (a + 1) * (t - (b - 1)) ≤ b * (t - a) := by
    zify [show b - 1 ≤ t by omega, show a ≤ t by omega, hb1]
    nlinarith
  calc t.choose (a + 1) * (a + 1) * (t.choose (b - 1) * (t - (b - 1)))
      = t.choose (a + 1) * t.choose (b - 1) * ((a + 1) * (t - (b - 1))) := by ring
    _ ≤ t.choose (a + 1) * t.choose (b - 1) * (b * (t - a)) :=
        Nat.mul_le_mul_left _ hcmp

lemma choose_succ_le_mul (t x : ℕ) : t.choose (x + 1) ≤ (t + 1) * t.choose x := by
  have h := Nat.choose_succ_right_eq t x
  have hpos : 0 < x + 1 := Nat.succ_pos x
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc t.choose (x + 1) * (x + 1) = t.choose x * (t - x) := h
    _ ≤ t.choose x * ((t + 1) * (x + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc t - x ≤ t := Nat.sub_le t x
          _ ≤ t + 1 := Nat.le_succ t
          _ = (t + 1) * 1 := (mul_one _).symm
          _ ≤ (t + 1) * (x + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos x)
    _ = (t + 1) * t.choose x * (x + 1) := by ring

lemma choose_le_mul_succ (t x : ℕ) (hx : x < t) : t.choose x ≤ (t + 1) * t.choose (x + 1) := by
  have h := (Nat.choose_succ_right_eq t x).symm
  have hpos : 0 < t - x := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc t.choose x * (t - x) = t.choose (x + 1) * (x + 1) := h
    _ ≤ t.choose (x + 1) * ((t + 1) * (t - x)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc x + 1 ≤ t + 1 := by omega
          _ = (t + 1) * 1 := (mul_one _).symm
          _ ≤ (t + 1) * (t - x) := Nat.mul_le_mul_left _ hpos
    _ = (t + 1) * t.choose (x + 1) * (t - x) := by ring

lemma choose_le_pow_mul_choose (t : ℕ) : ∀ d x y : ℕ, x ≤ t → y ≤ t →
    (x ≤ y + d ∧ y ≤ x + d) → t.choose x ≤ (t + 1) ^ d * t.choose y := by
  intro d
  induction d with
  | zero =>
    intro x y _ _ ⟨h1, h2⟩
    have hxy : x = y := by omega
    subst hxy
    simp
  | succ d ih =>
    intro x y hx hy ⟨h1, h2⟩
    by_cases hxy : x = y
    · subst hxy
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos t) _)
    · by_cases hlt : x < y
      · have hle : t.choose x ≤ (t + 1) * t.choose (x + 1) := choose_le_mul_succ t x (by omega)
        have hih := ih (x + 1) y (by omega) hy (by omega)
        calc t.choose x ≤ (t + 1) * t.choose (x + 1) := hle
          _ ≤ (t + 1) * ((t + 1) ^ d * t.choose y) := Nat.mul_le_mul_left _ hih
          _ = (t + 1) ^ (d + 1) * t.choose y := by rw [pow_succ', mul_assoc]
      · have hgt : y < x := by omega
        obtain ⟨x', hx'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
        subst hx'
        have hle : t.choose (x' + 1) ≤ (t + 1) * t.choose x' := choose_succ_le_mul t x'
        have hih := ih x' y (by omega) hy (by omega)
        calc t.choose (x' + 1) ≤ (t + 1) * t.choose x' := hle
          _ ≤ (t + 1) * ((t + 1) ^ d * t.choose y) := Nat.mul_le_mul_left _ hih
          _ = (t + 1) ^ (d + 1) * t.choose y := by rw [pow_succ', mul_assoc]

lemma choose_triple_le_balanced (t s : ℕ) :
    ∀ N i j k : ℕ, i ≤ t → j ≤ t → k ≤ t → i + j + k = s → i ^ 2 + j ^ 2 + k ^ 2 ≤ N →
    ∃ i' j' k' : ℕ, i' ≤ t ∧ j' ≤ t ∧ k' ≤ t ∧ i' + j' + k' = s ∧
      i' ≤ j' + 1 ∧ j' ≤ i' + 1 ∧ j' ≤ k' + 1 ∧ k' ≤ j' + 1 ∧ i' ≤ k' + 1 ∧ k' ≤ i' + 1 ∧
      t.choose i * t.choose j * t.choose k ≤ t.choose i' * t.choose j' * t.choose k' := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro i j k hi hj hk hsum hN
    by_cases hbal : i ≤ j + 1 ∧ j ≤ i + 1 ∧ j ≤ k + 1 ∧ k ≤ j + 1 ∧ i ≤ k + 1 ∧ k ≤ i + 1
    · exact ⟨i, j, k, hi, hj, hk, hsum, hbal.1, hbal.2.1, hbal.2.2.1, hbal.2.2.2.1, hbal.2.2.2.2.1, hbal.2.2.2.2.2, le_rfl⟩
    · have hpair : (i + 2 ≤ j) ∨ (j + 2 ≤ i) ∨ (i + 2 ≤ k) ∨ (k + 2 ≤ i) ∨ (j + 2 ≤ k) ∨ (k + 2 ≤ j) := by
        omega
      rcases hpair with h | h | h | h | h | h
      · have hlc := choose_log_concave t i j h hj
        have hN' : (i + 1) ^ 2 + (j - 1) ^ 2 + k ^ 2 < N := by
          have : (i + 1) ^ 2 + (j - 1) ^ 2 < i ^ 2 + j ^ 2 := by zify [show 1 ≤ j by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih ((i + 1) ^ 2 + (j - 1) ^ 2 + k ^ 2) hN' (i + 1) (j - 1) k (by omega) (by omega) hk (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            ≤ t.choose (i + 1) * t.choose (j - 1) * t.choose k := Nat.mul_le_mul_right _ hlc
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
      · have hlc := choose_log_concave t j i h hi
        have hN' : (i - 1) ^ 2 + (j + 1) ^ 2 + k ^ 2 < N := by
          have : (i - 1) ^ 2 + (j + 1) ^ 2 < i ^ 2 + j ^ 2 := by zify [show 1 ≤ i by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih ((i - 1) ^ 2 + (j + 1) ^ 2 + k ^ 2) hN' (i - 1) (j + 1) k (by omega) (by omega) hk (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            = t.choose j * t.choose i * t.choose k := by ring
          _ ≤ t.choose (j + 1) * t.choose (i - 1) * t.choose k := Nat.mul_le_mul_right _ hlc
          _ = t.choose (i - 1) * t.choose (j + 1) * t.choose k := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
      · have hlc := choose_log_concave t i k h hk
        have hN' : (i + 1) ^ 2 + j ^ 2 + (k - 1) ^ 2 < N := by
          have : (i + 1) ^ 2 + (k - 1) ^ 2 < i ^ 2 + k ^ 2 := by zify [show 1 ≤ k by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih ((i + 1) ^ 2 + j ^ 2 + (k - 1) ^ 2) hN' (i + 1) j (k - 1) (by omega) hj (by omega) (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            = t.choose i * t.choose k * t.choose j := by ring
          _ ≤ t.choose (i + 1) * t.choose (k - 1) * t.choose j := Nat.mul_le_mul_right _ hlc
          _ = t.choose (i + 1) * t.choose j * t.choose (k - 1) := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
      · have hlc := choose_log_concave t k i h hi
        have hN' : (i - 1) ^ 2 + j ^ 2 + (k + 1) ^ 2 < N := by
          have : (i - 1) ^ 2 + (k + 1) ^ 2 < i ^ 2 + k ^ 2 := by zify [show 1 ≤ i by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih ((i - 1) ^ 2 + j ^ 2 + (k + 1) ^ 2) hN' (i - 1) j (k + 1) (by omega) hj (by omega) (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            = t.choose k * t.choose i * t.choose j := by ring
          _ ≤ t.choose (k + 1) * t.choose (i - 1) * t.choose j := Nat.mul_le_mul_right _ hlc
          _ = t.choose (i - 1) * t.choose j * t.choose (k + 1) := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
      · have hlc := choose_log_concave t j k h hk
        have hN' : i ^ 2 + (j + 1) ^ 2 + (k - 1) ^ 2 < N := by
          have : (j + 1) ^ 2 + (k - 1) ^ 2 < j ^ 2 + k ^ 2 := by zify [show 1 ≤ k by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih (i ^ 2 + (j + 1) ^ 2 + (k - 1) ^ 2) hN' i (j + 1) (k - 1) hi (by omega) (by omega) (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            = t.choose j * t.choose k * t.choose i := by ring
          _ ≤ t.choose (j + 1) * t.choose (k - 1) * t.choose i := Nat.mul_le_mul_right _ hlc
          _ = t.choose i * t.choose (j + 1) * t.choose (k - 1) := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
      · have hlc := choose_log_concave t k j h hj
        have hN' : i ^ 2 + (j - 1) ^ 2 + (k + 1) ^ 2 < N := by
          have : (j - 1) ^ 2 + (k + 1) ^ 2 < j ^ 2 + k ^ 2 := by zify [show 1 ≤ j by omega]; nlinarith
          omega
        obtain ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, hle'⟩ :=
          ih (i ^ 2 + (j - 1) ^ 2 + (k + 1) ^ 2) hN' i (j - 1) (k + 1) hi (by omega) (by omega) (by omega) le_rfl
        refine ⟨i', j', k', hi', hj', hk', hsum', h1, h2, h3, h4, h5, h6, ?_⟩
        calc t.choose i * t.choose j * t.choose k
            = t.choose k * t.choose j * t.choose i := by ring
          _ ≤ t.choose (k + 1) * t.choose (j - 1) * t.choose i := Nat.mul_le_mul_right _ hlc
          _ = t.choose i * t.choose (j - 1) * t.choose (k + 1) := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'

private lemma balanced_dist_sum_le (i j k a r : ℕ) (hbal : i ≤ j + 1 ∧ j ≤ i + 1 ∧ j ≤ k + 1 ∧ k ≤ j + 1 ∧ i ≤ k + 1 ∧ k ≤ i + 1)
    (hr : 2 ≤ r) (hs1 : i + j + k ≤ 3 * a + r) (hs2 : 3 * a ≤ i + j + k + r) :
    ∃ d1 d2 d3 : ℕ, d1 + d2 + d3 ≤ r + 2 ∧
      (i ≤ a + d1 ∧ a ≤ i + d1) ∧ (j ≤ a + d2 ∧ a ≤ j + d2) ∧ (k ≤ a + d3 ∧ a ≤ k + d3) := by
  let d1 := if a ≤ i then i - a else a - i
  let d2 := if a ≤ j then j - a else a - j
  let d3 := if a ≤ k then k - a else a - k
  refine ⟨d1, d2, d3, ?_, ?_, ?_, ?_⟩
  · dsimp only [d1, d2, d3]; split_ifs <;> omega
  · dsimp only [d1]; split_ifs <;> omega
  · dsimp only [d2]; split_ifs <;> omega
  · dsimp only [d3]; split_ifs <;> omega

lemma choose_three_mul_le (t s a r : ℕ) (ha : a ≤ t) (hr : 2 ≤ r)
    (hs1 : s ≤ 3 * a + r) (hs2 : 3 * a ≤ s + r) :
    (3 * t).choose s ≤ (t + 1) ^ (r + 4) * (t.choose a) ^ 3 := by
  have h1 : (3 * t).choose s =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t), t.choose p.1 * (2 * t).choose p.2 := by
    have hadd := Nat.add_choose_eq t (2 * t) s
    rw [show t + 2 * t = 3 * t by omega] at hadd
    rw [hadd]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hp
    have hlt : t < p.1 := hp (by assumption)
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
  have hcard1 : ((Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t)).card ≤ t + 1 := by
    have hsub : (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t) ⊆
        (Finset.range (t + 1)).image (fun i => (i, s - i)) := by
      intro ⟨i, m⟩ him
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at him
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨i, by omega, by ext <;> [rfl; omega]⟩
    calc ((Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t)).card
        ≤ ((Finset.range (t + 1)).image (fun i => (i, s - i))).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (t + 1)).card := Finset.card_image_le
      _ = t + 1 := Finset.card_range _
  have h2 : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t),
      t.choose p.1 * (2 * t).choose p.2 ≤ (t + 1) * (t + 1) ^ (r + 2) * (t.choose a) ^ 3 := by
    intro ⟨i, m⟩ him
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at him
    rcases him with ⟨him, hi⟩
    have him_eq : (2 * t).choose m =
        ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t), t.choose q.1 * t.choose q.2 := by
      have hadd := Nat.add_choose_eq t t m
      rw [show t + t = 2 * t by omega] at hadd
      rw [hadd]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq => ?_
      simp only [Finset.mem_filter, not_and, not_le] at hq
      rw [Nat.choose_eq_zero_of_lt (hq (by assumption)), zero_mul]
    have hcard2 : ((Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t)).card ≤ t + 1 := by
      have hsub : (Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t) ⊆
          (Finset.range (t + 1)).image (fun j => (j, m - j)) := by
        intro ⟨j, k⟩ hjk
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hjk
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨j, by omega, by ext <;> [rfl; omega]⟩
      calc ((Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t)).card
          ≤ ((Finset.range (t + 1)).image (fun j => (j, m - j))).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (t + 1)).card := Finset.card_image_le
        _ = t + 1 := Finset.card_range _
    rw [him_eq, Finset.mul_sum]
    have hterm : ∀ q ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t),
        t.choose i * (t.choose q.1 * t.choose q.2) ≤ (t + 1) ^ (r + 2) * (t.choose a) ^ 3 := by
      intro ⟨j, k⟩ hjk
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hjk
      rcases hjk with ⟨hjk, hj⟩
      by_cases hk : t < k
      · rw [Nat.choose_eq_zero_of_lt hk, mul_zero, mul_zero]; exact Nat.zero_le _
      · obtain ⟨i', j', k', hi', hj', hk', hsum', hbal1, hbal2, hbal3, hbal4, hbal5, hbal6, hle'⟩ :=
          choose_triple_le_balanced t s (i ^ 2 + j ^ 2 + k ^ 2) i j k
            hi hj (by omega) (by omega) le_rfl
        obtain ⟨d1, d2, d3, hds, hd1, hd2, hd3⟩ :=
          balanced_dist_sum_le i' j' k' a r ⟨hbal1, hbal2, hbal3, hbal4, hbal5, hbal6⟩ hr (by omega) (by omega)
        have ci := choose_le_pow_mul_choose t d1 i' a hi' ha hd1
        have cj := choose_le_pow_mul_choose t d2 j' a hj' ha hd2
        have ck := choose_le_pow_mul_choose t d3 k' a hk' ha hd3
        calc t.choose i * (t.choose j * t.choose k)
            = t.choose i * t.choose j * t.choose k := by ring
          _ ≤ t.choose i' * t.choose j' * t.choose k' := hle'
          _ ≤ ((t + 1) ^ d1 * t.choose a) * ((t + 1) ^ d2 * t.choose a) * ((t + 1) ^ d3 * t.choose a) :=
              Nat.mul_le_mul (Nat.mul_le_mul ci cj) ck
          _ = (t + 1) ^ (d1 + d2 + d3) * (t.choose a) ^ 3 := by
              rw [pow_add, pow_add]; ring
          _ ≤ (t + 1) ^ (r + 2) * (t.choose a) ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos t) hds)
    calc ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t),
            t.choose i * (t.choose q.1 * t.choose q.2)
        ≤ ∑ _q ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t),
            (t + 1) ^ (r + 2) * (t.choose a) ^ 3 := Finset.sum_le_sum hterm
      _ = ((Finset.HasAntidiagonal.antidiagonal m).filter (fun q => q.1 ≤ t)).card *
            ((t + 1) ^ (r + 2) * (t.choose a) ^ 3) := by simp [Finset.sum_const]
      _ ≤ (t + 1) * ((t + 1) ^ (r + 2) * (t.choose a) ^ 3) := Nat.mul_le_mul_right _ hcard2
      _ = (t + 1) * (t + 1) ^ (r + 2) * (t.choose a) ^ 3 := by ring
  rw [h1]
  calc ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t), t.choose p.1 * (2 * t).choose p.2
      ≤ ∑ _p ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t),
          (t + 1) * (t + 1) ^ (r + 2) * (t.choose a) ^ 3 := Finset.sum_le_sum h2
    _ = ((Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ≤ t)).card *
          ((t + 1) * (t + 1) ^ (r + 2) * (t.choose a) ^ 3) := by simp [Finset.sum_const]
    _ ≤ (t + 1) * ((t + 1) * (t + 1) ^ (r + 2) * (t.choose a) ^ 3) := Nat.mul_le_mul_right _ hcard1
    _ = (t + 1) ^ (r + 4) * (t.choose a) ^ 3 := by
        rw [show r + 4 = 1 + (1 + (r + 2)) by omega, pow_add, pow_add, pow_one]; ring

lemma choose_le_choose_cube (t r h a : ℕ) (ha : a ≤ t) (h1 : 3 * a ≤ h) (h2 : h - 3 * a ≤ r)
    (hr : 2 ≤ r) :
    (3 * t + r).choose h ≤ 2 ^ r * (t + 1) ^ (r + 4) * (t.choose a) ^ 3 := by
  have hadd : (3 * t + r).choose h =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r), (3 * t).choose p.1 * r.choose p.2 := by
    rw [Nat.add_choose_eq (3 * t) r h]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hp
    rw [Nat.choose_eq_zero_of_lt (hp (by assumption)), mul_zero]
  rw [hadd]
  have hterm : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r),
      (3 * t).choose p.1 * r.choose p.2 ≤ ((t + 1) ^ (r + 4) * (t.choose a) ^ 3) * r.choose p.2 := by
    intro ⟨s, w⟩ hsw
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hsw
    rcases hsw with ⟨hsw, hw⟩
    refine Nat.mul_le_mul_right _ ?_
    exact choose_three_mul_le t s a r ha hr (by omega) (by omega)
  have hsum_r : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r), r.choose p.2 ≤ 2 ^ r := by
    have hsub : (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r) ⊆
        (Finset.range (r + 1)).image (fun w => (h - w, w)) := by
      intro ⟨s, w⟩ hsw
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hsw
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨w, by omega, by ext <;> [omega; rfl]⟩
    calc ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r), r.choose p.2
        ≤ ∑ p ∈ (Finset.range (r + 1)).image (fun w => (h - w, w)), r.choose p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ w ∈ Finset.range (r + 1), r.choose w := by
          rw [Finset.sum_image (fun w1 _ w2 _ h => (Prod.ext_iff.mp h).2)]
      _ = 2 ^ r := Nat.sum_range_choose r
  calc ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r), (3 * t).choose p.1 * r.choose p.2
      ≤ ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r),
          ((t + 1) ^ (r + 4) * (t.choose a) ^ 3) * r.choose p.2 := Finset.sum_le_sum hterm
    _ = ((t + 1) ^ (r + 4) * (t.choose a) ^ 3) *
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal h).filter (fun p => p.2 ≤ r), r.choose p.2 := by
        rw [← Finset.mul_sum]
    _ ≤ ((t + 1) ^ (r + 4) * (t.choose a) ^ 3) * 2 ^ r := Nat.mul_le_mul_left _ hsum_r
    _ = 2 ^ r * (t + 1) ^ (r + 4) * (t.choose a) ^ 3 := by ring

section CanonCubeSec

open scoped Classical

def cycRaw {n t : ℕ} (i0 i1 i2 : Fin t → Fin n) (ε : Fin t → Bool) (k : Fin t) :
    Equiv.Perm (Fin n) :=
  if ε k then threeCycle (i0 k) (i1 k) (i2 k) else 1

def evalListRaw {n t : ℕ} (i0 i1 i2 : Fin t → Fin n) (ε : Fin t → Bool) (l : List (Fin t)) :
    Equiv.Perm (Fin n) :=
  (l.map (cycRaw i0 i1 i2 ε)).prod

lemma cycRaw_apply_notin {n t : ℕ} (i0 i1 i2 : Fin t → Fin n) (ε : Fin t → Bool) (k : Fin t)
    {i : Fin n} (hi : i ∉ ({i0 k, i1 k, i2 k} : Finset (Fin n))) :
    cycRaw i0 i1 i2 ε k i = i := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  by_cases h : ε k
  · simp [cycRaw, h, threeCycle_apply_other hi.1 hi.2.1 hi.2.2]
  · simp [cycRaw, h]

lemma evalListRaw_apply_notin {n t : ℕ} (i0 i1 i2 : Fin t → Fin n) (ε : Fin t → Bool)
    (l : List (Fin t)) {i : Fin n}
    (hi : ∀ k ∈ l, i ∉ ({i0 k, i1 k, i2 k} : Finset (Fin n))) :
    evalListRaw i0 i1 i2 ε l i = i := by
  induction l with
  | nil => simp [evalListRaw]
  | cons k ks ih =>
    change (cycRaw i0 i1 i2 ε k * evalListRaw i0 i1 i2 ε ks) i = i
    rw [Equiv.Perm.mul_apply, ih (fun k' hk' => hi k' (List.mem_cons_of_mem k hk'))]
    exact cycRaw_apply_notin i0 i1 i2 ε k (hi k (by simp))

lemma evalListRaw_apply_mem {n t : ℕ} (i0 i1 i2 : Fin t → Fin n)
    (hdist : ∀ k, i0 k ≠ i1 k ∧ i1 k ≠ i2 k ∧ i0 k ≠ i2 k)
    (hdisj : ∀ k1 k2, k1 ≠ k2 →
      Disjoint ({i0 k1, i1 k1, i2 k1} : Finset (Fin n)) ({i0 k2, i1 k2, i2 k2} : Finset (Fin n)))
    (ε : Fin t → Bool) (l : List (Fin t)) (hl : l.Nodup) (k : Fin t) (hk : k ∈ l)
    {i : Fin n} (hi : i ∈ ({i0 k, i1 k, i2 k} : Finset (Fin n))) :
    evalListRaw i0 i1 i2 ε l i = cycRaw i0 i1 i2 ε k i := by
  induction l with
  | nil => simp at hk
  | cons k' ks ih =>
    simp only [List.nodup_cons] at hl
    change (cycRaw i0 i1 i2 ε k' * evalListRaw i0 i1 i2 ε ks) i = cycRaw i0 i1 i2 ε k i
    rw [Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hks
    · have hnotin : ∀ k2 ∈ ks, i ∉ ({i0 k2, i1 k2, i2 k2} : Finset (Fin n)) := fun k2 hk2 =>
        Finset.disjoint_left.mp (hdisj k k2 (fun h => hl.1 (h ▸ hk2))) hi
      rw [evalListRaw_apply_notin i0 i1 i2 ε ks hnotin]
    · have hd : Disjoint ({i0 k, i1 k, i2 k} : Finset (Fin n))
          ({i0 k', i1 k', i2 k'} : Finset (Fin n)) :=
        hdisj k k' (fun h => hl.1 (h ▸ hks))
      have hcycmem : cycRaw i0 i1 i2 ε k i ∈ ({i0 k, i1 k, i2 k} : Finset (Fin n)) := by
        by_cases hε : ε k
        · simp only [cycRaw, hε, ↓reduceIte]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · rw [threeCycle_apply_0 (hdist k).1 (hdist k).2.1 (hdist k).2.2]; right; left; rfl
          · rw [threeCycle_apply_1 (hdist k).1 (hdist k).2.1 (hdist k).2.2]; right; right; rfl
          · rw [threeCycle_apply_2 (hdist k).1 (hdist k).2.1 (hdist k).2.2]; left; rfl
        · simp [cycRaw, hε, hi]
      rw [ih hl.2 hks, cycRaw_apply_notin i0 i1 i2 ε k' (Finset.disjoint_left.mp hd hcycmem)]

structure CanonCube (n t : ℕ) (S0 : Fin n → Fin n → Bool) where
  base : Equiv.Perm (Fin n)
  i0 : Fin t → Fin n
  i1 : Fin t → Fin n
  i2 : Fin t → Fin n
  distinct : ∀ k, i0 k ≠ i1 k ∧ i1 k ≠ i2 k ∧ i0 k ≠ i2 k
  disjoint : ∀ k1 k2, k1 ≠ k2 →
    Disjoint ({i0 k1, i1 k1, i2 k1} : Finset (Fin n)) ({i0 k2, i1 k2, i2 k2} : Finset (Fin n))
  shore_base : ∀ k,
    S0 (i0 k) (base (i0 k)) = true ∧
    S0 (i1 k) (base (i1 k)) = true ∧
    S0 (i2 k) (base (i2 k)) = true
  shore_rot : ∀ k,
    S0 (i0 k) (base (i1 k)) = false ∧
    S0 (i1 k) (base (i2 k)) = false ∧
    S0 (i2 k) (base (i0 k)) = false

lemma CanonCube.ext {n t : ℕ} {S0 : Fin n → Fin n → Bool} {Q1 Q2 : CanonCube n t S0}
    (hb : Q1.base = Q2.base) (h0 : Q1.i0 = Q2.i0) (h1 : Q1.i1 = Q2.i1) (h2 : Q1.i2 = Q2.i2) :
    Q1 = Q2 := by
  cases Q1; cases Q2; simp only at hb h0 h1 h2; subst hb h0 h1 h2; rfl

noncomputable instance (n t : ℕ) (S0 : Fin n → Fin n → Bool) : Fintype (CanonCube n t S0) := by
  let P (x : Equiv.Perm (Fin n) × (Fin t → Fin n × Fin n × Fin n)) : Prop :=
    (∀ k, (x.2 k).1 ≠ (x.2 k).2.1 ∧ (x.2 k).2.1 ≠ (x.2 k).2.2 ∧ (x.2 k).1 ≠ (x.2 k).2.2) ∧
    (∀ k1 k2, k1 ≠ k2 → Disjoint ({(x.2 k1).1, (x.2 k1).2.1, (x.2 k1).2.2} : Finset (Fin n))
      ({(x.2 k2).1, (x.2 k2).2.1, (x.2 k2).2.2} : Finset (Fin n))) ∧
    (∀ k, S0 (x.2 k).1 (x.1 (x.2 k).1) = true ∧ S0 (x.2 k).2.1 (x.1 (x.2 k).2.1) = true ∧
      S0 (x.2 k).2.2 (x.1 (x.2 k).2.2) = true) ∧
    (∀ k, S0 (x.2 k).1 (x.1 (x.2 k).2.1) = false ∧ S0 (x.2 k).2.1 (x.1 (x.2 k).2.2) = false ∧
      S0 (x.2 k).2.2 (x.1 (x.2 k).1) = false)
  let e : CanonCube n t S0 ≃ {x // P x} :=
    { toFun := fun Q => ⟨(Q.base, fun k => (Q.i0 k, Q.i1 k, Q.i2 k)),
        Q.distinct, Q.disjoint, Q.shore_base, Q.shore_rot⟩
      invFun := fun ⟨⟨b, f⟩, h1, h2, h3, h4⟩ =>
        { base := b
          i0 := fun k => (f k).1
          i1 := fun k => (f k).2.1
          i2 := fun k => (f k).2.2
          distinct := h1
          disjoint := h2
          shore_base := h3
          shore_rot := h4 }
      left_inv := fun Q => CanonCube.ext rfl rfl rfl rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact Fintype.ofEquiv {x // P x} e.symm

def CanonCube.eval {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CanonCube n t S0)
    (ε : Fin t → Bool) : Equiv.Perm (Fin n) :=
  Q.base * evalListRaw Q.i0 Q.i1 Q.i2 ε (List.finRange t)

lemma CanonCube.eval_apply_k {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CanonCube n t S0)
    (ε : Fin t → Bool) (k : Fin t) :
    Q.eval ε (Q.i0 k) = Q.base (cycRaw Q.i0 Q.i1 Q.i2 ε k (Q.i0 k)) ∧
    Q.eval ε (Q.i1 k) = Q.base (cycRaw Q.i0 Q.i1 Q.i2 ε k (Q.i1 k)) ∧
    Q.eval ε (Q.i2 k) = Q.base (cycRaw Q.i0 Q.i1 Q.i2 ε k (Q.i2 k)) := by
  have hl : (List.finRange t).Nodup := List.nodup_finRange t
  have hk : k ∈ List.finRange t := List.mem_finRange k
  refine ⟨?_, ?_, ?_⟩
  · rw [CanonCube.eval, Equiv.Perm.mul_apply,
      evalListRaw_apply_mem Q.i0 Q.i1 Q.i2 Q.distinct Q.disjoint ε _ hl k hk (by simp)]
  · rw [CanonCube.eval, Equiv.Perm.mul_apply,
      evalListRaw_apply_mem Q.i0 Q.i1 Q.i2 Q.distinct Q.disjoint ε _ hl k hk (by simp)]
  · rw [CanonCube.eval, Equiv.Perm.mul_apply,
      evalListRaw_apply_mem Q.i0 Q.i1 Q.i2 Q.distinct Q.disjoint ε _ hl k hk (by simp)]

lemma CanonCube.eval_injective {n t : ℕ} {S0 : Fin n → Fin n → Bool} (Q : CanonCube n t S0) :
    Function.Injective Q.eval := by
  intro ε1 ε2 h
  ext k
  have hk := congrArg (fun σ : Equiv.Perm (Fin n) => Q.base⁻¹ (σ (Q.i0 k))) h
  have h1 := (Q.eval_apply_k ε1 k).1
  have h2 := (Q.eval_apply_k ε2 k).1
  rw [h1, h2] at hk
  change Q.base.symm (Q.base _) = Q.base.symm (Q.base _) at hk
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hk
  by_cases b1 : ε1 k <;> by_cases b2 : ε2 k
  · simp [b1, b2]
  · simp [cycRaw, b1, b2, threeCycle_apply_0 (Q.distinct k).1 (Q.distinct k).2.1 (Q.distinct k).2.2] at hk
    exact absurd hk.symm (Q.distinct k).1
  · simp [cycRaw, b1, b2, threeCycle_apply_0 (Q.distinct k).1 (Q.distinct k).2.1 (Q.distinct k).2.2] at hk
    exact absurd hk (Q.distinct k).1
  · simp [b1, b2]

noncomputable def deg {n : ℕ} (S0 : Fin n → Fin n → Bool) (t : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun Q : CanonCube n t S0 => ∃ ε : Fin t → Bool, Q.eval ε = σ)).card

lemma sum_deg_eq {n : ℕ} (S0 : Fin n → Fin n → Bool) (t : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), deg S0 t σ = 2 ^ t * Fintype.card (CanonCube n t S0) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      deg S0 t σ = (Finset.univ.filter (fun p : CanonCube n t S0 × (Fin t → Bool) => p.1.eval p.2 = σ)).card := by
    intro σ
    refine Finset.card_bij (fun Q hQ => (Q, Classical.choose (Finset.mem_filter.mp hQ).2)) ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
      exact Classical.choose_spec hQ
    · intro Q1 _ Q2 _ h
      exact (Prod.ext_iff.mp h).1
    · intro ⟨Q, ε⟩ hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hex : ∃ ε', Q.eval ε' = σ := ⟨ε, hQ⟩
      refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hex⟩, ?_⟩
      exact Prod.ext rfl (Q.eval_injective ((Classical.choose_spec hex).trans hQ.symm))
  simp_rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ p : CanonCube n t S0 × (Fin t → Bool),
      (∑ σ : Equiv.Perm (Fin n), if p.1.eval p.2 = σ then 1 else 0) = 1 := fun p => by simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  ring

def triSet {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (c : Bool) : Finset (Fin n × Fin n × Fin n) :=
  (U ×ˢ U ×ˢ U).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
    S0 t.1 (σ t.2.1) = c ∧ S0 t.2.1 (σ t.2.2) = c ∧ S0 t.2.2 (σ t.1) = c)

lemma card_triSet {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (c : Bool) : (triSet S0 σ U c).card = triCount S0 U σ c := rfl

def consEmb (t : Fin n × Fin n × Fin n) :
    List (Fin n × Fin n × Fin n) ↪ List (Fin n × Fin n × Fin n) :=
  ⟨fun l => t :: l, fun _ _ h => (List.cons.inj h).2⟩

def validSeq {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : Bool) :
    ℕ → Finset (Fin n) → Finset (List (Fin n × Fin n × Fin n))
  | 0, _ => {[]}
  | k + 1, U => (triSet S0 σ U c).biUnion fun t =>
      (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).map (consEmb t)

lemma card_validSeq_succ {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : Bool)
    (k : ℕ) (U : Finset (Fin n)) :
    (validSeq S0 σ c (k + 1) U).card =
      ∑ t ∈ triSet S0 σ U c,
        (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card := by
  rw [validSeq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => Finset.card_map _
  · intro t1 _ t2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_map, consEmb] at hl1 hl2
    rcases hl1 with ⟨l1, _, rfl⟩
    rcases hl2 with ⟨l2, _, h⟩
    exact hne (List.cons.inj h).1.symm

def H1 {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => S0 i (σ i) = true)

def H0 {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => S0 i (σ i) = false)

lemma card_H1 {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (H1 S0 σ).card = hitsMask S0 σ := rfl

lemma card_H0 {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (H0 S0 σ).card = n - hitsMask S0 σ := by
  have hunion : H1 S0 σ ∪ H0 S0 σ = Finset.univ := by
    ext i; simp [H1, H0]
  have hdisj : Disjoint (H1 S0 σ) (H0 S0 σ) := by
    rw [Finset.disjoint_left]; intro i h1 h0
    simp only [H1, H0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
    rw [h1] at h0; cases h0
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_H1] at this
  omega

lemma mem_validSeq_iff {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : Bool) :
    ∀ (k : ℕ) (U : Finset (Fin n)) (l : List (Fin n × Fin n × Fin n)),
      l ∈ validSeq S0 σ c k U ↔
        l.length = k ∧
        (∀ x ∈ l, x ∈ triSet S0 σ U c) ∧
        (∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a ≠ b →
          Disjoint ({l[a].1, l[a].2.1, l[a].2.2} : Finset (Fin n))
            ({l[b].1, l[b].2.1, l[b].2.2} : Finset (Fin n))) := by
  intro k
  induction k with
  | zero =>
    intro U l
    simp only [validSeq, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨rfl, fun _ h => by simp at h, fun a _ ha => by simp at ha⟩
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    intro U l
    simp only [validSeq, Finset.mem_biUnion, Finset.mem_map, consEmb]
    constructor
    · rintro ⟨t, ht, l', hl', hcons⟩
      change t :: l' = l at hcons
      subst hcons
      rw [ih] at hl'
      rcases hl' with ⟨hlen, hmem, hdisj⟩
      have h0_sub : ∀ (b' : ℕ) (hb' : b' < l'.length),
          Disjoint ({t.1, t.2.1, t.2.2} : Finset (Fin n))
            ({l'[b'].1, l'[b'].2.1, l'[b'].2.2} : Finset (Fin n)) := by
        intro b' hb'
        have hbmem := hmem l'[b'] (List.getElem_mem hb')
        simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hbmem
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
        · exact hbmem.1.1.2.2.1 h.symm
        · exact hbmem.1.2.1.2.2.1 h.symm
        · exact hbmem.1.2.2.2.2.1 h.symm
        · exact hbmem.1.1.2.1 h.symm
        · exact hbmem.1.2.1.2.1 h.symm
        · exact hbmem.1.2.2.2.1 h.symm
        · exact hbmem.1.1.1 h.symm
        · exact hbmem.1.2.1.1 h.symm
        · exact hbmem.1.2.2.1 h.symm
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht
        · have hxU := hmem x hx'
          simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hxU ⊢
          exact ⟨⟨hxU.1.1.2.2.2, hxU.1.2.1.2.2.2, hxU.1.2.2.2.2.2⟩, hxU.2⟩
      · intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => exact absurd rfl hab
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact h0_sub b' (by simpa using hb)
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact (h0_sub a' (by simpa using ha)).symm
          | succ b' =>
            simp only [List.getElem_cons_succ]
            exact hdisj a' b' (by simpa using ha) (by simpa using hb) (by omega)
    · rintro ⟨hlen, hmem, hdisj⟩
      cases l with
      | nil => simp at hlen
      | cons t l' =>
        have ht : t ∈ triSet S0 σ U c := hmem t (by simp)
        refine ⟨t, ht, l', (ih (((U.erase t.1).erase t.2.1).erase t.2.2) l').mpr ⟨by simpa using hlen, ?_, ?_⟩, rfl⟩
        · intro x hx
          have hxU := hmem x (List.mem_cons_of_mem t hx)
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx
          have hdisj0 := hdisj 0 (idx + 1) (by simp) (by simpa using Nat.succ_lt_succ hidx) (by omega)
          rw [List.getElem_cons_zero, List.getElem_cons_succ, hget, Finset.disjoint_left] at hdisj0
          have ht1 : t.1 ∉ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) := hdisj0 (by simp)
          have ht2 : t.2.1 ∉ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) := hdisj0 (by simp)
          have ht3 : t.2.2 ∉ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) := hdisj0 (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht1 ht2 ht3
          simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hxU ⊢
          refine ⟨⟨?_, ?_, ?_⟩, hxU.2⟩
          · exact ⟨Ne.symm ht3.1, Ne.symm ht2.1, Ne.symm ht1.1, hxU.1.1⟩
          · exact ⟨Ne.symm ht3.2.1, Ne.symm ht2.2.1, Ne.symm ht1.2.1, hxU.1.2.1⟩
          · exact ⟨Ne.symm ht3.2.2, Ne.symm ht2.2.2, Ne.symm ht1.2.2, hxU.1.2.2⟩
        · intro a' b' ha' hb' hab'
          exact hdisj (a' + 1) (b' + 1) (by simp [ha']) (by simp [hb']) (by omega)

private lemma evalListRaw_base_cancel {n t : ℕ} (σ : Equiv.Perm (Fin n))
    (i0 i1 i2 : Fin t → Fin n)
    (hdist : ∀ k, i0 k ≠ i1 k ∧ i1 k ≠ i2 k ∧ i0 k ≠ i2 k)
    (hdisj : ∀ k1 k2, k1 ≠ k2 →
      Disjoint ({i0 k1, i1 k1, i2 k1} : Finset (Fin n)) ({i0 k2, i1 k2, i2 k2} : Finset (Fin n)))
    (ε : Fin t → Bool) (k : Fin t) :
    let evL := evalListRaw i0 i1 i2 ε (List.finRange t)
    let base := σ * evL⁻¹
    base (cycRaw i0 i1 i2 ε k (i0 k)) = σ (i0 k) ∧
    base (cycRaw i0 i1 i2 ε k (i1 k)) = σ (i1 k) ∧
    base (cycRaw i0 i1 i2 ε k (i2 k)) = σ (i2 k) := by
  intro evL base
  have hl := List.nodup_finRange t
  have hk := List.mem_finRange k
  have h0 := evalListRaw_apply_mem i0 i1 i2 hdist hdisj ε _ hl k hk (Finset.mem_insert_self _ _)
  have h1 := evalListRaw_apply_mem i0 i1 i2 hdist hdisj ε _ hl k hk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h2 := evalListRaw_apply_mem i0 i1 i2 hdist hdisj ε _ hl k hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [base, evL]; rw [← h0, Equiv.Perm.mul_apply]; change σ (evL.symm (evL _)) = _; rw [Equiv.symm_apply_apply]
  · dsimp only [base, evL]; rw [← h1, Equiv.Perm.mul_apply]; change σ (evL.symm (evL _)) = _; rw [Equiv.symm_apply_apply]
  · dsimp only [base, evL]; rw [← h2, Equiv.Perm.mul_apply]; change σ (evL.symm (evL _)) = _; rw [Equiv.symm_apply_apply]

lemma card_filter_eval_eq {n t : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (ε : Fin t → Bool) :
    (Finset.univ.filter (fun Q : CanonCube n t S0 => Q.eval ε = σ)).card =
      (validSeq S0 σ false (Finset.univ.filter (fun k : Fin t => ε k = false)).card (H1 S0 σ)).card *
      (validSeq S0 σ true (Finset.univ.filter (fun k : Fin t => ε k = true)).card (H0 S0 σ)).card := by
  let K0 : List (Fin t) := (Finset.univ.filter (fun k : Fin t => ε k = false)).sort (· ≤ ·)
  let K1 : List (Fin t) := (Finset.univ.filter (fun k : Fin t => ε k = true)).sort (· ≤ ·)
  have hK0_len : K0.length = (Finset.univ.filter (fun k : Fin t => ε k = false)).card :=
    Finset.length_sort _
  have hK1_len : K1.length = (Finset.univ.filter (fun k : Fin t => ε k = true)).card :=
    Finset.length_sort _
  have hK0_nodup : K0.Nodup := Finset.sort_nodup _ _
  have hK1_nodup : K1.Nodup := Finset.sort_nodup _ _
  have hK0_mem : ∀ k, k ∈ K0 ↔ ε k = false := fun k => by
    simp [K0, Finset.mem_sort]
  have hK1_mem : ∀ k, k ∈ K1 ↔ ε k = true := fun k => by
    simp [K1, Finset.mem_sort]
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun Q _ => (K0.map (fun k => (Q.i0 k, Q.i1 k, Q.i2 k)),
                 K1.map (fun k => (Q.i0 k, Q.i2 k, Q.i1 k)))) ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    have hσ := hQ.2
    rw [Finset.mem_product]
    constructor
    · rw [mem_validSeq_iff]
      refine ⟨by simp [hK0_len], ?_, ?_⟩
      · intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨k, hk, rfl⟩
        have hεk : ε k = false := (hK0_mem k).mp hk
        have hev := Q.eval_apply_k ε k
        rw [hσ] at hev
        simp only [cycRaw, hεk, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply] at hev
        simp only [triSet, H1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_, ?_⟩, (Q.distinct k).1, (Q.distinct k).2.1, (Q.distinct k).2.2, ?_, ?_, ?_⟩
        · rw [hev.1]; exact (Q.shore_base k).1
        · rw [hev.2.1]; exact (Q.shore_base k).2.1
        · rw [hev.2.2]; exact (Q.shore_base k).2.2
        · rw [hev.2.1]; exact (Q.shore_rot k).1
        · rw [hev.2.2]; exact (Q.shore_rot k).2.1
        · rw [hev.1]; exact (Q.shore_rot k).2.2
      · intro a b ha hb hab
        have ha' : a < K0.length := by simpa using ha
        have hb' : b < K0.length := by simpa using hb
        rw [List.getElem_map, List.getElem_map]
        have hka : K0[a] ≠ K0[b] := fun h => hab (hK0_nodup.getElem_inj_iff.mp h)
        exact Q.disjoint _ _ hka
    · rw [mem_validSeq_iff]
      refine ⟨by simp [hK1_len], ?_, ?_⟩
      · intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨k, hk, rfl⟩
        have hεk : ε k = true := (hK1_mem k).mp hk
        have hev := Q.eval_apply_k ε k
        rw [hσ] at hev
        simp only [cycRaw, hεk, ↓reduceIte,
          threeCycle_apply_0 (Q.distinct k).1 (Q.distinct k).2.1 (Q.distinct k).2.2,
          threeCycle_apply_1 (Q.distinct k).1 (Q.distinct k).2.1 (Q.distinct k).2.2,
          threeCycle_apply_2 (Q.distinct k).1 (Q.distinct k).2.1 (Q.distinct k).2.2] at hev
        simp only [triSet, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_, ?_⟩, (Q.distinct k).2.2, (Q.distinct k).2.1.symm, (Q.distinct k).1, ?_, ?_, ?_⟩
        · rw [hev.1]; exact (Q.shore_rot k).1
        · rw [hev.2.2]; exact (Q.shore_rot k).2.2
        · rw [hev.2.1]; exact (Q.shore_rot k).2.1
        · rw [hev.2.2]; exact (Q.shore_base k).1
        · rw [hev.2.1]; exact (Q.shore_base k).2.2
        · rw [hev.1]; exact (Q.shore_base k).2.1
      · intro a b ha hb hab
        have ha' : a < K1.length := by simpa using ha
        have hb' : b < K1.length := by simpa using hb
        rw [List.getElem_map, List.getElem_map]
        have hka : K1[a] ≠ K1[b] := fun h => hab (hK1_nodup.getElem_inj_iff.mp h)
        have hd := Finset.disjoint_left.mp (Q.disjoint _ _ hka)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        have h1v : v ∈ ({Q.i0 K1[a], Q.i1 K1[a], Q.i2 K1[a]} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have h2v : v ∈ ({Q.i0 K1[b], Q.i1 K1[b], Q.i2 K1[b]} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hd h1v h2v
  · intro Q1 hQ1 Q2 hQ2 h
    rw [Finset.mem_filter] at hQ1 hQ2
    have hp := Prod.ext_iff.mp h
    have hi0 : Q1.i0 = Q2.i0 := by
      funext k
      by_cases hk : ε k = false
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK0_mem k).mpr hk)
        have hmap := congrArg (fun l => l[idx]?) hp.1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp hmap).1
      · have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK1_mem k).mpr hk1)
        have hmap := congrArg (fun l => l[idx]?) hp.2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp hmap).1
    have hi1 : Q1.i1 = Q2.i1 := by
      funext k
      by_cases hk : ε k = false
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK0_mem k).mpr hk)
        have hmap := congrArg (fun l => l[idx]?) hp.1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp (Prod.ext_iff.mp hmap).2).1
      · have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK1_mem k).mpr hk1)
        have hmap := congrArg (fun l => l[idx]?) hp.2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp (Prod.ext_iff.mp hmap).2).2
    have hi2 : Q1.i2 = Q2.i2 := by
      funext k
      by_cases hk : ε k = false
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK0_mem k).mpr hk)
        have hmap := congrArg (fun l => l[idx]?) hp.1
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp (Prod.ext_iff.mp hmap).2).2
      · have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hK1_mem k).mpr hk1)
        have hmap := congrArg (fun l => l[idx]?) hp.2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq, hget] at hmap
        exact (Prod.ext_iff.mp (Prod.ext_iff.mp hmap).2).1
    have hev_eq : evalListRaw Q1.i0 Q1.i1 Q1.i2 ε (List.finRange t) =
        evalListRaw Q2.i0 Q2.i1 Q2.i2 ε (List.finRange t) := by
      simp [evalListRaw, cycRaw, hi0, hi1, hi2]
    have hb : Q1.base = Q2.base := by
      have h1 := hQ1.2
      have h2 := hQ2.2
      dsimp only [CanonCube.eval] at h1 h2
      rw [hev_eq] at h1
      exact mul_right_cancel (h1.trans h2.symm)
    exact CanonCube.ext hb hi0 hi1 hi2
  · intro ⟨l0, l1⟩ hl
    rw [Finset.mem_product, mem_validSeq_iff, mem_validSeq_iff] at hl
    rcases hl with ⟨⟨hl0_len, hl0_mem, hl0_disj⟩, ⟨hl1_len, hl1_mem, hl1_disj⟩⟩
    let getTri : Fin t → Fin n × Fin n × Fin n := fun k =>
      if hk : ε k = false then
        l0.get ⟨K0.idxOf k, by rw [hl0_len, ← hK0_len]; exact List.idxOf_lt_length_iff.mpr ((hK0_mem k).mpr hk)⟩
      else
        let t1 := l1.get ⟨K1.idxOf k, by rw [hl1_len, ← hK1_len]; exact List.idxOf_lt_length_iff.mpr ((hK1_mem k).mpr (Bool.eq_true_of_not_eq_false hk))⟩
        (t1.1, t1.2.2, t1.2.1)
    let i0 : Fin t → Fin n := fun k => (getTri k).1
    let i1 : Fin t → Fin n := fun k => (getTri k).2.1
    let i2 : Fin t → Fin n := fun k => (getTri k).2.2
    have hget_f : ∀ (k : Fin t) (hk : ε k = false),
        ∃ hlt : K0.idxOf k < l0.length, getTri k = l0[K0.idxOf k]'hlt := by
      intro k hk
      have hlt : K0.idxOf k < l0.length := by
        rw [hl0_len, ← hK0_len]; exact List.idxOf_lt_length_iff.mpr ((hK0_mem k).mpr hk)
      exact ⟨hlt, by dsimp only [getTri]; rw [dif_pos hk, List.get_eq_getElem]⟩
    have hget_t : ∀ (k : Fin t) (hk : ¬ε k = false),
        ∃ hlt : K1.idxOf k < l1.length,
          getTri k = ((l1[K1.idxOf k]'hlt).1, (l1[K1.idxOf k]'hlt).2.2, (l1[K1.idxOf k]'hlt).2.1) := by
      intro k hk
      have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
      have hlt : K1.idxOf k < l1.length := by
        rw [hl1_len, ← hK1_len]; exact List.idxOf_lt_length_iff.mpr ((hK1_mem k).mpr hk1)
      exact ⟨hlt, by dsimp only [getTri]; rw [dif_neg hk, List.get_eq_getElem]⟩
    have hdist : ∀ k, i0 k ≠ i1 k ∧ i1 k ≠ i2 k ∧ i0 k ≠ i2 k := by
      intro k
      by_cases hk : ε k = false
      · obtain ⟨hlt, hgt⟩ := hget_f k hk
        have hmem := hl0_mem (getTri k) (by rw [hgt]; exact List.getElem_mem hlt)
        simp only [triSet, Finset.mem_filter] at hmem
        exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩
      · obtain ⟨hlt, hgt⟩ := hget_t k hk
        have hmem := hl1_mem (l1[K1.idxOf k]'hlt) (List.getElem_mem hlt)
        simp only [triSet, Finset.mem_filter] at hmem
        dsimp only [i0, i1, i2]
        rw [hgt]
        exact ⟨hmem.2.2.2.1, hmem.2.2.1.symm, hmem.2.1⟩
    have hdisj : ∀ k1 k2, k1 ≠ k2 →
        Disjoint ({i0 k1, i1 k1, i2 k1} : Finset (Fin n)) ({i0 k2, i1 k2, i2 k2} : Finset (Fin n)) := by
      intro k1 k2 hne
      by_cases hk1 : ε k1 = false <;> by_cases hk2 : ε k2 = false
      · obtain ⟨hlt1, hgt1⟩ := hget_f k1 hk1
        obtain ⟨hlt2, hgt2⟩ := hget_f k2 hk2
        have hidx_ne : K0.idxOf k1 ≠ K0.idxOf k2 := by
          intro h
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hK0_mem k1).mpr hk1))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hK0_mem k2).mpr hk2))
          have h12 : K0[List.idxOf k1 K0]'(List.idxOf_lt_length_iff.mpr ((hK0_mem k1).mpr hk1)) =
              K0[List.idxOf k2 K0]'(List.idxOf_lt_length_iff.mpr ((hK0_mem k2).mpr hk2)) := by
            congr 1
          exact hne (h1.symm.trans (h12.trans h2))
        have hd := hl0_disj (K0.idxOf k1) (K0.idxOf k2) hlt1 hlt2 hidx_ne
        dsimp only [i0, i1, i2]
        rw [hgt1, hgt2]
        exact hd
      · obtain ⟨hlt1, hgt1⟩ := hget_f k1 hk1
        obtain ⟨hlt2, hgt2⟩ := hget_t k2 hk2
        have h1 := hl0_mem (l0[K0.idxOf k1]'hlt1) (List.getElem_mem hlt1)
        have h2 := hl1_mem (l1[K1.idxOf k2]'hlt2) (List.getElem_mem hlt2)
        simp only [triSet, H1, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        dsimp only [i0, i1, i2] at hv1 hv2
        rw [hgt1] at hv1; rw [hgt2] at hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
        · rw [← h, h1.1.1] at h2; cases h2.1.1
        · rw [← h, h1.1.1] at h2; cases h2.1.2.2
        · rw [← h, h1.1.1] at h2; cases h2.1.2.1
        · rw [← h, h1.1.2.1] at h2; cases h2.1.1
        · rw [← h, h1.1.2.1] at h2; cases h2.1.2.2
        · rw [← h, h1.1.2.1] at h2; cases h2.1.2.1
        · rw [← h, h1.1.2.2] at h2; cases h2.1.1
        · rw [← h, h1.1.2.2] at h2; cases h2.1.2.2
        · rw [← h, h1.1.2.2] at h2; cases h2.1.2.1
      · obtain ⟨hlt1, hgt1⟩ := hget_t k1 hk1
        obtain ⟨hlt2, hgt2⟩ := hget_f k2 hk2
        have h1 := hl1_mem (l1[K1.idxOf k1]'hlt1) (List.getElem_mem hlt1)
        have h2 := hl0_mem (l0[K0.idxOf k2]'hlt2) (List.getElem_mem hlt2)
        simp only [triSet, H1, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        dsimp only [i0, i1, i2] at hv1 hv2
        rw [hgt1] at hv1; rw [hgt2] at hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
        · rw [h, h2.1.1] at h1; cases h1.1.1
        · rw [h, h2.1.2.1] at h1; cases h1.1.1
        · rw [h, h2.1.2.2] at h1; cases h1.1.1
        · rw [h, h2.1.1] at h1; cases h1.1.2.2
        · rw [h, h2.1.2.1] at h1; cases h1.1.2.2
        · rw [h, h2.1.2.2] at h1; cases h1.1.2.2
        · rw [h, h2.1.1] at h1; cases h1.1.2.1
        · rw [h, h2.1.2.1] at h1; cases h1.1.2.1
        · rw [h, h2.1.2.2] at h1; cases h1.1.2.1
      · obtain ⟨hlt1, hgt1⟩ := hget_t k1 hk1
        obtain ⟨hlt2, hgt2⟩ := hget_t k2 hk2
        have hk1' : ε k1 = true := Bool.eq_true_of_not_eq_false hk1
        have hk2' : ε k2 = true := Bool.eq_true_of_not_eq_false hk2
        have hidx_ne : K1.idxOf k1 ≠ K1.idxOf k2 := by
          intro h
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hK1_mem k1).mpr hk1'))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hK1_mem k2).mpr hk2'))
          have h12 : K1[List.idxOf k1 K1]'(List.idxOf_lt_length_iff.mpr ((hK1_mem k1).mpr hk1')) =
              K1[List.idxOf k2 K1]'(List.idxOf_lt_length_iff.mpr ((hK1_mem k2).mpr hk2')) := by
            congr 1
          exact hne (h1.symm.trans (h12.trans h2))
        have hd := Finset.disjoint_left.mp (hl1_disj (K1.idxOf k1) (K1.idxOf k2) hlt1 hlt2 hidx_ne)
        dsimp only [i0, i1, i2]
        rw [hgt1, hgt2]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
        have h1v : v ∈ ({l1[K1.idxOf k1].1, l1[K1.idxOf k1].2.1, l1[K1.idxOf k1].2.2} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have h2v : v ∈ ({l1[K1.idxOf k2].1, l1[K1.idxOf k2].2.1, l1[K1.idxOf k2].2.2} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact hd h1v h2v
    let evL : Equiv.Perm (Fin n) := evalListRaw i0 i1 i2 ε (List.finRange t)
    let base : Equiv.Perm (Fin n) := σ * evL⁻¹
    have hev_k : ∀ k, base (cycRaw i0 i1 i2 ε k (i0 k)) = σ (i0 k) ∧
        base (cycRaw i0 i1 i2 ε k (i1 k)) = σ (i1 k) ∧
        base (cycRaw i0 i1 i2 ε k (i2 k)) = σ (i2 k) :=
      fun k => evalListRaw_base_cancel σ i0 i1 i2 hdist hdisj ε k
    have hsb : ∀ k, S0 (i0 k) (base (i0 k)) = true ∧ S0 (i1 k) (base (i1 k)) = true ∧
        S0 (i2 k) (base (i2 k)) = true := by
      intro k
      have hvk := hev_k k
      by_cases hk : ε k = false
      · simp only [cycRaw, hk, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply] at hvk
        obtain ⟨hlt, hgt⟩ := hget_f k hk
        have hmem := hl0_mem (getTri k) (by rw [hgt]; exact List.getElem_mem hlt)
        simp only [triSet, H1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
        rw [hvk.1, hvk.2.1, hvk.2.2]
        exact hmem.1
      · have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
        simp only [cycRaw, hk1, ↓reduceIte,
          threeCycle_apply_0 (hdist k).1 (hdist k).2.1 (hdist k).2.2,
          threeCycle_apply_1 (hdist k).1 (hdist k).2.1 (hdist k).2.2,
          threeCycle_apply_2 (hdist k).1 (hdist k).2.1 (hdist k).2.2] at hvk
        obtain ⟨hlt, hgt⟩ := hget_t k hk
        have hmem := hl1_mem (l1[K1.idxOf k]'hlt) (List.getElem_mem hlt)
        simp only [triSet, Finset.mem_filter] at hmem
        dsimp only [i0, i1, i2] at hvk ⊢
        rw [hgt] at hvk ⊢
        rw [hvk.2.2, hvk.1, hvk.2.1]
        exact ⟨hmem.2.2.2.2.1, hmem.2.2.2.2.2.2, hmem.2.2.2.2.2.1⟩
    have hsr : ∀ k, S0 (i0 k) (base (i1 k)) = false ∧ S0 (i1 k) (base (i2 k)) = false ∧
        S0 (i2 k) (base (i0 k)) = false := by
      intro k
      have hvk := hev_k k
      by_cases hk : ε k = false
      · simp only [cycRaw, hk, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply] at hvk
        obtain ⟨hlt, hgt⟩ := hget_f k hk
        have hmem := hl0_mem (getTri k) (by rw [hgt]; exact List.getElem_mem hlt)
        simp only [triSet, Finset.mem_filter] at hmem
        rw [hvk.2.1, hvk.2.2, hvk.1]
        exact hmem.2.2.2.2
      · have hk1 : ε k = true := Bool.eq_true_of_not_eq_false hk
        simp only [cycRaw, hk1, ↓reduceIte,
          threeCycle_apply_0 (hdist k).1 (hdist k).2.1 (hdist k).2.2,
          threeCycle_apply_1 (hdist k).1 (hdist k).2.1 (hdist k).2.2,
          threeCycle_apply_2 (hdist k).1 (hdist k).2.1 (hdist k).2.2] at hvk
        obtain ⟨hlt, hgt⟩ := hget_t k hk
        have hmem := hl1_mem (l1[K1.idxOf k]'hlt) (List.getElem_mem hlt)
        simp only [triSet, H0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
        dsimp only [i0, i1, i2] at hvk ⊢
        rw [hgt] at hvk ⊢
        rw [hvk.1, hvk.2.1, hvk.2.2]
        exact ⟨hmem.1.1, hmem.1.2.2, hmem.1.2.1⟩
    let Q : CanonCube n t S0 :=
      { base := base
        i0 := i0
        i1 := i1
        i2 := i2
        distinct := hdist
        disjoint := hdisj
        shore_base := hsb
        shore_rot := hsr }
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, by simp [Q, CanonCube.eval, base, evL]⟩, ?_⟩
    ext1
    · refine List.ext_getElem (by simp [hK0_len, hl0_len]) fun idx h1 h2 => ?_
      have h1' : idx < K0.length := by simpa using h1
      have hk_mem : K0[idx] ∈ K0 := List.getElem_mem h1'
      have hk0 : ε K0[idx] = false := (hK0_mem K0[idx]).mp hk_mem
      obtain ⟨hlt, hgt⟩ := hget_f K0[idx] hk0
      rw [List.getElem_map]
      dsimp only [Q, i0, i1, i2]
      rw [hgt]
      simp [hK0_nodup.idxOf_getElem]
    · refine List.ext_getElem (by simp [hK1_len, hl1_len]) fun idx h1 h2 => ?_
      have h1' : idx < K1.length := by simpa using h1
      have hk_mem : K1[idx] ∈ K1 := List.getElem_mem h1'
      have hk1 : ε K1[idx] = true := (hK1_mem K1[idx]).mp hk_mem
      have hne : ¬ (ε K1[idx] = false) := by rw [hk1]; decide
      obtain ⟨hlt, hgt⟩ := hget_t K1[idx] hne
      rw [List.getElem_map]
      dsimp only [Q, i0, i1, i2]
      rw [hgt]
      simp [hK1_nodup.idxOf_getElem]

lemma deg_eq_sum_validSeq {n t : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    deg S0 t σ = ∑ a ∈ Finset.range (t + 1),
      t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
        (validSeq S0 σ true (t - a) (H0 S0 σ)).card := by
  have hdisj : ∀ ε1 : Fin t → Bool, ∀ ε2 : Fin t → Bool, ε1 ≠ ε2 →
      Disjoint (Finset.univ.filter (fun Q : CanonCube n t S0 => Q.eval ε1 = σ))
        (Finset.univ.filter (fun Q : CanonCube n t S0 => Q.eval ε2 = σ)) := by
    intro ε1 ε2 hne
    rw [Finset.disjoint_left]
    intro Q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Q.eval_injective (h1.2.trans h2.2.symm))
  have hfilt : (Finset.univ.filter (fun Q : CanonCube n t S0 => ∃ ε : Fin t → Bool, Q.eval ε = σ)) =
      Finset.univ.biUnion (fun ε : Fin t → Bool =>
        Finset.univ.filter (fun Q : CanonCube n t S0 => Q.eval ε = σ)) := by
    ext Q; simp
  rw [deg, hfilt, Finset.card_biUnion (fun ε1 _ ε2 _ h => hdisj ε1 ε2 h)]
  have hterm : ∀ ε : Fin t → Bool,
      (Finset.univ.filter (fun Q : CanonCube n t S0 => Q.eval ε = σ)).card =
        (validSeq S0 σ false (Finset.univ.filter (fun k : Fin t => ε k = false)).card (H1 S0 σ)).card *
        (validSeq S0 σ true (t - (Finset.univ.filter (fun k : Fin t => ε k = false)).card) (H0 S0 σ)).card := by
    intro ε
    rw [card_filter_eval_eq]
    have hcompl : (Finset.univ.filter (fun k : Fin t => ε k = true)).card =
        t - (Finset.univ.filter (fun k : Fin t => ε k = false)).card := by
      have hu : Finset.univ.filter (fun k : Fin t => ε k = false) ∪
          Finset.univ.filter (fun k : Fin t => ε k = true) = Finset.univ := by
        ext k; simp [Bool.eq_false_or_eq_true]
      have hd : Disjoint (Finset.univ.filter (fun k : Fin t => ε k = false))
          (Finset.univ.filter (fun k : Fin t => ε k = true)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hc
      omega
    rw [hcompl]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ε : Fin t → Bool =>
      (Finset.univ.filter (fun k : Fin t => ε k = false)).card)
      (t := Finset.range (t + 1)) (fun ε _ => Finset.mem_range.mpr (by
        have := Finset.card_le_univ (Finset.univ.filter (fun k : Fin t => ε k = false))
        rw [Fintype.card_fin] at this; omega))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hfiber : (Finset.univ.filter (fun ε : Fin t → Bool =>
      (Finset.univ.filter (fun k : Fin t => ε k = false)).card = a)).card = t.choose a := by
    have heq : Finset.univ.filter (fun ε : Fin t → Bool =>
        (Finset.univ.filter (fun k : Fin t => ε k = false)).card = a) =
        (Finset.univ.powersetCard a).map
          ⟨fun s k => if k ∈ s then false else true, fun s1 s2 h => by
            ext k
            have hk := congrFun h k
            by_cases h1 : k ∈ s1 <;> by_cases h2 : k ∈ s2 <;> simp [h1, h2] at hk ⊢⟩ := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_powersetCard, Finset.subset_univ, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        refine ⟨Finset.univ.filter (fun k => ε k = false), h, ?_⟩
        ext k
        change (if k ∈ Finset.univ.filter (fun k => ε k = false) then false else true) = ε k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hε : ε k <;> simp
      · rintro ⟨s, hs, rfl⟩
        rw [← hs]; congr 1; ext k; simp [Finset.mem_filter]
    rw [heq, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc ∑ ε ∈ Finset.univ.filter (fun ε : Fin t → Bool =>
          (Finset.univ.filter (fun k : Fin t => ε k = false)).card = a),
          (validSeq S0 σ false (Finset.univ.filter (fun k : Fin t => ε k = false)).card (H1 S0 σ)).card *
          (validSeq S0 σ true (t - (Finset.univ.filter (fun k : Fin t => ε k = false)).card) (H0 S0 σ)).card
      = ∑ _ε ∈ Finset.univ.filter (fun ε : Fin t → Bool =>
          (Finset.univ.filter (fun k : Fin t => ε k = false)).card = a),
          (validSeq S0 σ false a (H1 S0 σ)).card * (validSeq S0 σ true (t - a) (H0 S0 σ)).card := by
        refine Finset.sum_congr rfl fun ε hε => ?_
        rw [(Finset.mem_filter.mp hε).2]
    _ = t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
          (validSeq S0 σ true (t - a) (H0 S0 σ)).card := by
        rw [Finset.sum_const, hfiber, smul_eq_mul, mul_assoc]

end CanonCubeSec

section DegBounds

lemma exp_neg_two_mul_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  let g : ℝ → ℝ := fun u => 1 - u - Real.exp (-2 * u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * Real.exp (-2 * u) - 1) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      have hsub := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      simp only [zero_sub] at hsub
      exact hsub
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * u) * (-2)) u := by
      have hu : HasDerivAt (fun u : ℝ => -2 * u) (-2) u := by
        simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
      exact hu.exp
    convert h1.sub h2 using 1
    ring
  let x0 : ℝ := Real.log 2 / 2
  have hx0_pos : 0 ≤ x0 := by
    dsimp only [x0]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hx0_le : x0 ≤ 1 / 2 := by
    dsimp only [x0]
    linarith [Real.log_two_lt_d9]
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : 0 ≤ g (1 / 2) := by
    dsimp only [g]
    norm_num
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith
    linarith
  by_cases hle : x ≤ x0
  · have hmono : MonotoneOn g (Set.Icc 0 x0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [(hg_deriv u).deriv]
      have hu_le : u ≤ x0 := (interior_subset hu).2
      have h2u : -Real.log 2 ≤ -2 * u := by dsimp only [x0] at hu_le; linarith
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-2 * u) := by
        have := Real.exp_le_exp.mpr h2u
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
        linarith
      linarith
    have hx_mem : x ∈ Set.Icc 0 x0 := ⟨hx0, hle⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 x0 := ⟨le_rfl, hx0_pos⟩
    have hge := hmono h0_mem hx_mem hx0
    rw [hg0] at hge
    dsimp only [g] at hge
    linarith
  · have hanti : AntitoneOn g (Set.Icc x0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x0 (1 / 2))
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [(hg_deriv u).deriv]
      have hu_ge : x0 ≤ u := (interior_subset hu).1
      have h2u : -2 * u ≤ -Real.log 2 := by dsimp only [x0] at hu_ge; linarith
      have hexp : Real.exp (-2 * u) ≤ (1 / 2 : ℝ) := by
        have := Real.exp_le_exp.mpr h2u
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
        linarith
      linarith
    have hx_mem : x ∈ Set.Icc x0 (1 / 2) := ⟨le_of_not_ge hle, hx1⟩
    have h1_mem : (1 / 2 : ℝ) ∈ Set.Icc x0 (1 / 2) := ⟨hx0_le, le_rfl⟩
    have hge := hanti hx_mem h1_mem hx1
    have hpos : 0 ≤ g x := hg_half.trans hge
    dsimp only [g] at hpos
    linarith

lemma sum_inv_sqrt_step_le (m : ℕ) (hm : 3 ≤ m) :
    1 / Real.sqrt (m : ℝ) ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm3_nonneg : (0 : ℝ) ≤ ((m - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm3_le : ((m - 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 3
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 3 : ℕ) : ℝ) := by positivity
  have hdiff_mul : (Real.sqrt (m : ℝ) + Real.sqrt ((m - 3 : ℕ) : ℝ)) *
      (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) = 3 := by
    have h1 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have h2 : (Real.sqrt ((m - 3 : ℕ) : ℝ)) ^ 2 = ((m - 3 : ℕ) : ℝ) := Real.sq_sqrt hm3_nonneg
    have hm3_eq : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := by
      rw [Nat.cast_sub hm]; norm_num
    nlinarith
  have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m - 3 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have := Real.sqrt_le_sqrt hm3_le
    linarith
  have hdiff_ge : 3 / (2 * Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc (3 : ℝ) = (Real.sqrt (m : ℝ) + Real.sqrt ((m - 3 : ℕ) : ℝ)) *
            (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) := hdiff_mul.symm
      _ ≤ (2 * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right hsum_le ?_
          have := Real.sqrt_le_sqrt hm3_le
          linarith
      _ = (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) * (2 * Real.sqrt (m : ℝ)) := by ring
  have h1_le : 1 / Real.sqrt (m : ℝ) ≤ 2 * (3 / (2 * Real.sqrt (m : ℝ))) := by
    have : 2 * (3 / (2 * Real.sqrt (m : ℝ))) = 3 / Real.sqrt (m : ℝ) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hsq_pos.le
  linarith

noncomputable def stepUpper (n m : ℕ) : ℝ :=
  if L_param n ≤ m then
    (m * (m - 1) * (m - 2) : ℝ) / 8 * Real.exp (40 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)))
  else
    (m * (m - 1) * (m - 2) : ℝ)

noncomputable def prodUpper (n : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, m => stepUpper n m * prodUpper n k (m - 3)

noncomputable def stepLower (n m : ℕ) : ℝ :=
  (m * (m - 1) * (m - 2) : ℝ) / 8 * Real.exp (-80 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)))

noncomputable def prodLower (n : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, m => stepLower n m * prodLower n k (m - 3)

lemma n_add_two_lt_two_pow_L0 (n : ℕ) : n + 2 < 2 ^ L0 n := by
  unfold L0
  rw [add_comm 1 (Nat.log 2 (n + 2)), ← Nat.succ_eq_add_one]
  exact Nat.lt_pow_succ_log_self (by norm_num) (n + 2)

lemma real_desc3_nonneg (m : ℕ) : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  by_cases hm2 : 2 ≤ m
  · have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
    have h3 : (0 : ℝ) ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hm2)
    exact mul_nonneg (mul_nonneg h1 h2) h3
  · interval_cases m <;> norm_num

lemma desc3_mul_factorial (m : ℕ) (hm : 3 ≤ m) :
    m * (m - 1) * (m - 2) * (m - 3).factorial = m.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
      show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  ring

private lemma alg_upper_single (nf rf ch_nh ch_ta ch_ru f1 f2 e1 e2 p1 p2 l1 l2 : ℝ)
    (hrf : rf ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hid : ch_nh * rf * ch_ta * f1 * f2 = nf * (ch_ta * ch_ru)) :
    ch_nh * ch_ta * (f1 / p1 * l1 * e1) * (f2 / p2 * l2 * e2) =
      (nf / (rf * (p1 * p2))) * (ch_ta * ch_ru) * (l1 * l2) * (e1 * e2) := by
  field_simp
  calc ch_nh * ch_ta * f1 * l1 * e1 * f2 * l2 * e2 * rf
      = (ch_nh * rf * ch_ta * f1 * f2) * l1 * e1 * l2 * e2 := by ring
    _ = (nf * (ch_ta * ch_ru)) * l1 * e1 * l2 * e2 := by rw [hid]
    _ = ch_ta * l1 * e1 * l2 * e2 * nf * ch_ru := by ring

private lemma alg_lower_single (nf rf ch_nh ch_ta ch_ru f1 f2 e1 e2 p1 p2 : ℝ)
    (hrf : rf ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hid : ch_nh * rf * ch_ta * f1 * f2 = nf * (ch_ta * ch_ru)) :
    nf / (rf * (p1 * p2)) * (ch_ta * ch_ru) * (e1 * e2) =
      ch_nh * ch_ta * (f1 / p1 * e1) * (f2 / p2 * e2) := by
  field_simp
  calc nf * ch_ta * ch_ru * e1 * e2
      = (nf * (ch_ta * ch_ru)) * e1 * e2 := by ring
    _ = (ch_nh * rf * ch_ta * f1 * f2) * e1 * e2 := by rw [← hid]
    _ = rf * ch_ta * e1 * e2 * ch_nh * f1 * f2 := by ring

private lemma alg_cube_inv (a b c d e : ℝ) (he : e ≠ 0) :
    a * b ^ 3 * c ^ 3 * d ^ 3 = a * e * (d ^ 3 * (b * c) ^ 3 * e⁻¹) := by
  rw [mul_pow]; field_simp

private lemma alg_pow_cancel_mu (k1 k2 k3 k4 : ℕ) (b c e : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    (2 : ℝ) ^ k1 =
      (2 : ℝ) ^ (k1 + k2 + k3 + k4) * b * (c / ((2 : ℝ) ^ k2 * e)) /
        ((2 : ℝ) ^ k4 * b * c * (2 : ℝ) ^ k3 / e) := by
  simp only [pow_add]; field_simp

private lemma alg_pow_cancel_low (k1 k2 k3 k4 k5 : ℕ) (b c e : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (_he : e ≠ 0) :
    (2 : ℝ) ^ k5 * (2 : ℝ) ^ k1 =
      (1 / 8) * ((2 : ℝ) ^ (3 + k2 + k3 + k4 + k1) * b) * (c / (2 : ℝ) ^ k2) /
        ((2 : ℝ) ^ k4 * b * c * (2 : ℝ) ^ k3 / (2 : ℝ) ^ k5) := by
  simp only [pow_add]; field_simp; ring

private lemma alg_pow_cancel_up (k1 k2 k3 k4 : ℕ) (b c e : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (_he : e ≠ 0) :
    8 * (8 * (2 : ℝ) ^ k1 * b) * ((2 : ℝ) ^ k2 * c) / (b * c / ((2 : ℝ) ^ k3 * (2 : ℝ) ^ k4)) =
      (2 : ℝ) ^ (k4 + (6 + k1 + k2 + k3)) := by
  simp only [pow_add]; field_simp; ring

lemma stepUpper_nonneg (n m : ℕ) : 0 ≤ stepUpper n m := by
  unfold stepUpper
  split_ifs
  · have := real_desc3_nonneg m; positivity
  · exact real_desc3_nonneg m

lemma stepLower_nonneg (n m : ℕ) : 0 ≤ stepLower n m := by
  unfold stepLower
  have := real_desc3_nonneg m
  positivity

lemma prodUpper_nonneg (n k m : ℕ) : 0 ≤ prodUpper n k m := by
  induction k generalizing m with
  | zero => simp [prodUpper]
  | succ k ih => exact mul_nonneg (stepUpper_nonneg n m) (ih (m - 3))

lemma prodLower_nonneg (n k m : ℕ) : 0 ≤ prodLower n k m := by
  induction k generalizing m with
  | zero => simp [prodLower]
  | succ k ih => exact mul_nonneg (stepLower_nonneg n m) (ih (m - 3))

lemma triCount_le_distinct {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (U : Finset (Fin n)) (c : Bool) :
    (triSet S0 σ U c).card ≤ U.card * (U.card - 1) * (U.card - 2) := by
  have hsub : triSet S0 σ U c ⊆
      (U ×ˢ U ×ˢ U).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) := by
    intro t ht
    simp only [triSet, Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
  have hle := Finset.card_le_card hsub
  have hcard : ((U ×ˢ U ×ˢ U).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card =
      U.card * (U.card - 1) * (U.card - 2) := by
    have h1 : (U ×ˢ U ×ˢ U).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) =
        U.biUnion (fun a => (U.erase a).biUnion (fun b => ((U.erase a).erase b).image (fun d => (a, b, d)))) := by
      ext ⟨a, b, d⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hd⟩, hab, hbd, had⟩
        exact ⟨a, ha, b, ⟨hab.symm, hb⟩, d, ⟨hbd.symm, had.symm, hd⟩, rfl, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb'1, hb'2⟩, d', ⟨hd'1, hd'2, hd'3⟩, rfl, rfl, rfl⟩
        exact ⟨⟨ha', hb'2, hd'3⟩, hb'1.symm, hd'1.symm, hd'2.symm⟩
    rw [h1, Finset.card_biUnion]
    · have hinner : ∀ a ∈ U, ((U.erase a).biUnion (fun b => ((U.erase a).erase b).image (fun d => (a, b, d)))).card =
          (U.card - 1) * (U.card - 2) := by
        intro a ha
        rw [Finset.card_biUnion]
        · have hstep : ∀ b ∈ U.erase a,
              (((U.erase a).erase b).image (fun d => (a, b, d))).card = U.card - 2 := by
            intro b hb
            rw [Finset.card_image_of_injective _ (fun d1 d2 h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)]
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
            omega
          rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
        · intro b1 _ b2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ⟨x, y, z⟩ h1 h2
          simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, _, _, rfl, _⟩
          rcases h2 with ⟨_, _, _, h, _⟩
          exact hne h.symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      ring
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y, z⟩ h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl, _, _⟩
      rcases h2 with ⟨_, _, _, _, h, _, _⟩
      exact hne h.symm
  exact hle.trans hcard.le

lemma triCount_discrepancy_step {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (c : Bool)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ)))
    (hL : L_param n ≤ U.card) :
    stepLower n U.card ≤ ((triSet S0 σ U c).card : ℝ) ∧
    ((triSet S0 σ U c).card : ℝ) ≤ stepUpper n U.card := by
  have ht := h_tri U σ c hL (fun x _ y _ h => σ.injective h)
  rw [← card_triSet] at ht
  let m := U.card
  have hmL : L_param n ≤ m := hL
  have hm_ge : 6400 * 23 ≤ m := by
    have := L0_ge_23 hn
    rw [L_param_eq] at hmL
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hm2 : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hm_real : (147200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hmean_ge : (m : ℝ) ^ 3 / 9 ≤ (m * (m - 1) * (m - 2) : ℝ) / 8 := by
    have hge : 9 * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) ≥ 8 * (m : ℝ) ^ 3 := by
      nlinarith
    linarith
  have hmean_pos : (0 : ℝ) < (m * (m - 1) * (m - 2) : ℝ) / 8 := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have : n0 = 2 ^ 22 := rfl
    exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le_m : Real.log (n : ℝ) ≤ (m : ℝ) / 6400 := by
    have hl := real_log_le_L0 hn
    have hL_real : (6400 : ℝ) * (L0 n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by rw [L_param_eq] at hmL; exact hmL)
    linarith
  let delta : ℝ := 40 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ))
  have hdelta_nonneg : 0 ≤ delta := by positivity
  have hdelta_le_half : delta ≤ 1 / 2 := by
    have hdiv : Real.log (n : ℝ) / (m : ℝ) ≤ 1 / 6400 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    have hsq : Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) ≤ 1 / 80 := by
      calc Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) ≤ Real.sqrt (1 / 6400) := Real.sqrt_le_sqrt hdiv
        _ = 1 / 80 := by rw [show (1 / 6400 : ℝ) = (1 / 80) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [delta]
    linarith
  have herr_le : 4 * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) ≤
      delta * ((m * (m - 1) * (m - 2) : ℝ) / 8) := by
    have hsqrt_eq : Real.sqrt ((m : ℝ) * Real.log (n : ℝ)) =
        (m : ℝ) * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) := by
      have hsq : Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) = Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (m : ℝ) :=
        Real.sqrt_div hlog_nonneg _
      rw [hsq, Real.sqrt_mul hm_pos.le]
      have hsq_m : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
      calc Real.sqrt (m : ℝ) * Real.sqrt (Real.log (n : ℝ))
          = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (m : ℝ)) := by
            field_simp
        _ = (m : ℝ) * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (m : ℝ)) := by
            rw [Real.mul_self_sqrt hm_pos.le]
    rw [hsqrt_eq]
    have hsq_nonneg : 0 ≤ Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) := Real.sqrt_nonneg _
    calc 4 * (m : ℝ) ^ 2 * ((m : ℝ) * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)))
        = 36 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) * ((m : ℝ) ^ 3 / 9) := by ring
      _ ≤ 40 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) * ((m * (m - 1) * (m - 2) : ℝ) / 8) := by
          refine mul_le_mul (by linarith) hmean_ge (by positivity) (by positivity)
      _ = delta * ((m * (m - 1) * (m - 2) : ℝ) / 8) := rfl
  have hcast_mean : ((m * (m - 1) * (m - 2) : ℕ) : ℝ) / 8 = (m * (m - 1) * (m - 2) : ℝ) / 8 := by
    push_cast [hm1, hm2]; ring
  rw [abs_le] at ht
  constructor
  · unfold stepLower
    have hexp := exp_neg_two_mul_le delta hdelta_nonneg hdelta_le_half
    have hmul : (m * (m - 1) * (m - 2) : ℝ) / 8 * Real.exp (-2 * delta) ≤
        (m * (m - 1) * (m - 2) : ℝ) / 8 * (1 - delta) :=
      mul_le_mul_of_nonneg_left hexp hmean_pos.le
    have h2d : -2 * delta = -80 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) := by
      dsimp only [delta]; ring
    rw [h2d] at hmul
    linarith [ht.1]
  · unfold stepUpper
    rw [if_pos hL]
    have hexp : 1 + delta ≤ Real.exp delta := by linarith [Real.add_one_le_exp delta]
    have hmul : (m * (m - 1) * (m - 2) : ℝ) / 8 * (1 + delta) ≤
        (m * (m - 1) * (m - 2) : ℝ) / 8 * Real.exp delta :=
      mul_le_mul_of_nonneg_left hexp hmean_pos.le
    linarith [ht.2]

lemma validSeq_card_le_prodUpper {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) (c : Bool)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    ∀ (k : ℕ) (U : Finset (Fin n)), 3 * k ≤ U.card →
      ((validSeq S0 σ c k U).card : ℝ) ≤ prodUpper n k U.card := by
  intro k
  induction k with
  | zero =>
    intro U _
    simp [validSeq, prodUpper]
  | succ k ih =>
    intro U hk
    rw [card_validSeq_succ]
    have hstep : ∀ t ∈ triSet S0 σ U c,
        ((validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℝ) ≤
        prodUpper n k (U.card - 3) := by
      intro t ht
      simp only [triSet, Finset.mem_filter, Finset.mem_product] at ht
      have hcard3 : (((U.erase t.1).erase t.2.1).erase t.2.2).card = U.card - 3 := by
        have h1 : t.2.1 ∈ U.erase t.1 := Finset.mem_erase.mpr ⟨ht.2.1.symm, ht.1.2.1⟩
        have h2 : t.2.2 ∈ (U.erase t.1).erase t.2.1 :=
          Finset.mem_erase.mpr ⟨ht.2.2.1.symm, Finset.mem_erase.mpr ⟨ht.2.2.2.1.symm, ht.1.2.2⟩⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ht.1.1]
        omega
      have ih_t := ih (((U.erase t.1).erase t.2.1).erase t.2.2) (by omega)
      rwa [hcard3] at ih_t
    have hsum : ((∑ t ∈ triSet S0 σ U c,
        (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℕ) : ℝ) ≤
        ((triSet S0 σ U c).card : ℝ) * prodUpper n k (U.card - 3) := by
      push_cast
      calc ∑ t ∈ triSet S0 σ U c, ((validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℝ)
          ≤ ∑ _t ∈ triSet S0 σ U c, prodUpper n k (U.card - 3) := Finset.sum_le_sum hstep
        _ = ((triSet S0 σ U c).card : ℝ) * prodUpper n k (U.card - 3) := by simp [Finset.sum_const]
    have htri_le : ((triSet S0 σ U c).card : ℝ) ≤ stepUpper n U.card := by
      by_cases hL : L_param n ≤ U.card
      · exact (triCount_discrepancy_step hn S0 σ U c h_tri hL).2
      · unfold stepUpper
        rw [if_neg hL]
        have hnat := triCount_le_distinct S0 σ U c
        have hreal : ((triSet S0 σ U c).card : ℝ) ≤ ((U.card * (U.card - 1) * (U.card - 2) : ℕ) : ℝ) :=
          by exact_mod_cast hnat
        have h1 : (U.card : ℝ) - 1 = ((U.card - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
        have h2 : (U.card : ℝ) - 2 = ((U.card - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
        rwa [Nat.cast_mul, Nat.cast_mul, ← h1, ← h2] at hreal
    calc ((∑ t ∈ triSet S0 σ U c,
            (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℕ) : ℝ)
        ≤ ((triSet S0 σ U c).card : ℝ) * prodUpper n k (U.card - 3) := hsum
      _ ≤ stepUpper n U.card * prodUpper n k (U.card - 3) :=
          mul_le_mul_of_nonneg_right htri_le (prodUpper_nonneg n k (U.card - 3))
      _ = prodUpper n (k + 1) U.card := rfl

lemma prodLower_le_validSeq_card {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) (c : Bool)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    ∀ (k : ℕ) (U : Finset (Fin n)), (k = 0 ∨ L_param n ≤ U.card - 3 * k) →
      prodLower n k U.card ≤ ((validSeq S0 σ c k U).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro U _
    simp [validSeq, prodLower]
  | succ k ih =>
    intro U hk
    have hL_rem : L_param n ≤ U.card - 3 * (k + 1) := by rcases hk with h0 | hL <;> [omega; exact hL]
    have hL_U : L_param n ≤ U.card := by omega
    rw [card_validSeq_succ]
    have hstep : ∀ t ∈ triSet S0 σ U c,
        prodLower n k (U.card - 3) ≤
        ((validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℝ) := by
      intro t ht
      simp only [triSet, Finset.mem_filter, Finset.mem_product] at ht
      have hcard3 : (((U.erase t.1).erase t.2.1).erase t.2.2).card = U.card - 3 := by
        have h1 : t.2.1 ∈ U.erase t.1 := Finset.mem_erase.mpr ⟨ht.2.1.symm, ht.1.2.1⟩
        have h2 : t.2.2 ∈ (U.erase t.1).erase t.2.1 :=
          Finset.mem_erase.mpr ⟨ht.2.2.1.symm, Finset.mem_erase.mpr ⟨ht.2.2.2.1.symm, ht.1.2.2⟩⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ht.1.1]
        omega
      have ih_t := ih (((U.erase t.1).erase t.2.1).erase t.2.2) (by
        by_cases hk0 : k = 0
        · left; exact hk0
        · right; rw [hcard3]; omega)
      rwa [hcard3] at ih_t
    have hsum : ((triSet S0 σ U c).card : ℝ) * prodLower n k (U.card - 3) ≤
        ((∑ t ∈ triSet S0 σ U c,
          (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℕ) : ℝ) := by
      push_cast
      calc ((triSet S0 σ U c).card : ℝ) * prodLower n k (U.card - 3)
          = ∑ _t ∈ triSet S0 σ U c, prodLower n k (U.card - 3) := by simp [Finset.sum_const]
        _ ≤ ∑ t ∈ triSet S0 σ U c,
              ((validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℝ) :=
            Finset.sum_le_sum hstep
    have htri_ge : stepLower n U.card ≤ ((triSet S0 σ U c).card : ℝ) :=
      (triCount_discrepancy_step hn S0 σ U c h_tri hL_U).1
    calc prodLower n (k + 1) U.card
        = stepLower n U.card * prodLower n k (U.card - 3) := rfl
      _ ≤ ((triSet S0 σ U c).card : ℝ) * prodLower n k (U.card - 3) :=
          mul_le_mul_of_nonneg_right htri_ge (prodLower_nonneg n k (U.card - 3))
      _ ≤ ((∑ t ∈ triSet S0 σ U c,
            (validSeq S0 σ c k (((U.erase t.1).erase t.2.1).erase t.2.2)).card : ℕ) : ℝ) := hsum

lemma prodUpper_le {n : ℕ} (hn : n0 ≤ n) : ∀ k m : ℕ, 3 * k ≤ m →
    prodUpper n k m * (((m - 3 * k).factorial : ℕ) : ℝ) * (8 : ℝ) ^ k ≤
      (m.factorial : ℝ) * (8 : ℝ) ^ (min (m - 3 * k + 3 * k) (L_param n) - (m - 3 * k)) *
        Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 * k : ℕ) : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp [prodUpper]
  | succ k ih =>
    intro m hk
    have hm3 : 3 ≤ m := by omega
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have : n0 = 2 ^ 22 := rfl; exact_mod_cast (by omega : 1 ≤ n))
    have hstep_fac : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (((m - 3 : ℕ).factorial : ℕ) : ℝ) =
        (m.factorial : ℝ) := by
      have hm1 : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have hm2 : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hm1, hm2]
      exact_mod_cast desc3_mul_factorial m hm3
    have ih' := ih (m - 3) (by omega)
    have hm3k_eq : m - 3 - 3 * k = m - 3 * (k + 1) := by omega
    rw [hm3k_eq] at ih'
    have hsqrt_le : Real.sqrt (m - 3 * (k + 1) : ℕ) ≤ Real.sqrt (m - 3 : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - 3 * (k + 1) ≤ m - 3))
    have hsqrt_le_m : Real.sqrt (m - 3 : ℕ) ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - 3 ≤ m))
    by_cases hL : L_param n ≤ m
    · have hinv := sum_inv_sqrt_step_le m hm3
      have hexp_step : 40 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) ≤
          80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) := by
        have hsq : Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) = Real.sqrt (Real.log (n : ℝ)) * (1 / Real.sqrt (m : ℝ)) := by
          rw [Real.sqrt_div hlog_nonneg, div_eq_mul_one_div]
        rw [hsq]
        have := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 40 * Real.sqrt (Real.log (n : ℝ)))
        linarith
      have hmin_le : min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1)) ≤
          min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1)) := by omega
      have hpow_le : (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1))) ≤
          (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1))) :=
        pow_le_pow_right₀ (by norm_num) hmin_le
      calc prodUpper n (k + 1) m * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (k + 1)
          = (stepUpper n m * 8) * (prodUpper n k (m - 3) * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ k) := by
            rw [prodUpper, pow_succ]; ring
        _ ≤ (stepUpper n m * 8) * ((↑(m - 3).factorial : ℝ) *
              (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1))) *
              Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))) :=
            mul_le_mul_of_nonneg_left ih' (by have := stepUpper_nonneg n m; positivity)
        _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ↑(m - 3).factorial) *
              (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1))) *
              (Real.exp (40 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ))) *
                Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))) := by
            unfold stepUpper; rw [if_pos hL]; ring
        _ ≤ (m.factorial : ℝ) * (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1))) *
              Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt (m - 3 * (k + 1) : ℕ))) := by
            rw [hstep_fac, ← Real.exp_add]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    · have hmin_step : min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1)) + 1 ≤
          min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1)) := by omega
      have hpow_le : (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1)) + 1) ≤
          (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1))) :=
        pow_le_pow_right₀ (by norm_num) hmin_step
      calc prodUpper n (k + 1) m * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (k + 1)
          = (stepUpper n m * 8) * (prodUpper n k (m - 3) * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ k) := by
            rw [prodUpper, pow_succ]; ring
        _ ≤ (stepUpper n m * 8) * ((↑(m - 3).factorial : ℝ) *
              (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1))) *
              Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))) :=
            mul_le_mul_of_nonneg_left ih' (by have := stepUpper_nonneg n m; positivity)
        _ = ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ↑(m - 3).factorial) *
              (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * k) (L_param n) - (m - 3 * (k + 1)) + 1) *
              Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ))) := by
            unfold stepUpper; rw [if_neg hL, pow_succ]; ring
        _ ≤ (m.factorial : ℝ) * (8 : ℝ) ^ (min (m - 3 * (k + 1) + 3 * (k + 1)) (L_param n) - (m - 3 * (k + 1))) *
              Real.exp (80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt (m - 3 * (k + 1) : ℕ))) := by
            rw [hstep_fac]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
              (Real.exp_pos _).le (by positivity)

lemma prodLower_ge {n : ℕ} (hn : n0 ≤ n) : ∀ k m : ℕ, 3 * k ≤ m →
    (m.factorial : ℝ) * Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 * k : ℕ) : ℝ))) ≤
      prodLower n k m * (((m - 3 * k).factorial : ℕ) : ℝ) * (8 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp [prodLower]
  | succ k ih =>
    intro m hk
    have hm3 : 3 ≤ m := by omega
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have : n0 = 2 ^ 22 := rfl; exact_mod_cast (by omega : 1 ≤ n))
    have hstep_fac : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (((m - 3 : ℕ).factorial : ℕ) : ℝ) =
        (m.factorial : ℝ) := by
      have hm1 : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      have hm2 : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hm1, hm2]
      exact_mod_cast desc3_mul_factorial m hm3
    have ih' := ih (m - 3) (by omega)
    have hm3k_eq : m - 3 - 3 * k = m - 3 * (k + 1) := by omega
    rw [hm3k_eq] at ih'
    have hinv := sum_inv_sqrt_step_le m hm3
    have hexp_step : -160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 3 : ℕ) : ℝ)) ≤
        -80 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) := by
      have hsq : Real.sqrt (Real.log (n : ℝ) / (m : ℝ)) = Real.sqrt (Real.log (n : ℝ)) * (1 / Real.sqrt (m : ℝ)) := by
        rw [Real.sqrt_div hlog_nonneg, div_eq_mul_one_div]
      rw [hsq]
      have := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 80 * Real.sqrt (Real.log (n : ℝ)))
      linarith
    calc (m.factorial : ℝ) *
          Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m : ℝ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))
        ≤ ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ↑(m - 3).factorial) *
            (Real.exp (-80 * Real.sqrt (Real.log (n : ℝ) / (m : ℝ))) *
              Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))) := by
          rw [hstep_fac, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (stepLower n m * 8) * ((↑(m - 3).factorial : ℝ) *
            Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (m - 3 : ℕ) - Real.sqrt (m - 3 * (k + 1) : ℕ)))) := by
          unfold stepLower; ring
      _ ≤ (stepLower n m * 8) * (prodLower n k (m - 3) * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih' (by have := stepLower_nonneg n m; positivity)
      _ = prodLower n (k + 1) m * (((m - 3 * (k + 1)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (k + 1) := by
          rw [prodLower, pow_succ]; ring

lemma nat_choose_fac_id (t r h a : ℕ) (h1 : 3 * a ≤ h) (h2 : h - 3 * a ≤ r) (ha : a ≤ t) :
    (3 * t + r).choose h * r.factorial * t.choose a *
      (h.factorial / (h - 3 * a).factorial) * ((3 * t + r - h).factorial / (r - (h - 3 * a)).factorial) =
    (3 * t + r).factorial * t.choose a * r.choose (h - 3 * a) := by
  let u := h - 3 * a
  let v := r - u
  have hu : u ≤ h := by omega
  have hv : v ≤ 3 * t + r - h := by omega
  have huv : u + v = r := by omega
  have hh : h ≤ 3 * t + r := by omega
  have hdiv1 : (h - 3 * a).factorial * (h.factorial / (h - 3 * a).factorial) = h.factorial :=
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hu)
  have hdiv2 : (r - (h - 3 * a)).factorial * ((3 * t + r - h).factorial / (r - (h - 3 * a)).factorial) =
      (3 * t + r - h).factorial :=
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hv)
  have hch1 : (3 * t + r).choose h * h.factorial * (3 * t + r - h).factorial = (3 * t + r).factorial :=
    Nat.choose_mul_factorial_mul_factorial hh
  have hch2 : r.choose u * u.factorial * v.factorial = r.factorial := by
    simpa [u, v] using Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ r)
  have hpos : 0 < u.factorial * v.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (3 * t + r).choose h * r.factorial * t.choose a *
        (h.factorial / u.factorial) * ((3 * t + r - h).factorial / v.factorial) * (u.factorial * v.factorial)
      = (3 * t + r).choose h * (u.factorial * (h.factorial / u.factorial)) *
          (v.factorial * ((3 * t + r - h).factorial / v.factorial)) * r.factorial * t.choose a := by ring
    _ = ((3 * t + r).choose h * h.factorial * (3 * t + r - h).factorial) * r.factorial * t.choose a := by
          rw [hdiv1, hdiv2]
    _ = (3 * t + r).factorial * (r.choose u * u.factorial * v.factorial) * t.choose a := by
          rw [hch1, hch2]
    _ = (3 * t + r).factorial * t.choose a * r.choose (h - 3 * a) * (u.factorial * v.factorial) := by
          dsimp only [u, v]; ring

lemma validSeq_eq_zero_of_lt {n : ℕ} (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : Bool) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card < 3 * k → (validSeq S0 σ c k U).card = 0 := by
  intro k U hk
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rw [mem_validSeq_iff] at hl
  rcases hl with ⟨hlen, hmem, hdisj⟩
  let S : Finset (Fin n) := (Finset.range k).biUnion fun j =>
    if hj : j < l.length then ({l[j].1, l[j].2.1, l[j].2.2} : Finset (Fin n)) else ∅
  have hsub : S ⊆ U := by
    intro v hv
    simp only [S, Finset.mem_biUnion, Finset.mem_range] at hv
    rcases hv with ⟨j, hj, hv⟩
    have hj' : j < l.length := by omega
    rw [dif_pos hj'] at hv
    have hm := hmem l[j] (List.getElem_mem hj')
    simp only [triSet, Finset.mem_filter, Finset.mem_product] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> [exact hm.1.1; exact hm.1.2.1; exact hm.1.2.2]
  have hcardS : S.card = 3 * k := by
    rw [Finset.card_biUnion]
    · have h3 : ∀ j ∈ Finset.range k,
          (if hj : j < l.length then ({l[j].1, l[j].2.1, l[j].2.2} : Finset (Fin n)) else ∅).card = 3 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hj' : j < l.length := by omega
        rw [dif_pos hj']
        have hm := hmem l[j] (List.getElem_mem hj')
        simp only [triSet, Finset.mem_filter] at hm
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hm.2.2.1]
        · simp [hm.2.1, hm.2.2.2.1]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    · intro j1 hj1 j2 hj2 hne
      simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      have hj1' : j1 < l.length := by omega
      have hj2' : j2 < l.length := by omega
      dsimp only [Function.onFun]
      rw [dif_pos hj1', dif_pos hj2']
      exact hdisj j1 j2 hj1' hj2' hne
  have hle := Finset.card_le_card hsub
  omega

noncomputable def D0_val (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (((r_param n).factorial : ℝ) * (8 : ℝ) ^ (t_param n))

noncomputable def U_fac (n : ℕ) : ℝ :=
  ((t_param n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (18 * L_param n + 2 * r_param n) *
    Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))

noncomputable def L_fac (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (r_param n) * ((t_param n + 1 : ℕ) : ℝ) ^ (r_param n + 4)) *
    Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))

lemma U_fac_le {n : ℕ} (hn : n0 ≤ n) : U_fac n ≤ (2 : ℝ) ^ (8000 * S_param n) := by
  unfold U_fac
  have hL := L_param_le_S_param hn
  have hr := (r_param_bounds hn).2.1
  have ht1 : (t_param n + 1 : ℕ) ≤ n + 1 := by have := t_param_le_n (n := n); omega
  have hpow2 : ((t_param n + 1 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * L0 n) := by
    have hlt : n + 1 < 2 ^ L0 n := by
      have := n_add_two_lt_two_pow_L0 n; omega
    have h1 : ((t_param n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L0 n := by exact_mod_cast (by omega : t_param n + 1 ≤ 2 ^ L0 n)
    calc ((t_param n + 1 : ℕ) : ℝ) ^ 3 ≤ ((2 : ℝ) ^ L0 n) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      _ = (2 : ℝ) ^ (3 * L0 n) := by rw [← pow_mul]; ring_nf
  have hsqrt := real_sqrt_n_log_le_S_param hn
  have hexp : Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (2 : ℝ) ^ (960 * S_param n) := by
    calc Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ≤ Real.exp ((480 : ℕ) * (S_param n : ℝ)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ (2 : ℝ) ^ (2 * 480 * S_param n) := real_exp_C_mul_le_two_pow 480 (S_param n)
      _ = (2 : ℝ) ^ (960 * S_param n) := by norm_num
  have hL0_le : L0 n ≤ S_param n := by
    have := L0_sq_le_S_param hn
    have := L0_ge_23 hn
    nlinarith
  have hexp_sum : 3 * L0 n + (18 * L_param n + 2 * r_param n) + 960 * S_param n ≤ 8000 * S_param n := by
    have hS_pos : 1 ≤ S_param n := by unfold S_param; omega
    omega
  calc ((t_param n + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (18 * L_param n + 2 * r_param n) *
        Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      ≤ (2 : ℝ) ^ (3 * L0 n) * (2 : ℝ) ^ (18 * L_param n + 2 * r_param n) * (2 : ℝ) ^ (960 * S_param n) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpow2 (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    _ = (2 : ℝ) ^ (3 * L0 n + (18 * L_param n + 2 * r_param n) + 960 * S_param n) := by
        rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℝ) ^ (8000 * S_param n) := pow_le_pow_right₀ (by norm_num) hexp_sum

lemma L_fac_le {n : ℕ} (hn : n0 ≤ n) : L_fac n ≤ (2 : ℝ) ^ (28000 * S_param n) := by
  unfold L_fac
  have hL := L_param_le_S_param hn
  have hr := (r_param_bounds hn).2.1
  have ht1 : (t_param n + 1 : ℕ) ≤ n + 1 := by have := t_param_le_n (n := n); omega
  have hL0_sq := L0_sq_le_S_param hn
  have hL0_23 := L0_ge_23 hn
  have hpow2 : ((t_param n + 1 : ℕ) : ℝ) ^ (r_param n + 4) ≤ (2 : ℝ) ^ (L0 n * (r_param n + 4)) := by
    have hlt : n + 1 < 2 ^ L0 n := by
      have := n_add_two_lt_two_pow_L0 n; omega
    have h1 : ((t_param n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L0 n := by exact_mod_cast (by omega : t_param n + 1 ≤ 2 ^ L0 n)
    calc ((t_param n + 1 : ℕ) : ℝ) ^ (r_param n + 4)
        ≤ ((2 : ℝ) ^ L0 n) ^ (r_param n + 4) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = (2 : ℝ) ^ (L0 n * (r_param n + 4)) := by rw [← pow_mul]
  have hsqrt := real_sqrt_n_log_le_S_param hn
  have hexp : Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (2 : ℝ) ^ (1920 * S_param n) := by
    calc Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        ≤ Real.exp ((960 : ℕ) * (S_param n : ℝ)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ (2 : ℝ) ^ (2 * 960 * S_param n) := real_exp_C_mul_le_two_pow 960 (S_param n)
      _ = (2 : ℝ) ^ (1920 * S_param n) := by norm_num
  have hLr : L0 n * (r_param n + 4) ≤ 13000 * S_param n := by
    rw [L_param_eq] at hr
    have h1 : L0 n * (r_param n + 4) ≤ L0 n * (12800 * L0 n + 26) := Nat.mul_le_mul_left _ (by omega)
    have h2 : L0 n * (12800 * L0 n + 26) ≤ 13000 * (L0 n) ^ 2 := by nlinarith
    have h3 : 13000 * (L0 n) ^ 2 ≤ 13000 * S_param n := Nat.mul_le_mul_left _ hL0_sq
    omega
  have hS_pos : 1 ≤ S_param n := by unfold S_param; omega
  have hexp_sum : r_param n + L0 n * (r_param n + 4) + 1920 * S_param n ≤ 28000 * S_param n := by
    omega
  calc ((2 : ℝ) ^ (r_param n) * ((t_param n + 1 : ℕ) : ℝ) ^ (r_param n + 4)) *
        Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      ≤ ((2 : ℝ) ^ (r_param n) * (2 : ℝ) ^ (L0 n * (r_param n + 4))) * (2 : ℝ) ^ (1920 * S_param n) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    _ = (2 : ℝ) ^ (r_param n + L0 n * (r_param n + 4) + 1920 * S_param n) := by
        rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℝ) ^ (28000 * S_param n) := pow_le_pow_right₀ (by norm_num) hexp_sum

private lemma deg_cube_upper_term {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (σ : Equiv.Perm (Fin n))
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ)))
    (a : ℕ) (_ha : a < t_param n + 1) :
    (((t_param n).choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
      (validSeq S0 σ true (t_param n - a) (H0 S0 σ)).card : ℕ) : ℝ) *
      (n.choose (hitsMask S0 σ) : ℝ) ≤
    D0_val n * ((t_param n).choose a * (r_param n).choose (hitsMask S0 σ - 3 * a) : ℕ) *
      (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  let t := t_param n
  let r := r_param n
  let h := hitsMask S0 σ
  have htr : 3 * t + r = n := by
    have := (r_param_bounds hn).2.2
    unfold r t r_param; omega
  have h_le_n : h ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
    simpa [hitsMask, h] using this
  by_cases h1 : 3 * a ≤ h
  · by_cases h2 : 3 * (t - a) ≤ n - h
    · have hH1 : (H1 S0 σ).card = h := rfl
      have hH0 : (H0 S0 σ).card = n - h := card_H0 S0 σ
      have hv1 := validSeq_card_le_prodUpper hn S0 σ false h_tri a (H1 S0 σ) (by rw [hH1]; exact h1)
      have hv0 := validSeq_card_le_prodUpper hn S0 σ true h_tri (t - a) (H0 S0 σ) (by rw [hH0]; exact h2)
      have hp1 := prodUpper_le hn a h h1
      have hp0 := prodUpper_le hn (t - a) (n - h) h2
      rw [hH1] at hv1
      rw [hH0] at hv0
      have hmin1 : min (h - 3 * a + 3 * a) (L_param n) - (h - 3 * a) ≤ L_param n := by omega
      have hmin0 : min (n - h - 3 * (t - a) + 3 * (t - a)) (L_param n) - (n - h - 3 * (t - a)) ≤ L_param n := by omega
      have hsqrt1 : Real.sqrt (h : ℝ) - Real.sqrt ((h - 3 * a : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        (sub_le_self _ (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt (by exact_mod_cast h_le_n))
      have hsqrt0 : Real.sqrt ((n - h : ℕ) : ℝ) - Real.sqrt ((n - h - 3 * (t - a) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        (sub_le_self _ (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n h))
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have : n0 = 2 ^ 22 := rfl; exact_mod_cast (by omega : 1 ≤ n))
      have hv1_fac : ((validSeq S0 σ false a (H1 S0 σ)).card : ℝ) * (((h - 3 * a).factorial : ℕ) : ℝ) * (8 : ℝ) ^ a ≤
          (h.factorial : ℝ) * (8 : ℝ) ^ L_param n * Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv1 (Nat.cast_nonneg ((h - 3 * a).factorial))) (by positivity : 0 ≤ (8 : ℝ) ^ a)
        refine hmul.trans (hp1.trans ?_)
        have hexp_s : 80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 3 * a : ℕ) : ℝ)) ≤
            80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (Real.sqrt (n : ℝ)), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hsqrt1 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmin1) (Nat.cast_nonneg _))
          (Real.exp_le_exp.mpr hexp_s) (Real.exp_pos _).le (by positivity)
      have hv0_fac : ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (t - a) ≤
          ((n - h).factorial : ℝ) * (8 : ℝ) ^ L_param n * Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv0 (Nat.cast_nonneg ((n - h - 3 * (t - a)).factorial))) (by positivity : 0 ≤ (8 : ℝ) ^ (t - a))
        refine hmul.trans (hp0.trans ?_)
        have hexp_s : 80 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt ((n - h : ℕ) : ℝ) - Real.sqrt ((n - h - 3 * (t - a) : ℕ) : ℝ)) ≤
            80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (Real.sqrt (n : ℝ)), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hsqrt0 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmin0) (Nat.cast_nonneg _))
          (Real.exp_le_exp.mpr hexp_s) (Real.exp_pos _).le (by positivity)
      have hdiv1 : ((validSeq S0 σ false a (H1 S0 σ)).card : ℝ) ≤
          ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a * (8 : ℝ) ^ L_param n *
            Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        have hdvd := Nat.factorial_dvd_factorial (by omega : h - 3 * a ≤ h)
        have hcast : ((h.factorial : ℕ) : ℝ) = ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) * (((h - 3 * a).factorial : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        rw [hcast] at hv1_fac
        have hpos1 : 0 < (((h - 3 * a).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (8 : ℝ) ^ a)]
        refine le_of_mul_le_mul_right ?_ hpos1
        calc ((validSeq S0 σ false a (H1 S0 σ)).card : ℝ) * (8 : ℝ) ^ a * (((h - 3 * a).factorial : ℕ) : ℝ)
            = ((validSeq S0 σ false a (H1 S0 σ)).card : ℝ) * (((h - 3 * a).factorial : ℕ) : ℝ) * (8 : ℝ) ^ a := by ring
          _ ≤ ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) * (((h - 3 * a).factorial : ℕ) : ℝ) *
                (8 : ℝ) ^ L_param n * Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := hv1_fac
          _ = ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) * (8 : ℝ) ^ L_param n *
                Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * (((h - 3 * a).factorial : ℕ) : ℝ) := by ring
      have hdiv0 : ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) ≤
          (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) / (8 : ℝ) ^ (t - a) * (8 : ℝ) ^ L_param n *
            Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        have hdvd := Nat.factorial_dvd_factorial (by omega : n - h - 3 * (t - a) ≤ n - h)
        have hcast : (((n - h).factorial : ℕ) : ℝ) =
            (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        rw [hcast] at hv0_fac
        have hpos0 : 0 < (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (8 : ℝ) ^ (t - a))]
        refine le_of_mul_le_mul_right ?_ hpos0
        calc ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) * (8 : ℝ) ^ (t - a) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ)
            = ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (t - a) := by ring
          _ ≤ (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) *
                (8 : ℝ) ^ L_param n * Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := hv0_fac
          _ = (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ L_param n *
                Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * (((n - h - 3 * (t - a)).factorial : ℕ) : ℝ) := by ring
      have h8t : (8 : ℝ) ^ a * (8 : ℝ) ^ (t - a) = (8 : ℝ) ^ t := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ t)]
      have hid := nat_choose_fac_id t r h a h1 (by omega) (by omega)
      rw [htr] at hid
      have hidR : (n.choose h : ℝ) * (r.factorial : ℝ) * (t.choose a : ℝ) *
          ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) *
          (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) =
          (n.factorial : ℝ) * ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) := by
        have hsub_eq : n - h - 3 * (t - a) = r - (h - 3 * a) := by omega
        rw [hsub_eq]
        have hid' : ((n.choose h * r.factorial * t.choose a *
            (h.factorial / (h - 3 * a).factorial) * ((n - h).factorial / (r - (h - 3 * a)).factorial) : ℕ) : ℝ) =
            ((n.factorial * t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) := by
          exact_mod_cast hid
        push_cast at hid'
        rw [mul_assoc (n.factorial : ℝ), ← Nat.cast_mul (t.choose a)] at hid'
        exact hid'
      have h8L : (8 : ℝ) ^ L_param n * (8 : ℝ) ^ L_param n = (2 : ℝ) ^ (2 * L_param n * 3) := by
        rw [← pow_add, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul,
          show 3 * (L_param n + L_param n) = 2 * L_param n * 3 by omega]
      have hexp2 : Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) *
          Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
        rw [← Real.exp_add]; ring_nf
      calc ((t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
              (validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ)
          = (n.choose h : ℝ) * (t.choose a : ℝ) * ((validSeq S0 σ false a (H1 S0 σ)).card : ℝ) *
              ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) := by push_cast; ring
        _ ≤ (n.choose h : ℝ) * (t.choose a : ℝ) *
              (((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a * (8 : ℝ) ^ L_param n *
                Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) *
              ((((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) / (8 : ℝ) ^ (t - a) * (8 : ℝ) ^ L_param n *
                Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) := by
            have hnn1 : 0 ≤ (n.choose h : ℝ) * (t.choose a : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hnn2 : 0 ≤ ((validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℝ) := Nat.cast_nonneg _
            have hnn3 : 0 ≤ (((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a * (8 : ℝ) ^ L_param n *
                Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) :=
              mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 hnn1) hdiv0 hnn2 (mul_nonneg hnn1 hnn3)
        _ = (D0_val n) * ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) *
              (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
            unfold D0_val
            dsimp only [r, t]
            rw [← h8t, ← h8L, ← hexp2, Nat.cast_mul]
            have hidR' : (n.choose h : ℝ) * (r.factorial : ℝ) * (t.choose a : ℝ) *
                ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ) *
                (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ) =
                (n.factorial : ℝ) * ((t.choose a : ℝ) * (r.choose (h - 3 * a) : ℝ)) := by
              simpa only [Nat.cast_mul] using hidR
            exact alg_upper_single (n.factorial : ℝ) (r.factorial : ℝ) (n.choose h : ℝ) (t.choose a : ℝ)
              (r.choose (h - 3 * a) : ℝ) ((h.factorial / (h - 3 * a).factorial : ℕ) : ℝ)
              (((n - h).factorial / (n - h - 3 * (t - a)).factorial : ℕ) : ℝ)
              (Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
              (Real.exp (80 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
              ((8 : ℝ) ^ a) ((8 : ℝ) ^ (t - a)) ((8 : ℝ) ^ L_param n) ((8 : ℝ) ^ L_param n)
              (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
              (pow_ne_zero a (by norm_num)) (pow_ne_zero (t - a) (by norm_num)) hidR'
    · have hv0 := validSeq_eq_zero_of_lt S0 σ true (t - a) (H0 S0 σ) (by rw [card_H0]; exact Nat.lt_of_not_ge h2)
      rw [hv0, mul_zero, Nat.cast_zero, zero_mul]
      unfold D0_val; positivity
  · have hv1 := validSeq_eq_zero_of_lt S0 σ false a (H1 S0 σ) (by rw [card_H1]; exact Nat.lt_of_not_ge h1)
    rw [hv1, mul_zero, zero_mul, Nat.cast_zero, zero_mul]
    unfold D0_val; positivity

lemma deg_cube_upper {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    (deg S0 (t_param n) σ : ℝ) ^ 3 * (n.choose (hitsMask S0 σ) : ℝ) ^ 2 ≤
      U_fac n * (D0_val n) ^ 3 := by
  let t := t_param n
  let r := r_param n
  let h := hitsMask S0 σ
  have htr : 3 * t + r = n := by
    have := (r_param_bounds hn).2.2
    unfold r t r_param; omega
  have h_le_n : h ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
    simpa [hitsMask, h] using this
  have hterm : ∀ a ∈ Finset.range (t + 1),
      ((t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
        (validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ) ≤
      D0_val n * (t.choose a * r.choose (h - 3 * a) : ℕ) *
        (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
    fun a ha => deg_cube_upper_term hn S0 σ h_tri a (Finset.mem_range.mp ha)
  have hsum_prod : (deg S0 t σ : ℝ) * (n.choose h : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) * (D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) *
      ((Finset.range (t + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
        (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0)) := by
    rw [deg_eq_sum_validSeq, Nat.cast_sum, Finset.sum_mul]
    let M : ℝ := (Finset.range (t + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
      (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0)
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
      have hle := Finset.le_sup' (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0) h0
      refine le_trans ?_ hle
      split_ifs <;> positivity
    have hterm' : ∀ a ∈ Finset.range (t + 1),
        ((t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
          (validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ) ≤
        D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * M := by
      intro a ha
      have ha' := Finset.mem_range.mp ha
      by_cases hc : 3 * a ≤ h ∧ h - 3 * a ≤ r
      · have hle_sup := Finset.le_sup' (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0) ha
        rw [if_pos hc] at hle_sup
        refine (hterm a ha).trans ?_
        have hpos_d : 0 ≤ D0_val n := by unfold D0_val; positivity
        calc D0_val n * (↑(t.choose a * r.choose (h - 3 * a)) : ℝ) * (2 : ℝ) ^ (2 * L_param n * 3) *
              Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
            = D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) *
                (↑(t.choose a * r.choose (h - 3 * a)) : ℝ) := by ring
          _ ≤ D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * M :=
              mul_le_mul_of_nonneg_left hle_sup (by positivity)
      · have hzero : (t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
            (validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℕ) = 0 := by
          by_cases h1 : 3 * a ≤ h
          · have h2 : n - h < 3 * (t - a) := by omega
            rw [validSeq_eq_zero_of_lt S0 σ true (t - a) (H0 S0 σ) (by rw [card_H0]; exact h2)]
            ring
          · rw [validSeq_eq_zero_of_lt S0 σ false a (H1 S0 σ) (by rw [card_H1]; exact Nat.lt_of_not_ge h1)]
            ring
        rw [hzero, Nat.cast_zero, zero_mul]
        have : 0 ≤ D0_val n := by unfold D0_val; positivity
        positivity
    calc ∑ a ∈ Finset.range (t + 1),
            ((t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
              (validSeq S0 σ true (t - a) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ)
        ≤ ∑ _a ∈ Finset.range (t + 1),
            D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * M :=
          Finset.sum_le_sum hterm'
      _ = ((t + 1 : ℕ) : ℝ) * (D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) * Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  let M : ℝ := (Finset.range (t + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
    (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0)
  have hM_cube : M ^ 3 ≤ (n.choose h : ℝ) * (2 : ℝ) ^ (2 * r) := by
    obtain ⟨a_max, _, ha_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
      (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0)
    change M = _ at ha_eq
    rw [ha_eq]
    split_ifs with hc
    · have hch := choose_cube_mul_le t r h a_max hc.1 hc.2
      rw [htr] at hch
      have hchR : (t.choose a_max : ℝ) ^ 3 * (r.choose (h - 3 * a_max) : ℝ) ≤ (n.choose h : ℝ) := by
        exact_mod_cast hch
      have hr2 : (r.choose (h - 3 * a_max) : ℝ) ≤ (2 : ℝ) ^ r := by
        have := Nat.choose_le_two_pow r (h - 3 * a_max)
        exact_mod_cast this
      calc ((t.choose a_max * r.choose (h - 3 * a_max) : ℕ) : ℝ) ^ 3
          = ((t.choose a_max : ℝ) ^ 3 * (r.choose (h - 3 * a_max) : ℝ)) * (r.choose (h - 3 * a_max) : ℝ) ^ 2 := by
            push_cast; ring
        _ ≤ (n.choose h : ℝ) * ((2 : ℝ) ^ r) ^ 2 := by
            refine mul_le_mul hchR (pow_le_pow_left₀ (Nat.cast_nonneg _) hr2 2) (by positivity) (Nat.cast_nonneg _)
        _ = (n.choose h : ℝ) * (2 : ℝ) ^ (2 * r) := by rw [← pow_mul]; ring_nf
    · simp
  have hchoose_pos : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h_le_n)
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (deg S0 t σ : ℝ) * (n.choose h : ℝ)) hsum_prod 3
  have hrhs : (((t + 1 : ℕ) : ℝ) * (D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) *
      Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * M) ^ 3 ≤
      (n.choose h : ℝ) * U_fac n * (D0_val n) ^ 3 := by
    have hexp3 : (Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ^ 3 =
        Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hpow3 : ((2 : ℝ) ^ (2 * L_param n * 3)) ^ 3 = (2 : ℝ) ^ (18 * L_param n) := by
      rw [← pow_mul]; congr 1; ring
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
      have hle := Finset.le_sup' (fun a => if 3 * a ≤ h ∧ h - 3 * a ≤ r then ((t.choose a * r.choose (h - 3 * a) : ℕ) : ℝ) else 0) h0
      refine le_trans ?_ hle
      split_ifs <;> positivity
    calc (((t + 1 : ℕ) : ℝ) * (D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) *
            Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * M) ^ 3
        = ((t + 1 : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * ((2 : ℝ) ^ (2 * L_param n * 3)) ^ 3 *
            (Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ^ 3 * M ^ 3 := by ring
      _ ≤ ((t + 1 : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * ((2 : ℝ) ^ (2 * L_param n * 3)) ^ 3 *
            Real.exp (480 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * ((n.choose h : ℝ) * (2 : ℝ) ^ (2 * r)) := by
          rw [hexp3]
          refine mul_le_mul_of_nonneg_left hM_cube (by unfold D0_val; positivity)
      _ = (n.choose h : ℝ) * U_fac n * (D0_val n) ^ 3 := by
          rw [hpow3]
          unfold U_fac
          rw [pow_add]
          dsimp only [r, t]
          ring
  have hcomb : (deg S0 t σ : ℝ) ^ 3 * (n.choose h : ℝ) ^ 3 ≤ (n.choose h : ℝ) * U_fac n * (D0_val n) ^ 3 := by
    calc (deg S0 t σ : ℝ) ^ 3 * (n.choose h : ℝ) ^ 3
        = ((deg S0 t σ : ℝ) * (n.choose h : ℝ)) ^ 3 := by ring
      _ ≤ (((t + 1 : ℕ) : ℝ) * (D0_val n * (2 : ℝ) ^ (2 * L_param n * 3) *
            Real.exp (160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * M) ^ 3 := hcube
      _ ≤ (n.choose h : ℝ) * U_fac n * (D0_val n) ^ 3 := hrhs
  exact le_of_mul_le_mul_left (by nlinarith : (n.choose h : ℝ) * ((deg S0 t σ : ℝ) ^ 3 * (n.choose h : ℝ) ^ 2) ≤ (n.choose h : ℝ) * (U_fac n * (D0_val n) ^ 3)) hchoose_pos

end DegBounds

lemma deg_cube_lower {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    (D0_val n) ^ 3 ≤ L_fac n * (deg S0 (t_param n) σ : ℝ) ^ 3 * (n.choose (hitsMask S0 σ) : ℝ) ^ 2 := by
  let t := t_param n
  let r := r_param n
  let h := hitsMask S0 σ
  have hr_bds := r_param_bounds hn
  have htr : 3 * t + r = n := by unfold r t r_param; omega
  have h_le_n : h ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
    simpa [hitsMask, h] using this
  let u0 : ℕ := r / 2
  let a_star : ℕ := if h < u0 then 0 else if h ≥ u0 + 3 * t then t else (h - u0) / 3
  have ha_le_t : a_star ≤ t := by
    dsimp only [a_star]; split_ifs with h1 h2 <;> omega
  have h3a_le_h : 3 * a_star ≤ h := by
    dsimp only [a_star]; split_ifs with h1 h2 <;> omega
  have hu_le_r : h - 3 * a_star ≤ r := by
    dsimp only [a_star]; split_ifs with h1 h2 <;> omega
  have hu_ge_L : L_param n ≤ h - 3 * a_star ∨ a_star = 0 := by
    dsimp only [a_star]; split_ifs with h1 h2
    · right; rfl
    · left; omega
    · left; omega
  have hv_ge_L : L_param n ≤ (n - h) - 3 * (t - a_star) ∨ t - a_star = 0 := by
    dsimp only [a_star]; split_ifs with h1 h2
    · left; omega
    · right; omega
    · left; omega
  have hsingle : (t.choose a_star * (validSeq S0 σ false a_star (H1 S0 σ)).card *
      (validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℕ) ≤ deg S0 t σ := by
    rw [deg_eq_sum_validSeq]
    exact Finset.single_le_sum (f := fun a => t.choose a * (validSeq S0 σ false a (H1 S0 σ)).card *
      (validSeq S0 σ true (t - a) (H0 S0 σ)).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hH1 : (H1 S0 σ).card = h := rfl
  have hH0 : (H0 S0 σ).card = n - h := card_H0 S0 σ
  have hv1 := prodLower_le_validSeq_card hn S0 σ false h_tri a_star (H1 S0 σ) (by
    rw [hH1]; rcases hu_ge_L with hL | h0; exact Or.inr hL; exact Or.inl h0)
  have hv0 := prodLower_le_validSeq_card hn S0 σ true h_tri (t - a_star) (H0 S0 σ) (by
    rw [hH0]; rcases hv_ge_L with hL | h0; exact Or.inr hL; exact Or.inl h0)
  rw [hH1] at hv1
  rw [hH0] at hv0
  have hp1 := prodLower_ge hn a_star h h3a_le_h
  have hp0 := prodLower_ge hn (t - a_star) (n - h) (by omega)
  have hsqrt1 : Real.sqrt (h : ℝ) - Real.sqrt ((h - 3 * a_star : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have := Real.sqrt_le_sqrt (by exact_mod_cast h_le_n : (h : ℝ) ≤ (n : ℝ))
    linarith [Real.sqrt_nonneg ((h - 3 * a_star : ℕ) : ℝ)]
  have hsqrt0 : Real.sqrt ((n - h : ℕ) : ℝ) - Real.sqrt ((n - h - 3 * (t - a_star) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n h) : ((n - h : ℕ) : ℝ) ≤ (n : ℝ))
    linarith [Real.sqrt_nonneg ((n - h - 3 * (t - a_star) : ℕ) : ℝ)]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have : n0 = 2 ^ 22 := rfl; exact_mod_cast (by omega : 1 ≤ n))
  have hv1_fac : (h.factorial : ℝ) * Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      ((validSeq S0 σ false a_star (H1 S0 σ)).card : ℝ) * (((h - 3 * a_star).factorial : ℕ) : ℝ) * (8 : ℝ) ^ a_star := by
    have hexp_s : -160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        -160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 3 * a_star : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (Real.sqrt n) (Real.sqrt (Real.log n))]
      nlinarith [Real.sqrt_nonneg (Real.log n)]
    have h1 : (h.factorial : ℝ) * Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
        (h.factorial : ℝ) * Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 3 * a_star : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (Nat.cast_nonneg _)
    refine h1.trans (hp1.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv1 (by positivity)) (by positivity)
  have hv0_fac : ((n - h).factorial : ℝ) * Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      ((validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℝ) * (((n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) * (8 : ℝ) ^ (t - a_star) := by
    have hexp_s : -160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        -160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt ((n - h : ℕ) : ℝ) - Real.sqrt ((n - h - 3 * (t - a_star) : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm (Real.sqrt n) (Real.sqrt (Real.log n))]
      nlinarith [Real.sqrt_nonneg (Real.log n)]
    have h1 : ((n - h).factorial : ℝ) * Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
        ((n - h).factorial : ℝ) * Real.exp (-160 * Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt ((n - h : ℕ) : ℝ) - Real.sqrt ((n - h - 3 * (t - a_star) : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (Nat.cast_nonneg _)
    refine h1.trans (hp0.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv0 (by positivity)) (by positivity)
  have hdiv1 : ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a_star *
      Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      ((validSeq S0 σ false a_star (H1 S0 σ)).card : ℝ) := by
    have hdvd := Nat.factorial_dvd_factorial (by omega : h - 3 * a_star ≤ h)
    have hcast : ((h.factorial : ℕ) : ℝ) = ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) * (((h - 3 * a_star).factorial : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hcast] at hv1_fac
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (8 : ℝ) ^ a_star)]
    have hpos1 : 0 < (((h - 3 * a_star).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    nlinarith
  have hdiv0 : (((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) / (8 : ℝ) ^ (t - a_star) *
      Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
      ((validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℝ) := by
    have hdvd := Nat.factorial_dvd_factorial (by omega : n - h - 3 * (t - a_star) ≤ n - h)
    have hcast : (((n - h).factorial : ℕ) : ℝ) =
        (((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) * (((n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hcast] at hv0_fac
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (8 : ℝ) ^ (t - a_star))]
    have hpos0 : 0 < (((n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    nlinarith
  have h8t : (8 : ℝ) ^ a_star * (8 : ℝ) ^ (t - a_star) = (8 : ℝ) ^ t := by
    rw [← pow_add, Nat.add_sub_of_le ha_le_t]
  have hid := nat_choose_fac_id t r h a_star h3a_le_h hu_le_r ha_le_t
  rw [htr] at hid
  have hidR : (n.choose h : ℝ) * (r.factorial : ℝ) * (t.choose a_star : ℝ) *
      ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) *
      (((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) * ((t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) := by
    have hsub_eq : n - h - 3 * (t - a_star) = r - (h - 3 * a_star) := by omega
    rw [hsub_eq]
    have hid' : ((n.choose h * r.factorial * t.choose a_star *
        (h.factorial / (h - 3 * a_star).factorial) * ((n - h).factorial / (r - (h - 3 * a_star)).factorial) : ℕ) : ℝ) =
        ((n.factorial * t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) := by
      exact_mod_cast hid
    push_cast at hid'
    simpa [mul_assoc] using hid'
  have hexp2 : Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) *
      Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
      Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [← Real.exp_add]; ring_nf
  have hlower_single : D0_val n * ((t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) *
      Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (deg S0 t σ : ℝ) * (n.choose h : ℝ) := by
    have hsingleR : ((t.choose a_star * (validSeq S0 σ false a_star (H1 S0 σ)).card *
        (validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ) ≤
        (deg S0 t σ : ℝ) * (n.choose h : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (n.choose h) hsingle
    have hr_pos : 0 < (r.factorial : ℝ) * (8 : ℝ) ^ t := by positivity
    have h_eq_lhs : D0_val n * ((t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) *
          Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
        (n.choose h : ℝ) * (t.choose a_star : ℝ) *
          (((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a_star *
            Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) *
          ((((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) / (8 : ℝ) ^ (t - a_star) *
            Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) := by
      unfold D0_val
      dsimp only [r, t]
      rw [← h8t, ← hexp2, Nat.cast_mul]
      have hidR' : (n.choose h : ℝ) * (r.factorial : ℝ) * (t.choose a_star : ℝ) *
          ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) *
          (((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) =
          (n.factorial : ℝ) * ((t.choose a_star : ℝ) * (r.choose (h - 3 * a_star) : ℝ)) := by
        simpa only [Nat.cast_mul] using hidR
      exact alg_lower_single (n.factorial : ℝ) (r.factorial : ℝ) (n.choose h : ℝ) (t.choose a_star : ℝ)
        (r.choose (h - 3 * a_star) : ℝ) ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ)
        (((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ)
        (Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        (Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))
        ((8 : ℝ) ^ a_star) ((8 : ℝ) ^ (t - a_star))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
        (pow_ne_zero a_star (by norm_num)) (pow_ne_zero (t - a_star) (by norm_num)) hidR'
    calc D0_val n * ((t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) *
          Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        = (n.choose h : ℝ) * (t.choose a_star : ℝ) *
            (((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a_star *
              Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) *
            ((((n - h).factorial / (n - h - 3 * (t - a_star)).factorial : ℕ) : ℝ) / (8 : ℝ) ^ (t - a_star) *
              Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) := h_eq_lhs
      _ ≤ (n.choose h : ℝ) * (t.choose a_star : ℝ) * ((validSeq S0 σ false a_star (H1 S0 σ)).card : ℝ) *
            ((validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℝ) := by
          have hnn1 : 0 ≤ (n.choose h : ℝ) * (t.choose a_star : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hnn2 : 0 ≤ ((h.factorial / (h - 3 * a_star).factorial : ℕ) : ℝ) / (8 : ℝ) ^ a_star *
              Real.exp (-160 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le
          have hnn3 : 0 ≤ ((validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 hnn1) hdiv0
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le)
            (mul_nonneg hnn1 (Nat.cast_nonneg _))
      _ = ((t.choose a_star * (validSeq S0 σ false a_star (H1 S0 σ)).card *
            (validSeq S0 σ true (t - a_star) (H0 S0 σ)).card : ℕ) : ℝ) * (n.choose h : ℝ) := by
          push_cast; ring
      _ ≤ (deg S0 t σ : ℝ) * (n.choose h : ℝ) := hsingleR
  have hch_le := choose_le_choose_cube t r h a_star ha_le_t h3a_le_h hu_le_r (by omega)
  rw [htr] at hch_le
  have hch_leR : (n.choose h : ℝ) ≤ (2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4) * (t.choose a_star : ℝ) ^ 3 := by
    exact_mod_cast hch_le
  have hD0_nn : 0 ≤ D0_val n := by unfold D0_val; positivity
  have hcube := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hD0_nn (Nat.cast_nonneg _)) (Real.exp_pos _).le) hlower_single 3
  have hexp3 : (Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ^ 3 =
      (Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
  have hpos_r_ch : 0 < (r.choose (h - 3 * a_star) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hu_le_r)
  have h1_le_r_ch : (1 : ℝ) ≤ (r.choose (h - 3 * a_star) : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.choose_pos hu_le_r)
  have hchoose_pos : (0 : ℝ) < (n.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h_le_n)
  have hL_nn : 0 ≤ L_fac n := by unfold L_fac; positivity
  have h_mul_n : (n.choose h : ℝ) * (D0_val n) ^ 3 ≤
      (n.choose h : ℝ) * (L_fac n * (deg S0 t σ : ℝ) ^ 3 * (n.choose h : ℝ) ^ 2) := by
    calc (n.choose h : ℝ) * (D0_val n) ^ 3
        ≤ ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4) * (t.choose a_star : ℝ) ^ 3) * (D0_val n) ^ 3 :=
          mul_le_mul_of_nonneg_right hch_leR (pow_nonneg hD0_nn 3)
      _ ≤ ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4)) * (t.choose a_star : ℝ) ^ 3 *
            (r.choose (h - 3 * a_star) : ℝ) ^ 3 * (D0_val n) ^ 3 := by
          have hnn : 0 ≤ ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4) * (t.choose a_star : ℝ) ^ 3) * (D0_val n) ^ 3 :=
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _))
              (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hD0_nn 3)
          calc ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4) * (t.choose a_star : ℝ) ^ 3) * (D0_val n) ^ 3
              ≤ ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4) * (t.choose a_star : ℝ) ^ 3) * (D0_val n) ^ 3 *
                  (r.choose (h - 3 * a_star) : ℝ) ^ 3 := le_mul_of_one_le_right hnn h1_le_r_ch
            _ = ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4)) * (t.choose a_star : ℝ) ^ 3 *
                  (r.choose (h - 3 * a_star) : ℝ) ^ 3 * (D0_val n) ^ 3 := by ring
      _ = ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4)) * Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) *
            (D0_val n * ((t.choose a_star * r.choose (h - 3 * a_star) : ℕ) : ℝ) *
              Real.exp (-320 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ^ 3 := by
          rw [mul_pow, mul_pow, hexp3, Nat.cast_mul]
          exact alg_cube_inv ((2 : ℝ) ^ r * ((t + 1 : ℕ) : ℝ) ^ (r + 4)) (t.choose a_star : ℝ)
            (r.choose (h - 3 * a_star) : ℝ) (D0_val n)
            (Real.exp (960 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) (Real.exp_pos _).ne'
      _ ≤ L_fac n * ((deg S0 t σ : ℝ) * (n.choose h : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube hL_nn
      _ = (n.choose h : ℝ) * (L_fac n * (deg S0 t σ : ℝ) ^ 3 * (n.choose h : ℝ) ^ 2) := by
          rw [mul_pow]; ring
  exact le_of_mul_le_mul_left h_mul_n hchoose_pos

lemma M_ord_bounds {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (h_hit : ∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
      4 * (n + 1) * n.factorial * n.choose h)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    let M_tot := 2 ^ (t_param n) * Fintype.card (CanonCube n (t_param n) S0)
    (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n)) ≤ (M_tot : ℝ) ^ 3 ∧
    (M_tot : ℝ) ^ 3 ≤ ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n / (2 : ℝ) ^ (2 * n) := by
  intro M_tot
  have hsum : (M_tot : ℝ) = ∑ σ : Equiv.Perm (Fin n), (deg S0 (t_param n) σ : ℝ) := by
    dsimp only [M_tot]
    exact_mod_cast (sum_deg_eq S0 (t_param n)).symm
  have hlower : (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n)) ≤ (M_tot : ℝ) ^ 3 := by
    have heach : ∀ σ : Equiv.Perm (Fin n),
        (D0_val n) ^ 3 ≤ L_fac n * (2 : ℝ) ^ (2 * n) * (deg S0 (t_param n) σ : ℝ) ^ 3 := by
      intro σ
      have hdl := deg_cube_lower hn S0 σ h_tri
      have hch_le : (n.choose (hitsMask S0 σ) : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.choose_le_two_pow n (hitsMask S0 σ)
      have hch2 : (n.choose (hitsMask S0 σ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
        calc (n.choose (hitsMask S0 σ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hch_le 2
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have hL_nn : 0 ≤ L_fac n := by unfold L_fac; positivity
      calc (D0_val n) ^ 3 ≤ L_fac n * (deg S0 (t_param n) σ : ℝ) ^ 3 * (n.choose (hitsMask S0 σ) : ℝ) ^ 2 := hdl
        _ ≤ L_fac n * (deg S0 (t_param n) σ : ℝ) ^ 3 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hch2 (by positivity)
        _ = L_fac n * (2 : ℝ) ^ (2 * n) * (deg S0 (t_param n) σ : ℝ) ^ 3 := by ring
    obtain ⟨σ_min, _, hσ_min⟩ := Finset.exists_min_image Finset.univ
      (fun σ : Equiv.Perm (Fin n) => (deg S0 (t_param n) σ : ℝ)) Finset.univ_nonempty
    have hmin_sum : (n.factorial : ℝ) * (deg S0 (t_param n) σ_min : ℝ) ≤ (M_tot : ℝ) := by
      rw [hsum]
      calc (n.factorial : ℝ) * (deg S0 (t_param n) σ_min : ℝ)
          = ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (deg S0 (t_param n) σ_min : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ σ : Equiv.Perm (Fin n), (deg S0 (t_param n) σ : ℝ) :=
            Finset.sum_le_sum fun σ _ => hσ_min σ (Finset.mem_univ σ)
    have hmin_cube := pow_le_pow_left₀ (by positivity) hmin_sum 3
    have hL_pos : 0 < L_fac n * (2 : ℝ) ^ (2 * n) := by unfold L_fac; positivity
    rw [div_le_iff₀ hL_pos]
    calc (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3
        ≤ (n.factorial : ℝ) ^ 3 * (L_fac n * (2 : ℝ) ^ (2 * n) * (deg S0 (t_param n) σ_min : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (heach σ_min) (by positivity)
      _ = L_fac n * (2 : ℝ) ^ (2 * n) * ((n.factorial : ℝ) * (deg S0 (t_param n) σ_min : ℝ)) ^ 3 := by ring
      _ ≤ L_fac n * (2 : ℝ) ^ (2 * n) * (M_tot : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hmin_cube hL_pos.le
      _ = (M_tot : ℝ) ^ 3 * (L_fac n * (2 : ℝ) ^ (2 * n)) := by ring
  have hupper : (M_tot : ℝ) ^ 3 ≤ ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n / (2 : ℝ) ^ (2 * n) := by
    rw [hsum]
    have hfib : ∑ σ : Equiv.Perm (Fin n), (deg S0 (t_param n) σ : ℝ) =
        ∑ h ∈ Finset.range (n + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h), (deg S0 (t_param n) σ : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ)
        (t := Finset.range (n + 1)) (fun σ _ => Finset.mem_range.mpr (by
          have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
          rw [Fintype.card_fin] at this; unfold hitsMask; omega))]
    rw [hfib]
    have hlayer_bound : ∀ h ∈ Finset.range (n + 1),
        ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
          (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n) ^ 3 ≤
        ((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (n.choose h : ℝ) := by
      intro h hh
      by_cases hne : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).Nonempty
      · obtain ⟨σ_h, hσ_mem, hσ_max⟩ := Finset.exists_max_image
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h))
          (fun σ => (deg S0 (t_param n) σ : ℝ)) hne
        have hhits_eq : hitsMask S0 σ_h = h := (Finset.mem_filter.mp hσ_mem).2
        have hsum_le : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
            (deg S0 (t_param n) σ : ℝ) ≤
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card : ℝ) *
              (deg S0 (t_param n) σ_h : ℝ) := by
          calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                (deg S0 (t_param n) σ : ℝ)
              ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                  (deg S0 (t_param n) σ_h : ℝ) := Finset.sum_le_sum fun σ hσ => hσ_max σ hσ
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hhit_R : (2 : ℝ) ^ n * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card : ℝ) ≤
            ((4 * (n + 1) * n.factorial : ℕ) : ℝ) * (n.choose h : ℝ) := by
          exact_mod_cast h_hit h
        have hmul_le : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
            (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n ≤
            ((4 * (n + 1) * n.factorial : ℕ) : ℝ) * (n.choose h : ℝ) * (deg S0 (t_param n) σ_h : ℝ) := by
          calc (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n
              ≤ ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card : ℝ) *
                  (deg S0 (t_param n) σ_h : ℝ) * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right hsum_le (by positivity)
            _ = (2 : ℝ) ^ n * ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card : ℝ) *
                  (deg S0 (t_param n) σ_h : ℝ) := by ring
            _ ≤ ((4 * (n + 1) * n.factorial : ℕ) : ℝ) * (n.choose h : ℝ) * (deg S0 (t_param n) σ_h : ℝ) :=
                mul_le_mul_of_nonneg_right hhit_R (Nat.cast_nonneg _)
        have hcube := pow_le_pow_left₀ (by positivity) hmul_le 3
        have hdu := deg_cube_upper hn S0 σ_h h_tri
        rw [hhits_eq] at hdu
        calc ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n) ^ 3
            ≤ (((4 * (n + 1) * n.factorial : ℕ) : ℝ) * (n.choose h : ℝ) * (deg S0 (t_param n) σ_h : ℝ)) ^ 3 := hcube
          _ = ((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 *
                ((deg S0 (t_param n) σ_h : ℝ) ^ 3 * (n.choose h : ℝ) ^ 2) * (n.choose h : ℝ) := by ring
          _ ≤ ((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 * (U_fac n * (D0_val n) ^ 3) * (n.choose h : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdu (by positivity)) (Nat.cast_nonneg _)
          _ = ((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (n.choose h : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        simp only [Finset.sum_empty, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        unfold D0_val U_fac; positivity
    obtain ⟨h_max, hh_max, hmax_eq⟩ := Finset.exists_max_image (Finset.range (n + 1))
      (fun h => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
        (deg S0 (t_param n) σ : ℝ)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hsum_le_max : ∑ h ∈ Finset.range (n + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
          (deg S0 (t_param n) σ : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) *
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
            (deg S0 (t_param n) σ : ℝ)) := by
      calc ∑ h ∈ Finset.range (n + 1),
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
              (deg S0 (t_param n) σ : ℝ)
          ≤ ∑ _h ∈ Finset.range (n + 1),
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
                (deg S0 (t_param n) σ : ℝ) := Finset.sum_le_sum fun h hh => hmax_eq h hh
        _ = ((n + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul_2n : (∑ h ∈ Finset.range (n + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
          (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n ≤
        ((n + 1 : ℕ) : ℝ) *
          ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
            (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n) := by
      calc _ ≤ ((n + 1 : ℕ) : ℝ) *
              (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hsum_le_max (by positivity)
        _ = _ := by ring
    have hcube_tot := pow_le_pow_left₀ (by positivity) hmul_2n 3
    have hlb := hlayer_bound h_max hh_max
    have hch_le : (n.choose h_max : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n h_max
    rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * n))]
    have hpow_3n : ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast_4 : ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * ((4 * (n + 1) * n.factorial : ℕ) : ℝ) := by
      push_cast; ring
    have hmul_2n_le : (∑ h ∈ Finset.range (n + 1),
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
              (deg S0 (t_param n) σ : ℝ)) ^ 3 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n ≤
        ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (2 : ℝ) ^ n := by
      calc (∑ h ∈ Finset.range (n + 1),
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                (deg S0 (t_param n) σ : ℝ)) ^ 3 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n
          = ((∑ h ∈ Finset.range (n + 1),
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n) ^ 3 := by
            rw [mul_pow, hpow_3n]; ring
        _ ≤ (((n + 1 : ℕ) : ℝ) *
              ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n)) ^ 3 := hcube_tot
        _ = ((n + 1 : ℕ) : ℝ) ^ 3 *
              ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h_max),
                (deg S0 (t_param n) σ : ℝ)) * (2 : ℝ) ^ n) ^ 3 := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 *
              (((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (n.choose h_max : ℝ)) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 *
              (((4 * (n + 1) * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (2 : ℝ) ^ n) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch_le (by unfold D0_val U_fac; positivity)) (by positivity)
        _ = ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 * (D0_val n) ^ 3 * U_fac n * (2 : ℝ) ^ n := by
            rw [hcast_4]; ring
    exact le_of_mul_le_mul_right hmul_2n_le (by positivity : 0 < (2 : ℝ) ^ n)
  exact ⟨hlower, hupper⟩

lemma chernoff_cube_sample {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (h_hit : ∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
      4 * (n + 1) * n.factorial * n.choose h)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    ∃ cubes : (Fin (d_param n) → Bool) → CanonCube n (t_param n) S0,
      ∀ σ : Equiv.Perm (Fin n),
        let M_tot := 2 ^ (t_param n) * Fintype.card (CanonCube n (t_param n) S0)
        let mu := (2 : ℝ) ^ (d_param n + t_param n) * (deg S0 (t_param n) σ : ℝ) / (M_tot : ℝ)
        let A := (Finset.univ.filter (fun x : Fin (d_param n) → Bool =>
          ∃ ε : Fin (t_param n) → Bool, (cubes x).eval ε = σ)).card
        mu / 2 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * mu := by
  let t := t_param n
  let d := d_param n
  let M_tot := 2 ^ t * Fintype.card (CanonCube n t S0)
  have hM := M_ord_bounds hn S0 h_hit h_tri
  dsimp only at hM
  have hD0_pos : 0 < D0_val n := by unfold D0_val; positivity
  have hM_tot_pos : 0 < M_tot := by
    by_contra h0
    have h0' : M_tot = 0 := by omega
    have h1 := hM.1
    change _ ≤ (M_tot : ℝ) ^ 3 at h1
    rw [h0'] at h1
    norm_num at h1
    have hpos : 0 < (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n)) := by
      unfold L_fac; positivity
    linarith
  have hcard_pos : 0 < Fintype.card (CanonCube n t S0) := by
    by_contra h0
    have h0' : Fintype.card (CanonCube n t S0) = 0 := by omega
    simp [M_tot, h0'] at hM_tot_pos
  haveI : Nonempty (CanonCube n t S0) := Fintype.card_pos_iff.mp hcard_pos
  let M_ord := Fintype.card (CanonCube n t S0)
  let X := Fin d → Bool
  let F := X → CanonCube n t S0
  have hX_card : Fintype.card X = 2 ^ d := by simp [X]
  let ind (σ : Equiv.Perm (Fin n)) (Q : CanonCube n t S0) : ℝ :=
    if ∃ ε : Fin t → Bool, Q.eval ε = σ then 1 else 0
  have hsum_ind : ∀ σ : Equiv.Perm (Fin n),
      ∑ Q : CanonCube n t S0, ind σ Q = (deg S0 t σ : ℝ) := by
    intro σ
    simp only [ind, deg, Finset.sum_boole]
  have hmu_lower : ∀ σ : Equiv.Perm (Fin n),
      16 * ((n : ℝ) * (L0 n : ℝ)) ≤ (2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ) := by
    intro σ
    let mu := (2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)
    have hmu_nn : 0 ≤ mu := by positivity
    have h2dt := two_pow_d_add_t_bounds hn
    have h2dtR : (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (d + t)) ^ 3 := by
      have h1 : 2 ^ E_ov n * n.factorial ≤ 2 ^ (d + t) := h2dt.1
      have h1R : (2 : ℝ) ^ E_ov n * (n.factorial : ℝ) ≤ (2 : ℝ) ^ (d + t) := by exact_mod_cast h1
      have h3 := pow_le_pow_left₀ (by positivity) h1R 3
      calc (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3
          = ((2 : ℝ) ^ E_ov n * (n.factorial : ℝ)) ^ 3 := by
            rw [mul_pow, ← pow_mul, mul_comm (E_ov n) 3]
        _ ≤ ((2 : ℝ) ^ (d + t)) ^ 3 := h3
    have hdl := deg_cube_lower hn S0 σ h_tri
    have hch_le : (n.choose (hitsMask S0 σ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n (hitsMask S0 σ)
    have hch2 : (n.choose (hitsMask S0 σ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
      calc (n.choose (hitsMask S0 σ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hch_le 2
        _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]; ring_nf
    have hdeg_ge : (D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n)) ≤ (deg S0 t σ : ℝ) ^ 3 := by
      have hpos : 0 < L_fac n * (2 : ℝ) ^ (2 * n) := by unfold L_fac; positivity
      rw [div_le_iff₀ hpos]
      calc (D0_val n) ^ 3 ≤ L_fac n * (deg S0 t σ : ℝ) ^ 3 * (n.choose (hitsMask S0 σ) : ℝ) ^ 2 := hdl
        _ ≤ L_fac n * (deg S0 t σ : ℝ) ^ 3 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hch2 (by unfold L_fac; positivity)
        _ = (deg S0 t σ : ℝ) ^ 3 * (L_fac n * (2 : ℝ) ^ (2 * n)) := by ring
    have hU := U_fac_le hn
    have hL := L_fac_le hn
    have h4n : ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 ≤
        (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 := by
      have hlt : n + 1 < 2 ^ L0 n := by
        have := n_add_two_lt_two_pow_L0 n; omega
      have h4_le : 4 * (n + 1) ^ 2 ≤ 2 ^ (3 * L0 n) := by
        have h1 : n + 1 ≤ 2 ^ L0 n := by omega
        have h2 : (n + 1) ^ 2 ≤ 2 ^ (2 * L0 n) := by
          calc (n + 1) ^ 2 ≤ (2 ^ L0 n) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 2 ^ (2 * L0 n) := by rw [← pow_mul]; ring_nf
        have h4 : 4 ≤ 2 ^ L0 n := by
          have := L0_ge_23 hn
          calc 4 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ L0 n := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 4 * (n + 1) ^ 2 ≤ 2 ^ L0 n * 2 ^ (2 * L0 n) := Nat.mul_le_mul h4 h2
          _ = 2 ^ (3 * L0 n) := by rw [← pow_add]; ring_nf
      have h4R : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * L0 n) := by exact_mod_cast h4_le
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4R 3
      calc ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3
          = ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ^ 3 * (n.factorial : ℝ) ^ 3 := by push_cast; ring
        _ ≤ ((2 : ℝ) ^ (3 * L0 n)) ^ 3 * (n.factorial : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 := by rw [← pow_mul]; ring_nf
    have hM_u' : (M_tot : ℝ) ^ 3 ≤
        (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 * (2 : ℝ) ^ (8000 * S_param n) / (2 : ℝ) ^ (2 * n) := by
      refine hM.2.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h4n (by positivity)) hU (by unfold U_fac; positivity) (by positivity)
    have hL0_le : L0 n ≤ S_param n :=
      le_trans (by rw [sq]; exact Nat.le_mul_self (L0 n)) (L0_sq_le_S_param hn)
    have hEov : E_ov n = 15000 * S_param n := rfl
    have hmu3 : (2 : ℝ) ^ (3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n) ≤ mu ^ 3 := by
      have hL_pos : 0 < L_fac n := by unfold L_fac; positivity
      have hM_posR : (0 : ℝ) < (M_tot : ℝ) ^ 3 := by positivity
      calc (2 : ℝ) ^ (3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n)
          = (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3 * ((D0_val n) ^ 3 / ((2 : ℝ) ^ (28000 * S_param n) * (2 : ℝ) ^ (2 * n))) /
              ((2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 * (2 : ℝ) ^ (8000 * S_param n) / (2 : ℝ) ^ (2 * n)) := by
            have hsub : 3 * E_ov n = (3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n) +
                28000 * S_param n + 8000 * S_param n + 9 * L0 n := by
              rw [hEov]; omega
            conv_rhs => rw [hsub]
            exact alg_pow_cancel_mu (3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n)
              (28000 * S_param n) (8000 * S_param n) (9 * L0 n)
              ((n.factorial : ℝ) ^ 3) ((D0_val n) ^ 3) ((2 : ℝ) ^ (2 * n))
              (by positivity) (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ (d + t)) ^ 3 * ((D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n))) / (M_tot : ℝ) ^ 3 := by
            refine div_le_div₀ (by positivity) ?_ hM_posR hM_u'
            refine mul_le_mul h2dtR (div_le_div_of_nonneg_left (by positivity) (mul_pos hL_pos (by positivity))
              (mul_le_mul_of_nonneg_right hL (by positivity))) (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ (d + t)) ^ 3 * (deg S0 t σ : ℝ) ^ 3 / (M_tot : ℝ) ^ 3 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_ge (by positivity)) (by positivity)
        _ = mu ^ 3 := by
            have hmu_eq : mu = (2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ) := rfl
            rw [hmu_eq, div_pow, mul_pow]
    have hexp_ge : 6 * L0 n + 12 ≤ 3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n := by
      have hS_pos : 1 ≤ S_param n := by unfold S_param; omega
      rw [hEov]; omega
    have hrhs_cube : (16 * ((n : ℝ) * (L0 n : ℝ))) ^ 3 ≤ mu ^ 3 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ L0 n := by
        unfold L0; rw [add_comm 1 (Nat.log 2 (n + 2))]
        exact_mod_cast (by have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2); omega : n < 2 ^ (Nat.log 2 (n + 2) + 1))
      have hL0_lt : (L0 n : ℝ) ≤ (2 : ℝ) ^ L0 n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := L0 n)).le
      have h16_le : 16 * ((n : ℝ) * (L0 n : ℝ)) ≤ (2 : ℝ) ^ (2 * L0 n + 4) := by
        calc 16 * ((n : ℝ) * (L0 n : ℝ))
            ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ L0 n * (2 : ℝ) ^ L0 n) := by
              rw [h16]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hn_lt.le hL0_lt (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ (2 * L0 n + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc (16 * ((n : ℝ) * (L0 n : ℝ))) ^ 3
          ≤ ((2 : ℝ) ^ (2 * L0 n + 4)) ^ 3 := pow_le_pow_left₀ (by positivity) h16_le 3
        _ = (2 : ℝ) ^ (6 * L0 n + 12) := by rw [← pow_mul]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (3 * E_ov n - 28000 * S_param n - 8000 * S_param n - 9 * L0 n) :=
            pow_le_pow_right₀ (by norm_num) hexp_ge
        _ ≤ mu ^ 3 := hmu3
    exact le_of_pow_le_pow_left₀ (by norm_num) hmu_nn hrhs_cube
  let badUpper (σ : Equiv.Perm (Fin n)) : Finset F :=
    Finset.univ.filter (fun f : F =>
      2 * ((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) <
        ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ))
  let badLower (σ : Equiv.Perm (Fin n)) : Finset F :=
    Finset.univ.filter (fun f : F =>
      ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ) <
        ((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) / 2)
  have hmgf : ∀ (σ : Equiv.Perm (Fin n)) (lam : ℝ),
      ∑ f : F, Real.exp (lam * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) =
      (∑ Q : CanonCube n t S0, Real.exp (lam * ind σ Q)) ^ (2 ^ d) := by
    intro σ lam
    have hcard_eq : ∀ f : F,
        ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ) =
        ∑ x : X, ind σ (f x) := by
      intro f
      simp only [ind, Finset.sum_boole]
    simp_rw [hcard_eq, Finset.mul_sum, Real.exp_sum]
    rw [← Fintype.prod_sum (fun x Q => Real.exp (lam * ind σ Q))]
    simp [Finset.prod_const, hX_card]
  have hbadUpper_card : ∀ σ : Equiv.Perm (Fin n),
      ((badUpper σ).card : ℝ) ≤ (M_ord : ℝ) ^ (2 ^ d) *
        Real.exp (-((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) / 4) := by
    intro σ
    let mu := (2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)
    let p : ℝ := (deg S0 t σ : ℝ) / (M_ord : ℝ)
    have hp_eq : p = mu / (2 : ℝ) ^ d := by
      dsimp only [p, mu, M_tot, M_ord]
      rw [pow_add]
      push_cast
      field_simp
    have hQ_bound : ∑ Q : CanonCube n t S0, Real.exp (Real.log 2 * ind σ Q) =
        (M_ord : ℝ) * (1 + p) := by
      have heach : ∀ Q : CanonCube n t S0, Real.exp (Real.log 2 * ind σ Q) = 1 + ind σ Q := by
        intro Q
        dsimp only [ind]
        split_ifs <;> simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num
      simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum_ind]
      dsimp only [p, M_ord]
      field_simp
    have hexp_1p : (1 + p) ^ (2 ^ d) ≤ Real.exp mu := by
      have h1p : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      calc (1 + p) ^ (2 ^ d) ≤ (Real.exp p) ^ (2 ^ d) := pow_le_pow_left₀ (by dsimp only [p]; positivity) h1p _
        _ = Real.exp ((2 ^ d : ℕ) * p) := by rw [← Real.exp_nat_mul]
        _ = Real.exp mu := by rw [hp_eq]; push_cast; field_simp
    have hmarkov : ((badUpper σ).card : ℝ) * Real.exp (Real.log 2 * (2 * mu)) ≤
        ∑ f : F, Real.exp (Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) := by
      calc ((badUpper σ).card : ℝ) * Real.exp (Real.log 2 * (2 * mu))
          = ∑ _f ∈ badUpper σ, Real.exp (Real.log 2 * (2 * mu)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ badUpper σ, Real.exp (Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) := by
            refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
            have hf' := (Finset.mem_filter.mp hf).2
            exact mul_le_mul_of_nonneg_left hf'.le (Real.log_nonneg (by norm_num))
        _ ≤ ∑ f : F, Real.exp (Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    rw [hmgf σ (Real.log 2), hQ_bound, mul_pow] at hmarkov
    have hpos_e : 0 < Real.exp (Real.log 2 * (2 * mu)) := Real.exp_pos _
    have h2log : 1 / 4 ≤ 2 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
    have hmu_nn : 0 ≤ mu := by dsimp only [mu]; positivity
    calc ((badUpper σ).card : ℝ)
        ≤ (M_ord : ℝ) ^ (2 ^ d) * (1 + p) ^ (2 ^ d) * Real.exp (-(Real.log 2 * (2 * mu))) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos_e]
          exact hmarkov
      _ ≤ (M_ord : ℝ) ^ (2 ^ d) * Real.exp mu * Real.exp (-(Real.log 2 * (2 * mu))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_1p (by positivity)) (Real.exp_pos _).le
      _ = (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-((2 * Real.log 2 - 1) * mu)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-mu / 4) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hbadLower_card : ∀ σ : Equiv.Perm (Fin n),
      ((badLower σ).card : ℝ) ≤ (M_ord : ℝ) ^ (2 ^ d) *
        Real.exp (-((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) / 8) := by
    intro σ
    let mu := (2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)
    let p : ℝ := (deg S0 t σ : ℝ) / (M_ord : ℝ)
    have hp_eq : p = mu / (2 : ℝ) ^ d := by
      dsimp only [p, mu, M_tot, M_ord]; rw [pow_add]; push_cast; field_simp
    have hQ_bound : ∑ Q : CanonCube n t S0, Real.exp (-Real.log 2 * ind σ Q) =
        (M_ord : ℝ) * (1 - p / 2) := by
      have heach : ∀ Q : CanonCube n t S0, Real.exp (-Real.log 2 * ind σ Q) = 1 - ind σ Q / 2 := by
        intro Q
        dsimp only [ind]
        split_ifs <;> simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num
      simp_rw [heach, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hneg : ∑ Q : CanonCube n t S0, -(ind σ Q / 2) = -(∑ Q : CanonCube n t S0, ind σ Q) / 2 := by
        simp_rw [← neg_div, ← Finset.sum_div, Finset.sum_neg_distrib]
      rw [hneg, hsum_ind]
      dsimp only [p, M_ord]
      field_simp
    have hexp_1p : (1 - p / 2) ^ (2 ^ d) ≤ Real.exp (-mu / 2) := by
      have hp_le : p ≤ 1 := by
        dsimp only [p, M_ord, deg]
        exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)
      have h1p_nn : 0 ≤ 1 - p / 2 := by linarith
      have h1p : 1 - p / 2 ≤ Real.exp (-p / 2) := by linarith [Real.add_one_le_exp (-p / 2)]
      calc (1 - p / 2) ^ (2 ^ d) ≤ (Real.exp (-p / 2)) ^ (2 ^ d) := pow_le_pow_left₀ h1p_nn h1p _
        _ = Real.exp ((2 ^ d : ℕ) * (-p / 2)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-mu / 2) := by rw [hp_eq]; push_cast; field_simp
    have hmarkov : ((badLower σ).card : ℝ) * Real.exp (-Real.log 2 * (mu / 2)) ≤
        ∑ f : F, Real.exp (-Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) := by
      calc ((badLower σ).card : ℝ) * Real.exp (-Real.log 2 * (mu / 2))
          = ∑ _f ∈ badLower σ, Real.exp (-Real.log 2 * (mu / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ badLower σ, Real.exp (-Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) := by
            refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
            have hf' := (Finset.mem_filter.mp hf).2
            have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith
        _ ≤ ∑ f : F, Real.exp (-Real.log 2 * ((Finset.univ.filter (fun x : X => ∃ ε : Fin t → Bool, (f x).eval ε = σ)).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    rw [hmgf σ (-Real.log 2), hQ_bound, mul_pow] at hmarkov
    have hpos_e : 0 < Real.exp (-Real.log 2 * (mu / 2)) := Real.exp_pos _
    have h1log : 1 / 8 ≤ (1 - Real.log 2) / 2 := by linarith [Real.log_two_lt_d9]
    have hmu_nn : 0 ≤ mu := by dsimp only [mu]; positivity
    calc ((badLower σ).card : ℝ)
        ≤ (M_ord : ℝ) ^ (2 ^ d) * (1 - p / 2) ^ (2 ^ d) * Real.exp (-(-Real.log 2 * (mu / 2))) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos_e]
          exact hmarkov
      _ ≤ (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-mu / 2) * Real.exp (-(-Real.log 2 * (mu / 2))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_1p (by positivity)) (Real.exp_pos _).le
      _ = (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-((1 - Real.log 2) / 2 * mu)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-mu / 8) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  letI := Classical.decEq F
  let badAll : Finset F := Finset.univ.biUnion (fun σ => badUpper σ ∪ badLower σ)
  have hbad_lt : (badAll.card : ℝ) < (Fintype.card F : ℝ) := by
    have hF_card : (Fintype.card F : ℝ) = (M_ord : ℝ) ^ (2 ^ d) := by
      simp [F, M_ord, hX_card]
    rw [hF_card]
    have h1 : (badAll.card : ℝ) ≤ ∑ σ : Equiv.Perm (Fin n), ((badUpper σ).card + (badLower σ).card : ℝ) := by
      have hnat : badAll.card ≤ ∑ σ : Equiv.Perm (Fin n), ((badUpper σ).card + (badLower σ).card) := by
        calc badAll.card ≤ ∑ σ : Equiv.Perm (Fin n), (badUpper σ ∪ badLower σ).card := Finset.card_biUnion_le
          _ ≤ ∑ σ : Equiv.Perm (Fin n), ((badUpper σ).card + (badLower σ).card) :=
              Finset.sum_le_sum fun σ _ => Finset.card_union_le _ _
      exact_mod_cast hnat
    have h2 : ∀ σ : Equiv.Perm (Fin n),
        ((badUpper σ).card : ℝ) + ((badLower σ).card : ℝ) ≤
        2 * (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ))) := by
      intro σ
      have hmu := hmu_lower σ
      have hassoc : 2 * (n : ℝ) * (L0 n : ℝ) = 2 * ((n : ℝ) * (L0 n : ℝ)) := mul_assoc _ _ _
      have hnL0 : 0 ≤ (n : ℝ) * (L0 n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have he1 : -((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) / 4 ≤ -(2 * (n : ℝ) * (L0 n : ℝ)) := by
        rw [hassoc, neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num),
          show 2 * ((n : ℝ) * (L0 n : ℝ)) * 4 = 8 * ((n : ℝ) * (L0 n : ℝ)) by ring]
        linarith [hmu, hnL0]
      have he2 : -((2 : ℝ) ^ (d + t) * (deg S0 t σ : ℝ) / (M_tot : ℝ)) / 8 ≤ -(2 * (n : ℝ) * (L0 n : ℝ)) := by
        rw [hassoc, neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num),
          show 2 * ((n : ℝ) * (L0 n : ℝ)) * 8 = 16 * ((n : ℝ) * (L0 n : ℝ)) by ring]
        linarith [hmu, hnL0]
      have hu := (hbadUpper_card σ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he1) (by positivity))
      have hl := (hbadLower_card σ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he2) (by positivity))
      linarith
    have hsum_le : (badAll.card : ℝ) ≤
        (n.factorial : ℝ) * (2 * (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ)))) := by
      refine h1.trans ?_
      calc ∑ σ : Equiv.Perm (Fin n), ((badUpper σ).card + (badLower σ).card : ℝ)
          ≤ ∑ _σ : Equiv.Perm (Fin n),
              (2 * (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ)))) := Finset.sum_le_sum fun σ _ => h2 σ
        _ = (n.factorial : ℝ) * (2 * (M_ord : ℝ) ^ (2 ^ d) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hlt_one : 2 * (n.factorial : ℝ) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ))) < 1 := by
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ L0 n := by
        unfold L0; rw [add_comm 1 (Nat.log 2 (n + 2))]
        exact_mod_cast (by have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2); omega : n < 2 ^ (Nat.log 2 (n + 2) + 1))
      have hfact_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
        exact_mod_cast Nat.factorial_le_pow n
      have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow_le : (2 : ℝ) ^ (n * L0 n + 2) ≤ Real.exp (2 * (n : ℝ) * (L0 n : ℝ)) := by
        have h1 : n * L0 n + 2 ≤ 2 * n * L0 n := by
          have := L0_ge_23 hn
          have : n0 ≤ n := hn
          have : n0 = 2 ^ 22 := rfl
          nlinarith
        calc (2 : ℝ) ^ (n * L0 n + 2) ≤ (2 : ℝ) ^ (2 * n * L0 n) := pow_le_pow_right₀ (by norm_num) h1
          _ ≤ (Real.exp 1) ^ (2 * n * L0 n) := pow_le_pow_left₀ (by norm_num) h2_le_exp _
          _ = Real.exp (2 * (n : ℝ) * (L0 n : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have hfac_bound : 2 * (n.factorial : ℝ) < (2 : ℝ) ^ (n * L0 n + 2) := by
        calc 2 * (n.factorial : ℝ) ≤ 2 * (n : ℝ) ^ n := by linarith
          _ < 2 * ((2 : ℝ) ^ L0 n) ^ n := by
              refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn_lt (Nat.cast_nonneg n) (by
                have : n0 = 2 ^ 22 := rfl; omega)) (by norm_num)
          _ = (2 : ℝ) ^ (n * L0 n + 1) := by rw [← pow_mul, pow_succ']; ring_nf
          _ < (2 : ℝ) ^ (n * L0 n + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hfac_bound.trans_le hpow_le
    calc (badAll.card : ℝ)
        ≤ (M_ord : ℝ) ^ (2 ^ d) * (2 * (n.factorial : ℝ) * Real.exp (-(2 * (n : ℝ) * (L0 n : ℝ)))) := by
          linarith [hsum_le]
      _ < (M_ord : ℝ) ^ (2 ^ d) * 1 := mul_lt_mul_of_pos_left hlt_one (by positivity)
      _ = (M_ord : ℝ) ^ (2 ^ d) := mul_one _
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset F) ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle : (Fintype.card F : ℝ) ≤ (badAll.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub)
    linarith
  rcases hne with ⟨f, hf⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hf
  refine ⟨f, fun σ => ?_⟩
  have hnot_u : f ∉ badUpper σ := fun h => hf (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_union_left _ h⟩)
  have hnot_l : f ∉ badLower σ := fun h => hf (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_union_right _ h⟩)
  simp only [badUpper, badLower, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_u hnot_l
  exact ⟨hnot_l, hnot_u⟩

lemma exists_cubes_large_n {n : ℕ} (hn : n0 ≤ n) (S0 : Fin n → Fin n → Bool)
    (h_hit : ∀ h : ℕ, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => hitsMask S0 σ = h)).card ≤
      4 * (n + 1) * n.factorial * n.choose h)
    (h_tri : ∀ (U : Finset (Fin n)) (f : Fin n → Fin n) (c : Bool),
      L_param n ≤ U.card → Set.InjOn f U →
      |(triCount S0 U f c : ℝ) - (U.card * (U.card - 1) * (U.card - 2) : ℝ) / 8| ≤
        4 * (U.card : ℝ) ^ 2 * Real.sqrt ((U.card : ℝ) * Real.log (n : ℝ))) :
    ∃ (d t : ℕ) (cubes : (Fin d → Bool) → CanonCube n t S0),
      2 ^ (d + (n + 1) / 3) ≤ 2 ^ (82000 * S_param n) * n.factorial ∧
      ∀ σ : Equiv.Perm (Fin n),
        let A := (Finset.univ.filter (fun x : Fin d → Bool => ∃ ε : Fin t → Bool, (cubes x).eval ε = σ)).card
        let B := n.choose (hitsMask S0 σ)
        0 < A ∧ 2 ^ (2 * n) ≤ A ^ 3 * B ^ 2 ∧ A ^ 3 * B ^ 2 ≤ 2 ^ (2 * n + 82000 * S_param n) := by
  obtain ⟨cubes, hcubes⟩ := chernoff_cube_sample hn S0 h_hit h_tri
  refine ⟨d_param n, t_param n, cubes, ?_, ?_⟩
  · have h2dt := (two_pow_d_add_t_bounds hn).2
    have hL := L_param_le_S_param hn
    have htp : (n + 1) / 3 ≤ t_param n + L_param n + 10 := by
      have := two_L_param_add_20_le_n hn
      unfold t_param; omega
    have hS_pos : 1 ≤ S_param n := by unfold S_param; omega
    have hexp_le : E_ov n + 1 + L_param n + 10 ≤ 82000 * S_param n := by
      unfold E_ov; omega
    calc 2 ^ (d_param n + (n + 1) / 3)
        ≤ 2 ^ (d_param n + t_param n + (L_param n + 10)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (L_param n + 10) * 2 ^ (d_param n + t_param n) := by rw [pow_add]; ring
      _ ≤ 2 ^ (L_param n + 10) * (2 * (2 ^ E_ov n * n.factorial)) := Nat.mul_le_mul_left _ h2dt
      _ = 2 ^ (E_ov n + 1 + L_param n + 10) * n.factorial := by
          simp only [pow_add, pow_one]; ring
      _ ≤ 2 ^ (82000 * S_param n) * n.factorial :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp_le)
  · intro σ
    have hσ := hcubes σ
    dsimp only at hσ ⊢
    let M_tot := 2 ^ t_param n * Fintype.card (CanonCube n (t_param n) S0)
    let mu := (2 : ℝ) ^ (d_param n + t_param n) * (deg S0 (t_param n) σ : ℝ) / (M_tot : ℝ)
    let A := (Finset.univ.filter (fun x : Fin (d_param n) → Bool =>
      ∃ ε : Fin (t_param n) → Bool, (cubes x).eval ε = σ)).card
    let B := n.choose (hitsMask S0 σ)
    have hM := M_ord_bounds hn S0 h_hit h_tri
    dsimp only at hM
    have h2dt := two_pow_d_add_t_bounds hn
    have h2dtR_l : (2 : ℝ) ^ E_ov n * (n.factorial : ℝ) ≤ (2 : ℝ) ^ (d_param n + t_param n) := by
      exact_mod_cast h2dt.1
    have h2dtR_u : (2 : ℝ) ^ (d_param n + t_param n) ≤ 2 * ((2 : ℝ) ^ E_ov n * (n.factorial : ℝ)) := by
      exact_mod_cast h2dt.2
    have hU := U_fac_le hn
    have hL := L_fac_le hn
    have hdu := deg_cube_upper hn S0 σ h_tri
    have hdl := deg_cube_lower hn S0 σ h_tri
    have hM_tot_pos : (0 : ℝ) < (M_tot : ℝ) := by
      by_contra h0
      have hle : (M_tot : ℝ) ≤ 0 := le_of_not_gt h0
      have h0' : (M_tot : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      have h1 := hM.1
      rw [h0', zero_pow (by norm_num)] at h1
      have hpos : 0 < (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / (L_fac n * (2 : ℝ) ^ (2 * n)) := by
        unfold D0_val L_fac; positivity
      linarith
    have hD0_pos : 0 < D0_val n := by unfold D0_val; positivity
    have h4n : ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3 ≤
        (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 := by
      have hlt : n + 1 < 2 ^ L0 n := by
        have := n_add_two_lt_two_pow_L0 n; omega
      have h4_le : 4 * (n + 1) ^ 2 ≤ 2 ^ (3 * L0 n) := by
        have h1 : n + 1 ≤ 2 ^ L0 n := by omega
        have h2 : (n + 1) ^ 2 ≤ 2 ^ (2 * L0 n) := by
          calc (n + 1) ^ 2 ≤ (2 ^ L0 n) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 2 ^ (2 * L0 n) := by rw [← pow_mul]; ring_nf
        have h4 : 4 ≤ 2 ^ L0 n := by
          have := L0_ge_23 hn
          calc 4 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ L0 n := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 4 * (n + 1) ^ 2 ≤ 2 ^ L0 n * 2 ^ (2 * L0 n) := Nat.mul_le_mul h4 h2
          _ = 2 ^ (3 * L0 n) := by rw [← pow_add]; ring_nf
      have h4R : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * L0 n) := by exact_mod_cast h4_le
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4R 3
      calc ((4 * (n + 1) ^ 2 * n.factorial : ℕ) : ℝ) ^ 3
          = ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ^ 3 * (n.factorial : ℝ) ^ 3 := by push_cast; ring
        _ ≤ ((2 : ℝ) ^ (3 * L0 n)) ^ 3 * (n.factorial : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 := by rw [← pow_mul]; ring_nf
    have hL0_le : L0 n ≤ S_param n := by
      have := L0_sq_le_S_param hn; have := L0_ge_23 hn; nlinarith
    have hS_pos : 1 ≤ S_param n := by unfold S_param; omega
    have h_low_R : (2 : ℝ) ^ (2 * n) ≤ (A : ℝ) ^ 3 * (B : ℝ) ^ 2 := by
      have hA_ge : mu / 2 ≤ (A : ℝ) := hσ.1
      have hmu_nn : 0 ≤ mu := by dsimp only [mu]; positivity
      have hA3 : (mu / 2) ^ 3 ≤ (A : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hA_ge 3
      have hM_u' : (M_tot : ℝ) ^ 3 ≤
          (2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 * (2 : ℝ) ^ (8000 * S_param n) / (2 : ℝ) ^ (2 * n) := by
        refine hM.2.trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right h4n (by positivity)) hU (by unfold U_fac; positivity) (by positivity)
      have h2dt3 : (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 := by
        have h3 := pow_le_pow_left₀ (by positivity) h2dtR_l 3
        calc (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3
            = ((2 : ℝ) ^ E_ov n * (n.factorial : ℝ)) ^ 3 := by
              rw [mul_pow, ← pow_mul, mul_comm (E_ov n) 3]
          _ ≤ ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 := h3
      have hpow_ge : 3 + 28000 * S_param n + 8000 * S_param n + 9 * L0 n ≤ 3 * E_ov n := by
        unfold E_ov; omega
      have hB2_nn : 0 ≤ (B : ℝ) ^ 2 := by positivity
      calc (2 : ℝ) ^ (2 * n)
          ≤ (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (3 * E_ov n - (3 + 28000 * S_param n + 8000 * S_param n + 9 * L0 n)) :=
            le_mul_of_one_le_right (pow_nonneg (by norm_num) _) (one_le_pow₀ (by norm_num))
        _ = (1 / 8) * ((2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3) * ((D0_val n) ^ 3 / (2 : ℝ) ^ (28000 * S_param n)) /
              ((2 : ℝ) ^ (9 * L0 n) * (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 * (2 : ℝ) ^ (8000 * S_param n) / (2 : ℝ) ^ (2 * n)) := by
            have hsub : 3 * E_ov n = 3 + 28000 * S_param n + 8000 * S_param n + 9 * L0 n +
                (3 * E_ov n - (3 + 28000 * S_param n + 8000 * S_param n + 9 * L0 n)) := by omega
            conv_rhs => rw [hsub]
            exact alg_pow_cancel_low (3 * E_ov n - (3 + 28000 * S_param n + 8000 * S_param n + 9 * L0 n))
              (28000 * S_param n) (8000 * S_param n) (9 * L0 n) (2 * n)
              ((n.factorial : ℝ) ^ 3) ((D0_val n) ^ 3) ((2 : ℝ) ^ (2 * n))
              (by positivity) (by positivity) (by positivity)
        _ ≤ (1 / 8) * ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 * ((D0_val n) ^ 3 / L_fac n) / (M_tot : ℝ) ^ 3 := by
            have hD0_nn : 0 ≤ D0_val n := hD0_pos.le
            have hL_pos : 0 < L_fac n := by unfold L_fac; positivity
            refine div_le_div₀ (by positivity) ?_ (by positivity) hM_u'
            refine mul_le_mul (mul_le_mul_of_nonneg_left h2dt3 (by positivity))
              (div_le_div_of_nonneg_left (by positivity) hL_pos hL)
              (by positivity) (by positivity)
        _ ≤ (1 / 8) * ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 * ((deg S0 (t_param n) σ : ℝ) ^ 3 * (B : ℝ) ^ 2) / (M_tot : ℝ) ^ 3 := by
            have hL_pos : 0 < L_fac n := by unfold L_fac; positivity
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            rw [div_le_iff₀ hL_pos]
            linarith [hdl]
        _ = (mu / 2) ^ 3 * (B : ℝ) ^ 2 := by dsimp only [mu]; ring
        _ ≤ (A : ℝ) ^ 3 * (B : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hA3 hB2_nn
    have h_up_R : (A : ℝ) ^ 3 * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n + 82000 * S_param n) := by
      have hA_le : (A : ℝ) ≤ 2 * mu := hσ.2
      have hA3 : (A : ℝ) ^ 3 ≤ (2 * mu) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 3
      have h2dt3 : ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 ≤ 8 * (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3 := by
        have h3 := pow_le_pow_left₀ (by positivity) h2dtR_u 3
        calc ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3
            ≤ (2 * ((2 : ℝ) ^ E_ov n * (n.factorial : ℝ))) ^ 3 := h3
          _ = 8 * (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3 := by rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
      have hM_l' : (n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / ((2 : ℝ) ^ (28000 * S_param n) * (2 : ℝ) ^ (2 * n)) ≤ (M_tot : ℝ) ^ 3 := by
        refine le_trans ?_ hM.1
        exact div_le_div_of_nonneg_left (by positivity) (by unfold L_fac; positivity) (mul_le_mul_of_nonneg_right hL (by positivity))
      have hpow_le : 6 + 3 * E_ov n + 8000 * S_param n + 28000 * S_param n ≤ 82000 * S_param n := by
        unfold E_ov; omega
      calc (A : ℝ) ^ 3 * (B : ℝ) ^ 2
          ≤ (2 * mu) ^ 3 * (B : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hA3 (by positivity)
        _ = 8 * ((2 : ℝ) ^ (d_param n + t_param n)) ^ 3 * ((deg S0 (t_param n) σ : ℝ) ^ 3 * (B : ℝ) ^ 2) / (M_tot : ℝ) ^ 3 := by
            dsimp only [mu]; ring
        _ ≤ 8 * (8 * (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3) * (U_fac n * (D0_val n) ^ 3) / (M_tot : ℝ) ^ 3 := by
            refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2dt3 (by norm_num)) hdu
              (by positivity) (by positivity)) (by positivity)
        _ ≤ 8 * (8 * (2 : ℝ) ^ (3 * E_ov n) * (n.factorial : ℝ) ^ 3) * ((2 : ℝ) ^ (8000 * S_param n) * (D0_val n) ^ 3) /
              ((n.factorial : ℝ) ^ 3 * (D0_val n) ^ 3 / ((2 : ℝ) ^ (28000 * S_param n) * (2 : ℝ) ^ (2 * n))) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU (by positivity)) (by positivity))
              (by positivity) hM_l'
        _ = (2 : ℝ) ^ (2 * n + (6 + 3 * E_ov n + 8000 * S_param n + 28000 * S_param n)) := by
            exact alg_pow_cancel_up (3 * E_ov n) (8000 * S_param n) (28000 * S_param n) (2 * n)
              ((n.factorial : ℝ) ^ 3) ((D0_val n) ^ 3) ((2 : ℝ) ^ (2 * n))
              (by positivity) (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (2 * n + 82000 * S_param n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hA_pos : 0 < A := by
      by_contra hA0
      have hA0' : A = 0 := by omega
      rw [hA0', Nat.cast_zero, zero_pow (by norm_num), zero_mul] at h_low_R
      exact absurd h_low_R (not_le_of_gt (pow_pos (by norm_num) _))
    refine ⟨hA_pos, ?_, ?_⟩
    · exact_mod_cast h_low_R
    · exact_mod_cast h_up_R

def CanonCube.toCubeData {n t : ℕ} {S0 : Fin n → Fin n → Bool}
    (Q : CanonCube n t S0) : PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData n t S0 where
  base := Q.base
  i0 := Q.i0
  i1 := Q.i1
  i2 := Q.i2
  dir := fun _ => true
  distinct := Q.distinct
  disjoint := Q.disjoint
  shore_base := Q.shore_base
  shore_rot := Q.shore_rot

lemma CanonCube.toCubeData_eval {n t : ℕ} {S0 : Fin n → Fin n → Bool}
    (Q : CanonCube n t S0) (ε : Fin t → Bool) :
    Q.toCubeData.eval ε = Q.eval ε := by
  have hcyc : ∀ k, Q.toCubeData.cyc ε k = cycRaw Q.i0 Q.i1 Q.i2 ε k := fun k => by
    simp only [PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData.cyc, cycRaw, CanonCube.toCubeData]
  simp only [PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData.eval,
    PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData.evalList,
    CanonCube.eval, evalListRaw]
  have hmap : List.map (Q.toCubeData.cyc ε) (List.finRange t) =
      List.map (cycRaw Q.i0 Q.i1 Q.i2 ε) (List.finRange t) :=
    List.map_congr_left (fun k _ => hcyc k)
  rw [hmap]
  rfl

end PEqualNP.Outside.L_pcx_562_aux.p566.CubeCounting

namespace PEqualNP.Outside.L_pcx_562_aux.p566.Main

open scoped Classical

theorem main_body :
    ∃ K : Nat, ∀ n : Nat,
      let V := Fin n
      let Port := Option (V × V)
      let E := K * (1 + Nat.sqrt ((n + 1) * (1 + Nat.log 2 (n + 2))))
      ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
        (p : Port ↪ Fin N) (D S : Finset (Fin N)),
        (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ z, p z ∉ D) ∧
        (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
        2 ^ (D.card + (n + 1) / 3) ≤ 2 ^ E * n.factorial ∧
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
        let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
          (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
        let hits := fun (σ : Equiv.Perm V) => (Finset.univ.filter
          (fun i : V => p (some (i, σ i)) ∈ S)).card
        (∀ C, opt C → ∃ σ, reads C σ) ∧
        (∀ h : Nat, 2 ^ n * (Finset.univ.filter (fun σ : Equiv.Perm V => hits σ = h)).card ≤
          4 * (n + 1) * n.factorial * n.choose h) ∧
        ∀ σ : Equiv.Perm V,
          let A := Finset.univ.filter (fun C => opt C ∧ reads C σ)
          let B := n.choose (hits σ)
          0 < A.card ∧ (∀ C ∈ A, ∀ U ∈ A, C ∩ D = U ∩ D → C = U) ∧
          2 ^ (2 * n) ≤ 2 ^ E * A.card ^ 3 * B ^ 2 ∧ A.card ^ 3 * B ^ 2 ≤ 2 ^ (2 * n + E) := by
  refine ⟨2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0, fun n => ?_⟩
  let S_n := 1 + Nat.sqrt ((n + 1) * (1 + Nat.log 2 (n + 2)))
  let E := 2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 * S_n
  have hS_pos : 1 ≤ S_n := Nat.le_add_right 1 _
  obtain ⟨S0, h_hit, h_tri⟩ := PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.exists_good_mask n
  by_cases hn : PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 ≤ n
  · obtain ⟨d, t, cubes, hd_bound, hσ_bounds⟩ :=
      PEqualNP.Outside.L_pcx_562_aux.p566.CubeCounting.exists_cubes_large_n hn S0 h_hit (h_tri hn)
    obtain ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, hDcard, hpS, hopt_reads, hA_spec⟩ :=
      PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.host_spec n d t S0 (fun x => (cubes x).toCubeData)
    have h_hits_eq : ∀ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun i : Fin n => p (some (i, σ i)) ∈ S)).card =
          PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ := by
      intro σ
      unfold PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpS i (σ i)
    have h82_le_E : 82000 * PEqualNP.Outside.L_pcx_562_aux.p566.CubeCounting.S_param n ≤ E := by
      have hn0_val : PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 = 2 ^ 22 := rfl
      have hK : 82000 ≤ 2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 := by
        rw [hn0_val]; norm_num
      change 82000 * S_n ≤ 2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 * S_n
      exact Nat.mul_le_mul_right S_n hK
    refine ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, ?_, hopt_reads, ?_, ?_⟩
    · rw [hDcard]
      calc 2 ^ (d + (n + 1) / 3)
          ≤ 2 ^ (82000 * PEqualNP.Outside.L_pcx_562_aux.p566.CubeCounting.S_param n) * n.factorial := hd_bound
        _ ≤ 2 ^ E * n.factorial := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h82_le_E)
    · intro h
      have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun i : Fin n => p (some (i, σ i)) ∈ S)).card = h)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ = h)).card := by
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_hits_eq σ]
      rw [hcard_eq]
      exact h_hit h
    · intro σ
      have hA_eq : (Finset.univ.filter (fun C : Finset (Fin N) =>
          ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
          ((∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)))).card =
          (Finset.univ.filter (fun x : Fin d → Bool => ∃ ε : Fin t → Bool, (cubes x).eval ε = σ)).card := by
        rw [(hA_spec σ).2]
        congr 1
      have hσ_b := hσ_bounds σ
      dsimp only at hσ_b ⊢
      rw [hA_eq, h_hits_eq σ]
      refine ⟨hσ_b.1, (hA_spec σ).1, ?_, ?_⟩
      · rw [mul_assoc]
        exact le_trans hσ_b.2.1 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos E))
      · exact le_trans hσ_b.2.2 (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left h82_le_E (2 * n)))
  · let d := Nat.clog 2 n.factorial
    have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
    have hfac_le : n.factorial ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) n.factorial
    have h2d_le : 2 ^ d ≤ 2 * n.factorial := by
      cases hd : d with
      | zero => omega
      | succ d' =>
        have hlt : d' < Nat.clog 2 n.factorial := by change d' < d; omega
        have hpow_lt : 2 ^ d' < n.factorial := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
        rw [pow_succ']
        omega
    let eX : (Fin d → Bool) ≃ Fin (2 ^ d) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_bool, Fintype.card_fin])
    let eP : Equiv.Perm (Fin n) ≃ Fin n.factorial :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_perm, Fintype.card_fin])
    let φ : (Fin d → Bool) → Equiv.Perm (Fin n) :=
      fun x => eP.symm ⟨(eX x).1 % n.factorial, Nat.mod_lt _ hfac_pos⟩
    let cubes : (Fin d → Bool) → PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData n 0 S0 :=
      fun x =>
        { base := φ x
          i0 := Fin.elim0
          i1 := Fin.elim0
          i2 := Fin.elim0
          dir := Fin.elim0
          distinct := fun k => Fin.elim0 k
          disjoint := fun k1 => Fin.elim0 k1
          shore_base := fun k => Fin.elim0 k
          shore_rot := fun k => Fin.elim0 k }
    have heval0 : ∀ (x : Fin d → Bool) (ε : Fin 0 → Bool), (cubes x).eval ε = φ x := by
      intro x ε
      simp [PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData.eval,
        PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.CubeData.evalList, cubes]
    obtain ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, hDcard, hpS, hopt_reads, hA_spec⟩ :=
      PEqualNP.Outside.L_pcx_562_aux.p566.GraphGadget.host_spec n d 0 S0 cubes
    have h_hits_eq : ∀ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun i : Fin n => p (some (i, σ i)) ∈ S)).card =
          PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ := by
      intro σ
      unfold PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpS i (σ i)
    have hn_lt : n < PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 := Nat.lt_of_not_le hn
    have hK_le_E : 2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 ≤ E :=
      Nat.le_mul_of_pos_right _ hS_pos
    have hn0_pos : 3 ≤ 2 * PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 := by
      have : PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.n0 = 2 ^ 22 := rfl
      omega
    refine ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, ?_, hopt_reads, ?_, ?_⟩
    · rw [hDcard]
      have hexp : (n + 1) / 3 + 1 ≤ E := by omega
      calc 2 ^ (d + (n + 1) / 3)
          = 2 ^ ((n + 1) / 3) * 2 ^ d := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ ((n + 1) / 3) * (2 * n.factorial) := Nat.mul_le_mul_left _ h2d_le
        _ = 2 ^ ((n + 1) / 3 + 1) * n.factorial := by rw [pow_succ']; ring
        _ ≤ 2 ^ E * n.factorial := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp)
    · intro h
      have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun i : Fin n => p (some (i, σ i)) ∈ S)).card = h)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ = h)).card := by
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_hits_eq σ]
      rw [hcard_eq]
      exact h_hit h
    · intro σ
      let Fσ := Finset.univ.filter (fun x : Fin d → Bool => φ x = σ)
      have hA_eq : (Finset.univ.filter (fun C : Finset (Fin N) =>
          ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
          ((∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)))).card =
          Fσ.card := by
        rw [(hA_spec σ).2]
        congr 1
        ext x
        simp only [Fσ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ε, hε⟩
          rw [heval0] at hε; exact hε
        · intro hx
          exact ⟨Fin.elim0, by rw [heval0]; exact hx⟩
      let k := (eP σ).1
      have hk_lt_fac : k < n.factorial := (eP σ).2
      have hk_lt_2d : k < 2 ^ d := lt_of_lt_of_le hk_lt_fac hfac_le
      have hFσ_pos : 0 < Fσ.card := by
        refine Finset.card_pos.mpr ⟨eX.symm ⟨k, hk_lt_2d⟩, ?_⟩
        simp only [Fσ, Finset.mem_filter, Finset.mem_univ, true_and, φ, Equiv.apply_symm_apply]
        simp only [Nat.mod_eq_of_lt hk_lt_fac]
        exact eP.symm_apply_apply σ
      have hFσ_le_two : Fσ.card ≤ 2 := by
        let S2 : Finset (Fin d → Bool) :=
          {eX.symm ⟨k, hk_lt_2d⟩} ∪
            (if h2 : k + n.factorial < 2 ^ d then {eX.symm ⟨k + n.factorial, h2⟩} else ∅)
        have hsub : Fσ ⊆ S2 := by
          intro x hx
          simp only [Fσ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hmod_eq : (eX x).1 % n.factorial = k := by
            have h1 : (⟨(eX x).1 % n.factorial, Nat.mod_lt _ hfac_pos⟩ : Fin n.factorial) = eP σ := by
              exact eP.symm.injective (hx.trans (eP.symm_apply_apply σ).symm)
            exact congrArg Fin.val h1
          have hdiv_lt : (eX x).1 / n.factorial < 2 := by
            have hdiv_mul : n.factorial * ((eX x).1 / n.factorial) ≤ (eX x).1 := Nat.mul_div_le _ _
            have hlt2d : (eX x).1 < 2 ^ d := (eX x).2
            nlinarith
          have hcases : (eX x).1 = k ∨ (eX x).1 = k + n.factorial := by
            have hdm := Nat.div_add_mod (eX x).1 n.factorial
            interval_cases hq : (eX x).1 / n.factorial
            · rw [mul_zero, zero_add, hmod_eq] at hdm; left; exact hdm.symm
            · rw [mul_one, hmod_eq] at hdm; right; rw [← hdm, add_comm]
          rcases hcases with h1 | h2
          · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr ?_)
            exact eX.injective (Fin.ext (by simp [h1]))
          · refine Finset.mem_union_right _ ?_
            have h2d : k + n.factorial < 2 ^ d := by rw [← h2]; exact (eX x).2
            rw [dif_pos h2d, Finset.mem_singleton]
            exact eX.injective (Fin.ext (by simp [h2]))
        have hS2_card : S2.card ≤ 2 := by
          dsimp only [S2]
          split_ifs with h2
          · exact (Finset.card_union_le _ _).trans (by simp)
          · exact (Finset.card_union_le _ _).trans (by simp)
        exact le_trans (Finset.card_le_card hsub) hS2_card
      have hhits_le_n : PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ ≤ n := by
        unfold PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => S0 i (σ i) = true))
      have hB_pos : 0 < n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ) :=
        Nat.choose_pos hhits_le_n
      have hB_le : n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ) ≤ 2 ^ n := by
        rw [← Nat.sum_range_choose n]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hhits_le_n))
      dsimp only
      refine ⟨?_, (hA_spec σ).1, ?_, ?_⟩
      · rw [hA_eq]; exact hFσ_pos
      · rw [hA_eq, h_hits_eq σ]
        have h2n_le_E : 2 * n ≤ E := by omega
        calc 2 ^ (2 * n)
            ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) h2n_le_E
          _ ≤ 2 ^ E * Fσ.card ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hFσ_pos 3)
          _ ≤ 2 ^ E * Fσ.card ^ 3 * (n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ)) ^ 2 :=
              Nat.le_mul_of_pos_right _ (pow_pos hB_pos 2)
      · rw [hA_eq, h_hits_eq σ]
        have hA3 : Fσ.card ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hFσ_le_two 3
        have hB2 : (n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ)) ^ 2 ≤ 2 ^ (2 * n) := by
          calc (n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ)) ^ 2
              ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hB_le 2
            _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
        calc Fσ.card ^ 3 * (n.choose (PEqualNP.Outside.L_pcx_562_aux.p566.Concentration.hitsMask S0 σ)) ^ 2
            ≤ 2 ^ 3 * 2 ^ (2 * n) := Nat.mul_le_mul hA3 hB2
          _ = 2 ^ (2 * n + 3) := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ (2 * n + E) := Nat.pow_le_pow_right (by norm_num) (by omega)

end PEqualNP.Outside.L_pcx_562_aux.p566.Main

namespace PEqualNP.Outside.L_pcx_562_aux.p566top

theorem main : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∃ K : Nat, ∀ n : Nat,
  let V := Fin n
  let Port := Option (V × V)
  let E := K * (1 + Nat.sqrt ((n+1) * (1 + Nat.log 2 (n+2))))
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Port ↪ Fin N) (D S : Finset (Fin N)),
    (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ z, p z ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    2^(D.card+(n+1)/3) ≤ 2^E*n.factorial ∧
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
    let hits := fun (σ : Equiv.Perm V) => (Finset.univ.filter
      (fun i : V => p (some (i,σ i)) ∈ S)).card
    (∀ C, opt C → ∃ σ, reads C σ) ∧
    (∀ h : Nat, 2^n * (Finset.univ.filter (fun σ : Equiv.Perm V => hits σ = h)).card ≤
      4*(n+1)*n.factorial*n.choose h) ∧
    ∀ σ : Equiv.Perm V,
      let A := Finset.univ.filter (fun C => opt C ∧ reads C σ)
      let B := n.choose (hits σ)
      0 < A.card ∧ (∀ C ∈ A, ∀ U ∈ A, C ∩ D = U ∩ D → C = U) ∧
      2^(2*n) ≤ 2^E * A.card^3 * B^2 ∧ A.card^3 * B^2 ≤ 2^(2*n+E)) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  obtain ⟨K, hK⟩ := PEqualNP.Outside.L_pcx_562_aux.p566.Main.main_body
  refine ⟨K, fun n => ?_⟩
  obtain ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, hD, hopt, hhit, hσ⟩ := hK n
  have hsign_eq : ∀ σ : Equiv.Perm (Fin n),
      @Equiv.Perm.sign (Fin n) (instDecidableEqFin n) (Fin.fintype n) σ =
        Equiv.Perm.sign σ := fun σ => by
    let f : DecidableEq (Fin n) → Equiv.Perm (Fin n) → ℤˣ :=
      fun d => @Equiv.Perm.sign (Fin n) d (Fin.fintype n)
    exact congrFun (congrArg f (Subsingleton.elim _ _)) σ
  refine ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, hD, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨σ, h1, h2⟩ := hopt C hC
    exact ⟨σ, h1, by rwa [← hsign_eq σ]⟩
  · intro h
    have hh := hhit h
    dsimp only at hh ⊢
    refine le_trans (le_of_eq (congrArg (fun m => 2 ^ n * m) (congrArg Finset.card ?_))) hh
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply iff_of_eq
    congr 1; congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro σ
    obtain ⟨h1, h2, h3, h4⟩ := hσ σ
    dsimp only at h1 h2 h3 h4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine lt_of_lt_of_eq h1 (congrArg Finset.card ?_)
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign_eq σ]
    · intro C hC U hU hCD
      refine h2 C ?_ U ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
        refine ⟨hC.1, hC.2.1, ?_⟩; rw [hsign_eq σ]; exact hC.2.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
        refine ⟨hU.1, hU.2.1, ?_⟩; rw [hsign_eq σ]; exact hU.2.2
      · ext v
        have hv := Finset.ext_iff.mp hCD v
        simpa only [Finset.mem_inter] using hv
    · refine le_trans h3 (le_of_eq ?_)
      congr 1
      · congr 2; congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign_eq σ]
      · congr 2; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · refine le_trans (le_of_eq ?_) h4
      congr 1
      · congr 2; ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign_eq σ]
      · congr 2; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end PEqualNP.Outside.L_pcx_562_aux.p566top

namespace PEqualNP.Outside.L_pcx_562_aux.mix
open Finset
open scoped BigOperators

section Mixing
variable {α : Type*} [Fintype α] [DecidableEq α]

def mix (s a b : Finset α) : Finset α :=
  ((a ∩ b) ∩ s) ∪ ((a ∪ b) \ s)

theorem mem_mix {s a b : Finset α} {u : α} :
    u ∈ mix s a b ↔ (if u ∈ s then u ∈ a ∧ u ∈ b else u ∈ a ∨ u ∈ b) := by
  by_cases h : u ∈ s <;> simp [mix,h]

theorem fixed_mem {s a b : Finset α} {u : α} (h : u ∈ a ↔ u ∈ b) :
    u ∈ mix s a b ↔ u ∈ a := by
  by_cases hs : u ∈ s <;> simp [mem_mix,hs,h]

def Covers (g : Finset (α × α)) (c : Finset α) : Prop :=
  ∀ e ∈ g, e.1 ∈ c ∨ e.2 ∈ c

theorem mix_covers (g : Finset (α × α)) (d s a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : ∀ u ∈ d, u ∈ a ↔ u ∈ b) (ha : Covers g a) (hb : Covers g b) :
    Covers g (mix s a b) := by
  intro e he
  have aa := ha e he
  have bb := hb e he
  rw [mem_mix,mem_mix]
  by_cases hx : e.1 ∈ d
  · have h := fixed _ hx
    split_ifs <;> tauto
  by_cases hy : e.2 ∈ d
  · have h := fixed _ hy
    split_ifs <;> tauto
  have h := bip e he hx hy
  split_ifs <;> tauto

theorem mix_weight (s a b : Finset α) (w : α → Nat) :
    (mix s a b).sum w + (mix (univ \ s) a b).sum w = a.sum w + b.sum w := by
  classical
  have expand (t : Finset α) : t.sum w = ∑ i : α, (if i ∈ t then w i else 0) := by
    simp [← Finset.sum_filter]
  rw [expand (mix s a b),expand (mix (univ \ s) a b),expand a,expand b]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [mem_mix,hs,ha,hb]

def Selected (g : Finset (α × α)) (w : α → Nat) (inc exc c : Finset α) : Prop :=
  Covers g c ∧ (∀ b, Covers g b → c.sum w ≤ b.sum w) ∧ inc ⊆ c ∧ Disjoint exc c

theorem selected_mix (g : Finset (α × α)) (w : α → Nat) (d s inc exc a b : Finset α)
    (bip : ∀ e ∈ g, e.1 ∉ d → e.2 ∉ d → (e.1 ∈ s ↔ e.2 ∉ s))
    (fixed : a ∩ d = b ∩ d) (ha : Selected g w inc exc a) (hb : Selected g w inc exc b) :
    Selected g w inc exc (mix s a b) ∧ mix s a b ∩ d = a ∩ d := by
  classical
  have eq (u) (hu : u ∈ d) : u ∈ a ↔ u ∈ b := by
    simpa [hu] using Finset.ext_iff.mp fixed u
  have hc := mix_covers g d s a b bip eq ha.1 hb.1
  have hd := mix_covers g d (univ \ s) a b (by
    intro e he hx hy
    have h := bip e he hx hy
    simp only [mem_sdiff,mem_univ,true_and,not_not]
    tauto) eq ha.1 hb.1
  have sum := mix_weight s a b w
  have ma := ha.2.1 _ hc
  have mb := hb.2.1 _ hd
  refine ⟨⟨hc,?_,?_,?_⟩,?_⟩
  · intro c h
    have bound := ha.2.1 c h
    omega
  · intro u hu
    have x := ha.2.2.1 hu
    have y := hb.2.2.1 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · rw [Finset.disjoint_left]
    intro u hu
    have x := Finset.disjoint_left.mp ha.2.2.2 hu
    have y := Finset.disjoint_left.mp hb.2.2.2 hu
    rw [mem_mix]
    split_ifs <;> tauto
  · ext u
    by_cases hu : u ∈ d
    · simp [hu,fixed_mem (s := s) (eq u hu)]
    · simp [hu]
end Mixing

def Reads {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    (p : Option (V × V) → α) (a : Finset α) (f : Equiv.Perm V) : Prop :=
  (∀ i j, p (some (i,j)) ∈ a ↔ f i = j) ∧ (p none ∈ a ↔ Equiv.Perm.sign f = -1)

theorem read_unique {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    {p : Option (V × V) → α} {a : Finset α} {f g : Equiv.Perm V}
    (hf : Reads p a f) (hg : Reads p a g) : f = g := by
  ext i
  exact (hf.1 i (g i)).mp ((hg.1 i (g i)).mpr rfl)


theorem port_mem {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (p : Option (V × V) → α) (C : Finset α) (z : Option (V × V)) :
    z ∈ (Finset.univ.filter (fun z => p z ∈ C)) ↔ p z ∈ C := by
  simp

theorem pow_cancel (a d k x : ℕ) (h1 : 2 ^ (a + k) ≤ x) (h2 : x ≤ 2 ^ (d + k)) : a ≤ d := by
  have h := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans h2)
  omega

theorem lower {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (d : ℕ) (g : Finset (α × α)) (w : α → ℕ) (p : Option (V × V) → α)
    (D S I O : Finset α) (hD : D.card ≤ d)
    (bip : ∀ e ∈ g, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hleg : ∀ C, Selected g w I O C → ∃ σ, Reads p C σ)
    (hall : ∀ σ : Equiv.Perm V, ∃ C, Selected g w I O C ∧ Reads p C σ) :
    (Fintype.card V).factorial ≤ 2 ^ (d + (Fintype.card V + 1) / 3) := by
  classical
  let port : Finset α → Finset (Option (V × V)) := fun C => Finset.univ.filter (fun z => p z ∈ C)
  have hport : ∀ C z, z ∈ port C ↔ p z ∈ C := fun C z => port_mem p C z
  let P : Finset (Option (V × V)) := port S
  let F : Finset α → Finset (Finset (Option (V × V))) := fun Z =>
    (Finset.univ.filter (fun C => Selected g w I O C ∧ C ∩ D = Z)).image port
  have hF : ∀ Z X, X ∈ F Z ↔ ∃ C, (Selected g w I O C ∧ C ∩ D = Z) ∧ port C = X := by
    intro Z X
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have bip' : ∀ e ∈ g, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ univ \ S ↔ e.2 ∉ univ \ S) := by
    intro e he hx hy
    have h := bip e he hx hy
    simp only [mem_sdiff, mem_univ, true_and, not_not]
    tauto
  have hbound : ∀ Z, (F Z).card ≤ 2 ^ ((Fintype.card V + 1) / 3) := by
    intro Z
    apply PEqualNP.Outside.L_pcx_562_aux.p553.sign_upper_bound P (F Z)
    · intro X hX
      obtain ⟨C, ⟨hC, -⟩, rfl⟩ := (hF Z X).mp hX
      obtain ⟨σ, h1, h2⟩ := hleg C hC
      refine ⟨σ, fun i j => ?_, ?_⟩
      · rw [hport]; exact h1 i j
      · rw [hport]; exact h2
    · intro X hX Y hY
      obtain ⟨a, ⟨ha, haZ⟩, rfl⟩ := (hF Z X).mp hX
      obtain ⟨b, ⟨hb, hbZ⟩, rfl⟩ := (hF Z Y).mp hY
      have fixed : a ∩ D = b ∩ D := haZ.trans hbZ.symm
      obtain ⟨m1, e1⟩ := selected_mix g w D (univ \ S) I O a b bip' fixed ha hb
      obtain ⟨m2, e2⟩ := selected_mix g w D S I O a b bip fixed ha hb
      constructor
      · refine (hF Z _).mpr ⟨mix (univ \ S) a b, ⟨m1, e1.trans haZ⟩, ?_⟩
        ext z
        simp only [hport, P, mem_mix, mem_sdiff, mem_univ, true_and, mem_union, mem_inter]
        by_cases hs : p z ∈ S <;> simp [hs]
      · refine (hF Z _).mpr ⟨mix S a b, ⟨m2, e2.trans haZ⟩, ?_⟩
        ext z
        simp only [hport, P, mem_mix, mem_sdiff, mem_union, mem_inter]
        by_cases hs : p z ∈ S <;> simp [hs]
  choose c hc using hall
  let f : Equiv.Perm V → Finset (Option (V × V)) := fun σ => port (c σ)
  have finj : Function.Injective f := by
    intro σ τ h
    have hτ := (hc τ).2
    refine read_unique (hc σ).2 ⟨fun i j => ?_, ?_⟩
    · rw [← hport, show port (c σ) = port (c τ) from h, hport]; exact hτ.1 i j
    · rw [← hport, show port (c σ) = port (c τ) from h, hport]; exact hτ.2
  have hsub : (Finset.univ : Finset (Equiv.Perm V)).image f ⊆ D.powerset.biUnion F := by
    intro X hX
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hX
    refine Finset.mem_biUnion.mpr ⟨c σ ∩ D, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    exact (hF _ _).mpr ⟨c σ, ⟨(hc σ).1, rfl⟩, rfl⟩
  have h1 : (Fintype.card V).factorial = ((Finset.univ : Finset (Equiv.Perm V)).image f).card := by
    rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_perm]
  have h2 : (D.powerset.biUnion F).card ≤ D.powerset.card * 2 ^ ((Fintype.card V + 1) / 3) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (fun Z _ => hbound Z)).trans ?_
    simp
  rw [h1]
  refine (Finset.card_le_card hsub).trans (h2.trans ?_)
  rw [Finset.card_powerset, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end PEqualNP.Outside.L_pcx_562_aux.mix

theorem PEqualNP.Outside.L_pcx_562 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∃ K : Nat, ∀ n d : Nat,
  let V := Fin n
  let Port := Option (V × V)
  let E := K * (1 + Nat.sqrt ((n+1) * (1 + Nat.log 2 (n+2))))
  let k := (n+1)/3
  let host := fun (strict : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧
        (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ ∀ e ∈ G, e.1 < e.2) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧
        (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Equiv.Perm V, ∃ C, sel C ∧ reads C σ
  (host false → n.factorial ≤ 2^(d+k)) ∧
    (2^E * n.factorial ≤ 2^(d+k) → host true)) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  obtain ⟨K, hK⟩ := PEqualNP.Outside.L_pcx_562_aux.p566top.main
  refine ⟨K, fun n d => ?_⟩
  dsimp only
  constructor
  · rintro ⟨N, G, w, p, D, S, I, O, hD, hbip, -, hleg, hall⟩
    have h := PEqualNP.Outside.L_pcx_562_aux.mix.lower (V := Fin n) d G w p D S I O hD hbip hleg hall
    rw [Fintype.card_fin] at h
    exact h
  · intro h
    obtain ⟨N, G, w, p, D, S, hw, hG, hpD, hbip, hDc, hopt, -, hσ⟩ := hK n
    refine ⟨N, G, w, p, D, S, ∅, ∅,
      PEqualNP.Outside.L_pcx_562_aux.mix.pow_cancel _ _ _ _ hDc h, hbip,
      fun _ => ⟨rfl, rfl, p.injective, hpD, hw, hG⟩, ?_, ?_⟩
    · intro C hC
      exact hopt C ⟨hC.1, hC.2.1⟩
    · intro σ
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (hσ σ).1
      have hC' := (Finset.mem_filter.mp hC).2
      exact ⟨C, ⟨hC'.1.1, hC'.1.2, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, hC'.2⟩
