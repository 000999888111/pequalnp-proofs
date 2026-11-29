import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2671

open Matrix

lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (W : Finset α) :
    ∑ Y ∈ W.powerset, (-1 : ℚ) ^ Y.card = if W = ∅ then 1 else 0 := by
  induction W using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro Y hY1 hY2
      rw [Finset.mem_powerset] at hY1
      rw [Finset.mem_image] at hY2
      rcases hY2 with ⟨Z, _, rfl⟩
      exact ha (hY1 (Finset.mem_insert_self a Z))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro Z1 hZ1 Z2 hZ2 heq
      have h1 : a ∉ Z1 := fun h => ha (Finset.mem_powerset.mp hZ1 h)
      have h2 : a ∉ Z2 := fun h => ha (Finset.mem_powerset.mp hZ2 h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have hterm : ∑ Z ∈ s.powerset, (-1 : ℚ) ^ (insert a Z).card =
        - ∑ Z ∈ s.powerset, (-1 : ℚ) ^ Z.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have hna : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
      rw [Finset.card_insert_of_notMem hna, pow_succ]
      ring
    rw [hterm]
    ring

lemma sum_powerset_neg_one_inter_card {α : Type*} [DecidableEq α]
    (U V : Finset α) (hU : 2 ≤ U.card) :
    ∑ Y ∈ U.powerset, (-1 : ℚ) ^ Y.card * ((V ∩ Y).card : ℚ) = 0 := by
  have h1 : ∀ Y : Finset α, ((V ∩ Y).card : ℚ) = ∑ x ∈ V, if x ∈ Y then (1 : ℚ) else 0 := by
    intro Y
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxU : x ∈ U
  · have hfilt : U.powerset.filter (fun Y => x ∈ Y) = (U.erase x).powerset.image (insert x) := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hYU, hxY⟩
        refine ⟨Y.erase x, ?_, Finset.insert_erase hxY⟩
        intro z hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hYU (Finset.mem_erase.mp hz).2⟩
      · rintro ⟨Z, hZ, rfl⟩
        refine ⟨?_, Finset.mem_insert_self x Z⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxU
        · exact Finset.mem_of_mem_erase (hZ hz')
    have hstep : ∑ Y ∈ U.powerset, (-1 : ℚ) ^ Y.card * (if x ∈ Y then (1 : ℚ) else 0) =
        ∑ Y ∈ U.powerset.filter (fun Y => x ∈ Y), (-1 : ℚ) ^ Y.card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ => ?_
      split_ifs <;> ring
    rw [hstep, hfilt]
    have hinj : Set.InjOn (insert x) ((U.erase x).powerset : Set (Finset α)) := by
      intro Z1 hZ1 Z2 hZ2 heq
      have h1' : x ∉ Z1 := fun h => (Finset.notMem_erase x U) (Finset.mem_powerset.mp hZ1 h)
      have h2' : x ∉ Z2 := fun h => (Finset.notMem_erase x U) (Finset.mem_powerset.mp hZ2 h)
      have := congrArg (fun t => t.erase x) heq
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
    rw [Finset.sum_image hinj]
    have hterm : ∑ Z ∈ (U.erase x).powerset, (-1 : ℚ) ^ (insert x Z).card =
        - ∑ Z ∈ (U.erase x).powerset, (-1 : ℚ) ^ Z.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have hnx : x ∉ Z := fun h => (Finset.notMem_erase x U) (Finset.mem_powerset.mp hZ h)
      rw [Finset.card_insert_of_notMem hnx, pow_succ]
      ring
    rw [hterm, sum_powerset_neg_one]
    have hne : U.erase x ≠ ∅ := by
      intro hemp
      have hc := Finset.card_erase_of_mem hxU
      rw [hemp, Finset.card_empty] at hc
      omega
    rw [if_neg hne, neg_zero]
  · refine Finset.sum_eq_zero fun Y hY => ?_
    have hxY : x ∉ Y := fun h => hxU (Finset.mem_powerset.mp hY h)
    rw [if_neg hxY, mul_zero]

lemma sum_powerset_neg_one_atom_multi {α : Type*} [DecidableEq α]
    (U V : Finset α) (hU : 2 ≤ U.card) :
    ∑ Y ∈ U.powerset, (-1 : ℚ) ^ Y.card * (((V ∩ Y).card - 1 : ℕ) : ℚ) =
      if U ⊆ V then 1 else 0 := by
  have hterm : ∀ Y : Finset α,
      (((V ∩ Y).card - 1 : ℕ) : ℚ) =
        ((V ∩ Y).card : ℚ) - 1 + (if V ∩ Y = ∅ then (1 : ℚ) else 0) := by
    intro Y
    by_cases h : V ∩ Y = ∅
    · simp [h]
    · have hpos : 1 ≤ (V ∩ Y).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      rw [if_neg h, add_zero, Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hterm, mul_add, mul_sub, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_powerset_neg_one_inter_card U V hU, sum_powerset_neg_one U]
  have hUne : U ≠ ∅ := by
    intro hemp
    rw [hemp, Finset.card_empty] at hU
    omega
  rw [if_neg hUne, sub_zero, zero_add]
  have hfilt : U.powerset.filter (fun Y => V ∩ Y = ∅) = (U \ V).powerset := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, Finset.disjoint_left]
    constructor
    · rintro ⟨hYU, hVY⟩
      refine ⟨hYU, fun x hxY hxV => ?_⟩
      have : x ∈ V ∩ Y := Finset.mem_inter.mpr ⟨hxV, hxY⟩
      rw [hVY] at this
      exact Finset.notMem_empty x this
    · rintro ⟨hYU, hdisj⟩
      refine ⟨hYU, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxV, hxY⟩
      exact hdisj hxY hxV
  have hstep : ∑ Y ∈ U.powerset, (-1 : ℚ) ^ Y.card * (if V ∩ Y = ∅ then (1 : ℚ) else 0) =
      ∑ Y ∈ U.powerset.filter (fun Y => V ∩ Y = ∅), (-1 : ℚ) ^ Y.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs <;> ring
  rw [hstep, hfilt, sum_powerset_neg_one]
  by_cases hsub : U ⊆ V
  · rw [if_pos hsub, if_pos (Finset.sdiff_eq_empty_iff_subset.mpr hsub)]
  · rw [if_neg hsub, if_neg (by rwa [Finset.sdiff_eq_empty_iff_subset])]

lemma atom_linearIndependent {k m : ℕ} (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T) (hT_ne : ∀ j, (T j).Nonempty) :
    LinearIndependent ℚ (fun j : Fin m => fun X : Finset (Fin k) =>
      ((if (T j).card = 1 then ((T j) ∩ X).card else ((T j) ∩ X).card - 1 : ℕ) : ℚ)) := by
  let atom : Fin m → Finset (Fin k) → ℕ :=
    fun j X => if (T j).card = 1 then ((T j) ∩ X).card else ((T j) ∩ X).card - 1
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hsum : ∀ X : Finset (Fin k), ∑ j : Fin m, α j * (atom j X : ℚ) = 0 := by
    intro X
    have h := congrFun hα X
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atom] using h
  have hsing : ∀ j : Fin m, (T j).card = 1 → α j = 0 := by
    intro j hj1
    rcases Finset.card_eq_one.mp hj1 with ⟨i, hTi⟩
    have hX := hsum {i}
    have hsingle : ∑ j' : Fin m, α j' * (atom j' {i} : ℚ) = α j * (atom j {i} : ℚ) := by
      refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)
      have hat : atom j' {i} = 0 := by
        dsimp only [atom]
        by_cases hc : (T j').card = 1
        · rw [if_pos hc]
          rcases Finset.card_eq_one.mp hc with ⟨i', hTi'⟩
          have hii' : i' ≠ i := by
            intro heq
            apply hne
            apply hT_inj
            rw [hTi, hTi', heq]
          rw [hTi']
          have hemp : ({i'} : Finset (Fin k)) ∩ {i} = ∅ := by
            ext x
            simp [hii']
          rw [hemp, Finset.card_empty]
        · rw [if_neg hc]
          have hle : (T j' ∩ {i}).card ≤ 1 := by
            calc (T j' ∩ {i}).card ≤ ({i} : Finset (Fin k)).card :=
                  Finset.card_le_card Finset.inter_subset_right
              _ = 1 := Finset.card_singleton i
          omega
      rw [hat, Nat.cast_zero, mul_zero]
    rw [hsingle] at hX
    have hatj : atom j {i} = 1 := by
      dsimp only [atom]
      rw [if_pos hj1, hTi, Finset.inter_self, Finset.card_singleton]
    rw [hatj, Nat.cast_one, mul_one] at hX
    exact hX
  have hind : ∀ n : ℕ, ∀ j : Fin m, k - (T j).card ≤ n → α j = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      by_cases hj1 : (T j).card = 1
      · exact hsing j hj1
      · have hjge2 : 2 ≤ (T j).card := by
          have hpos : 1 ≤ (T j).card := Finset.card_pos.mpr (hT_ne j)
          omega
        have halt : ∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card *
            (∑ j' : Fin m, α j' * (atom j' Y : ℚ)) = 0 := by
          refine Finset.sum_eq_zero fun Y _ => ?_
          rw [hsum Y, mul_zero]
        have hswap : ∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card *
            (∑ j' : Fin m, α j' * (atom j' Y : ℚ)) =
            ∑ j' : Fin m, α j' * (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j' Y : ℚ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          refine Finset.sum_congr rfl fun Y _ => by ring
        rw [hswap] at halt
        have hsingle : ∑ j' : Fin m, α j' *
            (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j' Y : ℚ)) =
            α j * (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j Y : ℚ)) := by
          refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)
          by_cases hj'1 : (T j').card = 1
          · rw [hsing j' hj'1, zero_mul]
          · have heq_atom : ∀ Y, (atom j' Y : ℚ) = (((T j' ∩ Y).card - 1 : ℕ) : ℚ) := by
              intro Y
              simp [atom, hj'1]
            simp_rw [heq_atom]
            rw [sum_powerset_neg_one_atom_multi (T j) (T j') hjge2]
            have hnsub : ¬ (T j ⊆ T j') := by
              intro hsub
              have hlt : (T j).card < (T j').card :=
                Finset.card_lt_card (lt_of_le_of_ne hsub (fun h => hne (hT_inj h.symm)))
              have hle : (T j').card ≤ k := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (T j')
              omega
            rw [if_neg hnsub, mul_zero]
        rw [hsingle] at halt
        have heq_j : ∀ Y, (atom j Y : ℚ) = (((T j ∩ Y).card - 1 : ℕ) : ℚ) := by
          intro Y
          simp [atom, hj1]
        simp_rw [heq_j] at halt
        rw [sum_powerset_neg_one_atom_multi (T j) (T j) hjge2, if_pos (Finset.Subset.refl _), mul_one] at halt
        exact halt
    | succ n ih =>
      intro j hj
      by_cases hj1 : (T j).card = 1
      · exact hsing j hj1
      · have hjge2 : 2 ≤ (T j).card := by
          have hpos : 1 ≤ (T j).card := Finset.card_pos.mpr (hT_ne j)
          omega
        have halt : ∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card *
            (∑ j' : Fin m, α j' * (atom j' Y : ℚ)) = 0 := by
          refine Finset.sum_eq_zero fun Y _ => ?_
          rw [hsum Y, mul_zero]
        have hswap : ∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card *
            (∑ j' : Fin m, α j' * (atom j' Y : ℚ)) =
            ∑ j' : Fin m, α j' * (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j' Y : ℚ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          refine Finset.sum_congr rfl fun Y _ => by ring
        rw [hswap] at halt
        have hsingle : ∑ j' : Fin m, α j' *
            (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j' Y : ℚ)) =
            α j * (∑ Y ∈ (T j).powerset, (-1 : ℚ) ^ Y.card * (atom j Y : ℚ)) := by
          refine Finset.sum_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h)
          by_cases hj'1 : (T j').card = 1
          · rw [hsing j' hj'1, zero_mul]
          · have heq_atom : ∀ Y, (atom j' Y : ℚ) = (((T j' ∩ Y).card - 1 : ℕ) : ℚ) := by
              intro Y
              simp [atom, hj'1]
            simp_rw [heq_atom]
            rw [sum_powerset_neg_one_atom_multi (T j) (T j') hjge2]
            by_cases hsub : T j ⊆ T j'
            · have hlt : (T j).card < (T j').card :=
                Finset.card_lt_card (lt_of_le_of_ne hsub (fun h => hne (hT_inj h.symm)))
              have hle : (T j').card ≤ k := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (T j')
              have hαj' : α j' = 0 := ih j' (by omega)
              rw [hαj', zero_mul]
            · rw [if_neg hsub, mul_zero]
        rw [hsingle] at halt
        have heq_j : ∀ Y, (atom j Y : ℚ) = (((T j ∩ Y).card - 1 : ℕ) : ℚ) := by
          intro Y
          simp [atom, hj1]
        simp_rw [heq_j] at halt
        rw [sum_powerset_neg_one_atom_multi (T j) (T j) hjge2, if_pos (Finset.Subset.refl _), mul_one] at halt
        exact halt
  intro j
  exact hind k j (Nat.sub_le k (T j).card)

lemma exists_cols_det_ne_zero {α β : Type*} [Fintype α] [DecidableEq α]
    (M : α → β → ℚ) (hM : LinearIndependent ℚ M) :
    ∃ cols : α → β, (Matrix.of (fun a b : α => M a (cols b))).det ≠ 0 := by
  let col : β → (α → ℚ) := fun p a => M a p
  have hspan_top : Submodule.span ℚ (Set.range col) = ⊤ := by
    by_contra hne
    let W := Submodule.span ℚ (Set.range col)
    rcases Submodule.exists_isCompl W with ⟨V, hcompl⟩
    have hVne : V ≠ ⊥ := by
      intro hVbot
      apply hne
      rw [← hcompl.sup_eq_top, hVbot, sup_bot_eq]
    have hVex : ∃ u : α → ℚ, u ∈ V ∧ u ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hVne
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨hall u, fun h => h ▸ V.zero_mem⟩
    rcases hVex with ⟨u, huV, hune⟩
    have hex_coord : ∃ a₀ : α, u a₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hune (funext hall)
    rcases hex_coord with ⟨a₀, hua₀⟩
    let projV : (α → ℚ) →ₗ[ℚ] V := Submodule.linearProjOfIsCompl V W hcompl.symm
    let φ : (α → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj a₀).comp (V.subtype.comp projV)
    let γ : α → ℚ := fun a => φ (Pi.single a 1)
    have hφ_eval : ∀ x : α → ℚ, φ x = ∑ a : α, γ a * x a := by
      intro x
      have hx : x = ∑ a : α, x a • Pi.single a (1 : ℚ) := by
        ext b
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hγ_ne : ∃ a : α, γ a ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hφu : φ u = u a₀ := by
        change (projV u : α → ℚ) a₀ = u a₀
        have : projV u = ⟨u, huV⟩ := Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨u, huV⟩
        rw [this]
      rw [hφ_eval u] at hφu
      have hzero : ∑ a : α, γ a * u a = 0 := Finset.sum_eq_zero fun a _ => by rw [hall a, zero_mul]
      exact hua₀ (hφu.symm.trans hzero)
    have hlin : ∑ a : α, γ a • M a = 0 := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcolW : col p ∈ W := Submodule.subset_span ⟨p, rfl⟩
      have hφ0 : φ (col p) = 0 := by
        change (projV (col p) : α → ℚ) a₀ = 0
        have : projV (col p) = 0 := Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨col p, hcolW⟩
        rw [this]
        rfl
      rw [← hφ_eval (col p)]
      exact hφ0
    have hγ0 := Fintype.linearIndependent_iff.mp hM γ hlin
    rcases hγ_ne with ⟨a, ha⟩
    exact ha (hγ0 a)
  rcases exists_linearIndependent ℚ (Set.range col) with ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_top : Submodule.span ℚ s = ⊤ := hs_span.trans hspan_top
  let b : Module.Basis s ℚ (α → ℚ) := Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_top])
  haveI : Finite s := Module.Finite.finite_basis b
  letI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card α := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℚ (α → ℚ) = Fintype.card α := Module.finrank_fintype_fun_eq_card ℚ
    omega
  let e : α ≃ s := (Fintype.equivOfCardEq hcard).symm
  have hmem : ∀ j : α, ∃ p : β, col p = (e j : α → ℚ) := fun j => hs_sub (e j).2
  let cols : α → β := fun j => Classical.choose (hmem j)
  have hcols : ∀ j : α, col (cols j) = (e j : α → ℚ) := fun j => Classical.choose_spec (hmem j)
  refine ⟨cols, ?_⟩
  let P : Matrix α α ℚ := Matrix.of (fun a b => M a (cols b))
  intro hdet0
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := P)).mpr hdet0 with ⟨x, hx_ne, hPx⟩
  have hli_cols : LinearIndependent ℚ (fun j : α => col (cols j)) := by
    have heq : (fun j : α => col (cols j)) = ((↑) : s → (α → ℚ)) ∘ e := funext hcols
    rw [heq]
    exact hs_li.comp e e.injective
  have hsum0 : ∑ j : α, x j • col (cols j) = 0 := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hPa := congrFun hPx a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, P] at hPa
    calc ∑ j : α, x j * col (cols j) a = ∑ j : α, M a (cols j) * x j :=
          Finset.sum_congr rfl fun j _ => by dsimp only [col]; ring
      _ = 0 := hPa
  have hx0 := Fintype.linearIndependent_iff.mp hli_cols x hsum0
  exact hx_ne (funext hx0)

lemma abs_det_le_factorial {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℤ) (hQ : ∀ i j, |Q i j| ≤ 1) :
    |Q.det| ≤ ((Fintype.card α).factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i : α, Q (σ i) i|
      ≤ ∑ σ : Equiv.Perm α, |Equiv.Perm.sign σ • ∏ i : α, Q (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm α, (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hQ (σ i) i)
    _ = ((Fintype.card α).factorial : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_perm]

lemma exists_bounded_int_dep {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hlt : Fintype.card ι < m) (v : Fin m → ι → ℤ) (hv : ∀ a p, |v a p| ≤ 1) :
    ∃ α : Fin m → ℤ, (∃ a, α a ≠ 0) ∧
      (∀ a, |α a| ≤ ((m - 1).factorial : ℤ)) ∧
      (∀ p : ι, ∑ a : Fin m, α a * v a p = 0) := by
  classical
  let vQ : Fin m → (ι → ℚ) := fun a p => (v a p : ℚ)
  have hnot_univ : ¬ LinearIndependent ℚ (fun a : (Finset.univ : Finset (Fin m)) => vQ a.1) := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_coe, Finset.card_univ, Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card ℚ] at hcard
    omega
  let depSets : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun I => ¬ LinearIndependent ℚ (fun a : I => vQ a.1))
  have hdep_ne : depSets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_univ⟩⟩
  rcases Finset.exists_min_image depSets Finset.card hdep_ne with ⟨I, hI_mem, hI_min⟩
  have hI_dep : ¬ LinearIndependent ℚ (fun a : I => vQ a.1) := (Finset.mem_filter.mp hI_mem).2
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hI_dep (linearIndependent_empty_type)
  rcases hI_ne with ⟨a₀, ha₀⟩
  let I' := I.erase a₀
  have hI'_card : I'.card < I.card := Finset.card_erase_lt_of_mem ha₀
  have hI'_li : LinearIndependent ℚ (fun a : I' => vQ a.1) := by
    by_contra hdep'
    have hmem' : I' ∈ depSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep'⟩
    have hle := hI_min I' hmem'
    omega
  have hv_mem_span : vQ a₀ ∈ Submodule.span ℚ (Set.range (fun a : I' => vQ a.1)) := by
    by_contra hnot_mem
    apply hI_dep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have ha₀_eq : g ⟨a₀, ha₀⟩ = 0 := by
      by_contra hg0
      apply hnot_mem
      have hsplit : ∑ a : I, g a • vQ a.1 =
          g ⟨a₀, ha₀⟩ • vQ a₀ + ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 := by
        rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
        have h1 : ∀ f : I → (ι → ℚ), ∑ a ∈ I.attach, f a =
            f ⟨a₀, ha₀⟩ + ∑ a ∈ I'.attach, f ⟨a.1, Finset.mem_of_mem_erase a.2⟩ := by
          intro f
          rw [← Finset.add_sum_erase I.attach f (Finset.mem_attach I ⟨a₀, ha₀⟩)]
          congr 1
          symm
          refine Finset.sum_bij (fun a _ => ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ?_ ?_ ?_ ?_
          · intro a _
            rw [Finset.mem_erase]
            exact ⟨fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
          · intro a1 _ a2 _ h
            have h' := congrArg (fun x : I => x.1) h
            exact Subtype.ext h'
          · intro b hb
            rw [Finset.mem_erase] at hb
            have hne : b.1 ≠ a₀ := fun h => hb.1 (Subtype.ext h)
            exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
          · intro _ _
            rfl
        exact h1 (fun a => g a • vQ a.1)
      rw [hsplit] at hg
      have hcomb : vQ a₀ = ∑ a : I', (-(g ⟨a₀, ha₀⟩)⁻¹ * g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) • vQ a.1 := by
        have hneg : g ⟨a₀, ha₀⟩ • vQ a₀ =
            - ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 :=
          eq_neg_of_add_eq_zero_left hg
        calc vQ a₀ = (g ⟨a₀, ha₀⟩)⁻¹ • (g ⟨a₀, ha₀⟩ • vQ a₀) := by
              rw [inv_smul_smul₀ hg0]
          _ = (g ⟨a₀, ha₀⟩)⁻¹ • (- ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1) := by
              rw [hneg]
          _ = ∑ a : I', (-(g ⟨a₀, ha₀⟩)⁻¹ * g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) • vQ a.1 := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [smul_smul, neg_mul, neg_smul]
      rw [hcomb]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hg' : ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 = 0 := by
      have hsplit : ∑ a : I, g a • vQ a.1 =
          g ⟨a₀, ha₀⟩ • vQ a₀ + ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 := by
        rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
        rw [← Finset.add_sum_erase I.attach _ (Finset.mem_attach I ⟨a₀, ha₀⟩)]
        congr 1
        symm
        refine Finset.sum_bij (fun a _ => ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ?_ ?_ ?_ ?_
        · intro a _
          rw [Finset.mem_erase]
          exact ⟨fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
        · intro a1 _ a2 _ h
          have h' := congrArg (fun x : I => x.1) h
          exact Subtype.ext h'
        · intro b hb
          rw [Finset.mem_erase] at hb
          have hne : b.1 ≠ a₀ := fun h => hb.1 (Subtype.ext h)
          exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
        · intro _ _
          rfl
      rw [hsplit, ha₀_eq, zero_smul, zero_add] at hg
      exact hg
    have hall' := Fintype.linearIndependent_iff.mp hI'_li (fun a => g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) hg'
    intro a
    by_cases h : a.1 = a₀
    · have : a = ⟨a₀, ha₀⟩ := Subtype.ext h
      rw [this, ha₀_eq]
    · exact hall' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem_span
  rcases hv_mem_span with ⟨c, hc_eq⟩
  rcases exists_cols_det_ne_zero (fun a : I' => vQ a.1) hI'_li with ⟨cols, hPQ_det⟩
  let P : Matrix I' I' ℤ := Matrix.of (fun a b => v a.1 (cols b))
  let PQ : Matrix I' I' ℚ := Matrix.of (fun a b => vQ a.1 (cols b))
  have hPQ_map : P.map (Int.castRingHom ℚ) = PQ := by
    ext a b
    rfl
  have hP_det_cast : (P.det : ℚ) = PQ.det := by
    rw [← hPQ_map]
    exact RingHom.map_det (Int.castRingHom ℚ) P
  have hP_det_ne : P.det ≠ 0 := by
    intro h0
    apply hPQ_det
    rw [← hP_det_cast, h0, Int.cast_zero]
  let rhs : I' → ℤ := fun b => v a₀ (cols b)
  let rhsQ : I' → ℚ := fun b => (rhs b : ℚ)
  let d : I' → ℤ := fun a => (Pᵀ.cramer rhs) a
  have hd_eq : ∀ a : I', (d a : ℚ) = (P.det : ℚ) * c a := by
    have hvec : c ᵥ* PQ = rhsQ := by
      ext b
      have hb := congrFun hc_eq (cols b)
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        PQ, Matrix.of_apply, rhsQ, rhs, vQ] at hb ⊢
      exact hb
    have hmul : rhsQ ᵥ* PQ.adjugate = PQ.det • c := by
      calc rhsQ ᵥ* PQ.adjugate = (c ᵥ* PQ) ᵥ* PQ.adjugate := by rw [hvec]
        _ = c ᵥ* (PQ * PQ.adjugate) := Matrix.vecMul_vecMul _ _ _
        _ = c ᵥ* (PQ.det • (1 : Matrix I' I' ℚ)) := by rw [Matrix.mul_adjugate]
        _ = PQ.det • (c ᵥ* 1) := Matrix.vecMul_smul _ _ _
        _ = PQ.det • c := by rw [Matrix.vecMul_one]
    intro a
    have ha := congrFun hmul a
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at ha
    rw [hP_det_cast, ← ha]
    have hd_adj : d a = ∑ b : I', rhs b * P.adjugate b a := by
      dsimp only [d]
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Matrix.adjugate_transpose, Matrix.transpose_apply, mul_comm]
    rw [hd_adj, Int.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Int.cast_mul]
    congr 1
    have hadj_map : P.adjugate.map (Int.castRingHom ℚ) = PQ.adjugate := by
      rw [← hPQ_map]
      exact RingHom.map_adjugate (Int.castRingHom ℚ) P
    have := congrFun (congrFun hadj_map b) a
    simpa [Matrix.map_apply] using this
  have hI'_le : I'.card ≤ m - 1 := by
    have hsub : I' ⊆ Finset.univ.erase a₀ := Finset.erase_subset_erase a₀ (Finset.subset_univ I)
    calc I'.card ≤ (Finset.univ.erase a₀).card := Finset.card_le_card hsub
      _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have hfac_le : ((Fintype.card I').factorial : ℤ) ≤ ((m - 1).factorial : ℤ) := by
    rw [Fintype.card_coe]
    exact_mod_cast Nat.factorial_le hI'_le
  let α : Fin m → ℤ := fun a =>
    if a = a₀ then P.det else if h : a ∈ I' then - d ⟨a, h⟩ else 0
  refine ⟨α, ⟨a₀, by simp [α, hP_det_ne]⟩, ?_, ?_⟩
  · intro a
    dsimp only [α]
    split_ifs with h1 h2
    · exact le_trans (abs_det_le_factorial P (fun i j => hv i.1 (cols j))) hfac_le
    · rw [abs_neg]
      dsimp only [d]
      rw [Matrix.cramer_apply]
      have hupd : ∀ i j : I', |(Pᵀ.updateCol ⟨a, h2⟩ rhs) i j| ≤ 1 := by
        intro i j
        by_cases hj : j = ⟨a, h2⟩
        · subst hj
          rw [Matrix.updateCol_self]
          exact hv a₀ (cols i)
        · rw [Matrix.updateCol_ne hj]
          exact hv j.1 (cols i)
      exact le_trans (abs_det_le_factorial _ hupd) hfac_le
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  · intro p
    have hsplit : ∑ a : Fin m, α a * v a p =
        P.det * v a₀ p + ∑ a : I', (- d a) * v a.1 p := by
      have h1 : ∑ a : Fin m, α a * v a p = ∑ a ∈ I, α a * v a p := by
        refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
        intro a _ haI
        have hne0 : a ≠ a₀ := fun h => haI (h ▸ ha₀)
        have hne' : a ∉ I' := fun h => haI (Finset.mem_of_mem_erase h)
        simp [α, hne0, hne']
      rw [h1, ← Finset.add_sum_erase I _ ha₀]
      congr 1
      · simp [α]
      · rw [← Finset.sum_attach (s := I')]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hne0 : a.1 ≠ a₀ := (Finset.mem_erase.mp a.2).1
        simp [α, hne0, a.2]
    rw [hsplit]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_sum]
    have hsum_cast : ∑ a : I', (((- d a) * v a.1 p : ℤ) : ℚ) =
        ∑ a : I', -((P.det : ℚ) * c a) * (v a.1 p : ℚ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.cast_mul, Int.cast_neg, hd_eq a]
    rw [hsum_cast]
    have hp := congrFun hc_eq p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vQ] at hp
    calc (P.det : ℚ) * (v a₀ p : ℚ) + ∑ a : I', -((P.det : ℚ) * c a) * (v a.1 p : ℚ)
        = (P.det : ℚ) * ((v a₀ p : ℚ) - ∑ a : I', c a * (v a.1 p : ℚ)) := by
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [hp, sub_self, mul_zero]

lemma base_B_unique : ∀ (m B : ℕ) (C : Fin m → ℤ),
    (∀ j : Fin m, |C j| < (B : ℤ)) →
    (∑ j : Fin m, (B : ℤ) ^ j.val * C j = 0) →
    ∀ j : Fin m, C j = 0
  | 0, _, _, _, _, j => Fin.elim0 j
  | m + 1, B, C, hbound, hsum, j => by
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ'] at hsum
    have hfactor : ∑ i : Fin m, (B : ℤ) * (B : ℤ) ^ i.val * C i.succ =
        (B : ℤ) * ∑ i : Fin m, (B : ℤ) ^ i.val * C i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor] at hsum
    have hC0 : C 0 = 0 := by
      have hdvd : (B : ℤ) ∣ C 0 := by
        refine ⟨- ∑ i : Fin m, (B : ℤ) ^ i.val * C i.succ, ?_⟩
        linarith
      rcases hdvd with ⟨q, hq⟩
      by_cases hq0 : q = 0
      · rw [hq, hq0, mul_zero]
      · have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
        have hBpos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg _) (hbound 0)
        have hge : (B : ℤ) ≤ |C 0| := by
          rw [hq, abs_mul, abs_of_pos hBpos]
          nlinarith
        linarith [hbound 0]
    have hBne : (B : ℤ) ≠ 0 := by
      have hBpos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg _) (hbound 0)
      omega
    have hrest : ∑ i : Fin m, (B : ℤ) ^ i.val * C i.succ = 0 := by
      rw [hC0, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hBne
    have hsucc : ∀ i : Fin m, C i.succ = 0 :=
      base_B_unique m B (fun i => C i.succ) (fun i => hbound i.succ) hrest
    refine Fin.cases hC0 hsucc j

end PEqualNP.Outside.L_lib_2671

theorem PEqualNP.Outside.L_lib_2671 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  ∀ (m : ℕ) (T : Fin m → S), Function.Injective T →
    (∀ j, (T j).Nonempty) → (∀ i : Fin k, ∃ j, T j = {i}) →
    let atom := fun (j : Fin m) (X : S) =>
      if (T j).card = 1 then ((T j) ∩ X).card else ((T j) ∩ X).card - 1
    ∀ B : ℕ, k * Nat.factorial m < B →
      let g := fun X : S => ∑ j : Fin m, B ^ j.val * atom j X
      host k (m-k) g ∧ ∀ l r : ℕ, host l r g → k ≤ l ∧ m ≤ l+r) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro k S host m T hT_inj hT_ne hT_sing atom B hB g
  have hB_pos : 1 ≤ B := by
    exact lt_of_le_of_lt (Nat.zero_le _) hB
  let singIdx : Fin k → Fin m := fun i => Classical.choose (hT_sing i)
  have hsingIdx : ∀ i : Fin k, T (singIdx i) = {i} := fun i => Classical.choose_spec (hT_sing i)
  have hsingIdx_inj : Function.Injective singIdx := by
    intro i1 i2 heq
    have h : ({i1} : Finset (Fin k)) = {i2} := by
      rw [← hsingIdx i1, ← hsingIdx i2, heq]
    exact Finset.singleton_injective h
  have hk_le_m : k ≤ m := by
    have := Fintype.card_le_of_injective singIdx hsingIdx_inj
    simpa using this
  constructor
  ·
    let Sing : Finset (Fin m) := Finset.univ.filter (fun j => (T j).card = 1)
    let Multi : Finset (Fin m) := Finset.univ.filter (fun j => (T j).card ≠ 1)
    have hSing_eq : Sing = Finset.univ.image singIdx := by
      ext j
      simp only [Sing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj1
        rcases Finset.card_eq_one.mp hj1 with ⟨i, hTi⟩
        refine ⟨i, hT_inj ?_⟩
        rw [hsingIdx i, hTi]
      · rintro ⟨i, rfl⟩
        rw [hsingIdx i, Finset.card_singleton]
    have hSing_card : Sing.card = k := by
      rw [hSing_eq, Finset.card_image_of_injective _ hsingIdx_inj, Finset.card_univ, Fintype.card_fin]
    have hMulti_card : Multi.card = m - k := by
      have hdisj : Disjoint Sing Multi := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
      have hunion : Sing ∪ Multi = Finset.univ := by
        ext j
        simp only [Sing, Multi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hsum : Sing.card + Multi.card = m := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      rw [hSing_card] at hsum
      exact (Nat.sub_eq_of_eq_add' hsum.symm).symm
    let eM : Fin (m - k) ≃ Multi := (Fintype.equivOfCardEq (by simp [hMulti_card])).symm
    let idx : Fin (m - k) → Fin m := fun h => (eM h).1
    have hidx_inj : Function.Injective idx := fun h1 h2 heq => eM.injective (Subtype.ext heq)
    have hidx_mem : ∀ h, idx h ∈ Multi := fun h => (eM h).2
    let E : Finset (Fin k × (Fin k ⊕ Fin (m - k))) :=
      Finset.univ.filter (fun e => match e.2 with
        | Sum.inl i => e.1 = i
        | Sum.inr h => e.1 ∈ T (idx h))
    let u : Fin k → ℕ := fun i => ∑ j : Fin m, if i ∈ T j then B ^ j.val else 0
    let w : Fin (m - k) → ℕ := fun h => B ^ (idx h).val
    let c : ℕ := ∑ i : Fin k, u i
    have hsum_u : ∀ Y : S, Y.sum u = ∑ j : Fin m, B ^ j.val * (T j ∩ Y).card := by
      intro Y
      dsimp only [u]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => Finset.mem_inter.mpr ⟨h.2, h.1⟩,
        fun h => ⟨(Finset.mem_inter.mp h).2, (Finset.mem_inter.mp h).1⟩⟩
    refine ⟨E, u, w, c, fun X => ?_⟩
    let A₀ : Finset (Fin k) := Finset.univ \ X
    let B₀ : Finset (Fin (m - k)) := Finset.univ.filter (fun h => (T (idx h) ∩ X).Nonempty)
    have hB₀_sum : B₀.sum w + g X = X.sum u := by
      rw [hsum_u X]
      have hB₀_eq : B₀.sum w = ∑ j : Fin m,
          if (T j).card ≠ 1 ∧ (T j ∩ X).Nonempty then B ^ j.val else 0 := by
        dsimp only [B₀, w]
        rw [Finset.sum_filter]
        have himg : Multi = Finset.univ.image idx := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro hj
            refine ⟨eM.symm ⟨j, hj⟩, ?_⟩
            dsimp only [idx]
            rw [Equiv.apply_symm_apply]
          · rintro ⟨h, rfl⟩
            exact hidx_mem h
        have hstep1 : ∑ h : Fin (m - k), (if (T (idx h) ∩ X).Nonempty then B ^ (idx h).val else 0) =
            ∑ j ∈ Multi, (if (T j ∩ X).Nonempty then B ^ j.val else 0) := by
          rw [himg, Finset.sum_image (fun h1 _ h2 _ heq => hidx_inj heq)]
        rw [hstep1]
        dsimp only [Multi]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : (T j).card ≠ 1 <;> by_cases h2 : (T j ∩ X).Nonempty <;> simp [h1, h2]
      rw [hB₀_eq]
      dsimp only [g]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [atom]
      by_cases hj1 : (T j).card = 1
      · simp [hj1]
      · by_cases hne : (T j ∩ X).Nonempty
        · have hpos : 1 ≤ (T j ∩ X).card := Finset.card_pos.mpr hne
          rw [if_pos ⟨hj1, hne⟩, if_neg hj1]
          have hmul : B ^ j.val + B ^ j.val * ((T j ∩ X).card - 1) =
              B ^ j.val * (1 + ((T j ∩ X).card - 1)) := by ring
          rw [hmul, Nat.add_sub_of_le hpos]
        · have h0 : (T j ∩ X).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
          simp [hj1, hne, h0]
    have hcost0 : A₀.sum u + B₀.sum w + g X = c := by
      rw [add_assoc, hB₀_sum]
      dsimp only [A₀, c]
      exact Finset.sum_sdiff (Finset.subset_univ X)
    constructor
    · refine ⟨A₀, B₀, ?_, hcost0⟩
      intro e he
      have hcond := (Finset.mem_filter.mp he).2
      rcases e with ⟨i, i' | h⟩
      · dsimp only at hcond
        subst hcond
        by_cases hiX : i ∈ X
        · right; exact hiX
        · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiX⟩
      · dsimp only at hcond
        by_cases hiX : i ∈ X
        · right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, ⟨i, Finset.mem_inter.mpr ⟨hcond, hiX⟩⟩⟩
        · left
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiX⟩
    · intro A B' hleg
      rw [← hcost0]
      have hA₀_sub : A₀ ⊆ A := by
        intro i hi
        have hiX : i ∉ X := (Finset.mem_sdiff.mp hi).2
        have he : (i, Sum.inl i) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rcases hleg _ he with hiA | hiX'
        · exact hiA
        · exact absurd hiX' hiX
      have hA_eq : A = A₀ ∪ (A ∩ X) := by
        ext i
        simp only [A₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hiA
          by_cases hiX : i ∈ X
          · exact Or.inr ⟨hiA, hiX⟩
          · exact Or.inl hiX
        · rintro (hiX | ⟨hiA, _⟩)
          · exact hA₀_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiX⟩)
          · exact hiA
      have hA_disj : Disjoint A₀ (A ∩ X) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).2
      have hA_sum : A.sum u = A₀.sum u + (A ∩ X).sum u := by
        conv_lhs => rw [hA_eq]
        exact Finset.sum_union hA_disj
      have hB₀_le : B₀.sum w ≤ (A ∩ X).sum u + B'.sum w := by
        have hB₀_split : B₀.sum w = (B₀ \ B').sum w + (B₀ ∩ B').sum w := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B₀ B')]
          congr 1
          exact (Finset.sdiff_union_inter B₀ B').symm
        rw [hB₀_split]
        refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
        rw [hsum_u (A ∩ X)]
        have hstep1 : (B₀ \ B').sum w ≤ ∑ h ∈ B₀ \ B', B ^ (idx h).val * (T (idx h) ∩ (A ∩ X)).card := by
          refine Finset.sum_le_sum fun h hh => ?_
          rcases Finset.mem_sdiff.mp hh with ⟨hhB₀, hhB'⟩
          rcases (Finset.mem_filter.mp hhB₀).2 with ⟨i, hi⟩
          rcases Finset.mem_inter.mp hi with ⟨hiT, hiX⟩
          have he : (i, Sum.inr h) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩
          have hiA : i ∈ A := by
            rcases hleg _ he with hiA | hhB''
            · exact hiA
            · exact absurd hhB'' hhB'
          have hpos : 1 ≤ (T (idx h) ∩ (A ∩ X)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiT, Finset.mem_inter.mpr ⟨hiA, hiX⟩⟩⟩
          exact Nat.le_mul_of_pos_right _ hpos
        have hstep2 : ∑ h ∈ B₀ \ B', B ^ (idx h).val * (T (idx h) ∩ (A ∩ X)).card ≤
            ∑ j : Fin m, B ^ j.val * (T j ∩ (A ∩ X)).card := by
          rw [← Finset.sum_image (f := fun j => B ^ j.val * (T j ∩ (A ∩ X)).card)
            (g := idx) (fun h1 _ h2 _ heq => hidx_inj heq)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        exact le_trans hstep1 hstep2
      dsimp only
      rw [hA_sum, add_assoc (A₀.sum u) ((A ∩ X).sum u)]
      exact Nat.add_le_add_right (Nat.add_le_add_left hB₀_le _) _
  ·
    intro l r ⟨E, u, w, c, hhost⟩
    have hg_empty : g ∅ = 0 := by
      dsimp only [g, atom]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : (T j ∩ (∅ : Finset (Fin k))).card = 0 := by simp
      split_ifs <;> simp [h0]
    rcases (hhost ∅).1 with ⟨A0, B0, hleg0, hcost0⟩
    rw [hg_empty, add_zero] at hcost0
    dsimp only at hcost0
    constructor
    ·
      have hex_left : ∀ i : Fin k, ∃ a : Fin l,
          (a, Sum.inl i) ∈ E ∧ ∀ i' : Fin k, i' ≠ i → (a, Sum.inl i') ∉ E := by
        intro i
        rcases (hhost {i}).1 with ⟨Ai, Bi, hlegi, hcosti⟩
        have hgi_pos : 1 ≤ g {i} := by
          dsimp only [g]
          have hterm : B ^ (singIdx i).val * atom (singIdx i) {i} ≤
              ∑ j : Fin m, B ^ j.val * atom j {i} :=
            Finset.single_le_sum (f := fun j : Fin m => B ^ j.val * atom j {i}) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (singIdx i))
          have hat : atom (singIdx i) {i} = 1 := by
            dsimp only [atom]
            rw [hsingIdx i, Finset.card_singleton, if_pos rfl, Finset.inter_self, Finset.card_singleton]
          have hpow : 1 ≤ B ^ (singIdx i).val := Nat.one_le_pow _ _ hB_pos
          rw [hat, mul_one] at hterm
          exact le_trans hpow hterm
        have hnot_leg0 : ¬ ∀ e ∈ E, e.1 ∈ Ai ∨ e.2.elim (fun i' => i' ∈ (∅ : S)) (fun h => h ∈ Bi) := by
          intro hleg_emp
          have hle := (hhost ∅).2 Ai Bi hleg_emp
          rw [hg_empty, add_zero] at hle
          have hle' : c ≤ Ai.sum u + Bi.sum w := hle
          have hci : Ai.sum u + Bi.sum w + g {i} = c := hcosti
          have h1 := Nat.add_le_add_left hgi_pos (Ai.sum u + Bi.sum w)
          rw [hci] at h1
          exact Nat.not_succ_le_self _ (le_trans h1 hle')
        push_neg at hnot_leg0
        rcases hnot_leg0 with ⟨e, heE, he1, he2⟩
        have hok := hlegi e heE
        rcases hok with hiA | he2'
        · exact absurd hiA he1
        · rcases e with ⟨a, i' | h⟩
          · dsimp only at he1 he2 he2'
            have hii' : i' = i := Finset.mem_singleton.mp he2'
            subst hii'
            refine ⟨a, heE, fun j hj hej => ?_⟩
            rcases hlegi (a, Sum.inl j) hej with haA | hjmem
            · exact he1 haA
            · exact hj (Finset.mem_singleton.mp hjmem)
          · exact absurd he2' he2
      let f : Fin k → Fin l := fun i => Classical.choose (hex_left i)
      have hf : ∀ i : Fin k, (f i, Sum.inl i) ∈ E ∧ ∀ i' : Fin k, i' ≠ i → (f i, Sum.inl i') ∉ E :=
        fun i => Classical.choose_spec (hex_left i)
      have hf_inj : Function.Injective f := by
        intro i1 i2 heq
        by_contra hne
        have h1 := (hf i2).1
        rw [← heq] at h1
        exact (hf i1).2 i2 (Ne.symm hne) h1
      have := Fintype.card_le_of_injective f hf_inj
      simpa using this
    ·
      by_contra hlt_not
      have hlt : l + r < m := not_le.mp hlt_not
      have hli_atom : LinearIndependent ℚ (fun j : Fin m => fun X : Finset (Fin k) => (atom j X : ℚ)) := by
        convert PEqualNP.Outside.L_lib_2671.atom_linearIndependent T hT_inj hT_ne
      rcases PEqualNP.Outside.L_lib_2671.exists_cols_det_ne_zero _ hli_atom with ⟨X, hM_det⟩
      let M : Matrix (Fin m) (Fin m) ℚ := Matrix.of (fun j a => (atom j (X a) : ℚ))
      have hopt : ∀ a : Fin m, ∃ (A : Finset (Fin l)) (B' : Finset (Fin r)),
          A.sum u + B'.sum w + g (X a) = c := by
        intro a
        rcases (hhost (X a)).1 with ⟨Aa, Ba, _, hca⟩
        exact ⟨Aa, Ba, hca⟩
      let Aa : Fin m → Finset (Fin l) := fun a => Classical.choose (hopt a)
      let Ba : Fin m → Finset (Fin r) := fun a => Classical.choose (Classical.choose_spec (hopt a))
      have hopt_eq : ∀ a : Fin m, (Aa a).sum u + (Ba a).sum w + g (X a) = c :=
        fun a => Classical.choose_spec (Classical.choose_spec (hopt a))
      let v : Fin m → (Fin l ⊕ Fin r) → ℤ := fun a p =>
        match p with
        | Sum.inl x => (if x ∈ A0 then (1 : ℤ) else 0) - (if x ∈ Aa a then 1 else 0)
        | Sum.inr y => (if y ∈ B0 then (1 : ℤ) else 0) - (if y ∈ Ba a then 1 else 0)
      have hv_bound : ∀ a p, |v a p| ≤ 1 := by
        intro a p
        cases p with
        | inl x =>
          dsimp only [v]
          split_ifs <;> norm_num
        | inr y =>
          dsimp only [v]
          split_ifs <;> norm_num
      have hcard_lt : Fintype.card (Fin l ⊕ Fin r) < m := by
        simpa [Fintype.card_sum, Fintype.card_fin] using hlt
      rcases PEqualNP.Outside.L_lib_2671.exists_bounded_int_dep hcard_lt v hv_bound with
        ⟨α, ⟨a_nz, hα_nz⟩, hα_bound, hα_dep⟩
      let wt : Fin l ⊕ Fin r → ℤ := Sum.elim (fun x => (u x : ℤ)) (fun y => (w y : ℤ))
      have hg_dot : ∀ a : Fin m, (g (X a) : ℤ) = ∑ p : Fin l ⊕ Fin r, v a p * wt p := by
        intro a
        have hsum_A : ∀ A : Finset (Fin l), ((A.sum u : ℕ) : ℤ) =
            ∑ x : Fin l, (if x ∈ A then (1 : ℤ) else 0) * (u x : ℤ) := by
          intro A
          simp only [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter, Nat.cast_sum]
          congr 1
          ext x
          simp
        have hsum_B : ∀ B' : Finset (Fin r), ((B'.sum w : ℕ) : ℤ) =
            ∑ y : Fin r, (if y ∈ B' then (1 : ℤ) else 0) * (w y : ℤ) := by
          intro B'
          simp only [ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter, Nat.cast_sum]
          congr 1
          ext x
          simp
        have hnat : (Aa a).sum u + (Ba a).sum w + g (X a) = A0.sum u + B0.sum w := by
          rw [hopt_eq a, hcost0]
        have hint : (g (X a) : ℤ) =
            (((A0.sum u : ℕ) : ℤ) - (((Aa a).sum u : ℕ) : ℤ)) +
              (((B0.sum w : ℕ) : ℤ) - (((Ba a).sum w : ℕ) : ℤ)) := by
          have h2 := congrArg (fun n : ℕ => (n : ℤ)) hnat
          simp only [Nat.cast_add] at h2
          linarith
        rw [hint, hsum_A A0, hsum_A (Aa a), hsum_B B0, hsum_B (Ba a),
            Fintype.sum_sum_type, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [v, wt, Sum.elim_inl]
          ring
        · refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [v, wt, Sum.elim_inr]
          ring
      let C : Fin m → ℤ := fun j => ∑ a : Fin m, α a * (atom j (X a) : ℤ)
      have hC_sum : ∑ j : Fin m, (B : ℤ) ^ j.val * C j = 0 := by
        have h1 : ∑ j : Fin m, (B : ℤ) ^ j.val * C j = ∑ a : Fin m, α a * (g (X a) : ℤ) := by
          dsimp only [C, g]
          simp_rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        simp_rw [hg_dot, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p _ => ?_
        calc ∑ a : Fin m, α a * (v a p * wt p) = (∑ a : Fin m, α a * v a p) * wt p := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [hα_dep p, zero_mul]
      have hC_bound : ∀ j : Fin m, |C j| < (B : ℤ) := by
        intro j
        have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlt
        have hat_le : ∀ a : Fin m, |(atom j (X a) : ℤ)| ≤ (k : ℤ) := by
          intro a
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have hle_nat : atom j (X a) ≤ k := by
            dsimp only [atom]
            have h1 : (T j ∩ X a).card ≤ k := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (T j ∩ X a)
            split_ifs
            · exact h1
            · exact le_trans (Nat.sub_le _ _) h1
          exact_mod_cast hle_nat
        have hle : |C j| ≤ (k * m.factorial : ℤ) := by
          calc |∑ a : Fin m, α a * (atom j (X a) : ℤ)|
              ≤ ∑ a : Fin m, |α a * (atom j (X a) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a : Fin m, ((m - 1).factorial : ℤ) * (k : ℤ) := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [abs_mul]
                exact mul_le_mul (hα_bound a) (hat_le a) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (m : ℤ) * (((m - 1).factorial : ℤ) * (k : ℤ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (k * m.factorial : ℤ) := by
                have hmf : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred hm_pos.ne'
                have hmfZ : (m : ℤ) * ((m - 1).factorial : ℤ) = (m.factorial : ℤ) := by
                  exact_mod_cast hmf
                calc (m : ℤ) * (((m - 1).factorial : ℤ) * (k : ℤ))
                    = (k : ℤ) * ((m : ℤ) * ((m - 1).factorial : ℤ)) := by ring
                  _ = (k : ℤ) * (m.factorial : ℤ) := by rw [hmfZ]
                  _ = (k * m.factorial : ℤ) := by norm_cast
        have hB_Z : (k * m.factorial : ℤ) < (B : ℤ) := by exact_mod_cast hB
        exact lt_of_le_of_lt hle hB_Z
      have hC_zero : ∀ j : Fin m, C j = 0 :=
        PEqualNP.Outside.L_lib_2671.base_B_unique m B C hC_bound hC_sum
      let αQ : Fin m → ℚ := fun a => (α a : ℚ)
      have hMα : M.mulVec αQ = 0 := by
        ext j
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, αQ, Pi.zero_apply]
        have hCj : (C j : ℚ) = 0 := by rw [hC_zero j, Int.cast_zero]
        rw [← hCj]
        dsimp only [C]
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Int.cast_mul, Int.cast_natCast]
        ring
      have hdet_mul : M.det • αQ = 0 := by
        calc M.det • αQ = (M.det • (1 : Matrix (Fin m) (Fin m) ℚ)).mulVec αQ := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = (M.adjugate * M).mulVec αQ := by rw [Matrix.adjugate_mul]
          _ = M.adjugate.mulVec (M.mulVec αQ) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = M.adjugate.mulVec 0 := by rw [hMα]
          _ = 0 := Matrix.mulVec_zero _
      have hαQ_nz : αQ a_nz ≠ 0 := by
        dsimp only [αQ]
        exact Int.cast_ne_zero.mpr hα_nz
      have ha_zero := congrFun hdet_mul a_nz
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha_zero
      exact hαQ_nz ((mul_eq_zero.mp ha_zero).resolve_left hM_det)
