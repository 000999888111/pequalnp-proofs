import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_477

open Finset Module

theorem count {k r m : ℕ} (Q : Finset (Finset (Fin k)))
    (hr : ∀ T ∈ Q, T.card ≤ r)
    (h : ∀ i j : Fin k, i ≠ j → m ≤ (Q.filter (fun T => i ∈ T ∧ j ∈ T)).card) :
    k * (k - 1) * m ≤ Q.card * (r * (r - 1)) := by
  have key : ∑ p ∈ (univ : Finset (Fin k)).offDiag, (Q.filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)).card
      = ∑ T ∈ Q, T.offDiag.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun T _ => ?_)
    rw [← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag, mem_univ, true_and]
    tauto
  have lo : (univ : Finset (Fin k)).offDiag.card * m ≤
      ∑ p ∈ (univ : Finset (Fin k)).offDiag, (Q.filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)).card := by
    have := card_nsmul_le_sum (univ : Finset (Fin k)).offDiag
      (fun p => (Q.filter (fun T => p.1 ∈ T ∧ p.2 ∈ T)).card) m
      (fun p hp => h p.1 p.2 (mem_offDiag.1 hp).2.2)
    simpa [smul_eq_mul] using this
  have hi : ∑ T ∈ Q, T.offDiag.card ≤ Q.card * (r * (r - 1)) := by
    calc ∑ T ∈ Q, T.offDiag.card ≤ ∑ T ∈ Q, r * (r - 1) := by
          refine sum_le_sum (fun T hT => ?_)
          rw [offDiag_card]
          have h1 := hr T hT
          calc T.card * T.card - T.card = T.card * (T.card - 1) := by rw [Nat.mul_sub_one]
            _ ≤ r * (r - 1) := Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
      _ = Q.card * (r * (r - 1)) := by rw [sum_const, smul_eq_mul]
  have hc : (univ : Finset (Fin k)).offDiag.card = k * (k - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  rw [hc] at lo
  omega

theorem kern0 {k : ℕ} (S : Finset (Finset (Fin k))) (i j : Fin k) (hij : i ≠ j)
    (hS : ∀ T ∈ S, i ∈ T ∧ j ∈ T) (ht : S.card + 2 ≤ k) (hk : 3 ≤ k) :
    ∃ v : Fin k → ZMod 2, (∀ T ∈ S, ∑ l ∈ T, v l = 0) ∧
      v ∉ Submodule.span (ZMod 2) {Pi.single i 1, Pi.single j 1} := by
  let Φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    LinearMap.pi (fun T : S => ∑ l ∈ T.1, LinearMap.proj l)
  have hΦ : ∀ v T, Φ v T = ∑ l ∈ T.1, v l := by intro v T; simp [Φ]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hr : finrank (ZMod 2) (LinearMap.range Φ) ≤ S.card := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    exact this
  rw [Module.finrank_fin_fun] at hrk
  have hker : ¬ (LinearMap.ker Φ ≤ Submodule.span (ZMod 2) {Pi.single i 1, Pi.single j 1}) := by
    intro hle
    rcases S.eq_empty_or_nonempty with hE | ⟨T0, hT0⟩
    · have h2 : finrank (ZMod 2) (Submodule.span (ZMod 2)
          ({Pi.single i 1, Pi.single j 1} : Set (Fin k → ZMod 2))) ≤ 2 := by
        have := finrank_span_finset_le_card (R := ZMod 2)
          ({Pi.single i 1, Pi.single j 1} : Finset (Fin k → ZMod 2))
        simp only [Finset.coe_insert, Finset.coe_singleton] at this
        exact this.trans Finset.card_le_two
      have := Submodule.finrank_mono hle
      have h0 : S.card = 0 := Finset.card_eq_zero.2 hE
      omega
    · have hle2 : LinearMap.ker Φ ≤ Submodule.span (ZMod 2) {Pi.single i 1 + Pi.single j 1} := by
        intro v hv
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hle hv)
        have h0 : Φ (a • Pi.single i 1 + b • Pi.single j 1) ⟨T0, hT0⟩ = 0 := by
          rw [LinearMap.mem_ker.1 hv]; rfl
        rw [hΦ] at h0
        simp [Finset.sum_add_distrib, Pi.single_apply, (hS T0 hT0).1, (hS T0 hT0).2] at h0
        have z : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        rw [Submodule.mem_span_singleton]
        exact ⟨a, by rw [z a b h0, smul_add]⟩
      have := Submodule.finrank_mono hle2
      have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2)
          ({Pi.single i 1 + Pi.single j 1} : Set (Fin k → ZMod 2))) ≤ 1 := by
        have := finrank_span_finset_le_card (R := ZMod 2)
          ({Pi.single i 1 + Pi.single j 1} : Finset (Fin k → ZMod 2))
        simp only [Finset.coe_singleton, Finset.card_singleton] at this
        exact this
      have := S.card_pos.2 ⟨T0, hT0⟩
      omega
  obtain ⟨v, hv, hvn⟩ := IsConcreteLE.not_le_iff_exists.1 hker
  refine ⟨v, fun T hT => ?_, hvn⟩
  have := congrFun (LinearMap.mem_ker.1 hv) ⟨T, hT⟩
  rw [hΦ] at this
  exact this

theorem conv {k : ℕ} (v : Fin k → ZMod 2) (T : Finset (Fin k)) :
    ((∑ l ∈ T, v l) = 0) ↔ ((univ.filter (fun l => v l = 1)) ∩ T).card % 2 = 0 := by
  have e : ∑ l ∈ T, v l = ∑ l ∈ T, if v l = 1 then (1 : ZMod 2) else 0 :=
    sum_congr rfl (fun l _ => by generalize v l = x; revert x; decide)
  rw [e, sum_boole]
  have : T.filter (fun l => v l = 1) = (univ.filter (fun l => v l = 1)) ∩ T := by
    ext; simp; tauto
  rw [this, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]

theorem notsub {k : ℕ} (v : Fin k → ZMod 2) (i j : Fin k) (hij : i ≠ j)
    (hv : v ∉ Submodule.span (ZMod 2) {Pi.single i 1, Pi.single j 1}) :
    ¬ (univ.filter (fun l => v l = 1)) ⊆ {i, j} := by
  intro hsub
  apply hv
  rw [Submodule.mem_span_pair]
  refine ⟨v i, v j, ?_⟩
  funext l
  have z : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  by_cases hi : l = i
  · subst hi
    simp [hij]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · have : v l ≠ 1 := by
        intro h1
        have := hsub (mem_filter.2 ⟨mem_univ l, h1⟩)
        simp [hi, hj] at this
      simp [hi, hj, z _ this]

theorem kern {k : ℕ} {d : DecidableEq (Fin k)} (S : Finset (Finset (Fin k))) (i j : Fin k)
    (hij : i ≠ j) (hS : ∀ T ∈ S, i ∈ T ∧ j ∈ T) (ht : S.card + 2 ≤ k) (hk : 3 ≤ k) :
    ∃ H : Finset (Fin k), (∀ T ∈ S, (H ∩ T).card % 2 = 0) ∧ ¬ H ⊆ {i, j} := by
  obtain rfl : d = instDecidableEqFin k := Subsingleton.elim _ _
  obtain ⟨v, hv0, hvn⟩ := kern0 S i j hij hS ht hk
  exact ⟨univ.filter (fun l => v l = 1), fun T hT => (conv v T).1 (hv0 T hT), notsub v i j hij hvn⟩

theorem pair {β : Type} {d : DecidableEq β} {d2 : DecidableEq (Finset β)} (X Y P : Finset β)
    (h1 : ∀ T ∈ X, T ∉ P → T ∈ Y) (h2 : ∀ T ∈ Y, T ∈ P → T ∈ X) :
    ∀ U ∈ ({X, Y} : Finset (Finset β)), ∀ V ∈ ({X, Y} : Finset (Finset β)),
      ((U ∩ V) \ P) ∪ ((U ∪ V) ∩ P) ∈ ({X, Y} : Finset (Finset β)) ∧
      ((U ∪ V) \ P) ∪ ((U ∩ V) ∩ P) ∈ ({X, Y} : Finset (Finset β)) := by
  have eX : ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) = X := by
    ext T; simp only [mem_union, mem_sdiff, mem_inter]; have := h1 T; have := h2 T; tauto
  have eX' : ((Y ∩ X) \ P) ∪ ((Y ∪ X) ∩ P) = X := by
    ext T; simp only [mem_union, mem_sdiff, mem_inter]; have := h1 T; have := h2 T; tauto
  have eY : ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) = Y := by
    ext T; simp only [mem_union, mem_sdiff, mem_inter]; have := h1 T; have := h2 T; tauto
  have eY' : ((Y ∪ X) \ P) ∪ ((Y ∩ X) ∩ P) = Y := by
    ext T; simp only [mem_union, mem_sdiff, mem_inter]; have := h1 T; have := h2 T; tauto
  have eZ : ∀ Z : Finset β, ((Z ∩ Z) \ P) ∪ ((Z ∪ Z) ∩ P) = Z := by
    intro Z; ext T; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have eZ' : ∀ Z : Finset β, ((Z ∪ Z) \ P) ∪ ((Z ∩ Z) ∩ P) = Z := by
    intro Z; ext T; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  intro U hU V hV
  simp only [mem_insert, mem_singleton] at hU hV
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;>
    simp only [eX, eX', eY, eY', eZ, eZ', mem_insert, mem_singleton, true_or, or_true, and_self]

theorem core {k : ℕ} {i1 : DecidableEq (Fin k)} {i2 : DecidableEq (Finset (Fin k))}
    {i3 : DecidableEq (Finset (Finset (Fin k)))}
    (Q : Finset (Finset (Fin k))) (i j : Fin k) (hij : i ≠ j)
    (enc : Finset (Fin k) → Finset (Finset (Fin k)))
    (henc : ∀ x T, T ∈ enc x ↔ T ∈ Q ∧ (x ∩ T).card % 2 = 1)
    (H : Finset (Fin k)) (hH : ∀ T ∈ Q, i ∈ T → j ∈ T → (H ∩ T).card % 2 = 0)
    (hHs : ¬ H ⊆ {i, j}) :
    ∃ A : Finset (Finset (Fin k)), A.card = 4 ∧
    ∃ (P : Finset (Finset (Fin k))) (F : Fin 2 → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧
      (∀ W, W ∈ A.image enc ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧
        ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j := by
  obtain ⟨H', mH'⟩ : ∃ H' : Finset (Fin k), ∀ l, l ∈ H' ↔ (l ∈ H ↔ l ≠ j) :=
    ⟨symmDiff H {j}, fun l => by rw [Finset.mem_symmDiff]; simp only [mem_singleton]; tauto⟩
  have hH's : ¬ H' ⊆ {i, j} := by
    intro hs; apply hHs; intro l hl
    by_cases hlj : l = j
    · simp [hlj]
    · exact hs ((mH' l).2 (iff_of_true hl hlj))
  have par : ∀ T, (H' ∩ T).card % 2 = 1 ↔ ((H ∩ T).card % 2 = 1 ↔ j ∉ T) := by
    intro T
    by_cases hjT : j ∈ T
    · by_cases hjH : j ∈ H
      · have e : H' ∩ T = (H ∩ T).erase j := by
          ext l; simp only [mem_inter, mem_erase, mH']
          by_cases hl : l = j
          · subst hl; tauto
          · tauto
        have hm : j ∈ H ∩ T := mem_inter.2 ⟨hjH, hjT⟩
        rw [e, card_erase_of_mem hm]
        have := card_pos.2 ⟨j, hm⟩
        simp only [hjT, not_true_eq_false, iff_false]
        omega
      · have e : H' ∩ T = insert j (H ∩ T) := by
          ext l; simp only [mem_inter, mem_insert, mH']
          by_cases hl : l = j
          · subst hl; tauto
          · tauto
        rw [e, card_insert_of_notMem (by simp [hjH])]
        simp only [hjT, not_true_eq_false, iff_false]
        omega
    · have e : H' ∩ T = H ∩ T := by
        ext l; simp only [mem_inter, mH']
        by_cases hl : l = j
        · subst hl; tauto
        · tauto
      rw [e]; simp [hjT]
  have n1 : (∅ : Finset (Fin k)) ≠ {i} := (Finset.singleton_ne_empty i).symm
  have n2 : (∅ : Finset (Fin k)) ≠ H := by rintro rfl; exact hHs (Finset.empty_subset _)
  have n3 : (∅ : Finset (Fin k)) ≠ H' := by rintro rfl; exact hH's (Finset.empty_subset _)
  have sI : ({i} : Finset (Fin k)) ⊆ {i, j} := Finset.singleton_subset_iff.2 (mem_insert_self _ _)
  have n4 : ({i} : Finset (Fin k)) ≠ H := by rintro rfl; exact hHs sI
  have n5 : ({i} : Finset (Fin k)) ≠ H' := by rintro rfl; exact hH's sI
  have n6 : H ≠ H' := by
    intro e; have h := mH' j; rw [← e] at h
    by_cases hj : j ∈ H <;> simp [hj] at h
  refine ⟨{∅, {i}, H, H'}, ?_, Q.filter (fun T => j ∈ T ∧ (H ∩ T).card % 2 = 1),
    ![{enc ∅, enc {i}}, {enc H, enc H'}], filter_subset _ _, ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [n1, n2, n3]), card_insert_of_notMem (by simp [n4, n5]),
      card_insert_of_notMem (by simp [n6]), card_singleton]
  · intro W
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine pair (enc ∅) (enc {i}) _ ?_ ?_
      · intro T hT
        simp [henc] at hT
      · intro T hT hP
        exfalso
        rw [henc] at hT
        rw [mem_filter] at hP
        have hi : i ∈ T := by
          by_contra hi
          rw [Finset.singleton_inter_of_notMem hi, card_empty] at hT
          simp at hT
        have := hH T hT.1 hi hP.2.1
        omega
    · refine pair (enc H) (enc H') _ ?_ ?_
      · intro T hT hP
        rw [henc] at hT ⊢
        rw [mem_filter] at hP
        have hj : j ∉ T := fun hj => hP ⟨hT.1, hj, hT.2⟩
        exact ⟨hT.1, (par T).2 (iff_of_true hT.2 hj)⟩
      · intro T _ hP
        rw [mem_filter] at hP
        exact (henc H T).2 ⟨hP.1, hP.2.2⟩

end PEqualNP.Outside.L_pcx_477

theorem PEqualNP.Outside.L_pcx_477 :
letI : ∀ H : Prop, Decidable H := Classical.propDecidable
∀ (k r : Nat) (Q : Finset (Finset (Fin k))),
  3 ≤ k → (∀ T ∈ Q, T.card ≤ r) →
  let enc := fun (x : Finset (Fin k)) =>
    Q.filter (fun T => (x ∩ T).card % 2 = 1)
  let coverable := fun (A : Finset (Finset (Fin k))) (b : Nat) =>
    ∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧
      (∀ W, W ∈ A.image enc ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧
        ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j
  (∀ A : Finset (Finset (Fin k)), A.card = 4 → ¬ coverable A 2) →
    (∀ i j : Fin k, i ≠ j →
      k - 1 ≤ (Q.filter (fun T => i ∈ T ∧ j ∈ T)).card) ∧
    k * (k - 1) ^ 2 ≤ Q.card * r * (r - 1) := by
  intro k r Q hk hr enc coverable hA
  have h1 : ∀ i j : Fin k, i ≠ j → k - 1 ≤ (Q.filter (fun T => i ∈ T ∧ j ∈ T)).card := by
    intro i j hij
    by_contra hlt
    obtain ⟨H, hH0, hHs⟩ := PEqualNP.Outside.L_pcx_477.kern
      (d := fun a b => Classical.propDecidable (a = b)) (Q.filter (fun T => i ∈ T ∧ j ∈ T))
      i j hij (fun T hT => (Finset.mem_filter.1 hT).2) (by omega) hk
    obtain ⟨A, hA4, P, F, e1, e2, e3⟩ := PEqualNP.Outside.L_pcx_477.core
      (i1 := fun a b => Classical.propDecidable (a = b))
      (i2 := fun a b => Classical.propDecidable (a = b))
      (i3 := fun a b => Classical.propDecidable (a = b)) Q i j hij enc
      (fun x T => @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _) H
      (fun T hT hi hj => hH0 T (Finset.mem_filter.2 ⟨hT, hi, hj⟩)) hHs
    exact hA A hA4 ⟨P, F, e1, e2, e3⟩
  refine ⟨fun i j hij => by convert h1 i j hij, ?_⟩
  have := PEqualNP.Outside.L_pcx_477.count Q hr h1
  calc k * (k - 1) ^ 2 = k * (k - 1) * (k - 1) := by ring
    _ ≤ Q.card * (r * (r - 1)) := this
    _ = Q.card * r * (r - 1) := by ring
