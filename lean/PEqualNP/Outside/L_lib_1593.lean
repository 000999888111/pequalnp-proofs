import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1593_aux

lemma alt_sum_powerset_eq {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℤ) ^ (A \ S).card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a s \ x).card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ (s \ x).card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.insert_sdiff_of_notMem _ hax, Finset.card_insert_of_notMem (by simp [ha])]
          ring
        have h2 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a s \ insert a x).card =
            ∑ x ∈ s.powerset, (-1 : ℤ) ^ (s \ x).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert, Finset.erase_eq_of_notMem (by simp [ha])]
        rw [h1, h2, neg_add_cancel]
        simp [Finset.insert_ne_empty]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using congrArg (Finset.erase · a) hxy
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

lemma alt_sum_powerset_two_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ S ∈ A.powerset, (-1 : ℤ) ^ (A \ S).card * (2 : ℤ) ^ S.card = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a s \ x).card * (2 : ℤ) ^ x.card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ (s \ x).card * (2 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.insert_sdiff_of_notMem _ hax, Finset.card_insert_of_notMem (by simp [ha])]
          ring
        have h2 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a s \ insert a x).card * (2 : ℤ) ^ (insert a x).card =
            2 * ∑ x ∈ s.powerset, (-1 : ℤ) ^ (s \ x).card * (2 : ℤ) ^ x.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert,
              Finset.erase_eq_of_notMem (by simp [ha]), Finset.card_insert_of_notMem hax]
          ring
        rw [h1, h2, ih]
        ring
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using congrArg (Finset.erase · a) hxy
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

lemma alt_sum_cancel {α : Type*} [DecidableEq α] (T : Finset α) (f : Finset α → ℤ)
    (j : α) (hj : j ∈ T) (hf : ∀ S ⊆ T, f (insert j S) = f S) :
    ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * f S = 0 := by
  have hT : insert j (T.erase j) = T := Finset.insert_erase hj
  rw [← hT, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have h1 : ∑ x ∈ (T.erase j).powerset, (-1 : ℤ) ^ (insert j (T.erase j) \ x).card * f x =
          - ∑ x ∈ (T.erase j).powerset, (-1 : ℤ) ^ ((T.erase j) \ x).card * f x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hjx : j ∉ x := fun h => (Finset.notMem_erase j T) (Finset.mem_powerset.mp hx h)
        rw [Finset.insert_sdiff_of_notMem _ hjx, Finset.card_insert_of_notMem (by simp)]
        ring
      have h2 : ∑ x ∈ (T.erase j).powerset, (-1 : ℤ) ^ (insert j (T.erase j) \ insert j x).card * f (insert j x) =
          ∑ x ∈ (T.erase j).powerset, (-1 : ℤ) ^ ((T.erase j) \ x).card * f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxT : x ⊆ T := (Finset.mem_powerset.mp hx).trans (Finset.erase_subset j T)
        rw [Finset.insert_sdiff_insert, Finset.sdiff_insert,
            Finset.erase_eq_of_notMem (by simp), hf x hxT]
      rw [h1, h2, neg_add_cancel]
    · intro x hx y hy hxy
      have hjx : j ∉ x := fun h => (Finset.notMem_erase j T) (Finset.mem_powerset.mp hx h)
      have hjy : j ∉ y := fun h => (Finset.notMem_erase j T) (Finset.mem_powerset.mp hy h)
      simpa [Finset.erase_insert hjx, Finset.erase_insert hjy] using congrArg (Finset.erase · j) hxy
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    exact Finset.notMem_erase j T (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self j y))

lemma alt_sum_subset_ind {α : Type*} [DecidableEq α] (E R : Finset α) (hRE : R ⊆ E) :
    ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card * (if R ⊆ X then (1 : ℤ) else 0) =
      if R = E then 1 else 0 := by
  have hrew : ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card * (if R ⊆ X then (1 : ℤ) else 0) =
      ∑ Y ∈ (E \ R).powerset, (-1 : ℤ) ^ ((E \ R) \ Y).card := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun X _ => X \ R) ?_ ?_ ?_ ?_
    · intro X hX
      rw [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hX.1 subset_rfl
    · intro X1 hX1 X2 hX2 heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hX1 hX2
      have e1 : X1 = (X1 \ R) ∪ R := (Finset.sdiff_union_of_subset hX1.2).symm
      have e2 : X2 = (X2 \ R) ∪ R := (Finset.sdiff_union_of_subset hX2.2).symm
      rw [e1, e2, heq]
    · intro Y hY
      rw [Finset.mem_powerset] at hY
      refine ⟨Y ∪ R, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hY.trans Finset.sdiff_subset) hRE, Finset.subset_union_right⟩
      · have hdisj : Disjoint Y R := Disjoint.mono_left hY Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
    · intro X hX
      rw [Finset.mem_filter, Finset.mem_powerset] at hX
      have hset : E \ X = (E \ R) \ (X \ R) := by
        ext a
        simp only [Finset.mem_sdiff]
        tauto
      rw [hset]
  rw [hrew, alt_sum_powerset_eq]
  have hiff : E \ R = ∅ ↔ R = E := by
    constructor
    · intro h
      exact Finset.Subset.antisymm hRE (Finset.sdiff_eq_empty_iff_subset.mp h)
    · intro h; subst h; simp
  by_cases h : R = E
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma mobius_inv_finset {α : Type*} [DecidableEq α] (Z : Finset α) (f : Finset α → ℤ)
    (Y : Finset α) (hYZ : Y ⊆ Z) :
    ∑ T ∈ Y.powerset, (∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * f S) = f Y := by
  have h1 : ∑ T ∈ Y.powerset, ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * f S =
      ∑ T ∈ Y.powerset, ∑ S ∈ Y.powerset, (if S ⊆ T then (-1 : ℤ) ^ (T \ S).card * f S else 0) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hST => ⟨hST.trans (Finset.mem_powerset.mp hT), hST⟩, fun h => h.2⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ S ∈ Y.powerset,
      ∑ T ∈ Y.powerset, (if S ⊆ T then (-1 : ℤ) ^ (T \ S).card * f S else 0) =
        if S = Y then f S else 0 := by
    intro S hS
    have hSY : S ⊆ Y := Finset.mem_powerset.mp hS
    have hrew : ∑ T ∈ Y.powerset, (if S ⊆ T then (-1 : ℤ) ^ (T \ S).card * f S else 0) =
        (∑ U ∈ (Y \ S).powerset, (-1 : ℤ) ^ ((Y \ S) \ U).card) * f S := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ => Y \ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff subset_rfl hT.2
      · intro T1 hT1 T2 hT2 heq
        rw [Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
        have e1 : T1 = Y \ (Y \ T1) := (Finset.sdiff_sdiff_eq_self hT1.1).symm
        have e2 : T2 = Y \ (Y \ T2) := (Finset.sdiff_sdiff_eq_self hT2.1).symm
        rw [e1, e2, heq]
      · intro U hU
        rw [Finset.mem_powerset] at hU
        refine ⟨Y \ U, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro a ha
          rw [Finset.mem_sdiff]
          exact ⟨hSY ha, fun haU => (Finset.mem_sdiff.mp (hU haU)).2 ha⟩
        · exact Finset.sdiff_sdiff_eq_self (hU.trans Finset.sdiff_subset)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hset : T \ S = (Y \ S) \ (Y \ T) := by
          ext a
          simp only [Finset.mem_sdiff]
          constructor
          · intro ⟨haT, haS⟩
            exact ⟨⟨hT.1 haT, haS⟩, fun ⟨_, hna⟩ => hna haT⟩
          · intro ⟨⟨haY, haS⟩, hnot⟩
            refine ⟨?_, haS⟩
            by_contra hna
            exact hnot ⟨haY, hna⟩
        rw [hset]
    rw [hrew, alt_sum_powerset_eq]
    have hiff : Y \ S = ∅ ↔ S = Y := by
      constructor
      · intro h; exact Finset.Subset.antisymm hSY (Finset.sdiff_eq_empty_iff_subset.mp h)
      · intro h; subst h; simp
    by_cases h : S = Y
    · rw [if_pos (hiff.mpr h), one_mul, if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), zero_mul, if_neg h]
  rw [Finset.sum_congr rfl h2]
  simp

lemma count_term_cast {k : ℕ} (E X : Finset (Fin k)) (hNe : E.Nonempty) :
    ((2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ) : ℤ) =
      (2 : ℤ) ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) := by
  by_cases hEX : E ⊆ X
  · rw [if_pos hEX, if_pos hEX]
    have hge : 2 ≤ 2 ^ (X ∩ E).card := by
      have h1 : 1 ≤ (X ∩ E).card := by
        rw [Finset.inter_eq_right.mpr hEX]
        exact Finset.one_le_card.mpr hNe
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (X ∩ E).card := Nat.pow_le_pow_right (by norm_num) h1
    rw [Nat.cast_sub hge]
    norm_cast
  · rw [if_neg hEX, if_neg hEX]
    simp

lemma count_cast {k : ℕ} (H : Finset (Finset (Fin k))) (hNe : ∀ E ∈ H, E.Nonempty) (X : Finset (Fin k)) :
    ((1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) =
      1 + ∑ E ∈ H, ((2 : ℤ) ^ (X ∩ E).card - (if E ⊆ X then 2 else 0)) := by
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun E hE => count_term_cast E X (hNe E hE)

lemma count_pos {k : ℕ} (H : Finset (Finset (Fin k))) (X : Finset (Fin k)) :
    1 ≤ 1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ) := by
  omega

lemma alt_sum_count_at_edge {k : ℕ} (H : Finset (Finset (Fin k)))
    (hNe : ∀ E ∈ H, E.Nonempty) (hAnti : ∀ E ∈ H, ∀ T ∈ H, E ⊆ T → E = T)
    (E : Finset (Fin k)) (hE : E ∈ H) :
    ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
      ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) = -1 := by
  have hrew : ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
      ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) =
      ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card +
      ∑ E' ∈ H, ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
        ((2 : ℤ) ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0)) := by
    have hstep : ∀ X ∈ E.powerset,
        (-1 : ℤ) ^ (E \ X).card *
          ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) =
        (-1 : ℤ) ^ (E \ X).card +
          ∑ E' ∈ H, (-1 : ℤ) ^ (E \ X).card *
            ((2 : ℤ) ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0)) := by
      intro X _
      rw [count_cast H hNe X, mul_add, mul_one, Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
  rw [hrew, alt_sum_powerset_eq, if_neg (Finset.nonempty_iff_ne_empty.mp (hNe E hE)), zero_add]
  have hsingle : ∀ E' ∈ H,
      ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
        ((2 : ℤ) ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0)) =
      if E' = E then -1 else 0 := by
    intro E' hE'
    by_cases heq : E' = E
    · subst E'
      rw [if_pos rfl]
      have hsplit : ∀ X ∈ E.powerset,
          (-1 : ℤ) ^ (E \ X).card * ((2 : ℤ) ^ (X ∩ E).card - (if E ⊆ X then 2 else 0)) =
          (-1 : ℤ) ^ (E \ X).card * (2 : ℤ) ^ X.card -
          (if X = E then 2 else 0) := by
        intro X hX
        have hXE : X ⊆ E := Finset.mem_powerset.mp hX
        rw [Finset.inter_eq_left.mpr hXE, mul_sub]
        congr 1
        by_cases hEX : E ⊆ X
        · have hXeq : X = E := Finset.Subset.antisymm hXE hEX
          subst hXeq; simp
        · have hXne : X ≠ E := fun h => hEX (h ▸ subset_rfl)
          simp [hEX, hXne]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, alt_sum_powerset_two_pow]
      simp
    · rw [if_neg heq]
      have hnotSub : ¬ (E ⊆ E') := fun h => heq (hAnti E hE E' hE' h).symm
      obtain ⟨j, hjE, hjE'⟩ := Finset.not_subset.mp hnotSub
      refine alt_sum_cancel E (fun X => (2 : ℤ) ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0)) j hjE ?_
      intro X hXE
      have h1 : insert j X ∩ E' = X ∩ E' := by
        ext a; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | haX, haE'⟩
          · exact absurd haE' hjE'
          · exact ⟨haX, haE'⟩
        · rintro ⟨haX, haE'⟩; exact ⟨Or.inr haX, haE'⟩
      have h2 : ¬ (E' ⊆ X) := fun h => heq (hAnti E' hE' E hE (h.trans hXE))
      have h3 : ¬ (E' ⊆ insert j X) := fun h =>
        heq (hAnti E' hE' E hE (h.trans (Finset.insert_subset hjE hXE)))
      rw [h1, if_neg h2, if_neg h3]
  rw [Finset.sum_congr rfl hsingle]
  simp [hE]

open Classical in
lemma necessity {k : ℕ} (H : Finset (Finset (Fin k)))
    (hNe : ∀ E ∈ H, E.Nonempty) (hAnti : ∀ E ∈ H, ∀ T ∈ H, E ⊆ T → E = T)
    (u : Fin k → ℕ)
    (hReal : ∃ (n K : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ)
      (p : Fin k → Fin n) (I O : Finset (Fin n)),
      Function.Injective p ∧ (∀ i, w (p i) = u i) ∧
      ∀ X : Finset (Fin k),
        let fits := fun C : Finset (Fin n) => I ⊆ C ∧ Disjoint C O ∧
          (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)
        (∀ C, fits C → K ≤ C.sum w) ∧
        (Finset.univ.filter (fun C => fits C ∧ C.sum w = K)).card =
          1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ)) :
    ∀ E ∈ H, ∃ i ∈ E, 0 < u i := by
  classical
  rcases hReal with ⟨n, K, G, w, p, I, O, hp, hwp, hSpec⟩
  intro E hE
  by_contra hAllZero
  push_neg at hAllZero
  have hu0 : ∀ i ∈ E, u i = 0 := fun i hi => Nat.eq_zero_of_le_zero (hAllZero i hi)
  have hS0ne : (Finset.univ.filter (fun C : Finset (Fin n) =>
      (I ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ (∅ : Finset (Fin k)) ↔ p i ∈ C)) ∧
      C.sum w = K)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := (hSpec ∅).2
    rw [hemp, Finset.card_empty] at hc
    have hp1 := count_pos H ∅
    omega
  obtain ⟨C0, hC0⟩ := hS0ne
  rw [Finset.mem_filter] at hC0
  have hp_not_C0 : ∀ i : Fin k, p i ∉ C0 := fun i hi => by
    have := (hC0.2.1.2.2.2 i).mpr hi
    simp at this
  have hInd : ∀ i j : Fin k, ¬ G.Adj (p i) (p j) := fun i j hadj => by
    rcases hC0.2.1.2.2.1 (p i) (p j) hadj with h | h
    · exact hp_not_C0 i h
    · exact hp_not_C0 j h
  have hp_not_I : ∀ i : Fin k, p i ∉ I := fun i hi => hp_not_C0 i (hC0.2.1.1 hi)
  have hSEne : (Finset.univ.filter (fun C : Finset (Fin n) =>
      (I ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ E ↔ p i ∈ C)) ∧
      C.sum w = K)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := (hSpec E).2
    rw [hemp, Finset.card_empty] at hc
    have hp1 := count_pos H E
    omega
  obtain ⟨CE, hCE⟩ := hSEne
  rw [Finset.mem_filter] at hCE
  have hp_not_O : ∀ i ∈ E, p i ∉ O := fun i hi hiO => by
    have hiC : p i ∈ CE := (hCE.2.1.2.2.2 i).mp hi
    exact Finset.disjoint_left.mp hCE.2.1.2.1 hiC hiO
  let Vis : Finset (Fin n) := Finset.univ.image p
  let Hid : Finset (Fin n) := Finset.univ \ Vis
  let goodB : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun B => B ⊆ Hid ∧ I ⊆ B ∧ Disjoint B O ∧ B.sum w = K)
  let covB : Finset (Fin n) → Finset (Fin k) → Prop :=
    fun B X => ∀ v z, G.Adj v z → v ∈ B ∪ X.image p ∨ z ∈ B ∪ X.image p
  let req : Finset (Fin n) → Finset (Fin k) :=
    fun B => E.filter (fun i => ∃ z, G.Adj (p i) z ∧ z ∉ B)
  have hcardX : ∀ X ∈ E.powerset,
      ((Finset.univ.filter (fun C : Finset (Fin n) =>
        (I ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)) ∧
        C.sum w = K)).card : ℤ) =
      ∑ B ∈ goodB, (if covB B E ∧ req B ⊆ X then (1 : ℤ) else 0) := by
    intro X hX
    have hXE : X ⊆ E := Finset.mem_powerset.mp hX
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    apply congrArg (Nat.cast : ℕ → ℤ)
    refine Finset.card_bij (fun C _ => C ∩ Hid) ?_ ?_ ?_
    · intro C hC
      rw [Finset.mem_filter] at hC ⊢
      have hsplit : C = (C ∩ Hid) ∪ X.image p := by
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, Hid, Vis, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          by_cases hex : ∃ i, p i = v
          · rcases hex with ⟨i, rfl⟩
            right; exact ⟨i, (hC.2.1.2.2.2 i).mpr hv, rfl⟩
          · left; exact ⟨hv, hex⟩
        · rintro (⟨hv, _⟩ | ⟨i, hiX, rfl⟩)
          · exact hv
          · exact (hC.2.1.2.2.2 i).mp hiX
      have hdisj : Disjoint (C ∩ Hid) (X.image p) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_inter] at hv1
        rw [Finset.mem_image] at hv2
        rcases hv2 with ⟨i, _, rfl⟩
        exact (Finset.mem_sdiff.mp hv1.2).2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
      have hsumX : (X.image p).sum w = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hp h)]
        exact Finset.sum_eq_zero fun i hi => by rw [hwp i, hu0 i (hXE hi)]
      have hsumB : (C ∩ Hid).sum w = K := by
        have hs := hC.2.2
        rw [hsplit, Finset.sum_union hdisj, hsumX, add_zero] at hs
        exact hs
      have hIB : I ⊆ C ∩ Hid := by
        intro v hvI
        rw [Finset.mem_inter]
        refine ⟨hC.2.1.1 hvI, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩⟩
        rw [Finset.mem_image]
        rintro ⟨i, _, rfl⟩
        exact hp_not_I i hvI
      have hBO : Disjoint (C ∩ Hid) O := Disjoint.mono_left Finset.inter_subset_left hC.2.1.2.1
      have hcovX : covB (C ∩ Hid) X := by
        intro v z hadj
        rw [← hsplit]
        exact hC.2.1.2.2.1 v z hadj
      have hcovE : covB (C ∩ Hid) E := by
        intro v z hadj
        rcases hcovX v z hadj with hv | hz
        · left; exact Finset.union_subset_union_right (Finset.image_subset_image hXE) hv
        · right; exact Finset.union_subset_union_right (Finset.image_subset_image hXE) hz
      have hreq : req (C ∩ Hid) ⊆ X := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hi with ⟨hiE, z, hadj, hzB⟩
        rcases hcovX (p i) z hadj with hv | hz
        · rw [Finset.mem_union] at hv
          rcases hv with hB | hXp
          · exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) (Finset.mem_sdiff.mp (Finset.mem_inter.mp hB).2).2
          · rw [Finset.mem_image] at hXp
            rcases hXp with ⟨j, hjX, hji⟩
            exact (hp hji) ▸ hjX
        · rw [Finset.mem_union] at hz
          rcases hz with hB | hXp
          · exact absurd hB hzB
          · rw [Finset.mem_image] at hXp
            rcases hXp with ⟨j, _, rfl⟩
            exact absurd hadj (hInd i j)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, hIB, hBO, hsumB⟩, hcovE, hreq⟩
    · intro C1 hC1 C2 hC2 heq
      rw [Finset.mem_filter] at hC1 hC2
      ext v
      by_cases hex : ∃ i, p i = v
      · rcases hex with ⟨i, rfl⟩
        rw [← hC1.2.1.2.2.2 i, ← hC2.2.1.2.2.2 i]
      · have hvH : v ∈ Hid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa [Vis] using hex⟩
        have h1 : v ∈ C1 ∩ Hid ↔ v ∈ C1 := by simp [hvH]
        have h2 : v ∈ C2 ∩ Hid ↔ v ∈ C2 := by simp [hvH]
        rw [← h1, ← h2, heq]
    · intro B hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨hBgood, hcovE, hreq⟩
      rw [Finset.mem_filter] at hBgood
      rcases hBgood with ⟨_, hBHid, hIB, hBO, hsumB⟩
      refine ⟨B ∪ X.image p, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hdisj : Disjoint B (X.image p) := by
          rw [Finset.disjoint_left]
          intro v hvB hvX
          rw [Finset.mem_image] at hvX
          rcases hvX with ⟨i, _, rfl⟩
          exact (Finset.mem_sdiff.mp (hBHid hvB)).2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
        have hXO : Disjoint (X.image p) O := by
          rw [Finset.disjoint_left]
          intro v hvX hvO
          rw [Finset.mem_image] at hvX
          rcases hvX with ⟨i, hiX, rfl⟩
          exact hp_not_O i (hXE hiX) hvO
        have hsumX : (X.image p).sum w = 0 := by
          rw [Finset.sum_image (fun a _ b _ h => hp h)]
          exact Finset.sum_eq_zero fun i hi => by rw [hwp i, hu0 i (hXE hi)]
        refine ⟨Finset.mem_univ _, ⟨hIB.trans Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hBO, hXO⟩, ?_, ?_⟩, ?_⟩
        · intro v z hadj
          by_cases hvB : v ∈ B
          · left; exact Finset.mem_union_left _ hvB
          · by_cases hzB : z ∈ B
            · right; exact Finset.mem_union_left _ hzB
            · rcases hcovE v z hadj with hv | hz
              · rcases Finset.mem_union.mp hv with hv' | hvE
                · exact absurd hv' hvB
                · rcases Finset.mem_image.mp hvE with ⟨i, hiE, rfl⟩
                  left; exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (hreq (Finset.mem_filter.mpr ⟨hiE, z, hadj, hzB⟩)))
              · rcases Finset.mem_union.mp hz with hz' | hzE
                · exact absurd hz' hzB
                · rcases Finset.mem_image.mp hzE with ⟨i, hiE, rfl⟩
                  right; exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (hreq (Finset.mem_filter.mpr ⟨hiE, v, hadj.symm, hvB⟩)))
        · intro i
          simp only [Finset.mem_union, Finset.mem_image]
          constructor
          · intro hi; right; exact ⟨i, hi, rfl⟩
          · rintro (hB' | ⟨j, hjX, hji⟩)
            · exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) (Finset.mem_sdiff.mp (hBHid hB')).2
            · exact (hp hji) ▸ hjX
        · rw [Finset.sum_union hdisj, hsumB, hsumX, add_zero]
      · ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hvB | ⟨i, _, rfl⟩, hvH⟩
          · exact hvB
          · exact absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) (Finset.mem_sdiff.mp hvH).2
        · intro hvB
          exact ⟨Or.inl hvB, hBHid hvB⟩
  have hnonneg : (0 : ℤ) ≤ ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
      ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) := by
    have hrew : ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
        ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) =
        ∑ B ∈ goodB, ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card *
          (if covB B E ∧ req B ⊆ X then (1 : ℤ) else 0) := by
      have h1 : ∀ X ∈ E.powerset,
          (-1 : ℤ) ^ (E \ X).card *
            ((1 + ∑ E' ∈ H, (2 ^ (X ∩ E').card - (if E' ⊆ X then 2 else 0) : ℕ) : ℕ) : ℤ) =
          ∑ B ∈ goodB, (-1 : ℤ) ^ (E \ X).card * (if covB B E ∧ req B ⊆ X then (1 : ℤ) else 0) := by
        intro X hX
        rw [← (hSpec X).2, hcardX X hX, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hrew]
    refine Finset.sum_nonneg fun B _ => ?_
    by_cases hc : covB B E
    · have h2 : ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card * (if covB B E ∧ req B ⊆ X then (1 : ℤ) else 0) =
          ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card * (if req B ⊆ X then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun X _ => by simp [hc]
      rw [h2, alt_sum_subset_ind E (req B) (Finset.filter_subset _ E)]
      split_ifs <;> norm_num
    · have h2 : ∑ X ∈ E.powerset, (-1 : ℤ) ^ (E \ X).card * (if covB B E ∧ req B ⊆ X then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun X _ => by simp [hc]
      rw [h2]
  have hneg := alt_sum_count_at_edge H hNe hAnti E hE
  linarith

lemma mu_nonneg {k : ℕ} (H : Finset (Finset (Fin k)))
    (hNe : ∀ E ∈ H, E.Nonempty) (u : Fin k → ℕ)
    (hHit : ∀ E ∈ H, ∃ i ∈ E, 0 < u i)
    (A T : Finset (Fin k))
    (hA : A ⊆ Finset.univ.filter (fun i => 0 < u i))
    (hT : T ⊆ Finset.univ.filter (fun i => u i = 0)) :
    (0 : ℤ) ≤ ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card *
      ((1 + ∑ E ∈ H, (2 ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0) : ℕ) : ℕ) : ℤ) := by
  by_cases hTe : T = ∅
  · subst hTe; simp; positivity
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
    have hrew : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card *
        ((1 + ∑ E ∈ H, (2 ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0) : ℕ) : ℕ) : ℤ) =
        ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card +
        ∑ E ∈ H, ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card *
          ((2 : ℤ) ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0)) := by
      have h1 : ∀ S ∈ T.powerset,
          (-1 : ℤ) ^ (T \ S).card *
            ((1 + ∑ E ∈ H, (2 ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0) : ℕ) : ℕ) : ℤ) =
          (-1 : ℤ) ^ (T \ S).card +
            ∑ E ∈ H, (-1 : ℤ) ^ (T \ S).card *
              ((2 : ℤ) ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0)) := by
        intro S _
        rw [count_cast H hNe (A ∪ S), mul_add, mul_one, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    rw [hrew, alt_sum_powerset_eq, if_neg hTe, zero_add]
    refine Finset.sum_nonneg fun E hE => ?_
    by_cases hTE : T ⊆ E
    · have hdisjAT : Disjoint A T := by
        rw [Finset.disjoint_left]
        intro i hiA hiT
        have h1 := (Finset.mem_filter.mp (hA hiA)).2
        have h2 := (Finset.mem_filter.mp (hT hiT)).2
        omega
      have hcard : ∀ S ∈ T.powerset, ((A ∪ S) ∩ E).card = (A ∩ E).card + S.card := by
        intro S hS
        have hST : S ⊆ T := Finset.mem_powerset.mp hS
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hST.trans hTE),
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left hST hdisjAT)]
      have hsum1 : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * (2 : ℤ) ^ ((A ∪ S) ∩ E).card =
          (2 : ℤ) ^ (A ∩ E).card := by
        have h1 : ∀ S ∈ T.powerset,
            (-1 : ℤ) ^ (T \ S).card * (2 : ℤ) ^ ((A ∪ S) ∩ E).card =
            (2 : ℤ) ^ (A ∩ E).card * ((-1 : ℤ) ^ (T \ S).card * (2 : ℤ) ^ S.card) := by
          intro S hS; rw [hcard S hS, pow_add]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, alt_sum_powerset_two_pow, mul_one]
      have hsplit : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card *
          ((2 : ℤ) ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0)) =
          (2 : ℤ) ^ (A ∩ E).card -
          ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * (if E ⊆ A ∪ S then (2 : ℤ) else 0) := by
        have h1 : ∀ S ∈ T.powerset,
            (-1 : ℤ) ^ (T \ S).card * ((2 : ℤ) ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0)) =
            (-1 : ℤ) ^ (T \ S).card * (2 : ℤ) ^ ((A ∪ S) ∩ E).card -
            (-1 : ℤ) ^ (T \ S).card * (if E ⊆ A ∪ S then 2 else 0) := fun S _ => mul_sub _ _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hsum1]
      rw [hsplit]
      by_cases hEAT : E ⊆ A ∪ T
      · have hiff : ∀ S ∈ T.powerset, E ⊆ A ∪ S ↔ S = T := by
          intro S hS
          have hST : S ⊆ T := Finset.mem_powerset.mp hS
          constructor
          · intro hEAS
            refine Finset.Subset.antisymm hST ?_
            intro x hxT
            rcases Finset.mem_union.mp (hEAS (hTE hxT)) with hxA | hxS
            · exact absurd hxT (Finset.disjoint_left.mp hdisjAT hxA)
            · exact hxS
          · rintro rfl; exact hEAT
        have hsum2 : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * (if E ⊆ A ∪ S then (2 : ℤ) else 0) = 2 := by
          have h1 : ∀ S ∈ T.powerset,
              (-1 : ℤ) ^ (T \ S).card * (if E ⊆ A ∪ S then (2 : ℤ) else 0) =
              if S = T then 2 else 0 := by
            intro S hS
            simp only [hiff S hS]
            by_cases he : S = T
            · subst he; simp
            · simp [he]
          rw [Finset.sum_congr rfl h1]
          simp
        rw [hsum2]
        obtain ⟨i, hiE, hui⟩ := hHit E hE
        have hiA : i ∈ A ∩ E := by
          rw [Finset.mem_inter]
          refine ⟨?_, hiE⟩
          rcases Finset.mem_union.mp (hEAT hiE) with hiA | hiT
          · exact hiA
          · have hz := (Finset.mem_filter.mp (hT hiT)).2
            omega
        have h1 : 1 ≤ (A ∩ E).card := Finset.one_le_card.mpr ⟨i, hiA⟩
        have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (A ∩ E).card := by
          calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
            _ ≤ (2 : ℤ) ^ (A ∩ E).card := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h1
        linarith
      · have hsum2 : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * (if E ⊆ A ∪ S then (2 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          have hnot : ¬ (E ⊆ A ∪ S) := fun h => hEAT (h.trans (Finset.union_subset_union_right (Finset.mem_powerset.mp hS)))
          simp [hnot]
        rw [hsum2, sub_zero]
        positivity
    · obtain ⟨j, hjT, hjE⟩ := Finset.not_subset.mp hTE
      have h0 := alt_sum_cancel T (fun S => (2 : ℤ) ^ ((A ∪ S) ∩ E).card - (if E ⊆ A ∪ S then 2 else 0)) j hjT (by
        intro S _
        have h1 : (A ∪ insert j S) ∩ E = (A ∪ S) ∩ E := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨haA | rfl | haS, haE⟩
            · exact ⟨Or.inl haA, haE⟩
            · exact absurd haE hjE
            · exact ⟨Or.inr haS, haE⟩
          · rintro ⟨haA | haS, haE⟩
            · exact ⟨Or.inl haA, haE⟩
            · exact ⟨Or.inr (Or.inr haS), haE⟩
        have h2 : E ⊆ A ∪ insert j S ↔ E ⊆ A ∪ S := by
          constructor
          · intro hsub a haE
            rcases Finset.mem_union.mp (hsub haE) with haA | haJS
            · exact Finset.mem_union_left _ haA
            · rcases Finset.mem_insert.mp haJS with rfl | haS
              · exact absurd haE hjE
              · exact Finset.mem_union_right _ haS
          · intro hsub; exact hsub.trans (Finset.union_subset_union_right (Finset.subset_insert j S))
        simp only [h1, h2])
      rw [h0]

lemma list_length_filter_eq_card_fin {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length = (Finset.univ.filter (fun i : Fin L.length => p (L.get i) = true)).card := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hsplit : (Finset.univ.filter (fun i : Fin (hd :: tl).length => p ((hd :: tl).get i) = true)).card =
        (if p hd = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin tl.length => p (tl.get i) = true)).card := by
      have hcard : ∀ (f : Fin (tl.length + 1) → Bool),
          (Finset.univ.filter (fun i => f i = true)).card =
          (if f 0 = true then 1 else 0) + (Finset.univ.filter (fun i : Fin tl.length => f i.succ = true)).card := by
        intro f
        have := Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => if f i = true then (1 : ℕ) else 0)
        simpa [Finset.sum_boole] using this
      exact hcard (fun i => p ((hd :: tl).get i))
    rw [List.filter_cons, hsplit, ← ih]
    cases h : p hd <;> simp [h] <;> omega

open Classical in
lemma sufficiency {k : ℕ} (H : Finset (Finset (Fin k)))
    (hNe : ∀ E ∈ H, E.Nonempty) (u : Fin k → ℕ)
    (hHit : ∀ E ∈ H, ∃ i ∈ E, 0 < u i) :
    ∃ (n K : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ)
      (p : Fin k → Fin n) (I O : Finset (Fin n)),
      Function.Injective p ∧ (∀ i, w (p i) = u i) ∧
      ∀ X : Finset (Fin k),
        (∀ C : Finset (Fin n),
          (I ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)) →
          K ≤ C.sum w) ∧
        (Finset.univ.filter (fun C : Finset (Fin n) =>
          (I ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)) ∧
          C.sum w = K)).card =
          1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ) := by
  let P : Finset (Fin k) := Finset.univ.filter (fun i => 0 < u i)
  let Z : Finset (Fin k) := Finset.univ.filter (fun i => u i = 0)
  let cnt : Finset (Fin k) → ℕ :=
    fun X => 1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : ℕ)
  let muZ : Finset (Fin k) → Finset (Fin k) → ℤ :=
    fun A T => ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T \ S).card * (cnt (A ∪ S) : ℤ)
  let mu : Finset (Fin k) → Finset (Fin k) → ℕ := fun A T => (muZ A T).toNat
  have hmu_eq : ∀ A ∈ P.powerset, ∀ T ∈ Z.powerset, (mu A T : ℤ) = muZ A T := by
    intro A hA T hT
    exact Int.toNat_of_nonneg (mu_nonneg H hNe u hHit A T (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hT))
  have hsum_mu : ∀ A ∈ P.powerset, ∀ Y ∈ Z.powerset, ∑ T ∈ Y.powerset, mu A T = cnt (A ∪ Y) := by
    intro A hA Y hY
    have hYZ : Y ⊆ Z := Finset.mem_powerset.mp hY
    have hZ : (∑ T ∈ Y.powerset, (mu A T : ℤ)) = (cnt (A ∪ Y) : ℤ) := by
      have h1 : ∀ T ∈ Y.powerset, (mu A T : ℤ) = muZ A T := fun T hT =>
        hmu_eq A hA T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans hYZ))
      rw [Finset.sum_congr rfl h1]
      exact mobius_inv_finset Z (fun S => (cnt (A ∪ S) : ℤ)) Y hYZ
    exact_mod_cast hZ

  let tokList : List (Finset (Fin k) × Finset (Fin k)) :=
    (P.powerset ×ˢ Z.powerset).toList.flatMap (fun p => List.replicate (mu p.1 p.2) p)
  let M : ℕ := tokList.length
  have hM_pos : 0 < M := by
    have hmem : ((∅ : Finset (Fin k)), (∅ : Finset (Fin k))) ∈ (P.powerset ×ˢ Z.powerset).toList := by
      rw [Finset.mem_toList, Finset.mem_product]
      exact ⟨Finset.empty_mem_powerset P, Finset.empty_mem_powerset Z⟩
    have hmu0 : 0 < mu ∅ ∅ := by
      have h1 := hsum_mu ∅ (Finset.empty_mem_powerset P) ∅ (Finset.empty_mem_powerset Z)
      simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.union_empty] at h1
      rw [h1]
      exact count_pos H ∅
    have hmem2 : ((∅ : Finset (Fin k)), (∅ : Finset (Fin k))) ∈ tokList := by
      rw [List.mem_flatMap]
      exact ⟨(∅, ∅), hmem, List.mem_replicate.mpr ⟨Nat.ne_of_gt hmu0, rfl⟩⟩
    exact List.length_pos_of_mem hmem2
  let n : ℕ := k + k + M
  let W : ℕ := 1 + ∑ i : Fin k, u i
  let K : ℕ := (M - 1) * W + ∑ i ∈ P, u i
  let p : Fin k → Fin n := fun i => ⟨i.val, by omega⟩
  let q : Fin k → Fin n := fun i => ⟨k + i.val, by omega⟩
  let tokV : Fin M → Fin n := fun t => ⟨k + k + t.val, by omega⟩
  let tokA : Fin M → Finset (Fin k) := fun t => (tokList.get t).1
  let tokT : Fin M → Finset (Fin k) := fun t => (tokList.get t).2
  have hp_inj : Function.Injective p := fun a b h => Fin.ext (by simpa [p] using congrArg Fin.val h)
  have hq_inj : Function.Injective q := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [q] at this; omega)
  have htok_inj : Function.Injective tokV := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [tokV] at this; omega)
  have htok_mem : ∀ t : Fin M, tokA t ⊆ P ∧ tokT t ⊆ Z := by
    intro t
    have hm : tokList.get t ∈ tokList := List.get_mem tokList t
    rw [List.mem_flatMap] at hm
    rcases hm with ⟨pr, hpr, hrep⟩
    rw [List.mem_replicate] at hrep
    rw [Finset.mem_toList, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpr
    change (tokList.get t).1 ⊆ P ∧ (tokList.get t).2 ⊆ Z
    rw [hrep.2]
    exact hpr
  let w : Fin n → ℕ := fun v =>
    if h1 : v.val < k then u ⟨v.val, h1⟩
    else if h2 : v.val < k + k then u ⟨v.val - k, by omega⟩
    else W
  have hwp : ∀ i : Fin k, w (p i) = u i := fun i => by simp [w, p]
  have hwq : ∀ i : Fin k, w (q i) = u i := fun i => by
    have h1 : ¬ (k + i.val < k) := by omega
    have h2 : k + i.val < k + k := by omega
    simp [w, q, h1, h2]
  have hwtok : ∀ t : Fin M, w (tokV t) = W := fun t => by
    have h1 : ¬ (k + k + t.val < k) := by omega
    have h2 : ¬ (k + k + t.val < k + k) := by omega
    simp [w, tokV, h1, h2]
  let adjRaw : Fin n → Fin n → Prop := fun x y =>
    (∃ i ∈ P, (x = p i ∧ y = q i) ∨ (x = q i ∧ y = p i)) ∨
    (∃ t1 t2 : Fin M, t1 ≠ t2 ∧ x = tokV t1 ∧ y = tokV t2) ∨
    (∃ t : Fin M, ∃ i ∈ tokA t, (x = tokV t ∧ y = p i) ∨ (x = p i ∧ y = tokV t)) ∨
    (∃ t : Fin M, ∃ i ∈ P \ tokA t, (x = tokV t ∧ y = q i) ∨ (x = q i ∧ y = tokV t)) ∨
    (∃ t : Fin M, ∃ j ∈ tokT t, (x = tokV t ∧ y = p j) ∨ (x = p j ∧ y = tokV t))
  let G : SimpleGraph (Fin n) := {
    Adj := adjRaw
    symm := ⟨by
      intro x y h
      rcases h with ⟨i, hi, h1 | h1⟩ | ⟨t1, t2, hne, rfl, rfl⟩ |
        ⟨t, i, hi, h1 | h1⟩ | ⟨t, i, hi, h1 | h1⟩ | ⟨t, j, hj, h1 | h1⟩
      · exact Or.inl ⟨i, hi, Or.inr ⟨h1.2, h1.1⟩⟩
      · exact Or.inl ⟨i, hi, Or.inl ⟨h1.2, h1.1⟩⟩
      · exact Or.inr (Or.inl ⟨t2, t1, hne.symm, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, i, hi, Or.inr ⟨h1.2, h1.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨t, i, hi, Or.inl ⟨h1.2, h1.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, hi, Or.inr ⟨h1.2, h1.1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, hi, Or.inl ⟨h1.2, h1.1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, j, hj, Or.inr ⟨h1.2, h1.1⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, j, hj, Or.inl ⟨h1.2, h1.1⟩⟩)))⟩
    loopless := ⟨by
      intro x h
      rcases h with ⟨i, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨t1, t2, hne, rfl, h2⟩ |
        ⟨t, i, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨t, i, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ |
        ⟨t, j, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · have := congrArg Fin.val h2; dsimp [p, q] at this; omega
      · have := congrArg Fin.val h2; dsimp [p, q] at this; omega
      · exact hne (htok_inj h2)
      · have := congrArg Fin.val h2; dsimp [tokV, p] at this; omega
      · have := congrArg Fin.val h2; dsimp [tokV, p] at this; omega
      · have := congrArg Fin.val h2; dsimp [tokV, q] at this; omega
      · have := congrArg Fin.val h2; dsimp [tokV, q] at this; omega
      · have := congrArg Fin.val h2; dsimp [tokV, p] at this; omega
      · have := congrArg Fin.val h2; dsimp [tokV, p] at this; omega⟩
  }
  let O : Finset (Fin n) := Z.image q
  refine ⟨n, K, G, w, p, ∅, O, hp_inj, hwp, ?_⟩
  intro X
  let A : Finset (Fin k) := X ∩ P
  let Y : Finset (Fin k) := X ∩ Z
  have hXY : A ∪ Y = X := by
    ext i
    simp only [A, Y, P, Z, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hu : 0 < u i
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr ⟨h, by omega⟩
  have hA_sub : A ⊆ P := Finset.inter_subset_right
  have hY_sub : Y ⊆ Z := Finset.inter_subset_right

  let Pset : Finset (Fin n) := Finset.univ.image p
  let Qset : Finset (Fin n) := Finset.univ.image q
  let Tset : Finset (Fin n) := Finset.univ.image tokV
  have hPQT_univ : Pset ∪ Qset ∪ Tset = Finset.univ := by
    ext v
    simp only [Pset, Qset, Tset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : v.val < k
    · exact Or.inl (Or.inl ⟨⟨v.val, h1⟩, Fin.ext rfl⟩)
    · by_cases h2 : v.val < k + k
      · exact Or.inl (Or.inr ⟨⟨v.val - k, by omega⟩, Fin.ext (by dsimp [q]; omega)⟩)
      · exact Or.inr ⟨⟨v.val - (k + k), by omega⟩, Fin.ext (by dsimp [tokV]; omega)⟩
  have hdisjPQ : Disjoint Pset Qset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    have := congrArg Fin.val h; dsimp [p, q] at this; omega
  have hdisjPQT : Disjoint (Pset ∪ Qset) Tset := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
    rcases Finset.mem_union.mp h1 with hP | hQ
    · rcases Finset.mem_image.mp hP with ⟨i, _, h⟩
      have := congrArg Fin.val h; dsimp [p, tokV] at this; omega
    · rcases Finset.mem_image.mp hQ with ⟨i, _, h⟩
      have := congrArg Fin.val h; dsimp [q, tokV] at this; omega
  have hsum_decomp : ∀ C : Finset (Fin n),
      C.sum w = (C ∩ Pset).sum w + (C ∩ Qset).sum w + (C ∩ Tset).sum w := by
    intro C
    have hC : C = (C ∩ Pset) ∪ (C ∩ Qset) ∪ (C ∩ Tset) := by
      calc C = C ∩ Finset.univ := (Finset.inter_univ C).symm
        _ = C ∩ (Pset ∪ Qset ∪ Tset) := by rw [hPQT_univ]
        _ = (C ∩ Pset) ∪ (C ∩ Qset) ∪ (C ∩ Tset) := by
          rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have hd1 : Disjoint (C ∩ Pset) (C ∩ Qset) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjPQ
    have hd2 : Disjoint ((C ∩ Pset) ∪ (C ∩ Qset)) (C ∩ Tset) := by
      refine Disjoint.mono ?_ Finset.inter_subset_right hdisjPQT
      exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)
    conv_lhs => rw [hC]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hPQ_bound : ∀ C : Finset (Fin n), (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) →
      ∑ i ∈ P, u i ≤ (C ∩ Pset).sum w + (C ∩ Qset).sum w := by
    intro C hcov
    have hP_le : ∑ i ∈ P, (if p i ∈ C then u i else 0) ≤ (C ∩ Pset).sum w := by
      rw [← Finset.sum_filter]
      have hsub : (P.filter (fun i => p i ∈ C)).image p ⊆ C ∩ Pset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        exact Finset.mem_inter.mpr ⟨hi.2, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
      calc ∑ i ∈ P.filter (fun i => p i ∈ C), u i
          = ((P.filter (fun i => p i ∈ C)).image p).sum w := by
            rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
            exact Finset.sum_congr rfl fun i _ => (hwp i).symm
        _ ≤ (C ∩ Pset).sum w := Finset.sum_le_sum_of_subset hsub
    have hQ_le : ∑ i ∈ P, (if q i ∈ C then u i else 0) ≤ (C ∩ Qset).sum w := by
      rw [← Finset.sum_filter]
      have hsub : (P.filter (fun i => q i ∈ C)).image q ⊆ C ∩ Qset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        exact Finset.mem_inter.mpr ⟨hi.2, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩
      calc ∑ i ∈ P.filter (fun i => q i ∈ C), u i
          = ((P.filter (fun i => q i ∈ C)).image q).sum w := by
            rw [Finset.sum_image (fun a _ b _ h => hq_inj h)]
            exact Finset.sum_congr rfl fun i _ => (hwq i).symm
        _ ≤ (C ∩ Qset).sum w := Finset.sum_le_sum_of_subset hsub
    have hstep : ∑ i ∈ P, u i ≤
        ∑ i ∈ P, (if p i ∈ C then u i else 0) + ∑ i ∈ P, (if q i ∈ C then u i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hadj : G.Adj (p i) (q i) := Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
      rcases hcov (p i) (q i) hadj with h1 | h2
      · rw [if_pos h1]; omega
      · rw [if_pos h2]; omega
    omega
  have hT_bound : ∀ C : Finset (Fin n), (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) →
      (M - 1) * W ≤ (C ∩ Tset).sum w := by
    intro C hcov
    have hcard : M - 1 ≤ (C ∩ Tset).card := by
      by_contra hlt
      push_neg at hlt
      have hcardT : Tset.card = M := by
        rw [Finset.card_image_of_injective _ htok_inj, Finset.card_fin]
      have hmiss : 2 ≤ (Tset \ (C ∩ Tset)).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hcardT]
        omega
      obtain ⟨v1, hv1, v2, hv2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Tset \ (C ∩ Tset)).card)
      rw [Finset.mem_sdiff] at hv1 hv2
      rcases Finset.mem_image.mp hv1.1 with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.mp hv2.1 with ⟨t2, _, rfl⟩
      have htne : t1 ≠ t2 := fun h => hne (h ▸ rfl)
      have hadj : G.Adj (tokV t1) (tokV t2) := Or.inr (Or.inl ⟨t1, t2, htne, rfl, rfl⟩)
      rcases hcov (tokV t1) (tokV t2) hadj with hc1 | hc2
      · exact hv1.2 (Finset.mem_inter.mpr ⟨hc1, hv1.1⟩)
      · exact hv2.2 (Finset.mem_inter.mpr ⟨hc2, hv2.1⟩)
    have hsum : (C ∩ Tset).sum w = (C ∩ Tset).card * W := by
      have hconst : ∀ v ∈ C ∩ Tset, w v = W := by
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hv).2 with ⟨t, _, rfl⟩
        exact hwtok t
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hsum]
    exact Nat.mul_le_mul_right W hcard
  have hK_le : ∀ C : Finset (Fin n),
      (∅ ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)) →
      K ≤ C.sum w := by
    intro C hC
    rcases hC with ⟨_, _, hcov, _⟩
    rw [hsum_decomp C]
    have h1 := hPQ_bound C hcov
    have h2 := hT_bound C hcov
    dsimp [K]
    omega
  refine ⟨hK_le, ?_⟩

  let validTok : Finset (Fin M) := Finset.univ.filter (fun t => tokA t = A ∧ tokT t ⊆ Y)
  have hcard_tok : validTok.card = cnt X := by
    have h1 : validTok.card = ∑ T ∈ Y.powerset, (Finset.univ.filter (fun t : Fin M => tokA t = A ∧ tokT t = T)).card := by
      have hpart : validTok = Y.powerset.biUnion (fun T => Finset.univ.filter (fun t : Fin M => tokA t = A ∧ tokT t = T)) := by
        ext t
        simp only [validTok, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powerset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨tokT t, h2, h1, rfl⟩, fun ⟨T, hTY, h1, h2⟩ => ⟨h1, h2 ▸ hTY⟩⟩
      rw [hpart, Finset.card_biUnion]
      intro T1 _ T2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_filter] at ht1 ht2
      exact hne (ht1.2.2.symm.trans ht2.2.2)
    have h2 : ∀ T ∈ Y.powerset,
        (Finset.univ.filter (fun t : Fin M => tokA t = A ∧ tokT t = T)).card = mu A T := by
      intro T hT
      have hcount : (Finset.univ.filter (fun t : Fin M => tokA t = A ∧ tokT t = T)).card =
          tokList.count (A, T) := by
        rw [List.count_eq_length_filter]
        have hlen : (tokList.filter (fun x => decide (x = (A, T)))).length =
            (Finset.univ.filter (fun t : Fin M => tokList.get t = (A, T))).card := by
          simpa [M] using list_length_filter_eq_card_fin tokList (fun x => decide (x = (A, T)))
        have hEq : Finset.univ.filter (fun t : Fin M => tokA t = A ∧ tokT t = T) =
            Finset.univ.filter (fun t : Fin M => tokList.get t = (A, T)) := by
          ext t; simp [tokA, tokT, Prod.ext_iff]
        rw [hEq, ← hlen]
        rfl
      rw [hcount]
      have hnodup : (P.powerset ×ˢ Z.powerset).toList.Nodup := Finset.nodup_toList _
      have hmem : (A, T) ∈ (P.powerset ×ˢ Z.powerset).toList := by
        rw [Finset.mem_toList, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨hA_sub, (Finset.mem_powerset.mp hT).trans hY_sub⟩
      have hflat : ∀ (L : List (Finset (Fin k) × Finset (Fin k))), L.Nodup → (A, T) ∈ L →
          (L.flatMap (fun pr => List.replicate (mu pr.1 pr.2) pr)).count (A, T) = mu A T := by
        intro L hnd hm
        induction L with
        | nil => simp at hm
        | cons hd tl ih =>
          rw [List.flatMap_cons, List.count_append]
          rw [List.nodup_cons] at hnd
          rw [List.mem_cons] at hm
          rcases hm with rfl | htl
          · have h0 : (tl.flatMap (fun pr => List.replicate (mu pr.1 pr.2) pr)).count (A, T) = 0 := by
              rw [List.count_eq_zero]
              intro hmem'
              rw [List.mem_flatMap] at hmem'
              rcases hmem' with ⟨pr, hpr, hrep⟩
              rw [List.mem_replicate] at hrep
              exact hnd.1 (hrep.2 ▸ hpr)
            rw [h0, add_zero, List.count_replicate_self]
          · have hne : (A, T) ≠ hd := fun h => hnd.1 (h ▸ htl)
            have h0 : (List.replicate (mu hd.1 hd.2) hd).count (A, T) = 0 := by
              rw [List.count_eq_zero]
              intro hmem'
              exact hne (List.mem_replicate.mp hmem').2
            rw [h0, zero_add]
            exact ih hnd.2 htl
      exact hflat _ hnodup hmem
    rw [h1, Finset.sum_congr rfl h2, hsum_mu A (Finset.mem_powerset.mpr hA_sub) Y (Finset.mem_powerset.mpr hY_sub), hXY]
  let mkC : Fin M → Finset (Fin n) := fun t =>
    X.image p ∪ (P \ A).image q ∪ (Finset.univ.erase t).image tokV
  have hbij : validTok.card =
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        (∅ ⊆ C ∧ Disjoint C O ∧ (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)) ∧
        C.sum w = K)).card := by
    refine Finset.card_bij (fun t _ => mkC t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨_, hAt, hTt⟩
      refine Finset.mem_filter.mpr ?_
      have hdisjO : Disjoint (mkC t) O := by
        rw [Finset.disjoint_left]
        intro v hv hvO
        rcases Finset.mem_image.mp hvO with ⟨i, hiZ, rfl⟩
        rcases Finset.mem_union.mp hv with hvPQ | hvT
        · rcases Finset.mem_union.mp hvPQ with hvP | hvQ
          · rcases Finset.mem_image.mp hvP with ⟨j, _, h⟩
            have := congrArg Fin.val h; dsimp [p, q] at this; omega
          · rcases Finset.mem_image.mp hvQ with ⟨j, hjPA, h⟩
            have hji : j = i := hq_inj h
            subst hji
            have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjPA).1).2
            have h2 := (Finset.mem_filter.mp hiZ).2
            omega
        · rcases Finset.mem_image.mp hvT with ⟨s, _, h⟩
          have := congrArg Fin.val h; dsimp [tokV, q] at this; omega
      have hcov : ∀ v z, G.Adj v z → v ∈ mkC t ∨ z ∈ mkC t := by
        intro v z hadj
        rcases hadj with ⟨i, hiP, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t1, t2, hne, rfl, rfl⟩ |
          ⟨s, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨s, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨s, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_cases hiX : i ∈ X
          · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hiX))
          · right
            have hiPA : i ∈ P \ A := Finset.mem_sdiff.mpr ⟨hiP, fun h => hiX (Finset.mem_inter.mp h).1⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hiPA))
        · by_cases hiX : i ∈ X
          · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hiX))
          · left
            have hiPA : i ∈ P \ A := Finset.mem_sdiff.mpr ⟨hiP, fun h => hiX (Finset.mem_inter.mp h).1⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hiPA))
        · by_cases h1 : t1 = t
          · right; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨fun h => hne (h1.trans h.symm), Finset.mem_univ t2⟩))
          · left; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ t1⟩))
        · by_cases hs : s = t
          · subst hs; right
            have hiX : i ∈ X := (Finset.mem_inter.mp (hAt ▸ hi)).1
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hiX))
          · left; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        · by_cases hs : s = t
          · subst hs; left
            have hiX : i ∈ X := (Finset.mem_inter.mp (hAt ▸ hi)).1
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hiX))
          · right; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        · by_cases hs : s = t
          · subst hs; right
            rw [hAt] at hi
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hi))
          · left; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        · by_cases hs : s = t
          · subst hs; left
            rw [hAt] at hi
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hi))
          · right; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        · by_cases hs : s = t
          · subst hs; right
            have hjX : j ∈ X := (Finset.mem_inter.mp (hTt hj)).1
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hjX))
          · left; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
        · by_cases hs : s = t
          · subst hs; left
            have hjX : j ∈ X := (Finset.mem_inter.mp (hTt hj)).1
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hjX))
          · right; exact Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩))
      have hport : ∀ i : Fin k, i ∈ X ↔ p i ∈ mkC t := by
        intro i
        constructor
        · intro hiX; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hiX))
        · intro hpM
          rcases Finset.mem_union.mp hpM with hPQ | hT
          · rcases Finset.mem_union.mp hPQ with hP | hQ
            · rcases Finset.mem_image.mp hP with ⟨j, hjX, hji⟩
              exact (hp_inj hji) ▸ hjX
            · rcases Finset.mem_image.mp hQ with ⟨j, _, h⟩
              have := congrArg Fin.val h; dsimp [p, q] at this; omega
          · rcases Finset.mem_image.mp hT with ⟨s, _, h⟩
            have := congrArg Fin.val h; dsimp [p, tokV] at this; omega
      have hsum : (mkC t).sum w = K := by
        have hd1 : Disjoint (X.image p) ((P \ A).image q) :=
          Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
            (Finset.image_subset_image (Finset.subset_univ _)) hdisjPQ
        have hd2 : Disjoint (X.image p ∪ (P \ A).image q) ((Finset.univ.erase t).image tokV) :=
          Disjoint.mono (Finset.union_subset ((Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_left)
            ((Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_right))
            (Finset.image_subset_image (Finset.subset_univ _)) hdisjPQT
        rw [Finset.sum_union hd2, Finset.sum_union hd1]
        have hs1 : (X.image p).sum w = ∑ i ∈ A, u i := by
          rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
          rw [Finset.sum_congr rfl fun i _ => hwp i]
          rw [← hXY, Finset.sum_union]
          · have hz : ∑ i ∈ Y, u i = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp (hY_sub hi)).2
            rw [hz, add_zero]
          · rw [Finset.disjoint_left]; intro i hiA hiY
            have h1 := (Finset.mem_filter.mp (hA_sub hiA)).2
            have h2 := (Finset.mem_filter.mp (hY_sub hiY)).2
            omega
        have hs2 : ((P \ A).image q).sum w = ∑ i ∈ P \ A, u i := by
          rw [Finset.sum_image (fun a _ b _ h => hq_inj h)]
          exact Finset.sum_congr rfl fun i _ => hwq i
        have hs3 : ((Finset.univ.erase t).image tokV).sum w = (M - 1) * W := by
          rw [Finset.sum_image (fun a _ b _ h => htok_inj h)]
          rw [Finset.sum_congr rfl fun s _ => hwtok s, Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin]
        rw [hs1, hs2, hs3]
        have hPA : ∑ i ∈ A, u i + ∑ i ∈ P \ A, u i = ∑ i ∈ P, u i := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
        dsimp [K]
        omega
      exact ⟨Finset.mem_univ _, ⟨Finset.empty_subset _, hdisjO, hcov, hport⟩, hsum⟩
    · intro t1 _ t2 _ heq
      by_contra hne
      have hmem : tokV t2 ∈ mkC t1 :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem tokV (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ t2⟩))
      rw [heq] at hmem
      rcases Finset.mem_union.mp hmem with hPQ | hT
      · rcases Finset.mem_union.mp hPQ with hP | hQ
        · rcases Finset.mem_image.mp hP with ⟨i, _, h⟩
          have := congrArg Fin.val h; dsimp [p, tokV] at this; omega
        · rcases Finset.mem_image.mp hQ with ⟨i, _, h⟩
          have := congrArg Fin.val h; dsimp [q, tokV] at this; omega
      · rcases Finset.mem_image.mp hT with ⟨s, hs, h⟩
        exact (Finset.mem_erase.mp hs).1 (htok_inj h)
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨_, ⟨_, hCO, hcov, hport⟩, hsumC⟩
      have h1 := hPQ_bound C hcov
      have h2 := hT_bound C hcov
      have hdec := hsum_decomp C
      rw [hsumC] at hdec
      have hTeq : (C ∩ Tset).sum w = (M - 1) * W := by dsimp [K] at hdec; omega
      have hPQeq : (C ∩ Pset).sum w + (C ∩ Qset).sum w = ∑ i ∈ P, u i := by dsimp [K] at hdec; omega
      have hTcard : (C ∩ Tset).card = M - 1 := by
        have hconst : ∀ v ∈ C ∩ Tset, w v = W := by
          intro v hv
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hv).2 with ⟨t, _, rfl⟩
          exact hwtok t
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hTeq
        have hWpos : 0 < W := by dsimp [W]; omega
        exact Nat.eq_of_mul_eq_mul_right hWpos hTeq
      have hmiss : (Tset \ (C ∩ Tset)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
            Finset.card_image_of_injective _ htok_inj, Finset.card_fin, hTcard]
        omega
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hmiss
      have hv0mem : v0 ∈ Tset \ (C ∩ Tset) := by rw [hv0]; simp
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hv0mem).1 with ⟨t0, _, rfl⟩
      have ht0_notC : tokV t0 ∉ C := fun hc =>
        (Finset.mem_sdiff.mp hv0mem).2 (Finset.mem_inter.mpr ⟨hc, Finset.mem_sdiff.mp hv0mem |>.1⟩)
      have ht_other : ∀ s : Fin M, s ≠ t0 → tokV s ∈ C := by
        intro s hne
        by_contra hsC
        have hmem : tokV s ∈ Tset \ (C ∩ Tset) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem tokV (Finset.mem_univ s), fun h => hsC (Finset.mem_inter.mp h).1⟩
        rw [hv0, Finset.mem_singleton] at hmem
        exact hne (htok_inj hmem)

      have hCP : C ∩ Pset = X.image p := by
        ext v
        simp only [Finset.mem_inter, Pset, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvC, i, rfl⟩; exact ⟨i, (hport i).mpr hvC, rfl⟩
        · rintro ⟨i, hiX, rfl⟩; exact ⟨(hport i).mp hiX, i, rfl⟩
      have hCP_sum : (C ∩ Pset).sum w = ∑ i ∈ A, u i := by
        rw [hCP, Finset.sum_image (fun a _ b _ h => hp_inj h), Finset.sum_congr rfl fun i _ => hwp i]
        rw [← hXY, Finset.sum_union]
        · have hz : ∑ i ∈ Y, u i = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp (hY_sub hi)).2
          rw [hz, add_zero]
        · rw [Finset.disjoint_left]; intro i hiA hiY
          have ha := (Finset.mem_filter.mp (hA_sub hiA)).2
          have hy := (Finset.mem_filter.mp (hY_sub hiY)).2
          omega
      have hCQ_sub : C ∩ Qset ⊆ P.image q := by
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hv).2 with ⟨i, _, rfl⟩
        by_cases hiP : i ∈ P
        · exact Finset.mem_image_of_mem q hiP
        · have hiZ : i ∈ Z := by
            simp only [P, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hiP ⊢; omega
          exact absurd (Finset.mem_image_of_mem q hiZ)
            (Finset.disjoint_left.mp hCO (Finset.mem_inter.mp hv).1)
      have hPA_sub_CQ : (P \ A).image q ⊆ C ∩ Qset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hiPA, rfl⟩
        have hiP := (Finset.mem_sdiff.mp hiPA).1
        have hiNotX : i ∉ X := fun hx => (Finset.mem_sdiff.mp hiPA).2 (Finset.mem_inter.mpr ⟨hx, hiP⟩)
        have hadj : G.Adj (p i) (q i) := Or.inl ⟨i, hiP, Or.inl ⟨rfl, rfl⟩⟩
        rcases hcov (p i) (q i) hadj with hpC | hqC
        · exact absurd ((hport i).mpr hpC) hiNotX
        · exact Finset.mem_inter.mpr ⟨hqC, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩
      have hCQ : C ∩ Qset = (P \ A).image q := by
        by_contra hne
        have hss : (P \ A).image q ⊂ C ∩ Qset := ssubset_iff_subset_ne.mpr ⟨hPA_sub_CQ, fun h => hne h.symm⟩
        obtain ⟨v, hvCQ, hvNot⟩ := Finset.exists_of_ssubset hss
        rcases Finset.mem_image.mp (hCQ_sub hvCQ) with ⟨i, hiP, rfl⟩
        have hu_pos : 0 < u i := (Finset.mem_filter.mp hiP).2
        have hsum_gt : ((P \ A).image q).sum w + u i ≤ (C ∩ Qset).sum w := by
          have hsub' : insert (q i) ((P \ A).image q) ⊆ C ∩ Qset := Finset.insert_subset hvCQ hPA_sub_CQ
          have := Finset.sum_le_sum_of_subset (f := w) hsub'
          rw [Finset.sum_insert hvNot, hwq i] at this
          simpa [add_comm] using this
        have hsPA : ((P \ A).image q).sum w = ∑ j ∈ P \ A, u j := by
          rw [Finset.sum_image (fun a _ b _ h => hq_inj h)]
          exact Finset.sum_congr rfl fun j _ => hwq j
        have hPA_sum : ∑ j ∈ A, u j + ∑ j ∈ P \ A, u j = ∑ j ∈ P, u j := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
        rw [hCP_sum] at hPQeq
        omega

      have hAt0_sub : tokA t0 ⊆ A := by
        intro i hi
        have hadj : G.Adj (tokV t0) (p i) := Or.inr (Or.inr (Or.inl ⟨t0, i, hi, Or.inl ⟨rfl, rfl⟩⟩))
        rcases hcov (tokV t0) (p i) hadj with htC | hpC
        · exact absurd htC ht0_notC
        · exact Finset.mem_inter.mpr ⟨(hport i).mpr hpC, (htok_mem t0).1 hi⟩
      have hA_sub_t0 : A ⊆ tokA t0 := by
        intro i hiA
        by_contra hiNot
        have hiPA : i ∈ P \ tokA t0 := Finset.mem_sdiff.mpr ⟨hA_sub hiA, hiNot⟩
        have hadj : G.Adj (tokV t0) (q i) := Or.inr (Or.inr (Or.inr (Or.inl ⟨t0, i, hiPA, Or.inl ⟨rfl, rfl⟩⟩)))
        rcases hcov (tokV t0) (q i) hadj with htC | hqC
        · exact absurd htC ht0_notC
        · have hqmem : q i ∈ C ∩ Qset := Finset.mem_inter.mpr ⟨hqC, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩
          rw [hCQ] at hqmem
          rcases Finset.mem_image.mp hqmem with ⟨j, hjPA, hji⟩
          have := hq_inj hji
          subst this
          exact (Finset.mem_sdiff.mp hjPA).2 hiA
      have hAt0 : tokA t0 = A := Finset.Subset.antisymm hAt0_sub hA_sub_t0
      have hTt0 : tokT t0 ⊆ Y := by
        intro j hj
        have hadj : G.Adj (tokV t0) (p j) := Or.inr (Or.inr (Or.inr (Or.inr ⟨t0, j, hj, Or.inl ⟨rfl, rfl⟩⟩)))
        rcases hcov (tokV t0) (p j) hadj with htC | hpC
        · exact absurd htC ht0_notC
        · exact Finset.mem_inter.mpr ⟨(hport j).mpr hpC, (htok_mem t0).2 hj⟩
      have hCT : C ∩ Tset = (Finset.univ.erase t0).image tokV := by
        ext v
        simp only [Finset.mem_inter, Tset, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨hvC, s, rfl⟩
          exact ⟨s, fun h => ht0_notC (h ▸ hvC), rfl⟩
        · rintro ⟨s, hne, rfl⟩
          exact ⟨ht_other s hne, s, rfl⟩
      refine ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ t0, hAt0, hTt0⟩, ?_⟩
      have hCeq : C = (C ∩ Pset) ∪ (C ∩ Qset) ∪ (C ∩ Tset) := by
        calc C = C ∩ Finset.univ := (Finset.inter_univ C).symm
          _ = C ∩ (Pset ∪ Qset ∪ Tset) := by rw [hPQT_univ]
          _ = (C ∩ Pset) ∪ (C ∩ Qset) ∪ (C ∩ Tset) := by
            rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
      rw [hCeq, hCP, hCQ, hCT]
  convert hbij.symm.trans hcard_tok

end PEqualNP.Outside.L_lib_1593_aux

theorem PEqualNP.Outside.L_lib_1593 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (H : Finset (Finset (Fin k))),
  (∀ E ∈ H, E.Nonempty) → (∀ E ∈ H, ∀ T ∈ H, E ⊆ T → E = T) →
  let count := fun X : Finset (Fin k) =>
    1 + ∑ E ∈ H, (2 ^ (X ∩ E).card - (if E ⊆ X then 2 else 0) : Nat)
  ∀ u : Fin k → Nat,
  (∃ (n K : Nat) (G : SimpleGraph (Fin n)) (w : Fin n → Nat)
    (p : Fin k → Fin n) (I O : Finset (Fin n)),
    Function.Injective p ∧ (∀ i, w (p i) = u i) ∧
    ∀ X : Finset (Fin k),
      let fits := fun C : Finset (Fin n) => I ⊆ C ∧ Disjoint C O ∧
        (∀ v z, G.Adj v z → v ∈ C ∨ z ∈ C) ∧ (∀ i, i ∈ X ↔ p i ∈ C)
      (∀ C, fits C → K ≤ C.sum w) ∧
      (Finset.univ.filter (fun C => fits C ∧ C.sum w = K)).card = count X) ↔
    ∀ E ∈ H, ∃ i ∈ E, 0 < u i) := by
  intro k H hNe hAnti count u
  constructor
  · intro h
    refine PEqualNP.Outside.L_lib_1593_aux.necessity H hNe hAnti u ?_
    rcases h with ⟨n, K, G, w, p, I, O, hp, hwp, hX⟩
    refine ⟨n, K, G, w, p, I, O, hp, hwp, fun X => ?_⟩
    have ⟨h1, h2⟩ := hX X
    refine ⟨h1, ?_⟩
    convert h2
  · intro h
    rcases PEqualNP.Outside.L_lib_1593_aux.sufficiency H hNe u h with ⟨n, K, G, w, p, I, O, hp, hwp, hX⟩
    refine ⟨n, K, G, w, p, I, O, hp, hwp, fun X => ?_⟩
    have ⟨h1, h2⟩ := hX X
    refine ⟨h1, ?_⟩
    convert h2
