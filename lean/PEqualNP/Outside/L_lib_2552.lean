import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2552

def edge (t : Fin 3) (i j : Fin 4) : Prop :=
  if t = 0 then (i.val + j.val = 1 ∨ i.val + j.val = 5)
  else if t = 1 then (i.val + j.val = 2 ∨ i.val + j.val = 4)
  else i.val + j.val = 3

instance (t : Fin 3) (i j : Fin 4) : Decidable (edge t i j) := by
  unfold edge; infer_instance

lemma sum_edge_eq (i j : Fin 4) :
    (∑ t : Fin 3, if i < j ∧ edge t i j then (1 : Int) else 0) =
      if i < j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

def pairs (A : Finset (Fin 4)) : Int :=
  ∑ i ∈ A, ∑ j ∈ A, if i < j then (1 : Int) else 0

lemma card_sub_one_le_pairs (A : Finset (Fin 4)) : (A.card : Int) - 1 ≤ pairs A := by
  revert A
  decide

lemma pairs_pair01 : pairs ({0, 1} : Finset (Fin 4)) = 1 := by
  decide

lemma pair01_card : ({0, 1} : Finset (Fin 4)).card = 2 := by
  decide

def goodSet (t : Fin 3) : Finset (Fin 4) :=
  if t = 0 then {0, 2} else {0, 1}

lemma goodSet_card (t : Fin 3) : (goodSet t).card = 2 := by
  fin_cases t <;> decide

lemma goodSet_compl_card (t : Fin 3) : ((Finset.univ : Finset (Fin 4)) \ goodSet t).card = 2 := by
  fin_cases t <;> decide

lemma goodSet_no_edge (t : Fin 3) :
    ∀ i ∈ goodSet t, ∀ j ∈ goodSet t, ¬ (i < j ∧ edge t i j) := by
  fin_cases t <;> decide

lemma goodSet_compl_no_edge (t : Fin 3) :
    ∀ i ∈ (Finset.univ : Finset (Fin 4)) \ goodSet t,
    ∀ j ∈ (Finset.univ : Finset (Fin 4)) \ goodSet t, ¬ (i < j ∧ edge t i j) := by
  fin_cases t <;> decide

lemma fiber_card_sum {m : Nat} (S : Finset (Fin m × Fin 4)) :
    (∑ a : Fin m, (Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)).card) = S.card := by
  have h1 : S = (Finset.univ : Finset (Fin m)).biUnion
      (fun a => (Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)).map
        ⟨fun j => (a, j), fun _ _ h => congrArg Prod.snd h⟩) := by
    ext ⟨a, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
    constructor
    · intro h; exact ⟨a, j, h, rfl⟩
    · rintro ⟨a', j', h, heq⟩; cases heq; exact h
  conv_rhs => rw [h1]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_map]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨j1, _, rfl⟩
    rcases hy with ⟨j2, _, hEq⟩
    exact hab (congrArg Prod.fst hEq).symm

lemma sum_pairs_eq {m : Nat} (S : Finset (Fin m × Fin 4)) :
    (∑ x ∈ S, ∑ y ∈ S, if x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0) =
      ∑ a : Fin m, pairs (Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)) := by
  have hS : Finset.univ.filter (fun x : Fin m × Fin 4 => x ∈ S) = S := by ext x; simp
  have hL : (∑ x ∈ S, ∑ y ∈ S, if x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0) =
      ∑ x : Fin m × Fin 4, ∑ y : Fin m × Fin 4,
        if x ∈ S ∧ y ∈ S ∧ x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0 := by
    calc (∑ x ∈ S, ∑ y ∈ S, if x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0)
        = ∑ x ∈ Finset.univ.filter (fun x : Fin m × Fin 4 => x ∈ S),
            ∑ y ∈ Finset.univ.filter (fun y : Fin m × Fin 4 => y ∈ S),
              if x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0 := by rw [hS]
      _ = ∑ x : Fin m × Fin 4, if x ∈ S then
            ∑ y : Fin m × Fin 4, if y ∈ S then
              if x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0 else 0 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · rw [Finset.sum_filter]
          · rfl
      _ = ∑ x : Fin m × Fin 4, ∑ y : Fin m × Fin 4,
            if x ∈ S ∧ y ∈ S ∧ x.1 = y.1 ∧ x.2 < y.2 then (1 : Int) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ S
          · simp only [hx, ite_true, true_and]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ S <;> simp [hy]
          · simp only [hx, ite_false, false_and]
            symm
            exact Finset.sum_eq_zero fun _ _ => rfl
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold pairs
  have hinner : ∀ i : Fin 4,
      (∑ y : Fin m × Fin 4,
        if (a, i) ∈ S ∧ y ∈ S ∧ a = y.1 ∧ i < y.2 then (1 : Int) else 0) =
      ∑ j : Fin 4, if (a, i) ∈ S ∧ (a, j) ∈ S ∧ i < j then (1 : Int) else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ => by simp
    · intro b _ hba
      refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (a, j) ∈ S <;> simp [hi, hj]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]

lemma fiber_prod {m : Nat} (A : Finset (Fin 4)) (a : Fin m) :
    Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ (Finset.univ : Finset (Fin m)) ×ˢ A) = A := by
  ext j; simp

lemma sum_f_eq {m : Nat} (S : Finset (Fin m × Fin 4)) :
    (∑ t : Fin 3, ∑ x ∈ S, ∑ y ∈ S,
      @ite Int (x.1 = y.1 ∧ x.2 < y.2 ∧
        (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
         (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
          (x.2.val + y.2.val = 3))))
        (Classical.propDecidable _) 1 0) =
      ∑ a : Fin m, pairs (Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)) := by
  rw [← sum_pairs_eq S]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x.1 = y.1
  · have h := sum_edge_eq x.2 y.2
    have heq : ∀ t : Fin 3,
        (@ite Int (x.1 = y.1 ∧ x.2 < y.2 ∧
          (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
           (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
            (x.2.val + y.2.val = 3))))
          (Classical.propDecidable _) 1 0) =
        (if x.2 < y.2 ∧ edge t x.2 y.2 then (1 : Int) else 0) := by
      intro t
      have hedge : (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
           (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
            (x.2.val + y.2.val = 3))) ↔ edge t x.2 y.2 := by
        unfold edge
        by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [h0, h1]
      by_cases h1 : x.2 < y.2 ∧ edge t x.2 y.2
      · simp [hxy, h1, hedge.mpr h1.2]
      · have h1' : ¬ (x.2 < y.2 ∧ (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
             (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
              (x.2.val + y.2.val = 3)))) := fun hh => h1 ⟨hh.1, hedge.mp hh.2⟩
        simp [hxy, h1, h1']
    calc (∑ t : Fin 3, @ite Int (x.1 = y.1 ∧ x.2 < y.2 ∧
            (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
             (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
              (x.2.val + y.2.val = 3))))
            (Classical.propDecidable _) 1 0)
        = ∑ t : Fin 3, if x.2 < y.2 ∧ edge t x.2 y.2 then (1 : Int) else 0 :=
          Finset.sum_congr rfl fun t _ => heq t
      _ = if x.2 < y.2 then 1 else 0 := h
      _ = if x.1 = y.1 ∧ x.2 < y.2 then 1 else 0 := by simp [hxy]
  · simp [hxy]

lemma f_prod_zero {m : Nat} (t : Fin 3) (A : Finset (Fin 4))
    (hA : ∀ i ∈ A, ∀ j ∈ A, ¬ (i < j ∧ edge t i j)) :
    (∑ x ∈ (Finset.univ : Finset (Fin m)) ×ˢ A, ∑ y ∈ (Finset.univ : Finset (Fin m)) ×ˢ A,
      @ite Int (x.1 = y.1 ∧ x.2 < y.2 ∧
        (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
         (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
          (x.2.val + y.2.val = 3))))
        (Classical.propDecidable _) 1 0) = 0 := by
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  have hxA : x.2 ∈ A := (Finset.mem_product.mp hx).2
  have hyA : y.2 ∈ A := (Finset.mem_product.mp hy).2
  have hno := hA x.2 hxA y.2 hyA
  have hedge : (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
       (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
        (x.2.val + y.2.val = 3))) ↔ edge t x.2 y.2 := by
    unfold edge
    by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [h0, h1]
  have hno' : ¬ (x.1 = y.1 ∧ x.2 < y.2 ∧
      (@ite Prop (t = 0) (Classical.propDecidable _) (x.2.val + y.2.val = 1 ∨ x.2.val + y.2.val = 5)
       (@ite Prop (t = 1) (Classical.propDecidable _) (x.2.val + y.2.val = 2 ∨ x.2.val + y.2.val = 4)
        (x.2.val + y.2.val = 3)))) :=
    fun h => hno ⟨h.2.1, hedge.mp h.2.2⟩
  simp [hno']

end PEqualNP.Outside.L_lib_2552

theorem PEqualNP.Outside.L_lib_2552 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m : Nat,
  let V := Fin m × Fin 4
  let edge := fun (t : Fin 3) (i j : Fin 4) =>
    if t = 0 then (i.val + j.val = 1 ∨ i.val + j.val = 5)
    else if t = 1 then (i.val + j.val = 2 ∨ i.val + j.val = 4)
    else i.val + j.val = 3
  let f := fun (t : Fin 3) (S : Finset V) =>
    ∑ x ∈ S, ∑ y ∈ S, if x.1 = y.1 ∧ x.2 < y.2 ∧ edge t x.2 y.2 then (1 : Int) else 0
  let low := fun (g : Finset V → Int) (q : Int) =>
    (∃ S : Finset V, S.card = 2*m ∧ g S = q) ∧
      ∀ S : Finset V, S.card = 2*m → q ≤ g S
  low (fun S => ∑ t : Fin 3, f t S) (m : Int) ∧
    (∀ p : Fin 3 → V → Int, (∀ i : V, ∑ t : Fin 3, p t i = 0) →
      ∀ b : Fin 3 → Int, (∀ t, low (fun S => f t S + ∑ i ∈ S, p t i) (b t)) →
        ∑ t : Fin 3, b t ≤ 0) ∧
    (∀ t : Fin 3, low (f t) 0)) := by
  intro m
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · refine ⟨(Finset.univ : Finset (Fin m)) ×ˢ ({0, 1} : Finset (Fin 4)), ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
            PEqualNP.Outside.L_lib_2552.pair01_card]
        ring
      · rw [PEqualNP.Outside.L_lib_2552.sum_f_eq]
        simp_rw [PEqualNP.Outside.L_lib_2552.fiber_prod, PEqualNP.Outside.L_lib_2552.pairs_pair01]
        simp
    · intro S hS
      rw [PEqualNP.Outside.L_lib_2552.sum_f_eq]
      have hle : ∑ a : Fin m, ((Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)).card - 1 : Int) ≤
          ∑ a : Fin m, PEqualNP.Outside.L_lib_2552.pairs
            (Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)) :=
        Finset.sum_le_sum fun a _ => PEqualNP.Outside.L_lib_2552.card_sub_one_le_pairs _
      have hcard : (∑ a : Fin m, ((Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)).card : Int)) = 2 * (m : Int) := by
        have hc := PEqualNP.Outside.L_lib_2552.fiber_card_sum S
        rw [hS] at hc
        exact_mod_cast hc
      have hsub : (∑ a : Fin m, ((Finset.univ.filter (fun j : Fin 4 => (a, j) ∈ S)).card - 1 : Int)) = (m : Int) := by
        rw [Finset.sum_sub_distrib, hcard]
        simp
        ring
      linarith
  · intro p hp b hb
    have h2b : ∀ t : Fin 3, 2 * b t ≤ ∑ i : Fin m × Fin 4, p t i := by
      intro t
      let S1 : Finset (Fin m × Fin 4) := Finset.univ ×ˢ PEqualNP.Outside.L_lib_2552.goodSet t
      let S2 : Finset (Fin m × Fin 4) := Finset.univ ×ˢ ((Finset.univ : Finset (Fin 4)) \ PEqualNP.Outside.L_lib_2552.goodSet t)
      have hS1c : S1.card = 2 * m := by
        simp [S1, Finset.card_product, PEqualNP.Outside.L_lib_2552.goodSet_card, mul_comm]
      have hS2c : S2.card = 2 * m := by
        simp [S2, Finset.card_product, PEqualNP.Outside.L_lib_2552.goodSet_compl_card, mul_comm]
      have hf1 := PEqualNP.Outside.L_lib_2552.f_prod_zero (m := m) t _
        (PEqualNP.Outside.L_lib_2552.goodSet_no_edge t)
      have hf2 := PEqualNP.Outside.L_lib_2552.f_prod_zero (m := m) t _
        (PEqualNP.Outside.L_lib_2552.goodSet_compl_no_edge t)
      have hb1 : b t ≤ ∑ i ∈ S1, p t i := by
        have h := (hb t).2 S1 hS1c
        rw [hf1, zero_add] at h
        exact h
      have hb2 : b t ≤ ∑ i ∈ S2, p t i := by
        have h := (hb t).2 S2 hS2c
        rw [hf2, zero_add] at h
        exact h
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S1, S2, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx1 hx2
        exact hx2 hx1
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext ⟨a, j⟩
        simp only [S1, S2, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
        simp [em]
      have hsum : ∑ i ∈ S1, p t i + ∑ i ∈ S2, p t i = ∑ i : Fin m × Fin 4, p t i := by
        rw [← Finset.sum_union hdisj, hunion]
      linarith
    have htot : (∑ t : Fin 3, 2 * b t) ≤ ∑ t : Fin 3, ∑ i : Fin m × Fin 4, p t i :=
      Finset.sum_le_sum fun t _ => h2b t
    rw [← Finset.mul_sum] at htot
    rw [Finset.sum_comm] at htot
    have hzero : (∑ i : Fin m × Fin 4, ∑ t : Fin 3, p t i) = 0 :=
      Finset.sum_eq_zero fun i _ => hp i
    linarith
  · intro t
    constructor
    · refine ⟨Finset.univ ×ˢ PEqualNP.Outside.L_lib_2552.goodSet t, ?_, ?_⟩
      · simp [Finset.card_product, PEqualNP.Outside.L_lib_2552.goodSet_card, mul_comm]
      · exact PEqualNP.Outside.L_lib_2552.f_prod_zero (m := m) t _
          (PEqualNP.Outside.L_lib_2552.goodSet_no_edge t)
    · intro S _
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs <;> omega
