import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16323 : ∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (S : Fin m → Finset (Fin n))
  (alpha : Fin m → ZMod 3) (c : Fin n → ZMod 3),
  let isInd : Fin n → Fin n → Fin n → Prop := fun i j k =>
    adj i j = false ∧ adj j i = false ∧ adj i k = false ∧ adj k i = false ∧
    adj j k = false ∧ adj k j = false;
  (∀ i j k : Fin n, i < j → j < k → isInd i j k →
    (Finset.univ.filter (fun t : Fin m => i ∈ S t ∧ j ∈ S t ∧ k ∈ S t)).sum alpha = 0) →
  (Finset.univ : Finset (Fin m)).sum (fun t => alpha t *
    (Finset.univ.filter (fun i : Fin n => i ∈ S t)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin n => i < j ∧ j ∈ S t)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin n => j < k ∧ k ∈ S t)).sum (fun k => c i * c j * c k)))) =
  (Finset.univ : Finset (Fin m)).sum (fun t => alpha t *
    (Finset.univ.filter (fun i : Fin n => i ∈ S t)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin n => i < j ∧ j ∈ S t)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin n => j < k ∧ k ∈ S t ∧ ¬ isInd i j k)).sum (fun k => c i * c j * c k)))) := by
  intro n m adj S alpha c ind cancel
  classical
  let total (keep : Fin n → Fin n → Fin n → Bool) := ∑ t : Fin m, alpha t *
    ∑ i ∈ Finset.univ.filter (fun i => i ∈ S t),
      ∑ j ∈ Finset.univ.filter (fun j => i < j ∧ j ∈ S t),
        ∑ k ∈ Finset.univ.filter (fun k => j < k ∧ k ∈ S t ∧ keep i j k), c i*c j*c k
  let wt (i j k : Fin n) := (Finset.univ.filter (fun t : Fin m => i ∈ S t ∧ j ∈ S t ∧ k ∈ S t)).sum alpha
  have transpose (v : Fin m → Fin n → Fin n → Fin n → ZMod 3) :
      (∑ t, ∑ i, ∑ j, ∑ k, v t i j k) = ∑ i, ∑ j, ∑ k, ∑ t, v t i j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  have expanded (keep : Fin n → Fin n → Fin n → Bool) : total keep =
      ∑ i, ∑ j, ∑ k, if i<j ∧ j<k ∧ keep i j k then wt i j k * (c i * c j * c k) else 0 := by
    let v := fun (t : Fin m) (i j k : Fin n) => if i∈S t ∧ j∈S t ∧ k∈S t ∧ i<j ∧ j<k ∧ keep i j k then alpha t * (c i*c j*c k) else 0
    calc
      total keep = ∑ t, ∑ i, ∑ j, ∑ k, v t i j k := by
        simp only [total, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro i _
        by_cases hi : i ∈ S t
        · simp only [hi,if_true]
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : i<j ∧ j∈S t
          · simp only [hj.1,hj.2,true_and,ite_true]
            apply Finset.sum_congr rfl; intro k _
            simp [v,hi,hj.1,hj.2,and_comm,and_left_comm,and_assoc]
          · rw [if_neg hj]
            symm
            apply Finset.sum_eq_zero; intro k _
            dsimp only [v]
            split_ifs with h
            · exact (hj ⟨h.2.2.2.1,h.2.1⟩).elim
            · rfl
        · simp [hi,v]
      _ = ∑ i, ∑ j, ∑ k, ∑ t, v t i j k := transpose v
      _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        by_cases h : i<j ∧ j<k ∧ keep i j k
        · simp only [h,if_true,wt,Finset.sum_mul,Finset.sum_filter]
          apply Finset.sum_congr rfl; intro t _
          simp [v,h.1,h.2.1,h.2.2]
        · simp [v,h]
  have finish : total (fun _ _ _ => true) = total (fun i j k => decide (¬ind i j k)) := by
    rw [expanded,expanded]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases h1 : i<j <;> by_cases h2 : j<k <;> by_cases h : ind i j k <;>
      simp [h1,h2,h,wt,cancel] at *
  simpa [total] using finish
