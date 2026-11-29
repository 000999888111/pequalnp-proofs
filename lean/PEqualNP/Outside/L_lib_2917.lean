import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2917

open Finset

lemma arith (q B k h N : ℕ) (hN : 0 < N) (hB : 1 ≤ B) (hh : h ≤ k)
    (H : q * N * B ≤ h * (N * B) + (k - h) * N) : q * B ≤ k + (B - 1) * h := by
  have e : h * (N * B) + (k - h) * N = N * (k + (B - 1) * h) := by
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, k = h + d := ⟨k - h, by omega⟩
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    ring
  rw [e] at H
  have : N * (q * B) ≤ N * (k + (B - 1) * h) := by
    calc N * (q * B) = q * N * B := by ring
      _ ≤ _ := H
  exact Nat.le_of_mul_le_mul_left this hN

lemma maj (m : ℕ) (f : Fin m → Fin 3) :
    ∃ c : Fin 3, (m + 2) / 3 ≤ (univ.filter (fun i => f i = c)).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)))
    (t := (univ : Finset (Fin 3))) (f := f) (fun x _ => Finset.mem_univ _)
  simp only [card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
  by_contra hc
  push_neg at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  omega

lemma main (n m k q : ℕ) (G : SimpleGraph (Fin n))
    (hnb : ∀ v, ∃ u, G.Adj v u) (miss : Fin k → Fin n → Fin m → Fin 3)
    [DecidablePred (fun a : Fin k => True)]
    (hq : ∀ x : Fin n → Fin m → Fin 3, (∀ v w, G.Adj v w → ∀ i j, x v i ≠ x w j) →
      ∀ [DecidablePred (fun a : Fin k => ∀ v i, x v i ≠ miss a v i)],
      q ≤ (univ.filter (fun a => ∀ v i, x v i ≠ miss a v i)).card)
    (rounded : Fin k → Fin n → Fin 3)
    (hr : ∀ a v, (m + 2) / 3 ≤ (univ.filter (fun i => miss a v i = rounded a v)).card)
    (S : Fin n → Finset (Fin 3)) (hS : ∀ v, (S v).Nonempty)
    (hdis : ∀ v w, G.Adj v w → Disjoint (S v) (S w))
    [DecidablePred (fun a : Fin k => ∀ v, rounded a v ∉ S v)] :
    q * 2 ^ ((m + 2) / 3) ≤ k + (2 ^ ((m + 2) / 3) - 1) *
      (univ.filter (fun a => ∀ v, rounded a v ∉ S v)).card := by
  classical
  set B := 2 ^ ((m + 2) / 3) with hBdef
  have hS2 : ∀ v, (S v).card ≤ 2 := by
    intro v
    obtain ⟨u, hu⟩ := hnb v
    have h1 := card_union_of_disjoint (hdis v u hu)
    have h2 := card_le_univ (S v ∪ S u)
    have h3 := (hS u).card_pos
    rw [Fintype.card_fin] at h2
    omega
  set T := Fintype.piFinset (fun v => Fintype.piFinset (fun _ : Fin m => S v)) with hT
  have hTpos : 0 < T.card := by
    apply card_pos.2
    exact Fintype.piFinset_nonempty.2 (fun v => Fintype.piFinset_nonempty.2 (fun _ => hS v))
  have hproper : ∀ x ∈ T, q ≤ (univ.filter (fun a => ∀ v i, x v i ≠ miss a v i)).card := by
    intro x hx
    apply hq x
    intro v w hvw i j heq
    rw [hT, Fintype.mem_piFinset] at hx
    have hv := Fintype.mem_piFinset.1 (hx v) i
    have hw := Fintype.mem_piFinset.1 (hx w) j
    rw [← heq] at hw
    exact Finset.disjoint_left.1 (hdis v w hvw) hv hw
  have hsum : q * T.card ≤ ∑ a : Fin k, (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card := by
    calc q * T.card = ∑ x ∈ T, q := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ T, (univ.filter (fun a => ∀ v i, x v i ≠ miss a v i)).card := sum_le_sum hproper
      _ = _ := by
        simp only [card_filter]
        rw [sum_comm]
  have hfil : ∀ a, T.filter (fun x => ∀ v i, x v i ≠ miss a v i)
      = Fintype.piFinset (fun v => Fintype.piFinset (fun i => (S v).erase (miss a v i))) := by
    intro a
    ext x
    simp only [hT, mem_filter, Fintype.mem_piFinset, mem_erase]
    exact ⟨fun h v i => ⟨h.2 v i, h.1 v i⟩, fun h => ⟨fun v i => (h v i).2, fun v i => (h v i).1⟩⟩
  have hbound : ∀ a, (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card * B
      ≤ if (∀ v, rounded a v ∉ S v) then T.card * B else T.card := by
    intro a
    split_ifs with hc
    · exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    · push_neg at hc
      obtain ⟨v0, hv0⟩ := hc
      let F : Fin n → Fin m → ℕ := fun v i => if v = v0 ∧ miss a v i = rounded a v0 then 2 else 1
      have hF : B ≤ ∏ v, ∏ i, F v i := by
        have e : ∏ v, ∏ i, F v i = 2 ^ (univ.filter (fun i => miss a v0 i = rounded a v0)).card := by
          rw [Fintype.prod_eq_single v0]
          · simp only [F, true_and]
            rw [prod_ite, prod_const, prod_const_one, mul_one]
          · intro v hv
            exact prod_eq_one (fun i _ => by simp [F, hv])
        rw [e]
        exact Nat.pow_le_pow_right (by norm_num) (hr a v0)
      calc (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card * B
          ≤ (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card * ∏ v, ∏ i, F v i :=
            Nat.mul_le_mul_left _ hF
        _ = ∏ v, ∏ i, ((S v).erase (miss a v i)).card * F v i := by
            rw [hfil]
            simp only [Fintype.card_piFinset, prod_mul_distrib]
        _ ≤ ∏ v : Fin n, ∏ _i : Fin m, (S v).card := by
            apply prod_le_prod'
            intro v _
            apply prod_le_prod'
            intro i _
            by_cases h : v = v0 ∧ miss a v i = rounded a v0
            · obtain ⟨rfl, h2⟩ := h
              have hF2 : F v i = 2 := if_pos ⟨rfl, h2⟩
              rw [hF2, h2, card_erase_of_mem hv0]
              have := hS2 v
              omega
            · have hF1 : F v i = 1 := if_neg h
              rw [hF1, mul_one]
              exact card_erase_le
        _ = T.card := by simp only [hT, Fintype.card_piFinset]
  set h := (univ.filter (fun a => ∀ v, rounded a v ∉ S v)).card with hh
  have hhk : h ≤ k := by
    have := card_le_univ (univ.filter (fun a => ∀ v, rounded a v ∉ S v))
    rwa [Fintype.card_fin] at this
  have hneg : (univ.filter (fun a => ¬ ∀ v, rounded a v ∉ S v)).card = k - h := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun a => ∀ v, rounded a v ∉ S v)
    rw [card_univ, Fintype.card_fin] at this
    omega
  apply arith q B k h T.card hTpos (Nat.one_le_two_pow) hhk
  calc q * T.card * B
      ≤ (∑ a : Fin k, (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card) * B :=
        Nat.mul_le_mul_right _ hsum
    _ = ∑ a : Fin k, (T.filter (fun x => ∀ v i, x v i ≠ miss a v i)).card * B := sum_mul _ _ _
    _ ≤ ∑ a : Fin k, if (∀ v, rounded a v ∉ S v) then T.card * B else T.card :=
        sum_le_sum (fun a _ => hbound a)
    _ = h * (T.card * B) + (k - h) * T.card := by
        rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hneg]

end PEqualNP.Outside.L_lib_2917

theorem PEqualNP.Outside.L_lib_2917 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m k q : Nat) (G : SimpleGraph (Fin n)), 0 < m →
  (∀ v, ∃ u, G.Adj v u) →
  let V := Fin n
  let Q := Fin 3
  let B := 2^((m+2)/3)
  ∀ miss : Fin k → V → Fin m → Q,
  (∀ x : V → Fin m → Q, (∀ v w, G.Adj v w → ∀ i j, x v i ≠ x w j) →
    q ≤ (Finset.univ.filter (fun a => ∀ v i, x v i ≠ miss a v i)).card) →
  ∃ rounded : Fin k → V → Q,
    ∀ S : V → Finset Q, (∀ v, (S v).Nonempty) →
      (∀ v w, G.Adj v w → Disjoint (S v) (S w)) →
      let h := (Finset.univ.filter (fun a => ∀ v, rounded a v ∉ S v)).card
      q*B ≤ k+(B-1)*h) := by
  intro n m k q G _ hnb V Q B miss hq
  refine ⟨fun a v => Classical.choose (PEqualNP.Outside.L_lib_2917.maj m (miss a v)), ?_⟩
  intro S hS hdis h
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine PEqualNP.Outside.L_lib_2917.main n m k q G hnb miss ?_ _ ?_ S hS hdis
  · intro x hx _
    convert hq x hx
  · intro a v
    exact Classical.choose_spec (PEqualNP.Outside.L_lib_2917.maj m (miss a v))
