import Mathlib

namespace PEqualNP.Outside.L_lib_7600

private def directedEdges {n : ℕ} (adj : Fin n → Fin n → Bool) (U : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∈ U ∧ adj p.1 p.2 = true)

private lemma card_directedEdges_insert {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ u v, adj u v = adj v u) (hloop : ∀ u, adj u u = false)
    (U : Finset (Fin n)) (v : Fin n) (hv : v ∉ U) :
    (directedEdges adj (insert v U)).card =
      (directedEdges adj U).card + 2 * (U.filter (fun u => adj u v = true)).card := by
  let E := directedEdges adj U
  let N := U.filter (fun u => adj u v = true)
  let A := ({v} : Finset (Fin n)) ×ˢ N
  let B := N ×ˢ ({v} : Finset (Fin n))
  have hsplit : directedEdges adj (insert v U) = (E ∪ A) ∪ B := by
    ext x
    rcases x with ⟨a, b⟩
    by_cases ha : a = v
    · subst a
      by_cases hb : b = v
      · subst b
        simp [directedEdges, E, A, B, N, hv, hloop]
      · simp [directedEdges, E, A, B, N, hv, hb, hsymm v b]
    · by_cases hb : b = v
      · subst b
        simp [directedEdges, E, A, B, N, hv, ha]
      · simp [directedEdges, E, A, B, N, ha, hb, Ne.symm ha, Ne.symm hb]
  have hN : ∀ x ∈ N, x ∈ U := fun _ hx => (Finset.mem_filter.mp hx).1
  have hE : ∀ x ∈ E, x.1 ∈ U ∧ x.2 ∈ U := by
    intro x hx
    change x ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∈ U ∧ adj p.1 p.2 = true) at hx
    have h := (Finset.mem_filter.mp hx).2
    exact ⟨h.1, h.2.1⟩
  have hd₁ : Disjoint E A := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hxv : x.1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
    exact hv (hxv ▸ (hE x hx).1)
  have hd₂ : Disjoint (E ∪ A) B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨hxn, hxv⟩ := Finset.mem_product.mp hy
    rcases Finset.mem_union.mp hx with hxE | hxA
    · exact hv ((Finset.mem_singleton.mp hxv) ▸ (hE x hxE).2)
    · exact hv ((Finset.mem_singleton.mp (Finset.mem_product.mp hxA).1) ▸ hN x.1 hxn)
  rw [hsplit, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]
  simp [E, A, B, N, two_mul, Nat.add_assoc]

end PEqualNP.Outside.L_lib_7600

theorem PEqualNP.Outside.L_lib_7600 :
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (T : ℕ → Finset (Fin n)),
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u : Fin n, adj u u = false) →
  (∀ i : ℕ, i < k → ∃ v : Fin n,
    v ∉ T i ∧ T (i + 1) = insert v (T i) ∧
    2 ≤ ((T i).filter (fun u => adj u v = true)).card) →
  let dE : Finset (Fin n) → ℕ := fun U =>
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∈ U ∧ adj p.1 p.2 = true)).card;
  (dE (T 0) + 4 * (T k).card ≤ dE (T k) + 4 * (T 0).card) ∧
  (∀ q p K : ℕ, (T 0).card ≤ K → K ≤ (T k).card →
    (∀ U : Finset (Fin n), U.card = K → q * dE U + p * K ≤ 4 * q * K) →
    p * K ≤ 4 * q * (T 0).card) := by
  intro n k adj T hsymm hloop hstep
  let e (U : Finset (Fin n)) := (PEqualNP.Outside.L_lib_7600.directedEdges adj U).card
  have hprefix (i : ℕ) (hi : i ≤ k) :
      (T i).card = (T 0).card + i ∧
        e (T 0) + 4 * (T i).card ≤ e (T i) + 4 * (T 0).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨v, hv, hT, hdeg⟩ := hstep i (by omega)
      obtain ⟨hc, he⟩ := ih (by omega)
      have hnew : e (insert v (T i)) = e (T i) +
          2 * ((T i).filter (fun u => adj u v = true)).card :=
        PEqualNP.Outside.L_lib_7600.card_directedEdges_insert adj hsymm hloop (T i) v hv
      rw [hT, Finset.card_insert_of_notMem hv, hnew]
      constructor <;> omega
  refine ⟨(hprefix k le_rfl).2, ?_⟩
  intro q p K hlo hhi hcap
  let j := K - (T 0).card
  have hj : j ≤ k := by
    have hk := (hprefix k le_rfl).1
    dsimp [j]
    omega
  obtain ⟨hcard, hedge⟩ := hprefix j hj
  have hK : (T j).card = K := by
    dsimp [j] at hcard ⊢
    omega
  have hupper := hcap (T j) hK
  change q * e (T j) + p * K ≤ 4 * q * K at hupper
  have hlower : 4 * q * K ≤ q * e (T j) + 4 * q * (T 0).card := by
    calc
      4 * q * K = q * (4 * K) := by ac_rfl
      _ ≤ q * (e (T j) + 4 * (T 0).card) := Nat.mul_le_mul_left q (by omega)
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  omega
