import Mathlib

theorem PEqualNP.Outside.L_lib_7326 :
∀ (n N k : ℕ) (B : Fin k → Finset (Fin n)) (D : Fin k → (Fin n → Bool) → Fin N → Bool),
  let e : Fin n → Fin n → Bool := fun u v => decide (v = u)
  (∀ (i : Fin k) (p q : Fin n → Bool) (z : Fin N),
    (∀ v ∈ B i, p v = q v) → D i p z = D i q z) →
  (∀ (u : Fin n) (z : Fin N) (i j : Fin k),
    i ≠ j → D i (e u) z = true → D j (e u) z = false) →
  (∀ (i j : Fin k), i ≠ j → (B i).card + (B j).card < n) →
  (∀ (i : Fin k) (u : Fin n), u ∉ B i →
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (e u) z = true)).card =
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true)).card) ∧
  (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
    ((Finset.univ : Finset (Fin N)).filter (fun z : Fin N => D i (fun _ : Fin n => false) z = true)).card) ≤ N := by
  classical
  intro n N k B D e hloc hsep hsmall
  have hzero (i : Fin k) (u : Fin n) (hu : u ∉ B i) (z : Fin N) :
      D i (e u) z = D i (fun _ => false) z := by
    apply hloc
    intro v hv
    have hne : v ≠ u := by
      intro he
      subst v
      exact hu hv
    simp [e, hne]
  constructor
  · intro i u hu
    congr 1
    apply Finset.filter_congr
    intro z hz
    rw [hzero i u hu z]
  · let S : Fin k → Finset (Fin N) := fun i => Finset.univ.filter (fun z => D i (fun _ => false) z = true)
    have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (fun i j => Disjoint (S i) (S j)) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro z hzi hzj
      have hcard : (B i ∪ B j).card < n :=
        lt_of_le_of_lt (Finset.card_union_le _ _) (hsmall i j hij)
      have hex : ∃ u : Fin n, u ∉ B i ∪ B j := by
        by_contra hn
        push_neg at hn
        have heq : B i ∪ B j = Finset.univ := by
          ext u
          simp [hn u]
        rw [heq] at hcard
        simp at hcard
      obtain ⟨u, hu⟩ := hex
      have hui : u ∉ B i := fun h => hu (Finset.mem_union_left _ h)
      have huj : u ∉ B j := fun h => hu (Finset.mem_union_right _ h)
      have hiTrue : D i (e u) z = true := by
        rw [hzero i u hui z]
        exact (Finset.mem_filter.mp hzi).2
      have hjTrue : D j (e u) z = true := by
        rw [hzero j u huj z]
        exact (Finset.mem_filter.mp hzj).2
      have := hsep u z i j hij hiTrue
      rw [hjTrue] at this
      contradiction
    change (∑ i ∈ Finset.univ, (S i).card) ≤ N
    rw [← Finset.card_biUnion hd]
    exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
