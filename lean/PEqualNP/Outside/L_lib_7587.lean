import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7587 :
∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (γ : Fin n × Fin n → ZMod 3),
  (∀ p ∈ E, p.1 ≠ p.2) →
  (∀ x : Fin n,
    E.sum (fun p => if p.2 = x then γ p else (0 : ZMod 3)) =
    E.sum (fun p => if p.1 = x then γ p else (0 : ZMod 3))) →
  (∀ (c : Fin n → ZMod 3) (w : Fin n × Fin n → ZMod 3),
    E.sum (fun p => γ p * (c p.2 - c p.1)) = 0 ∧
    E.sum (fun p => γ p * (c p.2 - c p.1 - w p)) = -(E.sum (fun p => γ p * w p))) ∧
  (∀ (S : Finset (Fin n)) (e : Fin n × Fin n),
    e ∈ E → (e.1 ∉ S ∨ e.2 ∉ S) →
    (∀ p ∈ E, p ≠ e → (p.1 ∉ S ∨ p.2 ∉ S) → γ p = 0) →
    γ e = 0) := by
  intro n E γ hloop hbal
  constructor
  · intro c w
    have hdiff : E.sum (fun p => γ p * (c p.2 - c p.1)) = 0 := by
      have h1 : E.sum (fun p => γ p * c p.2) =
          Finset.univ.sum (fun x : Fin n => E.sum (fun p => if p.2 = x then γ p else (0 : ZMod 3)) * c x) := by
        calc E.sum (fun p => γ p * c p.2)
            = E.sum (fun p => Finset.univ.sum (fun x : Fin n => (if p.2 = x then γ p else (0 : ZMod 3)) * c x)) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single p.2]
                · simp
                · intro x _ hne; simp [Ne.symm hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
          _ = Finset.univ.sum (fun x : Fin n => E.sum (fun p => (if p.2 = x then γ p else (0 : ZMod 3)) * c x)) :=
                Finset.sum_comm
          _ = Finset.univ.sum (fun x : Fin n => E.sum (fun p => if p.2 = x then γ p else (0 : ZMod 3)) * c x) := by
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      have h2 : E.sum (fun p => γ p * c p.1) =
          Finset.univ.sum (fun x : Fin n => E.sum (fun p => if p.1 = x then γ p else (0 : ZMod 3)) * c x) := by
        calc E.sum (fun p => γ p * c p.1)
            = E.sum (fun p => Finset.univ.sum (fun x : Fin n => (if p.1 = x then γ p else (0 : ZMod 3)) * c x)) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single p.1]
                · simp
                · intro x _ hne; simp [Ne.symm hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
          _ = Finset.univ.sum (fun x : Fin n => E.sum (fun p => (if p.1 = x then γ p else (0 : ZMod 3)) * c x)) :=
                Finset.sum_comm
          _ = Finset.univ.sum (fun x : Fin n => E.sum (fun p => if p.1 = x then γ p else (0 : ZMod 3)) * c x) := by
                refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      have heq : E.sum (fun p => γ p * c p.2) = E.sum (fun p => γ p * c p.1) := by
        rw [h1, h2]
        refine Finset.sum_congr rfl fun x _ => by rw [hbal x]
      have hsub : E.sum (fun p => γ p * (c p.2 - c p.1)) =
          E.sum (fun p => γ p * c p.2) - E.sum (fun p => γ p * c p.1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub, heq, sub_self]
    refine ⟨hdiff, ?_⟩
    have hsplit : E.sum (fun p => γ p * (c p.2 - c p.1 - w p)) =
        E.sum (fun p => γ p * (c p.2 - c p.1)) - E.sum (fun p => γ p * w p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit, hdiff, zero_sub]
  · intro S e he heS hsupp
    rcases heS with h1 | h2
    · have hb := hbal e.1
      have hl : E.sum (fun p => if p.2 = e.1 then γ p else (0 : ZMod 3)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hp2
        · have hne : p ≠ e := by
            intro hpe; subst hpe; exact hloop p hp hp2.symm
          exact hsupp p hp hne (Or.inr (hp2.symm ▸ h1))
        · rfl
      have hr : E.sum (fun p => if p.1 = e.1 then γ p else (0 : ZMod 3)) = γ e := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro p hp hne
          split_ifs with hp1
          · exact hsupp p hp hne (Or.inl (hp1.symm ▸ h1))
          · rfl
        · intro hne; exact (hne he).elim
      rw [hl, hr] at hb
      exact hb.symm
    · have hb := hbal e.2
      have hl : E.sum (fun p => if p.2 = e.2 then γ p else (0 : ZMod 3)) = γ e := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro p hp hne
          split_ifs with hp2
          · exact hsupp p hp hne (Or.inr (hp2.symm ▸ h2))
          · rfl
        · intro hne; exact (hne he).elim
      have hr : E.sum (fun p => if p.1 = e.2 then γ p else (0 : ZMod 3)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hp1
        · have hne : p ≠ e := by
            intro hpe; subst hpe; exact hloop p hp hp1
          exact hsupp p hp hne (Or.inl (hp1.symm ▸ h2))
        · rfl
      rw [hl, hr] at hb
      exact hb
