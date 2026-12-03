import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7570 : ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool) (r1 r2 : Fin n),
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ Δ) →
  adj r1 r2 = true →
  (∀ v : Fin n, v = r1 ∨ v = r2 ∨ adj r1 v = true ∨ adj r2 v = true ∨
    ∃ u : Fin n, (adj r1 u = true ∨ adj r2 u = true) ∧ adj u v = true) →
  n + 2 * Δ ≤ 2 * Δ ^ 2 + 2 := by
  intro n Δ adj a b sym deg hab cover
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  have mem (u v : Fin n) : v ∈ N u ↔ adj u v = true := by simp [N]
  have hba : adj b a = true := (sym b a).trans hab
  have pos : 0 < Δ :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨b, (mem a b).mpr hab⟩) (deg a)
  let T (r s : Fin n) := ((N r).erase s).biUnion (fun u => (N u).erase r)
  have er (u v : Fin n) (h : adj u v = true) : ((N u).erase v).card ≤ Δ - 1 := by
    rw [Finset.card_erase_of_mem ((mem u v).mpr h)]
    exact Nat.sub_le_sub_right (deg u) 1
  have bd (r s : Fin n) (h : adj r s = true) : (T r s).card ≤ (Δ - 1) ^ 2 := by
    calc
      _ ≤ ∑ u ∈ (N r).erase s, ((N u).erase r).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (N r).erase s, (Δ - 1) := by
        apply Finset.sum_le_sum
        intro u hu
        exact er u r ((sym u r).trans ((mem r u).mp (Finset.mem_erase.mp hu).2))
      _ = ((N r).erase s).card * (Δ - 1) := by simp
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (er r s h)
  have via (r s u v : Fin n) (h : adj r u = true) (g : adj u v = true)
      (e : adj s r = true) : v ∈ N s ∨ v ∈ T r s := by
    by_cases hs : u = s
    · subst u
      exact Or.inl ((mem s v).mpr g)
    by_cases hr : v = r
    · subst v
      exact Or.inl ((mem s r).mpr e)
    exact Or.inr (Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_erase.mpr ⟨hs, (mem r u).mpr h⟩,
        Finset.mem_erase.mpr ⟨hr, (mem u v).mpr g⟩⟩)
  have sub : Finset.univ ⊆ (N a ∪ N b) ∪ (T a b ∪ T b a) := by
    intro v _
    simp only [Finset.mem_union]
    rcases cover v with rfl | rfl | ha | hb | ⟨u, hu | hu, hv⟩
    · exact Or.inl (Or.inr ((mem b v).mpr hba))
    · exact Or.inl (Or.inl ((mem a v).mpr hab))
    · exact Or.inl (Or.inl ((mem a v).mpr ha))
    · exact Or.inl (Or.inr ((mem b v).mpr hb))
    · exact (via a b u v hu hv hba).elim (fun h => .inl (.inr h)) (fun h => .inr (.inl h))
    · exact (via b a u v hu hv hab).elim (fun h => .inl (.inl h)) (fun h => .inr (.inr h))
  have size := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (deg a) (deg b)))
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (bd a b hab) (bd b a hba)))))
  rw [Finset.card_univ, Fintype.card_fin] at size
  cases Δ with
  | zero => omega
  | succ d =>
    simp only [Nat.succ_sub_one] at size
    nlinarith
