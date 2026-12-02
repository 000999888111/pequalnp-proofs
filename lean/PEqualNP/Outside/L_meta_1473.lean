import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_1473 : ∀ (q : ℕ) (D : Finset (Fin (q ^ 2 + q + 1))),
    2 ≤ q → D.card = q + 1 →
    ∃ c : Fin (q ^ 2 + q + 1), c ∉ D ∧
      ∀ t u : Fin (q ^ 2 + q + 1), ¬ (t + c - u ∈ D ∧ u + c - t ∈ D) := by
  intro q D hq hD
  let N := q ^ 2 + q + 1
  let _ : NeZero N := ⟨by dsimp [N]; omega⟩
  have hodd : Odd N := by
    apply Nat.odd_iff.mpr
    change (q ^ 2 + q + 1) % 2 = 1
    rw [Nat.add_mod (q ^ 2 + q) 1, Nat.add_mod (q ^ 2) q, pow_two, Nat.mul_mod q q]
    have hcases : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  let pairSum : Sym2 (Fin N) → Fin N :=
    Sym2.lift ⟨fun a b => a + b, add_comm⟩
  let sums := D.sym2.image pairSum
  have hsum (a b : Fin N) (ha : a ∈ D) (hb : b ∈ D) : a + b ∈ sums := by
    apply Finset.mem_image.mpr
    exact ⟨Sym2.mk a b, Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, rfl⟩
  have hcard : sums.card < N := by
    calc
      sums.card ≤ D.sym2.card := Finset.card_image_le
      _ = (q + 1 + 1) * (q + 1) / 2 := by
        rw [Finset.card_sym2, hD, Nat.choose_two_right]
        simp
      _ < N := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        dsimp [N]
        nlinarith [Nat.mul_le_mul_left q hq]
  obtain ⟨s, hs⟩ : ∃ s : Fin N, s ∉ sums := by
    by_contra! h
    have huniv : (Finset.univ : Finset (Fin N)) ⊆ sums := fun x _ => h x
    have hle := Finset.card_le_card huniv
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  let e := ZMod.finEquiv N
  have hinj : Function.Injective (fun c : Fin N => c + c) := by
    intro a b hab
    have hab' : e a + e a = e b + e b := by simpa only [map_add] using congrArg e hab
    have hz : (e a - e b) + (e a - e b) = 0 := by
      calc
        _ = (e a + e a) - (e b + e b) := by abel
        _ = 0 := by rw [hab', sub_self]
    exact e.injective (sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hodd).mp hz))
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj s
  change c + c = s at hc
  refine ⟨c, fun h => hs (hc ▸ hsum c c h h), ?_⟩
  intro t u hu
  apply hs
  have hpair := hsum (t + c - u) (u + c - t) hu.1 hu.2
  have heq : t + c - u + (u + c - t) = c + c := by abel
  rwa [heq, hc] at hpair
