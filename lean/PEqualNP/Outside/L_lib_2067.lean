import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2067

theorem sum_le_card_mul {ι : Type*} (A : Finset ι) (f : ι → ℕ) (c : ℕ) (h : ∀ i ∈ A, f i ≤ c) :
    A.sum f ≤ A.card * c := by
  calc A.sum f ≤ A.sum (fun _ => c) := Finset.sum_le_sum h
    _ = A.card * c := by rw [Finset.sum_const, smul_eq_mul]

end PEqualNP.Outside.L_lib_2067

theorem PEqualNP.Outside.L_lib_2067 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m e z : Nat, 0 < m →
let I := Fin m
let enough := fun (r : I → Nat) (q : Nat) =>
  ∀ l v : I → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let Z := z-Finset.univ.sum l
  let gap := fun i => r i-l i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+Z+1-gap i else 0) ≤ q
∀ (r : I → Nat) (q : Nat), (∀ i, e ≤ r i) →
(enough r q ↔
  (∀ i, 2*e+z+1-r i ≤ q) ∧
  ∀ S : Finset I, 2 ≤ S.card →
    let D := S.sum (fun i => r i-e)
    D ≤ z → S.card*(e+z+1-D) ≤ q) := by
  intro m e z hm I enough r q hr
  constructor
  · intro hen
    constructor
    · intro i
      by_cases hbig : 2*e+z+1 ≤ r i
      · omega
      obtain ⟨a, b, ha, hb, hab, hab2⟩ : ∃ a b : ℕ, a ≤ z ∧ b ≤ e ∧ a + 2*b ≤ r i ∧ r i ≤ e + a + b := by
        by_cases hd : r i - e ≤ e
        · exact ⟨0, r i - e, by omega, by omega, by omega, by omega⟩
        · exact ⟨r i - 2*e, e, by omega, by omega, by omega, by omega⟩
      have hla : Finset.univ.sum (fun j : I => if j = i then a else 0) = a := by simp
      have hvb : Finset.univ.sum (fun j : I => if j = i then b else 0) = b := by simp
      have key := hen (fun j => if j = i then a else 0) (fun j => if j = i then b else 0)
        (by intro j; split_ifs with h <;> [subst h; skip] <;> omega)
        (by rw [hla]; exact ha) (by rw [hvb]; exact hb)
      dsimp only at key
      rw [hla, hvb] at key
      refine le_trans ?_ (le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) key)
      split_ifs <;> first | omega | exact absurd rfl ‹¬ i = i›
    · intro S hS D hDz
      have hl : Finset.univ.sum (fun j : I => if j ∈ S then r j - e else 0) = D := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have key := hen (fun j => if j ∈ S then r j - e else 0) (fun _ => 0)
        (by intro j; split_ifs <;> omega)
        (by rw [hl]; exact hDz) (by simp)
      dsimp only at key
      rw [hl] at key
      refine le_trans ?_ (le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) key)
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have := hr j
      simp only [if_pos hj, Finset.sum_const_zero, Nat.mul_zero, Nat.sub_zero]
      split_ifs with hc
      · omega
      · omega
  · rintro ⟨h1, h2⟩ l v hlv hL hV
    dsimp only
    have hVe : Finset.univ.sum v ≤ e := hV
    generalize hVdef : Finset.univ.sum v = V at hV hVe ⊢
    generalize hLdef : Finset.univ.sum l = L at hL ⊢
    have hsumA : ∀ A : Finset I, A.sum (fun i => l i + 2 * v i) ≤ L + 2 * V := by
      intro A
      calc A.sum (fun i => l i + 2 * v i) ≤ Finset.univ.sum (fun i => l i + 2 * v i) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = L + 2 * V := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hVdef, hLdef]
    let A := Finset.univ.filter (fun i => r i - l i - 2 * v i ≤ e - V)
    have hmemA : ∀ i ∈ A, r i - e + V ≤ l i + 2 * v i := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have := hlv i; have := hr i
      omega
    have hEq : (∑ i, if r i - l i - 2 * v i ≤ e - V then 2 * (e - V) + (z - L) + 1 - (r i - l i - 2 * v i) else 0)
        = A.sum (fun i => 2 * (e - V) + (z - L) + 1 - (r i - l i - 2 * v i)) := by
      rw [Finset.sum_filter]
    refine le_trans (le_of_eq (Eq.trans (Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)) hEq)) ?_
    have hterm : ∀ i ∈ A, 2 * (e - V) + (z - L) + 1 - (r i - l i - 2 * v i) ≤ e + z + 1 - A.sum (fun j => r j - e) := by
      intro i hi
      have h1' := Finset.add_sum_erase A (fun j => r j - e) hi
      have h2' := Finset.add_sum_erase A (fun j => l j + 2 * v j) hi
      have h3' : (A.erase i).sum (fun j => r j - e) ≤ (A.erase i).sum (fun j => l j + 2 * v j) :=
        Finset.sum_le_sum (fun j hj => by have := hmemA j (Finset.mem_of_mem_erase hj); omega)
      have := hmemA i hi; have := hlv i; have := hr i; have := hsumA A
      omega
    refine le_trans (PEqualNP.Outside.L_lib_2067.sum_le_card_mul A _ _ hterm) ?_
    rcases Nat.lt_or_ge A.card 2 with hk | hk
    · rcases Nat.lt_or_ge A.card 1 with hk1 | hk1
      · have : A.card = 0 := by omega
        rw [this, Nat.zero_mul]; exact Nat.zero_le _
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
        rw [hi, Finset.sum_singleton, Finset.card_singleton, Nat.one_mul]
        have := h1 i; have := hr i
        omega
    · apply h2 A hk
      have hDV : A.sum (fun j => r j - e + V) = A.sum (fun j => r j - e) + A.card * V := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hle : A.sum (fun j => r j - e + V) ≤ A.sum (fun j => l j + 2 * v j) := Finset.sum_le_sum hmemA
      have h2V : 2 * V ≤ A.card * V := Nat.mul_le_mul_right V hk
      have := hsumA A
      show A.sum (fun j => r j - e) ≤ z
      omega
