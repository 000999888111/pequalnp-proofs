import PEqualNP.Defs

/-! L-lib-7064.  Each true point of the table gets a weight 0, 1 or 2 (two bit masks below).  Every subcube that lies
inside the table carries total weight at most 2, and the weights add up to more than 2 * 15; so no 15 subcubes
inside the table can cover every weighted point. -/

namespace PEqualNP.Outside.L_lib_7064

def w (x : Fin 6 → Bool) : ℕ :=
  (if Nat.testBit ((157303444 : Nat) + (1075189793 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true then 1 else 0) +
  (if Nat.testBit ((151011988 : Nat) + (1074141217 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true then 1 else 0)

set_option maxRecDepth 100000 in
theorem w_total : 31 ≤ ∑ x : Fin 6 → Bool, w x := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w_on : ∀ x : Fin 6 → Bool, 0 < w x → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w_cube_0 : ∀ rest : Fin 5 → Fin 3,
    (∀ x : Fin 6 → Bool, (∀ i : Fin 6, (Fin.cons (0 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (0 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    (∑ x : Fin 6 → Bool, if (∀ i : Fin 6, (Fin.cons (0 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (0 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) then w x else 0) ≤ 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w_cube_1 : ∀ rest : Fin 5 → Fin 3,
    (∀ x : Fin 6 → Bool, (∀ i : Fin 6, (Fin.cons (1 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (1 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    (∑ x : Fin 6 → Bool, if (∀ i : Fin 6, (Fin.cons (1 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (1 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) then w x else 0) ≤ 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w_cube_2 : ∀ rest : Fin 5 → Fin 3,
    (∀ x : Fin 6 → Bool, (∀ i : Fin 6, (Fin.cons (2 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (2 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    (∑ x : Fin 6 → Bool, if (∀ i : Fin 6, (Fin.cons (2 : Fin 3) rest : Fin 6 → Fin 3) i = (2 : Fin 3) ∨ (Fin.cons (2 : Fin 3) rest : Fin 6 → Fin 3) i = (if x i then 1 else 0)) then w x else 0) ≤ 2 := by
  decide +kernel

theorem w_cube : ∀ cube : Fin 6 → Fin 3,
    (∀ x : Fin 6 → Bool, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    (∑ x : Fin 6 → Bool, if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then w x else 0) ≤ 2 := by
  intro cube
  obtain ⟨a, rest, rfl⟩ : ∃ (a : Fin 3) (rest : Fin 5 → Fin 3), cube = Fin.cons a rest :=
    ⟨cube 0, Fin.tail cube, (Fin.cons_self_tail cube).symm⟩
  fin_cases a
  · exact w_cube_0 rest
  · exact w_cube_1 rest
  · exact w_cube_2 rest

end PEqualNP.Outside.L_lib_7064

theorem PEqualNP.Outside.L_lib_7064 : (
¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))
) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hin : ∀ cube ∈ cover, ∀ x : Fin 6 → Bool, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) → Nat.testBit ((233893532 : Nat) + (1098284453 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true :=
    fun cube hc x hx => (hcov x).mpr ⟨cube, hc, hx⟩
  have h1 : ∀ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_7064.w x ≤ ∑ cube ∈ cover, (if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then PEqualNP.Outside.L_lib_7064.w x else 0) := by
    intro x
    by_cases hw : PEqualNP.Outside.L_lib_7064.w x = 0
    · rw [hw]
      exact Nat.zero_le _
    · obtain ⟨c0, hc, hx⟩ := (hcov x).mp (PEqualNP.Outside.L_lib_7064.w_on x (Nat.pos_of_ne_zero hw))
      have e : PEqualNP.Outside.L_lib_7064.w x = (fun cube : Fin 6 → Fin 3 => if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then PEqualNP.Outside.L_lib_7064.w x else 0) c0 := (ite_eq_left hx).symm
      exact e.le.trans (Finset.single_le_sum (f := fun cube : Fin 6 → Fin 3 => if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then PEqualNP.Outside.L_lib_7064.w x else 0)
        (fun _ _ => Nat.zero_le _) hc)
  have h2 : ∑ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_7064.w x ≤ ∑ x : Fin 6 → Bool, ∑ cube ∈ cover, (if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then PEqualNP.Outside.L_lib_7064.w x else 0) :=
    Finset.sum_le_sum (fun x _ => h1 x)
  rw [Finset.sum_comm] at h2
  have h3 : ∑ cube ∈ cover, ∑ x : Fin 6 → Bool, (if (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) then PEqualNP.Outside.L_lib_7064.w x else 0) ≤ ∑ cube ∈ cover, 2 :=
    Finset.sum_le_sum (fun cube hc => PEqualNP.Outside.L_lib_7064.w_cube cube (hin cube hc))
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 := PEqualNP.Outside.L_lib_7064.w_total
  omega
