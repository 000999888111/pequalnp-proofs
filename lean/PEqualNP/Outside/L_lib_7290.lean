import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7290

def wts : List Nat := [0, 0, 0, 12, 0, 0, 12, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 12, 0, 0, 6, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 6, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 12, 12, 0, 0, 0, 0, 6]

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def wt (x : Fin 6 → Bool) : Nat := wts.getD (code x) 0

def inC (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Bool := decide (∀ i : Fin 6, c i = 2 ∨ c i = (if x i then 1 else 0))

theorem cube_bound : ∀ c : Fin 6 → Fin 3, (∀ x : Fin 6 → Bool, inC c x = true → Nat.testBit ((3583464442 : Nat) + (2260242308 : Nat) * 4294967296) (code x) = true) →
    ∑ x : Fin 6 → Bool, (if inC c x = true then wt x else 0) ≤ 12 := by
  decide +kernel

theorem wt_on : ∀ x : Fin 6 → Bool, wt x ≠ 0 → Nat.testBit ((3583464442 : Nat) + (2260242308 : Nat) * 4294967296) (code x) = true := by
  decide +kernel

theorem total : 14 * 12 < ∑ x : Fin 6 → Bool, wt x := by
  decide +kernel

end PEqualNP.Outside.L_lib_7290

theorem PEqualNP.Outside.L_lib_7290 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3583464442 : Nat) + (2260242308 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have himpl : ∀ c ∈ cover, ∀ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_7290.inC c x = true → Nat.testBit ((3583464442 : Nat) + (2260242308 : Nat) * 4294967296) (PEqualNP.Outside.L_lib_7290.code x) = true := by
    intro c hc x hx
    exact (hcov x).2 ⟨c, hc, of_decide_eq_true hx⟩
  have hcube : ∀ c ∈ cover, ∑ x : Fin 6 → Bool, (if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) ≤ 12 :=
    fun c hc => PEqualNP.Outside.L_lib_7290.cube_bound c (himpl c hc)
  have hsum : ∑ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_7290.wt x ≤ ∑ x : Fin 6 → Bool, ∑ c ∈ cover, (if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hw : PEqualNP.Outside.L_lib_7290.wt x = 0
    · rw [hw]
      exact Nat.zero_le _
    · obtain ⟨c, hc, hmem⟩ := (hcov x).1 (PEqualNP.Outside.L_lib_7290.wt_on x hw)
      have hin : PEqualNP.Outside.L_lib_7290.inC c x = true := decide_eq_true hmem
      calc PEqualNP.Outside.L_lib_7290.wt x = (if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) := by simp [hin]
        _ ≤ ∑ c ∈ cover, (if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) :=
          Finset.single_le_sum (f := fun c => if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) (fun _ _ => Nat.zero_le _) hc
  rw [Finset.sum_comm] at hsum
  have hle : ∑ c ∈ cover, ∑ x : Fin 6 → Bool, (if PEqualNP.Outside.L_lib_7290.inC c x = true then PEqualNP.Outside.L_lib_7290.wt x else 0) ≤ cover.card * 12 := by
    calc _ ≤ ∑ c ∈ cover, 12 := Finset.sum_le_sum hcube
      _ = cover.card * 12 := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : cover.card * 12 ≤ 14 * 12 := Nat.mul_le_mul_right _ hcard
  have h3 := PEqualNP.Outside.L_lib_7290.total
  omega
