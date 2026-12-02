import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6698_aux

private def wNat : Nat → Nat
  | 0 => 1
  | 2 => 1
  | 7 => 1
  | 9 => 1
  | 11 => 1
  | 12 => 1
  | 14 => 1
  | 21 => 2
  | 22 => 2
  | 25 => 1
  | 28 => 1
  | 31 => 2
  | 35 => 2
  | 36 => 2
  | 45 => 2
  | 46 => 1
  | 48 => 2
  | 55 => 2
  | 57 => 1
  | 60 => 1
  | 62 => 1
  | _ => 0

private def idxToVec (n : Fin 64) : Fin 6 → Bool :=
  fun i => Nat.testBit n.1 i.1

private def inCubeB (c : Fin 6 → Fin 3) (n : Fin 64) : Bool :=
  (List.finRange 6).all fun i => decide (c i = (2 : Fin 3) ∨ c i = (if idxToVec n i then 1 else 0))

private lemma inCubeB_eq_true (c : Fin 6 → Fin 3) (n : Fin 64) :
    inCubeB c n = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if idxToVec n i then 1 else 0) := by
  simp [inCubeB, List.all_eq_true, List.mem_finRange]

private lemma code_idxToVec (n : Fin 64) :
    (∑ i : Fin 6, if idxToVec n i then 2 ^ (i : Nat) else 0) = n.1 := by
  revert n; decide +kernel

private lemma wNat_pos_imp_tbl (n : Fin 64) :
    wNat n.1 > 0 → Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) n.1 = true := by
  revert n; decide +kernel

private lemma total_weight : 29 ≤ ∑ n : Fin 64, wNat n.1 := by
  decide +kernel

private lemma cube_bound_fast :
    ∀ c : Fin 6 → Fin 3,
      (∀ n : Fin 64, inCubeB c n = true → Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) n.1 = true) →
      (∑ n : Fin 64, if inCubeB c n = true then wNat n.1 else 0) ≤ 2 := by
  decide +kernel

theorem refute_main : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  dsimp only at h
  rcases h with ⟨cover, hcard, hcov⟩
  have h1 : ∑ n : Fin 64, wNat n.1 ≤
      ∑ n : Fin 64, ∑ c ∈ cover, (if inCubeB c n = true then wNat n.1 else 0) := by
    apply Finset.sum_le_sum
    intro n _
    by_cases hw : wNat n.1 = 0
    · simp [hw]
    · have hpos : wNat n.1 > 0 := Nat.pos_of_ne_zero hw
      have htb : Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) n.1 = true := wNat_pos_imp_tbl n hpos
      have htb' : Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) (∑ i : Fin 6, if idxToVec n i then 2 ^ (i : Nat) else 0) = true := by
        rw [code_idxToVec n]; exact htb
      obtain ⟨c, hc, hcx⟩ := (hcov (idxToVec n)).1 htb'
      have hcb : inCubeB c n = true := (inCubeB_eq_true c n).2 hcx
      calc wNat n.1
          = (if inCubeB c n = true then wNat n.1 else 0) := by simp [hcb]
        _ ≤ ∑ c' ∈ cover, (if inCubeB c' n = true then wNat n.1 else 0) :=
            Finset.single_le_sum (f := fun c' => if inCubeB c' n = true then wNat n.1 else 0)
              (fun _ _ => Nat.zero_le _) hc
  rw [Finset.sum_comm] at h1
  have h2 : ∑ c ∈ cover, ∑ n : Fin 64, (if inCubeB c n = true then wNat n.1 else 0) ≤
      ∑ c ∈ cover, 2 := by
    apply Finset.sum_le_sum
    intro c hc
    apply cube_bound_fast c
    intro n hin
    have hcx := (inCubeB_eq_true c n).1 hin
    have htb' := (hcov (idxToVec n)).2 ⟨c, hc, hcx⟩
    rw [code_idxToVec n] at htb'
    exact htb'
  simp only [Finset.sum_const, smul_eq_mul] at h2
  have h3 : cover.card * 2 ≤ 14 * 2 := Nat.mul_le_mul_right 2 hcard
  have h4 := total_weight
  omega

end PEqualNP.Outside.L_lib_6698_aux

theorem PEqualNP.Outside.L_lib_6698 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2473647087 : Nat) + (4085866619 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) :=
  PEqualNP.Outside.L_lib_6698_aux.refute_main
