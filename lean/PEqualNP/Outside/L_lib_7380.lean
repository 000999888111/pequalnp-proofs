import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7380_aux

def Balanced (m : ℕ) : Prop :=
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)

def corner {m : ℕ} (c : ZMod m → Fin 3) (i : ZMod m) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

def moment {m : ℕ} [NeZero m] (c : ZMod m → Fin 3) : ℤ :=
  ∑ t : ZMod m, corner c t

def mixed {m : ℕ} [NeZero m] (c : ZMod m → Fin 3) (d : ZMod m) : ℤ :=
  ∑ t : ZMod m, corner c t * corner c (t+d)

theorem rotatedCorner {m : ℕ} (c : ZMod m → Fin 3) (t i : ZMod m) :
    corner (fun j => c (t+j)) i = corner c (t+i) := by
  simp [corner,add_assoc,add_sub_assoc]

theorem rotatedMean {m : ℕ} [NeZero m] (c : ZMod m → Fin 3) (i : ZMod m) :
    (∑ t : ZMod m, corner (fun j => c (t+j)) i) = moment c := by
  simp only [rotatedCorner]
  exact Equiv.sum_comp (Equiv.addRight i) (corner c)

theorem rotatedMixed {m : ℕ} [NeZero m] (c : ZMod m → Fin 3) (i j : ZMod m) :
    (∑ t : ZMod m, corner (fun k => c (t+k)) i * corner (fun k => c (t+k)) j) =
      mixed c (j-i) := by
  simp only [rotatedCorner]
  calc
    _ = ∑ t : ZMod m, corner c (t+i) * corner c ((t+i)+(j-i)) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 2
      abel
    _ = _ := Equiv.sum_comp (Equiv.addRight i) (fun u => corner c u * corner c (u+(j-i)))

theorem weightedRotations {m n : ℕ} [NeZero m]
    (seed : Fin n → ZMod m → Fin 3) (copies : Fin n → ℕ)
    (someSeed : ∃ k, 0 < copies k)
    (proper : ∀ k j, seed k j ≠ seed k (j+1))
    (mean : ∑ k : Fin n, (copies k : ℤ) * moment (seed k) = 0)
    (cov : ∀ d : ZMod m, d ≠ 0 → ∑ k : Fin n, (copies k : ℤ) * mixed (seed k) d = 0) :
    Balanced m := by
  let T := (Σ k : Fin n, Fin (copies k)) × ZMod m
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let c : T → ZMod m → Fin 3 := fun x j => seed x.1.1 (x.2+j)
  obtain ⟨k, hk⟩ := someSeed
  haveI : Nonempty T := ⟨(⟨k, ⟨0,hk⟩⟩,0)⟩
  refine ⟨Fintype.card T, fun k j => c (e k) j, Fintype.card_pos, ?_, ?_, ?_⟩
  · intro l j
    simpa only [c,add_assoc] using proper (e l).1.1 ((e l).2+j)
  · intro i
    change (∑ l, corner (c (e l)) i) = 0
    rw [Equiv.sum_comp e (fun x => corner (c x) i), Fintype.sum_prod_type, Fintype.sum_sigma]
    simpa [c, rotatedMean, Finset.sum_const, nsmul_eq_mul] using mean
  · intro i j ij
    change (∑ l, corner (c (e l)) i * corner (c (e l)) j) = 0
    rw [Equiv.sum_comp e (fun x => corner (c x) i * corner (c x) j),
      Fintype.sum_prod_type, Fintype.sum_sigma]
    simpa [c, rotatedMixed, Finset.sum_const, nsmul_eq_mul] using
      cov (j-i) (sub_ne_zero.mpr ij.symm)


def seed12 (k : Fin 4) (j : ZMod 12) : Fin 3 :=
  (([[0, 1, 2, 0, 1, 2, 0, 2, 1, 0, 2, 1],
    [0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 0, 2, 0, 1, 0, 2, 1],
    [0, 1, 2, 1, 2, 0, 2, 0, 2, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies12 (k : Fin 4) : ℕ := ([1, 1, 4, 2] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced12 : Balanced 12 := by
  apply weightedRotations seed12 copies12
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel


def seed13 (k : Fin 5) (j : ZMod 13) : Fin 3 :=
  (([[0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1],
    [0, 1, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 0, 2, 1],
    [0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies13 (k : Fin 5) : ℕ := ([4, 4, 6, 1, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced13 : Balanced 13 := by
  apply weightedRotations seed13 copies13
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel


def seed14 (k : Fin 7) (j : ZMod 14) : Fin 3 :=
  (([[0, 1, 2, 0, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1],
    [0, 1, 0, 2, 0, 2, 0, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 1, 0, 2, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1],
    [0, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies14 (k : Fin 7) : ℕ := ([3, 3, 1, 4, 2, 2, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced14 : Balanced 14 := by
  apply weightedRotations seed14 copies14
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel


def seed15 (k : Fin 5) (j : ZMod 15) : Fin 3 :=
  (([[0, 1, 2, 1, 2, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1],
    [0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 0, 2, 0, 2, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies15 (k : Fin 5) : ℕ := ([4, 1, 1, 1, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced15 : Balanced 15 := by
  apply weightedRotations seed15 copies15
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_lib_7380_aux


theorem PEqualNP.Outside.L_lib_7380 : (let balanced := fun (m : ℕ) =>
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
balanced 12 ∧ balanced 13 ∧ balanced 14 ∧ balanced 15) := by
  exact ⟨PEqualNP.Outside.L_lib_7380_aux.balanced12, PEqualNP.Outside.L_lib_7380_aux.balanced13,
    PEqualNP.Outside.L_lib_7380_aux.balanced14, PEqualNP.Outside.L_lib_7380_aux.balanced15⟩
