import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7416_aux

def adjacent (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of (fun u v : Fin n => if u = v then (0 : ZMod 2) else (1 : ZMod 2))

def ones (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of (fun _ _ => 1)

theorem adjacentEq (n : ℕ) : adjacent n = 1 + ones n := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [adjacent,ones,Matrix.one_apply,show (1:ZMod 2)+1=0 by decide]
  · simp [adjacent,ones,Matrix.one_apply,h]

theorem evenCast {n : ℕ} (h : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_add,← two_mul]
  simp [show (2 : ZMod 2) = 0 by decide]

theorem oddCast {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_add,Nat.cast_mul]
  change (2 : ZMod 2) * (k : ZMod 2) + 1 = 1
  rw [show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add]


theorem oddDet {n : ℕ} (h : Odd n) : (adjacent n).det = 0 := by
  by_contra hn
  have hv : (adjacent n).mulVec (fun _ : Fin n => (1 : ZMod 2)) =
      (adjacent n).mulVec 0 := by
    funext j
    rw [adjacentEq,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero]
    have he : (ones n).mulVec (fun _ : Fin n => (1 : ZMod 2)) j = 1 := by
      simp [ones,Matrix.mulVec, dotProduct, nsmul_eq_mul,oddCast h]
    simp [he,show (1:ZMod 2)+1=0 by decide]
  have hid := Matrix.mulVec_injective_of_det_ne_zero hn hv
  have hp : 0 < n := by obtain ⟨k,hk⟩ := h; omega
  have e := congrFun hid (⟨0,hp⟩ : Fin n)
  exact one_ne_zero e

theorem evenDet {n : ℕ} (h : Even n) : (adjacent n).det = 1 := by
  have hsq : ones n * ones n = 0 := by
    ext i j
    simp [ones, Matrix.mul_apply, nsmul_eq_mul,evenCast h]
  have hadd : ones n + ones n = 0 := by
    ext i j
    exact (show (1:ZMod 2)+1=0 by decide)
  have he : adjacent n * adjacent n = 1 := by
    rw [adjacentEq,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,hsq,add_zero,add_assoc,hadd,add_zero]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  exact (show ∀ x : ZMod 2, x*x=1 → x=1 by decide) _ hdet

end PEqualNP.Outside.L_lib_7416_aux

theorem PEqualNP.Outside.L_lib_7416 : (∀ (n : ℕ),
  let K : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of (fun u v : Fin n => if u = v then (0 : ZMod 2) else (1 : ZMod 2))
  (Odd n → K.det = (0 : ZMod 2)) ∧ (Even n → K.det = (1 : ZMod 2))) := by
  intro n
  exact ⟨PEqualNP.Outside.L_lib_7416_aux.oddDet, PEqualNP.Outside.L_lib_7416_aux.evenDet⟩
