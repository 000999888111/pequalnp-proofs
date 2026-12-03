import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace PEqualNP.Outside.L_lib_7520_aux

open scoped Kronecker

def sg : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r + 1 then 1 else 0
def sg2 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r + 2 then 1 else 0
def P0 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = 0 then 1 else if c = 1 then r else if r = 2 then 1 else 0
def Pi0 : Matrix (ZMod 3) (ZMod 3) (ZMod 3) := Matrix.of fun r c => if c = r then 1 else if r = 0 then 0 else if c = 0 then (if r = 1 then 2 else 1) else if r = 2 ∧ c = 1 then 1 else 0

theorem inv0 : Pi0 * P0 = 1 := by decide +kernel
theorem tri1 : ∀ r c : Fin 3, c < r → (Pi0 * sg * P0) r c = 0 := by decide +kernel
theorem tri2 : ∀ r c : Fin 3, c < r → (Pi0 * sg2 * P0) r c = 0 := by decide +kernel
theorem dia1 : ∀ r : Fin 3, (Pi0 * sg * P0) r r = 1 := by decide +kernel
theorem dia2 : ∀ r : Fin 3, (Pi0 * sg2 * P0) r r = 1 := by decide +kernel

theorem tri0 : ∀ r c : Fin 3, c < r → (Pi0 * P0) r c = 0 := by decide +kernel
theorem dia0 : ∀ r : Fin 3, (Pi0 * P0) r r = 1 := by decide +kernel
theorem three : ∀ a b : ZMod 3, (b = a ∧ b ≠ a + 1 ∧ b ≠ a + 2) ∨ (b ≠ a ∧ b = a + 1 ∧ b ≠ a + 2) ∨
    (b ≠ a ∧ b ≠ a + 1 ∧ b = a + 2) := by decide +kernel

theorem entry {R : Type} [CommRing R] (φ : ZMod 3 →+* R) (a b : ZMod 3) (p q r : R) :
    (if b = a then p else if b = a + 1 then q else r) =
      (if a = b then 1 else 0) * p + φ (if b = a + 1 then 1 else 0) * q + φ (if b = a + 2 then 1 else 0) * r := by
  rcases three a b with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1, if_pos h1.symm, if_neg h2, if_neg h3]; simp
  · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2, if_neg h3]; simp
  · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg h2, if_pos h3]; simp

theorem conj {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Pi X P : Matrix (ZMod 3) (ZMod 3) R) (A : Matrix ι ι R) :
    (Pi ⊗ₖ (1 : Matrix ι ι R)) * (X ⊗ₖ A) * (P ⊗ₖ (1 : Matrix ι ι R)) = (Pi * X * P) ⊗ₖ A := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

def Tm {R : Type} [CommRing R] {ι : Type} (φ : ZMod 3 →+* R) (A B C : Matrix ι ι R) :
    Matrix (ZMod 3 × ι) (ZMod 3 × ι) R :=
  ((Pi0 * P0).map φ) ⊗ₖ A + ((Pi0 * sg * P0).map φ) ⊗ₖ B + ((Pi0 * sg2 * P0).map φ) ⊗ₖ C

theorem Tm_apply {R : Type} [CommRing R] {ι : Type} (φ : ZMod 3 →+* R) (A B C : Matrix ι ι R)
    (r c : ZMod 3) (i j : ι) :
    Tm φ A B C (r, i) (c, j) = φ ((Pi0 * P0) r c) * A i j + φ ((Pi0 * sg * P0) r c) * B i j
      + φ ((Pi0 * sg2 * P0) r c) * C i j := rfl

theorem Tm_det {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ZMod 3 →+* R)
    (A B C : Matrix ι ι R) : (Tm φ A B C).det = (A + B + C).det ^ 3 := by
  let b : ZMod 3 × ι → Fin 3 := fun x => x.1
  have hbt : (Tm φ A B C).BlockTriangular b := by
    rintro ⟨r, i⟩ ⟨c, j⟩ h
    have h' : @LT.lt (Fin 3) _ c r := h
    rw [Tm_apply, tri0 r c h', tri1 r c h', tri2 r c h']
    simp
  rw [hbt.det_fintype]
  have hk : ∀ k : Fin 3, ((Tm φ A B C).toSquareBlock b k).det = (A + B + C).det := by
    intro k
    let e : ι ≃ {x : ZMod 3 × ι // b x = k} :=
      ⟨fun i => ⟨(k, i), rfl⟩, fun x => x.1.2, fun i => rfl, by rintro ⟨⟨a, i⟩, h⟩; cases h; rfl⟩
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    show φ ((Pi0 * P0) k k) * A i j + φ ((Pi0 * sg * P0) k k) * B i j + φ ((Pi0 * sg2 * P0) k k) * C i j = (A + B + C) i j
    rw [dia0 k, dia1 k, dia2 k]
    simp
  simp [hk]

theorem circ_det (R : Type) [CommRing R] [CharP R 3] (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι R) (M : Matrix (ZMod 3 × ι) (ZMod 3 × ι) R)
    (hM : ∀ x y, M x y = if y.1 = x.1 then A x.2 y.2 else if y.1 = x.1 + 1 then B x.2 y.2 else C x.2 y.2) :
    M.det = (A + B + C).det ^ 3 := by
  let φ : ZMod 3 →+* R := ZMod.castHom (dvd_refl 3) R
  have hMk : M = (1 : Matrix (ZMod 3) (ZMod 3) R) ⊗ₖ A + (sg.map φ) ⊗ₖ B + (sg2.map φ) ⊗ₖ C := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [hM]
    exact entry φ a b (A i j) (B i j) (C i j)
  have hφ1 : (1 : Matrix (ZMod 3) (ZMod 3) (ZMod 3)).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  have hT : ((Pi0.map φ) ⊗ₖ (1 : Matrix ι ι R)) * M * ((P0.map φ) ⊗ₖ (1 : Matrix ι ι R)) = Tm φ A B C := by
    rw [hMk, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, conj, conj, conj, Matrix.mul_one]
    unfold Tm
    simp only [Matrix.map_mul]
  have hQ : ((Pi0.map φ) ⊗ₖ (1 : Matrix ι ι R)).det * ((P0.map φ) ⊗ₖ (1 : Matrix ι ι R)).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.map_mul, inv0, hφ1,
      Matrix.one_kronecker_one, Matrix.det_one]
  have hd := congrArg Matrix.det hT
  rw [Matrix.det_mul, Matrix.det_mul, Tm_det] at hd
  linear_combination hd + (-(M.det)) * hQ

end PEqualNP.Outside.L_lib_7520_aux

namespace PEqualNP.Outside.L_lib_7520_aux

lemma cyclic_charpoly : (∀ (K : Type) [Field K] [CharP K 3] (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι K),
  let M : Matrix (ZMod 3 × ι) (ZMod 3 × ι) K := fun x y =>
    if y.1 = x.1 then A x.2 y.2
    else if y.1 = x.1 + 1 then B x.2 y.2
    else C x.2 y.2
  M.charpoly = (A + B + C).charpoly ^ 3) := by
  intro K _ _ ι _ _ A B C M
  show (Matrix.charmatrix M).det = (Matrix.charmatrix (A + B + C)).det ^ 3
  have hs : Matrix.charmatrix (A + B + C) = Matrix.charmatrix A + -(B.map Polynomial.C) + -(C.map Polynomial.C) := by
    ext i j
    simp [Matrix.charmatrix_apply]
    ring
  rw [hs]
  apply PEqualNP.Outside.L_lib_7520_aux.circ_det
  rintro ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.charmatrix_apply]
  show (Matrix.diagonal fun _ => Polynomial.X) (a, i) (b, j) - Polynomial.C (if b = a then A i j else if b = a + 1 then B i j else C i j) = _
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Prod.mk.injEq, Matrix.neg_apply, Matrix.map_apply]
  by_cases h1 : b = a
  · subst h1
    simp
  · by_cases h2 : b = a + 1
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]

end PEqualNP.Outside.L_lib_7520_aux

namespace PEqualNP.Outside.L_lib_7520_aux

def shifted {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) :
    Matrix (ZMod 3 × ι) (ZMod 3 × ι) (ZMod 3) :=
  fun x y => if y.1 = x.1 + δ x.2 then H x.2 y.2 else 0

def shiftA {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) : Matrix ι ι (ZMod 3) :=
  fun e f => if δ e = 0 then H e f else 0

def shiftB {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) : Matrix ι ι (ZMod 3) :=
  fun e f => if δ e = 1 then H e f else 0

def shiftC {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) : Matrix ι ι (ZMod 3) :=
  fun e f => if δ e = 2 then H e f else 0

lemma scalar_shift_selection : ∀ a b d h : ZMod 3,
    (if b = a + d then h else 0) =
      if b = a then (if d = 0 then h else 0)
      else if b = a + 1 then (if d = 1 then h else 0)
      else (if d = 2 then h else 0) := by
  decide +kernel

lemma scalar_shift_partition : ∀ d h : ZMod 3,
    (if d = 0 then h else 0) + (if d = 1 then h else 0) +
      (if d = 2 then h else 0) = h := by
  decide +kernel

lemma shifted_block_form {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) :
    shifted H δ = (fun x y =>
      if y.1 = x.1 then shiftA H δ x.2 y.2
      else if y.1 = x.1 + 1 then shiftB H δ x.2 y.2
      else shiftC H δ x.2 y.2) := by
  funext x y
  exact scalar_shift_selection x.1 y.1 (δ x.2) (H x.2 y.2)

lemma shifted_blocks_sum {ι : Type} (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) :
    shiftA H δ + shiftB H δ + shiftC H δ = H := by
  funext e f
  exact scalar_shift_partition (δ e) (H e f)

end PEqualNP.Outside.L_lib_7520_aux

namespace PEqualNP.Outside.L_lib_7520_aux

lemma shifted_charpoly {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) :
    (shifted H δ).charpoly = H.charpoly ^ 3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [shifted_block_form]
  simpa only [shifted_blocks_sum] using
    cyclic_charpoly (ZMod 3) ι (shiftA H δ) (shiftB H δ) (shiftC H δ)

end PEqualNP.Outside.L_lib_7520_aux

namespace PEqualNP.Outside.L_lib_7520_aux

def signedVoltage {n : ℕ} (u v : Fin n) : ZMod 3 := if u < v then 1 else -1

def colourable {n : ℕ} (G : SimpleGraph (Fin n))
    (δ : Fin n → Fin n → ZMod 3) : Prop :=
  ∃ c : ZMod 3 × Fin n → ZMod 3,
    ∀ x y : ZMod 3 × Fin n, G.Adj x.2 y.2 →
      y.1 = x.1 + δ x.2 y.2 → c x ≠ c y

lemma signed_voltage_ne_zero {n : ℕ} (u v : Fin n) : signedVoltage u v ≠ 0 := by
  unfold signedVoltage
  split <;> decide

lemma signed_cover_colourable {n : ℕ} (G : SimpleGraph (Fin n)) :
    colourable G signedVoltage := by
  refine ⟨fun x => x.1, ?_⟩
  intro x y _ hs he
  have hx : x.1 + signedVoltage x.2 y.2 = x.1 := hs.symm.trans he.symm
  have hx' : x.1 + signedVoltage x.2 y.2 = x.1 + 0 := by simpa using hx
  exact signed_voltage_ne_zero x.2 y.2 (add_left_cancel hx')

lemma zero_cover_not_colourable {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ¬ ∃ c : Fin n → ZMod 3, ∀ u v, G.Adj u v → c u ≠ c v) :
    ¬ colourable G (fun _ _ => 0) := by
  rintro ⟨c, hc⟩
  apply hG
  refine ⟨fun u => c (0, u), ?_⟩
  intro u v huv
  exact hc (0, u) (0, v) huv (by simp)

end PEqualNP.Outside.L_lib_7520_aux

namespace PEqualNP.Outside.L_lib_7520_aux

lemma shifted_charpoly_any_decider {ι : Type} [Fintype ι]
    [de : DecidableEq ι] [dp : DecidableEq (ZMod 3 × ι)]
    (H : Matrix ι ι (ZMod 3)) (δ : ι → ZMod 3) :
    (shifted H δ).charpoly = H.charpoly ^ 3 := by
  let std : DecidableEq (ZMod 3 × ι) :=
    @instDecidableEqProd (ZMod 3) ι inferInstance de
  have hp : dp = std := Subsingleton.elim _ _
  rw [hp]
  exact shifted_charpoly H δ

end PEqualNP.Outside.L_lib_7520_aux

open PEqualNP.Outside.L_lib_7520_aux in
set_option maxHeartbeats 200000 in
theorem PEqualNP.Outside.L_lib_7520 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (¬ ∃ c : Fin n → ZMod 3, ∀ u v, G.Adj u v → c u ≠ c v) →
  let E := {e : Fin n × Fin n // G.Adj e.1 e.2}
  let d : Fin n → Fin n → ZMod 3 := fun u v => if u < v then 1 else -1
  let threeColorable := fun (δ : Fin n → Fin n → ZMod 3) =>
    ∃ c : ZMod 3 × Fin n → ZMod 3,
      ∀ x y : ZMod 3 × Fin n,
        G.Adj x.2 y.2 → y.1 = x.1 + δ x.2 y.2 → c x ≠ c y
  let B : (Fin n → Fin n → ZMod 3) → Matrix (ZMod 3 × E) (ZMod 3 × E) (ZMod 3) :=
    fun δ x y =>
      if x.2.val.2 = y.2.val.1 ∧ y.2.val.2 ≠ x.2.val.1 ∧
          y.1 = x.1 + δ x.2.val.1 x.2.val.2 then 1 else 0
  threeColorable d ∧ ¬ threeColorable (fun _ _ => 0) ∧
    Matrix.charpoly (B d) = Matrix.charpoly (B (fun _ _ => 0)) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n G hbad E d tc B
  let H : Matrix E E (ZMod 3) := fun e f =>
    if e.val.2 = f.val.1 ∧ f.val.2 ≠ e.val.1 then 1 else 0
  have hd : d = signedVoltage := by
    funext u v
    by_cases h : u < v <;> simp [d, signedVoltage, h]
  refine ⟨?_, ?_, ?_⟩
  · change colourable G d
    rw [hd]
    exact signed_cover_colourable G
  · change ¬ colourable G (fun _ _ => 0)
    exact zero_cover_not_colourable G hbad
  · have hB (δ : Fin n → Fin n → ZMod 3) :
        B δ = shifted H (fun e : E => δ e.val.1 e.val.2) := by
      funext x y
      dsimp only [B, shifted, H]
      by_cases h1 : x.2.val.2 = y.2.val.1 <;>
        by_cases h2 : y.2.val.2 ≠ x.2.val.1 <;>
        by_cases h3 : y.1 = x.1 + δ x.2.val.1 x.2.val.2 <;> simp [h1, h2, h3]
    have hchar (δ : Fin n → Fin n → ZMod 3) : (B δ).charpoly = H.charpoly ^ 3 := by
      have he := congrArg
        (fun M : Matrix (ZMod 3 × E) (ZMod 3 × E) (ZMod 3) => M.charpoly) (hB δ)
      exact he.trans (shifted_charpoly_any_decider H (fun e : E => δ e.val.1 e.val.2))
    exact (hchar d).trans (hchar (fun _ _ => 0)).symm
