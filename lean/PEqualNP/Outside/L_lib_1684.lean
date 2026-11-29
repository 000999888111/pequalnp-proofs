import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1684_aux

abbrev F2 := ZMod 2

lemma z2_val_lt (z : F2) : z.val < 2 := by
  revert z; decide

lemma z2_cast_val (z : F2) : ((z.val : ℕ) : F2) = z :=
  ZMod.natCast_zmod_val z

lemma z2_mul_self (z : F2) : z * z = z := by
  revert z; decide

lemma z2_ne_zero_iff (z : F2) : z ≠ 0 ↔ z = 1 := by
  revert z; decide

def e16 (m : Fin 16) (i j : Fin 2) : F2 :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => ((m.val % 2 : ℕ) : F2)
  | ⟨0, _⟩, ⟨1, _⟩ => (((m.val / 2) % 2 : ℕ) : F2)
  | ⟨1, _⟩, ⟨0, _⟩ => (((m.val / 4) % 2 : ℕ) : F2)
  | ⟨1, _⟩, ⟨1, _⟩ => (((m.val / 8) % 2 : ℕ) : F2)

def ofMask16 (m : Fin 16) : Matrix (Fin 2) (Fin 2) F2 :=
  fun i j => e16 m i j

def toMask16 (M : Matrix (Fin 2) (Fin 2) F2) : Fin 16 :=
  ⟨(M 0 0).val + 2 * (M 0 1).val + 4 * (M 1 0).val + 8 * (M 1 1).val, by
    have h0 := z2_val_lt (M 0 0)
    have h1 := z2_val_lt (M 0 1)
    have h2 := z2_val_lt (M 1 0)
    have h3 := z2_val_lt (M 1 1)
    omega⟩

lemma ofMask16_toMask16 (M : Matrix (Fin 2) (Fin 2) F2) : ofMask16 (toMask16 M) = M := by
  have h0 := z2_val_lt (M 0 0)
  have h1 := z2_val_lt (M 0 1)
  have h2 := z2_val_lt (M 1 0)
  have h3 := z2_val_lt (M 1 1)
  ext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    have hk : (toMask16 M).val % 2 = (M 0 0).val := by dsimp [toMask16]; omega
    dsimp only [ofMask16, e16]; rw [hk]; exact z2_cast_val (M 0 0)
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hk : ((toMask16 M).val / 2) % 2 = (M 0 1).val := by dsimp [toMask16]; omega
    dsimp only [ofMask16, e16]; rw [hk]; exact z2_cast_val (M 0 1)
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hk : ((toMask16 M).val / 4) % 2 = (M 1 0).val := by dsimp [toMask16]; omega
    dsimp only [ofMask16, e16]; rw [hk]; exact z2_cast_val (M 1 0)
  | ⟨1, _⟩, ⟨1, _⟩ =>
    have hk : ((toMask16 M).val / 8) % 2 = (M 1 1).val := by dsimp [toMask16]; omega
    dsimp only [ofMask16, e16]; rw [hk]; exact z2_cast_val (M 1 1)

lemma toMask16_ofMask16 (m : Fin 16) : toMask16 (ofMask16 m) = m := by
  revert m; decide

def xor16 (a b : Fin 16) : Fin 16 :=
  ⟨((a.val % 2 + b.val % 2) % 2) +
    2 * (((a.val / 2) % 2 + (b.val / 2) % 2) % 2) +
    4 * (((a.val / 4) % 2 + (b.val / 4) % 2) % 2) +
    8 * (((a.val / 8) % 2 + (b.val / 8) % 2) % 2), by omega⟩

def det16 (m : Fin 16) : F2 :=
  e16 m 0 0 * e16 m 1 1 + e16 m 0 1 * e16 m 1 0

def tr16 (m : Fin 16) : F2 :=
  e16 m 0 0 + e16 m 1 1

def q16 (m : Fin 16) : F2 :=
  tr16 m + det16 m

def polar16 (a b : Fin 16) : F2 :=
  q16 (xor16 a b) + q16 a + q16 b

def dot16 (a b : Fin 16) : F2 :=
  e16 a 0 0 * e16 b 0 0 + e16 a 0 1 * e16 b 0 1 +
  e16 a 1 0 * e16 b 1 0 + e16 a 1 1 * e16 b 1 1

def mul16 (a b : Fin 16) : Fin 16 :=
  toMask16 (fun i j => e16 a i 0 * e16 b 0 j + e16 a i 1 * e16 b 1 j)

def transp16 (a : Fin 16) : Fin 16 :=
  toMask16 (fun i j => e16 a j i)

def applyLin (t0 t1 t2 t3 x : Fin 16) : Fin 16 :=
  let r0 : Fin 16 := if x.val % 2 == 1 then t0 else 0
  let r1 : Fin 16 := if (x.val / 2) % 2 == 1 then t1 else 0
  let r2 : Fin 16 := if (x.val / 4) % 2 == 1 then t2 else 0
  let r3 : Fin 16 := if (x.val / 8) % 2 == 1 then t3 else 0
  xor16 (xor16 r0 r1) (xor16 r2 r3)

def L1 (i : Fin 6) : Fin 16 :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 10
  | ⟨5, _⟩ => 12

def L0 (i : Fin 4) : Fin 16 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 15

lemma xor16_comm (a b : Fin 16) : xor16 a b = xor16 b a := by revert a b; decide
lemma xor16_assoc (a b c : Fin 16) : xor16 (xor16 a b) c = xor16 a (xor16 b c) := by revert a b c; decide
lemma xor16_self (a : Fin 16) : xor16 a a = 0 := by revert a; decide
lemma xor16_zero (a : Fin 16) : xor16 a 0 = a := by revert a; decide
lemma xor16_zero_left (a : Fin 16) : xor16 0 a = a := by revert a; decide

lemma xor16_inj (v : Fin 16) : Function.Injective (xor16 v) := by
  intro x y h
  have := congrArg (xor16 v) h
  rwa [← xor16_assoc, ← xor16_assoc, xor16_self, xor16_zero_left, xor16_zero_left] at this

lemma dot16_zero (c : Fin 16) : dot16 c 0 = 0 := by revert c; decide
lemma dot16_xor (c a b : Fin 16) : dot16 c (xor16 a b) = dot16 c a + dot16 c b := by revert c a b; decide

lemma exists_orth3 (v0 v1 v2 : Fin 16) :
    ∃ c : Fin 16, c ≠ 0 ∧ dot16 c v0 = 0 ∧ dot16 c v1 = 0 ∧ dot16 c v2 = 0 := by
  revert v0 v1 v2; decide

lemma polar16_nondeg (a : Fin 16) (h : ∀ b : Fin 16, polar16 a b = 0) : a = 0 := by
  revert a h; decide

lemma polar16_formula (a b : Fin 16) :
    polar16 a b =
      e16 a 0 0 * e16 b 1 1 + e16 b 0 0 * e16 a 1 1 +
      e16 a 0 1 * e16 b 1 0 + e16 b 0 1 * e16 a 1 0 := by
  revert a b; decide

lemma mul16_entry (a b : Fin 16) (i j : Fin 2) :
    e16 (mul16 a b) i j = e16 a i 0 * e16 b 0 j + e16 a i 1 * e16 b 1 j := by
  revert a b i j; decide

lemma transp16_entry (a : Fin 16) (i j : Fin 2) :
    e16 (transp16 a) i j = e16 a j i := by
  revert a i j; decide

lemma e16_xor (a b : Fin 16) (i j : Fin 2) :
    e16 (xor16 a b) i j = e16 a i j + e16 b i j := by
  revert a b i j; decide

lemma q16_conj (p a b : Fin 16) (hp : det16 p = 1)
    (h : mul16 b p = mul16 p a ∨ mul16 b p = mul16 p (transp16 a)) :
    q16 a = q16 b := by
  revert p a b hp h; decide

lemma mem_L1 (m : Fin 16) (hd : det16 m = 0) (ht : tr16 m = 1) : ∃ i : Fin 6, L1 i = m := by
  revert m hd ht; decide

lemma mem_L0 (m : Fin 16) (hd : det16 m = 0) (ht : tr16 m = 0) : ∃ i : Fin 4, L0 i = m := by
  revert m hd ht; decide

lemma classify_T (i0 : Fin 6) (i1 : Fin 4)
    (h01 : polar16 (L1 i0) (L0 i1) = 0)
    (i2 : Fin 4)
    (h02 : polar16 (L1 i0) (L0 i2) = 0) (h12 : polar16 (L0 i1) (L0 i2) = 1)
    (i3 : Fin 6)
    (h03 : polar16 (L1 i0) (L1 i3) = 1) (h13 : polar16 (L0 i1) (L1 i3) = 0)
    (h23 : polar16 (L0 i2) (L1 i3) = 0) :
    ∃ P : Fin 16, det16 P = 1 ∧
      ((mul16 (L1 i0) P = mul16 P 1 ∧ mul16 (L0 i1) P = mul16 P 2 ∧
        mul16 (L0 i2) P = mul16 P 4 ∧ mul16 (L1 i3) P = mul16 P 8) ∨
       (mul16 (L1 i0) P = mul16 P 1 ∧ mul16 (L0 i1) P = mul16 P 4 ∧
        mul16 (L0 i2) P = mul16 P 2 ∧ mul16 (L1 i3) P = mul16 P 8)) := by
  revert i0 i1 h01 i2 h02 h12 i3 h03 h13 h23; decide

lemma e16_ite_bit0 (t x : Fin 16) (i j : Fin 2) :
    e16 (if x.val % 2 == 1 then t else 0) i j = e16 t i j * e16 x 0 0 := by
  revert t x i j; decide

lemma e16_ite_bit1 (t x : Fin 16) (i j : Fin 2) :
    e16 (if (x.val / 2) % 2 == 1 then t else 0) i j = e16 t i j * e16 x 0 1 := by
  revert t x i j; decide

lemma e16_ite_bit2 (t x : Fin 16) (i j : Fin 2) :
    e16 (if (x.val / 4) % 2 == 1 then t else 0) i j = e16 t i j * e16 x 1 0 := by
  revert t x i j; decide

lemma e16_ite_bit3 (t x : Fin 16) (i j : Fin 2) :
    e16 (if (x.val / 8) % 2 == 1 then t else 0) i j = e16 t i j * e16 x 1 1 := by
  revert t x i j; decide

lemma e16_applyLin (t0 t1 t2 t3 x : Fin 16) (i j : Fin 2) :
    e16 (applyLin t0 t1 t2 t3 x) i j =
      e16 t0 i j * e16 x 0 0 + e16 t1 i j * e16 x 0 1 +
      e16 t2 i j * e16 x 1 0 + e16 t3 i j * e16 x 1 1 := by
  dsimp only [applyLin]
  rw [e16_xor, e16_xor, e16_xor, e16_ite_bit0, e16_ite_bit1, e16_ite_bit2, e16_ite_bit3]
  ring

lemma q16_basis : q16 1 = 1 ∧ q16 2 = 0 ∧ q16 4 = 0 ∧ q16 8 = 1 := by decide

lemma polar16_basis :
    polar16 1 2 = 0 ∧ polar16 1 4 = 0 ∧ polar16 1 8 = 1 ∧
    polar16 2 4 = 1 ∧ polar16 2 8 = 0 ∧ polar16 4 8 = 0 := by decide

lemma det_of_matrix (M : Matrix (Fin 2) (Fin 2) F2) : M.det = det16 (toMask16 M) := by
  rw [← ofMask16_toMask16 M]
  generalize toMask16 M = m
  rw [toMask16_ofMask16, Matrix.det_fin_two]
  revert m; decide

lemma trace_add_det_of_matrix (M : Matrix (Fin 2) (Fin 2) F2) :
    M.trace + M.det = q16 (toMask16 M) := by
  rw [← ofMask16_toMask16 M]
  generalize toMask16 M = m
  rw [toMask16_ofMask16, Matrix.det_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  revert m; decide

lemma toMask16_add (M N : Matrix (Fin 2) (Fin 2) F2) :
    toMask16 (M + N) = xor16 (toMask16 M) (toMask16 N) := by
  rw [← ofMask16_toMask16 M, ← ofMask16_toMask16 N]
  generalize toMask16 M = m
  generalize toMask16 N = n
  rw [toMask16_ofMask16, toMask16_ofMask16]
  have h : ofMask16 m + ofMask16 n = ofMask16 (xor16 m n) := by
    ext i j
    exact (e16_xor m n i j).symm
  rw [h, toMask16_ofMask16]

lemma toMask16_zero : toMask16 (0 : Matrix (Fin 2) (Fin 2) F2) = 0 := by decide

lemma toMask16_mul (M N : Matrix (Fin 2) (Fin 2) F2) :
    toMask16 (M * N) = mul16 (toMask16 M) (toMask16 N) := by
  rw [← ofMask16_toMask16 M, ← ofMask16_toMask16 N]
  generalize toMask16 M = m
  generalize toMask16 N = n
  rw [toMask16_ofMask16, toMask16_ofMask16]
  have h : ofMask16 m * ofMask16 n = ofMask16 (mul16 m n) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ofMask16]
    exact (mul16_entry m n i j).symm
  rw [h, toMask16_ofMask16]

lemma toMask16_transpose (M : Matrix (Fin 2) (Fin 2) F2) :
    toMask16 M.transpose = transp16 (toMask16 M) := by
  rw [← ofMask16_toMask16 M]
  generalize toMask16 M = m
  rw [toMask16_ofMask16]
  have h : (ofMask16 m).transpose = ofMask16 (transp16 m) := by
    ext i j
    exact (transp16_entry m i j).symm
  rw [h, toMask16_ofMask16]

lemma double_step (S T : Finset (Fin 16)) (v : Fin 16)
    (hTS : T ⊆ S) (hTadd : ∀ x ∈ T, ∀ y ∈ T, xor16 x y ∈ T)
    (hSadd : ∀ x ∈ S, ∀ y ∈ S, xor16 x y ∈ S)
    (hvS : v ∈ S) (hvT : v ∉ T) :
    let T' := T ∪ T.image (xor16 v)
    T' ⊆ S ∧ (∀ x ∈ T', ∀ y ∈ T', xor16 x y ∈ T') ∧
    T'.card = 2 * T.card ∧
    (∀ c : Fin 16, (∀ x ∈ T, dot16 c x = 0) → dot16 c v = 0 → ∀ x ∈ T', dot16 c x = 0) := by
  intro T'
  have hdisj : Disjoint T (T.image (xor16 v)) := by
    rw [Finset.disjoint_left]
    intro x hxT hxI
    rcases Finset.mem_image.mp hxI with ⟨y, hyT, hyx⟩
    have hv : v = xor16 x y := by
      rw [← hyx, xor16_assoc, xor16_self, xor16_zero]
    rw [hv] at hvT
    exact hvT (hTadd x hxT y hyT)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hTS h1
    · rcases Finset.mem_image.mp h2 with ⟨y, hyT, rfl⟩
      exact hSadd v hvS y (hTS hyT)
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact Finset.mem_union_left _ (hTadd x hx1 y hy1)
      · rcases Finset.mem_image.mp hy2 with ⟨y', hy'T, rfl⟩
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨xor16 x y', hTadd x hx1 y' hy'T, ?_⟩
        rw [← xor16_assoc, xor16_comm v x, xor16_assoc]
    · rcases Finset.mem_image.mp hx2 with ⟨x', hx'T, rfl⟩
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨xor16 x' y, hTadd x' hx'T y hy1, ?_⟩
        rw [xor16_assoc]
      · rcases Finset.mem_image.mp hy2 with ⟨y', hy'T, rfl⟩
        apply Finset.mem_union_left
        have : xor16 (xor16 v x') (xor16 v y') = xor16 x' y' := by
          rw [xor16_assoc, ← xor16_assoc x' v y', xor16_comm x' v, xor16_assoc v x' y',
            ← xor16_assoc v v, xor16_self, xor16_zero_left]
        rw [this]
        exact hTadd x' hx'T y' hy'T
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective T (xor16_inj v)]
    omega
  · intro c hcT hcv x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hcT x h1
    · rcases Finset.mem_image.mp h2 with ⟨y, hyT, rfl⟩
      rw [dot16_xor, hcv, hcT y hyT, add_zero]

lemma fin16_subgroup_univ (S : Finset (Fin 16))
    (h0 : (0 : Fin 16) ∈ S)
    (hSadd : ∀ x ∈ S, ∀ y ∈ S, xor16 x y ∈ S)
    (hnd : ∀ c : Fin 16, c ≠ 0 → ∃ x ∈ S, dot16 c x ≠ 0) :
    ∀ y : Fin 16, y ∈ S := by
  let T0 : Finset (Fin 16) := {0}
  have hT0S : T0 ⊆ S := by intro x hx; simp only [T0, Finset.mem_singleton] at hx; rwa [hx]
  have hT0add : ∀ x ∈ T0, ∀ y ∈ T0, xor16 x y ∈ T0 := by
    intro x hx y hy
    simp only [T0, Finset.mem_singleton] at hx hy ⊢
    rw [hx, hy, xor16_zero]
  have hT0dot : ∀ c : Fin 16, ∀ x ∈ T0, dot16 c x = 0 := by
    intro c x hx
    simp only [T0, Finset.mem_singleton] at hx
    rw [hx, dot16_zero]
  by_cases h1 : ∃ v0 ∈ S, v0 ∉ T0
  · rcases h1 with ⟨v0, hv0S, hv0T⟩
    set T1 := T0 ∪ T0.image (xor16 v0)
    rcases double_step S T0 v0 hT0S hT0add hSadd hv0S hv0T with ⟨hT1S, hT1add, hT1card, hT1dot⟩
    by_cases h2 : ∃ v1 ∈ S, v1 ∉ T1
    · rcases h2 with ⟨v1, hv1S, hv1T⟩
      set T2 := T1 ∪ T1.image (xor16 v1)
      rcases double_step S T1 v1 hT1S hT1add hSadd hv1S hv1T with ⟨hT2S, hT2add, hT2card, hT2dot⟩
      by_cases h3 : ∃ v2 ∈ S, v2 ∉ T2
      · rcases h3 with ⟨v2, hv2S, hv2T⟩
        set T3 := T2 ∪ T2.image (xor16 v2)
        rcases double_step S T2 v2 hT2S hT2add hSadd hv2S hv2T with ⟨hT3S, hT3add, hT3card, hT3dot⟩
        by_cases h4 : ∃ v3 ∈ S, v3 ∉ T3
        · rcases h4 with ⟨v3, hv3S, hv3T⟩
          set T4 := T3 ∪ T3.image (xor16 v3)
          rcases double_step S T3 v3 hT3S hT3add hSadd hv3S hv3T with ⟨hT4S, _, hT4card, _⟩
          have hcard0 : T0.card = 1 := rfl
          have hcard1 : T1.card = 2 * T0.card := hT1card
          have hcard2 : T2.card = 2 * T1.card := hT2card
          have hcard3 : T3.card = 2 * T2.card := hT3card
          have hcard4 : T4.card = 2 * T3.card := hT4card
          have hcard4' : T4.card = 16 := by omega
          have hS16 : S.card = Fintype.card (Fin 16) := by
            have hle1 : T4.card ≤ S.card := Finset.card_le_card hT4S
            have hle2 : S.card ≤ Fintype.card (Fin 16) := Finset.card_le_univ S
            have h16 : Fintype.card (Fin 16) = 16 := Fintype.card_fin 16
            omega
          have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hS16
          intro y; rw [hSuniv]; exact Finset.mem_univ y
        · exfalso
          rcases exists_orth3 v0 v1 v2 with ⟨c, hc0, hv0c, hv1c, hv2c⟩
          rcases hnd c hc0 with ⟨x, hxS, hcx⟩
          have hxT3 : x ∈ T3 := by by_contra hnx; exact h4 ⟨x, hxS, hnx⟩
          exact hcx (hT3dot c (hT2dot c (hT1dot c (hT0dot c) hv0c) hv1c) hv2c x hxT3)
      · exfalso
        rcases exists_orth3 v0 v1 0 with ⟨c, hc0, hv0c, hv1c, _⟩
        rcases hnd c hc0 with ⟨x, hxS, hcx⟩
        have hxT2 : x ∈ T2 := by by_contra hnx; exact h3 ⟨x, hxS, hnx⟩
        exact hcx (hT2dot c (hT1dot c (hT0dot c) hv0c) hv1c x hxT2)
    · exfalso
      rcases exists_orth3 v0 0 0 with ⟨c, hc0, hv0c, _, _⟩
      rcases hnd c hc0 with ⟨x, hxS, hcx⟩
      have hxT1 : x ∈ T1 := by by_contra hnx; exact h2 ⟨x, hxS, hnx⟩
      exact hcx (hT1dot c (hT0dot c) hv0c x hxT1)
  · exfalso
    rcases exists_orth3 0 0 0 with ⟨c, hc0, _, _, _⟩
    rcases hnd c hc0 with ⟨x, hxS, hcx⟩
    have hxT0 : x ∈ T0 := by by_contra hnx; exact h1 ⟨x, hxS, hnx⟩
    exact hcx (hT0dot c x hxT0)

end PEqualNP.Outside.L_lib_1684_aux

theorem PEqualNP.Outside.L_lib_1684 :
let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (bit : K →ₗ[F] F), bit ≠ 0 →
  let independent := fun (A : Matrix (Fin 2) (Fin 2) K) =>
    LinearIndependent F (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)
  let detector := fun (A : Matrix (Fin 2) (Fin 2) K) (w : K) =>
    let H : Matrix (Fin 2) (Fin 2) F := fun i j => bit (A i j * w)
    Matrix.trace H + Matrix.det H
  ∀ A B : Matrix (Fin 2) (Fin 2) K,
    A.det = 0 → B.det = 0 → independent A → independent B →
      ((∀ w, detector A w = detector B w) ↔
        ∃ P : Matrix (Fin 2) (Fin 2) F, P.det ≠ 0 ∧
          let L := P.map (algebraMap F K)
          (B * L = L * A ∨ B * L = L * A.transpose)) := by
  open PEqualNP.Outside.L_lib_1684_aux in
  dsimp only
  intro K _ _ _ bit hbit A B hAdet hBdet hAind hBind
  have h2K : (2 : K) = 0 := by
    have h2F : (1 : F2) + 1 = 0 := by decide
    have h := congrArg (algebraMap F2 K) h2F
    rw [map_add, map_one, map_zero, one_add_one_eq_two] at h
    exact h
  have hadd_self : ∀ x : K, x + x = 0 := fun x => by
    rw [← two_mul, h2K, zero_mul]
  have hneg_eq : ∀ x : K, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, hadd_self]
  have hsq_add : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
      _ = x ^ 2 + y ^ 2 := by rw [hadd_self, add_zero]
  have hbit_smul : ∀ (c : F2) (x : K), bit (algebraMap F2 K c * x) = c * bit x := fun c x => by
    rw [← Algebra.smul_def, bit.map_smul, smul_eq_mul]
  have hbit_nondeg : ∀ u : K, (∀ w : K, bit (u * w) = 0) → u = 0 := by
    intro u hu
    by_contra hu0
    have hz : ∃ z : K, bit z ≠ 0 := by
      by_contra h
      push Not at h
      exact hbit (LinearMap.ext fun z => h z)
    rcases hz with ⟨z, hzb⟩
    have h1 := hu (u⁻¹ * z)
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at h1
    exact hzb h1
  let phiA : K → Matrix (Fin 2) (Fin 2) F2 := fun w i j => bit (A i j * w)
  let phiB : K → Matrix (Fin 2) (Fin 2) F2 := fun w i j => bit (B i j * w)
  have hphiA_add : ∀ w1 w2 : K, phiA (w1 + w2) = phiA w1 + phiA w2 := by
    intro w1 w2; ext i j; change bit (A i j * (w1 + w2)) = bit (A i j * w1) + bit (A i j * w2)
    rw [mul_add, bit.map_add]
  have hphiB_add : ∀ w1 w2 : K, phiB (w1 + w2) = phiB w1 + phiB w2 := by
    intro w1 w2; ext i j; change bit (B i j * (w1 + w2)) = bit (B i j * w1) + bit (B i j * w2)
    rw [mul_add, bit.map_add]
  have hphiA_zero : phiA 0 = 0 := by ext i j; simp [phiA]
  have hphiB_zero : phiB 0 = 0 := by ext i j; simp [phiB]
  constructor
  · intro hdetEq
    have hsurj : ∀ (M : Matrix (Fin 2) (Fin 2) K),
        LinearIndependent F2 (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) →
        ∀ m : Fin 16, ∃ w : K, toMask16 (fun i j => bit (M i j * w)) = m := by
      intro M hMind
      classical
      let S : Finset (Fin 16) :=
        Finset.univ.filter (fun m => ∃ w : K, toMask16 (fun i j => bit (M i j * w)) = m)
      have hSall : ∀ m : Fin 16, m ∈ S := by
        apply fin16_subgroup_univ S
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨0, ?_⟩
          have h0 : Matrix.of (fun i j => bit (M i j * 0)) = (0 : Matrix (Fin 2) (Fin 2) F2) := by
            ext i j; simp
          exact (congrArg toMask16 h0).trans toMask16_zero
        · intro x hx y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
          rcases hx with ⟨w1, rfl⟩
          rcases hy with ⟨w2, rfl⟩
          refine ⟨w1 + w2, ?_⟩
          have hadd : Matrix.of (fun i j => bit (M i j * (w1 + w2))) =
              Matrix.of (fun i j => bit (M i j * w1)) +
              Matrix.of (fun i j => bit (M i j * w2)) := by
            ext i j
            change bit (M i j * (w1 + w2)) = bit (M i j * w1) + bit (M i j * w2)
            rw [mul_add, bit.map_add]
          exact (congrArg toMask16 hadd).trans (toMask16_add _ _)
        · intro c hc0
          let u : K :=
            algebraMap F2 K (e16 c 0 0) * M 0 0 + algebraMap F2 K (e16 c 0 1) * M 0 1 +
            algebraMap F2 K (e16 c 1 0) * M 1 0 + algebraMap F2 K (e16 c 1 1) * M 1 1
          have hu0 : u ≠ 0 := by
            intro hu
            have hlin := (Fintype.linearIndependent_iff.mp hMind)
              (fun ij : Fin 2 × Fin 2 => e16 c ij.1 ij.2)
            have hsum : ∑ ij : Fin 2 × Fin 2, e16 c ij.1 ij.2 • M ij.1 ij.2 = 0 := by
              rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [Algebra.smul_def]
              calc algebraMap F2 K (e16 c 0 0) * M 0 0 + algebraMap F2 K (e16 c 0 1) * M 0 1 +
                    (algebraMap F2 K (e16 c 1 0) * M 1 0 + algebraMap F2 K (e16 c 1 1) * M 1 1)
                  = u := by dsimp [u]; ring
                _ = 0 := hu
            have hall0 := hlin hsum
            have hcm : ofMask16 c = 0 := by
              ext i j
              exact hall0 (i, j)
            have : c = 0 := by rw [← toMask16_ofMask16 c, hcm, toMask16_zero]
            exact hc0 this
          have hbw : ∃ w : K, bit (u * w) ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hu0 (hbit_nondeg u hall)
          rcases hbw with ⟨w, hbw⟩
          refine ⟨toMask16 (fun i j => bit (M i j * w)),
            by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, rfl⟩, ?_⟩
          have hdot : dot16 c (toMask16 (fun i j => bit (M i j * w))) = bit (u * w) := by
            dsimp only [dot16]
            have he : ∀ i j, e16 (toMask16 (fun i j => bit (M i j * w))) i j = bit (M i j * w) := by
              intro i j
              exact congrFun (congrFun (ofMask16_toMask16 (fun i j => bit (M i j * w))) i) j
            rw [he 0 0, he 0 1, he 1 0, he 1 1]
            dsimp only [u]
            simp only [add_mul, bit.map_add, mul_assoc, hbit_smul]
          rw [hdot]
          exact hbw
      intro m
      have hm := hSall m
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hsurjA := hsurj A hAind
    have hsurjB := hsurj B hBind
    have hq_eq : ∀ w : K, q16 (toMask16 (phiA w)) = q16 (toMask16 (phiB w)) := by
      intro w
      rw [← trace_add_det_of_matrix (phiA w), ← trace_add_det_of_matrix (phiB w)]
      exact hdetEq w
    have hpolar_eq : ∀ w1 w2 : K,
        polar16 (toMask16 (phiA w1)) (toMask16 (phiA w2)) =
        polar16 (toMask16 (phiB w1)) (toMask16 (phiB w2)) := by
      intro w1 w2
      dsimp only [polar16]
      rw [← toMask16_add, ← hphiA_add, ← toMask16_add, ← hphiB_add]
      rw [hq_eq (w1 + w2), hq_eq w1, hq_eq w2]
    have hker : ∀ w : K, toMask16 (phiA w) = 0 → toMask16 (phiB w) = 0 := by
      intro w hwA
      apply polar16_nondeg
      intro y
      rcases hsurjB y with ⟨w2, hw2⟩
      rw [← hw2, ← hpolar_eq w w2, hwA]
      have h0 : ∀ a : Fin 16, polar16 0 a = 0 := by decide
      exact h0 _
    classical
    let T : Fin 16 → Fin 16 := fun x => toMask16 (phiB (Classical.choose (hsurjA x)))
    have hT_spec : ∀ w : K, toMask16 (phiB w) = T (toMask16 (phiA w)) := by
      intro w
      set x := toMask16 (phiA w)
      set w0 := Classical.choose (hsurjA x)
      have hw0 : toMask16 (phiA w0) = x := Classical.choose_spec (hsurjA x)
      have hdiffA : toMask16 (phiA (w + w0)) = 0 := by
        rw [hphiA_add, toMask16_add, hw0, xor16_self]
      have hdiffB : toMask16 (phiB (w + w0)) = 0 := hker (w + w0) hdiffA
      rw [hphiB_add, toMask16_add] at hdiffB
      have := congrArg (fun z => xor16 z (toMask16 (phiB w0))) hdiffB
      simpa [T, x, w0, xor16_assoc, xor16_self, xor16_zero, xor16_zero_left] using this
    have hT_zero : T 0 = 0 := by
      have := (hT_spec 0).symm
      simpa [hphiA_zero, hphiB_zero, toMask16_zero] using this
    have hT_add : ∀ x y : Fin 16, T (xor16 x y) = xor16 (T x) (T y) := by
      intro x y
      rcases hsurjA x with ⟨w1, hw1⟩
      rcases hsurjA y with ⟨w2, hw2⟩
      have h12 : toMask16 (phiA (w1 + w2)) = xor16 x y := by
        rw [hphiA_add, toMask16_add, hw1, hw2]
      calc T (xor16 x y) = toMask16 (phiB (w1 + w2)) := by rw [← h12, hT_spec]
        _ = xor16 (toMask16 (phiB w1)) (toMask16 (phiB w2)) := by rw [hphiB_add, toMask16_add]
        _ = xor16 (T x) (T y) := by rw [hT_spec w1, hT_spec w2, hw1, hw2]
    have hT_q : ∀ x : Fin 16, q16 (T x) = q16 x := by
      intro x
      rcases hsurjA x with ⟨w, hw⟩
      rw [← hw, ← hT_spec w, ← hq_eq w]
    set t0 := T 1
    set t1 := T 2
    set t2 := T 4
    set t3 := T 8
    have hT_eq_lin : ∀ x : Fin 16, T x = applyLin t0 t1 t2 t3 x := by
      intro x
      have hx : x = xor16 (xor16 (if x.val % 2 == 1 then 1 else 0) (if (x.val / 2) % 2 == 1 then 2 else 0))
          (xor16 (if (x.val / 4) % 2 == 1 then 4 else 0) (if (x.val / 8) % 2 == 1 then 8 else 0)) := by
        revert x; decide
      conv_lhs => rw [hx]
      rw [hT_add, hT_add, hT_add]
      dsimp only [applyLin]
      have hif : ∀ (b : Bool) (c : Fin 16), T (if b then c else 0) = if b then T c else 0 := by
        intro b c; cases b <;> simp [hT_zero]
      rw [hif, hif, hif, hif]
    have hBij : ∀ i j : Fin 2,
        B i j = algebraMap F2 K (e16 t0 i j) * A 0 0 + algebraMap F2 K (e16 t1 i j) * A 0 1 +
          algebraMap F2 K (e16 t2 i j) * A 1 0 + algebraMap F2 K (e16 t3 i j) * A 1 1 := by
      intro i j
      set rhs := algebraMap F2 K (e16 t0 i j) * A 0 0 + algebraMap F2 K (e16 t1 i j) * A 0 1 +
        algebraMap F2 K (e16 t2 i j) * A 1 0 + algebraMap F2 K (e16 t3 i j) * A 1 1
      have hdiff0 : B i j + rhs = 0 := by
        apply hbit_nondeg
        intro w
        rw [add_mul, bit.map_add]
        have hlhs : bit (B i j * w) = e16 (toMask16 (phiB w)) i j :=
          (congrFun (congrFun (ofMask16_toMask16 (phiB w)) i) j).symm
        have heA : ∀ r c, e16 (toMask16 (phiA w)) r c = bit (A r c * w) := fun r c =>
          congrFun (congrFun (ofMask16_toMask16 (phiA w)) r) c
        rw [hlhs, hT_spec w, hT_eq_lin, e16_applyLin, heA 0 0, heA 0 1, heA 1 0, heA 1 1]
        dsimp only [rhs]
        simp only [add_mul, bit.map_add, mul_assoc, hbit_smul]
        have hz2 : ∀ z : F2, z + z = 0 := by decide
        exact hz2 _
      have := congrArg (fun z => z + rhs) hdiff0
      simpa [add_assoc, hadd_self] using this
    have hT_polar : ∀ x y : Fin 16, polar16 (T x) (T y) = polar16 x y := by
      intro x y
      dsimp only [polar16]
      rw [← hT_add, hT_q, hT_q, hT_q]
    have hp01 : polar16 t0 t1 = 0 := by rw [hT_polar]; exact polar16_basis.1
    have hp02 : polar16 t0 t2 = 0 := by rw [hT_polar]; exact polar16_basis.2.1
    have hp03 : polar16 t0 t3 = 1 := by rw [hT_polar]; exact polar16_basis.2.2.1
    have hp12 : polar16 t1 t2 = 1 := by rw [hT_polar]; exact polar16_basis.2.2.2.1
    have hp13 : polar16 t1 t3 = 0 := by rw [hT_polar]; exact polar16_basis.2.2.2.2.1
    have hp23 : polar16 t2 t3 = 0 := by rw [hT_polar]; exact polar16_basis.2.2.2.2.2
    have hBdet_exp : B.det =
        algebraMap F2 K (det16 t0) * (A 0 0) ^ 2 +
        algebraMap F2 K (det16 t1) * (A 0 1) ^ 2 +
        algebraMap F2 K (det16 t2) * (A 1 0) ^ 2 +
        algebraMap F2 K (det16 t3) * (A 1 1) ^ 2 +
        algebraMap F2 K (polar16 t0 t1) * (A 0 0 * A 0 1) +
        algebraMap F2 K (polar16 t0 t2) * (A 0 0 * A 1 0) +
        algebraMap F2 K (polar16 t0 t3) * (A 0 0 * A 1 1) +
        algebraMap F2 K (polar16 t1 t2) * (A 0 1 * A 1 0) +
        algebraMap F2 K (polar16 t1 t3) * (A 0 1 * A 1 1) +
        algebraMap F2 K (polar16 t2 t3) * (A 1 0 * A 1 1) := by
      rw [Matrix.det_fin_two, sub_eq_add_neg, hneg_eq, hBij 0 0, hBij 0 1, hBij 1 0, hBij 1 1]
      simp only [det16, polar16_formula, map_add, map_mul]
      ring
    have hAdet' : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 0 := by
      rw [Matrix.det_fin_two, sub_eq_add_neg, hneg_eq] at hAdet
      exact hAdet
    rw [hBdet, hp01, hp02, hp03, hp12, hp13, hp23, map_zero, map_one] at hBdet_exp
    have hsq0 : (algebraMap F2 K (det16 t0) * A 0 0 + algebraMap F2 K (det16 t1) * A 0 1 +
        algebraMap F2 K (det16 t2) * A 1 0 + algebraMap F2 K (det16 t3) * A 1 1) ^ 2 = 0 := by
      rw [hsq_add, hsq_add, hsq_add, mul_pow, mul_pow, mul_pow, mul_pow]
      have hmp : ∀ z : F2, (algebraMap F2 K z) ^ 2 = algebraMap F2 K z := fun z => by
        rw [sq, ← map_mul, z2_mul_self]
      rw [hmp, hmp, hmp, hmp]
      have hsimp :
          algebraMap F2 K (det16 t0) * (A 0 0) ^ 2 +
          algebraMap F2 K (det16 t1) * (A 0 1) ^ 2 +
          algebraMap F2 K (det16 t2) * (A 1 0) ^ 2 +
          algebraMap F2 K (det16 t3) * (A 1 1) ^ 2 =
          -(A 0 0 * A 1 1 + A 0 1 * A 1 0) := by
        have h1 : 0 =
            algebraMap F2 K (det16 t0) * (A 0 0) ^ 2 +
            algebraMap F2 K (det16 t1) * (A 0 1) ^ 2 +
            algebraMap F2 K (det16 t2) * (A 1 0) ^ 2 +
            algebraMap F2 K (det16 t3) * (A 1 1) ^ 2 +
            (A 0 0 * A 1 1 + A 0 1 * A 1 0) := by
          simpa only [zero_mul, one_mul, add_zero, add_assoc] using hBdet_exp
        rw [hAdet', add_zero] at h1
        rw [hAdet', neg_zero]
        exact h1.symm
      rw [hsimp, hAdet', neg_zero]
    have hlin0 : algebraMap F2 K (det16 t0) * A 0 0 + algebraMap F2 K (det16 t1) * A 0 1 +
        algebraMap F2 K (det16 t2) * A 1 0 + algebraMap F2 K (det16 t3) * A 1 1 = 0 :=
      sq_eq_zero_iff.mp hsq0
    let coeff : Fin 2 × Fin 2 → F2
      | (0, 0) => det16 t0
      | (0, 1) => det16 t1
      | (1, 0) => det16 t2
      | (1, 1) => det16 t3
    have hcoeff0 : ∀ ij : Fin 2 × Fin 2, coeff ij = 0 := by
      apply (Fintype.linearIndependent_iff.mp hAind) coeff
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [coeff, Algebra.smul_def]
      calc algebraMap F2 K (det16 t0) * A 0 0 + algebraMap F2 K (det16 t1) * A 0 1 +
            (algebraMap F2 K (det16 t2) * A 1 0 + algebraMap F2 K (det16 t3) * A 1 1)
          = algebraMap F2 K (det16 t0) * A 0 0 + algebraMap F2 K (det16 t1) * A 0 1 +
            algebraMap F2 K (det16 t2) * A 1 0 + algebraMap F2 K (det16 t3) * A 1 1 := by ring
        _ = 0 := hlin0
    have hd0 : det16 t0 = 0 := hcoeff0 (0, 0)
    have hd1 : det16 t1 = 0 := hcoeff0 (0, 1)
    have hd2 : det16 t2 = 0 := hcoeff0 (1, 0)
    have hd3 : det16 t3 = 0 := hcoeff0 (1, 1)
    have htr0 : tr16 t0 = 1 := by
      have h := hT_q 1; dsimp only [q16] at h; rw [hd0, add_zero] at h; exact h.trans q16_basis.1
    have htr1 : tr16 t1 = 0 := by
      have h := hT_q 2; dsimp only [q16] at h; rw [hd1, add_zero] at h; exact h.trans q16_basis.2.1
    have htr2 : tr16 t2 = 0 := by
      have h := hT_q 4; dsimp only [q16] at h; rw [hd2, add_zero] at h; exact h.trans q16_basis.2.2.1
    have htr3 : tr16 t3 = 1 := by
      have h := hT_q 8; dsimp only [q16] at h; rw [hd3, add_zero] at h; exact h.trans q16_basis.2.2.2
    rcases mem_L1 t0 hd0 htr0 with ⟨i0, hi0⟩
    rcases mem_L0 t1 hd1 htr1 with ⟨i1, hi1⟩
    rcases mem_L0 t2 hd2 htr2 with ⟨i2, hi2⟩
    rcases mem_L1 t3 hd3 htr3 with ⟨i3, hi3⟩
    rcases classify_T i0 i1 (by rwa [hi0, hi1]) i2 (by rwa [hi0, hi2]) (by rwa [hi1, hi2])
      i3 (by rwa [hi0, hi3]) (by rwa [hi1, hi3]) (by rwa [hi2, hi3]) with ⟨P, hPdet, hPconj⟩
    rw [hi0, hi1, hi2, hi3] at hPconj
    refine ⟨ofMask16 P, ?_, ?_⟩
    · rw [det_of_matrix, toMask16_ofMask16, hPdet]
      decide
    · have hBL : ∀ i j : Fin 2,
          (B * (ofMask16 P).map (algebraMap F2 K)) i j =
            algebraMap F2 K (e16 (mul16 t0 P) i j) * A 0 0 +
            algebraMap F2 K (e16 (mul16 t1 P) i j) * A 0 1 +
            algebraMap F2 K (e16 (mul16 t2 P) i j) * A 1 0 +
            algebraMap F2 K (e16 (mul16 t3 P) i j) * A 1 1 := by
        intro i j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, ofMask16,
          hBij i 0, hBij i 1, mul16_entry, map_add, map_mul]
        ring
      have hLA : ∀ i j : Fin 2,
          ((ofMask16 P).map (algebraMap F2 K) * A) i j =
            algebraMap F2 K (e16 (mul16 P 1) i j) * A 0 0 +
            algebraMap F2 K (e16 (mul16 P 2) i j) * A 0 1 +
            algebraMap F2 K (e16 (mul16 P 4) i j) * A 1 0 +
            algebraMap F2 K (e16 (mul16 P 8) i j) * A 1 1 := by
        intro i j
        have he1 : ∀ a b : Fin 2, e16 1 a b = if a = 0 ∧ b = 0 then 1 else 0 := by decide
        have he2 : ∀ a b : Fin 2, e16 2 a b = if a = 0 ∧ b = 1 then 1 else 0 := by decide
        have he4 : ∀ a b : Fin 2, e16 4 a b = if a = 1 ∧ b = 0 then 1 else 0 := by decide
        have he8 : ∀ a b : Fin 2, e16 8 a b = if a = 1 ∧ b = 1 then 1 else 0 := by decide
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, ofMask16,
          mul16_entry, he1, he2, he4, he8]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      have hLAt : ∀ i j : Fin 2,
          ((ofMask16 P).map (algebraMap F2 K) * A.transpose) i j =
            algebraMap F2 K (e16 (mul16 P 1) i j) * A 0 0 +
            algebraMap F2 K (e16 (mul16 P 4) i j) * A 0 1 +
            algebraMap F2 K (e16 (mul16 P 2) i j) * A 1 0 +
            algebraMap F2 K (e16 (mul16 P 8) i j) * A 1 1 := by
        intro i j
        have he1 : ∀ a b : Fin 2, e16 1 a b = if a = 0 ∧ b = 0 then 1 else 0 := by decide
        have he2 : ∀ a b : Fin 2, e16 2 a b = if a = 0 ∧ b = 1 then 1 else 0 := by decide
        have he4 : ∀ a b : Fin 2, e16 4 a b = if a = 1 ∧ b = 0 then 1 else 0 := by decide
        have he8 : ∀ a b : Fin 2, e16 8 a b = if a = 1 ∧ b = 1 then 1 else 0 := by decide
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.map_apply,
          ofMask16, mul16_entry, he1, he2, he4, he8]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rcases hPconj with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · left
        ext i j
        rw [hBL i j, hLA i j, h0, h1, h2, h3]
      · right
        ext i j
        rw [hBL i j, hLAt i j, h0, h1, h2, h3]
  · rintro ⟨P, hPdet, hconj⟩
    intro w
    rw [trace_add_det_of_matrix (phiA w), trace_add_det_of_matrix (phiB w)]
    have hP1 : det16 (toMask16 P) = 1 := by
      rw [← det_of_matrix P]
      exact (z2_ne_zero_iff P.det).mp hPdet
    apply q16_conj (toMask16 P) (toMask16 (phiA w)) (toMask16 (phiB w)) hP1
    have hBL_bit : ∀ i j : Fin 2,
        bit ((B * P.map (algebraMap F2 K)) i j * w) = (phiB w * P) i j := by
      intro i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.map_apply, phiB]
      rw [add_mul, bit.map_add]
      have hcomm : ∀ (x : K) (c : F2), x * algebraMap F2 K c * w = algebraMap F2 K c * (x * w) := by
        intro x c; ring
      rw [hcomm, hcomm, hbit_smul, hbit_smul, mul_comm (P 0 j), mul_comm (P 1 j)]
    have hLA_bit : ∀ (M : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2),
        bit ((P.map (algebraMap F2 K) * M) i j * w) =
          (P * Matrix.of (fun r c => bit (M r c * w))) i j := by
      intro M i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [add_mul, bit.map_add, mul_assoc, mul_assoc, hbit_smul, hbit_smul]
    rcases hconj with h1 | h2
    · left
      rw [← toMask16_mul, ← toMask16_mul]
      congr 1
      ext i j
      rw [← hBL_bit i j, h1, hLA_bit A i j]
      rfl
    · right
      rw [← toMask16_transpose, ← toMask16_mul, ← toMask16_mul]
      congr 1
      ext i j
      rw [← hBL_bit i j, h2, hLA_bit A.transpose i j]
      rfl
