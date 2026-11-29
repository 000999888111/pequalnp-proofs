import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2951

def Ex (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) : Prop :=
  ∀ i j j' h h' i',
    (X i j + Y j' h + Z h' i' = 0) ↔ (i = i' ∧ j = j' ∧ h = h')

theorem key {a b c D : Nat}
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3))
    (P : Fin a → (Fin D → Fin 3)) (Q : Fin b → (Fin D → Fin 3))
    (R : Fin c → (Fin D → Fin 3))
    (hX : ∀ i j, X i j = P i - Q j) (hY : ∀ j h, Y j h = Q j - R h)
    (hZ : ∀ h i, Z h i = R h - P i) (i i' j j' h h') :
    X i j + Y j' h + Z h' i' = (P i + Q j' + R h') - (P i' + Q j + R h) := by
  rw [hX, hY, hZ]; abel

theorem part1 (a b c D : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) :
    Ex a b c D X Y Z ↔
    ∃ (P : Fin a → (Fin D → Fin 3)) (Q : Fin b → (Fin D → Fin 3))
        (R : Fin c → (Fin D → Fin 3)),
      (∀ i j, X i j = P i - Q j) ∧ (∀ j h, Y j h = Q j - R h) ∧
      (∀ h i, Z h i = R h - P i) ∧
      Function.Injective (fun t : Fin a × Fin b × Fin c => P t.1 + Q t.2.1 + R t.2.2) := by
  constructor
  · intro hE
    have diag : ∀ i j h, X i j + Y j h + Z h i = 0 := fun i j h =>
      (hE i j j h h i).2 ⟨rfl, rfl, rfl⟩
    let i0 : Fin a := ⟨0, ha⟩
    let j0 : Fin b := ⟨0, hb⟩
    let h0 : Fin c := ⟨0, hc⟩
    have hX : ∀ i j, X i j = (-Z h0 i) - Y j h0 := by
      intro i j
      have := diag i j h0
      calc X i j = (X i j + Y j h0 + Z h0 i) - Y j h0 - Z h0 i := by abel
        _ = (-Z h0 i) - Y j h0 := by rw [this]; abel
    have hY : ∀ j h, Y j h = Y j h0 - (-Z h0 i0 + Z h i0) := by
      intro j h
      have e1 := diag i0 j h
      have e2 := diag i0 j h0
      calc Y j h = (X i0 j + Y j h + Z h i0) - (X i0 j + Y j h0 + Z h0 i0)
            + Y j h0 - (-Z h0 i0 + Z h i0) := by abel
        _ = Y j h0 - (-Z h0 i0 + Z h i0) := by rw [e1, e2]; abel
    have hZ : ∀ h i, Z h i = (-Z h0 i0 + Z h i0) - (-Z h0 i) := by
      intro h i
      have e1 := diag i j0 h
      rw [hX i j0, hY j0 h] at e1
      calc Z h i = ((-Z h0 i) - Y j0 h0 + (Y j0 h0 - (-Z h0 i0 + Z h i0)) + Z h i)
            + (-Z h0 i0 + Z h i0) - (-Z h0 i) := by abel
        _ = (-Z h0 i0 + Z h i0) - (-Z h0 i) := by rw [e1]; abel
    refine ⟨fun i => -Z h0 i, fun j => Y j h0, fun h => -Z h0 i0 + Z h i0, hX, hY, hZ, ?_⟩
    rintro ⟨i, j', h'⟩ ⟨i', j, h⟩ heq
    have h1 : X i j + Y j' h + Z h' i' = 0 := by
      rw [key X Y Z _ _ _ hX hY hZ]
      exact sub_eq_zero.mpr heq
    obtain ⟨r1, r2, r3⟩ := (hE i j j' h h' i').1 h1
    subst r1 r2 r3
    rfl
  · rintro ⟨P, Q, R, hX, hY, hZ, hinj⟩
    intro i j j' h h' i'
    rw [key X Y Z P Q R hX hY hZ, sub_eq_zero]
    constructor
    · intro heq
      have := @hinj (i, j', h') (i', j, h) heq
      simp only [Prod.mk.injEq] at this
      obtain ⟨r1, r2, r3⟩ := this
      exact ⟨r1, r2.symm, r3.symm⟩
    · rintro ⟨r1, r2, r3⟩
      subst r1 r2 r3
      rfl

theorem part2 (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) (hE : Ex a b c D X Y Z) :
    a * b * c ≤ 3 ^ D := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  obtain ⟨P, Q, R, -, -, -, hinj⟩ := (part1 a b c D ha hb hc X Y Z).1 hE
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this
  rw [mul_assoc]; exact this

def blk (k D s : Nat) (v : Fin k → Fin 3) : Fin D → Fin 3 := fun d =>
  if hd : s ≤ d.val ∧ d.val < s + k then v ⟨d.val - s, by omega⟩ else 0

theorem blk_in (k D s : Nat) (v : Fin k → Fin 3) (m : Fin k) (hs : s + k ≤ D) :
    blk k D s v ⟨s + m.val, by omega⟩ = v m := by
  unfold blk
  rw [dif_pos (by constructor <;> simp <;> omega)]
  congr 1; ext; simp

theorem blk_out (k D s : Nat) (v : Fin k → Fin 3) (d : Fin D)
    (h : d.val < s ∨ s + k ≤ d.val) : blk k D s v d = 0 := by
  unfold blk
  rw [dif_neg (by omega)]

theorem part3 (k D : Nat) :
    (∃ X Y Z, Ex (3^k) (3^k) (3^k) D X Y Z) ↔ 3 * k ≤ D := by
  constructor
  · rintro ⟨X, Y, Z, hE⟩
    have h := part2 _ _ _ D X Y Z hE
    rw [← pow_add, ← pow_add] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).1 h
    omega
  · intro hD
    let e : Fin (3^k) → Fin k → Fin 3 := finFunctionFinEquiv.symm
    have he : Function.Injective e := finFunctionFinEquiv.symm.injective
    let P : Fin (3^k) → Fin D → Fin 3 := fun i => blk k D 0 (e i)
    let Q : Fin (3^k) → Fin D → Fin 3 := fun i => blk k D k (e i)
    let R : Fin (3^k) → Fin D → Fin 3 := fun i => blk k D (2*k) (e i)
    have hpos : 0 < 3 ^ k := by positivity
    refine ⟨fun i j => P i - Q j, fun j h => Q j - R h, fun h i => R h - P i,
      (part1 _ _ _ D hpos hpos hpos _ _ _).2 ⟨P, Q, R, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, ?_⟩⟩
    rintro ⟨i, j, h⟩ ⟨i', j', h'⟩ heq
    simp only at heq
    have b1 : i = i' := by
      apply he; funext m
      have := congrFun heq ⟨0 + m.val, by omega⟩
      simp only [Pi.add_apply, P, Q, R] at this
      rw [blk_in k D 0 _ m (by omega), blk_in k D 0 _ m (by omega),
        blk_out k D k _ _ (Or.inl (by show 0 + m.val < k; omega)),
        blk_out k D k _ _ (Or.inl (by show 0 + m.val < k; omega)),
        blk_out k D (2*k) _ _ (Or.inl (by show 0 + m.val < 2*k; omega)),
        blk_out k D (2*k) _ _ (Or.inl (by show 0 + m.val < 2*k; omega))] at this
      simpa using this
    have b2 : j = j' := by
      apply he; funext m
      have := congrFun heq ⟨k + m.val, by omega⟩
      simp only [Pi.add_apply, P, Q, R] at this
      rw [blk_in k D k _ m (by omega), blk_in k D k _ m (by omega),
        blk_out k D 0 _ _ (Or.inr (by show 0 + k ≤ k + m.val; omega)),
        blk_out k D 0 _ _ (Or.inr (by show 0 + k ≤ k + m.val; omega)),
        blk_out k D (2*k) _ _ (Or.inl (by show k + m.val < 2*k; omega)),
        blk_out k D (2*k) _ _ (Or.inl (by show k + m.val < 2*k; omega))] at this
      simpa using this
    have b3 : h = h' := by
      apply he; funext m
      have := congrFun heq ⟨2 * k + m.val, by omega⟩
      simp only [Pi.add_apply, P, Q, R] at this
      rw [blk_in k D (2*k) _ m (by omega), blk_in k D (2*k) _ m (by omega),
        blk_out k D 0 _ _ (Or.inr (by show 0 + k ≤ 2 * k + m.val; omega)),
        blk_out k D 0 _ _ (Or.inr (by show 0 + k ≤ 2 * k + m.val; omega)),
        blk_out k D k _ _ (Or.inr (by show k + k ≤ 2 * k + m.val; omega)),
        blk_out k D k _ _ (Or.inr (by show k + k ≤ 2 * k + m.val; omega))] at this
      simpa using this
    subst b1 b2 b3
    rfl

end PEqualNP.Outside.L_lib_2951

theorem PEqualNP.Outside.L_lib_2951 : (let exact := fun (a b c D : Nat)
    (X : Fin a → Fin b → (Fin D → Fin 3))
    (Y : Fin b → Fin c → (Fin D → Fin 3))
    (Z : Fin c → Fin a → (Fin D → Fin 3)) =>
  ∀ i j j' h h' i',
    (X i j + Y j' h + Z h' i' = 0) ↔ (i = i' ∧ j = j' ∧ h = h')
(∀ a b c D, 0 < a → 0 < b → 0 < c → ∀ X Y Z,
  exact a b c D X Y Z ↔
    ∃ (P : Fin a → (Fin D → Fin 3)) (Q : Fin b → (Fin D → Fin 3))
        (R : Fin c → (Fin D → Fin 3)),
      (∀ i j, X i j = P i - Q j) ∧ (∀ j h, Y j h = Q j - R h) ∧
      (∀ h i, Z h i = R h - P i) ∧
      Function.Injective (fun t : Fin a × Fin b × Fin c => P t.1 + Q t.2.1 + R t.2.2)) ∧
(∀ a b c D X Y Z, exact a b c D X Y Z → a*b*c ≤ 3^D) ∧
∀ k D : Nat, (∃ X Y Z, exact (3^k) (3^k) (3^k) D X Y Z) ↔ 3*k ≤ D) := by
  exact ⟨PEqualNP.Outside.L_lib_2951.part1, PEqualNP.Outside.L_lib_2951.part2,
    PEqualNP.Outside.L_lib_2951.part3⟩
