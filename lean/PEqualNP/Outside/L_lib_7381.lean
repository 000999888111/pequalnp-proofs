import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7381_aux.Glue

open scoped BigOperators

private def mark {m : ℕ} (c : ZMod m → Fin 3) (i : ZMod m) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

private lemma endpoint_perm :
    ∀ x y : Fin 3, x ≠ y → ∃ e : Equiv.Perm (Fin 3), e x = 0 ∧ e y = 1 := by
  decide +kernel

private lemma normalize {m n : ℕ} (c : Fin n → ZMod m → Fin 3)
    (hc : ∀ k i, c k i ≠ c k (i + 1)) :
    ∃ d : Fin n → ZMod m → Fin 3,
      (∀ k i, d k i ≠ d k (i + 1)) ∧ (∀ k, d k 0 = 0) ∧ (∀ k, d k (-1) = 1) ∧
      (∀ k i, mark (d k) i = mark (c k) i) := by
  have he (k : Fin n) : ∃ e : Equiv.Perm (Fin 3), e (c k 0) = 0 ∧ e (c k (-1)) = 1 :=
    endpoint_perm _ _ (by simpa using (hc k (-1)).symm)
  choose e he0 he1 using he
  refine ⟨fun k i => e k (c k i), fun k i h => hc k i ((e k).injective h), he0, he1, ?_⟩
  intro k i
  simp [mark, (e k).apply_eq_iff_eq]

private def leftIndex {a b : ℕ} (x : ZMod a) : ZMod (a + b) := x.val

private def rightIndex {a b : ℕ} (y : ZMod b) : ZMod (a + b) := (a + y.val : ℕ)

private def glue {a b : ℕ} (c : ZMod a → Fin 3) (d : ZMod b → Fin 3)
    (i : ZMod (a + b)) : Fin 3 :=
  if i.val < a then c i.val else d (i.val - a : ℕ)

private lemma glue_left {a b t : ℕ} (c : ZMod a → Fin 3) (d : ZMod b → Fin 3)
    (ht : t < a) : glue c d t = c t := by
  have hv : (t : ZMod (a + b)).val = t := ZMod.val_natCast_of_lt (by omega)
  simp [glue, hv, ht]

private lemma glue_right {a b t : ℕ} (c : ZMod a → Fin 3) (d : ZMod b → Fin 3)
    (ht : t < b) : glue c d (↑(a + t) : ZMod (a + b)) = d t := by
  have hv : ((a + t : ℕ) : ZMod (a + b)).val = a + t := ZMod.val_natCast_of_lt (by omega)
  rw [glue, hv]
  simp

private lemma glue_leftIndex {a b : ℕ} [NeZero a] (c : ZMod a → Fin 3) (d : ZMod b → Fin 3)
    (x : ZMod a) : glue c d (leftIndex (b := b) x) = c x := by
  rw [leftIndex, glue_left c d (ZMod.val_lt x), ZMod.natCast_zmod_val]

private lemma glue_rightIndex {a b : ℕ} [NeZero b] (c : ZMod a → Fin 3) (d : ZMod b → Fin 3)
    (y : ZMod b) : glue c d (rightIndex (a := a) y) = d y := by
  rw [rightIndex, glue_right c d (ZMod.val_lt y), ZMod.natCast_zmod_val]

private lemma last_cast {m : ℕ} (hm : 0 < m) : ((m - 1 : ℕ) : ZMod m) = -1 := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma covers {a b : ℕ} [NeZero (a + b)] (i : ZMod (a + b)) :
    (∃ x : ZMod a, i = leftIndex (b := b) x) ∨
    (∃ y : ZMod b, i = rightIndex (a := a) y) := by
  by_cases h : i.val < a
  · left
    refine ⟨(i.val : ZMod a), ?_⟩
    rw [leftIndex, ZMod.val_natCast_of_lt h, ZMod.natCast_zmod_val]
  · right
    have hi := ZMod.val_lt i
    have h' : i.val - a < b := by omega
    refine ⟨((i.val - a : ℕ) : ZMod b), ?_⟩
    rw [rightIndex, ZMod.val_natCast_of_lt h', show a + (i.val - a) = i.val by omega,
      ZMod.natCast_zmod_val]

private lemma cast_succ {m t : ℕ} : ((t + 1 : ℕ) : ZMod m) = (t : ZMod m) + 1 := by
  simp

private lemma cast_pred {m t : ℕ} (h : 1 ≤ t) :
    ((t - 1 : ℕ) : ZMod m) = (t : ZMod m) - 1 := by
  rw [Nat.cast_sub h, Nat.cast_one]

private lemma glue_left_succ {a b : ℕ} [NeZero a] (hb : 0 < b)
    (c : ZMod a → Fin 3) (d : ZMod b → Fin 3) (h0 : c 0 = d 0) (x : ZMod a) :
    glue c d (leftIndex (b := b) x + 1) = c (x + 1) := by
  rw [leftIndex, ← cast_succ]
  have hx := ZMod.val_lt x
  by_cases h : x.val + 1 < a
  · rw [glue_left c d h, cast_succ, ZMod.natCast_zmod_val]
  · have hxa : x.val + 1 = a := by omega
    have hz : x + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val x, ← cast_succ, hxa, ZMod.natCast_self]
    rw [hxa, hz, h0]
    simpa only [Nat.add_zero, Nat.cast_zero] using glue_right c d (t := 0) hb

private lemma glue_left_pred {a b : ℕ} [NeZero a] (ha : 0 < a) (hb : 0 < b)
    (c : ZMod a → Fin 3) (d : ZMod b → Fin 3) (h1 : c (-1) = d (-1)) (x : ZMod a) :
    glue c d (leftIndex (b := b) x - 1) = c (x - 1) := by
  have hx := ZMod.val_lt x
  by_cases h : 1 ≤ x.val
  · rw [leftIndex, ← cast_pred h, glue_left c d (show x.val - 1 < a by omega),
      cast_pred h, ZMod.natCast_zmod_val]
  · have hz : x = 0 := (ZMod.val_eq_zero x).mp (by omega)
    have he := glue_right c d (t := b - 1) (show b - 1 < b by omega)
    rw [show a + (b - 1) = a + b - 1 by omega, last_cast (by omega : 0 < a + b),
      last_cast hb] at he
    simpa [hz, leftIndex, h1] using he

private lemma glue_right_succ {a b : ℕ} [NeZero b] (ha : 0 < a)
    (c : ZMod a → Fin 3) (d : ZMod b → Fin 3) (h0 : c 0 = d 0) (y : ZMod b) :
    glue c d (rightIndex (a := a) y + 1) = d (y + 1) := by
  rw [rightIndex, ← cast_succ, Nat.add_assoc]
  have hy := ZMod.val_lt y
  by_cases h : y.val + 1 < b
  · rw [glue_right c d h, cast_succ, ZMod.natCast_zmod_val]
  · have hyb : y.val + 1 = b := by omega
    have hz : y + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val y, ← cast_succ, hyb, ZMod.natCast_self]
    rw [hyb, ZMod.natCast_self, hz, ← h0]
    simpa only [Nat.cast_zero] using glue_left c d (t := 0) ha

private lemma glue_right_pred {a b : ℕ} [NeZero b] (ha : 0 < a)
    (c : ZMod a → Fin 3) (d : ZMod b → Fin 3) (h1 : c (-1) = d (-1)) (y : ZMod b) :
    glue c d (rightIndex (a := a) y - 1) = d (y - 1) := by
  have hy := ZMod.val_lt y
  by_cases h : 1 ≤ y.val
  · rw [rightIndex, ← cast_pred (show 1 ≤ a + y.val by omega),
      show a + y.val - 1 = a + (y.val - 1) by omega,
      glue_right c d (show y.val - 1 < b by omega), cast_pred h, ZMod.natCast_zmod_val]
  · have hz : y = 0 := (ZMod.val_eq_zero y).mp (by omega)
    have he := glue_left c d (t := a - 1) (show a - 1 < a by omega)
    rw [cast_pred (show 1 ≤ a by omega), last_cast ha, h1] at he
    simpa [hz, rightIndex] using he

private lemma sum_left {n q : ℕ} {u : Fin n → ℤ} (h : ∑ k, u k = 0) :
    ∑ p : Fin n × Fin q, u p.1 = 0 := by
  rw [Fintype.sum_prod_type_right (fun p : Fin n × Fin q => u p.1)]
  simp [h]

private lemma sum_right {n q : ℕ} {v : Fin q → ℤ} (h : ∑ k, v k = 0) :
    ∑ p : Fin n × Fin q, v p.2 = 0 := by
  rw [Fintype.sum_prod_type (fun p : Fin n × Fin q => v p.2)]
  simp [h]

private lemma sum_cross {n q : ℕ} (u : Fin n → ℤ) {v : Fin q → ℤ} (h : ∑ k, v k = 0) :
    ∑ p : Fin n × Fin q, u p.1 * v p.2 = 0 := by
  rw [Fintype.sum_prod_type (fun p : Fin n × Fin q => u p.1 * v p.2)]
  simp [← Finset.mul_sum, h]

private lemma concatenate {a b n q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (hq : 0 < q) (c : Fin n → ZMod a → Fin 3) (d : Fin q → ZMod b → Fin 3)
    (hc : ∀ k i, c k i ≠ c k (i + 1)) (hd : ∀ k i, d k i ≠ d k (i + 1))
    (cm : ∀ i, ∑ k, mark (c k) i = 0) (dm : ∀ i, ∑ k, mark (d k) i = 0)
    (cc : ∀ i j, i ≠ j → ∑ k, mark (c k) i * mark (c k) j = 0)
    (dc : ∀ i j, i ≠ j → ∑ k, mark (d k) i * mark (d k) j = 0) :
    ∃ (r : ℕ) (g : Fin r → ZMod (a + b) → Fin 3),
      0 < r ∧ (∀ k i, g k i ≠ g k (i + 1)) ∧ (∀ i, ∑ k, mark (g k) i = 0) ∧
      (∀ i j, i ≠ j → ∑ k, mark (g k) i * mark (g k) j = 0) := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  let : NeZero (a + b) := ⟨by omega⟩
  obtain ⟨c', hc', c0, c1, cmark⟩ := normalize c hc
  obtain ⟨d', hd', d0, d1, dmark⟩ := normalize d hd
  let f (p : Fin n × Fin q) := glue (c' p.1) (d' p.2)
  let e : Fin (n * q) ≃ Fin n × Fin q := finProdFinEquiv.symm
  
  have h0 (p : Fin n × Fin q) : c' p.1 0 = d' p.2 0 := (c0 p.1).trans (d0 p.2).symm
  have h1 (p : Fin n × Fin q) : c' p.1 (-1) = d' p.2 (-1) := (c1 p.1).trans (d1 p.2).symm
  have ls (p : Fin n × Fin q) (x : ZMod a) :
      f p (leftIndex (b := b) x + 1) = c' p.1 (x + 1) :=
    glue_left_succ hb _ _ (h0 p) x
  have rs (p : Fin n × Fin q) (y : ZMod b) :
      f p (rightIndex (a := a) y + 1) = d' p.2 (y + 1) :=
    glue_right_succ ha _ _ (h0 p) y
  have lm (p : Fin n × Fin q) (x : ZMod a) :
      mark (f p) (leftIndex (b := b) x) = mark (c p.1) x := by
    have hp : f p (leftIndex (b := b) x - 1) = c' p.1 (x - 1) :=
      glue_left_pred ha hb _ _ (h1 p) x
    rw [← cmark p.1 x, mark, hp, ls, mark]
  have rm (p : Fin n × Fin q) (y : ZMod b) :
      mark (f p) (rightIndex (a := a) y) = mark (d p.2) y := by
    have hp : f p (rightIndex (a := a) y - 1) = d' p.2 (y - 1) :=
      glue_right_pred ha _ _ (h1 p) y
    rw [← dmark p.2 y, mark, hp, rs, mark]
  refine ⟨n * q, fun k => f (e k), Nat.mul_pos hn hq, ?_, ?_, ?_⟩
  · intro k i
    rcases covers i with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change f (e k) (leftIndex x) ≠ f (e k) (leftIndex x + 1)
      have h : f (e k) (leftIndex x) = c' (e k).1 x := glue_leftIndex _ _ x
      rw [h, ls]
      exact hc' (e k).1 x
    · change f (e k) (rightIndex y) ≠ f (e k) (rightIndex y + 1)
      have h : f (e k) (rightIndex y) = d' (e k).2 y := glue_rightIndex _ _ y
      rw [h, rs]
      exact hd' (e k).2 y
  · intro i
    change (∑ k, mark (f (e k)) i) = 0
    rw [Equiv.sum_comp e (fun p => mark (f p) i)]
    rcases covers i with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp_rw [lm]
      exact sum_left (cm x)
    · simp_rw [rm]
      exact sum_right (dm y)
  · intro i j hij
    change (∑ k, mark (f (e k)) i * mark (f (e k)) j) = 0
    rw [Equiv.sum_comp e (fun p => mark (f p) i * mark (f p) j)]
    rcases covers i with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases covers j with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · simp_rw [lm]
      exact sum_left (cc x x' (fun h => hij (congrArg leftIndex h)))
    · simp_rw [lm, rm]
      exact sum_cross (fun k => mark (c k) x) (dm y')
    · simp_rw [lm, rm, mul_comm]
      exact sum_cross (fun k => mark (c k) x') (dm y)
    · simp_rw [rm]
      exact sum_right (dc y y' (fun h => hij (congrArg rightIndex h)))

theorem concatenateBalanced :
  let balanced := fun (m : ℕ) =>
    ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
      0 < n ∧
      (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
      (∀ i : ZMod m,
        (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
      (∀ i j : ZMod m, i ≠ j →
        (Finset.univ : Finset (Fin n)).sum (fun k =>
          (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
          (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
  ∀ (a b : ℕ), 3 ≤ a → 3 ≤ b → balanced a → balanced b → balanced (a + b) := by
  dsimp only
  intro a b ha hb
  rintro ⟨n, c, hn, hc, cm, cc⟩ ⟨q, d, hq, hd, dm, dc⟩
  exact concatenate (by omega) (by omega) hn hq c d hc hd cm dm cc dc

end PEqualNP.Outside.L_lib_7381_aux.Glue

namespace PEqualNP.Outside.L_lib_7381_aux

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
  have : Nonempty T := ⟨(⟨k, ⟨0,hk⟩⟩,0)⟩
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

def seed8 (k : Fin 6) (j : ZMod 8) : Fin 3 :=
  (([[0, 1, 0, 2, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 0, 2, 1],
    [0, 1, 2, 1, 2, 0, 2, 1],
    [0, 1, 2, 1, 2, 1, 2, 1],
    [0, 1, 0, 1, 2, 1, 2, 1],
    [0, 1, 2, 1, 0, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies8 (k : Fin 6) : ℕ := ([4, 5, 2, 3, 1, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced8 : Balanced 8 := by
  apply weightedRotations seed8 copies8
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

def seed9 (k : Fin 5) (j : ZMod 9) : Fin 3 :=
  (([[0, 1, 2, 0, 2, 1, 0, 2, 1],
    [0, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 1, 0, 2, 0, 2, 1],
    [0, 1, 0, 2, 0, 2, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies9 (k : Fin 5) : ℕ := ([3, 6, 3, 3, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced9 : Balanced 9 := by
  apply weightedRotations seed9 copies9
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

def seed10 (k : Fin 4) (j : ZMod 10) : Fin 3 :=
  (([[0, 1, 2, 0, 1, 0, 1, 0, 2, 1],
    [0, 1, 2, 0, 2, 0, 2, 0, 2, 1],
    [0, 1, 2, 0, 2, 1, 2, 0, 2, 1],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies10 (k : Fin 4) : ℕ := ([5, 5, 5, 1] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced10 : Balanced 10 := by
  apply weightedRotations seed10 copies10
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

def seed11 (k : Fin 5) (j : ZMod 11) : Fin 3 :=
  (([[0, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1],
    [0, 1, 2, 1, 0, 1, 2, 1, 0, 2, 1],
    [0, 1, 2, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 1],
    [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1]] : List (List (Fin 3))).getD k.val []).getD j.val 0

def copies11 (k : Fin 5) : ℕ := ([3, 1, 1, 1, 2] : List ℕ).getD k.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced11 : Balanced 11 := by
  apply weightedRotations seed11 copies11
  · exact ⟨0, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem base {k : ℕ} (hk : k < 8) : Balanced (k + 8) := by
  interval_cases k
  · exact balanced8
  · exact balanced9
  · exact balanced10
  · exact balanced11
  · exact balanced12
  · exact balanced13
  · exact balanced14
  · exact balanced15

private theorem universal (m : ℕ) : Balanced (m + 8) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · exact base h
    · have hp : Balanced (8 + (m - 8 + 8)) :=
        Glue.concatenateBalanced 8 (m - 8 + 8) (by omega) (by omega)
          balanced8 (ih (m - 8) (by omega))
      rwa [show 8 + (m - 8 + 8) = m + 8 by omega] at hp

end PEqualNP.Outside.L_lib_7381_aux

theorem PEqualNP.Outside.L_lib_7381 :
  let balanced := fun (m : ℕ) =>
    ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
      0 < n ∧
      (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
      (∀ i : ZMod m,
        (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
      (∀ i j : ZMod m, i ≠ j →
        (Finset.univ : Finset (Fin n)).sum (fun k =>
          (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
          (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
  ∀ m : ℕ, balanced (m + 8) := by
  exact PEqualNP.Outside.L_lib_7381_aux.universal
