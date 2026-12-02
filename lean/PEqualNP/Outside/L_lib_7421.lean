import PEqualNP.Defs

open scoped BigOperators
namespace PEqualNP.Outside.L_lib_7421_aux

def step (b : Bool) : ZMod 3 := if b then 1 else 2

def weight {ι : Type*} [DecidableEq ι] (B : Finset ι) (i : ι) (b : Bool) : ℤ :=
  if i ∈ B ∧ b = false then -1 else 1

theorem pow_mod_three {R : Type*} [Monoid R] (z : R) (hz : z ^ 3 = 1) (k : ℕ) :
    z ^ (k % 3) = z ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 3]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

theorem pow_val_add {R : Type*} [Monoid R] (z : R) (hz : z ^ 3 = 1) (a b : ZMod 3) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, pow_mod_three z hz, pow_add]

theorem pow_val_sum {ι R : Type*} [CommMonoid R] (z : R) (hz : z ^ 3 = 1)
    (s : Finset ι) (f : ι → ZMod 3) :
    z ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, z ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_val_add z hz, ih]

theorem split_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι)
    (z : ℂ) (hz : z ^ 3 = 1) :
    (∑ f : ι → Bool, (∏ i, (weight B i (f i) : ℂ)) * z ^ (∑ i, step (f i)).val)
      = (z - z ^ 2) ^ B.card * (z + z ^ 2) ^ (Fintype.card ι - B.card) := by
  let g (i : ι) := if i ∈ B then z - z ^ 2 else z + z ^ 2
  calc
    _ = ∑ f : ι → Bool, ∏ i, (weight B i (f i) : ℂ) * z ^ (step (f i)).val := by
      apply Finset.sum_congr rfl
      intro f _
      rw [pow_val_sum z hz, Finset.prod_mul_distrib]
    _ = ∏ i, g i := by
      rw [show (Finset.univ : Finset (ι → Bool)) = Fintype.piFinset
        (fun _ : ι => (Finset.univ : Finset Bool)) by ext f; simp]
      rw [← Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
        (fun i b => (weight B i b : ℂ) * z ^ (step b).val)]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      have h1 : (1 : ZMod 3).val = 1 := rfl
      have h2 : (2 : ZMod 3).val = 2 := rfl
      by_cases hi : i ∈ B <;> simp [g, weight, step, hi, sub_eq_add_neg, h1, h2]
    _ = _ := by
      rw [← Finset.prod_sdiff (f := g) (Finset.subset_univ B)]
      have hB : ∏ i ∈ B, g i = (z - z ^ 2) ^ B.card := by
        calc
          _ = ∏ _i ∈ B, (z - z ^ 2) := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [g, hi]
          _ = _ := Finset.prod_const _
      have hC : ∏ i ∈ Finset.univ \ B, g i =
          (z + z ^ 2) ^ (Fintype.card ι - B.card) := by
        calc
          _ = ∏ _i ∈ Finset.univ \ B, (z + z ^ 2) := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [g, (Finset.mem_sdiff.mp hi).2]
          _ = _ := by rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ B),
              Finset.card_univ]
      rw [hB, hC, mul_comm]


theorem rootExists : ∃ z : ℂ, 1 + z + z ^ 2 = 0 := by
  refine ⟨⟨-(1 / 2), Real.sqrt 3 / 2⟩, ?_⟩
  apply Complex.ext
  · simp [pow_two, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two, Complex.mul_im]
    ring

theorem finiteFilter (z : ℂ) (h : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) (a : ZMod 3) :
    (if a = 0 then (3 : ℂ) else 0) = 1 + z ^ a.val + (z ^ 2) ^ a.val := by
  have ha := ZMod.val_lt a
  interval_cases he : a.val
  · have eqzero : a = 0 := ZMod.val_injective 3 (he.trans (show (0 : ZMod 3).val = 0 by rfl).symm)
    norm_num [eqzero]
  · have hnz : a ≠ 0 := by
      intro eqzero
      simp [eqzero] at he
    simp [hnz, h]
  · have hnz : a ≠ 0 := by
      intro eqzero
      simp [eqzero] at he
    have h4 : (z ^ 2) ^ 2 = z := by
      calc
        _ = z ^ 3 * z := by ring
        _ = _ := by simp [h3]
    rw [ite_eq_right hnz, h4]
    linear_combination -h

theorem weightedZero {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Finset ι) (r : ℕ)
    (hB : B.card = 2 * r) :
    (3 : ℤ) * (∑ f : ι → Bool, if (∑ i, step (f i)) = 0 then ∏ i, weight B i (f i) else 0)
      = (if r = 0 then (2 : ℤ) ^ Fintype.card ι else 0) +
        (-1 : ℤ) ^ (Fintype.card ι + r) * 2 * (3 : ℤ) ^ r := by
  obtain ⟨z, hz⟩ := rootExists
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have ht3 : (z^2)^3 = 1 := by
    calc
      _ = (z^3)^2 := by ring
      _ = 1 := by simp [h3]
  have h4 : (z ^ 2) ^ 2 = z := by
    calc
      _ = z ^ 3 * z := by ring
      _ = _ := by simp [h3]
  have hs : (z - z ^ 2) ^ 2 = -3 := by
    calc
      _ = z ^ 2 - 2 * z ^ 3 + (z ^ 2) ^ 2 := by ring
      _ = -3 := by rw [h3, h4]; linear_combination hz
  have hts : (z ^ 2 - (z ^ 2) ^ 2) ^ 2 = -3 := by
    rw [h4]
    calc
      _ = (z - z ^ 2) ^ 2 := by ring
      _ = _ := hs
  have hzsum : z + z^2 = -1 := by linear_combination hz
  have htsum : z^2 + (z^2)^2 = -1 := by rw [h4]; linear_combination hz
  have hEven (w : ℂ) (hw : w ^ 2 = -3) : w ^ B.card = (-3 : ℂ)^r := by
    rw [hB, pow_mul, hw]
  have hnegPow : (-1 : ℂ) ^ (Fintype.card ι - B.card) = (-1 : ℂ) ^ Fintype.card ι := by
    have hsign : (-1 : ℂ) ^ B.card = 1 := by
      rw [hB, pow_mul]
      norm_num
    calc
      _ = (-1 : ℂ) ^ (Fintype.card ι - B.card) * (-1 : ℂ) ^ B.card := by rw [hsign, mul_one]
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ B)]
  have hc := split_prod B z h3
  have hc2 := split_prod B (z ^ 2) ht3
  have hfirst : (1 - (1 : ℂ) ^ 2) ^ B.card * (1 + (1 : ℂ) ^ 2) ^
      (Fintype.card ι - B.card) = if r = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
    by_cases hr : r = 0
    · simp [hr, hB]
      norm_num
    · have hpos : B.card ≠ 0 := by omega
      simp [hr, hpos, zero_pow]
  have finEq : ((3 : ℤ) * (∑ f : ι → Bool, if (∑ i, step (f i)) = 0
        then ∏ i, weight B i (f i) else 0) : ℂ) =
      ((if r = 0 then (2 : ℤ) ^ Fintype.card ι else 0) +
        (-1 : ℤ) ^ (Fintype.card ι + r) * 2 * (3 : ℤ) ^ r : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    calc
      _ = ∑ f : ι → Bool, (∏ i, (weight B i (f i) : ℂ)) *
          (1 + z ^ (∑ i, step (f i)).val + (z ^ 2) ^ (∑ i, step (f i)).val) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [← finiteFilter z hz h3]
        by_cases hf : (∑ i, step (f i)) = 0 <;> simp [hf, mul_comm]
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        simp only [mul_one]
        have h1' : (∑ f : ι → Bool, ∏ i, (weight B i (f i) : ℂ)) =
            if r = 0 then 2 ^ Fintype.card ι else 0 := by
          simpa using (split_prod B (1:ℂ) (by simp)).trans hfirst
        rw [h1', hc, hc2, hzsum, htsum, hnegPow, hEven _ hs, hEven _ hts]
        rw [pow_add, show (-3 : ℂ) = (-1) * 3 by norm_num, mul_pow]
        ring
  exact_mod_cast finEq

def colorVal : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).toEquiv

abbrev proper {n : ℕ} (c : ZMod n → Fin 3) : Prop :=
  ∀ i, c i ≠ c (i+1)

abbrev closed {n : ℕ} [NeZero n] (s : ZMod n → Bool) : Prop :=
  ∑ i, step (s i) = 0

def fits {n : ℕ} (s : ZMod n → Bool) (c : ZMod n → Fin 3) : Prop :=
  ∀ i, step (s i) = colorVal (c (i+1)) - colorVal (c i)

theorem step_ne_zero (a : Bool) : step a ≠ 0 := by
  cases a <;> decide

theorem step_injective : Function.Injective step := by
  intro a b
  cases a <;> cases b <;> decide

theorem step_choice : ∀ a : ZMod 3, a ≠ 0 → step (decide (a = 1)) = a := by
  decide +kernel

theorem fitted_is_proper {n : ℕ} {s : ZMod n → Bool} {c : ZMod n → Fin 3}
    (h : fits s c) : proper c := by
  intro i e
  have he := h i
  rw [← e, sub_self] at he
  exact step_ne_zero _ he

def wordOf {n : ℕ} (c : ZMod n → Fin 3) (i : ZMod n) : Bool :=
  decide (colorVal (c (i+1)) - colorVal (c i) = 1)

theorem wordFits {n : ℕ} {c : ZMod n → Fin 3} (h : proper c) :
    fits (wordOf c) c := by
  intro i
  apply step_choice
  exact sub_ne_zero.mpr (fun z => h i (colorVal.injective z).symm)

theorem fitted_is_closed {n : ℕ} [NeZero n] {s : ZMod n → Bool} {c : ZMod n → Fin 3}
    (h : fits s c) : closed s := by
  have hh (i : ZMod n) := h i
  have shift : (∑ i : ZMod n, colorVal (c (i+1))) = (∑ i : ZMod n, colorVal (c i)) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun i => colorVal (c i))
  simp only [closed, hh, Finset.sum_sub_distrib, shift, sub_self]

def castIndex (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun v := ⟨v.val, ZMod.val_lt v⟩
  left_inv i := Fin.ext ((ZMod.val_natCast n i.val).trans (Nat.mod_eq_of_lt i.isLt))
  right_inv a := ZMod.natCast_zmod_val a

def walk {n : ℕ} (s : ZMod n → Bool) (k : ℕ) : ZMod 3 :=
  ∑ j ∈ Finset.range k, step (s (j : ZMod n))

theorem walk_closed {n : ℕ} [NeZero n] {s : ZMod n → Bool} (h : closed s) :
    walk s n = 0 := by
  unfold walk
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (castIndex n) (fun i => step (s i))).trans h

def colorOf {n : ℕ} (a : ZMod 3) (s : ZMod n → Bool) (i : ZMod n) : Fin 3 :=
  colorVal.symm (a + walk s i.val)

theorem colorOf_zero {n : ℕ} (a : ZMod 3) (s : ZMod n → Bool) :
    colorVal (colorOf a s 0) = a := by
  simp [colorOf, walk]

theorem colorOf_fits {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (a : ZMod 3) {s : ZMod n → Bool} (hs : closed s) :
    fits s (colorOf a s) := by
  intro i
  have : Fact (1 < n) := ⟨by omega⟩
  have hv : (i+1).val = (i.val+1)%n := by rw [ZMod.val_add, ZMod.val_one]
  have hw : walk s (i.val+1) = walk s i.val + step (s i) := by
    simp only [walk, Finset.sum_range_succ, ZMod.natCast_zmod_val]
  have hstep : walk s ((i+1).val) = walk s i.val + step (s i) := by
    rw [hv]
    by_cases h : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt h]
    · have he : i.val+1 = n := by have := ZMod.val_lt i; omega
      rw [he, Nat.mod_self]
      have hzero : walk s (i.val+1) = 0 := by rw [he]; exact walk_closed hs
      simpa [walk] using (hw.symm.trans hzero).symm
  simp only [colorOf, Equiv.apply_symm_apply, hstep]
  abel

theorem fitted_unique {n : ℕ} [NeZero n] {s : ZMod n → Bool} {c d : ZMod n → Fin 3}
    (hc : fits s c) (hd : fits s d) (he : colorVal (c 0) = colorVal (d 0)) :
    c = d := by
  have castEq : ∀ i : ℕ, colorVal (c (i : ZMod n)) = colorVal (d (i : ZMod n)) := by
    intro i
    induction i with
    | zero => simpa using he
    | succ i ih =>
      rw [Nat.cast_succ, sub_eq_iff_eq_add.mp (hc (i : ZMod n)).symm,
        sub_eq_iff_eq_add.mp (hd (i : ZMod n)).symm, ih]
  funext i
  exact colorVal.injective (by simpa only [ZMod.natCast_zmod_val] using castEq i.val)

def colorEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    {c : ZMod n → Fin 3 // proper c} ≃ ZMod 3 × {s : ZMod n → Bool // closed s} where
  toFun c := (colorVal (c.val 0), ⟨wordOf c.val, fitted_is_closed (wordFits c.property)⟩)
  invFun p := ⟨colorOf p.1 p.2.val, fitted_is_proper (colorOf_fits hn p.1 p.2.property)⟩
  left_inv c := by
    apply Subtype.ext
    exact fitted_unique (colorOf_fits hn _ (fitted_is_closed (wordFits c.property)))
      (wordFits c.property) (colorOf_zero _ _)
  right_inv p := by
    apply Prod.ext
    · exact colorOf_zero _ _
    · apply Subtype.ext
      funext i
      apply step_injective
      exact ((wordFits (fitted_is_proper (colorOf_fits hn p.1 p.2.property))) i).trans
        ((colorOf_fits hn p.1 p.2.property) i).symm


def spin (b : Bool) : ℤ := if b then 1 else -1

def corner {n : ℕ} (c : ZMod n → Fin 3) (i : ZMod n) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

theorem corner_step (a b : Bool) :
    (if step a + step b = 0 then (1 : ℤ) else -1) = (-1) * (spin a * spin b) := by
  cases a <;> cases b <;> decide

theorem fitted_corner {n : ℕ} {s : ZMod n → Bool} {c : ZMod n → Fin 3}
    (h : fits s c) (i : ZMod n) :
    corner c i = (-1) * (spin (s (i-1)) * spin (s i)) := by
  have hp := h (i-1)
  rw [sub_add_cancel] at hp
  rw [← corner_step, hp, h i]
  have hs : colorVal (c i) - colorVal (c (i-1)) + (colorVal (c (i+1)) - colorVal (c i)) =
      colorVal (c (i+1)) - colorVal (c (i-1)) := by abel
  rw [hs]
  have e : colorVal (c (i+1)) - colorVal (c (i-1)) = 0 ↔ c (i-1) = c (i+1) := by
    rw [sub_eq_zero, colorVal.injective.eq_iff]
    exact eq_comm
  simp only [corner, e]

def boundary {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun i => (i ∈ S) ≠ (i+1 ∈ S))

def leave {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun i => i ∈ S ∧ i+1 ∉ S)

def prevSet {n : ℕ} (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.map (Equiv.addRight (-1 : ZMod n)).toEmbedding

theorem mem_prevSet {n : ℕ} {S : Finset (ZMod n)} {i : ZMod n} :
    i ∈ prevSet S ↔ i+1 ∈ S := by
  constructor
  · intro hi
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hi
    change j + -1 = i at e
    have eq : j = i+1 := by rw [← e]; abel
    exact eq ▸ hj
  · intro hi
    refine Finset.mem_map.mpr ⟨i+1,hi,?_⟩
    change (i+1) + -1 = i
    abel

theorem boundary_card {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    (boundary S).card = 2 * (leave S).card := by
  have hL : leave S = S \ prevSet S := by
    ext i
    simp [leave, mem_prevSet]
  have hB : boundary S = (S \ prevSet S) ∪ (prevSet S \ S) := by
    ext i
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, mem_prevSet]
    tauto
  have hDisj : Disjoint (S \ prevSet S) (prevSet S \ S) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hShift : (prevSet S).card = S.card := Finset.card_map _
  have x := Finset.card_inter_add_card_sdiff S (prevSet S)
  have y := Finset.card_inter_add_card_sdiff (prevSet S) S
  rw [Finset.inter_comm (prevSet S) S, hShift] at y
  rw [hB, Finset.card_union_of_disjoint hDisj, hL]
  omega

theorem extend_product {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ S, f i) = ∏ i : ι, if i ∈ S then f i else 1 := by
  have he : (Finset.univ : Finset ι).filter (· ∈ S) = S := by ext i; simp
  rw [← he, Finset.prod_filter]
  exact Finset.prod_congr rfl (fun i _ => by rw [he])

theorem spin_product {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (s : ZMod n → Bool) :
    (∏ i ∈ S, spin (s (i-1))) * (∏ i ∈ S, spin (s i)) =
      ∏ i : ZMod n, weight (boundary S) i (s i) := by
  have hShift : (∏ i : ZMod n, if i+1 ∈ S then spin (s i) else 1) =
      ∏ i : ZMod n, if i ∈ S then spin (s (i-1)) else 1 := by
    have translate (i : ZMod n) : (Equiv.addRight (1 : ZMod n)) i = i+1 := rfl
    simpa only [translate, add_sub_cancel_right] using
      Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) (fun i => if i ∈ S then spin (s (i-1)) else 1)
  rw [extend_product S (fun i => spin (s (i-1))), ← hShift, extend_product S (fun i => spin (s i)),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases a : i ∈ S <;> by_cases b : i+1 ∈ S <;>
    cases h : s i <;> simp [spin, weight, boundary, a, b]

theorem corner_product {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    {s : ZMod n → Bool} {c : ZMod n → Fin 3} (h : fits s c) :
    (∏ i ∈ S, corner c i) = ((-1 : ℤ)^S.card) * (∏ i : ZMod n, weight (boundary S) i (s i)) := by
  simp only [fitted_corner h, Finset.prod_mul_distrib, Finset.prod_const]
  rw [spin_product]

theorem cycle_sum {n : ℕ} [NeZero n] (hn : 3 ≤ n) (S : Finset (ZMod n)) :
    ((Finset.univ : Finset (ZMod n → Fin 3)).filter proper).sum (fun c => ∏ i ∈ S, corner c i) =
      (3 : ℤ) * (-1)^S.card *
        (∑ s : ZMod n → Bool, if closed s then ∏ i : ZMod n, weight (boundary S) i (s i) else 0) := by
  classical
  let colorType : Fintype {c : ZMod n → Fin 3 // proper c} := Fintype.ofFinite _
  let wordType : Fintype {s : ZMod n → Bool // closed s} := Fintype.ofFinite _
  let f (z : ZMod 3 × {s : ZMod n → Bool // closed s}) : ℤ :=
    ((-1 : ℤ)^S.card) * (∏ i : ZMod n, weight (boundary S) i (z.2.val i))
  have hc := Finset.sum_subtype (p := proper) (F := colorType)
    ((Finset.univ : Finset (ZMod n → Fin 3)).filter proper)
    (fun c => by simp) (fun c => ∏ i ∈ S, corner c i)
  have hs := Finset.sum_subtype (p := closed) (F := wordType)
    ((Finset.univ : Finset (ZMod n → Bool)).filter closed)
    (fun s => by simp) (fun s => ∏ i : ZMod n, weight (boundary S) i (s i))
  rw [← Finset.sum_filter, hc, hs]
  calc
    _ = ∑ c : {c : ZMod n → Fin 3 // proper c}, f (colorEquiv hn c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact corner_product S (wordFits c.property)
    _ = ∑ z, f z := Equiv.sum_comp (colorEquiv hn) f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
      ring

end PEqualNP.Outside.L_lib_7421_aux

open PEqualNP.Outside.L_lib_7421_aux in
theorem PEqualNP.Outside.L_lib_7421 :
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ S : Finset (ZMod n),
    let r : ℕ := ((Finset.univ : Finset (ZMod n)).filter (fun i => i ∈ S ∧ i + 1 ∉ S)).card
    ((Finset.univ : Finset (ZMod n → Fin 3)).filter
        (fun c => ∀ i : ZMod n, c i ≠ c (i + 1))).sum
      (fun c => S.prod (fun i => if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)) =
    (if r = 0 then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ n else 0) +
      (-1 : ℤ) ^ (S.card + n + r) * 2 * (3 : ℤ) ^ r := by
  intro n inst hn S
  dsimp only
  change ((Finset.univ : Finset (ZMod n → Fin 3)).filter proper).sum
      (fun c => ∏ i ∈ S, corner c i) =
    (if (leave S).card = 0 then (-1 : ℤ)^S.card * (2 : ℤ)^n else 0) +
      (-1 : ℤ)^(S.card+n+(leave S).card)*2*(3 : ℤ)^(leave S).card
  rw [cycle_sum hn S]
  have hw := weightedZero (boundary S) (leave S).card (boundary_card S)
  rw [ZMod.card] at hw
  rw [mul_comm (3 : ℤ), mul_assoc, hw, mul_add]
  by_cases hr : (leave S).card = 0 <;> simp [hr, pow_add] <;> ring
