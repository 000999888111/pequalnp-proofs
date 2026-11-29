import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1854_aux

open Classical

def price (b : Nat) : Nat :=
  if b = 0 then 1 else if b % 2 = 1 then 2 ^ (b - 1) else 3 * 2 ^ (b - 2)

lemma price_pos (b : Nat) : 1 ≤ price b := by
  unfold price
  split_ifs
  · omega
  · exact Nat.one_le_pow _ _ (by omega)
  · have h : 1 ≤ 2 ^ (b - 2) := Nat.one_le_pow _ _ (by omega)
    omega

lemma price_add_two {b : Nat} (hb : 1 ≤ b) : price (b + 2) = 4 * price b := by
  unfold price
  have h1 : b + 2 ≠ 0 := by omega
  have h2 : b ≠ 0 := by omega
  have hm : (b + 2) % 2 = b % 2 := by omega
  simp only [h1, h2, hm, ↓reduceIte]
  split_ifs with hp
  · have : b + 2 - 1 = (b - 1) + 2 := by omega
    rw [this, pow_add]
    ring
  · have : b + 2 - 2 = (b - 2) + 2 := by omega
    rw [this, pow_add]
    ring

lemma pow3_le_sixteen_price_sq : ∀ b : Nat, 3 ^ (b + 1) ≤ 16 * (price b) ^ 2
  | 0 => by simp [price]
  | 1 => by simp [price]
  | b + 2 => by
    have ih := pow3_le_sixteen_price_sq b
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [price]
    · rw [price_add_two hb]
      calc 3 ^ (b + 2 + 1) = 9 * 3 ^ (b + 1) := by ring
        _ ≤ 9 * (16 * (price b) ^ 2) := Nat.mul_le_mul_left 9 ih
        _ ≤ 16 * (4 * price b) ^ 2 := by nlinarith

lemma arith_bound {m r : Nat} (hr : 0 < r) (hpm : price (r - 1) ≤ m) :
    6 * m * 3 ^ r ≤ 96 * m ^ 3 := by
  have h1 : 3 ^ r ≤ 16 * (price (r - 1)) ^ 2 := by
    have h := pow3_le_sixteen_price_sq (r - 1)
    rwa [Nat.sub_add_cancel hr] at h
  have h2 : (price (r - 1)) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hpm 2
  have h3 : 3 ^ r ≤ 16 * m ^ 2 := h1.trans (Nat.mul_le_mul_left 16 h2)
  calc 6 * m * 3 ^ r ≤ 6 * m * (16 * m ^ 2) := Nat.mul_le_mul_left _ h3
    _ = 96 * m ^ 3 := by ring

abbrev Mat (t m : Nat) := Fin t → Fin m → Fin 3

def col {t m : Nat} (A : Mat t m) (j : Fin m) : Fin t → Fin 3 :=
  fun i => A i j

def dblHist {t m : Nat} (A : Mat t m) (w : Fin t → Fin 3) : Nat :=
  (Finset.univ.filter (fun j : Fin m => col A j = w)).card +
  (Finset.univ.filter (fun j : Fin m => col A j = -w)).card

lemma dblHist_neg {t m : Nat} (A : Mat t m) (w : Fin t → Fin 3) :
    dblHist A (-w) = dblHist A w := by
  unfold dblHist
  rw [neg_neg, add_comm]

lemma sum_filter_eq_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    ∑ b : β, (Finset.univ.filter (fun a : α => f a = b)).card = Fintype.card α := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

lemma dblHist_sum {t m : Nat} (A : Mat t m) :
    ∑ w : Fin t → Fin 3, dblHist A w = 2 * m := by
  unfold dblHist
  rw [Finset.sum_add_distrib, sum_filter_eq_card (col A)]
  have h : ∀ w : Fin t → Fin 3,
      (Finset.univ.filter (fun j : Fin m => col A j = -w)).card =
      (Finset.univ.filter (fun j : Fin m => -col A j = w)).card := by
    intro w
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, neg_eq_iff_eq_neg, eq_comm]
  simp_rw [h, sum_filter_eq_card (fun j => -col A j), Fintype.card_fin]
  omega

noncomputable def canon {t : Nat} (w : Fin t → Fin 3) : Fin t → Fin 3 :=
  let e := Fintype.equivFin (Fin t → Fin 3)
  if (e w).val ≤ (e (-w)).val then w else -w

lemma canon_mem {t : Nat} (w : Fin t → Fin 3) : canon w = w ∨ canon w = -w := by
  unfold canon
  dsimp only
  split_ifs <;> simp

lemma canon_neg {t : Nat} (w : Fin t → Fin 3) : canon (-w) = canon w := by
  unfold canon
  dsimp only
  rw [neg_neg]
  split_ifs with h1 h2 h2
  · have he : Fintype.equivFin (Fin t → Fin 3) (-w) = Fintype.equivFin (Fin t → Fin 3) w :=
      Fin.ext (le_antisymm h1 h2)
    exact (Fintype.equivFin (Fin t → Fin 3)).injective he
  · rfl
  · rfl
  · omega

lemma canon_idem {t : Nat} (w : Fin t → Fin 3) : canon (canon w) = canon w := by
  rcases canon_mem w with h | h
  · rw [h]; exact h
  · calc canon (canon w) = canon (-w) := by rw [h]
      _ = canon w := canon_neg w

lemma canon_fiber_eq {t m : Nat} (A B : Mat t m) (h : dblHist A = dblHist B)
    (u : Fin t → Fin 3) :
    (Finset.univ.filter (fun j : Fin m => canon (col A j) = u)).card =
    (Finset.univ.filter (fun j : Fin m => canon (col B j) = u)).card := by
  by_cases hu : canon u = u
  · by_cases hneg : u = -u
    · have hiff : ∀ (M : Mat t m) (j : Fin m), canon (col M j) = u ↔ col M j = u := by
        intro M j
        constructor
        · intro hc
          rcases canon_mem (col M j) with h1 | h1
          · exact h1.symm.trans hc
          · have h2 : -col M j = u := h1.symm.trans hc
            rw [← neg_neg (col M j), h2, ← hneg]
        · intro hc
          rw [hc, hu]
      have hA : (Finset.univ.filter (fun j : Fin m => canon (col A j) = u)).card =
          (Finset.univ.filter (fun j : Fin m => col A j = u)).card := by
        congr 1; ext j; simp [hiff A j]
      have hB : (Finset.univ.filter (fun j : Fin m => canon (col B j) = u)).card =
          (Finset.univ.filter (fun j : Fin m => col B j = u)).card := by
        congr 1; ext j; simp [hiff B j]
      have hdA : dblHist A u = 2 * (Finset.univ.filter (fun j : Fin m => col A j = u)).card := by
        unfold dblHist; rw [← hneg]; omega
      have hdB : dblHist B u = 2 * (Finset.univ.filter (fun j : Fin m => col B j = u)).card := by
        unfold dblHist; rw [← hneg]; omega
      have hAB := congrFun h u
      omega
    · have hiff : ∀ (M : Mat t m) (j : Fin m),
          canon (col M j) = u ↔ col M j = u ∨ col M j = -u := by
        intro M j
        constructor
        · intro hc
          rcases canon_mem (col M j) with h1 | h1
          · exact Or.inl (h1.symm.trans hc)
          · exact Or.inr (neg_eq_iff_eq_neg.mp (h1.symm.trans hc))
        · rintro (hc | hc)
          · rw [hc, hu]
          · rw [hc, canon_neg, hu]
      have hcard : ∀ M : Mat t m,
          (Finset.univ.filter (fun j : Fin m => canon (col M j) = u)).card = dblHist M u := by
        intro M
        have hf : Finset.univ.filter (fun j : Fin m => canon (col M j) = u) =
            Finset.univ.filter (fun j : Fin m => col M j = u) ∪
            Finset.univ.filter (fun j : Fin m => col M j = -u) := by
          ext j; simp [hiff M j]
        rw [hf, Finset.card_union_of_disjoint]
        · rfl
        · rw [Finset.disjoint_filter]
          intro j _ h1 h2
          exact hneg (h1.symm.trans h2)
      rw [hcard A, hcard B, congrFun h u]
  · have hzero : ∀ M : Mat t m,
        (Finset.univ.filter (fun j : Fin m => canon (col M j) = u)).card = 0 := by
      intro M
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hc
      apply hu
      rw [← hc, canon_idem]
    rw [hzero A, hzero B]

lemma eq_of_dblHist_eq {t m : Nat} {A B : Mat t m} (h : dblHist B = dblHist A) :
    ∃ (π : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
      ∀ i j, B i j = if keep j then A i (π j) else -A i (π j) := by
  let f : Fin m → (Fin t → Fin 3) := fun j => canon (col A j)
  let g : Fin m → (Fin t → Fin 3) := fun j => canon (col B j)
  have hfib : ∀ u, Fintype.card {j : Fin m // g j = u} = Fintype.card {j : Fin m // f j = u} := by
    intro u
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact canon_fiber_eq B A h u
  let he : ∀ u, {j : Fin m // g j = u} ≃ {j : Fin m // f j = u} :=
    fun u => Classical.choice (Fintype.card_eq.mp (hfib u))
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight he).trans (Equiv.sigmaFiberEquiv f))
  have hπ : ∀ j : Fin m, f (π j) = g j := by
    intro j
    dsimp [π]
    exact (he (g j) ⟨j, rfl⟩).2
  refine ⟨π, fun j => decide (col B j = col A (π j)), ?_⟩
  intro i j
  have hc : canon (col B j) = canon (col A (π j)) := (hπ j).symm
  have hcol : col B j = col A (π j) ∨ col B j = -col A (π j) := by
    rcases canon_mem (col B j) with h1 | h1 <;> rcases canon_mem (col A (π j)) with h2 | h2
    · exact Or.inl (h1.symm.trans (hc.trans h2))
    · exact Or.inr (h1.symm.trans (hc.trans h2))
    · exact Or.inr (neg_eq_iff_eq_neg.mp (h1.symm.trans (hc.trans h2)))
    · exact Or.inl (neg_injective (h1.symm.trans (hc.trans h2)))
  by_cases hk : col B j = col A (π j)
  · simp only [hk, decide_true, ↓reduceIte]
    exact congrFun hk i
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases hcol with h1 | h1
    · exact absurd h1 hk
    · exact congrFun h1 i

structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq

lemma ZOmega.ext {x y : ZOmega} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

def ZOmega.add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def ZOmega.neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩
def ZOmega.sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩
def ZOmega.mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0⟩⟩
instance : Add ZOmega := ⟨ZOmega.add⟩
instance : Neg ZOmega := ⟨ZOmega.neg⟩
instance : Sub ZOmega := ⟨ZOmega.sub⟩
instance : Mul ZOmega := ⟨ZOmega.mul⟩
instance : NatCast ZOmega := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast ZOmega := ⟨fun n => ⟨n, 0⟩⟩

lemma ZOmega.add_def (x y : ZOmega) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
lemma ZOmega.neg_def (x : ZOmega) : -x = ⟨-x.a, -x.b⟩ := rfl
lemma ZOmega.sub_def (x y : ZOmega) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
lemma ZOmega.mul_def (x y : ZOmega) : x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩ := rfl

instance : CommRing ZOmega where
  add := ZOmega.add; add_assoc x y z := ZOmega.ext (add_assoc x.a y.a z.a) (add_assoc x.b y.b z.b)
  zero := ⟨0, 0⟩
  zero_add x := ZOmega.ext (zero_add x.a) (zero_add x.b); add_zero x := ZOmega.ext (add_zero x.a) (add_zero x.b)
  nsmul := nsmulRec
  neg := ZOmega.neg
  sub := ZOmega.sub
  sub_eq_add_neg x y := ZOmega.ext (sub_eq_add_neg x.a y.a) (sub_eq_add_neg x.b y.b)
  zsmul := zsmulRec
  neg_add_cancel x := ZOmega.ext (neg_add_cancel x.a) (neg_add_cancel x.b); add_comm x y := ZOmega.ext (add_comm x.a y.a) (add_comm x.b y.b)
  mul := ZOmega.mul
  left_distrib x y z := ZOmega.ext
    (by simp only [ZOmega.mul_def, ZOmega.add_def]; ring)
    (by simp only [ZOmega.mul_def, ZOmega.add_def]; ring)
  right_distrib x y z := ZOmega.ext
    (by simp only [ZOmega.mul_def, ZOmega.add_def]; ring)
    (by simp only [ZOmega.mul_def, ZOmega.add_def]; ring)
  zero_mul x := ZOmega.ext
    (by change 0 * x.a - 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a - 0 * x.b = 0; ring)
  mul_zero x := ZOmega.ext
    (by change x.a * 0 - x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 - x.b * 0 = 0; ring)
  mul_assoc x y z := ZOmega.ext
    (by simp only [ZOmega.mul_def]; ring)
    (by simp only [ZOmega.mul_def]; ring)
  one := ⟨1, 0⟩
  one_mul x := ZOmega.ext
    (by change 1 * x.a - 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a - 0 * x.b = x.b; ring)
  mul_one x := ZOmega.ext
    (by change x.a * 1 - x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 - x.b * 0 = x.b; ring)
  mul_comm x y := ZOmega.ext
    (by change x.a * y.a - x.b * y.b = y.a * x.a - y.b * x.b; ring)
    (by change x.a * y.b + x.b * y.a - x.b * y.b = y.a * x.b + y.b * x.a - y.b * x.b; ring)
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := ZOmega.ext
    (by change ((n + 1 : Nat) : Int) = (n : Int) + 1; omega)
    (by change (0 : Int) = 0 + 0; rfl)
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := ZOmega.ext
    (by change Int.negSucc n = -((n + 1 : Nat) : Int); rw [Int.negSucc_eq]; omega)
    (by change (0 : Int) = -0; rfl)

lemma ZOmega.two_mul_eq_int {S : ZOmega} {k : Int} (h : (2 : ZOmega) * S = (k : ZOmega)) :
    2 * S.a = k ∧ 2 * S.b = 0 := by
  have ha := congrArg ZOmega.a h
  have hb := congrArg ZOmega.b h
  change 2 * S.a - 0 * S.b = k at ha
  change 2 * S.b + 0 * S.a - 0 * S.b = 0 at hb
  omega
lemma ZOmega.natCast_eq (n : Nat) : (n : ZOmega) = ⟨n, 0⟩ := rfl

def chi : Fin 3 → ZOmega
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, -1⟩

lemma chi_zero : chi 0 = 1 := rfl

lemma chi_add (x y : Fin 3) : chi (x + y) = chi x * chi y := by
  fin_cases x <;> fin_cases y <;> rfl

lemma chi_neg_add (x : Fin 3) : chi (-x) + chi x = if x = 0 then (2 : ZOmega) else (-1 : ZOmega) := by
  fin_cases x <;> rfl

lemma chi_sum_mul (u : Fin 3) :
    (∑ x : Fin 3, chi (u * x)) = if u = 0 then (3 : ZOmega) else 0 := by
  fin_cases u <;> rfl

lemma chi_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Fin 3) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma chi_sum {ι : Type*} [Fintype ι] (f : ι → Fin 3) :
    chi (∑ i : ι, f i) = ∏ i : ι, chi (f i) :=
  chi_sum_finset Finset.univ f

def readPinSub {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (q2 : I → Fin 3) : Nat :=
  (Finset.univ.filter (fun s : Fin m → Bool =>
    ∀ i : I, (∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2 i)).card

def dotSub {t : Nat} (I : Finset (Fin t)) (u : I → Fin 3) (w : Fin t → Fin 3) : Fin 3 :=
  ∑ i : I, u i * w i.1

def zeroDotCount {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (u : I → Fin 3) : Nat :=
  (Finset.univ.filter (fun j : Fin m => dotSub I u (col A j) = 0)).card

def fourier {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (u : I → Fin 3) : ZOmega :=
  ∑ q2 : I → Fin 3, (readPinSub A I q2 : ZOmega) * ∏ i : I, chi (-(u i) * q2 i)

lemma fourier_eq {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (u : I → Fin 3) :
    fourier A I u =
      (2 : ZOmega) ^ zeroDotCount A I u * (-1 : ZOmega) ^ (m - zeroDotCount A I u) := by
  unfold fourier readPinSub
  have hcast : ∀ q2 : I → Fin 3,
      ((Finset.univ.filter (fun s : Fin m → Bool =>
        ∀ i : I, (∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2 i)).card : ZOmega) =
      ∑ s : Fin m → Bool,
        if (fun i : I => ∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2
        then (1 : ZOmega) else 0 := by
    intro q2
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [funext_iff]
  simp_rw [hcast, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin m → Bool,
      (∑ q2 : I → Fin 3,
        (if (fun i : I => ∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2
         then (1 : ZOmega) else 0) * ∏ i : I, chi (-(u i) * q2 i)) =
      ∏ j : Fin m, chi (if s j then -(dotSub I u (col A j)) else dotSub I u (col A j)) := by
    intro s
    have hite : ∀ q2 : I → Fin 3,
        (if (fun i : I => ∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2
         then (1 : ZOmega) else 0) * ∏ i : I, chi (-(u i) * q2 i) =
        if q2 = (fun i : I => ∑ j : Fin m, if s j then A i.1 j else -A i.1 j)
        then ∏ i : I, chi (-(u i) * q2 i) else 0 := by
      intro q2
      by_cases h : (fun i : I => ∑ j : Fin m, if s j then A i.1 j else -A i.1 j) = q2
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hprod : ∀ i : I,
        chi (-(u i) * ∑ j : Fin m, if s j then A i.1 j else -A i.1 j) =
        ∏ j : Fin m, chi (if s j then -(u i * A i.1 j) else u i * A i.1 j) := by
      intro i
      rw [Finset.mul_sum, chi_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases s j <;> simp [mul_neg, neg_mul]
    simp_rw [hprod]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← chi_sum]
    congr 1
    cases s j <;> simp [dotSub, col, Finset.sum_neg_distrib]
  simp_rw [hinner]
  rw [← Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
    chi (if b then -(dotSub I u (col A j)) else dotSub I u (col A j)))]
  have hfac : ∀ j : Fin m,
      (∑ b : Bool, chi (if b then -(dotSub I u (col A j)) else dotSub I u (col A j))) =
      if dotSub I u (col A j) = 0 then (2 : ZOmega) else (-1 : ZOmega) := by
    intro j
    simp [chi_neg_add]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const]
  congr 2
  have hc : (Finset.univ.filter (fun j : Fin m => ¬dotSub I u (col A j) = 0)).card +
      (Finset.univ.filter (fun j : Fin m => dotSub I u (col A j) = 0)).card = m := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin m,
        ((if dotSub I u (col A j) = 0 then 0 else 1) +
         (if dotSub I u (col A j) = 0 then 1 else 0)) = 1 := by
      intro j; split_ifs <;> rfl
    simp [h1]
  unfold zeroDotCount
  omega

lemma zeroDotCount_eq {t m : Nat} {A B : Mat t m} {I : Finset (Fin t)}
    (h : ∀ q2 : I → Fin 3, readPinSub A I q2 = readPinSub B I q2) (u : I → Fin 3) :
    zeroDotCount A I u = zeroDotCount B I u := by
  have hf : fourier A I u = fourier B I u := by
    unfold fourier
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [h q2]
  rw [fourier_eq, fourier_eq] at hf
  have hcast : ∀ z : Nat,
      (2 : ZOmega) ^ z * (-1 : ZOmega) ^ (m - z) =
      (((2 : Int) ^ z * (-1 : Int) ^ (m - z) : Int) : ZOmega) := by
    intro z
    push_cast
    rfl
  rw [hcast, hcast] at hf
  have ha := congrArg ZOmega.a hf
  change (2 : Int) ^ zeroDotCount A I u * (-1 : Int) ^ (m - zeroDotCount A I u) =
    (2 : Int) ^ zeroDotCount B I u * (-1 : Int) ^ (m - zeroDotCount B I u) at ha
  have hnat := congrArg Int.natAbs ha
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one] at hnat
  exact Nat.pow_right_injective (by omega) hnat

lemma dotSub_neg {t : Nat} (I : Finset (Fin t)) (u : I → Fin 3) (w : Fin t → Fin 3) :
    dotSub I u (-w) = -dotSub I u w := by
  unfold dotSub
  simp [Finset.sum_neg_distrib]

lemma sum_dblHist_chi {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (u : I → Fin 3) :
    ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (dotSub I u w) =
      ((3 * (zeroDotCount A I u : Int) - (m : Int) : Int) : ZOmega) := by
  let S : ZOmega := ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (dotSub I u w)
  have hneg : S = ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (-dotSub I u w) := by
    dsimp [S]
    refine Fintype.sum_equiv (Equiv.neg (Fin t → Fin 3)) _ _ fun w => ?_
    simp [dblHist_neg, dotSub_neg]
  have h2 : (2 : ZOmega) * S =
      ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * (chi (-dotSub I u w) + chi (dotSub I u w)) := by
    calc (2 : ZOmega) * S = S + S := by ring
      _ = (∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (-dotSub I u w)) +
          (∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (dotSub I u w)) := by
            conv_lhs => lhs; rw [hneg]
      _ = _ := by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
  have hfac : ∀ w : Fin t → Fin 3,
      (dblHist A w : ZOmega) * (chi (-dotSub I u w) + chi (dotSub I u w)) =
      (3 : ZOmega) * ((dblHist A w : ZOmega) * (if dotSub I u w = 0 then (1 : ZOmega) else 0)) -
        (dblHist A w : ZOmega) := by
    intro w
    rw [chi_neg_add]
    split_ifs <;> ring
  simp_rw [hfac, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have hsum : ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) = ((2 * m : Nat) : ZOmega) := by
    rw [← dblHist_sum A]
    exact (Nat.cast_sum (Finset.univ : Finset (Fin t → Fin 3)) (dblHist A)).symm
  have hzero_sum : (∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) *
      if dotSub I u w = 0 then (1 : ZOmega) else 0) = ((2 * zeroDotCount A I u : Nat) : ZOmega) := by
    have hnat : (∑ w : Fin t → Fin 3, if dotSub I u w = 0 then dblHist A w else 0) =
        2 * zeroDotCount A I u := by
      unfold dblHist zeroDotCount
      have h1 : ∀ w : Fin t → Fin 3,
          (if dotSub I u w = 0 then
            (Finset.univ.filter (fun j : Fin m => col A j = w)).card +
            (Finset.univ.filter (fun j : Fin m => col A j = -w)).card else 0) =
          (∑ j : Fin m, if col A j = w ∧ dotSub I u w = 0 then 1 else 0) +
          (∑ j : Fin m, if col A j = -w ∧ dotSub I u w = 0 then 1 else 0) := by
        intro w
        split_ifs with hz
        · simp only [hz, and_true, Finset.card_filter]
        · simp [hz]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      conv_lhs => rhs; rw [Finset.sum_comm]
      have hc1 : ∀ j : Fin m, (∑ w : Fin t → Fin 3, if col A j = w ∧ dotSub I u w = 0 then 1 else 0) =
          if dotSub I u (col A j) = 0 then 1 else 0 := by
        intro j
        have heq : ∀ w : Fin t → Fin 3,
            (if col A j = w ∧ dotSub I u w = 0 then 1 else 0) =
            if w = col A j then (if dotSub I u (col A j) = 0 then 1 else 0) else 0 := by
          intro w
          by_cases hw : w = col A j
          · simp [hw]
          · simp [hw, Ne.symm hw]
        simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hc2 : ∀ j : Fin m, (∑ w : Fin t → Fin 3, if col A j = -w ∧ dotSub I u w = 0 then 1 else 0) =
          if dotSub I u (col A j) = 0 then 1 else 0 := by
        intro j
        have heq : ∀ w : Fin t → Fin 3,
            (if col A j = -w ∧ dotSub I u w = 0 then 1 else 0) =
            if w = -col A j then (if dotSub I u (col A j) = 0 then 1 else 0) else 0 := by
          intro w
          by_cases hw : w = -col A j
          · simp [hw, dotSub_neg]
          · have hneq : col A j ≠ -w := fun h => hw (by rw [h, neg_neg])
            simp [hw, hneq]
        simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [hc1, hc2, Finset.card_filter]
      omega
    have hcast : ∀ w : Fin t → Fin 3,
        (dblHist A w : ZOmega) * (if dotSub I u w = 0 then (1 : ZOmega) else 0) =
        ((if dotSub I u w = 0 then dblHist A w else 0 : Nat) : ZOmega) := by
      intro w
      split_ifs <;> simp
    simp_rw [hcast]
    rw [← Nat.cast_sum, hnat]
  rw [hzero_sum, hsum] at h2
  have hr : ((3 * (zeroDotCount A I u : Int) - (m : Int) : Int) : ZOmega) = S := by
    have h2' : (2 : ZOmega) * S = ((3 * (2 * zeroDotCount A I u : Int) - (2 * m : Int) : Int) : ZOmega) := by
      rw [h2]; push_cast; rfl
    obtain ⟨ha, hb⟩ := ZOmega.two_mul_eq_int h2'
    change (⟨3 * (zeroDotCount A I u : Int) - (m : Int), 0⟩ : ZOmega) = S
    exact ZOmega.ext (by dsimp only; omega) (by dsimp only; omega)
  exact hr.symm

lemma fourier_inversion {t m : Nat} (A : Mat t m) (I : Finset (Fin t)) (c : Fin t → Fin 3) :
    ∑ u : I → Fin 3,
      ((3 * (zeroDotCount A I u : Int) - (m : Int) : Int) : ZOmega) * ∏ i : I, chi (-(u i) * c i.1) =
    (3 : ZOmega) ^ I.card *
      ∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then (dblHist A w : ZOmega) else 0 := by
  have hsub : ∀ u : I → Fin 3,
      ((3 * (zeroDotCount A I u : Int) - (m : Int) : Int) : ZOmega) =
      ∑ w : Fin t → Fin 3, (dblHist A w : ZOmega) * chi (dotSub I u w) :=
    fun u => (sum_dblHist_chi A I u).symm
  simp_rw [hsub, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ w : Fin t → Fin 3,
      (∑ u : I → Fin 3, (dblHist A w : ZOmega) * chi (dotSub I u w) * ∏ i : I, chi (-(u i) * c i.1)) =
      (3 : ZOmega) ^ I.card * (if ∀ i ∈ I, w i = c i then (dblHist A w : ZOmega) else 0) := by
    intro w
    have hmul : ∀ u : I → Fin 3,
        (dblHist A w : ZOmega) * chi (dotSub I u w) * ∏ i : I, chi (-(u i) * c i.1) =
        (dblHist A w : ZOmega) * ∏ i : I, chi (u i * (w i.1 - c i.1)) := by
      intro u
      rw [mul_assoc]
      congr 1
      unfold dotSub
      rw [chi_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← chi_add]
      congr 1
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    simp_rw [hmul, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (i : I) (x : Fin 3) => chi (x * (w i.1 - c i.1)))]
    have hcoord : ∀ i : I,
        (∑ x : Fin 3, chi (x * (w i.1 - c i.1))) =
        if w i.1 = c i.1 then (3 : ZOmega) else 0 := by
      intro i
      have hcomm : ∀ x : Fin 3, chi (x * (w i.1 - c i.1)) = chi ((w i.1 - c i.1) * x) := by
        intro x; rw [mul_comm]
      simp_rw [hcomm, chi_sum_mul, sub_eq_zero]
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const]
    by_cases hw : ∀ i ∈ I, w i = c i
    · have hemp : Finset.univ.filter (fun i : I => ¬w i.1 = c i.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact not_not.mpr (hw i.1 i.2)
      have hall : Finset.univ.filter (fun i : I => w i.1 = c i.1) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        exact hw i.1 i.2
      rw [hemp, hall, Finset.card_empty, pow_zero, mul_one, Finset.card_univ, Fintype.card_coe]
      split_ifs
      · rw [mul_comm]
    · have hne : (Finset.univ.filter (fun i : I => ¬w i.1 = c i.1)).Nonempty := by
        rw [Finset.filter_nonempty_iff]
        push Not at hw
        obtain ⟨i, hi, hne⟩ := hw
        exact ⟨⟨i, hi⟩, Finset.mem_univ _, hne⟩
      have hpos : (Finset.univ.filter (fun i : I => ¬w i.1 = c i.1)).card ≠ 0 :=
        Finset.card_ne_zero.mpr hne
      rw [zero_pow hpos, mul_zero, mul_zero]
      simp only [hw, ite_false, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]

lemma marginal_eq_of_readPinSub_eq {t m : Nat} {A B : Mat t m} {I : Finset (Fin t)}
    (h : ∀ q2 : I → Fin 3, readPinSub A I q2 = readPinSub B I q2) (c : Fin t → Fin 3) :
    (∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then dblHist A w else 0) =
    (∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then dblHist B w else 0) := by
  have hl : (∑ u : I → Fin 3,
      ((3 * (zeroDotCount A I u : Int) - (m : Int) : Int) : ZOmega) * ∏ i : I, chi (-(u i) * c i.1)) =
      ∑ u : I → Fin 3,
      ((3 * (zeroDotCount B I u : Int) - (m : Int) : Int) : ZOmega) * ∏ i : I, chi (-(u i) * c i.1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [zeroDotCount_eq h u]
  rw [fourier_inversion, fourier_inversion] at hl
  have hcast : ∀ M : Mat t m,
      (3 : ZOmega) ^ I.card *
        (∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then (dblHist M w : ZOmega) else 0) =
      (((3 ^ I.card * ∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then dblHist M w else 0 : Nat) : Int) : ZOmega) := by
    intro M
    push_cast
    rfl
  rw [hcast A, hcast B] at hl
  have ha := congrArg ZOmega.a hl
  change ((3 ^ I.card * ∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then dblHist A w else 0 : Nat) : Int) =
    ((3 ^ I.card * ∑ w : Fin t → Fin 3, if ∀ i ∈ I, w i = c i then dblHist B w else 0 : Nat) : Int) at ha
  have hnat := Int.ofNat.inj ha
  have hp : 0 < 3 ^ I.card := pow_pos (by omega) _
  exact Nat.eq_of_mul_eq_mul_left hp hnat

lemma min_l1_of_vanish_marginals :
    ∀ (r : Nat) {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
      (f : (J → α) → Int),
    (∃ w : J → α, f w ≠ 0) →
    (∀ I : Finset J, I.card ≤ r → ∀ c : J → α,
      (∑ w : J → α, if ∀ i ∈ I, w i = c i then f w else 0) = 0) →
    2 ^ (r + 1) ≤ ∑ w : J → α, (f w).natAbs
  | 0, J, α, _, _, _, _, f, hne, hmarg => by
    obtain ⟨w₀, hw₀⟩ := hne
    have hsum0 : ∑ w : J → α, f w = 0 := by
      have h := hmarg ∅ (by simp) w₀
      simpa using h
    have hw₁ : ∃ w₁ : J → α, w₁ ≠ w₀ ∧ f w₁ ≠ 0 := by
      by_contra hc
      push Not at hc
      have heq : ∑ w : J → α, f w = f w₀ :=
        Finset.sum_eq_single w₀ (fun w _ hw => hc w hw) (fun h => absurd (Finset.mem_univ w₀) h)
      exact hw₀ (heq.symm.trans hsum0)
    obtain ⟨w₁, hne1, hw₁⟩ := hw₁
    have hsub : ({w₀, w₁} : Finset (J → α)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun w => (f w).natAbs) hsub
    rw [Finset.sum_pair hne1.symm] at hle
    have h0 : 1 ≤ (f w₀).natAbs := Int.natAbs_pos.mpr hw₀
    have h1 : 1 ≤ (f w₁).natAbs := Int.natAbs_pos.mpr hw₁
    omega
  | r + 1, J, α, _, _, _, _, f, hne, hmarg => by
    by_cases hsplit : ∃ (i : J) (a b : α), a ≠ b ∧
        (∃ w : J → α, w i = a ∧ f w ≠ 0) ∧ (∃ w : J → α, w i = b ∧ f w ≠ 0)
    · obtain ⟨i, a, b, hab, ⟨wa, hwa1, hwa2⟩, ⟨wb, hwb1, hwb2⟩⟩ := hsplit
      let J' := {j : J // j ≠ i}
      let ins (x : α) (w' : J' → α) : J → α := fun j => if h : j = i then x else w' ⟨j, h⟩
      let eqv : (α × (J' → α)) ≃ (J → α) :=
        { toFun := fun p => ins p.1 p.2
          invFun := fun w => (w i, fun j => w j.1)
          left_inv := fun p => Prod.ext (by simp [ins]) (by ext j; simp [ins, j.2])
          right_inv := fun w => by
            ext j
            by_cases hj : j = i <;> simp [ins, hj] }
      have hslice_marg : ∀ (x : α) (I' : Finset J'), I'.card ≤ r → ∀ c' : J' → α,
          (∑ w' : J' → α, if ∀ j ∈ I', w' j = c' j then f (ins x w') else 0) = 0 := by
        intro x I' hI' c'
        let I : Finset J := insert i (I'.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hIcard : I.card ≤ r + 1 :=
          (Finset.card_insert_le i (I'.map ⟨Subtype.val, Subtype.val_injective⟩)).trans
            (by rw [Finset.card_map]; omega)
        have hm : (∑ p : α × (J' → α), if ∀ j ∈ I, ins p.1 p.2 j = ins x c' j then f (ins p.1 p.2) else 0) = 0 := by
          have hsum_eq : (∑ p : α × (J' → α), if ∀ j ∈ I, ins p.1 p.2 j = ins x c' j then f (ins p.1 p.2) else 0) =
              ∑ w : J → α, if ∀ j ∈ I, w j = ins x c' j then f w else 0 :=
            Fintype.sum_equiv eqv _ (fun w => if ∀ j ∈ I, w j = ins x c' j then f w else 0) (fun p => rfl)
          rw [hsum_eq]
          convert hmarg I hIcard (ins x c')
        rw [Fintype.sum_prod_type] at hm
        have hsum_x : ∀ y : α,
            (∑ w' : J' → α, if ∀ j ∈ I, ins y w' j = ins x c' j then f (ins y w') else 0) =
            if y = x then ∑ w' : J' → α, if ∀ j ∈ I', w' j = c' j then f (ins x w') else 0 else 0 := by
          intro y
          by_cases hy : y = x
          · subst hy
            simp only [ite_true]
            refine Finset.sum_congr rfl fun w' _ => ?_
            have hiff : (∀ j ∈ I, ins y w' j = ins y c' j) ↔ (∀ j ∈ I', w' j = c' j) := by
              constructor
              · intro h j hj
                have hjI : j.1 ∈ I := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
                have h1 := h j.1 hjI
                simpa [ins, j.2] using h1
              · intro h j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · simp [ins]
                · obtain ⟨j', hj'', heq⟩ := Finset.mem_map.mp hj'
                  subst heq
                  simpa [ins, j'.2] using h j' hj''
            simp [hiff]
          · simp only [hy, ite_false]
            refine Finset.sum_eq_zero fun w' _ => ?_
            have hiI : i ∈ I := Finset.mem_insert_self i _
            have hne_i : ins y w' i ≠ ins x c' i := by simp [ins, hy]
            have hnot : ¬(∀ j ∈ I, ins y w' j = ins x c' j) := fun h => hne_i (h i hiI)
            simp [hnot]
        simp only [hsum_x, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
        exact hm
      have ha_ne : ∃ w' : J' → α, f (ins a w') ≠ 0 := by
        refine ⟨fun j => wa j.1, ?_⟩
        have heq : ins a (fun j : J' => wa j.1) = wa := by
          ext j; by_cases hj : j = i <;> simp [ins, hj, hwa1]
        rwa [heq]
      have hb_ne : ∃ w' : J' → α, f (ins b w') ≠ 0 := by
        refine ⟨fun j => wb j.1, ?_⟩
        have heq : ins b (fun j : J' => wb j.1) = wb := by
          ext j; by_cases hj : j = i <;> simp [ins, hj, hwb1]
        rwa [heq]
      have hca := min_l1_of_vanish_marginals r (fun w' => f (ins a w')) ha_ne (hslice_marg a)
      have hcb := min_l1_of_vanish_marginals r (fun w' => f (ins b w')) hb_ne (hslice_marg b)
      have htot : ∑ w : J → α, (f w).natAbs =
          ∑ x : α, ∑ w' : J' → α, (f (ins x w')).natAbs := by
        symm
        rw [← Fintype.sum_prod_type (f := fun p : α × (J' → α) => (f (ins p.1 p.2)).natAbs)]
        exact Fintype.sum_equiv eqv (fun p => (f (ins p.1 p.2)).natAbs) (fun w => (f w).natAbs) (fun p => rfl)
      have hpair : ({a, b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x : α => ∑ w' : J' → α, (f (ins x w')).natAbs) hpair
      rw [Finset.sum_pair hab, ← htot] at hle
      calc 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
        _ ≤ _ := by omega
    · obtain ⟨w₀, hw₀⟩ := hne
      exfalso
      have hzero : ∀ w : J → α, w ≠ w₀ → f w = 0 := by
        intro w hne_w
        have hdiff : ∃ i : J, w i ≠ w₀ i := by
          by_contra hc; push Not at hc; exact hne_w (funext hc)
        obtain ⟨i, hi⟩ := hdiff
        by_contra hfw
        apply hsplit
        exact ⟨i, w₀ i, w i, hi.symm, ⟨w₀, rfl, hw₀⟩, ⟨w, rfl, hfw⟩⟩
      have hsum0 : ∑ w : J → α, f w = 0 := by
        have h := hmarg ∅ (by simp) w₀
        simpa using h
      have heq : ∑ w : J → α, f w = f w₀ :=
        Finset.sum_eq_single w₀ (fun w _ hw => hzero w hw) (fun h => absurd (Finset.mem_univ w₀) h)
      exact hw₀ (heq.symm.trans hsum0)

lemma even_ternary_l1_lower {n r : Nat} (hr : 0 < r) (δ : (Fin n → Fin 3) → Int)
    (hne : ∃ w, δ w ≠ 0) (heven : ∀ w, δ (-w) = δ w)
    (hmarg : ∀ I : Finset (Fin n), I.card ≤ r → ∀ c : Fin n → Fin 3,
      (∑ w : Fin n → Fin 3, if ∀ i ∈ I, w i = c i then δ w else 0) = 0) :
    4 * price r ≤ ∑ w : Fin n → Fin 3, (δ w).natAbs := by
  by_cases hp : r % 2 = 1
  · have hpr : 4 * price r = 2 ^ (r + 1) := by
      unfold price
      have h0 : r ≠ 0 := by omega
      simp only [h0, hp, ite_false, ite_true]
      have hpow : 4 * 2 ^ (r - 1) = 2 ^ (r + 1) := by
        have : r + 1 = (r - 1) + 2 := by omega
        rw [this, pow_add]
        ring
      exact hpow
    rw [hpr]
    exact min_l1_of_vanish_marginals r δ hne (fun I hI c => by convert hmarg I hI c)
  · have hr2 : 2 ≤ r := by omega
    have hpr : 4 * price r = 3 * 2 ^ r := by
      unfold price
      have h0 : r ≠ 0 := by omega
      simp only [h0, hp, ite_false]
      have hpow : 4 * (3 * 2 ^ (r - 2)) = 3 * 2 ^ r := by
        have : r = (r - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        ring
      exact hpow
    rw [hpr]
    by_cases hthree : ∃ i : Fin n, (∃ w, w i = 0 ∧ δ w ≠ 0) ∧ (∃ w, w i = 1 ∧ δ w ≠ 0)
    · obtain ⟨i, ⟨w0, hw0a, hw0b⟩, ⟨w1, hw1a, hw1b⟩⟩ := hthree
      let J' := {j : Fin n // j ≠ i}
      let ins (x : Fin 3) (w' : J' → Fin 3) : Fin n → Fin 3 :=
        fun j => if h : j = i then x else w' ⟨j, h⟩
      let eqv : (Fin 3 × (J' → Fin 3)) ≃ (Fin n → Fin 3) :=
        { toFun := fun p => ins p.1 p.2
          invFun := fun w => (w i, fun j => w j.1)
          left_inv := fun p => Prod.ext (by simp [ins]) (by ext j; simp [ins, j.2])
          right_inv := fun w => by
            ext j; by_cases hj : j = i <;> simp [ins, hj] }
      have hslice_marg : ∀ (x : Fin 3) (I' : Finset J'), I'.card ≤ r - 1 → ∀ c' : J' → Fin 3,
          (∑ w' : J' → Fin 3, if ∀ j ∈ I', w' j = c' j then δ (ins x w') else 0) = 0 := by
        intro x I' hI' c'
        let I : Finset (Fin n) := insert i (I'.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hIcard : I.card ≤ r :=
          (Finset.card_insert_le i (I'.map ⟨Subtype.val, Subtype.val_injective⟩)).trans
            (by rw [Finset.card_map]; omega)
        have hm : (∑ p : Fin 3 × (J' → Fin 3), if ∀ j ∈ I, ins p.1 p.2 j = ins x c' j then δ (ins p.1 p.2) else 0) = 0 := by
          have hsum_eq : (∑ p : Fin 3 × (J' → Fin 3), if ∀ j ∈ I, ins p.1 p.2 j = ins x c' j then δ (ins p.1 p.2) else 0) =
              ∑ w : Fin n → Fin 3, if ∀ j ∈ I, w j = ins x c' j then δ w else 0 :=
            Fintype.sum_equiv eqv _ (fun w => if ∀ j ∈ I, w j = ins x c' j then δ w else 0) (fun p => rfl)
          rw [hsum_eq]
          convert hmarg I hIcard (ins x c')
        rw [Fintype.sum_prod_type] at hm
        have hsum_x : ∀ y : Fin 3,
            (∑ w' : J' → Fin 3, if ∀ j ∈ I, ins y w' j = ins x c' j then δ (ins y w') else 0) =
            if y = x then ∑ w' : J' → Fin 3, if ∀ j ∈ I', w' j = c' j then δ (ins x w') else 0 else 0 := by
          intro y
          by_cases hy : y = x
          · subst hy
            simp only [ite_true]
            refine Finset.sum_congr rfl fun w' _ => ?_
            have hiff : (∀ j ∈ I, ins y w' j = ins y c' j) ↔ (∀ j ∈ I', w' j = c' j) := by
              constructor
              · intro h j hj
                have hjI : j.1 ∈ I := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
                simpa [ins, j.2] using h j.1 hjI
              · intro h j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · simp [ins]
                · obtain ⟨j', hj'', heq⟩ := Finset.mem_map.mp hj'
                  subst heq
                  simpa [ins, j'.2] using h j' hj''
            simp [hiff]
          · simp only [hy, ite_false]
            refine Finset.sum_eq_zero fun w' _ => ?_
            have hiI : i ∈ I := Finset.mem_insert_self i _
            have hne_i : ins y w' i ≠ ins x c' i := by simp [ins, hy]
            have hnot : ¬(∀ j ∈ I, ins y w' j = ins x c' j) := fun h => hne_i (h i hiI)
            simp [hnot]
        simp only [hsum_x, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
        exact hm
      have hs0 : ∃ w', δ (ins 0 w') ≠ 0 := by
        refine ⟨fun j => w0 j.1, ?_⟩
        have heq : ins 0 (fun j : J' => w0 j.1) = w0 := by
          ext j; by_cases hj : j = i <;> simp [ins, hj, hw0a]
        rwa [heq]
      have hs1 : ∃ w', δ (ins 1 w') ≠ 0 := by
        refine ⟨fun j => w1 j.1, ?_⟩
        have heq : ins 1 (fun j : J' => w1 j.1) = w1 := by
          ext j; by_cases hj : j = i <;> simp [ins, hj, hw1a]
        rwa [heq]
      have hs2 : ∃ w', δ (ins 2 w') ≠ 0 := by
        refine ⟨fun j => (-w1) j.1, ?_⟩
        have heq : ins 2 (fun j : J' => (-w1) j.1) = -w1 := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [ins, hw1a]
          · simp [ins, hj]
        rw [heq, heven]
        exact hw1b
      have hb0 := min_l1_of_vanish_marginals (r - 1) (fun w' => δ (ins 0 w')) hs0 (hslice_marg 0)
      have hb1 := min_l1_of_vanish_marginals (r - 1) (fun w' => δ (ins 1 w')) hs1 (hslice_marg 1)
      have hb2 := min_l1_of_vanish_marginals (r - 1) (fun w' => δ (ins 2 w')) hs2 (hslice_marg 2)
      rw [Nat.sub_add_cancel hr] at hb0 hb1 hb2
      have htot : ∑ w : Fin n → Fin 3, (δ w).natAbs =
          ∑ x : Fin 3, ∑ w' : J' → Fin 3, (δ (ins x w')).natAbs := by
        symm
        rw [← Fintype.sum_prod_type (f := fun p : Fin 3 × (J' → Fin 3) => (δ (ins p.1 p.2)).natAbs)]
        exact Fintype.sum_equiv eqv (fun p => (δ (ins p.1 p.2)).natAbs) (fun w => (δ w).natAbs) (fun p => rfl)
      rw [htot, Fin.sum_univ_three]
      omega
    · push Not at hthree
      let J := {i : Fin n // ¬∃ w, w i = 0 ∧ δ w ≠ 0}
      let embed (b : J → Bool) : Fin n → Fin 3 :=
        fun i => if h : ¬∃ w, w i = 0 ∧ δ w ≠ 0 then (if b ⟨i, h⟩ then 1 else 2) else 0
      have hembed_pos : ∀ (b : J → Bool) (j : J), embed b j.1 = if b j then 1 else 2 := by
        intro b j
        dsimp [embed]
        rw [dite_eq_left_of_eq_true (eq_true j.2)]
      have hembed_neg : ∀ (b : J → Bool) (i : Fin n), (∃ w, w i = 0 ∧ δ w ≠ 0) → embed b i = 0 := by
        intro b i hi
        dsimp [embed]
        rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hi))]
      let δ' (b : J → Bool) : Int := δ (embed b)
      have hsupp : ∀ w : Fin n → Fin 3, δ w ≠ 0 → ∃ b : J → Bool, embed b = w := by
        intro w hw
        have htri : ∀ i : Fin n, w i = 0 ∨ w i = 1 ∨ w i = 2 := by
          intro i
          have hfin : (w i).val < 3 := (w i).isLt
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hfin) with h2 | h2
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h1 | h1
            · left; exact Fin.ext (by omega)
            · right; left; exact Fin.ext h1
          · right; right; exact Fin.ext h2
        have hnz : ∀ i : Fin n, (¬∃ w0, w0 i = 0 ∧ δ w0 ≠ 0) → w i = 1 ∨ w i = 2 := by
          intro i hi
          have hne0 : w i ≠ 0 := fun h0 => hi ⟨w, h0, hw⟩
          rcases htri i with h0 | h1 | h2
          · exact absurd h0 hne0
          · exact Or.inl h1
          · exact Or.inr h2
        have hz : ∀ i : Fin n, (∃ w0, w0 i = 0 ∧ δ w0 ≠ 0) → w i = 0 := by
          intro i hi
          have hnot1 : ∀ w1, w1 i = 1 → δ w1 = 0 := hthree i hi
          have hnot2 : ∀ w2, w2 i = 2 → δ w2 = 0 := by
            intro w2 hw2a
            rw [← heven w2]
            apply hnot1
            simp [hw2a]; rfl
          rcases htri i with h0 | h1 | h2
          · exact h0
          · exact absurd (hnot1 w h1) hw
          · exact absurd (hnot2 w h2) hw
        refine ⟨fun j => decide (w j.1 = 1), ?_⟩
        funext i
        by_cases hi : ∃ w0, w0 i = 0 ∧ δ w0 ≠ 0
        · have hneg := hembed_neg (fun j => decide (w j.1 = 1)) i hi
          rw [hneg]
          exact (hz i hi).symm
        · have hpos := hembed_pos (fun j => decide (w j.1 = 1)) ⟨i, hi⟩
          dsimp only at hpos
          rw [hpos]
          rcases hnz i hi with h1 | h2
          · simp [h1]
          · simp [h2]
      have hembed_inj : Function.Injective embed := by
        intro b₁ b₂ h
        funext j
        have hj := congrFun h j.1
        rw [hembed_pos b₁ j, hembed_pos b₂ j] at hj
        cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all
      have hsum_eq : ∑ b : J → Bool, (δ' b).natAbs = ∑ w : Fin n → Fin 3, (δ w).natAbs := by
        have hinj_sum : ∑ b : J → Bool, (δ' b).natAbs =
            ∑ w ∈ Finset.univ.image embed, (δ w).natAbs := by
          rw [Finset.sum_image (fun b₁ _ b₂ _ h => hembed_inj h)]
        rw [hinj_sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_notin => ?_
        by_contra hnz
        have hnz' : δ w ≠ 0 := by intro h0; apply hnz; simp [h0]
        obtain ⟨b, hb⟩ := hsupp w hnz'
        exact hw_notin (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
      have hne' : ∃ b : J → Bool, δ' b ≠ 0 := by
        obtain ⟨w, hw⟩ := hne
        obtain ⟨b, hb⟩ := hsupp w hw
        exact ⟨b, by dsimp [δ']; rwa [hb]⟩
      have heven' : ∀ b : J → Bool, δ' (fun j => !b j) = δ' b := by
        intro b
        have hem : embed (fun j => !b j) = -embed b := by
          funext i
          by_cases hi : ∃ w, w i = 0 ∧ δ w ≠ 0
          · have h1 := hembed_neg (fun j => !b j) i hi
            have h2 := hembed_neg b i hi
            rw [h1, Pi.neg_apply, h2]; rfl
          · have h1 := hembed_pos (fun j => !b j) ⟨i, hi⟩
            have h2 := hembed_pos b ⟨i, hi⟩
            dsimp only at h1 h2
            rw [h1, Pi.neg_apply, h2]
            cases b ⟨i, hi⟩ <;> rfl
        dsimp [δ']
        rw [hem, heven]
      have hmarg' : ∀ I' : Finset J, I'.card ≤ r → ∀ c' : J → Bool,
          (∑ b : J → Bool, if ∀ j ∈ I', b j = c' j then δ' b else 0) = 0 := by
        intro I' hI' c'
        let I : Finset (Fin n) := I'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hIcard : I.card ≤ r := by rwa [Finset.card_map]
        have hm := hmarg I hIcard (embed c')
        have heq : (∑ b : J → Bool, if ∀ j ∈ I', b j = c' j then δ' b else 0) =
            ∑ w ∈ Finset.univ.image embed, if ∀ i ∈ I, w i = embed c' i then δ w else 0 := by
          rw [Finset.sum_image (fun b₁ _ b₂ _ h => hembed_inj h)]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hiff : (∀ j ∈ I', b j = c' j) ↔ (∀ i ∈ I, embed b i = embed c' i) := by
            constructor
            · intro h i hi
              obtain ⟨j, hj, heq'⟩ := Finset.mem_map.mp hi
              have hv : (Subtype.val j : Fin n) = i := heq'
              rw [← hv]
              change embed b j.1 = embed c' j.1
              rw [hembed_pos b j, hembed_pos c' j, h j hj]
            · intro h j hj
              have h1 := h j.1 (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
              rw [hembed_pos b j, hembed_pos c' j] at h1
              cases hbj : b j <;> cases hcj : c' j <;> simp_all
          simp [δ', hiff]
        rw [heq]
        have hsub : ∑ w ∈ Finset.univ.image embed, (if ∀ i ∈ I, w i = embed c' i then δ w else 0) =
            ∑ w : Fin n → Fin 3, if ∀ i ∈ I, w i = embed c' i then δ w else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_notin => ?_
          split_ifs with hc
          · by_contra hnz
            obtain ⟨b, hb⟩ := hsupp w hnz
            exact hw_notin (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
          · rfl
        rw [hsub, hm]
      have hmarg_succ : ∀ I' : Finset J, I'.card ≤ r + 1 → ∀ c' : J → Bool,
          (∑ b : J → Bool, if ∀ j ∈ I', b j = c' j then δ' b else 0) = 0 := by
        intro I' hI' c'
        rcases Nat.lt_or_eq_of_le hI' with hlt | heq
        · exact hmarg' I' (Nat.lt_succ_iff.mp hlt) c'
        · let M (d : J → Bool) : Int :=
            ∑ b : J → Bool, if ∀ j ∈ I', b j = d j then δ' b else 0
          have hflip : ∀ (j : J) (_ : j ∈ I') (d : J → Bool),
              M (Function.update d j (!d j)) = -M d := by
            intro j hj d
            have hsum_pair : M d + M (Function.update d j (!d j)) =
                ∑ b : J → Bool, if ∀ k ∈ I'.erase j, b k = d k then δ' b else 0 := by
              dsimp [M]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hk : ∀ k ∈ I'.erase j, b k = d k
              · have h1 : (∀ k ∈ I', b k = d k) ↔ b j = d j := by
                  constructor
                  · intro h; exact h j hj
                  · intro hbj k hkI
                    by_cases hkj : k = j
                    · subst hkj; exact hbj
                    · exact hk k (Finset.mem_erase.mpr ⟨hkj, hkI⟩)
                have h2 : (∀ k ∈ I', b k = Function.update d j (!d j) k) ↔ b j = !d j := by
                  constructor
                  · intro h; simpa using h j hj
                  · intro hbj k hkI
                    by_cases hkj : k = j
                    · subst hkj; simpa using hbj
                    · simpa [Function.update_of_ne hkj] using hk k (Finset.mem_erase.mpr ⟨hkj, hkI⟩)
                by_cases hbj : b j = d j
                · have hA : ∀ k ∈ I', b k = d k := h1.mpr hbj
                  have hB : ¬(∀ k ∈ I', b k = Function.update d j (!d j) k) := fun h => by
                    have hne := h2.mp h
                    rw [hbj] at hne
                    cases hdj : d j
                    · rw [hdj] at hne; exact Bool.noConfusion hne
                    · rw [hdj] at hne; exact Bool.noConfusion hne
                  split_ifs
                  ring
                · have hbj' : b j = !d j := by
                    cases hb' : b j <;> cases hd' : d j <;> simp_all
                  have hA : ¬(∀ k ∈ I', b k = d k) := fun h => hbj (h1.mp h)
                  have hB : ∀ k ∈ I', b k = Function.update d j (!d j) k := h2.mpr hbj'
                  split_ifs
                  ring
              · have hn1 : ¬(∀ k ∈ I', b k = d k) := fun h =>
                  hk (fun k hk' => h k (Finset.mem_of_mem_erase hk'))
                have hn2 : ¬(∀ k ∈ I', b k = Function.update d j (!d j) k) := fun h =>
                  hk (fun k hk' => by
                    have hne : k ≠ j := (Finset.mem_erase.mp hk').1
                    simpa [Function.update_of_ne hne] using h k (Finset.mem_of_mem_erase hk'))
                split_ifs
                ring
            have herase : (I'.erase j).card ≤ r := by
              rw [Finset.card_erase_of_mem hj, heq]
              omega
            have hz := hmarg' (I'.erase j) herase d
            omega
          have hflip_set : ∀ (S : Finset J), S ⊆ I' → ∀ d : J → Bool,
              M (fun j => if j ∈ S then !d j else d j) = (-1 : Int) ^ S.card * M d := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro _ d
              simp
            | insert a S ha ih =>
              intro hsub d
              have haI : a ∈ I' := hsub (Finset.mem_insert_self a S)
              have hsub' : S ⊆ I' := Finset.Subset.trans (Finset.subset_insert a S) hsub
              have hupd : (fun j => if j ∈ insert a S then !d j else d j) =
                  Function.update (fun j => if j ∈ S then !d j else d j) a
                    (!(fun j => if j ∈ S then !d j else d j) a) := by
                ext j
                by_cases hja : j = a
                · subst hja; simp [ha]
                · simp [hja]
              rw [hupd, hflip a haI, ih hsub' d, Finset.card_insert_of_notMem ha, pow_succ]
              ring
          have hfull := hflip_set I' (Finset.Subset.refl _) c'
          rw [heq] at hfull
          have hpow : (-1 : Int) ^ (r + 1) = -1 := by
            have hodd : Odd (r + 1) := by
              rw [Nat.odd_iff]
              omega
            exact hodd.neg_one_pow
          rw [hpow, neg_one_mul] at hfull
          have hsym : M (fun j => if j ∈ I' then !c' j else c' j) = M c' := by
            have heq1 : M (fun j => if j ∈ I' then !c' j else c' j) = M (fun j => !c' j) := by
              dsimp [M]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hiff : (∀ j ∈ I', b j = if j ∈ I' then !c' j else c' j) ↔ (∀ j ∈ I', b j = !c' j) := by
                constructor <;> intro h j hj <;> simpa [hj] using h j hj
              simp [hiff]
            rw [heq1]
            dsimp [M]
            let notEquiv : (J → Bool) ≃ (J → Bool) :=
              { toFun := fun b j => !b j
                invFun := fun b j => !b j
                left_inv := fun b => funext fun j => Bool.not_not (b j)
                right_inv := fun b => funext fun j => Bool.not_not (b j) }
            refine Fintype.sum_equiv notEquiv _ _ fun b => ?_
            have hiff : (∀ j ∈ I', b j = !c' j) ↔ (∀ j ∈ I', (!b j) = c' j) := by
              constructor <;> intro h j hj <;> have hj' := h j hj <;> revert hj' <;> cases b j <;> cases c' j <;> simp
            dsimp [notEquiv]
            rw [heven']
            split_ifs <;> simp_all
          change M c' = 0
          omega
      have hlow := min_l1_of_vanish_marginals (r + 1) δ' hne' hmarg_succ
      rw [hsum_eq] at hlow
      have hle : 3 * 2 ^ r ≤ 2 ^ (r + 1 + 1) := by
        rw [pow_succ, pow_succ]
        omega
      exact hle.trans hlow

lemma dblHist_eq_of_marginals_eq {k t m r : Nat} (hr : 0 < r) (ht : t < k)
    (hmk : r = k ∨ m < price r) {A B : Mat (t + 1) m}
    (hmarg : ∀ I : Finset (Fin (t + 1)), I.card ≤ r → ∀ c : Fin (t + 1) → Fin 3,
      (∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then dblHist A w else 0) =
      (∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then dblHist B w else 0)) :
    dblHist A = dblHist B := by
  by_cases hne : ∃ w, (dblHist A w : Int) - (dblHist B w : Int) ≠ 0
  · exfalso
    rcases hmk with rfl | hlt
    · obtain ⟨w, hw⟩ := hne
      have hcard : (Finset.univ : Finset (Fin (t + 1))).card ≤ r := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hm := hmarg Finset.univ hcard w
      have hsum : ∀ M : Mat (t + 1) m,
          (∑ w' : Fin (t + 1) → Fin 3,
            if ∀ i ∈ (Finset.univ : Finset (Fin (t + 1))), w' i = w i then dblHist M w' else 0) =
          dblHist M w := by
        intro M
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hne'
          have hn : ¬(∀ i ∈ (Finset.univ : Finset (Fin (t + 1))), w' i = w i) := fun h =>
            hne' (funext fun i => h i (Finset.mem_univ i))
          rw [ite_eq_right (fun h => absurd h hn)]
        · intro h
          exact absurd (Finset.mem_univ w) h
      rw [hsum A, hsum B] at hm
      omega
    · let δ : (Fin (t + 1) → Fin 3) → Int := fun w => (dblHist A w : Int) - (dblHist B w : Int)
      have heven : ∀ w, δ (-w) = δ w := fun w => by simp [δ, dblHist_neg]
      have hmarg_δ : ∀ I : Finset (Fin (t + 1)), I.card ≤ r → ∀ c : Fin (t + 1) → Fin 3,
          (∑ w, if ∀ i ∈ I, w i = c i then δ w else 0) = 0 := by
        intro I hI c
        have hm := hmarg I hI c
        have hsum : ∀ M : Mat (t + 1) m,
            (∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then (dblHist M w : Int) else 0) =
            ((∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then dblHist M w else 0 : Nat) : Int) := by
          intro M; push_cast; rfl
        have hsub : (∑ w, if ∀ i ∈ I, w i = c i then δ w else 0) =
            (∑ w, if ∀ i ∈ I, w i = c i then (dblHist A w : Int) else 0) -
            (∑ w, if ∀ i ∈ I, w i = c i then (dblHist B w : Int) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp [δ]
        rw [hsub, hsum A, hsum B, hm, sub_self]
      have hlow := even_ternary_l1_lower hr δ hne heven hmarg_δ
      have hup : ∑ w : Fin (t + 1) → Fin 3, (δ w).natAbs ≤ 4 * m := by
        have hpt : ∀ w, (δ w).natAbs ≤ dblHist A w + dblHist B w := by
          intro w
          dsimp [δ]
          omega
        calc ∑ w, (δ w).natAbs ≤ ∑ w, (dblHist A w + dblHist B w) := Finset.sum_le_sum fun w _ => hpt w
          _ = (∑ w, dblHist A w) + (∑ w, dblHist B w) := Finset.sum_add_distrib
          _ = 2 * m + 2 * m := by rw [dblHist_sum, dblHist_sum]
          _ = 4 * m := by omega
      omega
  · push Not at hne
    funext w
    have := hne w
    omega

def suppSet {t m : Nat} (P : Mat t m) : Finset (Fin t → Fin 3) :=
  Finset.univ.filter (fun v => ∃ j : Fin m, col P j = v ∨ col P j = -v)

lemma suppSet_card_le {t m : Nat} (P : Mat t m) : (suppSet P).card ≤ 2 * m := by
  have hsub : suppSet P ⊆ Finset.univ.image (col P) ∪ Finset.univ.image (fun j => -col P j) := by
    intro v hv
    simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hj | hj⟩ := hv
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hj, neg_neg]⟩)
  calc (suppSet P).card ≤ (Finset.univ.image (col P) ∪ Finset.univ.image (fun j => -col P j)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (col P)).card + (Finset.univ.image (fun j => -col P j)).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * m := by simp; omega

lemma suppSet_neg {t m : Nat} (P : Mat t m) {v : Fin t → Fin 3} :
    -v ∈ suppSet P ↔ v ∈ suppSet P := by
  simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg, or_comm]

lemma suppSet_mem_of_dblHist_eq {t m : Nat} {P Q : Mat t m} (h : dblHist P = dblHist Q)
    (j : Fin m) : col Q j ∈ suppSet P := by
  have hpos : 0 < dblHist P (col Q j) := by
    rw [congrFun h (col Q j)]
    unfold dblHist
    have hm : j ∈ Finset.univ.filter (fun j' : Fin m => col Q j' = col Q j) := by simp
    have hc := Finset.card_pos.mpr ⟨j, hm⟩
    omega
  unfold dblHist at hpos
  simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.pos_iff_ne_zero.mp hpos with hnz
  by_cases h1 : (Finset.univ.filter (fun j' : Fin m => col P j' = col Q j)).card = 0
  · have h2 : 0 < (Finset.univ.filter (fun j' : Fin m => col P j' = -col Q j)).card := by omega
    obtain ⟨j', hj'⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact ⟨j', Or.inr hj'⟩
  · have h2 : 0 < (Finset.univ.filter (fun j' : Fin m => col P j' = col Q j)).card :=
      Nat.pos_iff_ne_zero.mpr h1
    obtain ⟨j', hj'⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    exact ⟨j', Or.inl hj'⟩

def extSet {t m : Nat} (P : Mat t m) : Finset (Fin (t + 1) → Fin 3) :=
  Finset.univ.filter (fun w => (fun i : Fin t => w i.castSucc) ∈ suppSet P)

lemma extSet_card_le {t m : Nat} (P : Mat t m) : (extSet P).card ≤ 6 * m := by
  let f : (Fin (t + 1) → Fin 3) → (Fin t → Fin 3) × Fin 3 :=
    fun w => (fun i : Fin t => w i.castSucc, w (Fin.last t))
  have hinj : Function.Injective f := by
    intro w₁ w₂ h
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact congrArg Prod.snd h
    · intro j; exact congrFun (congrArg Prod.fst h) j
  have hsub : (extSet P).image f ⊆ (suppSet P) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩
  calc (extSet P).card = ((extSet P).image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((suppSet P) ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hsub
    _ = (suppSet P).card * 3 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 * m) * 3 := Nat.mul_le_mul_right 3 (suppSet_card_le P)
    _ = 6 * m := by omega

lemma dblHist_zero_outside_extSet {t m : Nat} {P : Mat t m} {Q : Mat (t + 1) m}
    (hQ : ∀ j : Fin m, (fun i : Fin t => Q i.castSucc j) ∈ suppSet P)
    {w : Fin (t + 1) → Fin 3} (hw : w ∉ extSet P) : dblHist Q w = 0 := by
  unfold dblHist
  have h1 : Finset.univ.filter (fun j : Fin m => col Q j = w) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hcj
    apply hw
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, ← hcj]
    exact hQ j
  have h2 : Finset.univ.filter (fun j : Fin m => col Q j = -w) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hcj
    apply hw
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← suppSet_neg P]
    have hneg : -(fun i : Fin t => w i.castSucc) = fun i : Fin t => Q i.castSucc j := by
      funext i
      exact (congrFun hcj i.castSucc).symm
    rw [hneg]
    exact hQ j
  rw [h1, h2]
  simp

def Cyl (t r : Nat) : Finset (Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)) :=
  Finset.univ.filter (fun p => p.1.card ≤ r)

def cylVec {t : Nat} (U : Finset (Fin (t + 1) → Fin 3))
    (p : Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)) : {w // w ∈ U} → Rat :=
  fun w => if ∀ i ∈ p.1, w.1 i = p.2 i then 1 else 0

lemma exists_cyl_basis {t : Nat} (U : Finset (Fin (t + 1) → Fin 3)) (r : Nat) :
    ∃ B : Finset (Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)),
      B ⊆ Cyl t r ∧ B.card ≤ U.card ∧
      ∀ p ∈ Cyl t r, cylVec U p ∈ Submodule.span Rat (B.image (cylVec U) : Set ({w // w ∈ U} → Rat)) := by
  let Good := Finset.univ.filter (fun B : Finset (Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)) =>
    B ⊆ Cyl t r ∧
    ∀ p ∈ Cyl t r, cylVec U p ∈ Submodule.span Rat (B.image (cylVec U) : Set ({w // w ∈ U} → Rat)))
  have hGood : Good.Nonempty := by
    refine ⟨Cyl t r, ?_⟩
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.Subset.refl _, fun p hp => Submodule.subset_span ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image Good Finset.card hGood
  simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hBmem
  have hli : LinearIndependent Rat (fun b : B => cylVec U b.1) := by
    by_contra hdep
    obtain ⟨g, hsum, b₀, hb₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    have hmem_erase : cylVec U b₀.1 ∈
        Submodule.span Rat ((B.erase b₀.1).image (cylVec U) : Set ({w // w ∈ U} → Rat)) := by
      have hsub : cylVec U b₀.1 =
          ∑ b ∈ Finset.univ.erase b₀, (-(g b / g b₀)) • cylVec U b.1 := by
        have h0 : g b₀ • cylVec U b₀.1 + ∑ b ∈ Finset.univ.erase b₀, g b • cylVec U b.1 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at hsum
          exact hsum
        have h1 : g b₀ • cylVec U b₀.1 = - ∑ b ∈ Finset.univ.erase b₀, g b • cylVec U b.1 :=
          eq_neg_of_add_eq_zero_left h0
        have h2 := congrArg (fun v => (g b₀)⁻¹ • v) h1
        rw [smul_smul, inv_mul_cancel₀ hb₀, one_smul, smul_neg] at h2
        rw [h2, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← neg_smul, smul_smul]
        congr 1
        ring
      rw [hsub]
      refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b.1, ?_, rfl⟩)
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩
    have hspan_le : Submodule.span Rat (B.image (cylVec U) : Set ({w // w ∈ U} → Rat)) ≤
        Submodule.span Rat ((B.erase b₀.1).image (cylVec U) : Set ({w // w ∈ U} → Rat)) := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      by_cases hbeq : b = b₀.1
      · rwa [hbeq]
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbeq, hb⟩, rfl⟩))
    have hBe_good : B.erase b₀.1 ∈ Good := by
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hBmem.1, fun p hp => hspan_le (hBmem.2 p hp)⟩
    have hle := hBmin (B.erase b₀.1) hBe_good
    have hlt := Finset.card_erase_lt_of_mem b₀.2
    omega
  have hcard : B.card ≤ U.card := by
    have h1 := LinearIndependent.fintype_card_le_finrank hli
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at h1
    exact h1
  exact ⟨B, hBmem.1, hcard, hBmem.2⟩

lemma span_annihilate {t : Nat} (U : Finset (Fin (t + 1) → Fin 3))
    (B : Finset (Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)))
    (δ : {w // w ∈ U} → Rat)
    (hB : ∀ b ∈ B, ∑ w : {w // w ∈ U}, δ w * cylVec U b w = 0)
    {v : {w // w ∈ U} → Rat}
    (hv : v ∈ Submodule.span Rat (B.image (cylVec U) : Set ({w // w ∈ U} → Rat))) :
    ∑ w : {w // w ∈ U}, δ w * v w = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hB b hb
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul a x _ ihx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ihx, mul_zero]

noncomputable def basisFinset {t m : Nat} (P : Mat t m) (r : Nat) :
    Finset (Finset (Fin (t + 1)) × (Fin (t + 1) → Fin 3)) :=
  Classical.choose (exists_cyl_basis (extSet P) r)

lemma basisFinset_spec {t m : Nat} (P : Mat t m) (r : Nat) :
    basisFinset P r ⊆ Cyl t r ∧ (basisFinset P r).card ≤ (extSet P).card ∧
    ∀ p ∈ Cyl t r, cylVec (extSet P) p ∈
      Submodule.span Rat ((basisFinset P r).image (cylVec (extSet P)) :
        Set ({w // w ∈ extSet P} → Rat)) :=
  Classical.choose_spec (exists_cyl_basis (extSet P) r)

noncomputable def mkProbe {k t : Nat} (ht : t < k) (I : Finset (Fin (t + 1)))
    (q2 : I → Fin 3) : Finset (Fin k) × (Fin k → Fin 3) :=
  (I.map (Fin.castLEEmb (Nat.succ_le_of_lt ht)),
   fun i => if h : i.val < t + 1 then
     (if hi : ⟨i.val, h⟩ ∈ I then q2 ⟨⟨i.val, h⟩, hi⟩ else 0) else 0)

noncomputable def askOf (k m r t : Nat) (ht : t < k) (P : Mat t m) :
    List (Finset (Fin k) × (Fin k → Fin 3)) :=
  (basisFinset P r).toList.flatMap (fun p =>
    (Finset.univ : Finset (p.1 → Fin 3)).toList.map (mkProbe ht p.1))

lemma askOf_length_le {k m r t : Nat} (ht : t < k) (P : Mat t m) :
    (askOf k m r t ht P).length ≤ 6 * m * 3 ^ r := by
  have hspec := basisFinset_spec P r
  unfold askOf
  rw [List.length_flatMap]
  have hitem : ∀ p ∈ (basisFinset P r).toList,
      ((Finset.univ : Finset (p.1 → Fin 3)).toList.map (mkProbe ht p.1)).length ≤ 3 ^ r := by
    intro p hp
    rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
    have hpCyl : p ∈ Cyl t r := hspec.1 (Finset.mem_toList.mp hp)
    simp only [Cyl, Finset.mem_filter, Finset.mem_univ, true_and] at hpCyl
    exact Nat.pow_le_pow_right (by omega) hpCyl
  have hsum : ((basisFinset P r).toList.map (fun p =>
      ((Finset.univ : Finset (p.1 → Fin 3)).toList.map (mkProbe ht p.1)).length)).sum ≤
      (basisFinset P r).toList.length * 3 ^ r := by
    clear hspec
    generalize hl : (basisFinset P r).toList = l at hitem ⊢
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hitem a (by simp)
      have hl := ih (fun p hp => hitem p (by simp [hp]))
      nlinarith
  have hcard : (basisFinset P r).toList.length ≤ 6 * m := by
    rw [Finset.length_toList]
    exact hspec.2.1.trans (extSet_card_le P)
  exact hsum.trans (Nat.mul_le_mul_right _ hcard)

lemma askOf_mem_spec {k m r t : Nat} (ht : t < k) (P : Mat t m)
    {q : Finset (Fin k) × (Fin k → Fin 3)} (hq : q ∈ askOf k m r t ht P) :
    q.1.card ≤ r ∧ ∀ i ∈ q.1, i.val ≤ t := by
  have hspec := basisFinset_spec P r
  unfold askOf at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, hp, hqm⟩ := hq
  rw [List.mem_map] at hqm
  obtain ⟨q2, _, rfl⟩ := hqm
  have hpCyl : p ∈ Cyl t r := hspec.1 (Finset.mem_toList.mp hp)
  simp only [Cyl, Finset.mem_filter, Finset.mem_univ, true_and] at hpCyl
  refine ⟨?_, ?_⟩
  · simp [mkProbe, hpCyl]
  · intro i hi
    simp only [mkProbe, Finset.mem_map, Fin.castLEEmb_apply] at hi
    obtain ⟨j, _, rfl⟩ := hi
    exact Nat.lt_succ_iff.mp j.isLt

def readPinFn {k m : Nat} (A : Mat k m) (q : Finset (Fin k) × (Fin k → Fin 3)) : Nat :=
  (Finset.univ.filter (fun s : Fin m → Bool =>
    ∀ i ∈ q.1, (∑ j : Fin m, if s j then A i j else -A i j) = q.2 i)).card

def padMat {k t m : Nat} (Q : Mat (t + 1) m) : Mat k m :=
  fun i j => if h : i.val < t + 1 then Q ⟨i.val, h⟩ j else 0

def truncMat {k t m : Nat} (ht : t ≤ k) (A : Mat k m) : Mat t m :=
  fun i j => A (i.castLE ht) j

lemma readPinFn_mkProbe {k t m : Nat} (ht : t < k) (A : Mat k m)
    (I : Finset (Fin (t + 1))) (q2 : I → Fin 3) :
    readPinFn A (mkProbe ht I q2) = readPinSub (truncMat (Nat.succ_le_of_lt ht) A) I q2 := by
  unfold readPinFn readPinSub
  congr 1
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mkProbe, truncMat]
  constructor
  · intro h i
    have hi : i.1.castLE (Nat.succ_le_of_lt ht) ∈ I.map (Fin.castLEEmb (Nat.succ_le_of_lt ht)) :=
      Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩
    have h1 := h _ hi
    split_ifs at h1 with ha hb
    · exact h1
    · exact absurd i.2 hb
    · exact absurd i.1.isLt ha
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    split_ifs with ha hb
    · exact h ⟨j, hj⟩
    · exact absurd hj hb
    · exact absurd j.isLt ha

lemma truncMat_padMat {k t m : Nat} (ht : t < k) (Q : Mat (t + 1) m) :
    truncMat (Nat.succ_le_of_lt ht) (padMat Q : Mat k m) = Q := by
  funext i j
  dsimp [truncMat, padMat]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

noncomputable def nextMat (k m r t : Nat) (ht : t < k) (P : Mat t m) (resp : List Nat) :
    Mat (t + 1) m :=
  if h : ∃ Q : Mat (t + 1) m,
      (∀ j : Fin m, (fun i : Fin t => Q i.castSucc j) ∈ suppSet P) ∧
      (askOf k m r t ht P).map (readPinFn (padMat Q)) = resp
  then Classical.choose h
  else fun _ _ => 0

lemma nextMat_spec {k m r t : Nat} (hr : 0 < r) (ht : t < k) (hmk : r = k ∨ m < price r)
    (A : Mat k m) (P : Mat t m) (hP : dblHist P = dblHist (truncMat ht.le A)) :
    dblHist (nextMat k m r t ht P ((askOf k m r t ht P).map (readPinFn A))) =
      dblHist (truncMat (Nat.succ_le_of_lt ht) A) := by
  let A' : Mat (t + 1) m := truncMat (Nat.succ_le_of_lt ht) A
  have hA_supp : ∀ j : Fin m, (fun i : Fin t => A' i.castSucc j) ∈ suppSet P := by
    intro j
    exact suppSet_mem_of_dblHist_eq hP j
  have hA_resp : (askOf k m r t ht P).map (readPinFn (padMat A')) =
      (askOf k m r t ht P).map (readPinFn A) := by
    refine List.map_congr_left fun q hq => ?_
    unfold askOf at hq
    rw [List.mem_flatMap] at hq
    obtain ⟨p, _, hqm⟩ := hq
    rw [List.mem_map] at hqm
    obtain ⟨q2, _, rfl⟩ := hqm
    rw [readPinFn_mkProbe ht (padMat A') p.1 q2, readPinFn_mkProbe ht A p.1 q2, truncMat_padMat ht A']
  have hex : ∃ Q : Mat (t + 1) m,
      (∀ j : Fin m, (fun i : Fin t => Q i.castSucc j) ∈ suppSet P) ∧
      (askOf k m r t ht P).map (readPinFn (padMat Q)) = (askOf k m r t ht P).map (readPinFn A) :=
    ⟨A', hA_supp, hA_resp⟩
  have hQ_eq : nextMat k m r t ht P ((askOf k m r t ht P).map (readPinFn A)) = Classical.choose hex := by
    unfold nextMat
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hQ_eq]
  set Q := Classical.choose hex
  have hQ_spec := Classical.choose_spec hex
  have hbasis_marg : ∀ p ∈ basisFinset P r,
      (∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ p.1, w i = p.2 i then dblHist Q w else 0) =
      (∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ p.1, w i = p.2 i then dblHist A' w else 0) := by
    intro p hp
    refine marginal_eq_of_readPinSub_eq (fun q2 => ?_) p.2
    have hmem : mkProbe ht p.1 q2 ∈ askOf k m r t ht P := by
      unfold askOf
      exact List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr hp,
        List.mem_map.mpr ⟨q2, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩
    have hidx : ∀ {α β : Type} (f g : α → β) (l : List α),
        l.map f = l.map g → ∀ x ∈ l, f x = g x := by
      intro α β f g l hl x hx
      induction l with
      | nil => simp at hx
      | cons a l ih =>
        simp only [List.map_cons, List.cons.injEq] at hl
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl.1
        · exact ih hl.2 hx'
    have hq_eq := hidx (readPinFn (padMat Q)) (readPinFn A) (askOf k m r t ht P)
      hQ_spec.2 (mkProbe ht p.1 q2) hmem
    rw [readPinFn_mkProbe ht (padMat Q) p.1 q2, truncMat_padMat ht Q,
      readPinFn_mkProbe ht A p.1 q2] at hq_eq
    exact hq_eq
  let δ : {w // w ∈ extSet P} → Rat := fun w => (dblHist Q w.1 : Rat) - (dblHist A' w.1 : Rat)
  have hδ_basis : ∀ b ∈ basisFinset P r,
      ∑ w : {w // w ∈ extSet P}, δ w * cylVec (extSet P) b w = 0 := by
    intro b hb
    have hm := hbasis_marg b hb
    have hsum_sub : ∀ M : Mat (t + 1) m,
        (∀ j : Fin m, (fun i : Fin t => M i.castSucc j) ∈ suppSet P) →
        (∑ w : {w // w ∈ extSet P}, (dblHist M w.1 : Rat) * cylVec (extSet P) b w) =
        ((∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ b.1, w i = b.2 i then dblHist M w else 0 : Nat) : Rat) := by
      intro M hM
      have hmul_ite : ∀ w : {w // w ∈ extSet P},
          (dblHist M w.1 : Rat) * cylVec (extSet P) b w =
          if ∀ i ∈ b.1, w.1 i = b.2 i then (dblHist M w.1 : Rat) else 0 := by
        intro w; dsimp [cylVec]; split_ifs <;> simp
      simp_rw [hmul_ite]
      rw [Finset.sum_coe_sort (extSet P) (fun w => if ∀ i ∈ b.1, w i = b.2 i then (dblHist M w : Rat) else 0)]
      have hext : (∑ w ∈ extSet P, if ∀ i ∈ b.1, w i = b.2 i then (dblHist M w : Rat) else 0) =
          ∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ b.1, w i = b.2 i then (dblHist M w : Rat) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        have hz := dblHist_zero_outside_extSet hM hw
        split_ifs <;> simp [hz]
      rw [hext]
      push_cast
      rfl
    have hsplit : (∑ w : {w // w ∈ extSet P}, δ w * cylVec (extSet P) b w) =
        (∑ w : {w // w ∈ extSet P}, (dblHist Q w.1 : Rat) * cylVec (extSet P) b w) -
        (∑ w : {w // w ∈ extSet P}, (dblHist A' w.1 : Rat) * cylVec (extSet P) b w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [δ]; ring
    rw [hsplit, hsum_sub Q hQ_spec.1, hsum_sub A' hA_supp, hm, sub_self]
  have hspec := basisFinset_spec P r
  refine dblHist_eq_of_marginals_eq hr ht hmk fun I hI c => ?_
  have hpCyl : (I, c) ∈ Cyl t r := by simp [Cyl, hI]
  have hann := span_annihilate (extSet P) (basisFinset P r) δ hδ_basis (hspec.2.2 (I, c) hpCyl)
  have hsum_sub2 : ∀ M : Mat (t + 1) m,
      (∀ j : Fin m, (fun i : Fin t => M i.castSucc j) ∈ suppSet P) →
      (∑ w : {w // w ∈ extSet P}, (dblHist M w.1 : Rat) * cylVec (extSet P) (I, c) w) =
      ((∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then dblHist M w else 0 : Nat) : Rat) := by
    intro M hM
    have hmul_ite : ∀ w : {w // w ∈ extSet P},
        (dblHist M w.1 : Rat) * cylVec (extSet P) (I, c) w =
        if ∀ i ∈ I, w.1 i = c i then (dblHist M w.1 : Rat) else 0 := by
      intro w; dsimp [cylVec]; split_ifs <;> simp
    simp_rw [hmul_ite]
    rw [Finset.sum_coe_sort (extSet P) (fun w => if ∀ i ∈ I, w i = c i then (dblHist M w : Rat) else 0)]
    have hext : (∑ w ∈ extSet P, if ∀ i ∈ I, w i = c i then (dblHist M w : Rat) else 0) =
        ∑ w : Fin (t + 1) → Fin 3, if ∀ i ∈ I, w i = c i then (dblHist M w : Rat) else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hz := dblHist_zero_outside_extSet hM hw
      split_ifs <;> simp [hz]
    rw [hext]
    push_cast
    rfl
  have hsplit : (∑ w : {w // w ∈ extSet P}, δ w * cylVec (extSet P) (I, c) w) =
      (∑ w : {w // w ∈ extSet P}, (dblHist Q w.1 : Rat) * cylVec (extSet P) (I, c) w) -
      (∑ w : {w // w ∈ extSet P}, (dblHist A' w.1 : Rat) * cylVec (extSet P) (I, c) w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp [δ]; ring
  rw [hsplit, hsum_sub2 Q hQ_spec.1, hsum_sub2 A' hA_supp] at hann
  exact (Nat.cast_inj (R := Rat)).mp (sub_eq_zero.mp hann)

noncomputable def recover (k m r : Nat) : (t : Nat) → List (List Nat) → Mat t m
  | 0, _ => fun i => Fin.elim0 i
  | t + 1, h =>
    if ht : t < k then
      nextMat k m r t ht (recover k m r t h) (h.getD t [])
    else fun _ _ => 0

lemma recover_congr (k m r : Nat) :
    ∀ (t : Nat) (h₁ h₂ : List (List Nat)),
      (∀ s < t, h₁.getD s [] = h₂.getD s []) →
      recover k m r t h₁ = recover k m r t h₂
  | 0, _, _, _ => rfl
  | t + 1, h₁, h₂, heq => by
    unfold recover
    split_ifs with ht
    · rw [recover_congr k m r t h₁ h₂ (fun s hs => heq s (Nat.lt_succ_of_lt hs)),
        heq t (Nat.lt_succ_self t)]
    · rfl

noncomputable def askProto (k m r : Nat) (h : List (List Nat)) :
    List (Finset (Fin k) × (Fin k → Fin 3)) :=
  if ht : h.length < k then
    askOf k m r h.length ht (recover k m r h.length h)
  else []

def runProto {k m : Nat} (ask : List (List Nat) → List (Finset (Fin k) × (Fin k → Fin 3)))
    (A : Mat k m) (t : Nat) : List (List Nat) :=
  (List.range t).foldl (fun h _ => h ++ [(ask h).map (readPinFn A)]) []

lemma runProto_succ {k m : Nat} (ask : List (List Nat) → List (Finset (Fin k) × (Fin k → Fin 3)))
    (A : Mat k m) (t : Nat) :
    runProto ask A (t + 1) = runProto ask A t ++ [(ask (runProto ask A t)).map (readPinFn A)] := by
  unfold runProto
  rw [List.range_succ, List.foldl_append]
  rfl

lemma runProto_length {k m : Nat} (ask : List (List Nat) → List (Finset (Fin k) × (Fin k → Fin 3)))
    (A : Mat k m) : ∀ t : Nat, (runProto ask A t).length = t
  | 0 => rfl
  | t + 1 => by
    rw [runProto_succ, List.length_append, runProto_length ask A t]
    simp

lemma recover_invariant {k m r : Nat} (hr : 0 < r) (hmk : r = k ∨ m < price r) (A : Mat k m) :
    ∀ (t : Nat) (ht : t ≤ k),
      dblHist (recover k m r t (runProto (askProto k m r) A t)) = dblHist (truncMat ht A)
  | 0, _ => by
    funext w
    have hw : w = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    subst hw
    unfold dblHist col
    congr 1
  | t + 1, htk => by
    have ht : t < k := htk
    have ih := recover_invariant hr hmk A t ht.le
    have hrec : recover k m r t (runProto (askProto k m r) A (t + 1)) =
        recover k m r t (runProto (askProto k m r) A t) := by
      refine recover_congr k m r t _ _ fun s hs => ?_
      rw [runProto_succ]
      have hsl : s < (runProto (askProto k m r) A t).length := by
        rw [runProto_length]; exact hs
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hsl]
    have hget : (runProto (askProto k m r) A (t + 1)).getD t [] =
        (askOf k m r t ht (recover k m r t (runProto (askProto k m r) A t))).map (readPinFn A) := by
      rw [runProto_succ]
      have hlen : (runProto (askProto k m r) A t).length = t := runProto_length _ _ _
      have heq_get : (runProto (askProto k m r) A t ++
          [(askProto k m r (runProto (askProto k m r) A t)).map (readPinFn A)]).getD t [] =
          (askProto k m r (runProto (askProto k m r) A t)).map (readPinFn A) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [heq_get]
      have hlt : (runProto (askProto k m r) A t).length < k := by rw [hlen]; exact ht
      have hask : askProto k m r (runProto (askProto k m r) A t) =
          askOf k m r (runProto (askProto k m r) A t).length hlt
            (recover k m r (runProto (askProto k m r) A t).length (runProto (askProto k m r) A t)) := by
        unfold askProto
        exact dite_eq_left_of_eq_true (eq_true hlt)
      have hlen_ask : ∀ (n : Nat) (hn : n < k), n = t →
          askOf k m r n hn (recover k m r n (runProto (askProto k m r) A t)) =
          askOf k m r t ht (recover k m r t (runProto (askProto k m r) A t)) := by
        rintro n hn rfl; rfl
      rw [hask, hlen_ask _ hlt hlen]
    have hstep : recover k m r (t + 1) (runProto (askProto k m r) A (t + 1)) =
        nextMat k m r t ht (recover k m r t (runProto (askProto k m r) A t))
          ((askOf k m r t ht (recover k m r t (runProto (askProto k m r) A t))).map (readPinFn A)) := by
      have hrec_eq : recover k m r (t + 1) (runProto (askProto k m r) A (t + 1)) =
          nextMat k m r t ht (recover k m r t (runProto (askProto k m r) A (t + 1)))
            ((runProto (askProto k m r) A (t + 1)).getD t []) := by
        change (if ht' : t < k then nextMat k m r t ht' (recover k m r t (runProto (askProto k m r) A (t + 1)))
            ((runProto (askProto k m r) A (t + 1)).getD t []) else fun _ _ => 0) = _
        exact dite_eq_left_of_eq_true (eq_true ht)
      rw [hrec_eq, hrec, hget]
    rw [hstep]
    exact nextMat_spec hr ht hmk A _ ih

end PEqualNP.Outside.L_lib_1854_aux

theorem PEqualNP.Outside.L_lib_1854 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m r : Nat),
  let price := fun (b : Nat) =>
    if b = 0 then 1 else if b % 2 = 1 then 2^(b-1) else 3*2^(b-2)
  0 < r → r ≤ k → price (r-1) ≤ m → (r = k ∨ m < price r) →
  let Mat := Fin k → Fin m → Fin 3
  let Probe := Finset (Fin k) × (Fin k → Fin 3)
  let readPin := fun (A : Mat) (q : Probe) =>
    (Finset.univ.filter (fun s : Fin m → Bool =>
      ∀ i ∈ q.1, (∑ j : Fin m, if s j then A i j else -A i j) = q.2 i)).card
  let History := List (List Nat)
  let run := fun (ask : History → List Probe) (A : Mat) =>
    (List.range k).foldl (fun h _ => h ++ [(ask h).map (readPin A)]) ([] : History)
  6*m*3^r ≤ 96*m^3 ∧
  ∃ (ask : History → List Probe) (decode : History → Mat),
    (∀ h, (ask h).length ≤ 6*m*3^r ∧ ∀ q ∈ ask h, q.1.card ≤ r ∧
      ∀ i ∈ q.1, i.val ≤ h.length) ∧
    ∀ A : Mat, ∃ (π : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
      ∀ i j, decode (run ask A) i j = if keep j then A i (π j) else -A i (π j) := by
  intro k m r price hr hrk hpm hmk Mat Probe readPin History run
  have hprice_eq : ∀ b, price b = PEqualNP.Outside.L_lib_1854_aux.price b := by
    intro b
    dsimp [price, PEqualNP.Outside.L_lib_1854_aux.price]
    split_ifs <;> rfl
  have hpm' : PEqualNP.Outside.L_lib_1854_aux.price (r - 1) ≤ m := by
    simpa [hprice_eq] using hpm
  have hmk' : r = k ∨ m < PEqualNP.Outside.L_lib_1854_aux.price r := by
    simpa [hprice_eq] using hmk
  refine ⟨PEqualNP.Outside.L_lib_1854_aux.arith_bound hr hpm', ?_⟩
  refine ⟨PEqualNP.Outside.L_lib_1854_aux.askProto k m r,
    fun h => PEqualNP.Outside.L_lib_1854_aux.recover k m r k h, ?_, ?_⟩
  · intro h
    unfold PEqualNP.Outside.L_lib_1854_aux.askProto
    split_ifs with ht
    · exact ⟨PEqualNP.Outside.L_lib_1854_aux.askOf_length_le ht _,
        fun q hq => PEqualNP.Outside.L_lib_1854_aux.askOf_mem_spec ht _ hq⟩
    · simp
  · intro A
    have hrun : run (PEqualNP.Outside.L_lib_1854_aux.askProto k m r) A =
        PEqualNP.Outside.L_lib_1854_aux.runProto
          (PEqualNP.Outside.L_lib_1854_aux.askProto k m r) A k := by
      unfold run PEqualNP.Outside.L_lib_1854_aux.runProto
      congr 1
      funext h _
      congr 2
      refine List.map_congr_left fun q _ => ?_
      dsimp only [readPin, PEqualNP.Outside.L_lib_1854_aux.readPinFn]
      have hcard : ∀ (f₁ f₂ : Fintype (Fin m → Bool)) (p₁ p₂ : (Fin m → Bool) → Prop)
          (d₁ : DecidablePred p₁) (d₂ : DecidablePred p₂), (∀ s, p₁ s ↔ p₂ s) →
          (@Finset.filter (Fin m → Bool) p₁ d₁ (@Finset.univ (Fin m → Bool) f₁)).card =
          (@Finset.filter (Fin m → Bool) p₂ d₂ (@Finset.univ (Fin m → Bool) f₂)).card := by
        intro f₁ f₂ p₁ p₂ d₁ d₂ h
        rw [Subsingleton.elim f₁ f₂]
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h s
      refine hcard _ _ _ _ _ _ fun s => ?_
      refine forall₂_congr fun i _ => ?_
      have hsum_eq : (∑ j : Fin m, @ite (Fin 3) (s j = true) (Classical.propDecidable _) (A i j) (-A i j)) =
          (∑ j : Fin m, @ite (Fin 3) (s j = true) (instDecidableEqBool _ _) (A i j) (-A i j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      rw [hsum_eq]
    have hinv := PEqualNP.Outside.L_lib_1854_aux.recover_invariant hr hmk' A k (le_refl k)
    have htrunc : PEqualNP.Outside.L_lib_1854_aux.truncMat (le_refl k) A = A := by
      funext i j
      rfl
    rw [htrunc] at hinv
    rw [hrun]
    obtain ⟨π, keep, hrec⟩ := PEqualNP.Outside.L_lib_1854_aux.eq_of_dblHist_eq hinv
    refine ⟨π, keep, fun i j => ?_⟩
    convert hrec i j
