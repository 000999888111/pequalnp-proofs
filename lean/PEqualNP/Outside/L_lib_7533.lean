import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7533_aux

def G0 : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun _ _ => 1

def G1 : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun a b => if b - a = 2 ∨ b - a = 3 then (-1 : ZMod 3) else 1

def Lmat : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, _ => 1
    | 1, 0 => 2
    | 1, 2 => 1
    | 2, 1 => 2
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 1 => 2
    | 3, 2 => 1
    | 3, 3 => 2
    | _, _ => 0

def Linv : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | _, 0 => 1
    | 0, 1 => 1
    | 0, 3 => 1
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 1 => 2
    | 2, 3 => 1
    | 3, 2 => 2
    | 3, 3 => 2
    | _, _ => 0

def Rmat : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 2
    | 0, 3 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 0 => 1
    | 2, 1 => 2
    | 2, 2 => 1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 1 => 2
    | 3, 2 => 2
    | 3, 3 => 2
    | _, _ => 0

def Rinv : Matrix (ZMod 4) (ZMod 4) (ZMod 3) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, _ => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 2
    | 1, 3 => 2
    | 2, 0 => 2
    | 2, 1 => 1
    | 2, 2 => 1
    | 2, 3 => 2
    | 3, 0 => 1
    | 3, 1 => 2
    | 3, 2 => 1
    | 3, 3 => 2
    | _, _ => 0

def D0 (c : ZMod 4) : ZMod 3 := if c = 0 then 1 else 0
def D1 (c : ZMod 4) : ZMod 3 := if c = 1 ∨ c = 2 then 1 else 0

lemma L_mul_Linv : Lmat * Linv = 1 := by decide
lemma Linv_mul_L : Linv * Lmat = 1 := by decide
lemma R_mul_Rinv : Rmat * Rinv = 1 := by decide
lemma Rinv_mul_R : Rinv * Rmat = 1 := by decide

lemma diag_G0 : ∀ i j : ZMod 4, (Lmat * G0 * Rmat) i j = if i = j then D0 i else 0 := by decide
lemma diag_G1 : ∀ i j : ZMod 4, (Lmat * G1 * Rmat) i j = if i = j then D1 i else 0 := by decide

def kronFun {N : ℕ} (A : Fin N → Matrix (ZMod 4) (ZMod 4) (ZMod 3)) :
    Matrix (Fin N → ZMod 4) (Fin N → ZMod 4) (ZMod 3) :=
  Matrix.of fun a b => ∏ i : Fin N, A i (a i) (b i)

lemma kronFun_mul {N : ℕ} (A B : Fin N → Matrix (ZMod 4) (ZMod 4) (ZMod 3)) :
    kronFun A * kronFun B = kronFun (fun i => A i * B i) := by
  ext a b
  simp only [Matrix.mul_apply, kronFun, Matrix.of_apply]
  have h : (∑ x : Fin N → ZMod 4, (∏ i : Fin N, A i (a i) (x i)) * (∏ i : Fin N, B i (x i) (b i))) =
      ∑ x : Fin N → ZMod 4, ∏ i : Fin N, (A i (a i) (x i) * B i (x i) (b i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [h]
  exact (Fintype.prod_sum (fun i j => A i (a i) j * B i j (b i))).symm

lemma kronFun_one {N : ℕ} : kronFun (fun _ : Fin N => (1 : Matrix (ZMod 4) (ZMod 4) (ZMod 3))) = 1 := by
  ext a b
  simp only [kronFun, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ i : Fin N, a i ≠ b i := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma kron_L_inv (N : ℕ) :
    kronFun (fun _ : Fin N => Lmat) * kronFun (fun _ : Fin N => Linv) = 1 ∧
    kronFun (fun _ : Fin N => Linv) * kronFun (fun _ : Fin N => Lmat) = 1 := by
  constructor
  · rw [kronFun_mul]
    simp only [L_mul_Linv]
    exact kronFun_one
  · rw [kronFun_mul]
    simp only [Linv_mul_L]
    exact kronFun_one

lemma kron_R_inv (N : ℕ) :
    kronFun (fun _ : Fin N => Rmat) * kronFun (fun _ : Fin N => Rinv) = 1 ∧
    kronFun (fun _ : Fin N => Rinv) * kronFun (fun _ : Fin N => Rmat) = 1 := by
  constructor
  · rw [kronFun_mul]
    simp only [R_mul_Rinv]
    exact kronFun_one
  · rw [kronFun_mul]
    simp only [Rinv_mul_R]
    exact kronFun_one

def sgn (b : Bool) : ZMod 3 := if b = true then (-1 : ZMod 3) else 1

lemma sgn_mul (a b : Bool) : sgn a * sgn b = if a = b then 1 else (-1 : ZMod 3) := by
  cases a <;> cases b <;> decide

lemma walsh_orth {N : ℕ} (z y : Fin N → Bool) :
    (∑ S : Finset (Fin N), (∏ i ∈ S, sgn (z i)) * (∏ i ∈ S, sgn (y i))) =
      if z = y then (2 : ZMod 3) ^ N else 0 := by
  have h1 : (∑ S : Finset (Fin N), (∏ i ∈ S, sgn (z i)) * (∏ i ∈ S, sgn (y i))) =
      ∑ S : Finset (Fin N), ∏ i ∈ S, (if z i = y i then (1 : ZMod 3) else (-1 : ZMod 3)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => sgn_mul (z i) (y i)
  rw [h1]
  have h2 : (∑ S : Finset (Fin N), ∏ i ∈ S, (if z i = y i then (1 : ZMod 3) else (-1 : ZMod 3))) =
      ∏ i : Fin N, ((if z i = y i then (1 : ZMod 3) else (-1 : ZMod 3)) + 1) := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Finset (Fin N))) = Finset.powerset Finset.univ := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  rw [h2]
  by_cases hzy : z = y
  · subst hzy
    simp only [if_true]
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    simp [h11]
  · rw [if_neg hzy]
    have hex : ∃ i : Fin N, z i ≠ y i := by
      by_contra hall
      push_neg at hall
      exact hzy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [if_neg hi]
    decide

lemma two_pow_sq (N : ℕ) : (2 : ZMod 3) ^ N * (2 : ZMod 3) ^ N = 1 := by
  rw [← mul_pow]
  have h4 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [h4, one_pow]

lemma walsh_expand {N : ℕ} (f : (Fin N → Bool) → ZMod 3) (y : Fin N → Bool) :
    f y = (2 : ZMod 3) ^ N *
      ∑ S : Finset (Fin N),
        (∑ z : Fin N → Bool, f z * ∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i) := by
  have hswap : (∑ S : Finset (Fin N), (∑ z : Fin N → Bool, f z * ∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i)) =
      ∑ z : Fin N → Bool, f z * (∑ S : Finset (Fin N), (∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i)) := by
    trans ∑ S : Finset (Fin N), ∑ z : Fin N → Bool, f z * ((∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i))
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
  rw [hswap]
  have hinner : (∑ z : Fin N → Bool, f z * (∑ S : Finset (Fin N), (∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i))) =
      f y * (2 : ZMod 3) ^ N := by
    have : ∀ z : Fin N → Bool,
        f z * (∑ S : Finset (Fin N), (∏ i ∈ S, sgn (z i)) * ∏ i ∈ S, sgn (y i)) =
          if z = y then f y * (2 : ZMod 3) ^ N else 0 := by
      intro z
      rw [walsh_orth z y]
      split_ifs with h
      · subst h; rfl
      · simp
    simp [this]
  rw [hinner]
  calc f y = f y * 1 := (mul_one _).symm
    _ = f y * ((2 : ZMod 3) ^ N * (2 : ZMod 3) ^ N) := by rw [two_pow_sq]
    _ = (2 : ZMod 3) ^ N * (f y * (2 : ZMod 3) ^ N) := by ring

def suppOf {N : ℕ} (c : Fin N → ZMod 4) : Finset (Fin N) :=
  Finset.univ.filter fun i => c i = 1 ∨ c i = 2

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x
  decide

lemma diag_prod_eval {N : ℕ} (S : Finset (Fin N)) (a b : Fin N → ZMod 4) :
    (∏ i : Fin N, if a i = b i then (if i ∈ S then D1 (a i) else D0 (a i)) else 0) =
      if a = b ∧ (∀ i, a i ≠ 3) ∧ S = suppOf a then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [if_true, true_and]
    by_cases hcond : (∀ i, a i ≠ 3) ∧ S = suppOf a
    · rw [if_pos hcond]
      refine Finset.prod_eq_one fun i _ => ?_
      have h3 := hcond.1 i
      have hS := hcond.2
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        rw [hS, suppOf, Finset.mem_filter] at hi
        simp [D1, hi.2]
      · rw [if_neg hi]
        rw [hS, suppOf, Finset.mem_filter] at hi
        have h0 : a i = 0 := by
          rcases zmod4_cases (a i) with h | h | h | h
          · exact h
          · exact absurd ⟨Finset.mem_univ i, Or.inl h⟩ hi
          · exact absurd ⟨Finset.mem_univ i, Or.inr h⟩ hi
          · exact absurd h h3
        simp [D0, h0]
    · rw [if_neg hcond]
      by_cases h3 : ∀ i, a i ≠ 3
      · have hne : S ≠ suppOf a := fun hs => hcond ⟨h3, hs⟩
        have hex : ∃ i : Fin N, (i ∈ S ∧ ¬ (a i = 1 ∨ a i = 2)) ∨ (i ∉ S ∧ (a i = 1 ∨ a i = 2)) := by
          by_contra hall
          push_neg at hall
          apply hne
          ext i
          simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi; exact (hall i).1 hi
          · intro h12; by_contra hni
            have hno := (hall i).2 hni
            rcases h12 with h1 | h2
            · exact hno.1 h1
            · exact hno.2 h2
        rcases hex with ⟨i, ⟨hi, hno⟩ | ⟨hni, h12⟩⟩
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, D1, hno])
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [if_neg hni]
          have hne0 : a i ≠ 0 := by rcases h12 with h | h <;> rw [h] <;> decide
          simp [D0, hne0]
      · push_neg at h3
        rcases h3 with ⟨i, hi3⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases hi : i ∈ S
        · rw [if_pos hi, hi3]; decide
        · rw [if_neg hi, hi3]; decide
  · rw [if_neg (fun h => hab h.1)]
    have hex : ∃ i : Fin N, a i ≠ b i := by
      by_contra hall; push_neg at hall; exact hab (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma rank_mul_left_unit {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (U Uinv A : Matrix n n K) (h1 : U * Uinv = 1) (h2 : Uinv * U = 1) :
    (U * A).rank = A.rank := by
  have hle1 : (U * A).rank ≤ A.rank := Matrix.rank_mul_le_right U A
  have hle2 : A.rank ≤ (U * A).rank := by
    have hEq : A = Uinv * (U * A) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    conv_lhs => rw [hEq]
    exact Matrix.rank_mul_le_right Uinv (U * A)
  exact le_antisymm hle1 hle2

lemma rank_mul_right_unit {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (A V Vinv : Matrix n n K) (h1 : V * Vinv = 1) (h2 : Vinv * V = 1) :
    (A * V).rank = A.rank := by
  have hle1 : (A * V).rank ≤ A.rank := Matrix.rank_mul_le_left A V
  have hle2 : A.rank ≤ (A * V).rank := by
    have hEq : A = (A * V) * Vinv := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    conv_lhs => rw [hEq]
    exact Matrix.rank_mul_le_left (A * V) Vinv
  exact le_antisymm hle1 hle2

lemma rank_diagonal_card {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [DecidableEq K] (d : n → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
  unfold Matrix.rank
  have hrange : LinearMap.range (Matrix.diagonal d).mulVecLin =
      Submodule.span K (Set.range fun i : {i : n // d i ≠ 0} => Pi.single (M := fun _ => K) i.val (1 : K)) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hy : (Matrix.diagonal d).mulVecLin x =
          ∑ i ∈ Finset.univ.filter (fun i => d i ≠ 0), (d i * x i) • Pi.single (M := fun _ => K) i (1 : K) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        by_cases hj : d j ≠ 0
        · simp [hj]
        · push_neg at hj; simp [hj]
      rw [hy]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro y ⟨⟨i, hi⟩, rfl⟩
      refine ⟨Pi.single (M := fun _ => K) i (d i)⁻¹, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp [hi]
      · simp [hij]
  rw [hrange]
  have hli : LinearIndependent K (fun i : {i : n // d i ≠ 0} => Pi.single (M := fun _ => K) i.val (1 : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun f => f i.val) hg
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_apply] at h0
    have hsum : (∑ j : {i : n // d i ≠ 0}, g j * if i.val = j.val then 1 else 0) = g i := by
      have : ∀ j : {i : n // d i ≠ 0}, (g j * if i.val = j.val then 1 else 0) = if j = i then g i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hne : i.val ≠ j.val := fun he => hji (Subtype.ext he.symm)
          simp [hji, hne]
      simp [this]
    rw [hsum] at h0
    exact h0
  rw [finrank_span_eq_card hli, Fintype.card_subtype]

lemma fiber_card {N : ℕ} (S : Finset (Fin N)) :
    (Finset.univ.filter fun c : Fin N → ZMod 4 => (∀ i, c i ≠ 3) ∧ suppOf c = S).card = 2 ^ S.card := by
  let toB : {c : Fin N → ZMod 4 // (∀ i, c i ≠ 3) ∧ suppOf c = S} → (S → Bool) :=
    fun c i => decide (c.val i.val = 1)
  let ofB : (S → Bool) → {c : Fin N → ZMod 4 // (∀ i, c i ≠ 3) ∧ suppOf c = S} :=
    fun b => ⟨fun i => if h : i ∈ S then (if b ⟨i, h⟩ then 1 else 2) else 0, by
      constructor
      · intro i
        by_cases h : i ∈ S
        · simp only [dif_pos h]
          cases b ⟨i, h⟩ <;> decide
        · simp only [dif_neg h]
          decide
      · ext i
        simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S
        · simp only [dif_pos hi]
          refine ⟨fun _ => hi, fun _ => ?_⟩
          cases b ⟨i, hi⟩ <;> decide
        · simp only [dif_neg hi]
          refine ⟨fun h => ?_, fun h => absurd h hi⟩
          exfalso
          revert h
          decide⟩
  have hbij : Function.Bijective toB := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofB, ?_, ?_⟩
    · intro c
      ext i
      simp only [ofB, toB]
      by_cases hi : i ∈ S
      · simp only [dif_pos hi]
        have h12 : c.val i = 1 ∨ c.val i = 2 := by
          have := c.prop.2
          rw [← this, suppOf, Finset.mem_filter] at hi
          exact hi.2
        rcases h12 with h1 | h2
        · simp [h1]
        · have h21 : (2 : ZMod 4) ≠ 1 := by decide
          simp [h2, h21]
      · simp only [dif_neg hi]
        have hno : ¬ (c.val i = 1 ∨ c.val i = 2) := by
          intro h12
          apply hi
          rw [← c.prop.2, suppOf, Finset.mem_filter]
          exact ⟨Finset.mem_univ i, h12⟩
        have h3 := c.prop.1 i
        rcases zmod4_cases (c.val i) with hci | hci | hci | hci
        · exact hci.symm
        · exact absurd (Or.inl hci) hno
        · exact absurd (Or.inr hci) hno
        · exact absurd hci h3
    · intro b
      ext ⟨i, hi⟩
      simp only [toB, ofB, dif_pos hi]
      cases b ⟨i, hi⟩ <;> decide
  have hcard : Fintype.card {c : Fin N → ZMod 4 // (∀ i, c i ≠ 3) ∧ suppOf c = S} = Fintype.card (S → Bool) :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_subtype] at hcard
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard

end PEqualNP.Outside.L_lib_7533_aux

theorem PEqualNP.Outside.L_lib_7533 :
∀ (N : ℕ) (f : (Fin N → Bool) → ZMod 3),
  let M : Matrix (Fin N → ZMod 4) (Fin N → ZMod 4) (ZMod 3) :=
    Matrix.of fun a b => f (fun i => decide (b i - a i = 2 ∨ b i - a i = 3))
  let fHat : Finset (Fin N) → ZMod 3 :=
    fun S => Finset.univ.sum (fun z : Fin N → Bool =>
      f z * S.prod (fun i => if z i = true then (-1 : ZMod 3) else 1))
  M.rank = (Finset.univ.filter (fun S : Finset (Fin N) => fHat S ≠ 0)).sum (fun S => 2 ^ S.card) := by
  intro N f M fHat
  open PEqualNP.Outside.L_lib_7533_aux in
  let UL := kronFun (fun _ : Fin N => Lmat)
  let UR := kronFun (fun _ : Fin N => Rmat)
  let d : (Fin N → ZMod 4) → ZMod 3 :=
    fun c => if ∀ i, c i ≠ 3 then (2 : ZMod 3) ^ N * fHat (suppOf c) else 0
  have hM_decomp : M = (2 : ZMod 3) ^ N •
      ∑ S : Finset (Fin N), fHat S • kronFun (fun i => if i ∈ S then G1 else G0) := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, kronFun]
    rw [walsh_expand f (fun i => decide (b i - a i = 2 ∨ b i - a i = 3))]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    have hprod : (∏ i ∈ S, sgn (decide (b i - a i = 2 ∨ b i - a i = 3))) =
        ∏ i : Fin N, (if i ∈ S then G1 else G0) (a i) (b i) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_pos hi]
        simp only [G1, Matrix.of_apply, sgn, decide_eq_true_eq]
      · intro i _ hni
        rw [if_neg hni]
        rfl
    exact hprod
  have hdiag : UL * M * UR = Matrix.diagonal d := by
    rw [hM_decomp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
    have hterm : ∀ S : Finset (Fin N),
        (UL * (fHat S • kronFun (fun i => if i ∈ S then G1 else G0)) * UR) a b =
          fHat S * (if a = b ∧ (∀ i, a i ≠ 3) ∧ S = suppOf a then 1 else 0) := by
      intro S
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      dsimp only [UL, UR]
      rw [kronFun_mul, kronFun_mul, kronFun, Matrix.of_apply]
      have hent : ∀ i : Fin N, (Lmat * (if i ∈ S then G1 else G0) * Rmat) (a i) (b i) =
          if a i = b i then (if i ∈ S then D1 (a i) else D0 (a i)) else 0 := by
        intro i
        by_cases hi : i ∈ S
        · rw [if_pos hi, if_pos hi]; exact diag_G1 (a i) (b i)
        · rw [if_neg hi, if_neg hi]; exact diag_G0 (a i) (b i)
      simp only [hent]
      exact diag_prod_eval S a b
    simp only [hterm]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      dsimp only [d]
      by_cases h3 : ∀ i, a i ≠ 3
      · rw [if_pos h3]
        congr 1
        have : ∀ S : Finset (Fin N),
            fHat S * (if a = a ∧ (∀ i, a i ≠ 3) ∧ S = suppOf a then 1 else 0) =
              if S = suppOf a then fHat (suppOf a) else 0 := by
          intro S
          by_cases hS : S = suppOf a
          · subst hS; simp [h3]
          · simp [hS]
        rw [Finset.sum_congr rfl fun S _ => this S]
        simp
      · rw [if_neg h3]
        simp [h3]
    · rw [if_neg hab]
      simp [hab]
  have hrank_eq : M.rank = (UL * M * UR).rank := by
    have hL := kron_L_inv N
    have hR := kron_R_inv N
    rw [rank_mul_right_unit (UL * M) UR (kronFun (fun _ => Rinv)) hR.1 hR.2]
    rw [rank_mul_left_unit UL (kronFun (fun _ => Linv)) M hL.1 hL.2]
  rw [hrank_eq, hdiag, rank_diagonal_card]
  have h2ne : (2 : ZMod 3) ^ N ≠ 0 := pow_ne_zero N (by decide)
  have hfilt : (Finset.univ.filter fun c : Fin N → ZMod 4 => d c ≠ 0) =
      Finset.univ.filter fun c : Fin N → ZMod 4 => (∀ i, c i ≠ 3) ∧ fHat (suppOf c) ≠ 0 := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, d]
    by_cases h3 : ∀ i, c i ≠ 3
    · simp [h3, mul_ne_zero_iff, h2ne]
    · simp [h3]
  rw [hfilt]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := suppOf)
    (t := Finset.univ.filter fun S : Finset (Fin N) => fHat S ≠ 0)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS_ne : fHat S ≠ 0 := (Finset.mem_filter.mp hS).2
    have hfib : (Finset.univ.filter fun c : Fin N → ZMod 4 => (∀ i, c i ≠ 3) ∧ fHat (suppOf c) ≠ 0).filter
        (fun c => suppOf c = S) =
        Finset.univ.filter fun c : Fin N → ZMod 4 => (∀ i, c i ≠ 3) ∧ suppOf c = S := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h3, _⟩, hEq⟩; exact ⟨h3, hEq⟩
      · rintro ⟨h3, hEq⟩; exact ⟨⟨h3, hEq ▸ hS_ne⟩, hEq⟩
    rw [hfib, fiber_card S]
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.2
