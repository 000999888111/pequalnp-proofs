import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3030_aux

open BigOperators

abbrev B := ZMod 2
abbrev C := Fin 3

def sgn (x : B) : ℝ := if x = 0 then 1 else -1

theorem bit_cases : ∀ x : B, x = 0 ∨ x = 1 := by decide +kernel

theorem sgn_add (x y : B) : sgn (x+y) = sgn x * sgn y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [sgn, show (1 : B) ≠ 0 by decide, show (1+1 : B) = 0 by decide]

theorem sgn_sq (x : B) : sgn x ^ 2 = 1 := by unfold sgn; split <;> norm_num

theorem sgn_abs (x : B) : |sgn x| = 1 := by unfold sgn; split <;> norm_num

theorem sgn_sum {A : Type} (s : Finset A) (f : A → B) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, sgn_add, ih]

section Fourier

variable {A : Type} [Fintype A]

def dot (x y : A → B) := ∑ i, x i * y i

theorem dot_comm (x y : A → B) : dot x y = dot y x := by simp [dot, mul_comm]

theorem dot_add (x y z : A → B) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (x y z : A → B) : dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm, dot_add, dot_comm y x, dot_comm z x]

def phase (a x : A → B) := sgn (dot a x)

theorem phase_add (a b x : A → B) : phase (a+b) x = phase a x * phase b x := by
  simp only [phase, dot_add, sgn_add]

omit [Fintype A] in
theorem char2 (a : A → B) : a+a = 0 := by
  ext i
  change a i + a i = 0
  rcases bit_cases (a i) with h | h <;> rw [h] <;> decide

theorem phase_zero (x : A → B) : phase 0 x = 1 := by simp [phase, dot, sgn]

noncomputable def cubeCard (A : Type) [Fintype A] : ℝ := 2 ^ Fintype.card A

variable [DecidableEq A]

theorem cube_count : Fintype.card (A → B) = 2 ^ Fintype.card A := by
  simp [B, ZMod.card]

omit [DecidableEq A] in
theorem cube_pos : 0 < cubeCard A := by unfold cubeCard; positivity

theorem phase_sum (a : A → B) :
    ∑ x : A → B, phase a x = if a = 0 then cubeCard A else 0 := by
  classical
  by_cases z : a = 0
  · subst a
    simp [phase_zero, cubeCard]
  rw [ite_eq_right z]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra no
    push Not at no
    exact z (funext no)
  let e (j : A) : B := if i=j then 1 else 0
  have one : dot a e = 1 := by
    have ai : a i = 1 := (bit_cases (a i)).resolve_left hi
    simp [dot, e, mul_ite, ai]
  let τ : Equiv.Perm (A → B) :=
    { toFun := fun x => x+e
      invFun := fun x => x+e
      left_inv := fun _ => by simp [add_assoc, char2 e]
      right_inv := fun _ => by simp [add_assoc, char2 e] }
  have h : (∑ x : A → B, phase a x) = ∑ x : A → B, phase a (x+e) :=
    (Fintype.sum_equiv τ (fun x => phase a (x+e)) (phase a) (fun _ => rfl)).symm
  have th (x : A → B) : phase a (x+e) = -phase a x := by
    simp only [phase, dot_add_right, one, sgn_add]
    have h : sgn 1 = -1 := by simp [sgn, show (1 : B) ≠ 0 by decide]
    rw [h, mul_neg_one]
  rw [show (∑ x : A → B, phase a (x+e)) = -(∑ x : A → B, phase a x) by
    simp only [th, Finset.sum_neg_distrib]] at h
  linarith

theorem phase_orth (x y : A → B) :
    ∑ a : A → B, phase a x * phase a y = if x=y then cubeCard A else 0 := by
  classical
  have eq : x+y=0 ↔ x=y := by
    constructor
    · intro h
      calc
        x = (x+y)+y := by simp [add_assoc, char2 y]
        _ = y := by simp [h]
    · rintro rfl
      exact char2 x
  calc
    _ = ∑ a, phase (x+y) a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [phase, dot_add, dot_comm a x, dot_comm a y, sgn_add]
    _ = _ := by simp only [phase_sum, eq]

noncomputable def coeff (f : (A → B) → ℝ) (a : A → B) :=
  (∑ y, f y * phase a y) / cubeCard A

theorem reconstruct (f : (A → B) → ℝ) (x : A → B) :
    ∑ a, coeff f a * phase a x = f x := by
  classical
  calc
    _ = (∑ a : A → B, ∑ y : A → B, f y * (phase a y * phase a x)) / cubeCard A := by
      simp only [coeff, Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
    _ = (∑ y : A → B, ∑ a : A → B, f y * (phase a y * phase a x)) / cubeCard A := by
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [← Finset.mul_sum, phase_orth, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [mul_div_cancel_right₀ _ (ne_of_gt cube_pos)]

theorem parseval (f : (A → B) → ℝ) (unit : ∀ x, f x ^ 2 = 1) :
    ∑ a, coeff f a ^ 2 = 1 := by
  classical
  have pair (a : A → B) : coeff f a ^ 2 =
      (∑ x : A → B, f x * (coeff f a * phase a x)) / cubeCard A := by
    calc
      _ = coeff f a * coeff f a := pow_two _
      _ = ((∑ x, f x * phase a x) * coeff f a) / cubeCard A := div_mul_eq_mul_div _ _ _
      _ = _ := by
        rw [Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
  calc
    _ = (∑ x : A → B, ∑ a : A → B, f x * (coeff f a * phase a x)) / cubeCard A := by
      simp only [pair, Finset.sum_div]
      rw [Finset.sum_comm]
    _ = (∑ x, f x ^ 2) / cubeCard A := by
      simp only [← Finset.mul_sum, reconstruct, pow_two]
    _ = _ := by
      simp [unit, cubeCard]

theorem small_coeff (f : (A → B) → ℝ) (unit : ∀ x, f x ^ 2 = 1) :
    ∑ a, |coeff f a| ≤ Real.sqrt (cubeCard A) := by
  classical
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (A → B))
    (fun _ => (1 : ℝ)) (fun a => |coeff f a|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    sq_abs, parseval f unit, cube_count, Nat.cast_pow, Nat.cast_ofNat] at cs
  have eq : (Real.sqrt (cubeCard A)) ^ 2 = cubeCard A := Real.sq_sqrt (le_of_lt cube_pos)
  have nonneg : 0 ≤ ∑ a, |coeff f a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nonneg' := Real.sqrt_nonneg (cubeCard A)
  unfold cubeCard at eq nonneg' ⊢
  nlinarith

end Fourier

structure Aff (E : Type) where
  lin : E → B
  bias : B

def Aff.eval {E : Type} [Fintype E] (a : Aff E) (x : E → B) : B := dot a.lin x + a.bias

def combine {E I : Type} [Fintype E] (edge : E → B) (idx : Finset I) (b : B) (a : I → Aff E) : Aff E :=
  ⟨edge + ∑ i ∈ idx, (a i).lin, b+∑ i ∈ idx, (a i).bias⟩

theorem dot_sum {E I : Type} [Fintype E] (s : Finset I) (f : I → E → B) (x : E → B) :
    dot (∑ i ∈ s, f i) x = ∑ i ∈ s, dot (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dot_add, ih]

theorem eval_combine {E I : Type} [Fintype E] (edge : E → B) (idx : Finset I) (b : B)
    (a : I → Aff E) (x : E → B) :
    (combine edge idx b a).eval x = dot edge x + (∑ i ∈ idx, (a i).eval x) + b := by
  simp only [combine, Aff.eval, dot_add, dot_sum, Finset.sum_add_distrib]
  abel

def digit (b : Bool) : B := if b then 1 else 0

theorem digit_inj : Function.Injective digit := by
  intro a b
  cases a <;> cases b <;> decide

theorem digit_and (a b : Bool) : digit (a && b) = digit a * digit b := by
  cases a <;> cases b <;> decide

theorem digit_dec (n : Nat) : digit (decide (n%2=1)) = (n : B) := by
  have e : (n : B) = ((n%2 : Nat) : B) := (ZMod.natCast_mod n 2).symm
  by_cases h : n%2=1
  · simp [digit, h, e]
  · have z : n%2=0 := by omega
    simp [digit, e, z]

section Circuits

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev Wire (E : Type) (g : Nat) := Finset E × Finset (Fin g) × Bool

def data (D : Finset E) (e : E) := digit (decide (e∈D))

def form {g : Nat} (w : Wire E g) (a : Fin g → Aff E) : Aff E :=
  combine (data w.1) w.2.1 (digit w.2.2) a

def sig {g : Nat} (D : Finset E) (z : Fin g → Bool) (w : Wire E g) : Bool :=
  decide (((w.1 ∩ D).card + (w.2.1.filter (fun i => z i = true)).card + w.2.2.toNat) % 2 = 1)

theorem dot_data (K D : Finset E) : dot (data K) (data D) = ((K∩D).card : B) := by
  have h (e : E) : data K e * data D e = if e∈K∩D then 1 else 0 := by
    by_cases hk : e∈K <;> by_cases hd : e∈D <;> simp [data, digit, hk, hd]
  simp only [dot, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

theorem digit_sum {I : Type} (s : Finset I) (f : I → Bool) :
    (∑ i ∈ s, digit (f i)) = ((s.filter (fun i => f i = true)).card : B) := by
  simp only [digit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem eval_form {g : Nat} (D : Finset E) (z : Fin g → Bool) (w : Wire E g) (a : Fin g → Aff E)
    (h : ∀ i ∈ w.2.1, (a i).eval (data D) = digit (z i)) :
    (form w a).eval (data D) = digit (sig D z w) := by
  have hs : (∑ i ∈ w.2.1, (a i).eval (data D)) = ∑ i ∈ w.2.1, digit (z i) :=
    Finset.sum_congr rfl h
  have bi (b : Bool) : digit b = (b.toNat : B) := by cases b <;> decide
  rw [form, eval_combine, hs, dot_data, digit_sum, bi w.2.2, sig, digit_dec]
  push_cast
  rfl

def pass {g : Nat} (gate : Fin g → Bool → Wire E g) (z : Finset E → Fin g → Bool)
    (path : Fin g → Bool) (D : Finset E) (n : Nat) :=
  ∀ i : Fin g, i.val < n → sig D (z D) (gate i false) = path i

theorem branch_forms {g : Nat} (gate : Fin g → Bool → Wire E g) (z : Finset E → Fin g → Bool)
    (prior : ∀ i b j, j ∈ (gate i b).2.1 → j < i)
    (rule : ∀ D i, z D i = (sig D (z D) (gate i false) && sig D (z D) (gate i true)))
    (path : Fin g → Bool) (n : Nat) (ng : n ≤ g) :
    ∃ a b : Fin g → Aff E,
      (∀ D, pass gate z path D n ↔ ∀ i : Fin g, i.val < n → (b i).eval (data D) = digit (path i)) ∧
      ∀ D, pass gate z path D n → ∀ i : Fin g, i.val < n → (a i).eval (data D) = digit (z D i) := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨0,0⟩, fun _ => ⟨0,0⟩, fun D => by simp [pass], fun _ _ i h => (Nat.not_lt_zero i.val h).elim⟩
  | succ n ih =>
    obtain ⟨a,b,test,valid⟩ := ih (by omega)
    let k : Fin g := ⟨n,by omega⟩
    let p := form (gate k false) a
    let q := if path k then form (gate k true) a else ⟨0,0⟩
    let aa := Function.update a k q
    let bb := Function.update b k p
    have old (i : Fin g) (hi : i.val < n) : i ≠ k := fun he => by
      have v : i.val = n := congrArg Fin.val he
      omega
    have form_ok (D : Finset E) (hh : pass gate z path D n) (side : Bool) :
        (form (gate k side) a).eval (data D) = digit (sig D (z D) (gate k side)) := by
      apply eval_form
      intro i hi
      exact valid D hh i (prior k side i hi)
    have less (D : Finset E) (h : pass gate z path D (n+1)) : pass gate z path D n :=
      fun i hi => h i (by omega)
    refine ⟨aa, bb, ?_, ?_⟩
    · intro D
      constructor
      · intro hh i hi
        by_cases e : i = k
        · subst i
          simpa [bb, p, hh k (by change n < n+1; omega)] using form_ok D (less D hh) false
        · have lo : i.val < n := by
            have ne : i.val ≠ n := fun h => e (Fin.ext h)
            omega
          simpa [bb, e] using (test D).mp (less D hh) i lo
      · intro h
        have hn : pass gate z path D n := (test D).mpr (fun i hi => by
          simpa [bb, old i hi] using h i (by omega))
        intro i hi
        by_cases lt : i.val < n
        · exact hn i lt
        · have eq : i = k := Fin.ext (by change i.val = n; omega)
          subst i
          have atK := h k (by change n < n+1; omega)
          simpa only [bb, Function.update_self, p, form_ok D hn, digit_inj.eq_iff] using atK
    · intro D h i hi
      by_cases lt : i.val < n
      · simpa [aa, old i lt] using valid D (less D h) i lt
      · have hk : i = k := Fin.ext (by change i.val = n; omega)
        subst i
        have o := h k (by change n < n+1; omega)
        rw [rule D k, o]
        cases bit : path k
        · simp [aa, q, bit, digit, Aff.eval, dot]
        · simpa only [aa, Function.update_self, q, bit, ite_true, Bool.true_and] using
            form_ok D (less D h) true

theorem indicator_sign (x y : B) : (if x=y then (1:ℝ) else 0) = (1+sgn (x+y))/2 := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [sgn, show (1 : B) ≠ 0 by decide, show (1+1 : B) = 0 by decide]

omit [DecidableEq E] in
theorem phase_aff {I : Type} [Fintype I] (a : I → B) (forms : I → Aff E) (x : E → B) :
    phase a (fun i => (forms i).eval x) =
      sgn (∑ i, a i * (forms i).bias) *
        phase (fun e => ∑ i, a i * (forms i).lin e) x := by
  have d : dot (fun e => ∑ i, a i * (forms i).lin e) x = ∑ i, a i * dot (forms i).lin x := by
    unfold dot
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have e : dot a (fun i => (forms i).eval x) =
      (∑ i, a i * dot (forms i).lin x) + ∑ i, a i * (forms i).bias := by
    simp only [dot, Aff.eval, mul_add, Finset.sum_add_distrib]
  simp only [phase, e, d, sgn_add, mul_comm]

noncomputable def mask {I : Type} (s : Finset I) (a : I → Aff E) (b : I → B) (D : Finset E) : ℝ := by
  classical
  exact if ∀ i ∈ s, (a i).eval (data D) = b i then 1 else 0

theorem mask_corr {I : Type} (s : Finset I) (a : I → Aff E) (b : I → B)
    (F : Finset (Finset E)) (judge : Finset E → ℝ) (M : ℝ)
    (base : ∀ y : E → B, |∑ D ∈ F, judge D * phase y (data D)| ≤ M) :
    ∀ y : E → B, |∑ D ∈ F, judge D * mask s a b D * phase y (data D)| ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => intro y; simpa [mask] using base y
  | insert i s hi ih =>
    intro y
    let c := sgn ((a i).bias + b i)
    have key (D : Finset E) : mask (insert i s) a b D =
        mask s a b D * ((1+c*phase (a i).lin (data D))/2) := by
      have ev : sgn ((a i).eval (data D) + b i) = c*phase (a i).lin (data D) := by
        change sgn ((dot (a i).lin (data D)+(a i).bias)+b i) =
          sgn ((a i).bias + b i) * sgn (dot (a i).lin (data D))
        rw [add_assoc, sgn_add, mul_comm]
      rw [← ev, ← indicator_sign]
      by_cases good : ∀ j ∈ s, (a j).eval (data D) = b j <;>
        by_cases eq : (a i).eval (data D) = b i <;>
        simp [mask, eq, good]
    let val (a' : E → B) := ∑ D ∈ F, judge D * mask s a b D * phase a' (data D)
    have exp : (∑ D ∈ F, judge D * mask (insert i s) a b D * phase y (data D)) =
        (val y + c*val ((a i).lin + y))/2 := by
      unfold val
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro D _
      rw [key, phase_add]
      ring
    rw [exp, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := abs_add_le (val y) (c*val ((a i).lin+y))
    have hz : |c|=1 := sgn_abs _
    rw [abs_mul, hz, one_mul] at h
    have h1 := ih y
    have h2 := ih ((a i).lin+y)
    change |val y| ≤ M at h1
    change |val ((a i).lin+y)| ≤ M at h2
    linarith

theorem decoder_corr {g r : Nat} (gate : Fin g → Bool → Wire E g) (z : Finset E → Fin g → Bool)
    (read : Fin r → Wire E g) (out : (Fin r → Bool) → Bool)
    (prior : ∀ i b j, j ∈ (gate i b).2.1 → j < i)
    (rule : ∀ D i, z D i = (sig D (z D) (gate i false) && sig D (z D) (gate i true)))
    (F : Finset (Finset E)) (judge : Finset E → ℝ) {M : ℝ} (nonneg : 0 ≤ M)
    (base : ∀ y : E → B, |∑ D ∈ F, judge D * phase y (data D)| ≤ M) :
    |∑ D ∈ F, judge D * sgn (digit (out (fun j => sig D (z D) (read j))))| ≤
      (2:ℝ)^g * Real.sqrt ((2:ℝ)^r) * M := by
  classical
  let decoder (x : Fin r → B) : ℝ := sgn (digit (out (fun j => decide (x j ≠ 0))))
  let eval (D : Finset E) : ℝ := sgn (digit (out (fun j => sig D (z D) (read j))))
  let part (p : Fin g → Bool) (D : Finset E) : ℝ := if pass gate z p D g then eval D else 0
  have piece (p : Fin g → Bool) :
      |∑ D ∈ F, judge D * part p D| ≤ Real.sqrt ((2:ℝ)^r) * M := by
    obtain ⟨a,b,test,valid⟩ := branch_forms gate z prior rule p g le_rfl
    let forms (j : Fin r) := form (read j) a
    let code (D : Finset E) (j : Fin r) := (forms j).eval (data D)
    have ev (D : Finset E) (h : pass gate z p D g) : decoder (code D) = eval D := by
      have each (j : Fin r) : code D j = digit (sig D (z D) (read j)) := by
        apply eval_form
        intro i _
        exact valid D h i i.isLt
      have bt (q : Bool) : decide (digit q ≠ 0) = q := by cases q <;> decide
      simp only [decoder, each, bt, eval]
    have parts (D : Finset E) :
        part p D = mask Finset.univ b (fun j => digit (p j)) D * decoder (code D) := by
      have h : pass gate z p D g ↔ ∀ i ∈ (Finset.univ : Finset (Fin g)),
          (b i).eval (data D) = digit (p i) := by
        simpa [Fin.isLt] using test D
      by_cases hp : pass gate z p D g
      · simp [part, hp, mask, h.mp hp, ev D hp]
      · dsimp only [part, mask]
        rw [ite_eq_right hp, ite_eq_right (fun q => hp (h.mpr q)), zero_mul]
    let lin (y : Fin r → B) (e : E) := ∑ j, y j * (forms j).lin e
    let k (y : Fin r → B) := coeff decoder y * sgn (∑ j, y j * (forms j).bias)
    let v (y : Fin r → B) := ∑ D ∈ F, judge D * mask Finset.univ b (fun j => digit (p j)) D *
      phase (lin y) (data D)
    have expr (D : Finset E) : part p D = ∑ y, k y *
        (mask Finset.univ b (fun j => digit (p j)) D * phase (lin y) (data D)) := by
      rw [parts, ← reconstruct decoder (code D), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [code, phase_aff, lin, k]
      ring
    have exp : (∑ D ∈ F, judge D * part p D) = ∑ y, k y * v y := by
      simp only [expr, Finset.mul_sum, v, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro D _
      ring
    have coeffL : (∑ y, |coeff decoder y|) ≤ Real.sqrt ((2:ℝ)^r) := by
      simpa only [cubeCard, Fintype.card_fin] using small_coeff decoder (fun _ => sgn_sq _)
    rw [exp]
    calc
      _ ≤ ∑ y, |k y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, |coeff decoder y| * M := by
        apply Finset.sum_le_sum
        intro y _
        simp only [k, abs_mul, sgn_abs, mul_one]
        exact mul_le_mul_of_nonneg_left (mask_corr Finset.univ b _ F judge M base (lin y)) (abs_nonneg _)
      _ = (∑ y, |coeff decoder y|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right coeffL nonneg
  have cover (D : Finset E) : (∑ p : Fin g → Bool, part p D) = eval D := by
    let goal (i : Fin g) := sig D (z D) (gate i false)
    have iff' (p : Fin g → Bool) : pass gate z p D g ↔ p = goal := by
      refine ⟨fun h => funext (fun i => (h i i.isLt).symm), ?_⟩
      rintro rfl i _
      rfl
    simp [part, iff']
  have exp : (∑ D ∈ F, judge D * eval D) =
      ∑ p : Fin g → Bool, ∑ D ∈ F, judge D * part p D := by
    simp only [← Finset.mul_sum, ← Finset.sum_comm (s := F), cover]
  change |∑ D ∈ F, judge D * eval D| ≤ _
  rw [exp]
  calc
    _ ≤ ∑ p : Fin g → Bool, |∑ D ∈ F, judge D * part p D| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin g → Bool, Real.sqrt ((2:ℝ)^r)*M := Finset.sum_le_sum (fun p _ => piece p)
    _ = _ := by simp [mul_assoc]

end Circuits

theorem equiv_card {A X : Type} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
    (same : Fintype.card A = Fintype.card X) :
    Fintype.card (A ≃ X) = (Fintype.card A).factorial := by
  let e := Fintype.equivOfCardEq same
  let bij : (A ≃ X) ≃ Equiv.Perm A :=
    ⟨fun f => f.trans e.symm, fun f => f.trans e,
      fun f => by ext a; simp, fun f => by ext a; simp⟩
  rw [Fintype.card_congr bij, Fintype.card_perm]

noncomputable def eligible {m : Nat} {X : Type} [Fintype X] [DecidableEq X] (cut : Fin m → X → B) :
    Finset ((Fin m × Bool) ≃ X) := by
  classical
  exact Finset.univ.filter (fun f => ∀ j, cut j (f (j,false)) ≠ cut j (f (j,true)))

theorem mem_eligible {m : Nat} {X : Type} [Fintype X] [DecidableEq X] (cut : Fin m → X → B)
    {f : (Fin m × Bool) ≃ X} :
    f ∈ eligible cut ↔ ∀ j, cut j (f (j,false)) ≠ cut j (f (j,true)) := by
  classical
  simp [eligible]

def removePair {X : Type} [Fintype X] [DecidableEq X] (a b : X) := Finset.univ \ ({a,b} : Finset X)

theorem mem_removePair {X : Type} [Fintype X] [DecidableEq X] {a b x : X} :
    x ∈ removePair a b ↔ x ≠ a ∧ x ≠ b := by simp [removePair, not_or]

theorem card_removePair {X : Type} [Fintype X] [DecidableEq X] {a b : X} (ab : a ≠ b) :
    (removePair a b).card = Fintype.card X - 2 := by
  unfold removePair
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [ab]

theorem cut_pairs {X : Type} [Fintype X] [DecidableEq X] (s : Nat) (size : Fintype.card X = 2*s)
    (cut : X → B) :
    (Finset.univ.filter (fun p : X × X => cut p.1 ≠ cut p.2)).card ≤ 2*s^2 := by
  let A := Finset.univ.filter (fun x => cut x = 0)
  let B' := Finset.univ.filter (fun x => cut x ≠ 0)
  have split : A ∪ B' = Finset.univ := by ext x; by_cases h : cut x=0 <;> simp [A,B',h]
  have dis : Disjoint A B' := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
  have sz := Finset.card_union_of_disjoint dis
  rw [split,Finset.card_univ,size] at sz
  have eq : Finset.univ.filter (fun p : X × X => cut p.1 ≠ cut p.2) =
      (A.product B') ∪ (B'.product A) := by
    ext p
    rcases bit_cases (cut p.1) with a | a <;> rcases bit_cases (cut p.2) with b | b <;>
      simp [A,B',a,b, show (1 : B) ≠ 0 by decide]
  rw [eq]
  refine (Finset.card_union_le _ _).trans ?_
  have c1 : (A.product B').card = A.card*B'.card := Finset.card_product _ _
  have c2 : (B'.product A).card = B'.card*A.card := Finset.card_product _ _
  rw [c1,c2]
  have hs : (A.card : ℤ) + B'.card = 2*(s : ℤ) := by exact_mod_cast sz.symm
  have l : (A.card : ℤ) * B'.card + (B'.card : ℤ) * A.card ≤ 2*(s : ℤ)^2 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - (B'.card : ℤ)),
      congrArg (fun z : ℤ => z^2) hs]
  exact_mod_cast l

theorem eligible_bound (m : Nat) {X : Type} [Fintype X] [DecidableEq X]
    (size : Fintype.card X = 2*m) (cut : Fin m → X → B) :
    (eligible cut).card ≤ 2^m * m.factorial^2 := by
  classical
  induction m generalizing X with
  | zero =>
    have h := Finset.card_le_card (Finset.subset_univ (eligible cut))
    have c := equiv_card (A := Fin 0 × Bool) (X := X) (by simp [size])
    simpa [c] using h
  | succ m ih =>
    let S := eligible cut
    let P := Finset.univ.filter (fun p : X × X => cut 0 p.1 ≠ cut 0 p.2)
    let R (p : P) := removePair p.val.1 p.val.2
    let test (p : P) (i : Fin m) (x : R p) := cut i.succ x.val
    let T (p : P) := eligible (test p)
    let first (f : S) : P :=
      ⟨(f.val (0,false), f.val (0,true)), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_eligible cut).mp f.property 0⟩⟩
    have rd (p : P) : p.val.1 ≠ p.val.2 :=
      fun h => (Finset.mem_filter.mp p.property).2 (congrArg (cut 0) h)
    have rsz (p : P) : Fintype.card (R p : Type) = 2*m := by
      rw [Fintype.card_coe, card_removePair (rd p), size]
      omega
    let lower (f : S) (v : Fin m × Bool) : R (first f) :=
      ⟨f.val (v.1.succ, v.2), mem_removePair.mpr
        ⟨fun h => Fin.succ_ne_zero _ (Prod.mk.inj (f.val.injective h)).1,
         fun h => Fin.succ_ne_zero _ (Prod.mk.inj (f.val.injective h)).1⟩⟩
    have ainj (f : S) : Function.Injective (lower f) := by
      rintro ⟨i,b⟩ ⟨j,c⟩ e
      have eq := f.val.injective (congrArg (fun z : R (first f) => z.val) e)
      exact Prod.ext (Fin.succ_inj.mp (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    let eqv (f : S) : (Fin m × Bool) ≃ R (first f) :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨ainj f, by rw [rsz]; simp [Fintype.card_prod, Nat.mul_comm]⟩)
    let conv (f : S) : Σ p : P, (T p : Type) :=
      ⟨first f, eqv f, (mem_eligible (test (first f))).mpr
        (fun i => (mem_eligible cut).mp f.property i.succ)⟩
    have inj : Function.Injective conv := by
      intro f g h
      have fst : first f = first g := congrArg Sigma.fst h
      apply Subtype.ext
      apply Equiv.ext
      rintro ⟨i,b⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have val := congrArg (fun p : P => p.val) fst
        cases b
        · exact congrArg Prod.fst val
        · exact congrArg Prod.snd val
      · have eq : f.val (j.succ,b) = g.val (j.succ,b) :=
          congrArg (fun o : Σ p : P, (T p : Type) => ((o.2.val (j,b)) : X)) h
        exact eq
    have b : S.card ≤ ∑ p : P, (T p).card := by
      simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_le_of_injective conv inj
    calc
      _ ≤ ∑ p : P, (T p).card := b
      _ ≤ ∑ _p : P, 2^m * m.factorial^2 := Finset.sum_le_sum (fun p _ => ih (rsz p) (test p))
      _ = P.card * (2^m * m.factorial^2) := by simp
      _ ≤ 2*(m+1)^2 * (2^m * m.factorial^2) := Nat.mul_le_mul_right _ (cut_pairs _ size (cut 0))
      _ = _ := by rw [pow_succ 2, Nat.factorial_succ]; ring

abbrev V (L : Nat) := Fin (L+1)
abbrev Pos (L : Nat) := Fin 2 × Fin (L+1)
abbrev Gap (L : Nat) := Fin 2 × Fin L
abbrev Site (L : Nat) := V L ⊕ V L
abbrev Edge (L : Nat) := V L × V L

def kind {L : Nat} : Site L → Nat := Sum.elim (fun _ => 0) (fun _ => 1)

def label {L : Nat} : Site L → V L := Sum.elim id id

def link {L : Nat} (a b : Site L) (e : Edge L) : Prop :=
  (a = .inl e.1 ∧ b = .inr e.2) ∨ (a = .inr e.2 ∧ b = .inl e.1)

theorem link_edges {L : Nat} {a b : Site L} {e d : Edge L}
    (h : link a b e) (j : link a b d) : e = d := by
  rcases e with ⟨u,v⟩
  rcases d with ⟨x,y⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [link, Prod.mk.injEq, and_comm] using j

theorem link_ends {L : Nat} {a b p q : Site L} {e : Edge L}
    (h : link a b e) (j : link p q e) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

def parity {L : Nat} (f : Pos L → Site L) : Prop :=
  ∀ j i, kind (f (j,i)) = i.val % 2

def eAt {L : Nat} (f : Pos L → Site L) (a : Gap L) : Edge L :=
  let x := label (f (a.1,a.2.castSucc))
  let y := label (f (a.1,a.2.succ))
  if a.2.val % 2 = 0 then (x,y) else (y,x)

def edges {L : Nat} (f : Pos L → Site L) : Finset (Edge L) :=
  Finset.univ.image (eAt f)

theorem own_link {L : Nat} {f : Pos L → Site L} (h : parity f) (j : Fin 2) (i : Fin L) :
    link (f (j,i.castSucc)) (f (j,i.succ)) (eAt f (j,i)) := by
  have hc := h j i.castSucc
  have hs := h j i.succ
  change kind (f (j,i.castSucc)) = i.val % 2 at hc
  change kind (f (j,i.succ)) = (i.val+1) % 2 at hs
  cases a : f (j,i.castSucc) <;> cases b : f (j,i.succ) <;>
    simp only [a, b, kind, Sum.elim_inl, Sum.elim_inr] at hc hs <;>
    simp [eAt, link, label, a, b, ← hc] <;> omega

theorem edge_inj {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    Function.Injective (eAt f) := by
  rintro ⟨j,i⟩ ⟨k,a⟩ eq
  rcases link_ends (own_link hp j i) (eq ▸ own_link hp k a) with h | h
  · have one := Prod.mk.inj (hf h.1)
    have eq : i = a := Fin.ext (congrArg (fun z : Fin (L+1) => z.val) one.2)
    exact Prod.ext one.1 eq
  · have one := congrArg (fun z : Pos L => z.2.val) (hf h.1)
    have two := congrArg (fun z : Pos L => z.2.val) (hf h.2)
    change i.val = a.val+1 at one
    change i.val+1 = a.val at two
    omega

theorem path_card {L : Nat} {f : Pos L → Site L} (hf : Function.Injective f) (hp : parity f) :
    (edges f).card = 2*L := by
  simp [edges, Finset.card_image_of_injective _ (edge_inj hf hp), Fintype.card_prod]

def terminals {L : Nat} (s l t r : V L) (f : Pos L → Site L) : Prop :=
  f (0,0) = .inl s ∧ f (1,0) = .inl l ∧
    ((f (0,Fin.last L) = .inr t ∧ f (1,Fin.last L) = .inr r) ∨
      (f (0,Fin.last L) = .inr r ∧ f (1,Fin.last L) = .inr t))

noncomputable def family {L : Nat} (s l t r : V L) : Finset (Finset (Edge L)) := by
  classical
  exact Finset.univ.filter (fun D : Finset (Edge L) =>
    D.card = 2*L ∧ ∃ f : Pos L ≃ Site L, terminals s l t r f ∧
      ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e)

theorem parity_of_fit {L : Nat} {s l t r : V L} {f : Pos L → Site L}
    (h : terminals s l t r f) {D : Finset (Edge L)}
    (paths : ∀ (j : Fin 2) (i : Fin L), ∃ e ∈ D, link (f (j,i.castSucc)) (f (j,i.succ)) e) :
    parity f := by
  intro j i
  induction i using Fin.induction with
  | zero =>
    fin_cases j
    · exact congrArg kind h.1
    · exact congrArg kind h.2.1
  | succ i ih =>
    obtain ⟨e, _, hh⟩ := paths j i
    change kind (f (j,i.castSucc)) = i.val % 2 at ih
    change kind (f (j,i.succ)) = (i.val+1) % 2
    rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha] at ih <;> rw [hb] <;>
      simp only [kind, Sum.elim_inl, Sum.elim_inr] at * <;> omega

theorem family_route {L : Nat} {s l t r : V L} {D : Finset (Edge L)}
    (h : D ∈ family s l t r) :
    ∃ f : Pos L ≃ Site L, terminals s l t r f ∧ parity f ∧ D = edges f := by
  classical
  obtain ⟨hcard, f, ends, paths⟩ := (Finset.mem_filter.mp h).2
  have p := parity_of_fit ends paths
  have sub : edges f ⊆ D := by
    intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d, hd, linkd⟩ := paths j i
    exact (link_edges (own_link p j i) linkd).symm ▸ hd
  exact ⟨f, ends, p, (Finset.eq_of_subset_of_card_le sub (by rw [hcard, path_card f.injective p])).symm⟩

theorem route_family {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) : edges f ∈ family s l t r := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, path_card f.injective p, f, h, fun j i => ?_⟩
  exact ⟨eAt f (j,i), Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩, own_link p j i⟩

theorem neighbor {L : Nat} {f : Pos L ≃ Site L} (p : parity f)
    {j : Fin 2} {i : Fin (L+1)} {v : Site L} {e : Edge L}
    (he : e ∈ edges f) (h : link (f (j,i)) v e) :
    ∃ k : Fin L, (i = k.castSucc ∧ v = f (j,k.succ)) ∨
      (i = k.succ ∧ v = f (j,k.castSucc)) := by
  obtain ⟨⟨j', k⟩, _, rfl⟩ := Finset.mem_image.mp he
  rcases link_ends h (own_link p j' k) with hh | hh
  · have ep := Prod.mk.inj (f.injective hh.1)
    exact ⟨k, Or.inl ⟨ep.2, by simpa [ep.1] using hh.2⟩⟩
  · have ep := Prod.mk.inj (f.injective hh.1)
    exact ⟨k, Or.inr ⟨ep.2, by simpa [ep.1] using hh.2⟩⟩

theorem route_unique {L : Nat} {s l t r : V L} {f g : Pos L ≃ Site L}
    (hf : terminals s l t r f) (hg : terminals s l t r g) (pf : parity f) (pg : parity g)
    (eq : edges f = edges g) : f = g := by
  apply Equiv.ext
  rintro ⟨j,i⟩
  have all : ∀ k : Nat, ∀ b : k ≤ L, f (j,⟨k,by omega⟩) = g (j,⟨k,by omega⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        fin_cases j
        · exact hf.1.trans hg.1.symm
        · exact hf.2.1.trans hg.2.1.symm
      | succ k =>
        let u : Fin L := ⟨k, by omega⟩
        have current : f (j,u.castSucc) = g (j,u.castSucc) := ih k (by omega) (by omega)
        have hmem : eAt g (j,u) ∈ edges f := by
          rw [eq]
          exact Finset.mem_image.mpr ⟨(j,u), Finset.mem_univ _, rfl⟩
        have hlink := own_link pg j u
        rw [← current] at hlink
        obtain ⟨a, ha | ha⟩ := neighbor pf hmem hlink
        · have ea : a = u := Fin.ext (congrArg Fin.val ha.1).symm
          exact (ea ▸ ha.2).symm
        · have v : a.val+1 = k := (congrArg Fin.val ha.1).symm
          have prev : f (j,a.castSucc) = g (j,a.castSucc) := ih a.val (by omega) (by omega)
          have ec : u.succ = a.castSucc := (Prod.mk.inj (g.injective (ha.2.trans prev))).2
          have ec' : k+1 = a.val := congrArg Fin.val ec
          omega
  exact all i.val (by have := i.isLt; omega)

def good {L : Nat} (s t : V L) (D : Finset (Edge L)) : Prop :=
  ∃ (c p : C) (left right : V L → C), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

theorem pin_same : ∀ a b c p : C, c ≠ p →
    a ≠ c → b ≠ c → a ≠ p → b ≠ p → a = b := by decide +kernel

theorem alternate : ∀ a b c d : C,
    a ≠ c → b ≠ c → d ≠ c → a ≠ b → (b = d ↔ a ≠ d) := by decide +kernel

theorem reject_path {L : Nat} (odd : L % 2 = 1) {s t : V L}
    {f : Pos L → Site L} (p : parity f)
    (a : f (0,0) = .inl s) (b : f (0,Fin.last L) = .inr t) : ¬ good s t (edges f) := by
  rintro ⟨c, pc, le, ri, ne, ls, rt, used, proper⟩
  let col : Site L → C := Sum.elim le ri
  have avoids (z : Site L) : col z ≠ c := by cases z with
    | inl v => exact (used v).1
    | inr v => exact (used v).2
  have d0 : col (f (0,0)) = le s := by rw [a]; rfl
  have dL : col (f (0,Fin.last L)) = ri t := by rw [b]; rfl
  have equal : col (f (0,Fin.last L)) = col (f (0,0)) := by
    rw [d0, dL]
    exact pin_same _ _ _ _ ne (used t).2 (used s).1 rt ls
  have ind (i : Fin (L+1)) : col (f (0,i)) = col (f (0,0)) ↔ i.val % 2 = 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := proper _ (Finset.mem_image.mpr ⟨(0,i), Finset.mem_univ _, rfl⟩)
      have step : col (f (0,i.castSucc)) ≠ col (f (0,i.succ)) := by
        rcases own_link p 0 i with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [ha,hb]; exact h
        · rw [ha,hb]; exact h.symm
      have obs := alternate _ _ _ _ (avoids _) (avoids _) (avoids (f (0,0))) step
      refine obs.trans ((not_congr ih).trans ?_)
      change (¬i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
      omega
  have h := (ind (Fin.last L)).mp equal
  change L % 2 = 0 at h
  omega

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem flip0 : flip 0 = 1 := by decide +kernel
theorem flip1 : flip 1 = 0 := by decide +kernel
theorem flip_twice : ∀ j, flip (flip j) = j := by decide +kernel

def paint (j : Fin 2) : C := if j = 0 then 0 else 1

theorem paint_spec : ∀ j, paint j ≠ 2 ∧ paint j ≠ paint (flip j) := by decide +kernel

theorem accept_path {L : Nat} {s t : V L} {f : Pos L ≃ Site L} (p : parity f)
    (ls : f (0,0) = .inl s) (rt : f (1,Fin.last L) = .inr t) : good s t (edges f) := by
  let left (i : V L) := paint (f.symm (.inl i)).1
  let right (i : V L) := paint (flip (f.symm (.inr i)).1)
  refine ⟨2,1,left,right,by decide,?_,?_,fun i => ⟨(paint_spec _).1,(paint_spec _).1⟩,?_⟩
  · change paint (f.symm (.inl s)).1 ≠ 1
    rw [← ls]
    simp [paint]
  · change paint (flip (f.symm (.inr t)).1) ≠ 1
    rw [← rt]
    simp [paint, flip1]
  · intro e he
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    have h := paint_spec j
    rcases own_link p j i with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2
    · dsimp [left,right]
      simpa only [← ha, ← hb, Equiv.symm_apply_apply] using h.2

def switch {L : Nat} (i : Fin L) : Pos L ≃ Pos L where
  toFun p := (if p.2.val ≤ i.val then p.1 else flip p.1, p.2)
  invFun p := (if p.2.val ≤ i.val then p.1 else flip p.1, p.2)
  left_inv p := by by_cases h : p.2.val ≤ i.val <;> simp [h, flip_twice]
  right_inv p := by by_cases h : p.2.val ≤ i.val <;> simp [h, flip_twice]

def flipped {L : Nat} (f : Pos L ≃ Site L) (i : Fin L) := (switch i).trans f

theorem parity_flip {L : Nat} {f : Pos L ≃ Site L} (p : parity f) (i : Fin L) :
    parity (flipped f i) := by
  intro j k
  exact p (if k.val ≤ i.val then j else flip j) k

theorem terminals_flip {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (i : Fin L) : terminals s l t r (flipped f i) := by
  have lt : ¬ L ≤ i.val := by have := i.isLt; omega
  refine ⟨by simpa [flipped, switch] using h.1, by simpa [flipped, switch] using h.2.1, ?_⟩
  rcases h.2.2 with h | h
  · right
    simpa [flipped, switch, Fin.last, lt, flip0, flip1, and_comm] using h
  · left
    simpa [flipped, switch, Fin.last, lt, flip0, flip1, and_comm] using h

theorem flipped_twice {L : Nat} (f : Pos L ≃ Site L) (i : Fin L) : flipped (flipped f i) i = f := by
  apply Equiv.ext
  rintro ⟨j,k⟩
  by_cases h : k.val ≤ i.val <;> simp [flipped, switch, h, flip_twice]

theorem flip_truth {L : Nat} (odd : L % 2 = 1) {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) (i : Fin L) :
    good s t (edges (flipped f i)) ↔ ¬ good s t (edges f) := by
  have no : ¬ L ≤ i.val := by have := i.isLt; omega
  have left : flipped f i (0,0) = .inl s := (terminals_flip h i).1
  have end0 : flipped f i (0,Fin.last L) = f (1,Fin.last L) := by
    simp [flipped, switch, Fin.last, no, flip0]
  have end1 : flipped f i (1,Fin.last L) = f (0,Fin.last L) := by
    simp [flipped, switch, Fin.last, no, flip1]
  rcases h.2.2 with ep | ep
  · exact ⟨fun _ => reject_path odd p h.1 ep.1, fun _ => accept_path (parity_flip p i) left (end1.trans ep.1)⟩
  · have y := accept_path p h.1 ep.2
    have n := reject_path odd (parity_flip p i) left (end0.trans ep.2)
    exact ⟨fun h => (n h).elim, fun h => (h y).elim⟩

noncomputable def judge {L : Nat} (s t : V L) (D : Finset (Edge L)) : ℝ :=
  letI : Decidable (good s t D) := Classical.propDecidable _
  sgn (digit (decide (good s t D)))

theorem judge_switch {L : Nat} (odd : L % 2 = 1) {s l t r : V L} {f : Pos L ≃ Site L}
    (h : terminals s l t r f) (p : parity f) (i : Fin L) :
    judge s t (edges (flipped f i)) = -judge s t (edges f) := by
  classical
  have eq := flip_truth odd h p i
  by_cases ok : good s t (edges f) <;>
    simp [judge, digit, sgn, eq, ok, show (1 : B) ≠ 0 by decide]

noncomputable def layouts {L : Nat} (s l t r : V L) : Finset (Pos L ≃ Site L) := by
  classical
  exact Finset.univ.filter (fun f => terminals s l t r f ∧ parity f)

theorem mem_layout {L : Nat} {s l t r : V L} {f : Pos L ≃ Site L} :
    f ∈ layouts s l t r ↔ terminals s l t r f ∧ parity f := by
  classical
  simp [layouts]

noncomputable def board {L : Nat} (s l t r : V L) :
    (layouts s l t r : Type) ≃ (family s l t r : Type) :=
  Equiv.ofBijective
    (fun f => ⟨edges f.val, route_family (mem_layout.mp f.property).1 (mem_layout.mp f.property).2⟩) (by
    constructor
    · intro f g h
      apply Subtype.ext
      exact route_unique (mem_layout.mp f.property).1 (mem_layout.mp g.property).1
        (mem_layout.mp f.property).2 (mem_layout.mp g.property).2
        (congrArg (fun d : family s l t r => d.val) h)
    · intro D
      obtain ⟨f,ht,par,eq⟩ := family_route D.property
      exact ⟨⟨f,mem_layout.mpr ⟨ht,par⟩⟩,Subtype.ext eq.symm⟩)

def across {L : Nat} (f : Pos L → Site L) (i : Fin L) (j k : Fin 2) : Edge L :=
  let x := label (f (j,i.castSucc))
  let y := label (f (k,i.succ))
  if i.val % 2 = 0 then (x,y) else (y,x)

def rectangle {L : Nat} (w : Edge L → B) (f : Pos L → Site L) (i : Fin L) : B :=
  ∑ j : Fin 2, ∑ k : Fin 2, w (across f i j k)

def twosum {L : Nat} (w : Edge L → B) (f : Pos L → Site L) (i : Fin L) : B :=
  ∑ j : Fin 2, w (eAt f (j,i))

noncomputable def permLevel (a k : Nat) : Equiv.Perm (Fin 2) :=
  if k ≤ a then Equiv.refl _ else flip

theorem permLevel_def (a k : Nat) (j : Fin 2) :
    permLevel a k j = if k ≤ a then j else flip j := by
  by_cases le : k≤a <;> simp [permLevel, le]

theorem across_flip {L : Nat} (f : Pos L ≃ Site L) (a i : Fin L) (j k : Fin 2) :
    across (flipped f a) i j k =
      across f i (permLevel a.val i.val j) (permLevel a.val (i.val+1) k) := by
  simp only [across, flipped, switch, Equiv.trans_apply, Equiv.coe_fn_mk, permLevel_def, Fin.val_castSucc,
    Fin.val_succ]

theorem rect_flip {L : Nat} (w : Edge L → B) (f : Pos L ≃ Site L) (a : Fin L) :
    rectangle w (flipped f a) = rectangle w f := by
  funext i
  unfold rectangle
  simp only [across_flip]
  have inner (j : Fin 2) :
      (∑ k, w (across f i (permLevel a.val i.val j) (permLevel a.val (i.val+1) k))) =
        ∑ k, w (across f i (permLevel a.val i.val j) k) :=
    Fintype.sum_equiv (permLevel a.val (i.val+1)) _ _ (fun _ => rfl)
  simp only [inner]
  exact Fintype.sum_equiv (permLevel a.val i.val) _ _ (fun _ => rfl)

theorem sum_flip {L : Nat} (w : Edge L → B) (f : Pos L ≃ Site L) {a i : Fin L}
    (hi : i ≠ a) : twosum w (flipped f a) i = twosum w f i := by
  have ne : i.val ≠ a.val := fun eq => hi (Fin.ext eq)
  have e : permLevel a.val (i.val+1) = permLevel a.val i.val := by
    by_cases h : i.val ≤ a.val
    · simp [permLevel, h, show i.val+1 ≤ a.val by omega]
    · simp [permLevel, h, show ¬ i.val+1 ≤ a.val by omega]
  unfold twosum
  change (∑ j, w (across (flipped f a) i j j)) = ∑ j, w (across f i j j)
  simp only [across_flip, e]
  exact Fintype.sum_equiv (permLevel a.val i.val) _ _ (fun _ => rfl)

theorem sum_same {L : Nat} (w : Edge L → B) (f : Pos L ≃ Site L) (a : Fin L)
    (hh : rectangle w f a = 0) : twosum w (flipped f a) a = twosum w f a := by
  have le : a.val+1 > a.val := by omega
  unfold rectangle at hh
  change (∑ j, w (across (flipped f a) a j j)) = ∑ j, w (across f a j j)
  simp only [across_flip, permLevel_def, le_rfl, ite_true, show ¬ a.val+1 ≤ a.val by omega, ite_false,
    Fin.sum_univ_two, flip0,flip1] at *
  have cx : w (across f a 0 0) + w (across f a 1 1) +
      (w (across f a 0 1) + w (across f a 1 0)) = 0 := by
    convert hh using 1; abel
  let d := w (across f a 0 0) + w (across f a 1 1)
  let e := w (across f a 0 1) + w (across f a 1 0)
  change e = d
  have dd : d+d = 0 := by rcases bit_cases d with h | h <;> rw [h] <;> decide
  have eq : d+e=0 := cx
  exact add_left_cancel (eq.trans dd.symm)

theorem sum_edges {L : Nat} (w : Edge L → B) {f : Pos L ≃ Site L} (p : parity f) :
    ∑ e ∈ edges f, w e = ∑ i, twosum w f i := by
  unfold edges twosum
  rw [Finset.sum_image (edge_inj f.injective p).injOn, Fintype.sum_prod_type, Finset.sum_comm]

theorem phase_edges {L : Nat} (w : Edge L → B) (D : Finset (Edge L)) :
    phase w (data D) = sgn (∑ e ∈ D, w e) := by
  simp only [phase, dot, data, digit, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem phase_flip {L : Nat} (w : Edge L → B) {f : Pos L ≃ Site L} (p : parity f)
    (i : Fin L) (h : rectangle w f i = 0) :
    phase w (data (edges (flipped f i))) = phase w (data (edges f)) := by
  simp only [phase_edges, sum_edges w (parity_flip p i), sum_edges w p]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=i
  · subst j
    exact sum_same w f i h
  · exact sum_flip w f hj

noncomputable def flipLayout {L : Nat} {s l t r : V L} (f : layouts s l t r) (i : Fin L) :
    (layouts s l t r : Type) :=
  ⟨flipped f.val i, mem_layout.mpr
    ⟨terminals_flip (mem_layout.mp f.property).1 i, parity_flip (mem_layout.mp f.property).2 i⟩⟩

noncomputable def survivors {L : Nat} {s l t r : V L} (w : Edge L → B) :
    Finset (layouts s l t r) := by
  classical
  exact Finset.univ.filter (fun f => ∀ i, rectangle w f.val i ≠ 0)

theorem survivor_spec {L : Nat} {s l t r : V L} (w : Edge L → B) (f : layouts s l t r) :
    f ∈ survivors w ↔ ∀ i, rectangle w f.val i ≠ 0 := by
  classical
  simp [survivors]

theorem cancel_even {L : Nat} (odd : L % 2 = 1) (s l t r : V L) (w : Edge L → B) :
    |∑ D ∈ family s l t r, judge s t D * phase w (data D)| ≤
      ((survivors (s:=s) (l:=l) (t:=t) (r:=r) w).card : ℝ) := by
  classical
  let A := (layouts s l t r : Type)
  let val (f : A) := judge s t (edges f.val) * phase w (data (edges f.val))
  let bad (f : A) : Finset (Fin L) := Finset.univ.filter (fun i => rectangle w f.val i = 0)
  let sw (f : A) : A := if h : (bad f).Nonempty then flipLayout f ((bad f).min' h) else f
  have preserve (f : A) (i : Fin L) : bad (flipLayout f i) = bad f := by
    simp only [bad, flipLayout, rect_flip]
  have invol (f : A) : sw (sw f) = f := by
    by_cases h : (bad f).Nonempty
    · rw [show sw f = flipLayout f ((bad f).min' h) from dite_eq_left h]
      have h' : (bad (flipLayout f ((bad f).min' h))).Nonempty := by rwa [preserve]
      change (if h : (bad (flipLayout f ((bad f).min' h))).Nonempty then _ else _) = _
      rw [dite_eq_left h']
      have same : (bad (flipLayout f ((bad f).min' h))).min' h' = (bad f).min' h := by
        let u : {x : Finset (Fin L) // x.Nonempty} := ⟨_,h'⟩
        let v : {x : Finset (Fin L) // x.Nonempty} := ⟨_,h⟩
        exact congrArg (fun ss => ss.val.min' ss.property)
          (show u = v from Subtype.ext (preserve f ((bad f).min' h)))
      rw [same]
      exact Subtype.ext (flipped_twice _ _)
    · have h' : sw f = f := dite_eq_right h
      rw [h',h']
  let e : Equiv.Perm A := Function.Involutive.toPerm sw invol
  have sm : (∑ f : A, val (sw f)) = ∑ f : A, val f := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have absV (f : A) : |val f|=1 := by
    simp [val, judge, phase, abs_mul, sgn_abs]
  have term (f : A) : |val f + val (sw f)| ≤ if f ∈ survivors w then 2 else 0 := by
    by_cases h : (bad f).Nonempty
    · have eq : sw f = flipLayout f ((bad f).min' h) := dite_eq_left h
      have a : rectangle w f.val ((bad f).min' h) = 0 :=
        (Finset.mem_filter.mp (Finset.min'_mem (bad f) h)).2
      have ht := mem_layout.mp f.property
      have neg : val (sw f) = -val f := by
        rw [eq]
        change judge s t (edges (flipped f.val _)) * phase w (data (edges (flipped f.val _))) = _
        rw [judge_switch odd ht.1 ht.2, phase_flip w ht.2 _ a]
        simp [val]
      rw [neg, add_neg_cancel, abs_zero]
      split <;> norm_num
    · have hs : f ∈ survivors w := (survivor_spec w f).mpr (fun i eq =>
        h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩)
      have eq : sw f = f := dite_eq_right h
      rw [eq, ite_eq_left hs]
      convert abs_add_le (val f) (val f) using 1
      norm_num [absV]
  have rename : (∑ f : A, val f) = ∑ D ∈ family s l t r, judge s t D * phase w (data D) := by
    calc
      _ = ∑ D : (family s l t r : Type), judge s t D.val * phase w (data D.val) :=
        Fintype.sum_equiv (board s l t r) _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort (family s l t r) (fun D => judge s t D * phase w (data D))
  let S : Finset A := survivors w
  have twice : 2*|∑ f : A, val f| ≤ 2*(S.card : ℝ) := by
    have sv : ∑ f : A, (if f ∈ S then (2:ℝ) else 0) = 2*(S.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp [mul_comm]
    calc
      _ = |∑ f : A, (val f + val (sw f))| := by
        rw [Finset.sum_add_distrib, sm, ← two_mul, abs_mul]
        norm_num
      _ ≤ ∑ f : A, |val f + val (sw f)| :=
        Finset.abs_sum_le_sum_abs (fun f : A => val f + val (sw f)) Finset.univ
      _ ≤ ∑ f : A, (if f ∈ S then (2:ℝ) else 0) := Finset.sum_le_sum (fun f _ => term f)
      _ = _ := sv
  rw [rename] at twice
  linarith

abbrev Internal (m : Nat) := Fin m × Bool
abbrev LV (m : Nat) := Fin (2*m+2)
abbrev Route (m : Nat) := Pos (2*m+1) ≃ Site (2*m+1)

def row (b : Bool) : Fin 2 := if b then 1 else 0

theorem row_inj : Function.Injective row := by intro a b; cases a <;> cases b <;> decide

theorem row_onto : Function.Surjective row := by
  intro j
  fin_cases j
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

def evenPos {m : Nat} (j : Fin 2) (i : Fin m) : Pos (2*m+1) :=
  (j, ⟨2*i.val+2, by have := i.isLt; omega⟩)

def oddPos {m : Nat} (j : Fin 2) (i : Fin m) : Pos (2*m+1) :=
  (j, ⟨2*i.val+1, by have := i.isLt; omega⟩)

theorem even_inj {m : Nat} : Function.Injective (fun a : Internal m => evenPos (row a.2) a.1) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h' := Prod.mk.inj h
  have hv := congrArg (fun z : Fin (2*m+1+1) => z.val) h'.2
  change 2*i.val+2 = 2*j.val+2 at hv
  have eq : i = j := Fin.ext (by omega)
  exact Prod.ext eq (row_inj h'.1)

theorem odd_inj {m : Nat} : Function.Injective (fun a : Internal m => oddPos (row a.2) a.1) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h' := Prod.mk.inj h
  have hv := congrArg (fun z : Fin (2*m+1+1) => z.val) h'.2
  change 2*i.val+1 = 2*j.val+1 at hv
  have eq : i = j := Fin.ext (by omega)
  exact Prod.ext eq (row_inj h'.1)

theorem label_side {m : Nat} {f : Route m} (pf : parity f) (j : Fin 2) (i : Fin (2*m+1+1)) :
    f (j,i) = if i.val % 2 = 0 then Sum.inl (label (f (j,i))) else Sum.inr (label (f (j,i))) := by
  have h := pf j i
  cases e : f (j,i) <;> simp [e, kind, label] at * <;> omega

def valL {m : Nat} (f : Route m) (i : Internal m) : LV m := label (f (evenPos (row i.2) i.1))
def valR {m : Nat} (f : Route m) (i : Internal m) : LV m := label (f (oddPos (row i.2) i.1))

theorem even_color {m : Nat} {f : Route m} (pf : parity f) (i : Internal m) :
    f (evenPos (row i.2) i.1) = .inl (valL f i) := by
  simpa [evenPos, valL, show (2*i.1.val+2) % 2 = 0 by omega] using
    label_side pf (row i.2) (evenPos (row i.2) i.1).2

theorem odd_color {m : Nat} {f : Route m} (pf : parity f) (i : Internal m) :
    f (oddPos (row i.2) i.1) = .inr (valR f i) := by
  simpa [oddPos, valR, show (2*i.1.val+1) % 2 ≠ 0 by omega] using
    label_side pf (row i.2) (oddPos (row i.2) i.1).2

theorem valL_mem {m : Nat} {s l t r : LV m} {f : Route m}
    (h : terminals s l t r f) (p : parity f) (i : Internal m) :
    valL f i ∈ removePair s l := by
  have ne (j : Fin 2) : evenPos (row i.2) i.1 ≠ (j,0) := by
    intro eq
    have v := congrArg (fun z : Pos (2*m+1) => z.2.val) eq
    change 2*i.1.val+2 = 0 at v
    omega
  exact mem_removePair.mpr
    ⟨fun eq => ne 0 (f.injective ((even_color p i).trans ((congrArg Sum.inl eq).trans h.1.symm))),
     fun eq => ne 1 (f.injective ((even_color p i).trans ((congrArg Sum.inl eq).trans h.2.1.symm)))⟩

theorem valR_mem {m : Nat} {s l t r : LV m} {f : Route m}
    (h : terminals s l t r f) (p : parity f) (i : Internal m) :
    valR f i ∈ removePair t r := by
  have ne (j : Fin 2) : oddPos (row i.2) i.1 ≠ (j,Fin.last (2*m+1)) := by
    intro eq
    have v := congrArg (fun z : Pos (2*m+1) => z.2.val) eq
    have lt := i.1.isLt
    change 2*i.1.val+1 = 2*m+1 at v
    omega
  have diff (x : LV m) (j : Fin 2) (eq : f (j,Fin.last (2*m+1)) = Sum.inr x) :
      valR f i ≠ x := fun e => ne j (f.injective ((odd_color p i).trans ((congrArg Sum.inr e).trans eq.symm)))
  exact mem_removePair.mpr (h.2.2.elim (fun h => ⟨diff t 0 h.1,diff r 1 h.2⟩)
    (fun h => ⟨diff t 1 h.2,diff r 0 h.1⟩))

noncomputable def Lorder {m : Nat} {s l t r : LV m} (sl : s ≠ l) (f : layouts s l t r) :
    Internal m ≃ (removePair s l : Type) := by
  let go (i : Internal m) : (removePair s l : Type) :=
    ⟨valL f.val i, valL_mem (mem_layout.mp f.property).1 (mem_layout.mp f.property).2 i⟩
  have inj : Function.Injective go := fun i j eq => by
    have v := congrArg (fun z : removePair s l => z.val) eq
    have c := mem_layout.mp f.property
    exact even_inj (f.val.injective ((even_color c.2 i).trans ((congrArg Sum.inl v).trans (even_color c.2 j).symm)))
  apply Equiv.ofBijective go
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨inj, by simp [Fintype.card_prod, card_removePair sl, Nat.mul_comm]⟩

noncomputable def Rorder {m : Nat} {s l t r : LV m} (tr : t ≠ r) (f : layouts s l t r) :
    Internal m ≃ (removePair t r : Type) := by
  let go (i : Internal m) : (removePair t r : Type) :=
    ⟨valR f.val i, valR_mem (mem_layout.mp f.property).1 (mem_layout.mp f.property).2 i⟩
  have inj : Function.Injective go := fun i j eq => by
    have v := congrArg (fun z : removePair t r => z.val) eq
    have c := mem_layout.mp f.property
    exact odd_inj (f.val.injective ((odd_color c.2 i).trans ((congrArg Sum.inr v).trans (odd_color c.2 j).symm)))
  apply Equiv.ofBijective go
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨inj, by simp [Fintype.card_prod, card_removePair tr, Nat.mul_comm]⟩

noncomputable def ends {m : Nat} {s l t r : LV m} (f : layouts s l t r) : Bool :=
  decide (f.val (0,Fin.last (2*m+1)) = Sum.inr t)

theorem ends_eq {m : Nat} {s l t r : LV m} (tr : t ≠ r) (f : layouts s l t r) (j : Fin 2) :
    f.val (j,Fin.last (2*m+1)) =
      .inr (if j=0 then (if ends f then t else r) else (if ends f then r else t)) := by
  rcases (mem_layout.mp f.property).1.2.2 with h | h
  · fin_cases j <;> simp [ends,h.1,h.2]
  · fin_cases j <;> simp [ends,h.1,h.2,tr.symm]

theorem route_data_inj {m : Nat} {s l t r : LV m} (sl : s ≠ l) (tr : t ≠ r) :
    Function.Injective (fun f : layouts s l t r => (Lorder sl f, Rorder tr f, ends f)) := by
  intro f g eq
  let hf := mem_layout.mp f.property
  let hg := mem_layout.mp g.property
  have one := congrArg Prod.fst eq
  have two := congrArg (fun p => p.2.1) eq
  have three := congrArg (fun p => p.2.2) eq
  change ends f = ends g at three
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨j,i⟩
  by_cases zero : i.val = 0
  · have eq : i = 0 := Fin.ext zero
    subst i
    fin_cases j
    · exact hf.1.1.trans hg.1.1.symm
    · exact hf.1.2.1.trans hg.1.2.1.symm
  by_cases last : i.val = 2*m+1
  · have eq : i = Fin.last (2*m+1) := Fin.ext last
    subst i
    rw [ends_eq tr, ends_eq tr, three]
  obtain ⟨b,rfl⟩ := row_onto j
  by_cases h : i.val % 2 = 0
  · let k : Fin m := ⟨i.val/2-1, by have := i.isLt; omega⟩
    have at_i : (evenPos (row b) k).2 = i := Fin.ext (by dsimp [evenPos,k]; omega)
    have v := congrArg (fun p : Internal m ≃ (removePair s l : Type) => (p (k,b)).val) one
    change valL f.val (k,b) = valL g.val (k,b) at v
    have a := (even_color hf.2 (k,b)).trans ((congrArg Sum.inl v).trans (even_color hg.2 (k,b)).symm)
    change f.val (row b, (evenPos (row b) k).2) = g.val (row b, (evenPos (row b) k).2) at a
    simpa only [at_i] using a
  · let k : Fin m := ⟨i.val/2, by have := i.isLt; omega⟩
    have at_i : (oddPos (row b) k).2 = i := Fin.ext (by dsimp [oddPos,k]; omega)
    have v := congrArg (fun p : Internal m ≃ (removePair t r : Type) => (p (k,b)).val) two
    change valR f.val (k,b) = valR g.val (k,b) at v
    have a := (odd_color hf.2 (k,b)).trans ((congrArg Sum.inr v).trans (odd_color hg.2 (k,b)).symm)
    change f.val (row b, (oddPos (row b) k).2) = g.val (row b, (oddPos (row b) k).2) at a
    simpa only [at_i] using a

theorem rect_internal {m : Nat} {s l t r : LV m} (sl : s ≠ l) (tr : t ≠ r)
    (f : layouts s l t r) (w : Edge (2*m+1) → B) (i : Fin m) :
    rectangle w f.val ⟨2*i.val+1, by have := i.isLt; omega⟩ =
      ∑ a : Bool, ∑ b : Bool, w ((Lorder sl f (i,a)).val, (Rorder tr f (i,b)).val) := by
  have ho : (2*i.val+1)%2 ≠ 0 := by omega
  simp only [rectangle, across, ite_eq_right ho]
  change (∑ j : Fin 2, ∑ k : Fin 2,
    w (label (f.val (evenPos k i)), label (f.val (oddPos j i)))) = _
  let e : Bool ≃ Fin 2 := Equiv.ofBijective row ⟨row_inj,row_onto⟩
  rw [Finset.sum_comm]
  have inn (j : Fin 2) : (∑ k : Fin 2, w (label (f.val (evenPos j i)),label (f.val (oddPos k i)))) =
      ∑ b : Bool, w (label (f.val (evenPos j i)),(Rorder tr f (i,b)).val) :=
    (Fintype.sum_equiv e _ _ (fun b => rfl)).symm
  simp only [inn]
  exact (Fintype.sum_equiv e _ _ (fun a => rfl)).symm

theorem card_layouts {m : Nat} {s l t r : LV m} (sl : s ≠ l) (tr : t ≠ r) :
    (family s l t r).card = 2*((2*m).factorial)^2 := by
  classical
  let A := (removePair s l : Type)
  let B' := (removePair t r : Type)
  have lc : Fintype.card A = 2*m := by simp [A, card_removePair sl]
  have rc : Fintype.card B' = 2*m := by simp [B', card_removePair tr]
  have ic : Fintype.card (Internal m) = 2*m := by simp [Internal, Fintype.card_prod, Nat.mul_comm]
  have le : Fintype.card (Internal m ≃ A) = (2*m).factorial := by
    rw [equiv_card (ic.trans lc.symm), ic]
  have re : Fintype.card (Internal m ≃ B') = (2*m).factorial := by
    rw [equiv_card (ic.trans rc.symm), ic]
  have upper : (layouts s l t r).card ≤ 2*((2*m).factorial)^2 := by
    have h := Fintype.card_le_of_injective _ (route_data_inj sl tr)
    change Fintype.card (layouts s l t r : Type) ≤ Fintype.card ((Internal m ≃ A) × (Internal m ≃ B') × Bool) at h
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, le, re] at h
    simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have onto : Function.Surjective (fun f : layouts s l t r => (Lorder sl f, Rorder tr f, ends f)) := by
    rintro ⟨ll,rr,start⟩
    let g (p : Pos (2*m+1)) : Site (2*m+1) :=
      if hz : p.2.val=0 then .inl (if p.1=0 then s else l)
      else if ht : p.2.val=2*m+1 then
        .inr (if p.1=0 then (if start then t else r) else (if start then r else t))
      else
        let b := decide (p.1=1)
        if he : p.2.val % 2 = 0 then .inl (ll (⟨p.2.val/2-1, by have := p.2.isLt; omega⟩,b)).val
        else .inr (rr (⟨p.2.val/2, by have := p.2.isLt; omega⟩,b)).val
    have rowb : ∀ b : Bool, decide (row b = 1) = b := by decide +kernel
    have pinL (j : Fin 2) : g (j,0) = .inl (if j=0 then s else l) := by simp [g]
    have pinR (j : Fin 2) : g (j,Fin.last (2*m+1)) =
        .inr (if j=0 then (if start then t else r) else (if start then r else t)) := by simp [g]
    have intL (i : Internal m) : g (evenPos (row i.2) i.1) = .inl ((ll i).val) := by
      have h := i.1.isLt
      have d : (⟨(2*i.1.val+2)/2-1, by omega⟩ : Fin m) = i.1 := Fin.ext (by simp)
      simp only [g, evenPos, dite_eq_right (show 2*i.1.val+2 ≠ 0 by omega),
        dite_eq_right (show 2*i.1.val+2 ≠ 2*m+1 by omega),
        dite_eq_left (show (2*i.1.val+2)%2=0 by omega), rowb, d, Prod.eta]
    have intR (i : Internal m) : g (oddPos (row i.2) i.1) = .inr ((rr i).val) := by
      have h := i.1.isLt
      have d : (⟨(2*i.1.val+1)/2, by omega⟩ : Fin m) = i.1 := Fin.ext (by
        change (2*i.1.val+1)/2 = i.1.val
        omega)
      simp only [g, oddPos, dite_eq_right (show 2*i.1.val+1 ≠ 0 by omega),
        dite_eq_right (show 2*i.1.val+1 ≠ 2*m+1 by omega),
        dite_eq_right (show (2*i.1.val+1)%2≠0 by omega), rowb, d, Prod.eta]
    have parity_g : parity g := by
      intro j i
      by_cases hz : i.val=0
      · simp only [g, dite_eq_left hz, kind, Sum.elim_inl, hz, Nat.zero_mod]
      by_cases ht : i.val=2*m+1
      · have go : (g (j,i)) = .inr
            (if j=0 then (if start then t else r) else (if start then r else t)) := by
          dsimp only [g]
          rw [dite_eq_right hz, dite_eq_left ht]
        simp only [go, kind, Sum.elim_inr, ht, show (2*m+1)%2=1 by omega]
      by_cases he : i.val % 2 = 0
      · rw [he]
        dsimp only [g]
        rw [dite_eq_right hz, dite_eq_right ht, dite_eq_left he]
        rfl
      · rw [show i.val % 2 = 1 by omega]
        dsimp only [g]
        rw [dite_eq_right hz, dite_eq_right ht, dite_eq_right he]
        rfl
    have surj : Function.Surjective g := by
      rintro (v|v)
      · by_cases a : v=s
        · exact ⟨(0,0), by simp [pinL,a]⟩
        by_cases b : v=l
        · exact ⟨(1,0), by simp [pinL,b]⟩
        obtain ⟨i,hi⟩ := ll.surjective ⟨v,mem_removePair.mpr ⟨a,b⟩⟩
        refine ⟨evenPos (row i.2) i.1, ?_⟩
        rw [intL,hi]
      · by_cases a : v=t
        · cases start
          · exact ⟨(1,Fin.last _), by simp [pinR,a]⟩
          · exact ⟨(0,Fin.last _), by simp [pinR,a]⟩
        by_cases b : v=r
        · cases start
          · exact ⟨(0,Fin.last _), by simp [pinR,b]⟩
          · exact ⟨(1,Fin.last _), by simp [pinR,b]⟩
        obtain ⟨i,hi⟩ := rr.surjective ⟨v,mem_removePair.mpr ⟨a,b⟩⟩
        refine ⟨oddPos (row i.2) i.1, ?_⟩
        rw [intR,hi]
    have same : Fintype.card (Pos (2*m+1)) = Fintype.card (Site (2*m+1)) := by
      simp [Fintype.card_sum,Fintype.card_prod,Nat.two_mul]
    let e := Fintype.equivOfCardEq same
    have inj : Function.Injective g := by
      have h : Function.Injective (e.symm ∘ g) :=
        Finite.injective_iff_surjective.mpr (e.symm.surjective.comp surj)
      exact fun _ _ he => h (congrArg e.symm he)
    let f : Route m := Equiv.ofBijective g ⟨inj,surj⟩
    have term : terminals s l t r f := by
      change terminals s l t r g
      cases start <;> simp [terminals,pinL,pinR]
    let ff : layouts s l t r := ⟨f,mem_layout.mpr ⟨term,parity_g⟩⟩
    refine ⟨ff, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      change label (g (evenPos (row i.2) i.1)) = (ll i).val
      rw [intL]; rfl
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      change label (g (oddPos (row i.2) i.1)) = (rr i).val
      rw [intR]; rfl
    · change decide (g (0,Fin.last (2*m+1)) = Sum.inr t) = start
      cases start <;> simp [pinR,tr.symm]
  have lower : 2*((2*m).factorial)^2 ≤ (layouts s l t r).card := by
    have h := Fintype.card_le_of_surjective _ onto
    change Fintype.card ((Internal m ≃ A) × (Internal m ≃ B') × Bool) ≤ Fintype.card (layouts s l t r : Type) at h
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, le, re] at h
    simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have eq := Fintype.card_congr (board s l t r)
  rw [Fintype.card_coe,Fintype.card_coe] at eq
  exact eq ▸ le_antisymm upper lower

theorem survivor_count {m : Nat} {s l t r : LV m} (sl : s ≠ l) (tr : t ≠ r)
    (w : Edge (2*m+1) → B) :
    (survivors (s:=s) (l:=l) (t:=t) (r:=r) w).card ≤
      2*((2*m).factorial)*(2^m*m.factorial^2) := by
  classical
  let A := (removePair s l : Type)
  let B' := (removePair t r : Type)
  let P := Internal m ≃ A
  let cut (ll : P) (i : Fin m) (x : B') : B := w ((ll (i,false)).val,x.val)+w ((ll (i,true)).val,x.val)
  let S := survivors (s:=s) (l:=l) (t:=t) (r:=r) w
  let layoutOf (f : S) : layouts s l t r := f.val
  have elig (f : S) : Rorder tr (layoutOf f) ∈ eligible (cut (Lorder sl (layoutOf f))) := by
    apply (mem_eligible _).mpr
    intro i
    have h := (survivor_spec w (layoutOf f)).mp f.property ⟨2*i.val+1, by have := i.isLt; omega⟩
    rw [rect_internal sl tr] at h
    intro e
    apply h
    have zz : cut (Lorder sl (layoutOf f)) i (Rorder tr (layoutOf f) (i,false)) +
        cut (Lorder sl (layoutOf f)) i (Rorder tr (layoutOf f) (i,true)) = 0 := by
      rw [e]
      generalize cut (Lorder sl (layoutOf f)) i (Rorder tr (layoutOf f) (i,true)) = b
      rcases bit_cases b with h | h <;> rw [h] <;> decide
    simp only [Fintype.sum_bool]
    dsimp only [cut, layoutOf] at zz
    convert zz using 1
    abel
  let enc (f : S) : (Σ ll : P, (eligible (cut ll) : Type)) × Bool :=
    (⟨Lorder sl (layoutOf f), Rorder tr (layoutOf f), elig f⟩, ends (layoutOf f))
  have inj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    apply route_data_inj sl tr
    exact congrArg (fun z : (Σ ll : P, (eligible (cut ll) : Type)) × Bool =>
      (z.1.1,z.1.2.val,z.2)) h
  have sz : Fintype.card B' = 2*m := by simp [B',card_removePair tr]
  have pc : Fintype.card P = (2*m).factorial := by
    have ls : Fintype.card A = 2*m := by simp [A, card_removePair sl]
    have ic : Fintype.card (Internal m) = 2*m := by simp [Internal,Fintype.card_prod,Nat.mul_comm]
    rw [equiv_card (ic.trans ls.symm),ic]
  have le : S.card ≤ (∑ ll : P, (eligible (cut ll)).card)*2 := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_sigma,Fintype.card_bool] using
      Fintype.card_le_of_injective enc inj
  have sum : (∑ ll : P, (eligible (cut ll)).card) ≤ (2*m).factorial*(2^m*m.factorial^2) := by
    calc
      _ ≤ ∑ _ll : P, 2^m*m.factorial^2 := Finset.sum_le_sum (fun ll _ => eligible_bound m sz _)
      _ = _ := by simp [pc]
  exact le.trans ((Nat.mul_le_mul_right 2 sum).trans_eq (by ac_rfl))

theorem character_bound {m : Nat} {s l t r : LV m} (sl : s ≠ l) (tr : t ≠ r)
    (w : Edge (2*m+1) → B) :
    (((2*m).choose m : Nat) : ℝ) *
      |∑ D ∈ family s l t r, judge s t D * phase w (data D)| ≤
      ((family s l t r).card : ℝ)*2^m := by
  have c := cancel_even (by omega : (2*m+1)%2=1) s l t r w
  have b : ((survivors (s:=s) (l:=l) (t:=t) (r:=r) w).card : ℝ) ≤
      (2:ℝ)*((2*m).factorial:ℝ)*(2^m*(m.factorial:ℝ)^2) := by exact_mod_cast survivor_count sl tr w
  have eqN : (2*m).choose m * m.factorial^2 = (2*m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega : m ≤ 2*m)
    rwa [show 2*m-m=m by omega, Nat.mul_assoc, ← pow_two] at h
  have eq : (((2*m).choose m : Nat) : ℝ) * (m.factorial:ℝ)^2 = ((2*m).factorial:ℝ) := by
    exact_mod_cast eqN
  have cast : ((family s l t r).card : ℝ) = 2*((2*m).factorial:ℝ)^2 := by
    exact_mod_cast card_layouts sl tr
  calc
    _ ≤ (((2*m).choose m : Nat) : ℝ) * ((2:ℝ)*((2*m).factorial:ℝ)*(2^m*(m.factorial:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (c.trans b) (by positivity)
    _ = _ := by rw [cast, ← eq]; ring

theorem hit_count {I : Type} (F : Finset I) (ok : I → Prop) (b : I → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∑ i ∈ F, sgn (digit (decide (ok i))) * sgn (digit (b i))) =
      2 * ((F.filter (fun i => b i = true ↔ ok i)).card : ℝ) - (F.card : ℝ) := by
  classical
  have local_eq (i : I) : sgn (digit (@decide (ok i) (Classical.propDecidable _))) * sgn (digit (b i)) =
      2 * (if b i = true ↔ ok i then (1:ℝ) else 0) - 1 := by
    by_cases h : ok i <;> cases bi : b i <;> norm_num [h, bi, digit, sgn, show (1 : B) ≠ 0 by decide]
  calc
    _ = ∑ i ∈ F, (2 * (if b i = true ↔ ok i then (1:ℝ) else 0) - 1) :=
      Finset.sum_congr rfl (fun i _ => local_eq i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp
      apply congrArg Finset.card
      ext i
      exact Finset.mem_filter.trans
        ((@Finset.mem_filter I (fun i => b i = true ↔ ok i) (fun _ => Classical.propDecidable _) F i).symm)

theorem scaled_sum {I : Type} (F : Finset I) (C : ℝ) (a b : I → ℝ) :
    (∑ i ∈ F, (C*a i)*b i) = C*(∑ i ∈ F, a i*b i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem aggregate {n k : Nat} {C M : ℝ} (c0 : 0 ≤ C)
    (h : Fin n → Nat) (score budget : Fin n → ℝ)
    (hit : ∀ i, score i = C * (2*(h i:ℝ) - (k:ℝ)))
    (bound : ∀ i, |score i| ≤ budget i*M) :
    C*|2*((∑ u : Fin n, h u : Nat):ℝ) - ((n*k:Nat):ℝ)| ≤ M*(∑ u : Fin n, budget u) := by
  have lump : (∑ i, score i) =
      C * (2*((∑ u : Fin n, h u : Nat) : ℝ) - ((n*k : Nat) : ℝ)) := by
    have x : (∑ i : Fin n, score i) =
        ∑ i : Fin n, C*(2*(h i:ℝ) - (k:ℝ)) :=
      Finset.sum_congr rfl (fun i _ => hit i)
    rw [x, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_sum]
  calc
    _ = |∑ i, score i| := by rw [lump, abs_mul, abs_of_nonneg c0]
    _ ≤ ∑ i, |score i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, budget i*M := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

noncomputable def truth {I : Type} (ok : I → Prop) (i : I) :=
  sgn (digit (@decide (ok i) (Classical.propDecidable _)))

theorem estimate {E : Type} [Fintype E] [DecidableEq E] {seeds : Nat}
    (F : Finset (Finset E)) (ok : Finset E → Prop) (C M : ℝ) (c0 : 0 ≤ C) (m0 : 0 ≤ M)
    (charBound : ∀ x : E → B, C*|∑ D ∈ F, truth ok D*phase x (data D)| ≤ M)
    (g readCount : Fin seeds → Nat)
    (gate : (u : Fin seeds) → Fin (g u) → Bool → Wire E (g u))
    (readout : (u : Fin seeds) → Fin (readCount u) → Wire E (g u))
    (out : (u : Fin seeds) → (Fin (readCount u) → Bool) → Bool)
    (z : (u : Fin seeds) → Finset E → Fin (g u) → Bool)
    (prior : ∀ u i side j, j ∈ (gate u i side).2.1 → j < i)
    (rule : ∀ u D i, z u D i =
      (sig D (z u D) (gate u i false) && sig D (z u D) (gate u i true))) :
    let report := fun u D => out u (fun j => sig D (z u D) (readout u j))
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let hits := ∑ u : Fin seeds, (F.filter (fun D => report u D = true ↔ ok D)).card
    let total := seeds*F.card
    C*|(2*(hits : ℝ) - (total : ℝ))| ≤ M*(∑ u : Fin seeds, (2:ℝ)^(g u)*Real.sqrt ((2:ℝ)^(readCount u))) := by
  classical
  let report (u : Fin seeds) (D : Finset E) :=
    out u (fun j => sig D (z u D) (readout u j))
  let h (u : Fin seeds) :=
    (@Finset.filter _ (fun D => report u D = true ↔ ok D) (fun _ => Classical.propDecidable _) F).card
  let score (u : Fin seeds) : ℝ := ∑ D ∈ F, (C*truth ok D)*sgn (digit (report u D))
  let budget (u : Fin seeds) : ℝ := (2:ℝ)^(g u)*Real.sqrt ((2:ℝ)^(readCount u))
  have bound : ∀ x : E → B, |∑ D ∈ F, (C*truth ok D)*phase x (data D)| ≤ M := by
    intro x
    rw [scaled_sum F C (truth ok) (fun D => phase x (data D)), abs_mul, abs_of_nonneg c0]
    exact charBound x
  have single (u : Fin seeds) : |score u| ≤ budget u*M :=
    decoder_corr (gate u) (z u) (readout u) (out u) (prior u) (rule u) F
      (fun D => C*truth ok D) m0 bound
  have hit (u : Fin seeds) : score u = C * (2*(h u : ℝ) - (F.card : ℝ)) := by
    calc
      _ = C*(∑ D ∈ F, truth ok D*sgn (digit (report u D))) :=
        scaled_sum F C (truth ok) (fun D => sgn (digit (report u D)))
      _ = _ := congrArg (C * ·) (hit_count F ok (report u))
  exact aggregate c0 h score budget hit single

theorem bool_eq : ∀ a b : Bool, (a=true ↔ b=true) → a=b := by decide +kernel

end PEqualNP.Outside.L_lib_3030_aux

open PEqualNP.Outside.L_lib_3030_aux in
set_option maxHeartbeats 450000 in
theorem PEqualNP.Outside.L_lib_3030 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ seeds : ℕ, 0 < seeds → let U := Fin seeds
  ∀ g readCount : U → ℕ,
    let Wire := fun u : U => Finset E × Finset (Fin (g u)) × Bool
    let aff := fun (u : U) (D : Finset E) (z : Fin (g u) → Bool) (wireSpec : Wire u) =>
      decide (((wireSpec.1 ∩ D).card + (wireSpec.2.1.filter (fun i => z i = true)).card +
        wireSpec.2.2.toNat) % 2 = 1)
    ∀ (gate : (u : U) → Fin (g u) → Bool → Wire u)
      (readout : (u : U) → Fin (readCount u) → Wire u)
      (out : (u : U) → (Fin (readCount u) → Bool) → Bool)
      (z : (u : U) → Finset E → Fin (g u) → Bool),
      (∀ u i side j, j ∈ (gate u i side).2.1 → j < i) →
      (∀ u D i, z u D i = (aff u D (z u D) (gate u i false) &&
        aff u D (z u D) (gate u i true))) →
      let hits := ∑ u : U, (F.filter (fun D =>
        out u (fun j => aff u D (z u D) (readout u j)) = true ↔ good D)).card
      let total := seeds*F.card
      (((2*m).choose m : ℕ) : ℝ)*|(2*(hits : ℝ) - (total : ℝ))| ≤
        (F.card : ℝ)*2^m*(∑ u : U, (2:ℝ)^(g u)*Real.sqrt ((2:ℝ)^(readCount u))) := by
  intro m len n VV E s l t r sl tr F ok seeds pos U g readCount Wire aff gate readout out z prior rule hits total
  have F_eq : F = family s l t r := by
    classical
    ext D
    constructor
    · intro hD
      obtain ⟨dc,f,a,b,c,d⟩ :=
        ((@Finset.mem_filter (Finset E) _ (fun _ => Classical.propDecidable _) _ D).mp hD).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dc,f,⟨a,b,c⟩,d⟩
    · intro hD
      obtain ⟨dc,f,⟨a,b,c⟩,d⟩ := (Finset.mem_filter.mp hD).2
      exact (@Finset.mem_filter (Finset E) _ (fun _ => Classical.propDecidable _) _ D).mpr
        ⟨Finset.mem_univ _,dc,f,a,b,c,d⟩
  have aff_eq (u : U) (D : Finset E) (a : Fin (g u) → Bool) (w : Wire u) :
      aff u D a w = sig D a w := by
    let p (i : Fin (g u)) := a i = true
    let v := @Min.min (Finset E) (@Finset.instMin E (fun a b => Classical.propDecidable (a=b))) w.1 D
    have eqI : v = w.1 ∩ D := by
      ext e
      exact (@Finset.mem_inter E (fun a b => Classical.propDecidable (a=b)) e w.1 D).trans Finset.mem_inter.symm
    have eq : (@Finset.filter _ p (fun _ => Classical.propDecidable _) w.2.1) = w.2.1.filter p := by
      ext i
      exact (@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) w.2.1 i).trans Finset.mem_filter.symm
    let P := (v.card + (@Finset.filter _ p (fun _ => Classical.propDecidable _) w.2.1).card + w.2.2.toNat) % 2 = 1
    let Q := ((w.1 ∩ D).card + (w.2.1.filter p).card + w.2.2.toNat) % 2 = 1
    apply bool_eq
    change (@decide P (Classical.propDecidable _) = true) ↔ (decide Q = true)
    simp only [decide_eq_true_eq, P, Q, eqI, eq]
  have rule' : ∀ u D i, z u D i =
      (sig D (z u D) (gate u i false) && sig D (z u D) (gate u i true)) := by
    intro u D i
    simpa only [aff_eq] using rule u D i
  let hits' := ∑ u : U, (@Finset.filter (Finset E) (fun D =>
    out u (fun j => sig D (z u D) (readout u j)) = true ↔ good s t D)
    (fun _ => Classical.propDecidable _) (family s l t r)).card
  have he : hits = hits' := by
    change (∑ u : U, (@Finset.filter (Finset E) (fun D =>
      out u (fun j => aff u D (z u D) (readout u j)) = true ↔ ok D)
      (fun _ => Classical.propDecidable _) F).card) = hits'
    rw [F_eq]
    apply Finset.sum_congr rfl
    intro u _
    apply congrArg Finset.card
    ext D
    let p (D : Finset E) := out u (fun j => aff u D (z u D) (readout u j)) = true ↔ ok D
    let q (D : Finset E) := out u (fun j => sig D (z u D) (readout u j)) = true ↔ good s t D
    refine (@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) _ D).trans
      ((and_congr_right (fun _ => ?_)).trans
        (@Finset.mem_filter _ q (fun _ => Classical.propDecidable _) _ D).symm)
    have e : (fun j => aff u D (z u D) (readout u j)) = fun j => sig D (z u D) (readout u j) :=
      funext (fun j => aff_eq u D (z u D) (readout u j))
    change (out u (fun j => aff u D (z u D) (readout u j)) = true ↔ ok D) ↔
      (out u (fun j => sig D (z u D) (readout u j)) = true ↔ good s t D)
    rw [e]
    rfl
  have te : total = seeds*(family s l t r).card := congrArg (fun S : Finset (Finset E) => seeds*S.card) F_eq
  have fcard : F.card = (family s l t r).card := congrArg Finset.card F_eq
  rw [he, te, fcard]
  let c : ℝ := ((2*m).choose m : Nat)
  let M := ((family s l t r).card : ℝ)*(2:ℝ)^m
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have m0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m)
  exact estimate (family s l t r) (good s t) c M c0 m0
    (character_bound sl tr) g readCount gate readout out z prior rule'
