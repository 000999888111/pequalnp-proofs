import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2641
open Finset Function

variable {α : Type*} (R : α → α → Prop) (w : α → ℤ)

inductive Path : α → α → ℕ → ℤ → Prop where
  | nil (a) : Path a a 0 0
  | cons {a b c n z} : R a b → Path b c n z → Path a c (n + 1) (w a + z)

variable {R w}

theorem Path.join {a b c : α} {n m : ℕ} {u v : ℤ}
    (one : Path R w a b n u) (two : Path R w b c m v) : Path R w a c (n + m) (u + v) := by
  induction one with
  | nil => simpa using two
  | cons edge tail ih => simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, add_assoc] using Path.cons edge (ih two)

theorem Path.single {a b : α} (edge : R a b) : Path R w a b 1 (w a) := by
  simpa using Path.cons edge (Path.nil b (R:=R) (w:=w))

def pref (v : ℕ → α) (w : α → ℤ) (n : ℕ) := ∑ i ∈ range n, w (v i)

theorem pref_succ (v : ℕ → α) (w : α → ℤ) (n : ℕ) :
    pref v w (n + 1) = pref v w n + w (v n) := sum_range_succ ..

theorem Path.enumerate {a b : α} {n : ℕ} {z : ℤ} (p : Path R w a b n z) :
    ∃ v : ℕ → α, v 0 = a ∧ v n = b ∧ pref v w n = z ∧ ∀ i < n, R (v i) (v (i + 1)) := by
  induction p with
  | nil a => exact ⟨fun _ => a, rfl, rfl, by simp [pref], by simp⟩
  | @cons a b c n z edge tail ih =>
    obtain ⟨v, start, finish, weight, edges⟩ := ih
    let u : ℕ → α := fun i => Nat.casesOn i a v
    refine ⟨u, rfl, finish, ?_, ?_⟩
    · rw [pref, sum_range_succ']
      change (∑ i ∈ range n, w (v i)) + w a = w a + z
      rw [← weight, add_comm]; rfl
    · intro i hi
      cases i with
      | zero => simpa [u, start] using edge
      | succ i => exact edges i (by omega)

theorem segment (v : ℕ → α) (n : ℕ) (good : ∀ i < n, R (v i) (v (i + 1)))
    (a t : ℕ) (bound : a + t ≤ n) :
    Path R w (v a) (v (a + t)) t (pref v w (a + t) - pref v w a) := by
  induction t with
  | zero => simpa using (Path.nil (v a) (R:=R) (w:=w))
  | succ t ih =>
    have path := (ih (by omega)).join (Path.single (w:=w) (good (a + t) (by omega)))
    have eq : pref v w (a + (t + 1)) - pref v w a = (pref v w (a + t) - pref v w a) + w (v (a + t)) := by
      rw [← Nat.add_assoc, pref_succ]; ring
    rw [eq]; exact path

theorem segment_to (v : ℕ → α) (n : ℕ) (good : ∀ i < n, R (v i) (v (i + 1)))
    (a b : ℕ) (ab : a ≤ b) (bound : b ≤ n) :
    Path R w (v a) (v b) (b - a) (pref v w b - pref v w a) := by
  simpa only [Nat.add_sub_of_le ab] using segment (w:=w) v n good a (b - a) (by omega)

def potential (v : ℕ → α) (w : α → ℤ) (n i : ℕ) :=
  (n : ℤ) * pref v w i - (i : ℤ) * pref v w n

def reduced (v : ℕ → α) (w : α → ℤ) (n i j : ℕ) :=
  (n : ℤ) * w (v i) - pref v w n + potential v w n i - potential v w n j

theorem positive_chord (v : ℕ → α) (n i j : ℕ) (hi : i < n) (hj : j < n)
    (closed : v n = v 0) (negative : pref v w n < 0) (good : ∀ a < n, R (v a) (v (a + 1)))
    (minimal : ∀ a m z, m < n → Path R w a a m z → 0 ≤ z)
    (support : R (v i) (v j)) (diff : j ≠ (i + 1) % n) : 0 < reduced v w n i j := by
  have npos : 0 < n := by omega
  have successor : (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [successor] at diff
  have ni : (0 : ℤ) ≤ n := by positivity
  by_cases before : j ≤ i
  · have p := (segment_to (w:=w) v n good j i before (by omega)).join (Path.single (w:=w) support)
    have short : i - j + 1 < n := by split at diff <;> omega
    have bound := minimal _ _ _ short p
    have hl : 0 < (i : ℤ) + 1 - j := by omega
    have A := mul_nonneg ni bound
    have B := mul_neg_of_pos_of_neg hl negative
    unfold reduced potential
    linarith only [show 0 ≤ (n:ℤ) * (pref v w i - pref v w j + w (v i)) from A,
      show ((i:ℤ) + 1 - j) * pref v w n < 0 from B]
  · have gap : i + 1 < j := by split at diff <;> omega
    have p := ((segment_to (w:=w) v n good 0 i (by omega) (by omega)).join
      (Path.single (w:=w) support)).join (segment_to (w:=w) v n good j n (by omega) le_rfl)
    rw [closed] at p
    have short : (i - 0 + 1) + (n - j) < n := by omega
    have bound := minimal _ _ _ short p
    simp only [pref, range_zero, sum_empty, sub_zero] at bound
    have hl : 0 < (n:ℤ) + i + 1 - j := by omega
    have A := mul_nonneg ni bound
    have B := mul_neg_of_pos_of_neg hl negative
    unfold reduced potential
    change 0 ≤ (n:ℤ) * (pref v w i + w (v i) + (pref v w n - pref v w j)) at A
    linarith only [A, B]

end PEqualNP.Outside.L_lib_2641

namespace PEqualNP.Outside.L_lib_2641
open Finset Function
variable {α β : Type*} {R : α → α → Prop} {w : α → ℤ}

theorem rotate_index {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases last : i.val = k
    · have h : i = Fin.last k := Fin.ext last
      subst i
      simp
    · have lt : i.val < k := by omega
      simpa [Nat.mod_eq_of_lt (Nat.succ_lt_succ lt)] using congrArg Fin.val (finRotate_of_lt lt)

theorem rotate_next {n : ℕ} (v : ℕ → α) (closed : v n = v 0) (i : Fin n) :
    v (finRotate n i).val = v (i.val + 1) := by
  rw [rotate_index]
  by_cases h : i.val + 1 = n
  · simp [h, closed]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem rotate_reduced_zero {n : ℕ} (v : ℕ → α) (w : α → ℤ) (i : Fin n) :
    reduced v w n i.val (finRotate n i).val = 0 := by
  have wrap : potential v w n n = potential v w n 0 := by simp [potential, pref]
  have h : potential v w n (finRotate n i).val = potential v w n (i.val + 1) :=
    rotate_next (fun a => potential v w n a) wrap i
  unfold reduced
  rw [h]
  simp only [potential, pref_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem cycle_order {n : ℕ} (v : ℕ → α) (closed : v n = v 0)
    (negative : pref v w n < 0) (good : ∀ a < n, R (v a) (v (a + 1)))
    (minimal : ∀ a m z, m < n → Path R w a a m z → 0 ≤ z) :
    let val := fun i : Fin n => v i
    let P := fun i : Fin n => potential v w n i
    ∀ i j : Fin n, R (val i) (val j) → j ≠ finRotate n i → P j < P (finRotate n i) := by
  intro val P i j edge diff
  have dn : (j:ℕ) ≠ ((i:ℕ) + 1) % n := by
    rw [← rotate_index i]; exact fun h => diff (Fin.ext h)
  have plus := positive_chord v n i j i.isLt j.isLt closed negative good minimal edge dn
  have zero := rotate_reduced_zero v w i
  unfold reduced at plus zero
  dsimp [P]
  lia

theorem order_unique {ι : Type*} [Fintype ι] (P : ι → ℤ) (s t : Equiv.Perm ι)
    (strict : ∀ i, t i ≠ s i → P (t i) < P (s i)) : t = s := by
  ext i
  by_contra diff
  have le (j) : P (t j) ≤ P (s j) := by by_cases h : t j = s j; simp [h]; exact (strict j h).le
  have z := Finset.sum_lt_sum (fun j (_ : j ∈ univ) => le j) ⟨i, mem_univ i, strict i diff⟩
  rw [Equiv.sum_comp t P, Equiv.sum_comp s P] at z
  exact lt_irrefl _ z

structure NegativeCycle (α : Type*) (R : α → α → Prop) (w : α → ℤ) where
  length : ℕ
  vertices : Fin length ↪ α
  negative : ∑ i, w (vertices i) < 0
  edges : ∀ i, R (vertices i) (vertices (finRotate length i))
  unique : ∀ t : Equiv.Perm (Fin length), (∀ i, R (vertices i) (vertices (t i))) → t = finRotate length

theorem choose_cycle (existsPath : ∃ n a z, Path R w a a n z ∧ z < 0) :
    Nonempty (NegativeCycle α R w) := by
  classical
  let n := Nat.find existsPath
  obtain ⟨a, z, path, neg⟩ := Nat.find_spec existsPath
  obtain ⟨v, first, last, wp, edges⟩ := path.enumerate
  have wc : pref v w n < 0 := wp ▸ neg
  have cl : v n = v 0 := last.trans first.symm
  have small (a' m z') (lt : m < n) (p : Path R w a' a' m z') : 0 ≤ z' := by
    by_contra! neg'
    exact Nat.find_min existsPath lt ⟨a', z', p, neg'⟩
  let s := finRotate n
  let P := fun i : Fin n => potential v w n i.val
  have order : ∀ i j : Fin n, R (v i) (v j) → j ≠ s i → P j < P (s i) :=
    cycle_order v cl wc edges small
  have edge (i : Fin n) : R (v i) (v (s i).val) := by
    dsimp [s]; rw [rotate_next v cl i]; exact edges i i.isLt
  have inj : Injective (fun i : Fin n => v i) := by
    intro i j eq
    by_contra distinct
    have diff : s i ≠ s j := fun h => distinct (s.injective h)
    change v i.val = v j.val at eq
    have ei : R (v i) (v (s j).val) := by rw [eq]; exact edge j
    have ej : R (v j) (v (s i).val) := by rw [← eq]; exact edge i
    exact (lt_asymm (order i _ ei (Ne.symm diff))) (order j _ ej diff)
  refine ⟨⟨n, ⟨_, inj⟩, ?_, edge, fun t ok => order_unique P s t (fun i => order i (t i) (ok i))⟩⟩
  change (∑ i : Fin n, w (v i.val)) < 0
  rw [Fin.sum_univ_eq_sum_range (fun i => w (v i)) n]
  exact wc

theorem path_from_permutation [Fintype β] (f : β → α) (t : Equiv.Perm β)
    (edge : ∀ i, R (f i) (f (t i))) (neg : ∑ i, w (f i) < 0) :
    ∃ n a z, Path R w a a n z ∧ z < 0 := by
  classical
  let n := orderOf t
  let v := fun i (k : ℕ) => f ((t^k) i)
  have positive : 0 < n := orderOf_pos t
  have total : (∑ i, pref (v i) w n) = (n:ℤ) * ∑ i, w (f i) := by
    unfold pref
    rw [sum_comm]
    have each (k : ℕ) : (∑ i, w (v i k)) = ∑ i, w (f i) :=
      Equiv.sum_comp (t^k) (fun j => w (f j))
    simp_rw [each]
    simp
  obtain ⟨i, hi⟩ : ∃ i, pref (v i) w n < 0 := by
    by_contra! nonneg
    have lower := Finset.sum_nonneg (fun i (_:i ∈ univ) => nonneg i)
    rw [total] at lower
    exact (not_lt_of_ge lower) (mul_neg_of_pos_of_neg (by exact_mod_cast positive) neg)
  have steps (k : ℕ) (_ : k < n) : R (v i k) (v i (k + 1)) := by
    simpa [v, pow_succ', Equiv.Perm.mul_apply] using edge ((t^k) i)
  have p := segment_to (w:=w) (v i) n steps 0 n (by omega) le_rfl
  have close : v i n = v i 0 := by simp [v, n, pow_orderOf_eq_one]
  refine ⟨n, v i 0, _, ?_, hi⟩
  simpa only [close, Nat.sub_zero, pref, range_zero, sum_empty, sub_zero] using p

end PEqualNP.Outside.L_lib_2641

namespace PEqualNP.Outside.L_lib_2641
open Finset Function
variable {α : Type*} {R : α → α → Prop} {w : α → ℤ}

theorem NegativeCycle.on_subset (c : NegativeCycle α R w) :
    ∃ s : Finset α, (∑ i ∈ s, w i) < 0 ∧ ∃ σ : Equiv.Perm s,
       (∀ i : s, R i.val (σ i).val) ∧
       (∀ τ : Equiv.Perm s, (∀ i : s, R i.val (τ i).val) → τ = σ) ∧
       (∀ i j : s, ∃ l : ℕ, (σ^[l]) i = j) := by
  classical
  let s := univ.map c.vertices
  let f (i : Fin c.length) : s := ⟨c.vertices i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  have bij : Bijective f := by
    refine ⟨fun _ _ h => c.vertices.injective (congrArg Subtype.val h), ?_⟩
    intro j
    obtain ⟨i, _, hit⟩ := mem_map.mp j.property
    exact ⟨i, Subtype.ext hit⟩
  let e := Equiv.ofBijective f bij
  have forward (i) : (e i).val = c.vertices i := rfl
  have backward (j : s) : c.vertices (e.symm j) = j.val := by
    rw [← forward, e.apply_symm_apply]
  let σ := e.permCongr (finRotate c.length)
  have commute : Semiconj e (finRotate c.length) σ := by
    intro i
    simp [σ, Equiv.permCongr_apply]
  refine ⟨s, ?_, σ, ?_, ?_, ?_⟩
  · simpa [s] using c.negative
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← commute i, forward, forward]
    exact c.edges i
  · intro τ ok
    have lifted (i) : R (c.vertices i) (c.vertices ((e.symm.permCongr τ) i)) := by
      simpa only [Equiv.permCongr_apply, Equiv.symm_symm, backward, forward] using ok (e i)
    have uniq := c.unique _ lifted
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    have val := congrArg (fun q : Equiv.Perm (Fin c.length) => e (q i)) uniq
    simpa [σ, Equiv.permCongr_apply] using val
  · intro i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    have := a.neZero
    let k := b - a
    refine ⟨k.val, ?_⟩
    rw [← (commute.iterate_right k.val) a, ← finCycle_eq_finRotate_iterate]
    simp [finCycle_apply, k]

end PEqualNP.Outside.L_lib_2641

namespace PEqualNP.Outside.L_lib_2641
open Finset Function Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
abbrev Board (A : Bool → Matrix ι ι K) (x : ι → Bool) : Matrix ι ι K := fun i j => A (x i) i j

def difference (x y : ι → Bool) := univ.filter (fun i => x i ≠ y i)

def toggle (x : ι → Bool) (s : Finset ι) := fun i => if i ∈ s then !(x i) else x i

theorem toggle_difference (x y : ι → Bool) : toggle x (difference x y) = y := by
  funext i
  cases h : x i <;> cases k : y i <;> simp [toggle, difference, h, k]

theorem difference_toggle (x : ι → Bool) (s : Finset ι) : difference x (toggle x s) = s := by
  ext i
  by_cases h : i ∈ s <;> cases hx : x i <;> simp [toggle, difference, h]

def opposite (A : Bool → Matrix ι ι K) (x : ι → Bool) : Matrix ι ι K := fun i j => A (!(x i)) i j

noncomputable def cross (A : Bool → Matrix ι ι K) (x : ι → Bool) := opposite A x * (Board A x)⁻¹

def principal (M : Matrix ι ι K) (s : Finset ι) : Matrix s s K := M.submatrix Subtype.val Subtype.val

theorem row_switch (A : Bool → Matrix ι ι K) (x : ι → Bool) (s : Finset ι)
    (feas : (Board A x).det ≠ 0) :
    (Board A (toggle x s)) * (Board A x)⁻¹ =
      fun i j => if i ∈ s then cross A x i j else (1 : Matrix ι ι K) i j := by
  ext i j
  by_cases h : i ∈ s
  · simp [Matrix.mul_apply, Board, toggle, h, cross, opposite]
  · have eq := congrFun (congrFun (Matrix.mul_nonsing_inv (Board A x) (isUnit_iff_ne_zero.mpr feas)) i) j
    simpa [Matrix.mul_apply, Board, toggle, h] using eq

theorem det_switched (M : Matrix ι ι K) (s : Finset ι) :
    Matrix.det (fun i j => if i ∈ s then M i j else (1 : Matrix ι ι K) i j) =
    (principal M s).det := by
  classical
  let X : Matrix ι ι K := fun i j => if i ∈ s then M i j else (1 : Matrix ι ι K) i j
  let e := Equiv.sumCompl (fun i => i ∈ s)
  let Y : Matrix s {i // i ∉ s} K := M.submatrix Subtype.val Subtype.val
  have block : X.submatrix e e = Matrix.fromBlocks (principal M s) Y 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (if i.val ∈ s then M i.val j.val else _) = M i.val j.val
        exact ite_eq_left i.property
      | inr j =>
        change (if i.val ∈ s then M i.val j.val else _) = M i.val j.val
        exact ite_eq_left i.property
    | inr i =>
      cases j with
      | inl j =>
        have dif : i.val ≠ j.val := fun hh => i.property (hh ▸ j.property)
        change (if i.val ∈ s then _ else (1 : Matrix ι ι K) i.val j.val) = 0
        simp [i.property, dif]
      | inr j =>
        change (if i.val ∈ s then _ else (1 : Matrix ι ι K) i.val j.val) =
          (1 : Matrix {i // i∉s} {i // i∉s} K) i j
        simp [i.property, Matrix.one_apply, Subtype.ext_iff]
  change X.det = _
  calc X.det = (X.submatrix e e).det := (Matrix.det_reindex_self e.symm X).symm
       _ = _ := by rw [block, Matrix.det_fromBlocks_zero₂₁]; simp

theorem pivot_minor (A : Bool → Matrix ι ι K) (x : ι → Bool) (s : Finset ι)
    (feas : (Board A x).det ≠ 0) :
    (Board A (toggle x s)).det ≠ 0 ↔ (principal (cross A x) s).det ≠ 0 := by
  have h := congrArg Matrix.det (row_switch A x s feas)
  rw [Matrix.det_mul, det_switched, Matrix.det_nonsing_inv] at h
  rw [← h, mul_ne_zero_iff]
  simp [feas]

def Term (M : Matrix ι ι K) (t : Equiv.Perm ι) := ∀ i, M i (t i) ≠ 0

theorem term_of_det (M : Matrix ι ι K) (h : M.det ≠ 0) : ∃ t, Term M t := by
  classical
  by_contra! absent
  apply h
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro t _
  have failure := absent t
  unfold Term at failure
  push Not at failure
  obtain ⟨i, bad⟩ := failure
  have prod : (∏ j, M.transpose (t j) j) = 0 := Finset.prod_eq_zero (mem_univ i) bad
  rw [prod, mul_zero]

theorem det_of_unique_term (M : Matrix ι ι K) (t : Equiv.Perm ι)
    (term : Term M t) (only : ∀ s, Term M s → s = t) : M.det ≠ 0 := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_eq_single t]
  · apply mul_ne_zero
    · rcases Int.units_eq_one_or (Equiv.Perm.sign t) with h | h <;> simp [h]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => term i)
  · intro b _ dif
    have h : ¬Term M b := fun h => dif (only b h)
    unfold Term at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have prod : (∏ j, M.transpose (b j) j) = 0 := Finset.prod_eq_zero (mem_univ i) hi
    rw [prod, mul_zero]
  · simp

end PEqualNP.Outside.L_lib_2641

namespace PEqualNP.Outside.L_lib_2641
open Finset Function Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def price (g : ι → Bool → ℤ) (x : ι → Bool) := ∑ i, g i (x i)
def delta (g : ι → Bool → ℤ) (x : ι → Bool) (i : ι) := g i (!(x i)) - g i (x i)

theorem sum_delta (g : ι → Bool → ℤ) (x : ι → Bool) (s : Finset ι) :
    price g (toggle x s) - price g x = ∑ i ∈ s, delta g x i := by
  unfold price
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, if i ∈ s then delta g x i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [toggle, delta, h]
    _ = _ := by rw [← sum_filter]; simp

def Pivot (A : Bool → Matrix ι ι K) (x y : ι → Bool) :=
  let s := difference x y
  ∃ t : Equiv.Perm s, Term (principal (cross A x) s) t ∧
    (∀ u, Term (principal (cross A x) s) u → u = t) ∧
    ∀ i j : s, ∃ l : ℕ, (t^[l]) i = j

theorem improving_pivot (A : Bool → Matrix ι ι K) (g : ι → Bool → ℤ) (x : ι → Bool)
    (ok : (Board A x).det ≠ 0) (better : ∃ y, (Board A y).det ≠ 0 ∧ price g y < price g x) :
    ∃ z, (Board A z).det ≠ 0 ∧ price g z < price g x ∧ Pivot A x z := by
  classical
  obtain ⟨y, fy, dec⟩ := better
  let s := difference x y
  have changed : toggle x s = y := toggle_difference x y
  have good := (pivot_minor A x s ok).mp (changed ▸ fy)
  obtain ⟨t, edges⟩ := term_of_det _ good
  have loss : (∑ i : s, delta g x i.val) < 0 := by
    rw [Finset.sum_coe_sort, ← sum_delta, changed]
    omega
  let R := fun i j => cross A x i j ≠ 0
  obtain ⟨cy⟩ := choose_cycle (R:=R) (w:=delta g x)
    (path_from_permutation (R:=R) (w:=delta g x) (fun i : s => i.val) t edges loss)
  obtain ⟨D, neg, σ, valid, unique, orbit⟩ := cy.on_subset
  have permitted : Term (principal (cross A x) D) σ := valid
  have sole : ∀ b, Term (principal (cross A x) D) b → b = σ := unique
  refine ⟨toggle x D, (pivot_minor A x D ok).mpr (det_of_unique_term _ _ permitted sole), ?_, ?_⟩
  · have cost := sum_delta g x D
    omega
  · unfold Pivot
    rw [difference_toggle]
    exact ⟨σ, permitted, sole, orbit⟩

end PEqualNP.Outside.L_lib_2641

namespace PEqualNP.Outside.L_lib_2641
open Finset Function

theorem bounded_descent {α : Type*} (feasible : α → Prop) (price : α → ℤ)
    (pivot : α → α → Prop) (base : ℤ)
    (lower : ∀ x, feasible x → base ≤ price x)
    (improve : ∀ x, feasible x → (∃ z, feasible z ∧ price z < price x) →
      ∃ y, feasible y ∧ price y < price x ∧ pivot x y)
    (fuel : ℕ) (x : α) (ok : feasible x) (cap : price x ≤ base + fuel) :
    ∃ m ≤ fuel, ∃ walk : ℕ → α, walk 0 = x ∧
      (∀ l < m, feasible (walk l) ∧ price (walk (l + 1)) < price (walk l) ∧ pivot (walk l) (walk (l + 1))) ∧
      feasible (walk m) ∧ ∀ z, feasible z → price (walk m) ≤ price z := by
  induction fuel generalizing x with
  | zero =>
    refine ⟨0, le_rfl, fun _ => x, rfl, by simp, ok, ?_⟩
    intro z hz
    change price x ≤ price z
    have := lower z hz
    omega
  | succ n ih =>
    by_cases better : ∃ z, feasible z ∧ price z < price x
    · obtain ⟨y, fy, dec, edge⟩ := improve x ok better
      obtain ⟨m, h, u, start, steps, final, optimal⟩ := ih y fy (by omega)
      let v (k : ℕ) : α := Nat.casesOn k x u
      refine ⟨m + 1, by omega, v, rfl, ?_, final, optimal⟩
      intro l hl
      cases l with
      | zero => simpa [v, start] using And.intro ok (And.intro dec edge)
      | succ l => exact steps l (by omega)
    · refine ⟨0, by omega, fun _ => x, rfl, by simp, ok, ?_⟩
      intro z hz
      by_contra! h
      exact better ⟨z, hz, h⟩

end PEqualNP.Outside.L_lib_2641

open PEqualNP.Outside.L_lib_2641 in
theorem PEqualNP.Outside.L_lib_2641 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h p : Nat), Nat.Prime p →
  ∀ (A : Bool → Matrix (Fin h) (Fin h) (ZMod p))
    (c : Fin h → Bool → Int) (bit : Fin h → Bool → Bool),
    let B : (Fin h → Bool) → Matrix (Fin h) (Fin h) (ZMod p) := fun x i j => A (x i) i j
    let cost := fun (x : Fin h → Bool) => ∑ i, c i (x i)
    let fine := fun (x : Fin h → Bool) =>
      ∑ i, (2 * c i (x i) + if bit i (x i) then (1 : Int) else 0)
    let pivot := fun (x y : Fin h → Bool) =>
      let S := Finset.univ.filter (fun i => x i ≠ y i)
      let O : Matrix (Fin h) (Fin h) (ZMod p) := fun i j => A (!(x i)) i j
      let M := O * (B x)⁻¹
      let term := fun (σ : Equiv.Perm ↥S) =>
        ∀ i : ↥S, M i.val (σ i).val ≠ 0
      ∃ σ : Equiv.Perm ↥S, term σ ∧ (∀ τ, term τ → τ = σ) ∧
        ∀ i j : ↥S, ∃ l : Nat, (σ^[l]) i = j
    ∀ b : Fin h → Bool, Matrix.det (B b) ≠ 0 →
      (∀ x, Matrix.det (B x) ≠ 0 → cost b ≤ cost x) →
      ∃ m ≤ h, ∃ walk : Nat → Fin h → Bool, walk 0 = b ∧
        (∀ l < m, Matrix.det (B (walk l)) ≠ 0 ∧
          fine (walk (l+1)) < fine (walk l) ∧ pivot (walk l) (walk (l+1))) ∧
        Matrix.det (B (walk m)) ≠ 0 ∧
        ∀ x, Matrix.det (B x) ≠ 0 → fine (walk m) ≤ fine x) := by
  classical
  intro h p hp A c bit
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  intro B cost fine pivot b feas cheapest
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let _ : DecidableEq (Fin h) := fun _ _ => Classical.propDecidable _
  let g (i : Fin h) (q : Bool) := 2 * c i q + if bit i q then (1 : ℤ) else 0
  let perturb (x : Fin h → Bool) := ∑ i, if bit i (x i) then (1 : ℤ) else 0
  have price_eq (x : Fin h → Bool) : price g x = 2 * price c x + perturb x := by
    simp [price, g, perturb, Finset.sum_add_distrib, Finset.mul_sum]
  have limits (x : Fin h → Bool) : 0 ≤ perturb x ∧ perturb x ≤ h := by
    constructor
    · apply Finset.sum_nonneg
      intro i _
      split <;> first | exact le_rfl | exact zero_le_one
    · calc
        perturb x ≤ ∑ _i : Fin h, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          split <;> first | exact le_rfl | exact zero_le_one
        _ = (h : ℤ) := by simp
  change ∀ x, (Board A x).det ≠ 0 → price c b ≤ price c x at cheapest
  change (Board A b).det ≠ 0 at feas
  have pp : pivot = Pivot A := by
    funext x y
    let s := Finset.univ.filter (fun i => x i ≠ y i)
    have same : s = difference x y := by ext i; simp [s, difference]
    change (∃ t : Equiv.Perm s, Term (principal (cross A x) s) t ∧
      (∀ u, Term (principal (cross A x) s) u → u = t) ∧
      ∀ i j : s, ∃ l : ℕ, (t^[l]) i = j) = Pivot A x y
    rw [same]
    rfl
  rw [pp]
  apply bounded_descent (fun x => (Board A x).det ≠ 0) (price g) (Pivot A) (2 * price c b)
  · intro x ok
    rw [price_eq]
    exact (mul_le_mul_of_nonneg_left (cheapest x ok) zero_le_two).trans (le_add_of_nonneg_right (limits x).1)
  · exact improving_pivot A g
  · exact feas
  · rw [price_eq]
    exact add_le_add le_rfl (limits b).2
