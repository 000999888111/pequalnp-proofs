import Mathlib.Tactic.ByContra
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2502_aux

open scoped BigOperators

def between {α : Type*} [LinearOrder α] (a b x : α) : Prop :=
  min a b < x ∧ x < max a b

def separates {α : Type*} [LinearOrder α] (a b i j : α) : Prop :=
  ¬ (between a b i ↔ between a b j)

def side {n : ℕ} (o : Fin n ≃ Fin n) (a b x : Fin n) : Prop :=
  between (o a) (o b) (o x)

def cross {n : ℕ} (o : Fin n ≃ Fin n) (a b i j : Fin n) : Prop :=
  ¬ (side o a b i ↔ side o a b j)

def separationBit {α : Type*} [LinearOrder α] (a b i j : α) : Bool :=
  (decide (min a b < i ∧ i < max a b)) != (decide (min a b < j ∧ j < max a b))

theorem separationBit_spec {α : Type*} [LinearOrder α] (a b i j : α) :
    separationBit a b i j = true ↔ separates a b i j := by
  unfold separationBit separates between
  by_cases hi : min a b < i ∧ i < max a b <;>
    by_cases hj : min a b < j ∧ j < max a b <;> simp only [hi, hj] <;> decide

theorem finFour_vote :
    ∀ a b i j : Fin 4, [a,b,i,j].Nodup →
      (if separationBit a b i j then (1 : ℕ) else 0) +
      (if separationBit a i b j then (1 : ℕ) else 0) +
      (if separationBit a j b i then (1 : ℕ) else 0) = 1 := by
  decide +kernel

def predecessors {α : Type*} [LinearOrder α] (x : Fin 4 → α) (i : Fin 4) :
    Finset (Fin 4) :=
  Finset.univ.filter fun s => x s < x i

theorem predecessors_card_lt {α : Type*} [LinearOrder α] (x : Fin 4 → α) (i : Fin 4) :
    (predecessors x i).card < 4 := by
  have sub : predecessors x i ⊆ Finset.univ.erase i := by
    intro k hk
    have him : x k < x i := (Finset.mem_filter.mp hk).2
    exact Finset.mem_erase.mpr ⟨fun h => (lt_irrefl (x i)) (h ▸ him), Finset.mem_univ _⟩
  have hc := Finset.card_mono sub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
  omega

def rankOf {α : Type*} [LinearOrder α] (x : Fin 4 → α) (i : Fin 4) : Fin 4 :=
  ⟨(predecessors x i).card, predecessors_card_lt x i⟩

theorem rankOf_lt {α : Type*} [LinearOrder α] (x : Fin 4 → α) (i j : Fin 4) :
    x i < x j ↔ rankOf x i < rankOf x j := by
  change x i < x j ↔ (predecessors x i).card < (predecessors x j).card
  constructor
  · intro h
    have sub : predecessors x i ⊆ predecessors x j := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hk).2).trans h⟩
    have hi : i ∈ predecessors x j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hnot : i ∉ predecessors x i := by simp [predecessors]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun he => hnot (by rwa [he])⟩
  · intro h
    by_contra! hji
    have sub : predecessors x j ⊆ predecessors x i := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le ((Finset.mem_filter.mp hk).2) hji⟩
    exact (not_le_of_gt h) (Finset.card_mono sub)

theorem rankOf_injective {α : Type*} [LinearOrder α] {x : Fin 4 → α}
    (hx : Function.Injective x) : Function.Injective (rankOf x) := by
  intro i j h
  apply hx
  rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
  · exact False.elim ((ne_of_lt ((rankOf_lt x i j).mp hlt)) h)
  · exact heq
  · exact False.elim ((ne_of_lt ((rankOf_lt x j i).mp hgt)) h.symm)

theorem rankOf_between {α : Type*} [LinearOrder α] (x : Fin 4 → α) (s t u : Fin 4) :
    between (x s) (x t) (x u) ↔ between (rankOf x s) (rankOf x t) (rankOf x u) := by
  simp only [between, min_lt_iff, lt_max_iff]
  rw [rankOf_lt x s u, rankOf_lt x t u, rankOf_lt x u s, rankOf_lt x u t]

theorem quartet_vote {n : ℕ} (o : Fin n ≃ Fin n) (a b i j : Fin n)
    (h : [a,b,i,j].Nodup) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (if cross o a b i j then (1 : ℕ) else 0) +
    (if cross o a i b j then (1 : ℕ) else 0) +
    (if cross o a j b i then (1 : ℕ) else 0) = 1 := by
  classical
  let y : Fin 4 → Fin n := fun k => ([a,b,i,j] : List (Fin n))[k.val]'(by
    have hlt := k.isLt
    simpa using hlt)
  let x : Fin 4 → Fin n := o ∘ y
  have hy : Function.Injective y := List.nodup_iff_injective_getElem.mp h
  have hx : Function.Injective x := o.injective.comp hy
  let r := rankOf x
  have hr : Function.Injective r := rankOf_injective hx
  have hrn : [r 0, r 1, r 2, r 3].Nodup := by
    have h0 : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
    simpa only [List.map_cons, List.map_nil] using h0.map hr
  have hb (s t u : Fin 4) : between (x s) (x t) (x u) ↔ between (r s) (r t) (r u) :=
    rankOf_between x s t u
  have hsep (s t u v : Fin 4) :
      separationBit (r s) (r t) (r u) (r v) = true ↔
        separates (x s) (x t) (x u) (x v) := by
    unfold separates
    rw [separationBit_spec]
    unfold separates
    rw [hb s t u, hb s t v]
  have indicator (s t u v : Fin 4) :
      (if separationBit (r s) (r t) (r u) (r v) then (1 : ℕ) else 0) =
        (if separates (x s) (x t) (x u) (x v) then 1 else 0) := by
    by_cases hbit : separationBit (r s) (r t) (r u) (r v) = true
    · have hs := (hsep s t u v).mp hbit
      simp [hbit, hs]
    · have hs : ¬ separates (x s) (x t) (x u) (x v) := fun h => hbit ((hsep s t u v).mpr h)
      have hb := Bool.eq_false_of_not_eq_true hbit
      simp [hb, hs]
  have hv := finFour_vote (r 0) (r 1) (r 2) (r 3) hrn
  change (if separates (x 0) (x 1) (x 2) (x 3) then (1 : ℕ) else 0) +
      (if separates (x 0) (x 2) (x 1) (x 3) then (1 : ℕ) else 0) +
      (if separates (x 0) (x 3) (x 1) (x 2) then (1 : ℕ) else 0) = 1
  simpa only [indicator] using hv

noncomputable def crossCount {n q : ℕ} (ord : Fin q → Fin n ≃ Fin n)
    (a b i j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun t => cross (ord t) a b i j).card

theorem quartet_count {n q : ℕ} (ord : Fin q → Fin n ≃ Fin n)
    {a b i j : Fin n} (h : [a,b,i,j].Nodup) :
    crossCount ord a b i j + crossCount ord a i b j + crossCount ord a j b i = q := by
  classical
  have sum_eq : (∑ t : Fin q,
      ((if cross (ord t) a b i j then (1 : ℕ) else 0) +
       (if cross (ord t) a i b j then (1 : ℕ) else 0) +
       (if cross (ord t) a j b i then (1 : ℕ) else 0))) = q := by
    calc
      _ = ∑ _t : Fin q, (1 : ℕ) := Finset.sum_congr rfl fun t _ =>
        quartet_vote (ord t) a b i j h
      _ = _ := by simp
  simpa [Finset.sum_add_distrib, Finset.sum_boole, crossCount] using sum_eq

theorem quartet_reorder {α : Type*} {a b i j : α} (h : [a,b,i,j].Nodup) :
    [a,i,b,j].Nodup ∧ [a,j,b,i].Nodup := by
  have h1 : [a,b,i,j].Perm [a,i,b,j] := (List.Perm.swap i b [j]).cons a
  have h2 : [a,b,i,j].Perm [a,b,j,i] := ((List.Perm.swap j i []).cons b).cons a
  have h3 : [a,b,j,i].Perm [a,j,b,i] := (List.Perm.swap j b [i]).cons a
  exact ⟨h1.nodup_iff.mp h, (h2.trans h3).nodup_iff.mp h⟩

theorem cross_count_bounds {n q m : ℕ} (ord : Fin q → Fin n ≃ Fin n)
    (h : ∀ a b i j : Fin n, [a,b,i,j].Nodup → crossCount ord a b i j + m ≤ q)
    {a b i j : Fin n} (hn : [a,b,i,j].Nodup) :
    2*m ≤ crossCount ord a b i j + q ∧ crossCount ord a b i j + m ≤ q := by
  obtain ⟨hn1, hn2⟩ := quartet_reorder hn
  have s := quartet_count ord hn
  have b1 := h a i b j hn1
  have b2 := h a j b i hn2
  exact ⟨by omega, h a b i j hn⟩

theorem three_m_le_two_q {n q m : ℕ} (hn : 4 ≤ n) (ord : Fin q → Fin n ≃ Fin n)
    (h : ∀ a b i j : Fin n, [a,b,i,j].Nodup → crossCount ord a b i j + m ≤ q) :
    3*m ≤ 2*q := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let i : Fin n := ⟨2, by omega⟩
  let j : Fin n := ⟨3, by omega⟩
  have hn' : [a,b,i,j].Nodup := by
    simp [a, b, i, j, List.nodup_cons, Fin.ext_iff]
  have hb := cross_count_bounds ord h hn'
  omega

noncomputable def signAt {n : ℕ} (o : Fin n ≃ Fin n) (a b i : Fin n) : ℝ := by
  classical
  exact if side o a b i then 1 else -1

theorem sign_mul {n : ℕ} (o : Fin n ≃ Fin n) (a b i j : Fin n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    signAt o a b i * signAt o a b j =
      1 - 2*(if cross o a b i j then (1 : ℝ) else 0) := by
  classical
  by_cases hi : side o a b i <;> by_cases hj : side o a b j <;>
    norm_num [signAt, cross, hi, hj]

theorem sign_gram {n q : ℕ} (ord : Fin q → Fin n ≃ Fin n) (a b i j : Fin n) :
    (∑ t : Fin q, signAt (ord t) a b i * signAt (ord t) a b j) =
      (q : ℝ) - 2*(crossCount ord a b i j : ℝ) := by
  classical
  simp_rw [sign_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, crossCount]
  simp

theorem sign_gram_diag {n q : ℕ} (ord : Fin q → Fin n ≃ Fin n) (a b i : Fin n) :
    (∑ t : Fin q, signAt (ord t) a b i * signAt (ord t) a b i) = q := by
  rw [sign_gram]
  simp [crossCount, cross]

theorem shifted_gram_abs_le {n q m : ℕ} (hn : 4 ≤ n) (ord : Fin q → Fin n ≃ Fin n)
    (h : ∀ a b i j : Fin n, [a,b,i,j].Nodup → crossCount ord a b i j + m ≤ q)
    {a b i j : Fin n} (hnodup : [a,b,i,j].Nodup) :
    |(∑ t : Fin q, signAt (ord t) a b i * signAt (ord t) a b j) -
      ((q : ℝ) - (m : ℝ))| ≤ ((2*q - 3*m : ℕ) : ℝ) := by
  obtain ⟨l, u⟩ := cross_count_bounds ord h hnodup
  have le₁ : 2 * (m : ℝ) ≤ (crossCount ord a b i j : ℝ) + (q : ℝ) := by exact_mod_cast l
  have le₂ : (crossCount ord a b i j : ℝ) + (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast u
  rw [sign_gram, Nat.cast_sub (three_m_le_two_q hn ord h)]
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PEqualNP.Outside.L_lib_2502_aux

namespace PEqualNP.Outside.L_lib_2502
open Matrix Finset Unitary
open scoped BigOperators

section Moments
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_square_eigenvalues (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
  let D : Matrix ι ι ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let U := hA.eigenvectorUnitary
  have hdiag : Unitary.conjStarAlgAut ℝ _ U D = A := hA.spectral_theorem.symm
  have hmul : A * A = Unitary.conjStarAlgAut ℝ _ U (D * D) := by
    rw [map_mul, hdiag]
  rw [hmul, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
  simp [D, diagonal_mul_diagonal, pow_two]

lemma squared_trace_le_rank (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (∑ i, ∑ j, (A i j) ^ 2) := by
  classical
  let eigen := hA.eigenvalues
  let nz := univ.filter fun i => eigen i ≠ 0
  have hnz : A.rank = nz.card := by
    rw [hA.rank_eq_card_non_zero_eigs]
    exact Fintype.card_subtype (fun i => eigen i ≠ 0)
  have hsum : ∀ (k : ℕ), 0 < k → (∑ i ∈ nz, eigen i ^ k) = ∑ i, eigen i ^ k := by
    intro k hk
    change (∑ i ∈ univ.filter (fun i => eigen i ≠ 0), eigen i ^ k) = ∑ i, eigen i ^ k
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : eigen i = 0
    · simp [hi, zero_pow (Nat.ne_of_gt hk)]
    · simp [hi]
  have h₁ : (∑ i ∈ nz, eigen i) = ∑ i, eigen i := by simpa using (hsum 1 (by decide))
  have h₂ : (∑ i ∈ nz, eigen i ^ 2) = ∑ i, eigen i ^ 2 := hsum 2 (by decide)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq nz eigen (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  rw [h₁,h₂] at hcs
  have ht : A.trace = ∑ i, eigen i := by simpa [eigen] using hA.trace_eq_sum_eigenvalues
  have hf : (A*A).trace = ∑ i, ∑ j, (A i j)^2 := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hsym : A j i = A i j := by simpa using hA.apply i j
    rw [hsym,pow_two]
  rw [ht,hnz, ← hf, trace_square_eigenvalues A hA]
  simpa [eigen, mul_comm, nsmul_eq_mul] using hcs

lemma row_square_bound (A : Matrix ι ι ℝ) (a b : ℝ) (hb : 0 ≤ b)
    (hd : ∀ i, A i i = a) (ho : ∀ i j, i ≠ j → |A i j| ≤ b) (i : ι) :
    ∑ j, (A i j)^2 ≤ a^2 + ((Fintype.card ι - 1 : ℕ) : ℝ)*b^2 := by
  have s : (∑ j ∈ univ.erase i, (A i j)^2) ≤ ∑ _j ∈ univ.erase i, b^2 := by
    refine Finset.sum_le_sum (fun j hj => sq_le_sq.mpr ?_)
    exact (ho i j (mem_erase.mp hj).1.symm).trans_eq (abs_of_nonneg hb).symm
  have hcard : (univ.erase i : Finset ι).card = Fintype.card ι - 1 :=
    (card_erase_of_mem (mem_univ i)).trans (by simp)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at s
  have hd' := Finset.sum_erase_add (univ : Finset ι) (fun j => (A i j)^2) (mem_univ i)
  rw [← hd', hd i]
  linarith only [s]

lemma moment_inequality [Nonempty ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (a b : ℝ) (hb : 0 ≤ b) (hd : ∀ i, A i i = a)
    (ho : ∀ i j, i ≠ j → |A i j| ≤ b) (r : ℕ) (hr : A.rank ≤ r) :
    (Fintype.card ι : ℝ)*a^2 ≤ (r : ℝ)*(a^2 + ((Fintype.card ι - 1 : ℕ) : ℝ)*b^2) := by
  let d : ℝ := Fintype.card ι
  let cap := a^2 + ((Fintype.card ι - 1 : ℕ) : ℝ)*b^2
  have hdpos : 0 < d := by
    dsimp only [d]
    exact_mod_cast Fintype.card_pos (α := ι)
  have ht : A.trace = d*a := by
    simp [Matrix.trace, hd, d, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ ∑ i, ∑ j, (A i j)^2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hsum : (∑ i, ∑ j, (A i j)^2) ≤ d*cap := by
    calc (∑ i, ∑ j, (A i j)^2) ≤ ∑ _i : ι, cap :=
           Finset.sum_le_sum (fun i _ => row_square_bound A a b hb hd ho i)
      _ = d*cap := by simp [d, nsmul_eq_mul]
  have hrc : (A.rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hbig : (d*a)^2 ≤ (r : ℝ)*(d*cap) := by
    rw [← ht]
    exact (squared_trace_le_rank A hA).trans
      ((mul_le_mul_of_nonneg_right hrc hn).trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
  have hcancel : d*(d*a^2) ≤ d*((r : ℝ)*cap) := by
    calc d*(d*a^2) = (d*a)^2 := by ring
      _ ≤ (r : ℝ)*(d*cap) := hbig
      _ = d*((r : ℝ)*cap) := by ring
  exact le_of_mul_le_mul_left hcancel hdpos

end Moments

end PEqualNP.Outside.L_lib_2502

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_2502

private theorem monomial_rank {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (sign : ι → Fin q → ℝ) (hs : ∀ i k, sign i k ^ 2 = 1) (shift : ℝ) (h : ℕ) :
    (Matrix.of (fun i j : ι => ((∑ k, sign i k * sign j k) - shift) ^ h)).rank ≤
      ∑ j ∈ Finset.range (min q h + 1), Nat.choose q j := by
  classical
  let squarefree (s : Finset (Fin q)) : ι → ℝ := fun i => ∏ k ∈ s, sign i k
  let indices (d : ℕ) : Finset (Finset (Fin q)) :=
    (Finset.range (min q d + 1)).biUnion
      (fun r => (Finset.univ : Finset (Fin q)).powersetCard r)
  let vectors (d : ℕ) : Finset (ι → ℝ) := (indices d).image squarefree
  let V (d : ℕ) : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (vectors d : Set (ι → ℝ))
  have mem_indices (d : ℕ) (s : Finset (Fin q)) : s ∈ indices d ↔ s.card ≤ d := by
    unfold indices
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, hrs⟩
      have hrd : r ≤ min q d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [(Finset.mem_powersetCard.mp hrs).2]
      exact hrd.trans (min_le_right q d)
    · intro hd
      have hq : s.card ≤ q := by simpa only [Fintype.card_fin] using s.card_le_univ
      exact ⟨s.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hq hd)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have generator_mem (d : ℕ) (s : Finset (Fin q)) (hd : s.card ≤ d) : squarefree s ∈ V d := by
    change squarefree s ∈ Submodule.span ℝ (vectors d : Set (ι → ℝ))
    apply Submodule.subset_span
    change squarefree s ∈ (indices d).image squarefree
    exact Finset.mem_image.mpr ⟨s, (mem_indices d s).mpr hd, rfl⟩
  have Vsucc (d : ℕ) : V d ≤ V (d + 1) := by
    change Submodule.span ℝ (vectors d : Set (ι → ℝ)) ≤ V (d + 1)
    apply Submodule.span_le.mpr
    intro f hf
    change f ∈ (indices d).image squarefree at hf
    rcases Finset.mem_image.mp hf with ⟨s, hs', rfl⟩
    exact generator_mem (d + 1) s (((mem_indices d s).mp hs').trans (Nat.le_succ d))
  have sign_mul_mem (d : ℕ) (k : Fin q) {f : ι → ℝ} (hf : f ∈ V d) :
      (fun i => sign i k * f i) ∈ V (d + 1) := by
    change f ∈ Submodule.span ℝ (vectors d : Set (ι → ℝ)) at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      change x ∈ (indices d).image squarefree at hx
      rcases Finset.mem_image.mp hx with ⟨s, hsi, rfl⟩
      have hsd : s.card ≤ d := (mem_indices d s).mp hsi
      by_cases hk : k ∈ s
      · have heq : (fun i => sign i k * squarefree s i) = squarefree (s.erase k) := by
          funext i
          change sign i k * (∏ a ∈ s, sign i a) = ∏ a ∈ s.erase k, sign i a
          rw [← Finset.mul_prod_erase s (sign i) hk, ← mul_assoc, ← pow_two, hs i k, one_mul]
        rw [heq]
        exact generator_mem (d + 1) (s.erase k)
          ((Finset.card_erase_le.trans hsd).trans (Nat.le_succ d))
      · have heq : (fun i => sign i k * squarefree s i) = squarefree (insert k s) := by
          funext i
          change sign i k * (∏ a ∈ s, sign i a) = ∏ a ∈ insert k s, sign i a
          exact (Finset.prod_insert hk).symm
        rw [heq]
        exact generator_mem (d + 1) (insert k s)
          ((Finset.card_insert_le k s).trans (Nat.add_le_add_right hsd 1))
    | zero =>
      have heq : (fun i : ι => sign i k * (0 : ι → ℝ) i) = (0 : ι → ℝ) := by
        funext i
        simp
      rw [heq]
      exact (V (d + 1)).zero_mem
    | add x y _ _ ihx ihy =>
      have heq : (fun i => sign i k * (x + y) i) =
          (fun i => sign i k * x i) + (fun i => sign i k * y i) := by
        funext i
        exact mul_add _ _ _
      rw [heq]
      exact (V (d + 1)).add_mem ihx ihy
    | smul a x _ ih =>
      have heq : (fun i => sign i k * (a • x) i) = a • (fun i => sign i k * x i) := by
        funext i
        change sign i k * (a * x i) = a * (sign i k * x i)
        exact mul_left_comm _ _ _
      rw [heq]
      exact (V (d + 1)).smul_mem a ih
  let dotDiff (i j : ι) : ℝ := (∑ k, sign i k * sign j k) - shift
  let colPow (d : ℕ) (j : ι) : ι → ℝ := fun i => dotDiff i j ^ d
  have col_mem (d : ℕ) (j : ι) : colPow d j ∈ V d := by
    induction d with
    | zero =>
      have heq : colPow 0 j = squarefree ∅ := by
        funext i
        simp [colPow, squarefree]
      rw [heq]
      exact generator_mem 0 ∅ (by simp)
    | succ d ih =>
      let terms (k : Fin q) : ι → ℝ := sign j k • (fun i => sign i k * colPow d j i)
      have hsum : (∑ k, terms k) ∈ V (d + 1) := by
        apply (V (d + 1)).sum_mem
        intro k _
        exact (V (d + 1)).smul_mem _ (sign_mul_mem d k ih)
      have hsub : shift • colPow d j ∈ V (d + 1) := (V (d + 1)).smul_mem _ (Vsucc d ih)
      have heq : colPow (d + 1) j = (∑ k, terms k) - shift • colPow d j := by
        funext i
        simp only [Pi.sub_apply, Finset.sum_apply, terms, Pi.smul_apply, smul_eq_mul]
        change dotDiff i j ^ (d + 1) =
          (∑ k, sign j k * (sign i k * (dotDiff i j ^ d))) - shift * (dotDiff i j ^ d)
        rw [pow_succ']
        change (((∑ k, sign i k * sign j k) - shift) * dotDiff i j ^ d) = _
        rw [sub_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_comm (sign i k) (sign j k), mul_assoc]
      rw [heq]
      exact (V (d + 1)).sub_mem hsum hsub
  let A : Matrix ι ι ℝ := Matrix.of (fun i j => ((∑ k, sign i k * sign j k) - shift) ^ h)
  have hspace : Submodule.span ℝ (Set.range A.col) ≤ V h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact col_mem h j
  change A.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  calc
    Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) ≤ Module.finrank ℝ (V h) :=
      Submodule.finrank_mono hspace
    _ ≤ (vectors h).card := finrank_span_finset_le_card (R := ℝ) _
    _ ≤ (indices h).card := Finset.card_image_le
    _ ≤ ∑ r ∈ Finset.range (min q h + 1), Nat.choose q r := by
      calc
        (indices h).card ≤ ∑ r ∈ Finset.range (min q h + 1),
            ((Finset.univ : Finset (Fin q)).powersetCard r).card := Finset.card_biUnion_le
        _ = _ := by simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end PEqualNP.Outside.L_lib_2502

namespace PEqualNP.Outside.L_lib_2502
open Finset Matrix
open scoped BigOperators

lemma two_anchors_quad {n : ℕ} (hn : 4 ≤ n) (i j : Fin (n-2)) (hij : i ≠ j) :
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let x (k : Fin (n-2)) : Fin n := ⟨k.val+2, by have := k.isLt; omega⟩
    [a,b,x i,x j].Nodup := by
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  dsimp only
  simp [List.nodup_cons, Fin.ext_iff] <;> omega

end PEqualNP.Outside.L_lib_2502

theorem PEqualNP.Outside.L_lib_2502 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q m : ℕ, 4 ≤ n → 0 < q →
  let I := Fin n
  let O := I ≃ I
  let side := fun (o : O) (a b x : I) => min (o a) (o b) < o x ∧ o x < max (o a) (o b)
  let cross := fun (circle : O) (u v i k : I) => ¬ (side circle u v i ↔ side circle u v k)
  ∀ ord : Fin q → O,
    (∀ l₁ l₂ l₃ l₄ : I, [l₁,l₂,l₃,l₄].Nodup →
      (Finset.univ.filter (fun j => cross (ord j) l₁ l₂ l₃ l₄)).card + m ≤ q) →
    3*m ≤ 2*q ∧
      ∀ h : ℕ, 0 < h →
        let N := n-2
        let e := 2*q-3*m
        let D := ∑ j ∈ Finset.range (min q h + 1), Nat.choose q j
        N*m^(2*h) ≤ D*(m^(2*h) + (N-1)*e^(2*h))) := by
  intro n q m hn _hq
  dsimp only
  intro ord condition
  classical
  have hr : 3*m ≤ 2*q := PEqualNP.Outside.L_lib_2502_aux.three_m_le_two_q (n := n) (q := q) (m := m) hn ord condition
  refine ⟨hr, ?_⟩
  intro h _hh
  let N := n-2
  let e := 2*q-3*m
  let D := ∑ j ∈ Finset.range (min q h+1), Nat.choose q j
  change N*m^(2*h) ≤ D*(m^(2*h) + (N-1)*e^(2*h))
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let x (i : Fin N) : Fin n := ⟨i.val+2, by have := i.isLt; dsimp [N] at this; omega⟩
  let sign (i : Fin N) (j : Fin q) : ℝ := PEqualNP.Outside.L_lib_2502_aux.signAt (ord j) a b (x i)
  let shift : ℝ := (q : ℝ)-(m : ℝ)
  let A : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ((∑ t, sign i t * sign j t)-shift)^h
  have hsign (i : Fin N) (j : Fin q) : sign i j ^ 2 = 1 := by
    simp only [sign, PEqualNP.Outside.L_lib_2502_aux.signAt]
    split_ifs <;> norm_num
  have hsym : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have hs : (∑ t, sign j t * sign i t) = ∑ t, sign i t * sign j t :=
      Finset.sum_congr rfl (fun t _ => mul_comm _ _)
    simp [A, hs]
  have hdiag (i : Fin N) : A i i = (m : ℝ)^h := by
    have hs : (∑ t, sign i t * sign i t) = (q : ℝ) := by
      calc (∑ t, sign i t * sign i t) = ∑ _t : Fin q, (1 : ℝ) :=
             Finset.sum_congr rfl (fun t _ => by simpa [pow_two] using hsign i t)
        _ = _ := by simp
    simp [A, hs, shift]
  have hoff (i j : Fin N) (hij : i ≠ j) : |A i j| ≤ (e : ℝ)^h := by
    have hd : [a,b,x i,x j].Nodup := PEqualNP.Outside.L_lib_2502.two_anchors_quad hn i j hij
    have hh := PEqualNP.Outside.L_lib_2502_aux.shifted_gram_abs_le hn ord condition hd
    change |((∑ t, sign i t * sign j t)-shift)^h| ≤ (e : ℝ)^h
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hh _
  have hRank : A.rank ≤ D := PEqualNP.Outside.L_lib_2502.monomial_rank sign hsign shift h
  letI : Nonempty (Fin N) := ⟨⟨0, by dsimp [N]; omega⟩⟩
  have hreal := PEqualNP.Outside.L_lib_2502.moment_inequality A hsym ((m : ℝ)^h) ((e : ℝ)^h)
    (by positivity) hdiag hoff D hRank
  have hmPow : ((m : ℝ)^h)^2 = (m : ℝ)^(2*h) := by rw [← pow_mul, Nat.mul_comm h 2]
  have hePow : ((e : ℝ)^h)^2 = (e : ℝ)^(2*h) := by rw [← pow_mul, Nat.mul_comm h 2]
  rw [hmPow,hePow,Fintype.card_fin] at hreal
  exact_mod_cast hreal
