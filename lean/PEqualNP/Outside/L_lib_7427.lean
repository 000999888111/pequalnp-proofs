import PEqualNP.Defs
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Rank

namespace PEqualNP.Outside.L_lib_7427_aux
open Finset

abbrev E (n : ℕ) := Fin n × Fin n

def phase {n : ℕ} (M : Finset (E n)) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∏ i, if (i, π i) ∈ M then -1 else 1

def intPhase {n : ℕ} (M : Finset (E n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∏ i, if (i, π i) ∈ M then -1 else 1

theorem cast_intPhase {n : ℕ} (M : Finset (E n)) (π : Equiv.Perm (Fin n)) :
    (intPhase M π : ℚ) = phase M π := by
  unfold intPhase phase
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> norm_num

def toggle {n : ℕ} (M B : Finset (E n)) : Finset (E n) :=
  (M \ B) ∪ (B \ M)

theorem phase_toggle {n : ℕ} (M B : Finset (E n)) (π : Equiv.Perm (Fin n)) :
    phase (toggle M B) π = phase M π * phase B π := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hm : (i, π i) ∈ M <;> by_cases hb : (i, π i) ∈ B <;> norm_num [toggle, hm, hb]

theorem existsMask {n d : ℕ} (C₀ : Finset (E n)) (B : Fin d → Finset (E n)) (s : Finset (Fin d)) :
    ∃ M : Finset (E n), ∀ π, phase M π = phase C₀ π * ∏ x ∈ s, phase (B x) π := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C₀, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨toggle M (B a), fun π => ?_⟩
    rw [phase_toggle, hM, Finset.prod_insert ha]
    ring

def mat {n : ℕ} (H : Finset (E n)) (w : E n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if (i, j) ∈ H then w (i, j) else 0

def signed {n : ℕ} (H M : Finset (E n)) (w : E n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if (i, j) ∈ M then -(mat H w i j) else mat H w i j

def sg {n : ℕ} (π : Equiv.Perm (Fin n)) : ℚ := ((Equiv.Perm.sign π : ℤˣ) : ℤ)

def mon {n : ℕ} (H : Finset (E n)) (w : E n → ℚ) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∏ i, mat H w i (π i)

theorem det_terms {n : ℕ} (H M : Finset (E n)) (w : E n → ℚ) :
    (signed H M w).det = ∑ π, (sg π * phase M π) * mon H w π := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _
  have hEntry (i : Fin n) : (signed H M w).transpose (π i) i =
      (if (i, π i) ∈ M then (-1 : ℚ) else 1) * mat H w i (π i) := by
    by_cases h : (i, π i) ∈ M <;> simp [signed, h]
  simp_rw [hEntry]
  rw [Finset.prod_mul_distrib]
  exact (mul_assoc (sg π) (phase M π) (mon H w π)).symm

theorem perm_terms {n : ℕ} (H : Finset (E n)) (w : E n → ℚ) :
    (mat H w).permanent = ∑ π, mon H w π := by
  rw [← Matrix.permanent_transpose]
  rfl

theorem sg_square {n : ℕ} (π : Equiv.Perm (Fin n)) : sg π * sg π = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> norm_num

theorem expand {n d k : ℕ} (H C₀ : Finset (E n)) (B : Fin d → Finset (E n))
    (A : Fin k → Finset (Fin d)) (c : Fin k → ℚ)
    (h : ∀ π : Equiv.Perm (Fin n), (∀ i, (i, π i) ∈ H) →
      sg π = phase C₀ π * ∑ a, c a * ∏ x ∈ A a, phase (B x) π) :
    ∃ mask : Fin k → Finset (E n), ∀ w : E n → ℚ,
      (mat H w).permanent = ∑ a, c a * (signed H (mask a) w).det := by
  classical
  choose mask hm using (fun a => existsMask C₀ B (A a))
  refine ⟨mask, fun w => ?_⟩
  rw [perm_terms]
  simp_rw [det_terms, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  by_cases hp : ∀ i, (i, π i) ∈ H
  · have hs : (∑ a, c a * sg π * phase (mask a) π) = 1 := by
      calc
        _ = sg π * (phase C₀ π * ∑ a, c a * ∏ x ∈ A a, phase (B x) π) := by
          simp_rw [hm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = 1 := by rw [← h π hp, sg_square]
    rw [hs, one_mul]
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hz : mon H w π = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mat, hi])
    simp [hz]

end PEqualNP.Outside.L_lib_7427_aux

namespace PEqualNP.Outside.L_lib_7427_aux.Levels

open scoped BigOperators
open Matrix

private theorem factorRank {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    ∃ U : Matrix (Fin m) (Fin M.rank) ℚ, ∃ V : Matrix (Fin M.rank) (Fin m) ℚ, U * V = M := by
  classical
  let S := Submodule.span ℚ (Set.range M.col)
  let B := Module.finBasisOfFinrankEq ℚ S M.rank_eq_finrank_span_cols.symm
  let v (j : Fin m) : S := ⟨M.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let U : Matrix (Fin m) (Fin M.rank) ℚ := fun i k => (B k).val i
  let V : Matrix (Fin M.rank) (Fin m) ℚ := fun k j => B.repr (v j) k
  refine ⟨U,V,?_⟩
  ext i j
  let e : S →ₗ[ℚ] ℚ := (LinearMap.proj i).comp S.subtype
  calc
    (U * V) i j = e (∑ k, B.repr (v j) k • B k) := by
      rw [Matrix.mul_apply, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul]
      simp [U,V,e,mul_comm]
    _ = M i j := by
      rw [B.sum_repr]
      rfl

set_option maxHeartbeats 1500000 in
private theorem productRank {m r : ℕ}
    (U : Matrix (Fin m) (Fin r) ℚ) (V : Matrix (Fin r) (Fin m) ℚ) (levels : Finset ℕ) :
    (of fun i j : Fin m => ∏ a ∈ levels, ((a : ℚ) - (U * V) i j)).rank ≤
      (r + levels.card).choose levels.card := by
  classical
  let J := Option (Fin r)
  let K := Sym J levels.card
  let X (i : Fin m) (a : levels) : J → ℚ
    | none => (a.val : ℚ)
    | some z => -U i z
  let Y : J → Fin m → ℚ
    | none, _ => 1
    | some z, j => V z j
  let tag (f : levels → J) : K :=
    Sym.mk ((Finset.univ : Finset levels).val.map f) (by
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_coe])
  let A : Matrix (Fin m) K ℚ := fun i t =>
    ∑ f ∈ Finset.univ with tag f = t, ∏ a, X i a (f a)
  let B : Matrix K (Fin m) ℚ := fun t j => (t.val.map (fun x => Y x j)).prod
  have hB (f : levels → J) (j : Fin m) : B (tag f) j = ∏ a, Y (f a) j := by
    change (((Finset.univ : Finset levels).val.map f).map (fun x => Y x j)).prod = _
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hsum (i j : Fin m) (a : levels) : ∑ k : J, X i a k * Y k j = (a.val : ℚ) - (U*V) i j := by
    rw [Fintype.sum_option]
    simp [X,Y,Matrix.mul_apply,sub_eq_add_neg,Finset.sum_neg_distrib]
  have hAttach : (Finset.univ : Finset levels) = levels.attach := by ext a; simp
  have hAB : A * B = of (fun i j : Fin m => ∏ a ∈ levels, ((a : ℚ) - (U * V) i j)) := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ t : K, (∑ f ∈ Finset.univ with tag f = t, ∏ a, X i a (f a)) * B t j) =
      ∏ a ∈ levels, ((a : ℚ) - (U * V) i j)
    calc
      _ = ∑ t : K, ∑ f ∈ Finset.univ with tag f = t, (∏ a, X i a (f a)) * B (tag f) j := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f hf
        rw [(Finset.mem_filter.mp hf).2]
      _ = ∑ f : levels → J, (∏ a, X i a (f a)) * B (tag f) j :=
        Finset.sum_fiberwise (Finset.univ : Finset (levels → J)) tag
          (fun f => (∏ a, X i a (f a)) * B (tag f) j)
      _ = ∑ f : levels → J, ∏ a, X i a (f a) * Y (f a) j := by
        apply Finset.sum_congr rfl
        intro f _
        rw [hB, Finset.prod_mul_distrib]
      _ = ∏ a : levels, ∑ u : J, X i a u * Y u j :=
        (Fintype.prod_sum (ι := ↑levels) (κ := fun _ => J) (fun a u => X i a u * Y u j)).symm
      _ = ∏ a : levels, ((a.val : ℚ) - (U*V) i j) := by
        simp_rw [hsum]
      _ = _ := by
        rw [hAttach]
        exact levels.prod_attach (fun a : ℕ => (a : ℚ) - (U * V) i j)
  rw [← hAB]
  calc
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card K := Matrix.rank_le_card_width A
    _ = (r + levels.card).choose levels.card := by
      change Fintype.card (Sym (Option (Fin r)) levels.card) = _
      rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
      congr 1
      omega

private theorem rankOneLevel {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℚ) (a : ℚ) (ha : a ≠ 0)
    (diag : ∀ i, M i i = 0)
    (off : ∀ i j, i ≠ j → M i j = a) : M.rank = m := by
  classical
  have hMul (x : Fin m → ℚ) (i : Fin m) :
      M.mulVecLin x i = a * ((∑ j, x j) - x i) := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct]
    change (∑ j, M i j * x j) = _
    have hsum : (∑ j ∈ Finset.univ.erase i, M i j * x j) =
        ∑ j ∈ Finset.univ.erase i, a * x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [off i j (Finset.ne_of_mem_erase hj).symm]
    rw [← Finset.sum_erase_add Finset.univ (fun j => M i j * x j) (Finset.mem_univ i),
      diag, zero_mul, add_zero, hsum, ← Finset.mul_sum]
    congr 1
    have h := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    linarith
  have hker (x : Fin m → ℚ) (hx : M.mulVecLin x = 0) : x = 0 := by
    let s : ℚ := ∑ j, x j
    have his (i) : x i = s := by
      have h := congrFun hx i
      rw [hMul] at h
      have hz : a * (s - x i) = 0 := h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)).symm
    have hs : s = (m : ℚ) * s := by
      change (∑ j, x j) = _
      simp [his,Finset.sum_const,nsmul_eq_mul]
    have hn : (m : ℚ) ≠ 1 := by exact_mod_cast (show m ≠ 1 by omega)
    have hprod : ((m : ℚ) - 1) * s = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    have hs0 : s = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hn)
    funext j
    exact (his j).trans hs0
  have hinj : Function.Injective M.mulVecLin := by
    intro x y he
    have hh : M.mulVecLin (x-y) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (hker (x-y) hh)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem rankToLevels {m b : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℚ) (levels : Finset ℕ)
    (diag : ∀ i, M i i = 0)
    (off : ∀ i j, i ≠ j → ∃ a ∈ levels, 0 < a ∧ M i j = (a : ℚ))
    (hRank : M.rank ≤ b) :
    m ≤ (b + levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b) := by
  classical
  let L := levels.erase 0
  let P : Matrix (Fin m) (Fin m) ℚ := fun i j => ∏ a ∈ L, ((a : ℚ) - M i j)
  let p : ℚ := ∏ a ∈ L, (a : ℚ)
  have hn : p ≠ 0 := by
    unfold p
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact Nat.cast_ne_zero.mpr (Finset.ne_of_mem_erase ha)
  have hPd : P = Matrix.diagonal (fun _ => p) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [P,p,diag]
    · rw [Matrix.diagonal_apply_ne _ h]
      obtain ⟨a,ha,ha0,he⟩ := off i j h
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Nat.ne_of_gt ha0,ha⟩) (by rw [he, sub_self])
  have hPr : P.rank = m := by
    rw [hPd, Matrix.rank_diagonal]
    simp [hn]
  obtain ⟨U,V,hUV⟩ := factorRank M
  have hbound := productRank U V L
  rw [hUV] at hbound
  change P.rank ≤ (M.rank + L.card).choose L.card at hbound
  rw [hPr] at hbound
  constructor
  · have hm₁ := hbound.trans (Nat.choose_le_choose _ (by omega : M.rank + L.card ≤ b + L.card))
    have hL : L.card ≤ levels.card := Finset.card_le_card (Finset.erase_subset _ _)
    have hmono : (b + L.card).choose L.card ≤ (b + levels.card).choose levels.card := by
      rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
      exact Nat.choose_le_choose _ (by omega)
    exact hm₁.trans hmono
  · intro hone
    obtain ⟨a,he⟩ := Finset.card_eq_one.mp hone
    have heq (i j) (h : i ≠ j) : M i j = (a : ℚ) := by
      obtain ⟨d,hd,_,hD⟩ := off i j h
      have hh : d = a := by simpa [he] using hd
      rwa [hh] at hD
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; contradiction
    obtain ⟨d,hd,hd0,_⟩ := off i j hij
    have hh : d = a := by simpa [he] using hd
    have ha : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hh ▸ Nat.ne_of_gt hd0)
    rwa [rankOneLevel hm M a ha diag heq] at hRank

end PEqualNP.Outside.L_lib_7427_aux.Levels

namespace PEqualNP.Outside.L_lib_7427_aux

open Finset Module
open scoped Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

abbrev block (M : Matrix I I K) (U V : Finset I) : Matrix U V K :=
  M.submatrix Subtype.val Subtype.val

private def coordRestrict (S : Finset I) : (I → K) →ₗ[K] (S → K) :=
  LinearMap.funLeft K K Subtype.val

private def coordExtend (S : Finset I) : (S → K) →ₗ[K] (I → K) where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

omit [Fintype I] in
private theorem coordRestrict_extend (S : Finset I) (x : S → K) :
    coordRestrict S (coordExtend S x) = x := by
  funext i
  simp [coordRestrict, coordExtend, i.property]

omit [Fintype I] in
private theorem coordExtend_restrict (S : Finset I) (x : I → K) (hx : ∀ i, i ∉ S → x i = 0) :
    coordExtend S (coordRestrict S x) = x := by
  funext i
  by_cases hi : i ∈ S
  · simp [coordRestrict, coordExtend, hi]
  · simp [coordExtend, hi, hx i hi]

private theorem block_action (M : Matrix I I K) (U V : Finset I) (x : V → K) :
    coordRestrict U (M.mulVecLin (coordExtend V x)) = (block M U V).mulVecLin x := by
  funext i
  change (∑ j, M i.val j * (if h : j ∈ V then x ⟨j,h⟩ else 0)) = ∑ j : V, M i.val j.val * x j
  simp_rw [mul_dite, mul_zero]
  rw [← Finset.sum_attach_eq_sum_dite V (fun j => M i.val j.val * x j)]
  congr

private theorem inv_mulVec (M G : Matrix I I K) (h : G * M = 1) (x : I → K) :
    G.mulVecLin (M.mulVecLin x) = x := by
  change (G.mulVecLin.comp M.mulVecLin) x = x
  rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_one, LinearMap.id_apply]

/-- Kernel vectors of a block extend to kernel vectors of the complementary inverse block. -/
theorem inverse_cross_rank (M G : Matrix I I K) (hGM : G * M = 1) (U Y : Finset I) :
    (block G (univ \ Y) (univ \ U)).rank + Y.card ≤
      (univ \ U).card + (block M U Y).rank := by
  let V := (univ \ U : Finset I)
  let W := (univ \ Y : Finset I)
  let A := block M U Y
  let B := block G W V
  let f : (Y → K) →ₗ[K] (V → K) :=
    (coordRestrict V).comp (M.mulVecLin.comp (coordExtend Y))
  have restore (z : A.mulVecLin.ker) :
      coordExtend V (f z.val) = M.mulVecLin (coordExtend Y z.val) := by
    change coordExtend V (coordRestrict V (M.mulVecLin (coordExtend Y z.val))) = _
    apply coordExtend_restrict
    intro i hi
    have hu : i ∈ U := by simpa [V] using hi
    have hz := congrFun (LinearMap.mem_ker.mp z.property) (⟨i,hu⟩ : U)
    rw [← block_action M U Y z.val] at hz
    exact hz
  have into (z : A.mulVecLin.ker) : f z.val ∈ B.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    change (block G W V).mulVecLin (f z.val) = 0
    rw [← block_action G W V, restore z, inv_mulVec M G hGM]
    funext i
    have hi : i.val ∉ Y := (mem_sdiff.mp i.property).2
    simp [coordRestrict, coordExtend, hi]
  let fk : A.mulVecLin.ker →ₗ[K] B.mulVecLin.ker :=
    (f.comp A.mulVecLin.ker.subtype).codRestrict B.mulVecLin.ker into
  have inj : Function.Injective fk := by
    intro a b hab
    have h' : f a.val = f b.val := congrArg Subtype.val hab
    apply Subtype.ext
    have h'' := congrArg (fun z => G.mulVecLin (coordExtend V z)) h'
    rw [restore a, restore b, inv_mulVec M G hGM, inv_mulVec M G hGM] at h''
    simpa only [coordRestrict_extend] using congrArg (coordRestrict Y) h''
  have hK := LinearMap.finrank_le_finrank_of_injective inj
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + finrank K A.mulVecLin.ker = finrank K (Y → K) at hA
  change B.rank + finrank K B.mulVecLin.ker = finrank K (V → K) at hB
  rw [Module.finrank_pi, Fintype.card_coe] at hA hB
  change B.rank + Y.card ≤ V.card + A.rank
  omega

theorem inverse_cross_sum (M G : Matrix I I K) (hGM : G * M = 1)
    (U X Y : Finset I) (hXY : Disjoint X Y) :
    (block G (univ \ Y) (univ \ U)).rank + (block G (univ \ X) U).rank ≤
      (univ \ (X ∪ Y)).card + (block M U Y).rank +
        (block M (univ \ U) X).rank := by
  have hA := inverse_cross_rank M G hGM U Y
  have hB := inverse_cross_rank M G hGM (univ \ U) X
  rw [Finset.sdiff_sdiff_eq_self U.subset_univ] at hB
  have hcard := card_sdiff_add_card_eq_card (s := U) U.subset_univ
  have hcard' := card_sdiff_add_card_eq_card (s := X ∪ Y) (X ∪ Y).subset_univ
  rw [card_union_of_disjoint hXY] at hcard'
  omega

end PEqualNP.Outside.L_lib_7427_aux


namespace PEqualNP.Outside.L_lib_7427_aux

open Finset Module
open scoped Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

omit [Fintype I] in
private theorem one_row_block (M : Matrix I I K) (U V : Finset I) (p : I)
    (h : ∀ i ∈ U, i ≠ p → ∀ j ∈ V, M i j = 0) :
    (block M U V).rank ≤ if p ∈ U then 1 else 0 := by
  by_cases hp : p ∈ U
  · let A : Matrix U (Fin 1) K := fun i _ => if i.val = p then 1 else 0
    let B : Matrix (Fin 1) V K := fun _ j => M p j.val
    have e : block M U V = A * B := by
      ext i j
      change M i.val j.val = (A * B) i j
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      change M i.val j.val = (if i.val = p then 1 else 0) * M p j.val
      by_cases hi : i.val = p
      · simp [hi]
      · simp [hi, h i.val i.property hi j.val j.property]
    rw [ite_eq_left hp, e]
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)
  · have e : block M U V = 0 := by
      ext i j
      exact h i.val i.property (fun e => hp (e ▸ i.property)) j.val j.property
    rw [ite_eq_right hp, e, Matrix.rank_zero]

theorem completion_cross_bound (M M' G : Matrix I I K) (hGM : G * M' = 1)
    (U X Y : Finset I) (hXY : Disjoint X Y) (p : I × I)
    (hUpper : ∀ i ∈ U, ∀ j ∈ Y, M i j = 0)
    (hLower : ∀ i ∈ univ \ U, ∀ j ∈ X, M i j = 0)
    (hComp : ∀ i j, (i,j) ≠ p → M' i j = M i j) :
    (block G (univ \ Y) (univ \ U)).rank + (block G (univ \ X) U).rank ≤
      (univ \ (X ∪ Y)).card + 1 := by
  have h1 := one_row_block M' U Y p.1 (by
    intro i hi hne j hj
    rw [hComp i j (fun e => hne (congrArg Prod.fst e)), hUpper i hi j hj])
  have h2 := one_row_block M' (univ \ U) X p.1 (by
    intro i hi hne j hj
    rw [hComp i j (fun e => hne (congrArg Prod.fst e)), hLower i hi j hj])
  have h := inverse_cross_sum M' G hGM U X Y hXY
  by_cases hp : p.1 ∈ U
  · simp [hp] at h1 h2
    omega
  · simp [hp] at h1 h2
    omega

end PEqualNP.Outside.L_lib_7427_aux


namespace PEqualNP.Outside.L_lib_7427_aux

open Finset Module
open scoped Matrix

theorem sum_rank_le {I J K : Type} [Fintype I] [Fintype J] [Field K]
    (A B : Matrix I J K) : (A+B).rank ≤ A.rank+B.rank := by
  let U := LinearMap.range A.mulVecLin
  let V := LinearMap.range B.mulVecLin
  have h : LinearMap.range (A+B).mulVecLin ≤ U ⊔ V := by
    rintro z ⟨x,rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have hd := Submodule.finrank_mono h
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  change (A+B).rank ≤ finrank K ↥(U ⊔ V) at hd
  change finrank K ↥(U ⊔ V) + finrank K ↥(U ⊓ V) = A.rank+B.rank at he
  omega

theorem scaled_submatrix_rank_le {I J U V K : Type}
    [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] [Field K]
    (A : Matrix U V K) (f : I → U) (g : J → V) (x : I → K) (y : J → K) :
    (Matrix.of fun i j => x i * A (f i) (g j) * y j).rank ≤ A.rank := by
  let B := A.submatrix f g
  have eq : (Matrix.of fun i j => x i * A (f i) (g j) * y j) =
      Matrix.diagonal x * B * Matrix.diagonal y := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le A f g))

theorem mixed_cross_rank_le {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    {m : ℕ} (G : Matrix I I K) (U X Y : Finset I)
    (P Q : Fin m → I × I)
    (hPr : ∀ i, (P i).1 ∈ U) (hPc : ∀ i, (P i).2 ∈ univ \ Y)
    (hQr : ∀ j, (Q j).1 ∈ univ \ U) (hQc : ∀ j, (Q j).2 ∈ univ \ X)
    (a b c d : Fin m → K) :
    (Matrix.of fun i j => a i * G (P i).2 (Q j).1 * b j +
      c i * G (Q j).2 (P i).1 * d j).rank ≤
      (block G (univ \ Y) (univ \ U)).rank + (block G (univ \ X) U).rank := by
  let L : Matrix ↥(univ \ Y) ↥(univ \ U) K := block G (univ \ Y) (univ \ U)
  let R : Matrix ↥(univ \ X) U K := block G (univ \ X) U
  have hl := scaled_submatrix_rank_le L (fun i => ⟨(P i).2,hPc i⟩)
    (fun j => ⟨(Q j).1,hQr j⟩) a b
  have hr := scaled_submatrix_rank_le Rᵀ (fun i => ⟨(P i).1,hPr i⟩)
    (fun j => ⟨(Q j).2,hQc j⟩) c d
  rw [Matrix.rank_transpose] at hr
  let U₁ : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j => a i * G (P i).2 (Q j).1 * b j
  let U₂ : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j => c i * G (Q j).2 (P i).1 * d j
  change U₁.rank ≤ L.rank at hl
  change U₂.rank ≤ R.rank at hr
  change (U₁+U₂).rank ≤ L.rank+R.rank
  exact (sum_rank_le _ _).trans (Nat.add_le_add hl hr)

end PEqualNP.Outside.L_lib_7427_aux


namespace PEqualNP.Outside.L_lib_7427_aux

open Finset Module
open scoped Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

private theorem coordinate_update_apply (M : Matrix I I K) (p q : I) (x : I → K) :
    (M + Matrix.single p q (1 : K)).mulVecLin x =
      M.mulVecLin x + x q • Pi.basisFun K I p := by
  rw [Matrix.mulVecLin_add, LinearMap.add_apply]
  congr 1
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.single_mulVec_eq, Pi.basisFun_apply]
  by_cases hi : i = p
  · simp [hi]
  · simp [hi]

theorem exists_coordinate_rank_succ (M : Matrix I I K) (hM : M.rank < Fintype.card I) :
    ∃ p q : I, (M + Matrix.single p q (1 : K)).rank = M.rank + 1 := by
  classical
  let A := LinearMap.range M.mulVecLin
  have hp : ∃ p : I, Pi.basisFun K I p ∉ A := by
    by_contra hn
    have hspan : Submodule.span K (Set.range (Pi.basisFun K I)) ≤ A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact not_not.mp (fun h => hn ⟨i,h⟩)
    rw [(Pi.basisFun K I).span_eq] at hspan
    have htop : A = ⊤ := le_antisymm le_top hspan
    have h : finrank K A < Fintype.card I := hM
    rw [htop, finrank_top, Module.finrank_pi] at h
    exact (lt_irrefl _ h)
  obtain ⟨p,hp⟩ := hp
  have hK : M.mulVecLin.ker ≠ ⊥ := by
    intro he
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    rw [he, finrank_bot, add_zero, Module.finrank_pi] at h
    change M.rank = Fintype.card I at h
    omega
  obtain ⟨x,hx,hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hq : ∃ q : I, x q ≠ 0 := by
    by_contra hn
    apply hxne
    funext j
    exact not_not.mp (fun h => hn ⟨j,h⟩)
  obtain ⟨q,hq⟩ := hq
  let e := Pi.basisFun K I p
  let B := LinearMap.range (M + Matrix.single p q (1 : K)).mulVecLin
  have he : e ∈ B := by
    have h : x q • e ∈ B := by
      refine ⟨x,?_⟩
      rw [coordinate_update_apply, LinearMap.mem_ker.mp hx, zero_add]
    simpa [smul_smul, hq] using B.smul_mem (x q)⁻¹ h
  have hAB : A ≤ B := by
    rintro _ ⟨v,rfl⟩
    have h : (M + Matrix.single p q (1 : K)).mulVecLin v ∈ B := ⟨v,rfl⟩
    rw [coordinate_update_apply] at h
    simpa [e] using B.sub_mem h (B.smul_mem (v q) he)
  have heq : B = A ⊔ Submodule.span K {e} := by
    apply le_antisymm _ (sup_le hAB (Submodule.span_le.mpr (by simpa using he)))
    rintro _ ⟨v,rfl⟩
    rw [coordinate_update_apply]
    have hv : M.mulVecLin v ∈ A := ⟨v,rfl⟩
    have heSpan : e ∈ Submodule.span K ({e} : Set (I → K)) :=
      Submodule.subset_span (Set.mem_singleton e)
    exact Submodule.add_mem_sup hv ((Submodule.span K {e}).smul_mem (v q) heSpan)
  refine ⟨p,q,?_⟩
  change finrank K B = finrank K A + 1
  rw [heq, Submodule.finrank_sup_span_singleton hp, add_comm]

end PEqualNP.Outside.L_lib_7427_aux


namespace PEqualNP.Outside.L_lib_7427_aux

open scoped Matrix

theorem rank_single_le {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (p q : I) (v : K) : (Matrix.single p q v).rank ≤ 1 := by
  let A : Matrix I (Fin 1) K := fun i _ => if p = i then 1 else 0
  let B : Matrix (Fin 1) I K := fun _ j => if q = j then v else 0
  have he : Matrix.single p q v = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    change Matrix.single p q v i j = (if p = i then 1 else 0) * (if q = j then v else 0)
    by_cases hi : p = i <;> by_cases hj : q = j <;> simp [hi, hj]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width A)

end PEqualNP.Outside.L_lib_7427_aux



namespace PEqualNP.Outside.L_lib_7427_aux.Rank
open Finset Matrix

def delta {ι : Type*} [DecidableEq ι] (k : ℕ)
    (r c : Fin k → ι) (s : Fin k → ℚ) : Matrix ι ι ℚ :=
  ∑ t, Matrix.single (r t) (c t) (s t)

def updateMat {ι : Type*} (k : ℕ) (G : Matrix ι ι ℚ)
    (r c : Fin k → ι) (s : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  1 + Matrix.of (fun i j => s i * G (c i) (r j))

theorem update_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι ℚ) (hA : IsUnit A.det)
    (r c : Fin k → ι) (s : Fin k → ℚ) :
    (A + delta k r c s).det = A.det * (updateMat k A⁻¹ r c s).det := by
  let U : Matrix ι (Fin k) ℚ := fun i j => if i = r j then 1 else 0
  let V : Matrix (Fin k) ι ℚ := fun i j => if j = c i then s i else 0
  have huv : U * V = delta k r c s := by
    ext i j
    rw [Matrix.mul_apply, delta, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h1 : i = r t <;> by_cases h2 : j = c t <;>
      simp [U, V, h1, h2, eq_comm]
  have hgu (i : ι) (j : Fin k) : (A⁻¹ * U) i j = A⁻¹ i (r j) := by
    rw [Matrix.mul_apply]
    simp [U, mul_ite]
  have hvg : 1 + V * (A⁻¹ * U) = updateMat k A⁻¹ r c s := by
    ext i j
    rw [Matrix.add_apply, updateMat, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    simp [V, hgu, ite_mul]
  calc
    _ = (A * (1 + (A⁻¹ * U) * V)).det := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A (A⁻¹ * U), ← Matrix.mul_assoc A A⁻¹,
        Matrix.mul_nonsing_inv A hA, Matrix.one_mul, huv]
    _ = _ := by rw [Matrix.det_mul, Matrix.det_one_add_mul_comm, hvg]

theorem updateMat_apply {ι : Type*} (k : ℕ) (G : Matrix ι ι ℚ) (r c : Fin k → ι)
    (s : Fin k → ℚ) (i j : Fin k) :
    updateMat k G r c s i j = (if i = j then 1 else 0) + s i * G (c i) (r j) := by
  simp [updateMat, Matrix.one_apply]

theorem mixed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (hA : A.det ≠ 0)
    (r c : Fin 3 → ι) (p q : ℚ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hbase : (A + delta 3 r c ![-1, 0, 0]).det = 0)
    (hleft : (A + delta 3 r c ![-1, p, 0]).det = 0)
    (hright : (A + delta 3 r c ![-1, 0, q]).det = 0) :
    let G := A⁻¹
    (A + delta 3 r c ![-1, p, q]).det =
      -(A.det * p * q) * (G (c 0) (r 1) * G (c 1) (r 2) * G (c 2) (r 0) +
        G (c 0) (r 2) * G (c 2) (r 1) * G (c 1) (r 0)) := by
  simp only
  have hu := isUnit_iff_ne_zero.mpr hA
  simp only [update_det 3 A hu, mul_eq_zero, hA, false_or] at hbase hleft hright
  rw [update_det 3 A hu]
  simp [Matrix.det_fin_three, updateMat_apply] at hbase
  simp [Matrix.det_fin_three, updateMat_apply, hbase] at hleft hright ⊢
  have hl : A⁻¹ (c 0) (r 1) * A⁻¹ (c 1) (r 0) = 0 := by
    rcases hleft with h | h | h <;> simp_all
  have hr : A⁻¹ (c 0) (r 2) * A⁻¹ (c 2) (r 0) = 0 := by
    rcases hright with h | h | h <;> simp_all
  linear_combination A.det * p * (q * A⁻¹ (c 2) (r 2) + 1) * hl +
    A.det * q * (p * A⁻¹ (c 1) (r 1) + 1) * hr

end PEqualNP.Outside.L_lib_7427_aux.Rank

namespace PEqualNP.Outside.L_lib_7427_aux

open Finset
open scoped Matrix

theorem corank_one_cut_rank {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (M : Matrix I I ℚ) (U X Y : Finset I) (hXY : Disjoint X Y)
    (P Q : Fin m → I × I) (a b : Fin m → ℚ)
    (hRank : M.rank + 1 = Fintype.card I)
    (hUpper : ∀ i ∈ U, ∀ j ∈ Y, M i j = 0)
    (hLower : ∀ i ∈ univ \ U, ∀ j ∈ X, M i j = 0)
    (hPr : ∀ i, (P i).1 ∈ U) (hPc : ∀ i, (P i).2 ∈ univ \ Y)
    (hQr : ∀ j, (Q j).1 ∈ univ \ U) (hQc : ∀ j, (Q j).2 ∈ univ \ X)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hLeft : ∀ i, (M + Matrix.single (P i).1 (P i).2 (a i)).det = 0)
    (hRight : ∀ j, (M + Matrix.single (Q j).1 (Q j).2 (b j)).det = 0) :
    (Matrix.of fun i j =>
      (M + Matrix.single (P i).1 (P i).2 (a i) +
        Matrix.single (Q j).1 (Q j).2 (b j)).det).rank ≤
      (univ \ (X ∪ Y)).card + 1 := by
  have hbase : M.det = 0 := by
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    omega
  obtain ⟨p,q,hpq⟩ := exists_coordinate_rank_succ M (by omega)
  let A := M + Matrix.single p q (1 : ℚ)
  let G := A⁻¹
  have hFull : A.rank = Fintype.card I := hpq.trans hRank
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hFull))
  have hG : G * A = 1 := Matrix.nonsing_inv_mul A hu
  have hCross := completion_cross_bound M A G hG U X Y hXY (p,q) hUpper hLower (by
    intro i j hne
    have hzero : Matrix.single p q (1 : ℚ) i j = 0 := by
      rw [Matrix.single_apply]
      exact ite_eq_right (fun he => hne (Prod.ext he.1.symm he.2.symm))
    simp [A,hzero])
  let r (i j : Fin m) : Fin 3 → I := ![p,(P i).1,(Q j).1]
  let c (i j : Fin m) : Fin 3 → I := ![q,(P i).2,(Q j).2]
  have hNeg : Matrix.single p q (-1 : ℚ) = -Matrix.single p q (1 : ℚ) :=
    (Matrix.single_neg p q 1).symm
  have hUpdate (i j : Fin m) (x y : ℚ) :
      A + Rank.delta 3 (r i j) (c i j) ![-1,x,y] =
        M + Matrix.single (P i).1 (P i).2 x + Matrix.single (Q j).1 (Q j).2 y := by
    simp [A, Rank.delta, Fin.sum_univ_three, r, c, hNeg]
    abel
  let f (i : Fin m) := -(A.det * a i * G q (P i).1)
  let g (j : Fin m) := b j * G (Q j).2 p
  let h (i : Fin m) := -(A.det * a i * G (P i).2 p)
  let t (j : Fin m) := b j * G q (Q j).1
  have hformula (i j : Fin m) :
      (M + Matrix.single (P i).1 (P i).2 (a i) + Matrix.single (Q j).1 (Q j).2 (b j)).det =
      f i * G (P i).2 (Q j).1 * g j + h i * G (Q j).2 (P i).1 * t j := by
    have hh := Rank.mixed_det A hu.ne_zero (r i j) (c i j) (a i) (b j) (ha i) (hb j)
      (by rw [hUpdate]; simpa using hbase)
      (by rw [hUpdate]; simpa using hLeft i)
      (by rw [hUpdate]; simpa using hRight j)
    rw [← hUpdate]
    rw [hh]
    simp [r,c,f,g,h,t,G]
    ring
  simp_rw [hformula]
  exact (mixed_cross_rank_le G U X Y P Q hPr hPc hQr hQc f g h t).trans hCross

end PEqualNP.Outside.L_lib_7427_aux

namespace PEqualNP.Outside.L_lib_7427_aux
open Matrix

def normalZero {α β : Type*} [DecidableEq α] :
    Matrix (α ⊕ β) (α ⊕ β) ℚ :=
  Matrix.fromBlocks (1 : Matrix α α ℚ) 0 0 0

theorem det_normal_update {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Matrix (α ⊕ β) β ℚ)
    (U : Matrix β (α ⊕ β) ℚ) :
    (normalZero + T * U).det =
      (T.submatrix Sum.inr id).det * (U.submatrix id Sum.inr).det := by
  let T₀ : Matrix α β ℚ := T.submatrix Sum.inl id
  let T₁ : Matrix β β ℚ := T.submatrix Sum.inr id
  let U₀ : Matrix β α ℚ := U.submatrix id Sum.inl
  let U₁ : Matrix β β ℚ := U.submatrix id Sum.inr
  have he : normalZero + T * U =
      (Matrix.fromBlocks (1 : Matrix α α ℚ) T₀ 0 T₁) *
        (Matrix.fromBlocks (1 : Matrix α α ℚ) 0 U₀ U₁) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
    ext i j
    rcases i with a | b <;> rcases j with c | d <;>
      simp [normalZero, Matrix.mul_apply, T₀, T₁, U₀, U₁, Matrix.submatrix_apply]
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, one_mul]

theorem rank_normal_two {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (x y v w : ι → (α ⊕ Fin 2) → ℚ) :
    (Matrix.of fun i j : ι =>
      (normalZero + Matrix.vecMulVec (x i) (y i) + Matrix.vecMulVec (v j) (w j)).det).rank ≤ 4 := by
  let gx (i : ι) (j : Fin 2) := x i (Sum.inr j)
  let gy (i : ι) (j : Fin 2) := y i (Sum.inr j)
  let gv (i : ι) (j : Fin 2) := v i (Sum.inr j)
  let gw (i : ι) (j : Fin 2) := w i (Sum.inr j)
  let X : Matrix ι (Fin 4) ℚ := Matrix.of fun i =>
    ![gx i 0 * gy i 0, gx i 0 * gy i 1, gx i 1 * gy i 0, gx i 1 * gy i 1]
  let Y : Matrix (Fin 4) ι ℚ := Matrix.of fun j i =>
    ![gv i 1 * gw i 1, -(gv i 1 * gw i 0), -(gv i 0 * gw i 1), gv i 0 * gw i 0] j
  have he : (Matrix.of fun i j : ι =>
      (normalZero + Matrix.vecMulVec (x i) (y i) + Matrix.vecMulVec (v j) (w j)).det) = X * Y := by
    ext i j
    let T : Matrix (α ⊕ Fin 2) (Fin 2) ℚ := Matrix.of fun a b => ![x i a, v j a] b
    let U : Matrix (Fin 2) (α ⊕ Fin 2) ℚ := Matrix.of fun a b => ![y i b, w j b] a
    have hu : T * U = Matrix.vecMulVec (x i) (y i) + Matrix.vecMulVec (v j) (w j) := by
      ext a b
      simp [Matrix.mul_apply, Fin.sum_univ_two, T, U, Matrix.vecMulVec]
    change (normalZero + Matrix.vecMulVec (x i) (y i) +
      Matrix.vecMulVec (v j) (w j)).det = (X * Y) i j
    rw [add_assoc, ← hu, det_normal_update T U, Matrix.det_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_four]
    simp [T, U, X, Y, gx, gy, gv, gw]
    ring
  rw [he]
  calc
    _ ≤ Y.rank := Matrix.rank_mul_le_right X Y
    _ ≤ _ := Matrix.rank_le_card_height Y


theorem mul_single_mul {α : Type*} [Fintype α] [DecidableEq α] (L R : Matrix α α ℚ)
    (u v : α) (s : ℚ) :
    L * Matrix.single u v s * R =
      Matrix.vecMulVec (fun i => L i u * s) (fun j => R v j) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h (k : α) : (Matrix.single u v s * R) k j =
      if k = u then s * R v j else 0 := by
    rw [Matrix.mul_apply]
    by_cases hk : k = u
    · simp [Matrix.single_apply, hk, ite_mul]
    · have hku : u ≠ k := Ne.symm hk
      simp [hk, hku]
  simp_rw [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Matrix.vecMulVec, mul_assoc]

theorem rank_coordinate_two {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (M : Matrix α α ℚ) (hc : M.rank + 2 = Fintype.card α)
    (p q : ι → α × α) (s t : ι → ℚ) :
    (Matrix.of fun i j : ι =>
      (M + Matrix.single (p i).1 (p i).2 (s i) +
        Matrix.single (q j).1 (q j).2 (t j)).det).rank ≤ 4 := by
  obtain ⟨L, R, e, hL, hR, hM⟩ := M.exists_rank_normal_form
  have he : Fintype.card α - M.rank = 2 := by omega
  let f := e.trans (Equiv.sumCongr (Equiv.refl (Fin M.rank)) (finCongr he))
  have hnorm : (L * M * R).submatrix f.symm f.symm = normalZero := by
    rw [hM]
    ext i j
    rcases i with a | b <;> rcases j with c | d <;>
      simp [normalZero, f, Matrix.submatrix_apply, Matrix.one_apply]
  let B : Matrix ι ι ℚ := Matrix.of fun i j =>
    (M + Matrix.single (p i).1 (p i).2 (s i) +
      Matrix.single (q j).1 (q j).2 (t j)).det
  let x (i : ι) (a : Fin M.rank ⊕ Fin 2) := L (f.symm a) (p i).1 * s i
  let y (i : ι) (a : Fin M.rank ⊕ Fin 2) := R (p i).2 (f.symm a)
  let v (i : ι) (a : Fin M.rank ⊕ Fin 2) := L (f.symm a) (q i).1 * t i
  let w (i : ι) (a : Fin M.rank ⊕ Fin 2) := R (q i).2 (f.symm a)
  have hcL : L.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hcR : R.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hcomp (i j : ι) :
      ((L * (M + Matrix.single (p i).1 (p i).2 (s i) +
        Matrix.single (q j).1 (q j).2 (t j)) * R).submatrix f.symm f.symm) =
      normalZero + Matrix.vecMulVec (x i) (y i) + Matrix.vecMulVec (v j) (w j) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      mul_single_mul, mul_single_mul]
    ext a b
    have hz := congrArg (fun C : Matrix (Fin M.rank ⊕ Fin 2) (Fin M.rank ⊕ Fin 2) ℚ => C a b) hnorm
    simp only [Matrix.submatrix_apply, Matrix.add_apply] at hz ⊢
    rw [hz]
    rfl
  have hB : (L.det * R.det) • B = Matrix.of (fun i j : ι =>
      (normalZero + Matrix.vecMulVec (x i) (y i) + Matrix.vecMulVec (v j) (w j)).det) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, ← hcomp,
      Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul]
    change (L.det * R.det) * B i j = L.det * B i j * R.det
    ring
  change B.rank ≤ 4
  calc
    B.rank = ((L.det * R.det) • B).rank :=
      (Matrix.rank_smul_of_mem_nonZeroDivisors B
        (mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero hcL hcR))).symm
    _ ≤ 4 := hB ▸ rank_normal_two x y v w

end PEqualNP.Outside.L_lib_7427_aux

namespace PEqualNP.Outside.L_lib_7427_aux

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

private theorem single_rank_le_one (p q : I) (s : K) :
    (Matrix.single p q s).rank ≤ 1 := by
  have h : Matrix.single p q s = Matrix.vecMulVec (Pi.single p s) (Pi.single q 1) := by
    ext i j
    by_cases hi : p = i <;> by_cases hj : q = j <;>
      simp [Matrix.vecMulVec, Pi.single_apply, hi, hj, eq_comm]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

theorem det_coordinate_two_of_corank_gt_two (M : Matrix I I K)
    (hM : M.rank + 2 < Fintype.card I) (p q : I × I) (s t : K) :
    (M + Matrix.single p.1 p.2 s + Matrix.single q.1 q.2 t).det = 0 := by
  let P := Matrix.single p.1 p.2 s
  let Q := Matrix.single q.1 q.2 t
  have hp := single_rank_le_one p.1 p.2 s
  have hq := single_rank_le_one q.1 q.2 t
  change P.rank ≤ 1 at hp
  change Q.rank ≤ 1 at hq
  change (M + P + Q).det = 0
  by_contra hn
  have hfull := Matrix.rank_of_det_ne_zero hn
  have h₁ := sum_rank_le M P
  have h₂ := sum_rank_le (M + P) Q
  omega

theorem rank_coordinate_two_zero {ι : Type*} [Fintype ι] (M : Matrix I I K)
    (hM : M.rank + 2 < Fintype.card I) (p q : ι → I × I) (s t : ι → K) :
    (Matrix.of fun i j : ι => (M + Matrix.single (p i).1 (p i).2 (s i) +
      Matrix.single (q j).1 (q j).2 (t j)).det).rank = 0 := by
  have hz : (Matrix.of fun i j : ι => (M + Matrix.single (p i).1 (p i).2 (s i) +
      Matrix.single (q j).1 (q j).2 (t j)).det) = 0 := by
    ext i j
    exact det_coordinate_two_of_corank_gt_two M hM (p i) (q j) (s i) (t j)
  rw [hz, Matrix.rank_zero]

end PEqualNP.Outside.L_lib_7427_aux

namespace PEqualNP.Outside.L_lib_7427_aux
open Finset

theorem all_cut_rank {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (M : Matrix I I ℚ) (U X Y : Finset I) (hXY : Disjoint X Y)
    (P Q : Fin m → I × I) (a b : Fin m → ℚ) (hBase : M.det = 0)
    (hUpper : ∀ i ∈ U, ∀ j ∈ Y, M i j = 0)
    (hLower : ∀ i ∈ univ \ U, ∀ j ∈ X, M i j = 0)
    (hPr : ∀ i, (P i).1 ∈ U) (hPc : ∀ i, (P i).2 ∈ univ \ Y)
    (hQr : ∀ j, (Q j).1 ∈ univ \ U) (hQc : ∀ j, (Q j).2 ∈ univ \ X)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hLeft : ∀ i, (M + Matrix.single (P i).1 (P i).2 (a i)).det = 0)
    (hRight : ∀ j, (M + Matrix.single (Q j).1 (Q j).2 (b j)).det = 0):
    (Matrix.of fun i j =>
      (M + Matrix.single (P i).1 (P i).2 (a i) +
        Matrix.single (Q j).1 (Q j).2 (b j)).det).rank ≤
      max 4 ((univ \ (X ∪ Y)).card + 1) := by
  have hh : M.rank < Fintype.card I := by
    have hle := Matrix.rank_le_card_width M
    by_contra hn
    have hFull : M.rank = Fintype.card I := by omega
    have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hFull))
    exact hu.ne_zero hBase
  by_cases h1 : M.rank + 1 = Fintype.card I
  · exact (corank_one_cut_rank M U X Y hXY P Q a b h1 hUpper hLower hPr hPc hQr hQc
      ha hb hLeft hRight).trans (le_max_right _ _)
  by_cases h2 : M.rank + 2 = Fintype.card I
  · exact (rank_coordinate_two M h2 P Q a b).trans (le_max_left _ _)
  rw [rank_coordinate_two_zero M (by omega) P Q a b]
  exact Nat.zero_le _

end PEqualNP.Outside.L_lib_7427_aux

namespace PEqualNP.Outside.L_lib_7427_aux

open Finset Matrix

def cutWord {n m : ℕ} (F : Finset (E n)) (P Q : Fin m → E n)
    (X Y : Finset (Fin m)) : Finset (E n) :=
  F ∪ (X.image P ∪ Y.image Q)

def edgeCount {n : ℕ} (W : Finset (E n)) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, (i, π i) ∈ W)).card

def indicator {n : ℕ} (W : Finset (E n)) (e : E n) : ℚ := if e ∈ W then 1 else 0

def cutSign {n : ℕ} (T : Finset (E n)) (e : E n) : ℚ := if e ∈ T then -1 else 1

theorem countPermanent {n : ℕ} (H W : Finset (E n)) (hW : W ⊆ H) :
    (mat H (indicator W)).permanent = (edgeCount W : ℚ) := by
  rw [perm_terms, edgeCount, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hx : ∀ i, (i, π i) ∈ W
  · rw [ite_eq_left hx]
    apply Finset.prod_eq_one
    intro i _
    simp [mat, indicator, hx i, hW (hx i)]
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    rw [ite_eq_right (fun h => hi (h i))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mat, indicator, hi])

theorem countZeroDet {n : ℕ} (H T W : Finset (E n)) (nz : edgeCount W = 0) :
    (signed H T (indicator W)).det = 0 := by
  rw [det_terms]
  apply Finset.sum_eq_zero
  intro π _
  have hx : ¬ ∀ i, (i, π i) ∈ W := by
    intro h
    have hh : π ∈ (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, (i,p i) ∈ W)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hp : 0 < edgeCount W := Finset.card_pos.mpr ⟨π,hh⟩
    omega
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hz : mon H (indicator W) π = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mat,indicator,hi])
  rw [hz, mul_zero]

theorem signedInsert {n : ℕ} (H T F : Finset (E n)) (e : E n)
    (he : e ∈ H) (hF : e ∉ F) :
    signed H T (indicator (insert e F)) =
      signed H T (indicator F) + Matrix.single e.1 e.2 (cutSign T e) := by
  classical
  ext i j
  by_cases h : (i,j) = e
  · obtain ⟨r,s⟩ := e
    have hr := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change i = r at hr
    change j = s at hs
    subst r
    subst s
    by_cases hT : (i,j) ∈ T <;>
      simp [signed, mat, indicator, cutSign, hT, he,hF]
  · have hh : ¬ (e.1 = i ∧ e.2 = j) := by
      intro ht
      exact h (Prod.ext ht.1.symm ht.2.symm)
    simp [signed, mat, indicator, hh, h]

theorem signedPair {n m : ℕ} (H T F : Finset (E n)) (P Q : Fin m → E n)
    (hp : ∀ i, P i ∈ H ∧ P i ∉ F)
    (hq : ∀ i, Q i ∈ H ∧ Q i ∉ F)
    (hne : ∀ i j, P i ≠ Q j) (i j : Fin m) :
    signed H T (indicator (cutWord F P Q {i} {j})) =
      signed H T (indicator F) + Matrix.single (P i).1 (P i).2 (cutSign T (P i)) +
        Matrix.single (Q j).1 (Q j).2 (cutSign T (Q j)) := by
  have hword : cutWord F P Q {i} {j} = insert (Q j) (insert (P i) F) := by
    ext x
    simp [cutWord, or_left_comm]
  rw [hword, signedInsert H T _ _ (hq j).1, signedInsert H T _ _ (hp i).1 (hp i).2]
  simp [(hne i j).symm, (hq j).2]

theorem signedSupportZero {n : ℕ} (H T F : Finset (E n))
    (i j : Fin n) (ho : (i,j) ∉ F) : signed H T (indicator F) i j = 0 := by
  simp [signed, mat, indicator, ho]

theorem wordInputs {n m : ℕ} (H F : Finset (E n)) (P Q : Fin m → E n)
    (hH : cutWord F P Q Finset.univ Finset.univ ⊆ H)
    (hdisj : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q)) :
    (∀ i, P i ∈ H ∧ P i ∉ F) ∧ (∀ i, Q i ∈ H ∧ Q i ∉ F) := by
  constructor
  · intro i
    have hi : P i ∈ Finset.univ.image P ∪ Finset.univ.image Q := by
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨hH (Finset.mem_union.mpr (Or.inr hi)),
      fun hF => Finset.disjoint_left.mp hdisj hF hi⟩
  · intro i
    have hi : Q i ∈ Finset.univ.image P ∪ Finset.univ.image Q := by
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨hH (Finset.mem_union.mpr (Or.inr hi)),
      fun hF => Finset.disjoint_left.mp hdisj hF hi⟩

theorem wordDetZeros {n m : ℕ} (H T F : Finset (E n)) (P Q : Fin m → E n)
    (hCross : ∀ X Y, 0 < edgeCount (cutWord F P Q X Y) ↔
      ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) :
    (signed H T (indicator F)).det = 0 ∧
    (∀ i, (signed H T (indicator (insert (P i) F))).det = 0) ∧
    (∀ i, (signed H T (indicator (insert (Q i) F))).det = 0) := by
  have left (X : Finset (Fin m)) : edgeCount (cutWord F P Q X ∅) = 0 := by
    by_contra h
    have hp : 0 < edgeCount (cutWord F P Q X ∅) := Nat.pos_of_ne_zero h
    simpa using (hCross X ∅).mp hp
  have right (Y : Finset (Fin m)) : edgeCount (cutWord F P Q ∅ Y) = 0 := by
    by_contra h
    have hp : 0 < edgeCount (cutWord F P Q ∅ Y) := Nat.pos_of_ne_zero h
    simpa using (hCross ∅ Y).mp hp
  refine ⟨countZeroDet H T F (by simpa [cutWord] using left ∅), ?_, ?_⟩
  · intro i
    apply countZeroDet
    simpa [cutWord, Finset.union_comm, Finset.singleton_union] using left {i}
  · intro i
    apply countZeroDet
    simpa [cutWord, Finset.union_comm, Finset.singleton_union] using right {i}

theorem signedCutUpdates {n m : ℕ} (H T F : Finset (E n)) (P Q : Fin m → E n)
    (hH : cutWord F P Q Finset.univ Finset.univ ⊆ H)
    (hdisj : Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q))
    (hne : ∀ i j, P i ≠ Q j)
    (hCross : ∀ X Y, 0 < edgeCount (cutWord F P Q X Y) ↔
      ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) :
    let M := signed H T (indicator F)
    let L (i : Fin m) := Matrix.single (P i).1 (P i).2 (cutSign T (P i))
    let R (j : Fin m) := Matrix.single (Q j).1 (Q j).2 (cutSign T (Q j))
    M.det = 0 ∧ (∀ i, (M + L i).det = 0) ∧ (∀ j, (M + R j).det = 0) ∧
      (∀ i j, signed H T (indicator (cutWord F P Q {i} {j})) = M + L i + R j) := by
  obtain ⟨hp,hq⟩ := wordInputs H F P Q hH hdisj
  obtain ⟨h0,hp0,hq0⟩ := wordDetZeros H T F P Q hCross
  dsimp only
  refine ⟨h0,?_,?_,signedPair H T F P Q hp hq hne⟩
  · intro i
    have hz := hp0 i
    rwa [signedInsert H T F _ (hp i).1 (hp i).2] at hz
  · intro j
    have hz := hq0 j
    rwa [signedInsert H T F _ (hq j).1 (hq j).2] at hz

theorem cutEntries {n m : ℕ} (rows left right : Finset (Fin n))
    (F : Finset (E n)) (P Q : Fin m → E n)
    (hdis : Disjoint left right)
    (hF : F ⊆
      rows.product (left ∪ (Finset.univ \ (left ∪ right))) ∪
        (Finset.univ \ rows).product (right ∪ (Finset.univ \ (left ∪ right))))
    (hP : ∀ i, P i ∈ rows.product (left ∪ (Finset.univ \ (left ∪ right))))
    (hQ : ∀ i, Q i ∈ (Finset.univ \ rows).product (right ∪ (Finset.univ \ (left ∪ right)))) :
    (∀ i, (P i).1 ∈ rows ∧ (P i).2 ∈ Finset.univ \ right) ∧
    (∀ i, (Q i).1 ∈ Finset.univ \ rows ∧ (Q i).2 ∈ Finset.univ \ left) ∧
    (∀ i j, P i ≠ Q j) ∧
    (∀ i ∈ rows, ∀ j ∈ right, (i,j) ∉ F) ∧
    (∀ i ∉ rows, ∀ j ∈ left, (i,j) ∉ F) := by
  have leftNoRight {j : Fin n} (hj : j ∈ left ∪ (Finset.univ \ (left ∪ right))) :
      j ∉ right := by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.disjoint_left.mp hdis h
    · exact fun hr => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hr)
  have rightNoLeft {j : Fin n} (hj : j ∈ right ∪ (Finset.univ \ (left ∪ right))) :
      j ∉ left := by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.disjoint_left.mp hdis.symm h
    · exact fun hl => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hl)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp (hP i)
    exact ⟨hr,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,leftNoRight hc⟩⟩
  · intro i
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp (hQ i)
    exact ⟨hr,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,rightNoLeft hc⟩⟩
  · intro i j h
    have hp := (Finset.mem_product.mp (hP i)).1
    have hq := (Finset.mem_sdiff.mp (Finset.mem_product.mp (hQ j)).1).2
    exact hq ((congrArg Prod.fst h) ▸ hp)
  · intro i hi j hj hij
    rcases Finset.mem_union.mp (hF hij) with hl | hr
    · exact (leftNoRight (Finset.mem_product.mp hl).2) hj
    · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hr).1).2 hi
  · intro i hi j hj hij
    rcases Finset.mem_union.mp (hF hij) with hl | hr
    · exact hi (Finset.mem_product.mp hl).1
    · exact (rightNoLeft (Finset.mem_product.mp hr).2) hj

private theorem scaleRank {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (c : ℚ) :
    (c • M).rank ≤ M.rank := by
  have h : c • M = Matrix.diagonal (fun _ : Fin m => c) * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  rw [h]
  exact Matrix.rank_mul_le_right _ _

private theorem rankSum {m k : ℕ} (A : Fin k → Matrix (Fin m) (Fin m) ℚ)
    (c : Fin k → ℚ) (r : ℕ) (hA : ∀ a, (A a).rank ≤ r) :
    (∑ a, c a • A a).rank ≤ k * r := by
  have h (s : Finset (Fin k)) : (∑ a ∈ s, c a • A a).rank ≤ s.card * r := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
        have h1 := sum_rank_le (c a • A a) (∑ z ∈ s, c z • A z)
        have h2 := (scaleRank (A a) (c a)).trans (hA a)
        omega
  simpa using h Finset.univ

theorem levelsFromCutRanks {n m k : ℕ} (hm : 2 ≤ m)
    (H F : Finset (E n)) (P Q : Fin m → E n) (mask : Fin k → Finset (E n))
    (c : Fin k → ℚ) (levels : Finset ℕ) (r : ℕ)
    (hExp : ∀ w : E n → ℚ, (mat H w).permanent =
      ∑ a, c a * (signed H (mask a) w).det)
    (hWord : cutWord F P Q Finset.univ Finset.univ ⊆ H)
    (hCross : ∀ X Y, 0 < edgeCount (cutWord F P Q X Y) ↔
      ∃ i ∈ X, ∃ j ∈ Y, i ≠ j)
    (hLevel : ∀ i j, i ≠ j → edgeCount (cutWord F P Q {i} {j}) ∈ levels)
    (hRank : ∀ a, (Matrix.of fun i j : Fin m =>
      (signed H (mask a) (indicator (cutWord F P Q {i} {j}))).det).rank ≤ r) :
    m ≤ (k*r + levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ k*r) := by
  classical
  let Z : Matrix (Fin m) (Fin m) ℚ := fun i j => (edgeCount (cutWord F P Q {i} {j}) : ℚ)
  let A (a : Fin k) : Matrix (Fin m) (Fin m) ℚ :=
    fun i j => (signed H (mask a) (indicator (cutWord F P Q {i} {j}))).det
  have hZ : Z = ∑ a, c a • A a := by
    ext i j
    have hs : cutWord F P Q {i} {j} ⊆ H := by
      apply Finset.Subset.trans _ hWord
      unfold cutWord
      gcongr <;> exact Finset.subset_univ _
    have hE := hExp (indicator (cutWord F P Q {i} {j}))
    rw [countPermanent H _ hs] at hE
    change Z i j = (∑ a, c a • A a) i j
    rw [Matrix.sum_apply]
    change (edgeCount (cutWord F P Q {i} {j}) : ℚ) = _
    exact hE
  have hz : Z.rank ≤ k*r := by
    rw [hZ]
    exact rankSum A c r hRank
  refine PEqualNP.Outside.L_lib_7427_aux.Levels.rankToLevels hm Z levels ?_ ?_ hz
  · intro i
    have h : edgeCount (cutWord F P Q {i} {i}) = 0 := by
      by_contra hn
      have hh := (hCross {i} {i}).mp (Nat.pos_of_ne_zero hn)
      simp at hh
    simp [Z,h]
  · intro i j h
    refine ⟨edgeCount (cutWord F P Q {i} {j}), hLevel i j h, ?_, rfl⟩
    exact (hCross {i} {j}).mpr ⟨i, Finset.mem_singleton_self _, j, Finset.mem_singleton_self _, h⟩

end PEqualNP.Outside.L_lib_7427_aux

open PEqualNP.Outside.L_lib_7427_aux

theorem PEqualNP.Outside.L_lib_7427 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (n d k : ℕ) (H C₀ : Finset (Fin n × Fin n)) (B : Fin d → Finset (Fin n × Fin n))
  (A : Fin k → Finset (Fin d)) (c : Fin k → ℚ),
  let I := Fin n
  let E := I × I
  let phase : Finset E → Equiv.Perm I → ℤ := fun M π =>
    (Finset.univ : Finset I).prod (fun i => if (i, π i) ∈ M then (-1 : ℤ) else 1)
  let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => if (i, j) ∈ H then w (i, j) else 0
  let signed : Finset E → (E → ℚ) → Matrix I I ℚ := fun M w i j =>
    if (i, j) ∈ M then -(mat w i j) else mat w i j
  (∀ π : Equiv.Perm I, (∀ i, (i, π i) ∈ H) →
    ((Equiv.Perm.sign π : ℤ) : ℚ) = (phase C₀ π : ℚ) *
      (Finset.univ : Finset (Fin k)).sum (fun a =>
        c a * ((A a).prod (fun r => (phase (B r) π : ℚ))))) →
  (∃ mask : Fin k → Finset E, ∀ w : E → ℚ,
    (mat w).permanent =
      (Finset.univ : Finset (Fin k)).sum (fun a => c a * (signed (mask a) w).det)) ∧
  ∀ (m : ℕ) (rows left right : Finset I) (F : Finset E)
    (P Q : Fin m → E) (levels : Finset ℕ),
    let S := Finset.univ \ (left ∪ right)
    let L := rows.product (left ∪ S)
    let R := (Finset.univ \ rows).product (right ∪ S)
    let word := fun (X Y : Finset (Fin m)) => F ∪ (X.image P ∪ Y.image Q)
    let count := fun (W : Finset E) =>
      (Finset.univ.filter (fun π : Equiv.Perm I => ∀ i, (i, π i) ∈ W)).card
    let b := k * max 4 (S.card + 1)
    2 ≤ m → Disjoint left right → left.card ≤ rows.card →
    rows.card - left.card ≤ S.card → F ⊆ L ∪ R →
    (∀ i, P i ∈ L) → (∀ i, Q i ∈ R) →
    Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) →
    word Finset.univ Finset.univ ⊆ H →
    (∀ X Y, 0 < count (word X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) →
    (∀ i j, i ≠ j → count (word {i} {j}) ∈ levels) →
    m ≤ (b + levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b)) := by
  dsimp only
  intro n d k H C₀ B A c h
  classical
  have eqIndex :
      (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  have eqCell :
      (fun a b : E n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (E n)) := Subsingleton.elim _ _
  rw [eqIndex] at h
  rw [eqIndex]
  have he (π : Equiv.Perm (Fin n)) (hp : ∀ i, (i, π i) ∈ H) :
      sg π = phase C₀ π * ∑ a, c a * ∏ x ∈ A a, phase (B x) π := by
    have hz := h π hp
    have hPhase (T : Finset (E n)) :
        (∏ i : Fin n, @ite ℤ ((i, π i) ∈ T) (Classical.propDecidable _) (-1) 1) =
          intPhase T π := by
      unfold intPhase
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : (i, π i) ∈ T <;> simp [hi]
    simpa only [hPhase, cast_intPhase, sg] using hz
  obtain ⟨mask, hExp⟩ := expand H C₀ B A c he
  constructor
  · refine ⟨mask, fun w => ?_⟩
    have hMat : (fun i j : Fin n =>
        @ite ℚ ((i, j) ∈ H) (Classical.propDecidable _) (w (i,j)) 0) = mat H w := by
      funext i j
      by_cases hi : (i,j) ∈ H <;> simp [mat, hi]
    have hSigned (T : Finset (E n)) : (fun i j : Fin n =>
        @ite ℚ ((i,j) ∈ T) (Classical.propDecidable _) (-(mat H w i j)) (mat H w i j)) =
        signed H T w := by
      funext i j
      by_cases hi : (i,j) ∈ T <;> simp [signed, hi]
    have hSigned' (T : Finset (E n)) : (fun i j : Fin n =>
        @ite ℚ ((i,j) ∈ T) (Classical.propDecidable _)
          (-(@ite ℚ ((i,j) ∈ H) (Classical.propDecidable _) (w (i,j)) 0))
          (@ite ℚ ((i,j) ∈ H) (Classical.propDecidable _) (w (i,j)) 0)) = signed H T w := by
      rw [← hSigned T]
      exact congrArg (fun (D : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) =>
        @ite ℚ ((i,j) ∈ T) (Classical.propDecidable _) (-(D i j)) (D i j)) hMat
    simpa only [hMat, hSigned'] using hExp w
  intro m rows left right F P Q levels hm hDisjoint _ _ hF hP hQ hFPQ hWord hCross hLevel
  rw [eqCell] at hF
  rw [eqCell] at hFPQ
  rw [eqCell] at hWord
  rw [eqCell] at hCross
  rw [eqCell] at hLevel
  have countEq (W : Finset (E n)) :
      (@Finset.filter (Equiv.Perm (Fin n)) (fun π => ∀ i, (i, π i) ∈ W)
        (fun π => Classical.propDecidable (∀ i, (i, π i) ∈ W)) Finset.univ).card =
      edgeCount W := by
    unfold edgeCount
    congr 1
    ext π
    simp only [Finset.mem_filter]
  simp only [countEq] at hCross
  simp only [countEq] at hLevel
  obtain ⟨hp, hq, hpq, hUpper, hLower⟩ := cutEntries rows left right F P Q hDisjoint hF hP hQ
  apply levelsFromCutRanks hm H F P Q mask c levels _ hExp hWord hCross hLevel
  intro a
  obtain ⟨h0, hl, hr, hpair⟩ := signedCutUpdates H (mask a) F P Q hWord hFPQ hpq hCross
  have hz (e : E n) : cutSign (mask a) e ≠ 0 := by
    unfold cutSign
    split <;> norm_num
  have hRank := all_cut_rank (signed H (mask a) (indicator F)) rows left right hDisjoint P Q
    (fun i => cutSign (mask a) (P i)) (fun j => cutSign (mask a) (Q j)) h0
    (fun i hi j hj => signedSupportZero _ _ _ i j (hUpper i hi j hj))
    (fun i hi j hj => signedSupportZero _ _ _ i j (hLower i (Finset.mem_sdiff.mp hi).2 j hj))
    (fun i => (hp i).1) (fun i => (hp i).2) (fun j => (hq j).1) (fun j => (hq j).2)
    (fun i => hz (P i)) (fun j => hz (Q j)) hl hr
  simpa only [hpair] using hRank
