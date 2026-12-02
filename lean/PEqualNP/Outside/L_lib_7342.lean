import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_7342

open scoped BigOperators

private def vertexTotal {R : Type} [CommRing R] {n m : ℕ}
    (s : Fin m → Fin n) (f : Fin m → R) (v : Fin n) : R :=
  ∑ e : Fin m, if s e = v then f e else 0

private lemma groupInteraction {R : Type} [CommRing R] {n m : ℕ}
    (s t : Fin m → Fin n) (f g : Fin m → R) :
    (∑ a : Fin m, ∑ b : Fin m, f a * g b * (if s a = t b then 1 else 0)) =
      ∑ v : Fin n, vertexTotal s f v * vertexTotal t g v := by
  have hinner (a : Fin m) :
      (∑ b : Fin m, f a * g b * (if s a = t b then 1 else 0)) =
        f a * vertexTotal t g (s a) := by
    rw [vertexTotal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : s a = t b
    · simp only [if_pos h, if_pos h.symm, mul_one]
    · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]
  calc
    _ = ∑ a : Fin m, f a * vertexTotal t g (s a) :=
      Finset.sum_congr rfl (fun a _ => hinner a)
    _ = ∑ v : Fin n, ∑ a ∈ Finset.univ.filter (fun a => s a = v),
          f a * vertexTotal t g (s a) :=
      (Finset.sum_fiberwise Finset.univ s (fun a => f a * vertexTotal t g (s a))).symm
    _ = ∑ v : Fin n, ∑ a ∈ Finset.univ.filter (fun a => s a = v),
          f a * vertexTotal t g v := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_mul, Finset.sum_filter]
      rfl

private lemma edgeForm_eq {R : Type} [CommRing R] {n m : ℕ}
    (src dst : Fin m → Fin n) (f g : Fin m → R) :
    (∑ a : Fin m, ∑ b : Fin m,
      f a * g b * ((if dst a = src b then 1 else 0) - (if src a = dst b then 1 else 0))) =
    ∑ v : Fin n, (vertexTotal dst f v * vertexTotal src g v -
      vertexTotal src f v * vertexTotal dst g v) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [groupInteraction dst src f g, groupInteraction src dst f g]

private lemma cyclicSum_zero (k : ℕ) (x : Fin (k + 1) → ZMod 3) :
    (∑ i : Fin (k + 1),
      (x i - x ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩)) = 0 := by
  have hrotate (i : Fin (k + 1)) :
      finRotate (k + 1) i = ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩ := by
    rw [finRotate_apply]
    apply Fin.ext
    change (i.val + (1 : Fin (k + 1)).val) % (k + 1) = (i.val + 1) % (k + 1)
    rw [Fin.val_one', Nat.add_mod_mod]
  simp_rw [← hrotate]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate (k + 1)) x, sub_self]

private lemma nonzero_square : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by
  decide +kernel

private lemma deletedProducts_zero {N : ℕ} (d : Fin N → ZMod 3)
    (hnz : ∀ i, d i ≠ 0) (hsum : ∑ i, d i = 0) :
    (∑ j : Fin N, (Finset.univ.erase j).prod d) = 0 := by
  calc
    _ = ∑ j : Fin N, Finset.univ.prod d * d j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ j), mul_assoc,
        nonzero_square (d j) (hnz j), mul_one]
    _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]

end PEqualNP.Outside.L_lib_7342

theorem PEqualNP.Outside.L_lib_7342 : (∀ (R : Type) [CommRing R] (n m : ℕ) (src dst : Fin m → Fin n),
  let Q (f g : Fin m → R) : R :=
    (Finset.univ : Finset (Fin m)).sum (fun e1 : Fin m =>
      (Finset.univ : Finset (Fin m)).sum (fun e2 : Fin m =>
        f e1 * g e2 * ((if dst e1 = src e2 then (1 : R) else (0 : R)) - (if src e1 = dst e2 then (1 : R) else (0 : R)))))
  let isFlow (f : Fin m → R) : Prop :=
    ∀ v : Fin n,
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => if src e = v then f e else (0 : R)) =
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => if dst e = v then f e else (0 : R))
  (∀ f g : Fin m → R, Q f g + Q g f = (0 : R)) ∧
  (∀ f g : Fin m → R, isFlow f → isFlow g → Q f g = (0 : R))) ∧
(∀ (k : ℕ) (x : Fin (k + 1) → ZMod 3),
  let d (i : Fin (k + 1)) : ZMod 3 :=
    x i - x ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩
  (∀ i : Fin (k + 1), d i ≠ (0 : ZMod 3)) →
  (Finset.univ : Finset (Fin (k + 1))).sum (fun j : Fin (k + 1) =>
    ((Finset.univ : Finset (Fin (k + 1))).erase j).prod d) = (0 : ZMod 3)) := by
  constructor
  · intro R _ n m src dst
    constructor
    · intro f g
      dsimp only
      rw [PEqualNP.Outside.L_lib_7342.edgeForm_eq, PEqualNP.Outside.L_lib_7342.edgeForm_eq,
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro v _
      rw [mul_comm (PEqualNP.Outside.L_lib_7342.vertexTotal dst g v),
        mul_comm (PEqualNP.Outside.L_lib_7342.vertexTotal src g v),
        sub_add_sub_cancel, sub_self]
    · intro f g hf hg
      dsimp only
      rw [PEqualNP.Outside.L_lib_7342.edgeForm_eq]
      apply Finset.sum_eq_zero
      intro v _
      have hf' : PEqualNP.Outside.L_lib_7342.vertexTotal src f v =
          PEqualNP.Outside.L_lib_7342.vertexTotal dst f v := hf v
      have hg' : PEqualNP.Outside.L_lib_7342.vertexTotal src g v =
          PEqualNP.Outside.L_lib_7342.vertexTotal dst g v := hg v
      rw [hf', hg', sub_self]
  · intro k x
    dsimp only
    intro hnz
    exact PEqualNP.Outside.L_lib_7342.deletedProducts_zero _ hnz
      (PEqualNP.Outside.L_lib_7342.cyclicSum_zero k x)
