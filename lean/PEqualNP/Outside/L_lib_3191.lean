import PEqualNP.Defs
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace PEqualNP.Outside.L_lib_3191

open scoped BigOperators
open Function

noncomputable def relCode {V : Type} [Fintype V] (R : Setoid V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => R p.1 p.2

theorem mem_relCode {V : Type} [Fintype V] (R : Setoid V) (a b : V) :
    (a,b) ∈ relCode R ↔ R a b := by
  classical
  simp [relCode]

theorem relCode_injective {V : Type} [Fintype V] :
    Injective (relCode (V := V)) := by
  intro R S h
  ext a b
  rw [← mem_relCode R, ← mem_relCode S, h]

noncomputable instance {V : Type} [Fintype V] : Fintype (Setoid V) :=
  Fintype.ofInjective relCode relCode_injective

noncomputable def extra {X : Type} (s t : X) := {x : X // x ≠ s ∧ x ≠ t}

def Colors (n : Nat) := Option (Option (Fin n))

instance (n : Nat) : Fintype (Colors n) := inferInstanceAs (Fintype (Option (Option (Fin n))))

def Pinned {X : Type} (s t : X) (n : Nat) :=
  {f : X → Colors n // f s = none ∧ f t = some none}

def PinnedInj {X : Type} (s t : X) (n : Nat) :=
  {f : Pinned s t n // Injective f.val}

noncomputable instance {X : Type} [Fintype X] (s t : X) (n : Nat) :
    Fintype (Pinned s t n) := by
  classical
  unfold Pinned Colors
  infer_instance

noncomputable instance {X : Type} [Fintype X] (s t : X) (n : Nat) :
    Fintype (PinnedInj s t n) := by
  classical
  unfold PinnedInj
  infer_instance

noncomputable instance {X : Type} [Fintype X] (s t : X) :
    Fintype (extra s t) := by
  classical
  unfold extra
  infer_instance

noncomputable def extendPinned {X : Type} {s t : X} {Y : Type}
    (a b : Y) (g : extra s t → Y) (x : X) : Y := by
  classical
  exact if hs : x = s then a else if ht : x = t then b else g ⟨x, hs, ht⟩

theorem extend_left {X Y : Type} {s t : X} (a b : Y) (g : extra s t → Y) :
    extendPinned a b g s = a := by simp [extendPinned]

theorem extend_right {X Y : Type} {s t : X} (h : s ≠ t) (a b : Y)
    (g : extra s t → Y) : extendPinned a b g t = b := by simp [extendPinned, h.symm]

theorem extend_extra {X Y : Type} {s t : X} (a b : Y) (g : extra s t → Y)
    (x : extra s t) : extendPinned a b g x.val = g x := by
  cases x with
  | mk x hx => simp [extendPinned, hx.1, hx.2]

theorem pinned_ext {X : Type} {s t : X} {n : Nat} {f g : Pinned s t n}
    (h : ∀ x : extra s t, f.val x.val = g.val x.val) : f = g := by
  classical
  apply Subtype.ext
  funext x
  by_cases hs : x = s
  · subst x
    exact f.property.1.trans g.property.1.symm
  by_cases ht : x = t
  · subst x
    exact f.property.2.trans g.property.2.symm
  exact h ⟨x, hs, ht⟩

noncomputable def pinnedEquiv {X : Type} {s t : X} (h : s ≠ t) (n : Nat) :
    Pinned s t n ≃ (extra s t → Colors n) where
  toFun f x := f.val x.val
  invFun g := ⟨extendPinned none (some none) g, extend_left _ _ _, extend_right h _ _ _⟩
  left_inv f := pinned_ext fun x => extend_extra none (some none) (fun y => f.val y.val) x
  right_inv g := funext fun x => extend_extra _ _ _ x

theorem inj_extra_color {X : Type} {s t : X} {n : Nat} (f : PinnedInj s t n)
    (x : extra s t) : ∃ y : Fin n, f.val.val x.val = some (some y) := by
  have hs : f.val.val x.val ≠ none := fun e => x.property.1 (f.property (e.trans f.val.property.1.symm))
  have ht : f.val.val x.val ≠ some none := fun e => x.property.2 (f.property (e.trans f.val.property.2.symm))
  cases e : f.val.val x.val with
  | none => exact (hs e).elim
  | some y =>
    cases y with
    | none => exact (ht e).elim
    | some y => exact ⟨y, rfl⟩

noncomputable def pinnedEmb {X : Type} {s t : X} {n : Nat} (f : PinnedInj s t n) :
    extra s t ↪ Fin n where
  toFun x := (inj_extra_color f x).choose
  inj' x y h := Subtype.ext (f.property ((inj_extra_color f x).choose_spec.trans
    ((congrArg (fun a : Fin n => some (some a)) h).trans (inj_extra_color f y).choose_spec.symm)))

theorem pinnedEmb_spec {X : Type} {s t : X} {n : Nat} (f : PinnedInj s t n)
    (x : extra s t) : f.val.val x.val = some (some (pinnedEmb f x)) :=
  (inj_extra_color f x).choose_spec

noncomputable def embPinned {X : Type} {s t : X} (h : s ≠ t) {n : Nat}
    (g : extra s t ↪ Fin n) : PinnedInj s t n := by
  classical
  let f := (pinnedEquiv h n).symm (fun x => some (some (g x)))
  have hf (x : extra s t) : f.val x.val = some (some (g x)) :=
    extend_extra none (some none) (fun y => some (some (g y))) x
  refine ⟨f, ?_⟩
  intro x y e
  by_cases xs : x = s <;> by_cases xt : x = t <;>
    by_cases ys : y = s <;> by_cases yt : y = t
  all_goals try contradiction
  all_goals try first | exact xs.trans ys.symm | exact xt.trans yt.symm
  all_goals try first | rw [xs, f.property.1] at e | rw [xt, f.property.2] at e | rw [hf ⟨x, xs, xt⟩] at e
  all_goals try first | rw [ys, f.property.1] at e | rw [yt, f.property.2] at e | rw [hf ⟨y, ys, yt⟩] at e
  all_goals try contradiction
  all_goals try (have ee := Option.some.inj e; contradiction)
  all_goals exact congrArg Subtype.val (g.injective (Option.some.inj (Option.some.inj e)))

theorem embPinned_spec {X : Type} {s t : X} (h : s ≠ t) {n : Nat}
    (g : extra s t ↪ Fin n) (x : extra s t) :
    (embPinned h g).val.val x.val = some (some (g x)) :=
  extend_extra none (some none) (fun y => some (some (g y))) x

noncomputable def pinnedInjEquiv {X : Type} {s t : X} (h : s ≠ t) (n : Nat) :
    PinnedInj s t n ≃ (extra s t ↪ Fin n) where
  toFun := pinnedEmb
  invFun := embPinned h
  left_inv f := Subtype.ext (pinned_ext fun x => (embPinned_spec h _ x).trans (pinnedEmb_spec f x).symm)
  right_inv g := by
    apply Function.Embedding.ext
    intro x
    exact Option.some.inj (Option.some.inj ((pinnedEmb_spec (embPinned h g) x).symm.trans
      (embPinned_spec h g x)))

theorem card_extra {X : Type} [Fintype X] {s t : X} (h : s ≠ t) :
    Fintype.card (extra s t) = Fintype.card X - 2 := by
  classical
  let T : Finset X := (Finset.univ.erase s).erase t
  have e : extra s t ≃ ↥T := Equiv.subtypeEquivRight fun x => by
    simp [T, and_comm]
  have hs : s ∈ (Finset.univ : Finset X) := Finset.mem_univ _
  have ht : t ∈ (Finset.univ.erase s : Finset X) := by simp [h.symm]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem ht,
    Finset.card_erase_of_mem hs, Finset.card_univ]
  omega

def point {V : Type} (R : Setoid V) (a : V) : Quotient R := Quotient.mk R a

noncomputable instance {V : Type} [Fintype V] (R : Setoid V) : Fintype (Quotient R) := by
  classical
  exact Fintype.ofSurjective (point R) fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩

theorem point_eq {V : Type} (R : Setoid V) (s t : V) : point R s = point R t ↔ R s t :=
  ⟨Quotient.exact, Quotient.sound⟩

noncomputable def blockCount {V : Type} [Fintype V] (R : Setoid V) :=
  Fintype.card (Quotient R) - 2

def Through {V : Type} (s t : V) (R : Setoid V) (n : Nat) :=
  {f : Pinned s t n // R ≤ Setoid.ker f.val}

noncomputable instance {V : Type} [Fintype V] (s t : V) (R : Setoid V) (n : Nat) :
    Fintype (Through s t R n) := by
  classical
  unfold Through
  infer_instance

def throughEquiv {V : Type} (s t : V) (R : Setoid V) (n : Nat) :
    Through s t R n ≃ Pinned (point R s) (point R t) n where
  toFun f := ⟨Quotient.lift f.val.val f.property, f.val.property⟩
  invFun f := ⟨⟨f.val ∘ point R, f.property⟩, fun _ _ h => congrArg f.val (Quotient.sound h)⟩
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun q => Quotient.inductionOn q fun _ => rfl)

def Exact {V : Type} (s t : V) (R : Setoid V) (n : Nat) :=
  {f : Pinned s t n // Setoid.ker f.val = R}

noncomputable instance {V : Type} [Fintype V] (s t : V) (R : Setoid V) (n : Nat) :
    Fintype (Exact s t R n) := by
  classical
  unfold Exact
  infer_instance

def exactEquiv {V : Type} (s t : V) (R : Setoid V) (n : Nat) :
    Exact s t R n ≃ PinnedInj (point R s) (point R t) n where
  toFun f := by
    have h : R ≤ Setoid.ker f.val.val := f.property.ge
    exact ⟨throughEquiv s t R n ⟨f.val, h⟩,
      (Setoid.lift_injective_iff_ker_eq_of_le h).2 f.property⟩
  invFun g := by
    let f := (throughEquiv s t R n).symm g.val
    have hg : (Quotient.lift f.val.val f.property : Quotient R → Colors n) = g.val.val :=
      congrArg Subtype.val (Equiv.apply_symm_apply (throughEquiv s t R n) g.val)
    exact ⟨f.val, (Setoid.lift_injective_iff_ker_eq_of_le f.property).1
      (hg.symm ▸ g.property)⟩
  left_inv _ := rfl
  right_inv g := Subtype.ext (Equiv.apply_symm_apply (throughEquiv s t R n) g.val)

def decompose {V : Type} (s t : V) (R : Setoid V) (n : Nat) :
    Through s t R n ≃ (Σ S : {S : Setoid V // R ≤ S}, Exact s t S.val n) where
  toFun f := ⟨⟨Setoid.ker f.val.val, f.property⟩, ⟨f.val, rfl⟩⟩
  invFun f := ⟨f.2.val, f.2.property.symm ▸ f.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨S, hS⟩, ⟨f, hf⟩⟩
    change Setoid.ker f.val = S at hf
    subst S
    rfl

theorem card_through {V : Type} [Fintype V] (s t : V) (R : Setoid V) (n : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Through s t R n) = if R s t then 0 else (n + 2) ^ blockCount R := by
  classical
  rw [Fintype.card_congr (throughEquiv s t R n)]
  by_cases h : R s t
  · rw [if_pos h]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun f => ?_⟩
    have e : (none : Colors n) = some none := f.property.1.symm.trans
      ((congrArg f.val ((point_eq R s t).2 h)).trans f.property.2)
    cases e
  · have hst : point R s ≠ point R t := fun e => h ((point_eq R s t).1 e)
    rw [if_neg h, Fintype.card_congr (pinnedEquiv hst n), Fintype.card_fun, card_extra hst]
    have hc : Fintype.card (Colors n) = n + 2 := by
      change Fintype.card (Option (Option (Fin n))) = _
      simp [Fintype.card_option, Nat.add_assoc]
    rw [hc]
    rfl

theorem card_exact {V : Type} [Fintype V] (s t : V) (R : Setoid V) (n : Nat) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Exact s t R n) = if R s t then 0 else n.descFactorial (blockCount R) := by
  classical
  rw [Fintype.card_congr (exactEquiv s t R n)]
  by_cases h : R s t
  · rw [if_pos h]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun f => ?_⟩
    have e : (none : Colors n) = some none := f.val.property.1.symm.trans
      ((congrArg f.val.val ((point_eq R s t).2 h)).trans f.val.property.2)
    cases e
  · have hst : point R s ≠ point R t := fun e => h ((point_eq R s t).1 e)
    rw [if_neg h, Fintype.card_congr (pinnedInjEquiv hst n), Fintype.card_embedding_eq,
      Fintype.card_fin, card_extra hst]
    rfl

noncomputable def weightPoly {V : Type} [Fintype V] (s t : V) (R : Setoid V) :
    Polynomial ℤ := by
  classical
  exact if R s t then 0 else descPochhammer ℤ (blockCount R)

theorem weightPoly_eval {V : Type} [Fintype V] (s t : V) (R : Setoid V) (n : Nat) :
    (weightPoly s t R).eval (n : ℤ) = Fintype.card (Exact s t R n) := by
  classical
  rw [card_exact]
  by_cases h : R s t <;> simp [weightPoly, h, descPochhammer_eval_eq_descFactorial]

-- Group pinned colorings by their equivalence relation, then use polynomial equality.
theorem weightPoly_sum {V : Type} [Fintype V] (s t : V) (R : Setoid V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∑ S : Setoid V, if R ≤ S then weightPoly s t S else 0) =
      if R s t then 0 else (Polynomial.X + 2) ^ blockCount R := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun n : Nat => (n : ℤ)) Int.ofNat_injective).mono
  rintro _ ⟨n, rfl⟩
  change (∑ S : Setoid V, if R ≤ S then weightPoly s t S else 0).eval (n : ℤ) = _
  have hc := Fintype.card_congr (decompose s t R n)
  rw [Fintype.card_sigma, card_through] at hc
  have hs := congrArg (fun a : Nat => (a : ℤ)) hc
  rw [Nat.cast_sum] at hs
  have hr : ((if R s t then 0 else (n + 2) ^ blockCount R : Nat) : ℤ) =
      (if R s t then 0 else (Polynomial.X + 2) ^ blockCount R : Polynomial ℤ).eval (n : ℤ) := by
    split_ifs <;> simp [Nat.cast_add, Nat.cast_pow]
  rw [hr] at hs
  rw [hs]
  rw [← Finset.sum_filter, Polynomial.eval_finsetSum]
  simp_rw [weightPoly_eval]
  exact Finset.sum_subtype (Finset.univ.filter fun S : Setoid V => R ≤ S)
    (fun _ => by simp) (fun S => (Fintype.card (Exact s t S n) : ℤ))

theorem weight_at_neg_one (n : Nat) :
    (descPochhammer ℤ n).eval (-1) = (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
  induction n with
  | zero => simp [descPochhammer_zero]
  | succ n ih =>
    rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
    ring

noncomputable def weight {V : Type} [Fintype V] (m : Nat) (s t : V) (R : Setoid V) : ZMod m :=
  ((weightPoly s t R).eval (-1) : ℤ)

theorem weight_formula {V : Type} [Fintype V] (m : Nat) (s t : V) (R : Setoid V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    weight m s t R = if R s t then 0 else
      (-1 : ZMod m) ^ blockCount R * ((blockCount R).factorial : ZMod m) := by
  classical
  by_cases h : R s t <;> simp [weight, weightPoly, h, weight_at_neg_one]

theorem weight_sum {V : Type} [Fintype V] (m : Nat) (s t : V) (R : Setoid V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∑ S : Setoid V, if R ≤ S then weight m s t S else 0) =
      if R s t then 0 else 1 := by
  classical
  have h := congrArg (fun P : Polynomial ℤ => P.eval (-1)) (weightPoly_sum s t R)
  have he (n : Nat) : ((Polynomial.X + 2 : Polynomial ℤ) ^ n).eval (-1) = 1 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  simp only [Polynomial.eval_finsetSum, apply_ite (Polynomial.eval (-1 : ℤ)),
    Polynomial.eval_zero, he] at h
  have hc := congrArg (Int.castRingHom (ZMod m)) h
  rw [map_sum] at hc
  simp only [apply_ite (Int.castRingHom (ZMod m)), map_zero, map_one] at hc
  have hcast (a : ℤ) : Int.castRingHom (ZMod m) a = (a : ZMod m) := rfl
  simpa only [hcast, weight] using hc

noncomputable def zetaMatrix (I K : Type) [PartialOrder I] [Zero K] [One K] : Matrix I I K := by
  classical
  exact fun i j => if i ≤ j then 1 else 0

theorem zeta_left_inverse (I K : Type) [Fintype I] [PartialOrder I] [Ring K] [DecidableEq I] :
    ∃ L : Matrix I I K, L * zetaMatrix I K = 1 := by
  classical
  letI : LocallyFiniteOrder I := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let M : IncidenceAlgebra K I := IncidenceAlgebra.mu K
  let L : Matrix I I K := Matrix.of fun i j => M i j
  refine ⟨L, ?_⟩
  ext i j
  have h := congrArg (fun f : IncidenceAlgebra K I => f i j) (IncidenceAlgebra.mu_mul_zeta K I)
  simp only [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, IncidenceAlgebra.zeta_apply] at h
  change (∑ l ∈ Finset.Icc i j, M i l * (if l ≤ j then 1 else 0)) = _ at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  change (∑ l : I, M i l * (if l ≤ j then 1 else 0)) =
    ∑ l ∈ Finset.Icc i j, M i l * (if l ≤ j then 1 else 0)
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro l _ hl
  by_cases hlj : l ≤ j
  · have hil : ¬ i ≤ l := fun hh => hl (Finset.mem_Icc.mpr ⟨hh, hlj⟩)
    have hm : M i l = 0 := IncidenceAlgebra.apply_eq_zero_of_not_le hil M
    simp [hm]
  · simp [hlj]

noncomputable def kernel {V : Type} (m : Nat) (s t : V) : Matrix (Setoid V) (Setoid V) (ZMod m) := by
  classical
  exact fun P Q => if (P ⊔ Q) s t then 0 else 1

theorem kernel_factor {V : Type} [Fintype V] (m : Nat) (s t : V) :
    letI : DecidableEq (Setoid V) := Classical.decEq _
    kernel m s t = zetaMatrix (Setoid V) (ZMod m) * Matrix.diagonal (weight m s t) *
      (zetaMatrix (Setoid V) (ZMod m)).transpose := by
  classical
  ext P Q
  change (if (P ⊔ Q) s t then (0 : ZMod m) else 1) = _
  rw [Matrix.mul_apply, ← weight_sum m s t (P ⊔ Q)]
  apply Finset.sum_congr rfl
  intro R _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hp : P ≤ R <;> by_cases hq : Q ≤ R <;> simp [zetaMatrix, sup_le_iff, hp, hq]

-- A relation among the lifted columns is divisible by the additive order of d.
-- Dividing by this order contradicts minimality of a nonzero coefficient.
theorem const_diagonal_lower {I : Type} [Fintype I] {m w : Nat} [NeZero m]
    {d : ZMod m} (hd : d ≠ 0) (A B : I → Fin w → ZMod m)
    : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (∀ i l, ∑ j, A i j * B l j = if i = l then d else 0) → Fintype.card I ≤ w := by
  classical
  intro hAB
  let C : I → (Fin w → ℤ) := fun i j => (B i j).val
  have hcast (i : I) (j : Fin w) : (C i j : ZMod m) = B i j := by
    simp [C, ZMod.natCast_zmod_val]
  have hdiv (c : I → ℤ) (hc : ∑ i, c i • C i = 0) (i : I) :
      (addOrderOf d : ℤ) ∣ c i := by
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    rw [zsmul_eq_mul]
    have hB (j : Fin w) : ∑ l, (c l : ZMod m) * B l j = 0 := by
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simpa only [Int.cast_sum, Int.cast_mul, hcast, Int.cast_zero] using
        congrArg (fun z : ℤ => (z : ZMod m)) h
    calc
      (c i : ZMod m) * d = ∑ l, (c l : ZMod m) * (if i = l then d else 0) := by
        simp [mul_ite]
      _ = ∑ l, ∑ j, A i j * ((c l : ZMod m) * B l j) := by
        simp_rw [← hAB, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, hB]
  have hord : 1 < addOrderOf d := by
    have hne : addOrderOf d ≠ 1 := by simpa using hd
    have hpos : 0 < addOrderOf d := addOrderOf_pos d
    omega
  have hlin : LinearIndependent ℤ C := by
    by_contra h
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
    let P := fun n : Nat => ∃ z : I → ℤ, (∑ l, z l • C l = 0) ∧ z i ≠ 0 ∧ (z i).natAbs = n
    have hex : ∃ n, P n := ⟨(c i).natAbs, c, hc, hi, rfl⟩
    obtain ⟨z, hz, hzi, hn⟩ := Nat.find_spec hex
    choose y hy using hdiv z hz
    have hyk : ∑ l, y l • C l = 0 := by
      ext j
      have he := congrFun hz j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
      simp_rw [hy, mul_assoc, ← Finset.mul_sum] at he
      exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (show addOrderOf d ≠ 0 by omega))
    have hyi : y i ≠ 0 := by
      intro e
      exact hzi (by rw [hy, e, mul_zero])
    have hlt : (y i).natAbs < (z i).natAbs := by
      rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
      simpa using Nat.mul_lt_mul_of_pos_right hord (Int.natAbs_pos.mpr hyi)
    exact (Nat.not_lt_of_ge (Nat.find_min' hex (show P (y i).natAbs from ⟨y, hyk, hyi, rfl⟩)))
      (hlt.trans_eq hn)
  simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank

noncomputable def liveRels {V : Type} [Fintype V] (m : Nat) (s t : V) : Finset (Setoid V) := by
  classical
  exact Finset.univ.filter fun R => ¬ R s t ∧ ¬ m ∣ (blockCount R).factorial

theorem weight_ne_zero {V : Type} [Fintype V] (m : Nat) (s t : V) (R : Setoid V) :
    weight m s t R ≠ 0 ↔ R ∈ liveRels m s t := by
  classical
  rw [weight_formula]
  by_cases h : R s t
  · simp [liveRels, h]
  · have hu : IsUnit ((-1 : ZMod m) ^ blockCount R) := (isUnit_one.neg).pow _
    rw [if_neg h, ne_eq, ← mul_zero ((-1 : ZMod m) ^ blockCount R), hu.mul_right_inj,
      ZMod.natCast_eq_zero_iff]
    simp [liveRels, h]

theorem kernel_lower {V : Type} [Fintype V] (m : Nat) [NeZero m] (s t : V) (w : Nat)
    (A B : Setoid V → Fin w → ZMod m)
    (hAB : ∀ P Q, ∑ j, A P j * B Q j = kernel m s t P Q) :
    (liveRels m s t).card ≤ w := by
  classical
  let S := liveRels m s t
  change S.card ≤ w
  by_cases hS : S.Nonempty
  · let Z := zetaMatrix (Setoid V) (ZMod m)
    obtain ⟨L, hL⟩ := zeta_left_inverse (Setoid V) (ZMod m)
    change L * Z = 1 at hL
    have hR : Z.transpose * L.transpose = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hL
    let a : Matrix (Setoid V) (Fin w) (ZMod m) := A
    let b : Matrix (Fin w) (Setoid V) (ZMod m) := fun j Q => B Q j
    let D : Matrix (Setoid V) (Setoid V) (ZMod m) := Matrix.diagonal (weight m s t)
    have hab : a * b = Z * D * Z.transpose := by
      rw [← kernel_factor]
      ext P Q
      exact hAB P Q
    have hD : (L * a) * (b * L.transpose) = D := calc
      _ = L * (a * b) * L.transpose := by simp only [Matrix.mul_assoc]
      _ = (L * Z) * D * (Z.transpose * L.transpose) := by rw [hab]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨R, hRmem, hmax⟩ := S.exists_max_image blockCount hS
    have liveSpec (Q : S) : ¬ Q.val s t ∧ ¬ m ∣ (blockCount Q.val).factorial :=
      (Finset.mem_filter.mp Q.property).2
    let d : ZMod m := ((blockCount R).factorial : ZMod m)
    have hd : d ≠ 0 := fun e => (liveSpec ⟨R, hRmem⟩).2 ((ZMod.natCast_eq_zero_iff _ _).1 e)
    have hm (Q : S) : ∃ c : ZMod m, d = c * weight m s t Q.val := by
      obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (hmax Q.val Q.property)
      let sg := (-1 : ZMod m) ^ blockCount Q.val
      have hsg : sg * sg = 1 := by dsimp [sg]; rw [← mul_pow]; simp
      refine ⟨sg * (q : ZMod m), ?_⟩
      rw [weight_formula, if_neg (liveSpec Q).1]
      change d = (sg * (q : ZMod m)) * (sg * ((blockCount Q.val).factorial : ZMod m))
      rw [mul_mul_mul_comm, hsg, one_mul, mul_comm, ← Nat.cast_mul, ← hq]
    choose c hc using hm
    let a' : S → Fin w → ZMod m := fun P j => c P * (L * a) P.val j
    let b' : S → Fin w → ZMod m := fun Q j => (b * L.transpose) j Q.val
    have hab' (P Q : S) : ∑ j, a' P j * b' Q j = if P = Q then d else 0 := by
      change (∑ j, (c P * (L * a) P.val j) * (b * L.transpose) j Q.val) = _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      change c P * ((L * a) * (b * L.transpose)) P.val Q.val = _
      rw [hD]
      by_cases hPQ : P = Q
      · subst Q
        simpa [D] using (hc P).symm
      · have hv : P.val ≠ Q.val := fun h => hPQ (Subtype.ext h)
        simp [D, Matrix.diagonal_apply_ne _ hv, hPQ]
    rw [← Fintype.card_coe S]
    apply const_diagonal_lower hd a' b'
    intro P Q
    by_cases hPQ : P = Q <;> simpa [hPQ] using hab' P Q
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem kernel_upper {V : Type} [Fintype V] (m : Nat) (s t : V) (w : Nat)
    (hw : (liveRels m s t).card ≤ w) :
    ∃ A B : Setoid V → Fin w → ZMod m,
      ∀ P Q, ∑ j, A P j * B Q j = kernel m s t P Q := by
  classical
  let S := liveRels m s t
  let e : S ↪ Fin w := (S.equivFin).toEmbedding.trans (Fin.castLEEmb hw)
  let Z := zetaMatrix (Setoid V) (ZMod m)
  let A (P : Setoid V) (j : Fin w) :=
    if h : ∃ R : S, e R = j then Z P h.choose.val * weight m s t h.choose.val else 0
  let B (Q : Setoid V) (j : Fin w) :=
    if h : ∃ R : S, e R = j then Z Q h.choose.val else 0
  refine ⟨A, B, fun P Q => ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset S).map e))]
  · rw [Finset.sum_map, kernel_factor, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    change (∑ R : S, A P (e R) * B Q (e R)) = ∑ R, (Z P R * weight m s t R) * Z Q R
    have he (R : S) : ∃ T : S, e T = e R := ⟨R, rfl⟩
    have hc (R : S) : (he R).choose = R := e.injective (he R).choose_spec
    simp only [A, B, dif_pos (he _), hc]
    calc
      _ = ∑ R ∈ S, (Z P R * weight m s t R) * Z Q R :=
        (Finset.sum_subtype S (fun _ => Iff.rfl) (fun R => (Z P R * weight m s t R) * Z Q R)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro R _ hR
        have hzero : weight m s t R = 0 := by
          by_contra hne
          exact hR ((weight_ne_zero m s t R).1 hne)
        simp [hzero]
  · intro j _ hj
    have hh : ¬ ∃ R : S, e R = j := by simpa [Finset.mem_map] using hj
    dsimp only [A]
    rw [dif_neg hh, zero_mul]

noncomputable def rawRels (V : Type) [Fintype V] : Finset (Finset (V × V)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun R => Equivalence (fun i j : V => (i,j) ∈ R)

noncomputable def decode {V : Type} [Fintype V] (P : ↥(rawRels V)) : Setoid V := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact ⟨fun a b => (a,b) ∈ P.val, (Finset.mem_filter.mp P.property).2⟩

noncomputable def rawEquiv (V : Type) [Fintype V] : ↥(rawRels V) ≃ Setoid V where
  toFun := decode
  invFun R := ⟨relCode R, by
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨fun a => (mem_relCode R a a).2 (R.refl a),
      fun h => (mem_relCode R _ _).2 (R.symm ((mem_relCode R _ _).1 h)),
      fun h g => (mem_relCode R _ _).2 (R.trans ((mem_relCode R _ _).1 h) ((mem_relCode R _ _).1 g))⟩⟩
  left_inv P := by
    apply Subtype.ext
    ext ⟨a,b⟩
    exact mem_relCode (decode P) a b
  right_inv R := by
    ext a b
    exact mem_relCode R a b

theorem rawBlockCard {V : Type} [Fintype V] (R : Setoid V) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Quotient R) = ((Finset.univ : Finset V).image (fun i =>
      (Finset.univ : Finset V).filter (fun j => (i,j) ∈ relCode R))).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let f (a : V) := (Finset.univ : Finset V).filter (fun b => (a,b) ∈ relCode R)
  let C := (Finset.univ : Finset V).image f
  change Fintype.card (Quotient R) = C.card
  have hmem (a b : V) : b ∈ f a ↔ R a b := by simp [f, mem_relCode]
  have hf (a b : V) : f a = f b ↔ R a b := by
    refine ⟨fun h => (hmem a b).1 (by rw [h]; exact (hmem b b).2 (R.refl b)), ?_⟩
    intro h
    ext x
    rw [hmem, hmem]
    exact ⟨R.trans (R.symm h), R.trans h⟩
  let g : Quotient R → C := Quotient.lift
    (fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
    (fun a b h => Subtype.ext ((hf a b).2 h))
  have hgi : Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b => exact fun e => Quotient.sound ((hf a b).1 (congrArg Subtype.val e))
  have hgs : Surjective g := by
    intro z
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp z.property
    exact ⟨point R a, Subtype.ext ha⟩
  rw [Fintype.card_congr (Equiv.ofBijective g ⟨hgi, hgs⟩), Fintype.card_coe]

end PEqualNP.Outside.L_lib_3191

theorem PEqualNP.Outside.L_lib_3191 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m : Nat), 2 ≤ m →
  let V := Fin (k+2)
  let s : V := 0
  let t : V := 1
  let rels := (Finset.univ : Finset (Finset (V × V))).filter (fun R =>
    Equivalence (fun i j : V => (i,j) ∈ R))
  let split := rels.filter (fun R => (s,t) ∉ R)
  let blocks := fun (R : Finset (V × V)) =>
    ((Finset.univ : Finset V).image (fun i => (Finset.univ : Finset V).filter
      (fun j => (i,j) ∈ R))).card
  let live := split.filter (fun R => ¬ m ∣ (blocks R - 2).factorial)
  ∀ w : Nat,
    (∃ (A B : {R // R ∈ rels} → Fin w → ZMod m), ∀ P Q,
      (∑ j : Fin w, A P j * B Q j) =
        (if Relation.EqvGen (fun i j : V => (i,j) ∈ P.val ∨ (i,j) ∈ Q.val) s t
          then 0 else 1)) ↔ live.card ≤ w := by
  classical
  intro k m hm V s t rels split blocks live w
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  letI : NeZero m := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hm)⟩
  let E : ↥rels ≃ Setoid V := PEqualNP.Outside.L_lib_3191.rawEquiv V
  have hrel (P : ↥rels) (a b : V) : E P a b ↔ (a,b) ∈ P.val := Iff.rfl
  have hcode (P : ↥rels) : PEqualNP.Outside.L_lib_3191.relCode (E P) = P.val :=
    congrArg Subtype.val (E.symm_apply_apply P)
  have hb (P : ↥rels) : PEqualNP.Outside.L_lib_3191.blockCount (E P) = blocks P.val - 2 := by
    unfold PEqualNP.Outside.L_lib_3191.blockCount
    have h := PEqualNP.Outside.L_lib_3191.rawBlockCard (E P)
    rw [hcode P] at h
    exact congrArg (fun n : Nat => n - 2) h
  let S := PEqualNP.Outside.L_lib_3191.liveRels m s t
  have hl (P : ↥rels) : E P ∈ S ↔ P.val ∈ live := by
    simp only [S, PEqualNP.Outside.L_lib_3191.liveRels, live, split, Finset.mem_filter,
      Finset.mem_univ, true_and, hrel, hb]
    exact ⟨fun h => ⟨⟨P.property, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  let ec : Setoid V ↪ Finset (V × V) :=
    ⟨PEqualNP.Outside.L_lib_3191.relCode, PEqualNP.Outside.L_lib_3191.relCode_injective⟩
  have hmap : S.map ec = live := by
    ext R
    constructor
    · intro h
      obtain ⟨T, ht, rfl⟩ := Finset.mem_map.mp h
      exact (hl (E.symm T)).1 (by simpa using ht)
    · intro h
      have hr : R ∈ rels := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      exact Finset.mem_map.mpr ⟨E ⟨R, hr⟩, (hl ⟨R, hr⟩).2 h, hcode ⟨R, hr⟩⟩
  have hcard : S.card = live.card := by rw [← hmap, Finset.card_map]
  have hk (P Q : ↥rels) : PEqualNP.Outside.L_lib_3191.kernel m s t (E P) (E Q) =
      if Relation.EqvGen (fun i j : V => (i,j) ∈ P.val ∨ (i,j) ∈ Q.val) s t then 0 else 1 := by
    have he : (E P ⊔ E Q) s t ↔
        Relation.EqvGen (fun i j : V => (i,j) ∈ P.val ∨ (i,j) ∈ Q.val) s t := by
      rw [Setoid.sup_eq_eqvGen]
      rfl
    unfold PEqualNP.Outside.L_lib_3191.kernel
    split_ifs with h₁ h₂ <;> simp_all
  constructor
  · rintro ⟨A, B, h⟩
    rw [← hcard]
    apply PEqualNP.Outside.L_lib_3191.kernel_lower m s t w (A ∘ E.symm) (B ∘ E.symm)
    intro P Q
    simpa using (h (E.symm P) (E.symm Q)).trans (hk (E.symm P) (E.symm Q)).symm
  · intro h
    rw [← hcard] at h
    obtain ⟨A, B, hAB⟩ := PEqualNP.Outside.L_lib_3191.kernel_upper m s t w h
    exact ⟨A ∘ E, B ∘ E, fun P Q => (hAB (E P) (E Q)).trans (hk P Q)⟩
