import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1800

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> decide

private lemma zmod2_natCast_eq_zero_iff (k : Nat) : (k : ZMod 2) = 0 ↔ k % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma zmod2_natCast_eq_one_iff (k : Nat) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  have h0 := zmod2_natCast_eq_zero_iff k
  rcases zmod2_cases (k : ZMod 2) with h | h
  · rw [h] at h0 ⊢
    constructor
    · intro h1; exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) h1)
    · intro h1; have : k % 2 = 0 := h0.mp rfl; omega
  · rw [h] at h0 ⊢
    constructor
    · intro _; have : k % 2 ≠ 0 := fun hz => (by decide : (1 : ZMod 2) ≠ 0) (h0.mpr hz); omega
    · intro _; rfl

private lemma zmod2_natCast_eq_iff (a b : Nat) : (a : ZMod 2) = (b : ZMod 2) ↔ a % 2 = b % 2 := by
  have ha0 := zmod2_natCast_eq_zero_iff a
  have hb0 := zmod2_natCast_eq_zero_iff b
  rcases zmod2_cases (a : ZMod 2) with ha | ha <;> rcases zmod2_cases (b : ZMod 2) with hb | hb
  · rw [ha, hb]
    have h1 := ha0.mp ha
    have h2 := hb0.mp hb
    simp [h1, h2]
  · rw [ha, hb]
    have h1 := ha0.mp ha
    have h2 : b % 2 = 1 := (zmod2_natCast_eq_one_iff b).mp hb
    constructor
    · intro h; exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) h)
    · intro h; omega
  · rw [ha, hb]
    have h1 : a % 2 = 1 := (zmod2_natCast_eq_one_iff a).mp ha
    have h2 := hb0.mp hb
    constructor
    · intro h; exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) h)
    · intro h; omega
  · rw [ha, hb]
    have h1 : a % 2 = 1 := (zmod2_natCast_eq_one_iff a).mp ha
    have h2 : b % 2 = 1 := (zmod2_natCast_eq_one_iff b).mp hb
    simp [h1, h2]

private lemma add_one_le_two_pow (s : Nat) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private def vecOf {m : Nat} (A : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun x => if x ∈ A then 1 else 0

private def suppOf {m : Nat} (v : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun x => v x = 1)

private lemma vecOf_suppOf {m : Nat} (v : Fin m → ZMod 2) : vecOf (suppOf v) = v := by
  ext x
  simp only [vecOf, suppOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (v x) with h | h
  · simp [h]
  · simp [h]

private lemma suppOf_vecOf {m : Nat} (A : Finset (Fin m)) : suppOf (vecOf A) = A := by
  ext x
  simp only [suppOf, vecOf, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ A <;> simp [hx]

private lemma vecOf_injective {m : Nat} : Function.Injective (@vecOf m) := by
  intro A B h
  rw [← suppOf_vecOf A, ← suppOf_vecOf B, h]

private lemma vecOf_empty {m : Nat} : vecOf (∅ : Finset (Fin m)) = 0 := by
  ext x; simp [vecOf]

private lemma vecOf_singleton {m : Nat} (x : Fin m) :
    vecOf ({x} : Finset (Fin m)) = Pi.single x (1 : ZMod 2) := by
  ext y
  by_cases h : y = x
  · subst h; simp [vecOf]
  · simp [vecOf, h, Pi.single_eq_of_ne h]

private lemma vecOf_pair {m : Nat} {x y : Fin m} (hxy : x ≠ y) :
    vecOf ({x, y} : Finset (Fin m)) = Pi.single x (1 : ZMod 2) + Pi.single y (1 : ZMod 2) := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [vecOf, Pi.single_eq_of_ne hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [vecOf, Pi.single_eq_of_ne hxy.symm]
    · simp [vecOf, hzx, hzy, Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne hzy]

private def dot2 {m : Nat} (u v : Fin m → ZMod 2) : ZMod 2 :=
  ∑ x : Fin m, u x * v x

private lemma dot2_comm {m : Nat} (u v : Fin m → ZMod 2) : dot2 u v = dot2 v u := by
  simp only [dot2, mul_comm]

private lemma dot2_vecOf {m : Nat} (A B : Finset (Fin m)) :
    dot2 (vecOf A) (vecOf B) = ((A ∩ B).card : ZMod 2) := by
  simp only [dot2, vecOf]
  have h1 : ∀ x : Fin m, (if x ∈ A then (1 : ZMod 2) else 0) * (if x ∈ B then 1 else 0) =
      if x ∈ A ∩ B then 1 else 0 := by
    intro x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  simp_rw [h1]
  rw [Finset.sum_boole]
  have hf : Finset.univ.filter (fun x : Fin m => x ∈ A ∩ B) = A ∩ B := by
    ext x; simp
  rw [hf]

private lemma dot2_add_right {m : Nat} (u v₁ v₂ : Fin m → ZMod 2) :
    dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot2_smul_right {m : Nat} (c : ZMod 2) (u v : Fin m → ZMod 2) :
    dot2 u (c • v) = c * dot2 u v := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

private def dotLin {m : Nat} (u : Fin m → ZMod 2) : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := fun v => dot2 u v
  map_add' := fun v₁ v₂ => dot2_add_right u v₁ v₂
  map_smul' := fun c v => dot2_smul_right c u v

private def toDual2 (m : Nat) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2) where
  toFun := fun u => dotLin u
  map_add' := fun u₁ u₂ => by
    apply LinearMap.ext; intro v
    simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun c u => by
    apply LinearMap.ext; intro v
    simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, dot2,
      Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)

private lemma toDual2_injective (m : Nat) : Function.Injective (toDual2 m) := by
  intro u₁ u₂ h
  ext x
  have hx := LinearMap.congr_fun h (Pi.single x (1 : ZMod 2))
  simp only [toDual2, dotLin, LinearMap.coe_mk, AddHom.coe_mk, dot2] at hx
  have hsum : ∀ u : Fin m → ZMod 2, ∑ y : Fin m, u y * (Pi.single x (1 : ZMod 2) : Fin m → ZMod 2) y = u x := by
    intro u
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
  rw [hsum u₁, hsum u₂] at hx
  exact hx

private def ortho2 {m : Nat} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  { carrier := {v | ∀ u ∈ S, dot2 u v = 0}
  , add_mem' := fun {v₁ v₂} h₁ h₂ u hu => by
      rw [dot2_add_right, h₁ u hu, h₂ u hu, add_zero]
  , zero_mem' := fun u _ => by simp [dot2]
  , smul_mem' := fun c {v} hv u hu => by
      rw [dot2_smul_right, hv u hu, mul_zero] }

private lemma toDual2_surjective [Fact (Nat.Prime 2)] (m : Nat) :
    Function.Surjective (toDual2 m) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (toDual2 m)
  have hker : LinearMap.ker (toDual2 m) = ⊥ := LinearMap.ker_eq_bot.mpr (toDual2_injective m)
  rw [hker, finrank_bot, add_zero] at hrk
  have hdual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (Fin m → ZMod 2)) =
      Module.finrank (ZMod 2) (Fin m → ZMod 2) := Subspace.dual_finrank_eq
  have htop : LinearMap.range (toDual2 m) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrk.trans hdual.symm)
  intro φ
  have hmem : φ ∈ LinearMap.range (toDual2 m) := htop ▸ Submodule.mem_top
  exact hmem

private lemma finrank_ortho2_add [Fact (Nat.Prime 2)] {m : Nat}
    (S : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (ortho2 S) + Module.finrank (ZMod 2) S = m := by
  let ev : (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    { toFun := fun v => (dotLin v).comp S.subtype
      map_add' := fun v₁ v₂ => by
        ext ⟨u, _⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply, dotLin,
          LinearMap.coe_mk, AddHom.coe_mk, dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext ⟨u, _⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smul_apply, smul_eq_mul,
          dotLin, LinearMap.coe_mk, AddHom.coe_mk, dot2, Pi.smul_apply, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring) }
  have hker : LinearMap.ker ev = ortho2 S := by
    ext v
    simp only [LinearMap.mem_ker, ortho2, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq, ev, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hv u hu
      have h1 := LinearMap.congr_fun hv ⟨u, hu⟩
      change dot2 v u = 0 at h1
      rw [dot2_comm]
      exact h1
    · intro hv
      apply LinearMap.ext; intro ⟨u, hu⟩
      change dot2 v u = 0
      rw [dot2_comm]
      exact hv u hu
  have hsurj : Function.Surjective ev := by
    intro φ
    rcases LinearMap.exists_extend φ with ⟨g, hg⟩
    rcases toDual2_surjective m g with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [← hg, ← hv]
    rfl
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_pi, Fintype.card_fin] at hrk
  omega

private lemma ortho2_ortho2 [Fact (Nat.Prime 2)] {m : Nat}
    (S : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    ortho2 (ortho2 S) = S := by
  have hle : S ≤ ortho2 (ortho2 S) := by
    intro u hu v hv
    rw [dot2_comm]
    exact hv u hu
  have h1 := finrank_ortho2_add S
  have h2 := finrank_ortho2_add (ortho2 S)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private def linComb {ι : Type*} [DecidableEq ι] {m : Nat} (I : Finset ι) (f : ι → (Fin m → ZMod 2)) :
    (I → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun := fun c => ∑ x : I, c x • f x.1
  map_add' := fun c₁ c₂ => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun r c => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma range_linComb {ι : Type*} [DecidableEq ι] {m : Nat}
    (I : Finset ι) (f : ι → (Fin m → ZMod 2)) :
    LinearMap.range (linComb I f) = Submodule.span (ZMod 2) (f '' (I : Set ι)) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine Submodule.sum_mem _ (fun x _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨Pi.single ⟨a, ha⟩ (1 : ZMod 2), ?_⟩
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private def Indep2 {ι : Type*} [DecidableEq ι] {m : Nat} (f : ι → (Fin m → ZMod 2)) (I : Finset ι) : Prop :=
  Function.Injective (linComb I f)

private lemma finrank_span_le_card [Fact (Nat.Prime 2)] {ι : Type*} [DecidableEq ι] {m : Nat}
    (I : Finset ι) (f : ι → (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (f '' (I : Set ι))) ≤ I.card := by
  rw [← range_linComb]
  have hrk := LinearMap.finrank_range_add_finrank_ker (linComb I f)
  rw [Module.finrank_pi, Fintype.card_coe] at hrk
  omega

private lemma finrank_span_eq_card [Fact (Nat.Prime 2)] {ι : Type*} [DecidableEq ι] {m : Nat}
    {I : Finset ι} {f : ι → (Fin m → ZMod 2)} (hI : Indep2 f I) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (f '' (I : Set ι))) = I.card := by
  rw [← range_linComb]
  have hrk := LinearMap.finrank_range_add_finrank_ker (linComb I f)
  have hker : LinearMap.ker (linComb I f) = ⊥ := LinearMap.ker_eq_bot.mpr hI
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_coe] at hrk
  exact hrk

private lemma indep2_empty {ι : Type*} [DecidableEq ι] {m : Nat} (f : ι → (Fin m → ZMod 2)) :
    Indep2 f ∅ := by
  intro c₁ c₂ _
  ext ⟨x, hx⟩
  exact False.elim (Finset.notMem_empty x hx)

private lemma indep2_ne_zero {ι : Type*} [DecidableEq ι] {m : Nat}
    {f : ι → (Fin m → ZMod 2)} {I : Finset ι} (hI : Indep2 f I) {a : ι} (ha : a ∈ I) :
    f a ≠ 0 := by
  intro h0
  have h1 : linComb I f (Pi.single ⟨a, ha⟩ (1 : ZMod 2)) = linComb I f 0 := by
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp [h0]
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have h2 := congrFun (hI h1) ⟨a, ha⟩
  simp at h2

private lemma indep2_injOn {ι : Type*} [DecidableEq ι] {m : Nat}
    {f : ι → (Fin m → ZMod 2)} {I : Finset ι} (hI : Indep2 f I) :
    Set.InjOn f (I : Set ι) := by
  intro a ha b hb hab
  by_contra hne
  let c : I → ZMod 2 := Pi.single ⟨a, ha⟩ (1 : ZMod 2) + Pi.single ⟨b, hb⟩ (1 : ZMod 2)
  have hc0 : linComb I f c = linComb I f 0 := by
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      c, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have hsum : ∀ (x : I), ∑ y : I, (Pi.single x (1 : ZMod 2) : I → ZMod 2) y • f y.1 = f x.1 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne hy]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum ⟨a, ha⟩, hsum ⟨b, hb⟩, hab]
    ext k
    exact zmod2_add_self (f b k)
  have h2 := congrFun (hI hc0) ⟨a, ha⟩
  have hne' : (⟨a, ha⟩ : I) ≠ ⟨b, hb⟩ := fun h => hne (congrArg Subtype.val h)
  simp [c, Pi.single_eq_of_ne hne'] at h2

private lemma indep2_insert {ι : Type*} [DecidableEq ι] {m : Nat}
    {f : ι → (Fin m → ZMod 2)} {I : Finset ι} (hI : Indep2 f I)
    {a : ι} (ha : a ∉ I) (hnot : f a ∉ Submodule.span (ZMod 2) (f '' (I : Set ι))) :
    Indep2 f (insert a I) := by
  rw [Indep2, ← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk] at hc
  have hsplit : ∑ x : {z // z ∈ insert a I}, c x • f x.1 =
      c ⟨a, Finset.mem_insert_self a I⟩ • f a +
      ∑ x : {z // z ∈ I}, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
    have h1 : ∑ x : {z // z ∈ insert a I}, c x • f x.1 =
        ∑ x ∈ (insert a I).attach, c x • f x.1 := rfl
    rw [h1]
    have h2 : ∑ x ∈ (insert a I).attach, c x • f x.1 =
        c ⟨a, Finset.mem_insert_self a I⟩ • f a +
        ∑ x ∈ ((insert a I).attach.erase ⟨a, Finset.mem_insert_self a I⟩), c x • f x.1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_attach _ _)).symm
    rw [h2]
    congr 1
    refine Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
      (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩ : {z // z ∈ I})) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (by simpa using congrArg Subtype.val heq)
    · intro y _
      have hne : y.1 ≠ a := fun h => ha (h ▸ y.2)
      refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_attach _ _⟩, rfl⟩
    · intro _ _; rfl
  rw [hsplit] at hc
  have hca : c ⟨a, Finset.mem_insert_self a I⟩ = 0 := by
    rcases zmod2_cases (c ⟨a, Finset.mem_insert_self a I⟩) with h0 | h1
    · exact h0
    · exfalso
      rw [h1, one_smul] at hc
      have hfa : f a = ∑ x : I, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
        ext k
        have hk := congrFun hc k
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        have hadd := congrArg (fun z => z + (∑ x : I, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1) k) hk
        rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
        exact hadd
      apply hnot
      rw [hfa]
      refine Submodule.sum_mem _ (fun x _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
  rw [hca, zero_smul, zero_add] at hc
  let c' : I → ZMod 2 := fun x => c ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  have hc'0 : linComb I f c' = linComb I f 0 := by
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    exact hc
  have hc'eq : c' = 0 := hI hc'0
  ext ⟨x, hx⟩
  rcases Finset.mem_insert.mp hx with rfl | hxI
  · exact hca
  · exact congrFun hc'eq ⟨x, hxI⟩

private lemma extend_indep2 {ι : Type*} [DecidableEq ι] {m : Nat}
    (f : ι → (Fin m → ZMod 2)) (G : Finset ι) :
    ∀ (k : Nat) (I : Finset ι), I ⊆ G → (G \ I).card = k → Indep2 f I →
      ∃ J : Finset ι, I ⊆ J ∧ J ⊆ G ∧ Indep2 f J ∧
        Submodule.span (ZMod 2) (f '' (J : Set ι)) = Submodule.span (ZMod 2) (f '' (G : Set ι)) := by
  intro k
  induction k with
  | zero =>
    intro I hIG hcard hI
    have hIGeq : I = G := by
      have hem : G \ I = ∅ := Finset.card_eq_zero.mp hcard
      exact Finset.Subset.antisymm hIG (Finset.sdiff_eq_empty_iff_subset.mp hem)
    exact ⟨I, Finset.Subset.refl I, hIG, hI, by rw [hIGeq]⟩
  | succ k ih =>
    intro I hIG hcard hI
    by_cases hall : ∀ a ∈ G, f a ∈ Submodule.span (ZMod 2) (f '' (I : Set ι))
    · refine ⟨I, Finset.Subset.refl I, hIG, hI, ?_⟩
      apply le_antisymm
      · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hIG))
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact hall a ha
    · push Not at hall
      rcases hall with ⟨a, haG, hnot⟩
      have haNotI : a ∉ I := fun haI => hnot (Submodule.subset_span ⟨a, haI, rfl⟩)
      have hI'sub : insert a I ⊆ G := Finset.insert_subset haG hIG
      have hdiff : G \ insert a I = (G \ I).erase a := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      have haDiff : a ∈ G \ I := Finset.mem_sdiff.mpr ⟨haG, haNotI⟩
      have hcard' : (G \ insert a I).card = k := by
        rw [hdiff, Finset.card_erase_of_mem haDiff, hcard]; simp
      rcases ih (insert a I) hI'sub hcard' (indep2_insert hI haNotI hnot) with ⟨J, hIJ, hJG, hJind, hJspan⟩
      exact ⟨J, (Finset.subset_insert a I).trans hIJ, hJG, hJind, hJspan⟩

private def shiftOp {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := fun m x => m x + m (σ x)
  map_add' := fun m₁ m₂ => by
    ext x; simp only [Pi.add_apply]; ring
  map_smul' := fun c m => by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def onesVec (n : Nat) : Fin n → ZMod 2 := fun _ => 1

private lemma ker_shiftOp {n : Nat} {σ : Equiv.Perm (Fin n)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    LinearMap.ker (shiftOp σ) = Submodule.span (ZMod 2) {onesVec n} := by
  ext m
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hm
    by_cases hn : Nonempty (Fin n)
    · rcases hn with ⟨x₀⟩
      refine ⟨m x₀, ?_⟩
      ext y
      rcases htrans x₀ y with ⟨j, rfl⟩
      have hstep : ∀ k : Nat, m ((σ^[k]) x₀) = m x₀ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have h0 := congrFun hm ((σ^[k]) x₀)
          simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
          have h1 := congrArg (fun z => z + m (σ ((σ^[k]) x₀))) h0
          rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
          rw [← h1, ih]
      simp [onesVec, hstep j]
    · refine ⟨0, ?_⟩
      ext x
      exact False.elim (hn ⟨x⟩)
  · rintro ⟨c, rfl⟩
    ext x
    simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, onesVec,
      mul_one, Pi.zero_apply]
    exact zmod2_add_self c

private lemma finrank_ker_shiftOp [Fact (Nat.Prime 2)] {n : Nat} {σ : Equiv.Perm (Fin n)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n) :
    Module.finrank (ZMod 2) (LinearMap.ker (shiftOp σ)) = 1 := by
  rw [ker_shiftOp htrans]
  have hne : onesVec n ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [onesVec] at this
  exact finrank_span_singleton hne

private lemma sum_shiftOp {n : Nat} (σ : Equiv.Perm (Fin n)) (m : Fin n → ZMod 2) :
    dot2 (onesVec n) (shiftOp σ m) = 0 := by
  simp only [dot2, onesVec, one_mul, shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
  have hperm : ∑ x : Fin n, m (σ x) = ∑ x : Fin n, m x :=
    Equiv.sum_comp σ m
  rw [hperm]
  exact zmod2_add_self _

private lemma range_shiftOp [Fact (Nat.Prime 2)] {n : Nat} {σ : Equiv.Perm (Fin n)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n) :
    LinearMap.range (shiftOp σ) = ortho2 (Submodule.span (ZMod 2) {onesVec n}) := by
  have hle : LinearMap.range (shiftOp σ) ≤ ortho2 (Submodule.span (ZMod 2) {onesVec n}) := by
    rintro _ ⟨m, rfl⟩ u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have h1 : dot2 (c • onesVec n) (shiftOp σ m) = c * dot2 (onesVec n) (shiftOp σ m) := by
      rw [dot2_comm, dot2_smul_right, dot2_comm]
    rw [h1, sum_shiftOp, mul_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker (shiftOp σ)
  rw [finrank_ker_shiftOp htrans hn, Module.finrank_pi, Fintype.card_fin] at hrk
  have ho := finrank_ortho2_add (Submodule.span (ZMod 2) {onesVec n})
  have hne : onesVec n ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hn⟩; simp [onesVec] at this
  rw [finrank_span_singleton hne] at ho
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private def phiOp {n s : Nat} (F : Fin n → Finset (Fin s)) :
    ((Fin s → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := fun p x => dot2 (vecOf (F x)) p.1 + p.2
  map_add' := fun p₁ p₂ => by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have h1 : dot2 (vecOf (F x)) (p₁.1 + p₂.1) = dot2 (vecOf (F x)) p₁.1 + dot2 (vecOf (F x)) p₂.1 :=
      (dotLin _).map_add p₁.1 p₂.1
    rw [h1]; ring
  map_smul' := fun c p => by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : dot2 (vecOf (F x)) (c • p.1) = c * dot2 (vecOf (F x)) p.1 :=
      (dotLin _).map_smul c p.1
    rw [h1]; ring

private lemma phiOp_injective {n s : Nat} {F : Fin n → Finset (Fin s)} (hF : Function.Surjective F) :
    Function.Injective (phiOp F) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨a, b⟩ hab
  rw [LinearMap.mem_ker] at hab
  rcases hF ∅ with ⟨x₀, hx₀⟩
  have hb : b = 0 := by
    have h0 := congrFun hab x₀
    simp only [phiOp, LinearMap.coe_mk, AddHom.coe_mk, hx₀, vecOf_empty, dot2, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add] at h0
    exact h0
  have ha : a = 0 := by
    ext i
    rcases hF {i} with ⟨xi, hxi⟩
    have hi := congrFun hab xi
    simp only [phiOp, LinearMap.coe_mk, AddHom.coe_mk, hxi, vecOf_singleton, hb, add_zero,
      Pi.zero_apply, dot2] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  exact Prod.ext ha hb

private lemma finrank_range_phiOp [Fact (Nat.Prime 2)] {n s : Nat}
    {F : Fin n → Finset (Fin s)} (hF : Function.Surjective F) :
    Module.finrank (ZMod 2) (LinearMap.range (phiOp F)) = s + 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (phiOp F)
  have hker : LinearMap.ker (phiOp F) = ⊥ := LinearMap.ker_eq_bot.mpr (phiOp_injective hF)
  rw [hker, finrank_bot, add_zero, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self] at hrk
  exact hrk

private lemma s_add_one_le_n {n s : Nat} {F : Fin n → Finset (Fin s)} (hF : Function.Surjective F) :
    s + 1 ≤ n := by
  have h1 : Fintype.card (Finset (Fin s)) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_surjective F hF
  rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 := add_one_le_two_pow s
  omega

private lemma ones_mem_range_phiOp {n s : Nat} (F : Fin n → Finset (Fin s)) :
    onesVec n ∈ LinearMap.range (phiOp F) := by
  refine ⟨(0, 1), ?_⟩
  ext x
  simp [phiOp, dot2, onesVec]

private lemma mem_range_phiOp_iff {n s : Nat} (F : Fin n → Finset (Fin s)) (U : Finset (Fin n)) :
    vecOf U ∈ LinearMap.range (phiOp F) ↔
      ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1 := by
  constructor
  · rintro ⟨⟨av, bv⟩, h⟩
    refine ⟨suppOf av, ⟨bv.val, bv.val_lt⟩, fun x => ?_⟩
    have hx := congrFun h x
    simp only [phiOp, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rw [← vecOf_suppOf av, dot2_vecOf] at hx
    have hbv : (bv.val : ZMod 2) = bv := ZMod.natCast_zmod_val bv
    have hsum : (((F x ∩ suppOf av).card + bv.val : Nat) : ZMod 2) = vecOf U x := by
      rw [Nat.cast_add, hbv, hx]
    rw [← zmod2_natCast_eq_one_iff, hsum]
    by_cases hxu : x ∈ U <;> simp [vecOf, hxu]
  · rintro ⟨a, b, hU⟩
    refine ⟨(vecOf a, (b.val : ZMod 2)), ?_⟩
    ext x
    simp only [phiOp, LinearMap.coe_mk, AddHom.coe_mk, dot2_vecOf, ← Nat.cast_add]
    by_cases hxu : x ∈ U
    · have h1 : ((F x ∩ a).card + b.val) % 2 = 1 := (hU x).mp hxu
      rw [(zmod2_natCast_eq_one_iff _).mpr h1]
      simp [vecOf, hxu]
    · have h0 : ((F x ∩ a).card + b.val) % 2 = 0 := by
        have hne : ((F x ∩ a).card + b.val) % 2 ≠ 1 := fun h => hxu ((hU x).mpr h)
        omega
      rw [(zmod2_natCast_eq_zero_iff _).mpr h0]
      simp [vecOf, hxu]

private def deltaOf {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n) :
    Finset (Fin s) :=
  (F x \ F (σ.symm x)) ∪ (F (σ.symm x) \ F x)

private lemma vecOf_deltaOf {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n) :
    vecOf (deltaOf σ F x) = vecOf (F x) + vecOf (F (σ.symm x)) := by
  ext i
  simp only [vecOf, deltaOf, Pi.add_apply, Finset.mem_union, Finset.mem_sdiff]
  by_cases h1 : i ∈ F x <;> by_cases h2 : i ∈ F (σ.symm x) <;> simp [h1, h2] <;> decide

private def deltaOp {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun := fun m => ∑ x : Fin n, m x • vecOf (deltaOf σ F x)
  map_add' := fun m₁ m₂ => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun c m => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma shiftOp_mem_ortho_iff {n s : Nat} (σ : Equiv.Perm (Fin n))
    (F : Fin n → Finset (Fin s)) (m : Fin n → ZMod 2) :
    shiftOp σ m ∈ ortho2 (LinearMap.range (phiOp F)) ↔ m ∈ LinearMap.ker (deltaOp σ F) := by
  simp only [ortho2, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq, LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    LinearMap.mem_ker]
  have hcalc : ∀ (a : Fin s → ZMod 2) (b : ZMod 2),
      dot2 (phiOp F (a, b)) (shiftOp σ m) = dot2 a (deltaOp σ F m) := by
    intro a b
    have hsplit : phiOp F (a, b) = phiOp F (a, 0) + b • onesVec n := by
      ext x; simp [phiOp, onesVec]
    rw [hsplit]
    have hadd : dot2 (phiOp F (a, 0) + b • onesVec n) (shiftOp σ m) =
        dot2 (phiOp F (a, 0)) (shiftOp σ m) + b * dot2 (onesVec n) (shiftOp σ m) := by
      rw [dot2_comm, dot2_add_right, dot2_smul_right, dot2_comm, dot2_comm (shiftOp σ m)]
    rw [hadd, sum_shiftOp, mul_zero, add_zero]
    simp only [dot2, phiOp, LinearMap.coe_mk, AddHom.coe_mk, add_zero, shiftOp, deltaOp,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOf_deltaOf, Pi.add_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin s,
        ∑ x : Fin n, vecOf (F x) i * a i * (m x + m (σ x)) =
        ∑ x : Fin n, a i * (m x * (vecOf (F x) i + vecOf (F (σ.symm x)) i)) := by
      intro i
      have hL : ∑ x : Fin n, vecOf (F x) i * a i * (m x + m (σ x)) =
          ∑ x : Fin n, vecOf (F x) i * a i * m x + ∑ x : Fin n, vecOf (F x) i * a i * m (σ x) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hL]
      have hperm : ∑ x : Fin n, vecOf (F x) i * a i * m (σ x) =
          ∑ y : Fin n, vecOf (F (σ.symm y)) i * a i * m y := by
        rw [← Equiv.sum_comp σ.symm (fun x => vecOf (F x) i * a i * m (σ x))]
        refine Finset.sum_congr rfl (fun y _ => by simp)
      rw [hperm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    exact Finset.sum_congr rfl (fun i _ => h1 i)
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i (1 : ZMod 2), 0)
    rw [hcalc] at hi
    simp only [dot2] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  · intro hm ⟨a, b⟩
    rw [hcalc, hm]
    simp [dot2]

private lemma agrees_iff_dot {n : Nat} (σ : Equiv.Perm (Fin n)) (U M : Finset (Fin n)) :
    (U ∩ M).card % 2 = ((U.image (fun x => σ x)) ∩ M).card % 2 ↔
      dot2 (vecOf U) (shiftOp σ (vecOf M)) = 0 := by
  have himg : ((U.image (fun x => σ x)) ∩ M).card = (U.filter (fun x => σ x ∈ M)).card := by
    have heq : (U.image (fun x => σ x)) ∩ M = (U.filter (fun x => σ x ∈ M)).image (fun x => σ x) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hxU, rfl⟩, hyM⟩; exact ⟨x, ⟨hxU, hyM⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxM⟩, rfl⟩; exact ⟨⟨x, hxU, rfl⟩, hxM⟩
    rw [heq, Finset.card_image_of_injective _ σ.injective]
  have hsum2 : ∑ x : Fin n, vecOf U x * vecOf M (σ x) = ((U.filter (fun x => σ x ∈ M)).card : ZMod 2) := by
    have h1 : ∀ x : Fin n, vecOf U x * vecOf M (σ x) = if x ∈ U.filter (fun x => σ x ∈ M) then 1 else 0 := by
      intro x
      simp only [vecOf, Finset.mem_filter]
      by_cases h1 : x ∈ U <;> by_cases h2 : σ x ∈ M <;> simp [h1, h2]
    simp_rw [h1, Finset.sum_boole]
    have hf : Finset.univ.filter (fun x : Fin n => x ∈ U.filter (fun x => σ x ∈ M)) =
        U.filter (fun x => σ x ∈ M) := by
      ext x; simp
    rw [hf]
  have hdot : dot2 (vecOf U) (shiftOp σ (vecOf M)) =
      ((U ∩ M).card : ZMod 2) + (((U.image (fun x => σ x)) ∩ M).card : ZMod 2) := by
    simp only [dot2, shiftOp, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib]
    rw [← dot2, dot2_vecOf, hsum2, himg]
  rw [hdot, ← zmod2_natCast_eq_iff]
  constructor
  · intro heq; rw [heq, zmod2_add_self]
  · intro h0
    have h1 := congrArg (fun z => z + (((U.image (fun x => σ x)) ∩ M).card : ZMod 2)) h0
    rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
    exact h1

private def agreesOf {n h : Nat} (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (U : Finset (Fin n)) : Prop :=
  ∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2

private def exactOnOf {n s h : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (P : Fin h → Finset (Fin n)) : Prop :=
  ∀ U : Finset (Fin n), agreesOf σ P U ↔
    ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1

private lemma exactOn_iff_span_eq [Fact (Nat.Prime 2)] {n s h : Nat}
    (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (P : Fin h → Finset (Fin n)) :
    exactOnOf σ F P ↔
      Submodule.span (ZMod 2) (Set.range (fun j : Fin h => shiftOp σ (vecOf (P j)))) =
      ortho2 (LinearMap.range (phiOp F)) := by
  set S := Submodule.span (ZMod 2) (Set.range (fun j : Fin h => shiftOp σ (vecOf (P j))))
  set K := LinearMap.range (phiOp F)
  have horthoS : ∀ u : Fin n → ZMod 2,
      u ∈ ortho2 S ↔ ∀ j : Fin h, dot2 u (shiftOp σ (vecOf (P j))) = 0 := by
    intro u
    constructor
    · intro hu j
      rw [dot2_comm]
      exact hu _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hu v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩; rw [dot2_comm]; exact hu j
      · simp [dot2]
      · intro v₁ v₂ _ _ h1 h2
        rw [dot2_comm, dot2_add_right, dot2_comm, dot2_comm u, h1, h2, add_zero]
      · intro c v _ h1
        rw [dot2_comm, dot2_smul_right, dot2_comm, h1, mul_zero]
  have hiff_ortho : exactOnOf σ F P ↔ ortho2 S = K := by
    constructor
    · intro hex
      ext u
      rw [← vecOf_suppOf u, mem_range_phiOp_iff, horthoS]
      have := hex (suppOf u)
      simpa only [agreesOf, agrees_iff_dot] using this
    · intro heq U
      have h1 : vecOf U ∈ ortho2 S ↔ vecOf U ∈ K := by rw [heq]
      rw [horthoS, mem_range_phiOp_iff] at h1
      simpa only [agreesOf, agrees_iff_dot] using h1
  rw [hiff_ortho]
  constructor
  · intro h; rw [← h, ortho2_ortho2]
  · intro h; rw [h, ortho2_ortho2]

private def dirsOf {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Finset (Finset (Fin s)) :=
  (Finset.univ.image (deltaOf σ F)).erase ∅

private def zOf {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) : Nat :=
  (Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅)).card

private def costOf {n h : Nat} (P : Fin h → Finset (Fin n)) : Nat :=
  ∑ j, (P j).card

private lemma part1 [Fact (Nat.Prime 2)] {n s h : Nat} {σ : Equiv.Perm (Fin n)}
    {F : Fin n → Finset (Fin s)} (hF : Function.Surjective F)
    {P : Fin h → Finset (Fin n)} (hex : exactOnOf σ F P) :
    n - s - 1 ≤ h ∧ 2 * (n - s - 1) ≤ costOf P + zOf σ F := by
  have hspan := (exactOn_iff_span_eq σ F P).mp hex
  have hsn := s_add_one_le_n hF
  have hfrK := finrank_range_phiOp hF
  have hfrKo := finrank_ortho2_add (LinearMap.range (phiOp F))
  have hR : Module.finrank (ZMod 2) (ortho2 (LinearMap.range (phiOp F))) = n - s - 1 := by omega
  let f : Fin h → (Fin n → ZMod 2) := fun j => shiftOp σ (vecOf (P j))
  have hspan_univ : Submodule.span (ZMod 2) (f '' ((Finset.univ : Finset (Fin h)) : Set (Fin h))) =
      ortho2 (LinearMap.range (phiOp F)) := by
    rw [Finset.coe_univ, Set.image_univ]
    exact hspan
  rcases extend_indep2 f Finset.univ (Finset.univ \ ∅).card ∅ (Finset.empty_subset _) rfl (indep2_empty f)
    with ⟨J, _, _, hJind, hJspan⟩
  rw [hspan_univ] at hJspan
  have hJcard : J.card = n - s - 1 := by
    have := finrank_span_eq_card hJind
    rw [hJspan, hR] at this
    exact this.symm
  have hRh : n - s - 1 ≤ h := by
    rw [← hJcard]
    calc J.card ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = h := Fintype.card_fin h
  have hne0 : ∀ j ∈ J, 1 ≤ (P j).card := by
    intro j hj
    by_contra h0
    have hem : P j = ∅ := Finset.card_eq_zero.mp (by omega)
    have hf0 : f j = 0 := by simp [f, hem, vecOf_empty]
    exact indep2_ne_zero hJind hj hf0
  set J1 : Finset (Fin h) := J.filter (fun j => (P j).card = 1) with hJ1_def
  have hJ1_zero : ∀ j ∈ J1, ∃ x : Fin n, P j = {x} ∧ deltaOf σ F x = ∅ := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjJ, hc1⟩
    rcases Finset.card_eq_one.mp hc1 with ⟨x, hxP⟩
    have hmem : shiftOp σ (vecOf (P j)) ∈ ortho2 (LinearMap.range (phiOp F)) := by
      rw [← hspan]; exact Submodule.subset_span ⟨j, rfl⟩
    have hker := (shiftOp_mem_ortho_iff σ F (vecOf (P j))).mp hmem
    rw [LinearMap.mem_ker, hxP, vecOf_singleton] at hker
    simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk] at hker
    rw [Finset.sum_eq_single x] at hker
    · simp only [Pi.single_eq_same, one_smul] at hker
      have hdx : deltaOf σ F x = ∅ := vecOf_injective (hker.trans vecOf_empty.symm)
      exact ⟨x, hxP, hdx⟩
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
  have hJ1_le_z : J1.card ≤ zOf σ F := by
    have h1 : J1.image P ⊆ (Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅)).image (fun x => ({x} : Finset (Fin n))) := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨j, hj, rfl⟩
      rcases hJ1_zero j hj with ⟨x, hxP, hdx⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdx⟩, hxP.symm⟩
    have hPinj : Set.InjOn P (J1 : Set (Fin h)) := by
      intro j₁ hj₁ j₂ hj₂ hPeq
      have hf12 : f j₁ = f j₂ := by simp [f, hPeq]
      exact indep2_injOn hJind (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1 hf12
    calc J1.card = (J1.image P).card := (Finset.card_image_of_injOn hPinj).symm
      _ ≤ ((Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅)).image (fun x => ({x} : Finset (Fin n)))).card :=
          Finset.card_le_card h1
      _ ≤ zOf σ F := Finset.card_image_le
  have hcost_ge : 2 * J.card ≤ costOf P + J1.card := by
    have hJ1sub : J1 ⊆ J := Finset.filter_subset _ _
    have hsplit := Finset.sum_sdiff (f := fun j => (P j).card) hJ1sub
    have hsum1 : ∑ j ∈ J1, (P j).card = J1.card := by
      calc ∑ j ∈ J1, (P j).card = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = J1.card := by simp
    have hsum2 : 2 * (J \ J1).card ≤ ∑ j ∈ J \ J1, (P j).card := by
      calc 2 * (J \ J1).card = ∑ _j ∈ J \ J1, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ J \ J1, (P j).card := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rcases Finset.mem_sdiff.mp hj with ⟨hjJ, hjNot1⟩
            have hge1 := hne0 j hjJ
            have hne1 : (P j).card ≠ 1 := fun h1 => hjNot1 (Finset.mem_filter.mpr ⟨hjJ, h1⟩)
            omega
    have hJdiff : (J \ J1).card = J.card - J1.card := Finset.card_sdiff_of_subset hJ1sub
    have hJ1leJ : J1.card ≤ J.card := Finset.card_le_card hJ1sub
    have hsumJ_le : ∑ j ∈ J, (P j).card ≤ costOf P :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  exact ⟨hRh, by omega⟩

private def classOf {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (v : Finset (Fin s)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => deltaOf σ F x = v)

private def classSumOp {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (dirsOf σ F → ZMod 2) where
  toFun := fun m v => ∑ x ∈ classOf σ F v.1, m x
  map_add' := fun m₁ m₂ => by
    ext v; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' := fun c m => by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

private lemma classOf_nonempty_of_mem_dirs {n s : Nat} {σ : Equiv.Perm (Fin n)}
    {F : Fin n → Finset (Fin s)} {v : Finset (Fin s)} (hv : v ∈ dirsOf σ F) :
    (classOf σ F v).Nonempty := by
  have hvimg := (Finset.mem_erase.mp hv).2
  rcases Finset.mem_image.mp hvimg with ⟨x, _, rfl⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

private lemma classSumOp_surjective {n s : Nat} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Function.Surjective (classSumOp σ F) := by
  have hrep : ∀ v : dirsOf σ F, ∃ x : Fin n, x ∈ classOf σ F v.1 :=
    fun v => classOf_nonempty_of_mem_dirs v.2
  choose rep hrep using hrep
  intro y
  refine ⟨∑ v : dirsOf σ F, y v • Pi.single (rep v) (1 : ZMod 2), ?_⟩
  ext w
  simp only [classSumOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single (rep w)]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · intro hnot; exact False.elim (hnot (hrep w))
  · intro v _ hvw
    apply Finset.sum_eq_zero
    intro x hx
    have hxne : x ≠ rep v := by
      intro heq
      have h1 : deltaOf σ F x = w.1 := (Finset.mem_filter.mp hx).2
      have h2 : deltaOf σ F (rep v) = v.1 := (Finset.mem_filter.mp (hrep v)).2
      exact hvw (Subtype.ext (h2.symm.trans (heq ▸ h1)))
    simp [Pi.single_eq_of_ne hxne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ w))

private lemma finrank_ker_classSumOp [Fact (Nat.Prime 2)] {n s : Nat}
    (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Module.finrank (ZMod 2) (LinearMap.ker (classSumOp σ F)) + (dirsOf σ F).card = n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (classSumOp σ F)
  rw [LinearMap.range_eq_top.mpr (classSumOp_surjective σ F), finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hrk
  omega

private lemma ker_classSumOp_le_ker_deltaOp {n s : Nat}
    (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    LinearMap.ker (classSumOp σ F) ≤ LinearMap.ker (deltaOp σ F) := by
  intro m hm
  rw [LinearMap.mem_ker] at hm ⊢
  simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hpart : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.image (deltaOf σ F)).biUnion (classOf σ F) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, classOf,
      Finset.mem_filter, true_iff]
    exact ⟨deltaOf σ F x, ⟨x, rfl⟩, rfl⟩
  rw [hpart, Finset.sum_biUnion (by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))]
  apply Finset.sum_eq_zero
  intro v hv
  by_cases hv0 : v = ∅
  · subst hv0
    apply Finset.sum_eq_zero
    intro x hx
    rw [(Finset.mem_filter.mp hx).2, vecOf_empty, smul_zero]
  · have hvd : v ∈ dirsOf σ F := Finset.mem_erase.mpr ⟨hv0, hv⟩
    have hsumv : ∑ x ∈ classOf σ F v, m x = 0 := congrFun hm ⟨v, hvd⟩
    calc ∑ x ∈ classOf σ F v, m x • vecOf (deltaOf σ F x)
        = ∑ x ∈ classOf σ F v, m x • vecOf v :=
          Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
      _ = (∑ x ∈ classOf σ F v, m x) • vecOf v := by rw [Finset.sum_smul]
      _ = 0 := by rw [hsumv, zero_smul]

private lemma card_le_two_mem_ker_classSumOp {n s : Nat}
    {σ : Equiv.Perm (Fin n)} {F : Fin n → Finset (Fin s)}
    {M : Finset (Fin n)} (hMker : vecOf M ∈ LinearMap.ker (deltaOp σ F)) (hMcard : M.card ≤ 2) :
    vecOf M ∈ LinearMap.ker (classSumOp σ F) := by
  rw [LinearMap.mem_ker] at hMker ⊢
  have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, vecOf_empty]
    ext v; simp [classSumOp]
  · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    rw [vecOf_singleton] at hMker ⊢
    simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk] at hMker
    rw [Finset.sum_eq_single x] at hMker
    · simp only [Pi.single_eq_same, one_smul] at hMker
      have hdx : deltaOf σ F x = ∅ := vecOf_injective (hMker.trans vecOf_empty.symm)
      ext v
      simp only [classSumOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro y hy
      have hyne : y ≠ x := by
        intro heq
        have h1' : deltaOf σ F y = v.1 := (Finset.mem_filter.mp hy).2
        exact (Finset.mem_erase.mp v.2).1 (h1'.symm.trans (heq ▸ hdx))
      simp [Pi.single_eq_of_ne hyne]
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
  · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
    rw [vecOf_pair hxy] at hMker ⊢
    simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hMker
    have hsum1 : ∀ a : Fin n, ∑ z : Fin n, (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) z • vecOf (deltaOf σ F z) =
        vecOf (deltaOf σ F a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
    rw [hsum1 x, hsum1 y] at hMker
    have hdeq : deltaOf σ F x = deltaOf σ F y := by
      apply vecOf_injective
      ext i
      have hi := congrFun hMker i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have h3 := congrArg (fun z => z + vecOf (deltaOf σ F y) i) hi
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h3
      exact h3
    ext v
    simp only [classSumOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib,
      Pi.zero_apply]
    by_cases hvx : deltaOf σ F x = v.1
    · have hvy : deltaOf σ F y = v.1 := hdeq.symm.trans hvx
      have hxC : x ∈ classOf σ F v.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩
      have hyC : y ∈ classOf σ F v.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hvy⟩
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (fun h => False.elim (h hxC)),
        Finset.sum_eq_single y (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (fun h => False.elim (h hyC))]
      simp only [Pi.single_eq_same]
      exact zmod2_add_self 1
    · have hvy : deltaOf σ F y ≠ v.1 := fun h => hvx (hdeq.trans h)
      have h0x : ∑ z ∈ classOf σ F v.1, (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) z = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        have : z ≠ x := fun h => hvx (h ▸ (Finset.mem_filter.mp hz).2)
        simp [Pi.single_eq_of_ne this]
      have h0y : ∑ z ∈ classOf σ F v.1, (Pi.single y (1 : ZMod 2) : Fin n → ZMod 2) z = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        have : z ≠ y := fun h => hvy (h ▸ (Finset.mem_filter.mp hz).2)
        simp [Pi.single_eq_of_ne this]
      rw [h0x, h0y, add_zero]

private lemma ones_mem_ker_classSumOp_iff {n s : Nat}
    (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    onesVec n ∈ LinearMap.ker (classSumOp σ F) ↔
      ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0 := by
  simp only [LinearMap.mem_ker, classSumOp, LinearMap.coe_mk, AddHom.coe_mk, onesVec,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · intro h v hv
    exact (zmod2_natCast_eq_zero_iff _).mp (congrFun h ⟨v, hv⟩)
  · intro h
    ext ⟨v, hv⟩
    exact (zmod2_natCast_eq_zero_iff _).mpr (h v hv)

private lemma finrank_map_shiftOp_M2 [Fact (Nat.Prime 2)] {n s : Nat}
    {σ : Equiv.Perm (Fin n)} {F : Fin n → Finset (Fin s)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n) :
    Module.finrank (ZMod 2) ((LinearMap.ker (classSumOp σ F)).map (shiftOp σ)) +
      (dirsOf σ F).card + (if ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0 then 1 else 0) = n := by
  set M2 := LinearMap.ker (classSumOp σ F)
  let rest : M2 →ₗ[ZMod 2] (Fin n → ZMod 2) := (shiftOp σ).comp M2.subtype
  have hrange : LinearMap.range rest = M2.map (shiftOp σ) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, rest, LinearMap.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker rest
  rw [hrange] at hrk
  have hM2 := finrank_ker_classSumOp σ F
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker rest) =
      if ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0 then 1 else 0 := by
    by_cases hev : ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0
    · rw [if_pos hev]
      have hones : onesVec n ∈ M2 := (ones_mem_ker_classSumOp_iff σ F).mpr hev
      have hkeq : LinearMap.ker rest = Submodule.span (ZMod 2) {(⟨onesVec n, hones⟩ : M2)} := by
        ext ⟨m, hm⟩
        simp only [LinearMap.mem_ker, rest, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_span_singleton]
        have hkerS : shiftOp σ m = 0 ↔ m ∈ LinearMap.ker (shiftOp σ) := Iff.rfl
        rw [hkerS, ker_shiftOp htrans, Submodule.mem_span_singleton]
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
        · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
      rw [hkeq]
      have hne : (⟨onesVec n, hones⟩ : M2) ≠ 0 := by
        intro h0
        have := congrFun (congrArg Subtype.val h0) ⟨0, hn⟩
        simp [onesVec] at this
      exact finrank_span_singleton hne
    · rw [if_neg hev]
      have hnot : onesVec n ∉ M2 := fun h => hev ((ones_mem_ker_classSumOp_iff σ F).mp h)
      have hkbot : LinearMap.ker rest = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro ⟨m, hm⟩ hmk
        rw [LinearMap.mem_ker] at hmk
        have hmem : m ∈ LinearMap.ker (shiftOp σ) := hmk
        rw [ker_shiftOp htrans, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, rfl⟩
        rcases zmod2_cases c with rfl | rfl
        · exact Subtype.ext (zero_smul _ _)
        · rw [one_smul] at hm
          exact False.elim (hnot hm)
      rw [hkbot, finrank_bot]
  have hM2' : Module.finrank (ZMod 2) M2 + (dirsOf σ F).card = n := hM2
  omega

private lemma s_le_card_dirs [Fact (Nat.Prime 2)] {n s : Nat}
    {σ : Equiv.Perm (Fin n)} {F : Fin n → Finset (Fin s)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n) (hF : Function.Surjective F) :
    s ≤ (dirsOf σ F).card := by
  have hsn := s_add_one_le_n hF
  have hfrK := finrank_range_phiOp hF
  have hfrKo := finrank_ortho2_add (LinearMap.range (phiOp F))
  have hKo_le_range : ortho2 (LinearMap.range (phiOp F)) ≤ LinearMap.range (shiftOp σ) := by
    rw [range_shiftOp htrans hn]
    intro v hv u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hmem : c • onesVec n ∈ LinearMap.range (phiOp F) :=
      Submodule.smul_mem _ c (ones_mem_range_phiOp F)
    exact hv _ hmem
  have hmap_kerD : (LinearMap.ker (deltaOp σ F)).map (shiftOp σ) = ortho2 (LinearMap.range (phiOp F)) := by
    ext v
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact (shiftOp_mem_ortho_iff σ F m).mpr hm
    · intro hv
      rcases hKo_le_range hv with ⟨m, rfl⟩
      exact ⟨m, (shiftOp_mem_ortho_iff σ F m).mp hv, rfl⟩
  let restD : LinearMap.ker (deltaOp σ F) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (shiftOp σ).comp (LinearMap.ker (deltaOp σ F)).subtype
  have hrkD := LinearMap.finrank_range_add_finrank_ker restD
  have hrangeD : LinearMap.range restD = ortho2 (LinearMap.range (phiOp F)) := by
    rw [← hmap_kerD]
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, restD, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hkerD_le : Module.finrank (ZMod 2) (LinearMap.ker restD) ≤ 1 := by
    by_cases hones : onesVec n ∈ LinearMap.ker (deltaOp σ F)
    · have hle : LinearMap.ker restD ≤ Submodule.span (ZMod 2) {(⟨onesVec n, hones⟩ : LinearMap.ker (deltaOp σ F))} := by
        rintro ⟨m, hm⟩ hmk
        rw [LinearMap.mem_ker] at hmk
        have hmem : m ∈ LinearMap.ker (shiftOp σ) := hmk
        rw [ker_shiftOp htrans, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
      have h1 := Submodule.finrank_mono hle
      have h2 := finrank_span_singleton (K := ZMod 2) (v := (⟨onesVec n, hones⟩ : LinearMap.ker (deltaOp σ F))) (by
        intro h0
        have := congrFun (congrArg Subtype.val h0) ⟨0, hn⟩
        simp [onesVec] at this)
      omega
    · have hkbot : LinearMap.ker restD = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro ⟨m, hm⟩ hmk
        rw [LinearMap.mem_ker] at hmk
        have hmem : m ∈ LinearMap.ker (shiftOp σ) := hmk
        rw [ker_shiftOp htrans, Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, rfl⟩
        rcases zmod2_cases c with rfl | rfl
        · exact Subtype.ext (zero_smul _ _)
        · rw [one_smul] at hm
          exact False.elim (hones hm)
      rw [hkbot, finrank_bot]
      omega
  rw [hrangeD] at hrkD
  have hdelta_rk := LinearMap.finrank_range_add_finrank_ker (deltaOp σ F)
  rw [Module.finrank_pi, Fintype.card_fin] at hdelta_rk
  have hrange_delta_le : LinearMap.range (deltaOp σ F) ≤
      Submodule.span (ZMod 2) (vecOf '' ((dirsOf σ F) : Set (Finset (Fin s)))) := by
    rintro _ ⟨m, rfl⟩
    dsimp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem _ (fun x _ => ?_)
    by_cases hx0 : deltaOf σ F x = ∅
    · rw [hx0, vecOf_empty, smul_zero]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨deltaOf σ F x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, rfl⟩)
  have hspan_le := finrank_span_le_card (dirsOf σ F) vecOf
  have hle_span := Submodule.finrank_mono hrange_delta_le
  omega

private lemma map_M2_eq_ortho_iff [Fact (Nat.Prime 2)] {n s : Nat}
    {σ : Equiv.Perm (Fin n)} {F : Fin n → Finset (Fin s)}
    (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n) (hF : Function.Surjective F) :
    (LinearMap.ker (classSumOp σ F)).map (shiftOp σ) = ortho2 (LinearMap.range (phiOp F)) ↔
      (dirsOf σ F).card = s ∨
      ((dirsOf σ F).card = s + 1 ∧ ∃ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 1) := by
  have hle : (LinearMap.ker (classSumOp σ F)).map (shiftOp σ) ≤ ortho2 (LinearMap.range (phiOp F)) := by
    rintro _ ⟨m, hm, rfl⟩
    exact (shiftOp_mem_ortho_iff σ F m).mpr (ker_classSumOp_le_ker_deltaOp σ F hm)
  have hfrM2 := finrank_map_shiftOp_M2 (F := F) htrans hn
  have hfrK := finrank_range_phiOp hF
  have hfrKo := finrank_ortho2_add (LinearMap.range (phiOp F))
  have hsq := s_le_card_dirs htrans hn hF
  have hle_fr := Submodule.finrank_mono hle
  constructor
  · intro heq
    rw [heq] at hfrM2
    by_cases hev : ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0
    · rw [if_pos hev] at hfrM2
      left; omega
    · rw [if_neg hev] at hfrM2
      push Not at hev
      rcases hev with ⟨v, hv, hodd⟩
      right
      exact ⟨by omega, v, hv, by omega⟩
  · intro hcond
    apply Submodule.eq_of_le_of_finrank_eq hle
    rcases hcond with hqs | ⟨hqs1, v, hv, hodd⟩
    · by_cases hev : ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0
      · rw [if_pos hev] at hfrM2; omega
      · rw [if_neg hev] at hfrM2; omega
    · have hnot : ¬ ∀ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 0 := by
        intro hall; have := hall v hv; omega
      rw [if_neg hnot] at hfrM2
      omega

private lemma part2 [Fact (Nat.Prime 2)] {n s h budget : Nat} {σ : Equiv.Perm (Fin n)}
    (hs : 0 < s) (htrans : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (hn : 0 < n)
    {F : Fin n → Finset (Fin s)} (hF : Function.Surjective F) :
    (∃ P : Fin h → Finset (Fin n), exactOnOf σ F P ∧ costOf P ≤ budget ∧ ∀ j, (P j).card ≤ 2) ↔
      n - s - 1 ≤ h ∧ 2 * (n - s - 1) ≤ budget + zOf σ F ∧
      ((dirsOf σ F).card = s ∨
        ((dirsOf σ F).card = s + 1 ∧ ∃ v ∈ dirsOf σ F, (classOf σ F v).card % 2 = 1)) := by
  have hsn := s_add_one_le_n hF
  have hfrK := finrank_range_phiOp hF
  have hfrKo := finrank_ortho2_add (LinearMap.range (phiOp F))
  have hR : Module.finrank (ZMod 2) (ortho2 (LinearMap.range (phiOp F))) = n - s - 1 := by omega
  constructor
  · rintro ⟨P, hex, hbud, hcard2⟩
    rcases part1 hF hex with ⟨hRh, h2R⟩
    have hspan := (exactOn_iff_span_eq σ F P).mp hex
    have hmap_eq : (LinearMap.ker (classSumOp σ F)).map (shiftOp σ) =
        ortho2 (LinearMap.range (phiOp F)) := by
      apply le_antisymm
      · rintro _ ⟨m, hm, rfl⟩
        exact (shiftOp_mem_ortho_iff σ F m).mpr (ker_classSumOp_le_ker_deltaOp σ F hm)
      · rw [← hspan, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hmem : shiftOp σ (vecOf (P j)) ∈ ortho2 (LinearMap.range (phiOp F)) := by
          rw [← hspan]; exact Submodule.subset_span ⟨j, rfl⟩
        have hkerD := (shiftOp_mem_ortho_iff σ F (vecOf (P j))).mp hmem
        exact ⟨vecOf (P j), card_le_two_mem_ker_classSumOp hkerD (hcard2 j), rfl⟩
    exact ⟨hRh, by omega, (map_M2_eq_ortho_iff htrans hn hF).mp hmap_eq⟩
  · rintro ⟨hRh, h2R, hcond⟩
    have hmap_eq := (map_M2_eq_ortho_iff htrans hn hF).mpr hcond
    have hrep_ex : ∀ v : Finset (Fin s), ∃ x : Fin n, v ∈ dirsOf σ F → x ∈ classOf σ F v := by
      intro v
      by_cases hv : v ∈ dirsOf σ F
      · rcases classOf_nonempty_of_mem_dirs hv with ⟨x, hx⟩
        exact ⟨x, fun _ => hx⟩
      · exact ⟨⟨0, hn⟩, fun h => False.elim (hv h)⟩
    choose rep hrep using hrep_ex
    set Bsing : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅)).image (fun x => ({x} : Finset (Fin n))) with hBsing_def
    set Bpair : Finset (Finset (Fin n)) :=
      (dirsOf σ F).biUnion (fun v => ((classOf σ F v).erase (rep v)).image (fun x => ({x, rep v} : Finset (Fin n)))) with hBpair_def
    set G : Finset (Finset (Fin n)) := Bsing ∪ Bpair with hG_def
    have hBsing_card : Bsing.card = zOf σ F :=
      Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h)
    have hBsing_card1 : ∀ M ∈ Bsing, M.card = 1 := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨x, _, rfl⟩
      exact Finset.card_singleton x
    have hBpair_card2 : ∀ M ∈ Bpair, M.card = 2 := by
      intro M hM
      rcases Finset.mem_biUnion.mp hM with ⟨v, _, hMv⟩
      rcases Finset.mem_image.mp hMv with ⟨x, hx, rfl⟩
      exact Finset.card_pair (Finset.mem_erase.mp hx).1
    have hG_in_M2 : ∀ M ∈ G, vecOf M ∈ LinearMap.ker (classSumOp σ F) := by
      intro M hM
      rcases Finset.mem_union.mp hM with hMs | hMp
      · rcases Finset.mem_image.mp hMs with ⟨x, hx, rfl⟩
        have hdx : deltaOf σ F x = ∅ := (Finset.mem_filter.mp hx).2
        apply card_le_two_mem_ker_classSumOp _ (by simp)
        rw [LinearMap.mem_ker, vecOf_singleton]
        simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single x]
        · simp [hdx, vecOf_empty]
        · intro y _ hy; simp [Pi.single_eq_of_ne hy]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
      · rcases Finset.mem_biUnion.mp hMp with ⟨v, hv, hMv⟩
        rcases Finset.mem_image.mp hMv with ⟨x, hx, rfl⟩
        rcases Finset.mem_erase.mp hx with ⟨hne, hxC⟩
        have hrxC := hrep v hv
        apply card_le_two_mem_ker_classSumOp _ (by rw [Finset.card_pair hne])
        rw [LinearMap.mem_ker, vecOf_pair hne]
        simp only [deltaOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        have hsum1 : ∀ a : Fin n, ∑ z : Fin n, (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) z • vecOf (deltaOf σ F z) =
            vecOf (deltaOf σ F a) := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp
          · intro z _ hz; simp [Pi.single_eq_of_ne hz]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
        rw [hsum1 x, hsum1 (rep v), (Finset.mem_filter.mp hxC).2, (Finset.mem_filter.mp hrxC).2]
        ext i; exact zmod2_add_self _
    have hM2_span : Submodule.span (ZMod 2) (vecOf '' (G : Set (Finset (Fin n)))) =
        LinearMap.ker (classSumOp σ F) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨M, hMG, rfl⟩
        exact hG_in_M2 M hMG
      · intro m hm
        rw [LinearMap.mem_ker] at hm
        have hpart : m = ∑ x ∈ Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅),
            m x • Pi.single x (1 : ZMod 2) +
            ∑ v ∈ dirsOf σ F, ∑ x ∈ (classOf σ F v).erase (rep v),
              m x • (Pi.single x (1 : ZMod 2) + Pi.single (rep v) (1 : ZMod 2)) := by
          ext y
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hdy : deltaOf σ F y = ∅
          · have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅),
                m x * (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) y = m y := by
              rw [Finset.sum_eq_single y]
              · simp
              · intro x _ hxy; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩))
            have h2 : ∑ v ∈ dirsOf σ F, ∑ x ∈ (classOf σ F v).erase (rep v),
                m x * ((Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) y + (Pi.single (rep v) (1 : ZMod 2) : Fin n → ZMod 2) y) = 0 := by
              apply Finset.sum_eq_zero; intro v hv
              apply Finset.sum_eq_zero; intro x hx
              have hxne : y ≠ x := fun h => (Finset.mem_erase.mp hv).1 ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2.symm.trans (h ▸ hdy))
              have hrne : y ≠ rep v := fun h => (Finset.mem_erase.mp hv).1 ((Finset.mem_filter.mp (hrep v hv)).2.symm.trans (h ▸ hdy))
              simp [Pi.single_eq_of_ne hxne, Pi.single_eq_of_ne hrne]
            rw [h1, h2, add_zero]
          · have hvd : deltaOf σ F y ∈ dirsOf σ F :=
              Finset.mem_erase.mpr ⟨hdy, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
            have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => deltaOf σ F x = ∅),
                m x * (Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) y = 0 := by
              apply Finset.sum_eq_zero; intro x hx
              have hxne : y ≠ x := fun h => hdy (h ▸ (Finset.mem_filter.mp hx).2)
              simp [Pi.single_eq_of_ne hxne]
            rw [h1, zero_add]
            rw [Finset.sum_eq_single (deltaOf σ F y)]
            · by_cases hyr : y = rep (deltaOf σ F y)
              · have hterm : ∀ x ∈ (classOf σ F (deltaOf σ F y)).erase (rep (deltaOf σ F y)),
                    m x * ((Pi.single x (1 : ZMod 2) : Fin n → ZMod 2) y +
                      (Pi.single (rep (deltaOf σ F y)) (1 : ZMod 2) : Fin n → ZMod 2) y) = m x := by
                  intro x hx
                  have hne : y ≠ x := hyr.symm ▸ (Finset.mem_erase.mp hx).1.symm
                  rw [Pi.single_eq_of_ne hne, zero_add]
                  have h1 : (Pi.single (rep (deltaOf σ F y)) (1 : ZMod 2) : Fin n → ZMod 2) y = 1 := by
                    rw [Pi.single_apply, if_pos hyr]
                  rw [h1, mul_one]
                rw [Finset.sum_congr rfl hterm]
                have hsum0 : ∑ x ∈ classOf σ F (deltaOf σ F y), m x = 0 := congrFun hm ⟨deltaOf σ F y, hvd⟩
                have hadd := Finset.add_sum_erase (classOf σ F (deltaOf σ F y)) m (hrep _ hvd)
                rw [hsum0] at hadd
                have h3 := congrArg (fun z => z + m (rep (deltaOf σ F y))) hadd
                rw [add_comm (m _), add_assoc, zmod2_add_self, add_zero, zero_add] at h3
                exact (congrArg m hyr).trans h3.symm
              · have hyin : y ∈ (classOf σ F (deltaOf σ F y)).erase (rep (deltaOf σ F y)) :=
                  Finset.mem_erase.mpr ⟨hyr, Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩⟩
                rw [Finset.sum_eq_single y]
                · simp [Pi.single_eq_of_ne hyr]
                · intro x _ hxy
                  simp [Pi.single_eq_of_ne (Ne.symm hxy), Pi.single_eq_of_ne hyr]
                · intro hnot; exact False.elim (hnot hyin)
            · intro v hv hne
              apply Finset.sum_eq_zero; intro x hx
              have hxne : y ≠ x := by
                intro h; subst h
                exact hne (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2.symm
              have hrne : y ≠ rep v := by
                intro h; subst h
                exact hne (Finset.mem_filter.mp (hrep v hv)).2.symm
              simp [Pi.single_eq_of_ne hxne, Pi.single_eq_of_ne hrne]
            · intro hnot; exact False.elim (hnot hvd)
        rw [hpart]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.sum_mem _ (fun x hx => ?_)
          rw [← vecOf_singleton x]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨{x}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx), rfl⟩)
        · refine Submodule.sum_mem _ (fun v hv => Submodule.sum_mem _ (fun x hx => ?_))
          have hne := (Finset.mem_erase.mp hx).1
          rw [← vecOf_pair hne]
          exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨{x, rep v}, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ hx⟩), rfl⟩)
    let f : Finset (Fin n) → (Fin n → ZMod 2) := fun M => shiftOp σ (vecOf M)
    have hG_span : Submodule.span (ZMod 2) (f '' (G : Set (Finset (Fin n)))) =
        ortho2 (LinearMap.range (phiOp F)) := by
      rw [← hmap_eq, ← hM2_span, Submodule.map_span, ← Set.image_comp]
      rfl
    have hBsing_indep : Indep2 f Bsing := by
      rw [Indep2, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      set w : Fin n → ZMod 2 := ∑ M : Bsing, c M • vecOf M.1 with hw_def
      have hw_ker : w ∈ LinearMap.ker (shiftOp σ) := by
        rw [LinearMap.mem_ker, hw_def, map_sum]
        simpa [linComb, f] using hc
      rw [ker_shiftOp htrans, Submodule.mem_span_singleton] at hw_ker
      rcases hw_ker with ⟨r, hr⟩
      have hsq := s_le_card_dirs htrans hn hF
      have hdne : (dirsOf σ F).Nonempty := Finset.card_pos.mp (by omega)
      rcases hdne with ⟨v₀, hv₀⟩
      rcases classOf_nonempty_of_mem_dirs hv₀ with ⟨x₀, hx₀⟩
      have hdx₀ : deltaOf σ F x₀ ≠ ∅ := by
        rw [(Finset.mem_filter.mp hx₀).2]
        exact (Finset.mem_erase.mp hv₀).1
      have hwx₀ : w x₀ = 0 := by
        simp only [hw_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro M _
        rcases Finset.mem_image.mp M.2 with ⟨x, hx, hMx⟩
        have hne : x₀ ≠ x := fun h => hdx₀ (h ▸ (Finset.mem_filter.mp hx).2)
        have : vecOf M.1 x₀ = 0 := by rw [← hMx]; simp [vecOf, hne]
        rw [this, mul_zero]
      have hr0 : r = 0 := by
        have := congrFun hr x₀
        simp only [Pi.smul_apply, smul_eq_mul, onesVec, mul_one, hwx₀] at this
        exact this
      have hw0 : w = 0 := by rw [← hr, hr0, zero_smul]
      ext M
      rcases Finset.mem_image.mp M.2 with ⟨x, hx, hMx⟩
      have hwx := congrFun hw0 x
      simp only [hw_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwx
      rw [Finset.sum_eq_single M] at hwx
      · have : vecOf M.1 x = 1 := by rw [← hMx]; simp [vecOf]
        rw [this, mul_one] at hwx
        exact hwx
      · intro M' _ hne'
        rcases Finset.mem_image.mp M'.2 with ⟨x', _, hM'x⟩
        have hxx' : x ≠ x' := fun h => hne' (Subtype.ext (by rw [← hM'x, ← hMx, h]))
        have : vecOf M'.1 x = 0 := by rw [← hM'x]; simp [vecOf, hxx']
        rw [this, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ M))
    rcases extend_indep2 f G (G \ Bsing).card Bsing Finset.subset_union_left rfl hBsing_indep
      with ⟨J, hBsingJ, hJG, hJind, hJspan⟩
    rw [hG_span] at hJspan
    have hJcard : J.card = n - s - 1 := by
      have := finrank_span_eq_card hJind
      rw [hJspan, hR] at this
      exact this.symm
    let eJ : Fin J.card ≃ {M // M ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let P : Fin h → Finset (Fin n) := fun j =>
      if hj : j.val < J.card then (eJ ⟨j.val, hj⟩).1 else ∅
    have hP_range : Set.range (fun j : Fin h => shiftOp σ (vecOf (P j))) ⊆
        (f '' (J : Set (Finset (Fin n)))) ∪ {0} := by
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < J.card
      · left
        refine ⟨(eJ ⟨j.val, hj⟩).1, (eJ ⟨j.val, hj⟩).2, ?_⟩
        simp [P, hj, f]
      · right
        simp [P, hj, vecOf_empty]
    have hJ_sub_range : f '' (J : Set (Finset (Fin n))) ⊆
        Set.range (fun j : Fin h => shiftOp σ (vecOf (P j))) := by
      rintro _ ⟨M, hMJ, rfl⟩
      set idx : Fin J.card := eJ.symm ⟨M, hMJ⟩
      have hidx_lt : idx.val < h := by omega
      refine ⟨⟨idx.val, hidx_lt⟩, ?_⟩
      simp only [P, idx.isLt, dite_true]
      have : eJ ⟨idx.val, idx.isLt⟩ = ⟨M, hMJ⟩ := by
        simpa [idx] using eJ.apply_symm_apply ⟨M, hMJ⟩
      rw [this]
    have hP_exact : exactOnOf σ F P := by
      rw [exactOn_iff_span_eq]
      rw [← hJspan]
      apply le_antisymm
      · rw [Submodule.span_le]
        intro v hv
        rcases hP_range hv with h1 | h0
        · exact Submodule.subset_span h1
        · rw [Set.mem_singleton_iff.mp h0]; exact Submodule.zero_mem _
      · exact Submodule.span_mono hJ_sub_range
    have hP_card2 : ∀ j : Fin h, (P j).card ≤ 2 := by
      intro j
      by_cases hj : j.val < J.card
      · simp only [P, hj, dite_true]
        have hMG : (eJ ⟨j.val, hj⟩).1 ∈ G := hJG (eJ ⟨j.val, hj⟩).2
        rcases Finset.mem_union.mp hMG with hMs | hMp
        · rw [hBsing_card1 _ hMs]; omega
        · rw [hBpair_card2 _ hMp]
      · simp [P, hj]
    have hP_cost : costOf P = ∑ M ∈ J, M.card := by
      simp only [costOf]
      have hsplit : ∑ j : Fin h, (P j).card =
          ∑ j ∈ Finset.univ.filter (fun j : Fin h => j.val < J.card), (P j).card := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hjnot
        have hnot : ¬ j.val < J.card := by simpa using hjnot
        simp [P, hnot]
      rw [hsplit]
      refine Finset.sum_bij (fun j hj => (eJ ⟨j.val, (Finset.mem_filter.mp hj).2⟩).1) ?_ ?_ ?_ ?_
      · intro j hj; exact (eJ ⟨j.val, (Finset.mem_filter.mp hj).2⟩).2
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := eJ.injective (Subtype.ext heq)
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro M hMJ
        set idx : Fin J.card := eJ.symm ⟨M, hMJ⟩
        refine ⟨⟨idx.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩, ?_⟩
        have : eJ ⟨idx.val, idx.isLt⟩ = ⟨M, hMJ⟩ := by
          simpa [idx] using eJ.apply_symm_apply ⟨M, hMJ⟩
        rw [this]
      · intro j hj
        have hlt : j.val < J.card := (Finset.mem_filter.mp hj).2
        simp [P, hlt]
    have hsumJ_le : ∑ M ∈ J, M.card ≤ 2 * J.card - Bsing.card := by
      have hsplit := Finset.sum_sdiff (f := fun M : Finset (Fin n) => M.card) hBsingJ
      have h1 : ∑ M ∈ Bsing, M.card = Bsing.card := by
        calc ∑ M ∈ Bsing, M.card = ∑ _M ∈ Bsing, 1 := Finset.sum_congr rfl hBsing_card1
          _ = Bsing.card := by simp
      have h2 : ∑ M ∈ J \ Bsing, M.card ≤ 2 * (J \ Bsing).card := by
        calc ∑ M ∈ J \ Bsing, M.card ≤ ∑ _M ∈ J \ Bsing, 2 := by
              refine Finset.sum_le_sum (fun M hM => ?_)
              rcases Finset.mem_union.mp (hJG (Finset.mem_sdiff.mp hM).1) with hMs | hMp
              · rw [hBsing_card1 _ hMs]; omega
              · rw [hBpair_card2 _ hMp]
          _ = 2 * (J \ Bsing).card := by simp [mul_comm]
      have hdiff : (J \ Bsing).card = J.card - Bsing.card := Finset.card_sdiff_of_subset hBsingJ
      have hleJ : Bsing.card ≤ J.card := Finset.card_le_card hBsingJ
      omega
    have hcost_bud : costOf P ≤ budget := by
      rw [hP_cost]
      have hleJ : Bsing.card ≤ J.card := Finset.card_le_card hBsingJ
      rw [hJcard, hBsing_card] at hsumJ_le hleJ
      omega
    exact ⟨P, hP_exact, hcost_bud, hP_card2⟩

private def interStd {m : Nat} (A B : Finset (Fin m)) : Finset (Fin m) := A ∩ B

private def sdiffStd {m : Nat} (A B : Finset (Fin m)) : Finset (Fin m) := A \ B

private def unionStd {m : Nat} (A B : Finset (Fin m)) : Finset (Fin m) := A ∪ B

private def imgPermStd {n : Nat} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) : Finset (Fin n) :=
  U.image (fun x => σ x)

end PEqualNP.Outside.L_lib_1800

theorem PEqualNP.Outside.L_lib_1800 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n s h budget : Nat) (σ : Equiv.Perm (Fin n)), 0 < s →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) → 0 < n →
  let Col := Finset (Fin n)
  let Word := Finset (Fin s)
  ∀ F : Fin n → Word, Function.Surjective F →
    let agrees := fun (P : Fin h → Col) (U : Col) =>
      ∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2
    let exactOn := fun (P : Fin h → Col) =>
      ∀ U : Col, agrees P U ↔ ∃ (a : Word) (b : Fin 2), ∀ x : Fin n,
        x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
    let delta := fun x : Fin n => (F x \ F (σ.symm x)) ∪ (F (σ.symm x) \ F x)
    let dirs := (Finset.univ.image delta).erase ∅
    let z := (Finset.univ.filter (fun x : Fin n => delta x = ∅)).card
    let R := n - s - 1
    let cost := fun (P : Fin h → Col) => ∑ j, (P j).card
    (∀ P, exactOn P → R ≤ h ∧ 2*R ≤ cost P + z) ∧
    ((∃ P, exactOn P ∧ cost P ≤ budget ∧ ∀ j, (P j).card ≤ 2) ↔
      R ≤ h ∧ 2*R ≤ budget + z ∧ (dirs.card = s ∨
        (dirs.card = s+1 ∧ ∃ v ∈ dirs, (Finset.univ.filter (fun x => delta x = v)).card % 2 = 1)))) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro n s h budget σ hs htrans hn Col Word F hF agrees exactOn delta dirs z R cost
  have hinter_n : ∀ (A B : Finset (Fin n)), A ∩ B = PEqualNP.Outside.L_lib_1800.interStd A B := by
    intro A B; ext x; simp [PEqualNP.Outside.L_lib_1800.interStd]
  have hinter_s : ∀ (A B : Finset (Fin s)), A ∩ B = PEqualNP.Outside.L_lib_1800.interStd A B := by
    intro A B; ext x; simp [PEqualNP.Outside.L_lib_1800.interStd]
  have himg : ∀ U : Col, U.image (fun x => σ x) = PEqualNP.Outside.L_lib_1800.imgPermStd σ U := by
    intro U; ext y; simp [PEqualNP.Outside.L_lib_1800.imgPermStd]
  have hdelta : ∀ x : Fin n, delta x = PEqualNP.Outside.L_lib_1800.deltaOf σ F x := by
    intro x; ext i
    simp only [delta, PEqualNP.Outside.L_lib_1800.deltaOf, Finset.mem_union, Finset.mem_sdiff]
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
  have hdirs : dirs = PEqualNP.Outside.L_lib_1800.dirsOf σ F := by
    ext v
    simp [dirs, PEqualNP.Outside.L_lib_1800.dirsOf, hdelta]
  have hclass : ∀ v : Word, Finset.univ.filter (fun x : Fin n => delta x = v) =
      PEqualNP.Outside.L_lib_1800.classOf σ F v := by
    intro v; ext x
    simp [PEqualNP.Outside.L_lib_1800.classOf, hdelta]
  have hz : z = PEqualNP.Outside.L_lib_1800.zOf σ F := by
    simp only [z, PEqualNP.Outside.L_lib_1800.zOf]
    congr 1; ext x; simp [hdelta]
  have hagrees : ∀ P U, agrees P U ↔ PEqualNP.Outside.L_lib_1800.agreesOf σ P U := by
    intro P U
    simp only [agrees, PEqualNP.Outside.L_lib_1800.agreesOf, himg, hinter_n]
    rfl
  have hexact : ∀ P, exactOn P ↔ PEqualNP.Outside.L_lib_1800.exactOnOf σ F P := by
    intro P
    simp only [exactOn, PEqualNP.Outside.L_lib_1800.exactOnOf, hagrees, hinter_s]
    rfl
  refine ⟨?_, ?_⟩
  · intro P hex
    rw [hz]
    exact PEqualNP.Outside.L_lib_1800.part1 hF ((hexact P).mp hex)
  · dsimp only [R, cost]
    simp only [hexact, hdirs, hclass, hz]
    exact PEqualNP.Outside.L_lib_1800.part2 hs htrans hn hF
