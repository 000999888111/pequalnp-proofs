import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_3171

private abbrev K := ZMod 2
private abbrev X (r : ℕ) := Fin r → K

private def bit : Bool ≃ K where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

private lemma bit_xor (a b : Bool) : bit (Bool.xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private lemma bit_false : bit false = 0 := by decide

private def word (r : ℕ) : (Fin r → Bool) ≃ X r :=
  Equiv.piCongrRight fun _ => bit

private def pair {r : ℕ} (π : Equiv.Perm (Fin r)) : X r →ₗ[K] X r →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => ∑ i, x i * y (π i))
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, Finset.mul_sum])

private lemma pair_apply {r : ℕ} (π : Equiv.Perm (Fin r)) (x y : X r) :
    pair π x y = ∑ i, x i * y (π i) := rfl

private lemma bit_dot {r : ℕ} (π : Equiv.Perm (Fin r)) (x y : Fin r → Bool) :
    bit (decide ((Finset.univ.filter
      (fun i => x i = true ∧ y (π i) = true)).card % 2 = 1)) =
    pair π (word r x) (word r y) := by
  classical
  let n := (Finset.univ.filter (fun i => x i = true ∧ y (π i) = true)).card
  have h : pair π (word r x) (word r y) = (n : K) := by
    rw [pair_apply]
    change (∑ i, bit (x i) * bit (y (π i))) = (n : K)
    have hn : n = ∑ i : Fin r, if x i = true ∧ y (π i) = true then 1 else 0 := by
      simp [n]
    rw [hn, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> cases y (π i) <;> decide
  rw [h]
  change bit (decide (n % 2 = 1)) = (n : K)
  by_cases hn : n % 2 = 1
  · have hz : (n : K) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' n 1 2).2 hn
    simp [hn, hz, bit]
  · have hm : n % 2 = 0 := by omega
    have hz : (n : K) = 0 := by
      exact (ZMod.natCast_eq_natCast_iff' n 0 2).2 hm
    simp [hn, hz, bit]

private def edge {r : ℕ} (e : Fin r × Fin r) : X r →ₗ[K] K where
  toFun x := x e.1 - x e.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp [mul_sub]

private lemma edge_zero {r : ℕ} (e : Fin r × Fin r) (x : X r) :
    edge e x = 0 ↔ x e.1 = x e.2 := sub_eq_zero

private lemma pair_swap {r : ℕ} (i j : Fin r) (x y : X r) :
    pair (Equiv.swap i j) x y =
      pair 1 x y - edge (i, j) x * edge (i, j) y := by
  classical
  by_cases hij : i = j
  · subst j
    simp [edge, pair_apply]
  have hi : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin r)).erase i := by simp [Ne.symm hij]
  simp only [pair_apply, Equiv.Perm.one_apply]
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj]
  nth_rw 1 [← Finset.sum_erase_add _ (fun k => x k * y k) hi]
  rw [← Finset.sum_erase_add _ (fun k => x k * y k) hj]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hs : (∑ k ∈ ((Finset.univ : Finset (Fin r)).erase i).erase j,
      x k * y (Equiv.swap i j k)) =
      ∑ k ∈ ((Finset.univ : Finset (Fin r)).erase i).erase j, x k * y k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2)
      (Finset.ne_of_mem_erase hk)]
  rw [hs]
  change _ = _ - (x i - x j) * (y i - y j)
  ring


private lemma restricted_ranks {A B : Type} [AddCommGroup A] [Module K A]
    [Module.Finite K A] [AddCommGroup B] [Module K B] [Module.Finite K B]
    (F : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (LinearMap.range F.flip) = Module.finrank K (LinearMap.range F) := by
  have h : F.flip = F.dualMap.comp (Module.evalEquiv K B).toLinearMap := rfl
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

private lemma exact_dimension {A : Type} [AddCommGroup A] [Module K A] [Module.Finite K A]
    {d : ℕ} (h : d ≤ Module.finrank K A) :
    ∃ S : Submodule K A, Module.finrank K S = d := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨Submodule.span K (Set.range f),
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm.trans (Fintype.card_fin d)⟩

private lemma map_subtype_rank {A : Type} [AddCommGroup A] [Module K A]
    (U : Submodule K A) (V : Submodule K U) :
    Module.finrank K (V.map U.subtype) = Module.finrank K V :=
  (Submodule.equivMapOfInjective _ U.injective_subtype V).finrank_eq.symm

private lemma pair_budget {A B : Type} [AddCommGroup A] [Module K A]
    [Module.Finite K A] [AddCommGroup B] [Module K B] [Module.Finite K B]
    (F : A →ₗ[K] B →ₗ[K] K) (m n : ℕ) :
    (∃ (U : Submodule K A) (V : Submodule K B),
      m ≤ Module.finrank K U ∧ n ≤ Module.finrank K V ∧
        ∀ u ∈ U, ∀ v ∈ V, F u v = 0) ↔
    m ≤ Module.finrank K A ∧ n ≤ Module.finrank K B ∧
      m + n ≤ Module.finrank K (LinearMap.ker F) + Module.finrank K B := by
  constructor
  · rintro ⟨U, V, hm, hn, hUV⟩
    let T := F.comp U.subtype
    have hV : V ≤ LinearMap.ker T.flip := by
      intro v hv
      apply LinearMap.mem_ker.2
      ext u
      exact hUV u u.property v hv
    have hk : Module.finrank K (LinearMap.ker T) ≤ Module.finrank K (LinearMap.ker F) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (U.subtype.comp (LinearMap.ker T).subtype).codRestrict (LinearMap.ker F)
          (fun x => x.property))
        (by
          intro x y h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : LinearMap.ker F => (z : A)) h)
    have hv := Submodule.finrank_mono hV
    have hu := T.finrank_range_add_finrank_ker
    have hb := T.flip.finrank_range_add_finrank_ker
    rw [restricted_ranks T] at hb
    refine ⟨hm.trans (Submodule.finrank_le U), hn.trans (Submodule.finrank_le V), ?_⟩
    omega
  · rintro ⟨hm, hn, hmn⟩
    let R := LinearMap.ker F
    change m + n ≤ Module.finrank K R + Module.finrank K B at hmn
    obtain ⟨C, hC⟩ := R.exists_isCompl
    have hc := Submodule.finrank_add_eq_of_isCompl hC
    obtain ⟨S, hS⟩ := exact_dimension
      (A := C) (d := m - Module.finrank K R) (by omega)
    let P := S.map C.subtype
    have hp : Module.finrank K P = m - Module.finrank K R :=
      (map_subtype_rank C S).trans hS
    have hP : P ≤ C := C.map_subtype_le S
    let U := R ⊔ P
    have hdis : Disjoint R P := hC.disjoint.mono_right hP
    have hu : Module.finrank K U = Module.finrank K R + Module.finrank K P := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq R P
      rw [hdis.eq_bot, finrank_bot, add_zero] at h
      exact h
    let T := F.comp U.subtype
    let V := LinearMap.ker T.flip
    have hr : Module.finrank K (LinearMap.ker T) = Module.finrank K R :=
      (Submodule.comapSubtypeEquivOfLe (show R ≤ U from le_sup_left)).finrank_eq
    have ht := T.finrank_range_add_finrank_ker
    have hv := T.flip.finrank_range_add_finrank_ker
    rw [restricted_ranks T] at hv
    change _ + Module.finrank K V = _ at hv
    refine ⟨U, V, by omega, by omega, ?_⟩
    intro u hu' v hv'
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 hv') ⟨u, hu'⟩


private def diffs {r : ℕ} {a : ℕ} (f : X r → Fin a) : Submodule K (X r) :=
  Submodule.span K {z | ∃ x x', f x = f x' ∧ z = x - x'}

private lemma budget_of_diffs {r a : ℕ} (f : X r → Fin (2^a)) :
    r - a ≤ Module.finrank K (diffs f) := by
  classical
  let U := diffs f
  have hs := U.mkQ_surjective
  let rep := Function.surjInv hs
  have hre : Function.RightInverse rep U.mkQ := Function.rightInverse_surjInv hs
  have hi : Function.Injective (f ∘ rep) := by
    intro x y h
    have hh : rep x - rep y ∈ U := Submodule.subset_span ⟨_, _, h, rfl⟩
    have he : U.mkQ (rep x) = U.mkQ (rep y) := (Submodule.Quotient.eq U).2 hh
    simpa only [hre x, hre y] using he
  let _ : Fintype (X r ⧸ U) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective _ hi
  rw [Module.card_eq_pow_finrank (K := K), ZMod.card, Fintype.card_fin,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  have hr := U.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  change r - a ≤ Module.finrank K U
  omega

private lemma labels {r a : ℕ} (U : Submodule K (X r))
    (h : r - a ≤ Module.finrank K U) :
    ∃ f : X r → Fin (2^a), ∀ x x', f x = f x' → x - x' ∈ U := by
  classical
  let _ : Fintype (X r ⧸ U) := Fintype.ofFinite _
  have hr := U.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  have hc : Fintype.card (X r ⧸ U) ≤ 2^a := by
    rw [Module.card_eq_pow_finrank (K := K), ZMod.card,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    omega
  let e := (Fintype.equivFin (X r ⧸ U)).toEmbedding.trans (Fin.castLEEmb hc)
  exact ⟨e ∘ U.mkQ, fun x x' h => (Submodule.Quotient.eq U).1 (e.injective h)⟩

private def Orth {r : ℕ} (π : Equiv.Perm (Fin r))
    (U V : Submodule K (X r)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, pair π u v = 0

private lemma rectangle {r a b : ℕ} {π : Equiv.Perm (Fin r)}
    {f : X r → Fin a} {g : X r → Fin b} {p : X r → Fin b → K}
    {q : X r → Fin a → K}
    (h : ∀ x y, p x (g y) + q y (f x) = pair π x y) :
    Orth π (diffs f) (diffs g) := by
  have hz : ∀ x x' y y', f x = f x' → g y = g y' →
      pair π (x - x') (y - y') = 0 := by
    intro x x' y y' hx hy
    simp only [map_sub, LinearMap.sub_apply]
    rw [← h x y, ← h x y', ← h x' y, ← h x' y', hx, hy]
    abel
  intro u hu v hv
  have hu' : diffs f ≤ LinearMap.ker ((pair π).flip v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, x', hx, rfl⟩
    apply LinearMap.mem_ker.2
    change pair π (x - x') v = 0
    have hv' : diffs g ≤ LinearMap.ker (pair π (x - x')) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, y', hy, rfl⟩
      exact LinearMap.mem_ker.2 (hz x x' y y' hx hy)
    exact LinearMap.mem_ker.1 (hv' hv)
  exact LinearMap.mem_ker.1 (hu' hu)

private def Protocol {r : ℕ} (M : Equiv.Perm (Fin r) → Prop) (a b : ℕ) : Prop :=
  ∃ (f : X r → Fin (2^a)) (g : X r → Fin (2^b))
    (p : Equiv.Perm (Fin r) → X r → Fin (2^b) → K)
    (q : Equiv.Perm (Fin r) → X r → Fin (2^a) → K),
    ∀ π, M π → ∀ x y, p π x (g y) + q π y (f x) = pair π x y

private lemma protocol_iff {r : ℕ} (M : Equiv.Perm (Fin r) → Prop) (a b : ℕ) :
    Protocol M a b ↔
    ∃ (U V : Submodule K (X r)), r - a ≤ Module.finrank K U ∧
      r - b ≤ Module.finrank K V ∧ ∀ π, M π → Orth π U V := by
  classical
  constructor
  · rintro ⟨f, g, p, q, h⟩
    exact ⟨diffs f, diffs g, budget_of_diffs f, budget_of_diffs g,
      fun π hπ => rectangle (h π hπ)⟩
  · rintro ⟨U, V, hu, hv, h⟩
    obtain ⟨f, hf⟩ := labels U hu
    obtain ⟨g, hg⟩ := labels V hv
    let xf := Function.invFun f
    let yg := Function.invFun g
    refine ⟨f, g, fun π x j => pair π x (yg j),
      fun π y i => pair π (xf i) (y - yg (g y)), ?_⟩
    intro π hπ x y
    have hx : x - xf (f x) ∈ U := hf _ _ (Function.apply_invFun_apply (f := f) (a := x)).symm
    have hy : y - yg (g y) ∈ V := hg _ _ (Function.apply_invFun_apply (f := g) (a := y)).symm
    have hz := h π hπ _ hx _ hy
    simp only [map_sub, LinearMap.sub_apply] at hz ⊢
    linear_combination -hz


private def flatSpace {r : ℕ} (D : Finset (Fin r × Fin r)) : Submodule K (X r) :=
  ⨅ e ∈ D, LinearMap.ker (edge e)

private lemma mem_flatSpace {r : ℕ} (D : Finset (Fin r × Fin r)) (x : X r) :
    x ∈ flatSpace D ↔ ∀ e ∈ D, x e.1 = x e.2 := by
  simp [flatSpace, LinearMap.mem_ker, edge_zero]

private def Menu {r : ℕ} (G : Finset (Fin r × Fin r)) (π : Equiv.Perm (Fin r)) : Prop :=
  π = 1 ∨ ∃ e ∈ G, π = Equiv.swap e.1 e.2

private lemma assign_edges {r : ℕ} (G : Finset (Fin r × Fin r))
    (U V : Submodule K (X r)) :
    (∀ π, Menu G π → Orth π U V) ↔
      ∃ D ⊆ G, U ≤ flatSpace D ∧ V ≤ flatSpace (G \ D) ∧ Orth 1 U V := by
  classical
  constructor
  · intro h
    have hid := h 1 (Or.inl rfl)
    let D := G.filter fun e => U ≤ LinearMap.ker (edge e)
    refine ⟨D, Finset.filter_subset _ _, ?_, ?_, hid⟩
    · intro u hu
      apply (mem_flatSpace D u).2
      intro e he
      exact (edge_zero e u).1 (LinearMap.mem_ker.1 ((Finset.mem_filter.1 he).2 hu))
    · intro v hv
      apply (mem_flatSpace (G \ D) v).2
      intro e he
      obtain ⟨heG, heD⟩ := Finset.mem_sdiff.1 he
      have hU : ¬ U ≤ LinearMap.ker (edge e) := fun hU =>
        heD (Finset.mem_filter.2 ⟨heG, hU⟩)
      obtain ⟨u, hu, hu0⟩ := Set.not_subset.1 hU
      have huv := h (Equiv.swap e.1 e.2) (Or.inr ⟨e, heG, rfl⟩) u hu v hv
      rw [pair_swap, hid u hu v hv, zero_sub, neg_eq_zero] at huv
      exact (edge_zero e v).1 ((mul_eq_zero.1 huv).resolve_left
        (fun hz => hu0 (LinearMap.mem_ker.2 hz)))
  · rintro ⟨D, _, hU, hV, hid⟩ π (rfl | ⟨e, he, rfl⟩)
    · exact hid
    · intro u hu v hv
      rw [pair_swap, hid u hu v hv, zero_sub, neg_eq_zero]
      by_cases heD : e ∈ D
      · exact mul_eq_zero.2 (Or.inl ((edge_zero e u).2 ((mem_flatSpace D u).1 (hU hu) e heD)))
      · exact mul_eq_zero.2 (Or.inr ((edge_zero e v).2
          ((mem_flatSpace (G \ D) v).1 (hV hv) e (Finset.mem_sdiff.2 ⟨he, heD⟩))))

private def onSpaces {r : ℕ} (A B : Submodule K (X r)) : A →ₗ[K] B →ₗ[K] K :=
  (pair (1 : Equiv.Perm (Fin r))).compl₁₂ A.subtype B.subtype

private def radical {r : ℕ} (A B : Submodule K (X r)) : Submodule K (X r) :=
  (LinearMap.ker (onSpaces A B)).map A.subtype

private lemma mem_radical {r : ℕ} (A B : Submodule K (X r)) (x : X r) :
    x ∈ radical A B ↔ x ∈ A ∧ ∀ y ∈ B, pair 1 x y = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, fun y hy => LinearMap.congr_fun (LinearMap.mem_ker.1 hu) ⟨y, hy⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, LinearMap.mem_ker.2 ?_, rfl⟩
    ext y
    exact h y y.property

private lemma ambient_budget {r : ℕ} (A B : Submodule K (X r)) (m n : ℕ) :
    (∃ (U V : Submodule K (X r)), U ≤ A ∧ V ≤ B ∧
      m ≤ Module.finrank K U ∧ n ≤ Module.finrank K V ∧ Orth 1 U V) ↔
    m ≤ Module.finrank K A ∧ n ≤ Module.finrank K B ∧
      m + n ≤ Module.finrank K (radical A B) + Module.finrank K B := by
  rw [radical, map_subtype_rank, ← pair_budget (onSpaces A B) m n]
  constructor
  · rintro ⟨U, V, hU, hV, hm, hn, h⟩
    refine ⟨U.comap A.subtype, V.comap B.subtype, ?_, ?_,
      fun u hu v hv => h u hu v hv⟩
    · exact hm.trans_eq (Submodule.comapSubtypeEquivOfLe hU).finrank_eq.symm
    · exact hn.trans_eq (Submodule.comapSubtypeEquivOfLe hV).finrank_eq.symm
  · rintro ⟨U, V, hm, hn, h⟩
    refine ⟨U.map A.subtype, V.map B.subtype, A.map_subtype_le U, B.map_subtype_le V,
      hm.trans_eq (map_subtype_rank A U).symm, hn.trans_eq (map_subtype_rank B V).symm, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact h u hu v hv


private noncomputable def postedDot {r : ℕ} (x y : Fin r → Bool) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  decide (((Finset.univ.filter (fun k : Fin r => x k = true ∧ y k = true)).card % 2) = 1)

private lemma postedDot_pair {r : ℕ} (π : Equiv.Perm (Fin r)) (x y : Fin r → Bool) :
    bit (postedDot x (fun i => y (π i))) = pair π (word r x) (word r y) := by
  classical
  convert bit_dot π x y using 2
  simp only [postedDot]

private noncomputable def postedFlat {r : ℕ} (D : Finset (Fin r × Fin r)) : Finset (Fin r → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun x : Fin r → Bool => ∀ e ∈ D, x e.1 = x e.2)

private noncomputable def postedRadical {r : ℕ} (A B : Finset (Fin r → Bool)) : Finset (Fin r → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  A.filter (fun x => ∀ y ∈ B, postedDot x y = false)

private lemma mem_postedFlat {r : ℕ} (D : Finset (Fin r × Fin r)) (x : Fin r → Bool) :
    x ∈ postedFlat D ↔ word r x ∈ flatSpace D := by
  classical
  rw [mem_flatSpace]
  simp only [postedFlat, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun e => forall_congr' fun _ => bit.injective.eq_iff.symm

private lemma mem_postedRadical {r : ℕ} (D E : Finset (Fin r × Fin r)) (x : Fin r → Bool) :
    x ∈ postedRadical (postedFlat D) (postedFlat E) ↔
      word r x ∈ radical (flatSpace D) (flatSpace E) := by
  classical
  rw [mem_radical]
  simp only [postedRadical, Finset.mem_filter, mem_postedFlat]
  refine and_congr_right fun _ => ?_
  have hd : ∀ y : Fin r → Bool, postedDot x y = false ↔ pair 1 (word r x) (word r y) = 0 := by
    intro y
    rw [← bit.injective.eq_iff, bit_false, ← postedDot_pair 1 x y]
    rfl
  simp only [hd]
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := (word r).surjective y
    exact h z hy
  · intro h y hy
    exact h (word r y) hy

private lemma card_subspace {r : ℕ} (s : Finset (Fin r → Bool)) (U : Submodule K (X r))
    (h : ∀ x, x ∈ s ↔ word r x ∈ U) :
    s.card = 2 ^ Module.finrank K U := by
  classical
  have e : s ≃ U := Equiv.subtypeEquiv (word r) h
  let _ : Fintype U := Fintype.ofFinite U
  calc
    s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ = Fintype.card U := Fintype.card_congr e
    _ = 2 ^ Module.finrank K U := by rw [Module.card_eq_pow_finrank (K := K), ZMod.card]

private lemma card_budget {r a b : ℕ} (D E : Finset (Fin r × Fin r)) :
    (2^r ≤ 2^a * (postedFlat D).card ∧ 2^r ≤ 2^b * (postedFlat E).card ∧
      2^(2*r) ≤ 2^(a+b) * (postedRadical (postedFlat D) (postedFlat E)).card *
        (postedFlat E).card) ↔
    ((r-a) ≤ Module.finrank K (flatSpace D) ∧ (r-b) ≤ Module.finrank K (flatSpace E) ∧
      (r-a) + (r-b) ≤ Module.finrank K (radical (flatSpace D) (flatSpace E)) +
        Module.finrank K (flatSpace E)) := by
  rw [card_subspace _ _ (mem_postedFlat D), card_subspace _ _ (mem_postedFlat E),
    card_subspace _ _ (mem_postedRadical D E)]
  simp only [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  let F := onSpaces (flatSpace D) (flatSpace E)
  have hr := F.finrank_range_add_finrank_ker
  have hker : Module.finrank K (radical (flatSpace D) (flatSpace E)) =
      Module.finrank K (LinearMap.ker F) := map_subtype_rank _ _
  have hdim := Submodule.finrank_le (LinearMap.range F)
  rw [Subspace.dual_finrank_eq] at hdim
  omega

private noncomputable def postedSDiff {r : ℕ}
    (G D : Finset (Fin r × Fin r)) : Finset (Fin r × Fin r) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  G \ D

private lemma postedSDiff_eq {r : ℕ} (G D : Finset (Fin r × Fin r)) :
    postedSDiff G D = G \ D := by
  ext e
  simp only [postedSDiff, Finset.mem_sdiff]

private lemma protocol_budgets {r : ℕ} (G : Finset (Fin r × Fin r)) (a b : ℕ) :
    Protocol (Menu G) a b ↔
      ∃ D ⊆ G,
        2^r ≤ 2^a * (postedFlat D).card ∧ 2^r ≤ 2^b * (postedFlat (postedSDiff G D)).card ∧
        2^(2*r) ≤ 2^(a+b) *
          (postedRadical (postedFlat D) (postedFlat (postedSDiff G D))).card * (postedFlat (postedSDiff G D)).card := by
  simp only [postedSDiff_eq]
  rw [protocol_iff]
  constructor
  · rintro ⟨U, V, hm, hn, h⟩
    obtain ⟨D, hD, hU, hV, hid⟩ := (assign_edges G U V).1 h
    exact ⟨D, hD, (card_budget D (G \ D)).2
      ((ambient_budget _ _ _ _).1 ⟨U, V, hU, hV, hm, hn, hid⟩)⟩
  · rintro ⟨D, hD, h⟩
    obtain ⟨U, V, hU, hV, hm, hn, hid⟩ := (ambient_budget _ _ _ _).2
      ((card_budget D (G \ D)).1 h)
    exact ⟨U, V, hm, hn, (assign_edges G U V).2 ⟨D, hD, hU, hV, hid⟩⟩

end PEqualNP.Outside.L_lib_3171

open PEqualNP.Outside.L_lib_3171

theorem PEqualNP.Outside.L_lib_3171 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r : ℕ, let I := Fin r
    let W := I → Bool
    let dot := fun (x y : W) => decide
      (((Finset.univ.filter (fun k : I => x k = true ∧ y k = true)).card % 2) = 1)
    let flat := fun (D : Finset (I × I)) =>
      Finset.univ.filter (fun x : W => ∀ e ∈ D, x e.1 = x e.2)
    ∀ (G : Finset (I × I)) (a b : ℕ),
      let menu := (Finset.univ : Finset (Equiv.Perm I)).filter (fun π =>
        π = 1 ∨ ∃ e ∈ G, π = Equiv.swap e.1 e.2)
      (∃ (left : W → Fin (2^a)) (right : W → Fin (2^b))
         (p : Equiv.Perm I → W → Fin (2^b) → Bool)
         (q : Equiv.Perm I → W → Fin (2^a) → Bool),
         ∀ π ∈ menu, ∀ x y, Bool.xor (p π x (right y)) (q π y (left x)) =
           dot x (fun i => y (π i))) ↔
      ∃ D ⊆ G, let A := flat D
               let B := flat (G \ D)
               let R := A.filter (fun x => ∀ y ∈ B, dot x y = false)
               2^r ≤ 2^a*A.card ∧ 2^r ≤ 2^b*B.card ∧
                 2^(2*r) ≤ 2^(a+b)*R.card*B.card := by
  classical
  intro r
  dsimp only
  intro G a b
  refine Iff.trans ?_ (protocol_budgets G a b)
  have menu_mem (π : Equiv.Perm (Fin r)) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      π ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))).filter
        (fun p => p = 1 ∨ ∃ e ∈ G, p = Equiv.swap e.1 e.2) ↔ Menu G π := by
    have hs (i j : Fin r) :
        @Equiv.swap _ (fun a b => Classical.propDecidable (a = b)) i j = Equiv.swap i j :=
      congrArg (fun d => @Equiv.swap (Fin r) d i j) (Subsingleton.elim _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Menu, hs]
  constructor
  · rintro ⟨left, right, p, q, h⟩
    refine ⟨left ∘ (word r).symm, right ∘ (word r).symm,
      fun π x j => bit (p π ((word r).symm x) j),
      fun π y i => bit (q π ((word r).symm y) i), ?_⟩
    intro π hπ x y
    have hm := (menu_mem π).2 hπ
    have hp := h π hm ((word r).symm x) ((word r).symm y)
    change Bool.xor
      (p π ((word r).symm x) (right ((word r).symm y)))
      (q π ((word r).symm y) (left ((word r).symm x))) =
      postedDot ((word r).symm x) (fun i => (word r).symm y (π i)) at hp
    have hb := congrArg bit hp
    rw [bit_xor, postedDot_pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
    exact hb
  · rintro ⟨left, right, p, q, h⟩
    refine ⟨left ∘ word r, right ∘ word r, fun π x j => bit.symm (p π (word r x) j),
      fun π y i => bit.symm (q π (word r y) i), ?_⟩
    intro π hπ x y
    have hm := (menu_mem π).1 hπ
    apply bit.injective
    change bit (Bool.xor
      (bit.symm (p π (word r x) (right (word r y))))
      (bit.symm (q π (word r y) (left (word r x))))) =
        bit (postedDot x (fun i => y (π i)))
    rw [bit_xor, postedDot_pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h π hm (word r x) (word r y)
