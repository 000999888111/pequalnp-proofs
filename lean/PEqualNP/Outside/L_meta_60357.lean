import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60357

namespace P2

private abbrev Idx (d : ℕ) := Unit ⊕ Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2}

private theorem card_lt_pairs (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = Nat.choose d 2 := by
  classical
  let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let S' : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  let D : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 = p.2)
  have hcardS : Fintype.card {p : Fin d × Fin d // p.1 < p.2} = S.card := by
    rw [Fintype.card_subtype]
  have hSS' : S.card = S'.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hD : D.card = d := by
    have hbij : D.card = (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h (by rw [← hp1, ← hp2, h])
      · intro i _
        refine ⟨(i, i), ?_, rfl⟩
        simp [D]
    rw [hbij, Finset.card_fin]
  have hdisj1 : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisj2 : Disjoint (S ∪ S') D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, S', D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h
    · exact ne_of_lt h hp2
    · exact ne_of_gt h hp2
  have hunion : S ∪ S' ∪ D = Finset.univ := by
    ext p
    simp only [S, S', D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : S.card + S'.card + D.card = d * d := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    exact this
  rw [hcardS, Nat.choose_two_right]
  have h2 : 2 * S.card = d * (d - 1) := by
    cases d with
    | zero =>
      simp [S]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  omega

private theorem finrank_idx (d : ℕ) :
    Module.finrank (ZMod 2) (Idx d → ZMod 2) = 1 + d + Nat.choose d 2 := by
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, card_lt_pairs, add_assoc]

private theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x
  decide

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

private theorem zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ 1 + x = 0 := by
  revert x
  decide

private theorem minorSum_one_eq (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
    H (0, 0) (0, 0) + H (0, 1) (0, 1) +
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
  let J0 : Finset (Fin 1 × Fin 2) := {(0, 0)}
  let J1 : Finset (Fin 1 × Fin 2) := {(0, 1)}
  let J01 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) = {J0, J1, J01} := by
    decide
  rw [hfilt]
  have h01 : J0 ≠ J1 := by decide
  have h02 : J0 ≠ J01 := by decide
  have h12 : J1 ≠ J01 := by decide
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hd0 : Matrix.det (Matrix.submatrix H (fun i : ↥J0 => i.val) (fun j : ↥J0 => j.val)) =
      H (0, 0) (0, 0) := by
    let e0 : ↥J0 ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨(0, 0), by simp [J0]⟩
        left_inv := fun ⟨x, hx⟩ => by
          simp only [J0, Finset.mem_singleton] at hx
          exact Subtype.ext hx.symm
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e0, Matrix.det_fin_one]
    rfl
  have hd1 : Matrix.det (Matrix.submatrix H (fun i : ↥J1 => i.val) (fun j : ↥J1 => j.val)) =
      H (0, 1) (0, 1) := by
    let e1 : ↥J1 ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨(0, 1), by simp [J1]⟩
        left_inv := fun ⟨x, hx⟩ => by
          simp only [J1, Finset.mem_singleton] at hx
          exact Subtype.ext hx.symm
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
    rfl
  have hd01 : Matrix.det (Matrix.submatrix H (fun i : ↥J01 => i.val) (fun j : ↥J01 => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let e01 : ↥J01 ≃ Fin 2 :=
      { toFun := fun x => x.val.2
        invFun := fun i => ⟨(0, i), by fin_cases i <;> simp [J01]⟩
        left_inv := fun ⟨⟨a, b⟩, hx⟩ => by
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha
          rfl
        right_inv := fun i => rfl }
    rw [← Matrix.det_reindex_self e01, Matrix.det_fin_two]
    have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
    rw [hsub]
    rfl
  rw [hd0, hd1, hd01]
  ring

private theorem minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    H (0, 0) (0, 0) + H (0, 1) (0, 1) +
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0 := by
  constructor
  · rintro ⟨U, hU, hne⟩
    have hUeq : U = {0} := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      rcases hU with ⟨y, hy⟩
      have hy0 : y = 0 := Subsingleton.elim y 0
      subst hy0
      simp [hy]
    rw [hUeq, minorSum_one_eq] at hne
    exact hne
  · intro hne
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_⟩
    rw [minorSum_one_eq]
    exact hne

private theorem double_sum_expand {d : ℕ} (a b c : Fin d → ZMod 2) :
    (∑ r : Fin d, a r * c r) * (∑ s : Fin d, b s * c s) =
      (∑ r : Fin d, (a r * b r) * c r) +
      (∑ p : {p : Fin d × Fin d // p.1 < p.2},
        (a p.val.1 * b p.val.2 + a p.val.2 * b p.val.1) * (c p.val.1 * c p.val.2)) := by
  classical
  rw [Finset.sum_mul_sum]
  have hprod : (∑ r : Fin d, ∑ s : Fin d, (a r * c r) * (b s * c s)) =
      ∑ p : Fin d × Fin d, (a p.1 * b p.2) * (c p.1 * c p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hprod]
  let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let S' : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  let D : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 = p.2)
  have hdisj1 : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisj2 : Disjoint (S ∪ S') D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, S', D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h
    · exact ne_of_lt h hp2
    · exact ne_of_gt h hp2
  have hunion : S ∪ S' ∪ D = Finset.univ := by
    ext p
    simp only [S, S', D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hD : ∑ p ∈ D, (a p.1 * b p.2) * (c p.1 * c p.2) = ∑ r : Fin d, (a r * b r) * c r := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Prod.ext h (by rw [← hp1, ← hp2, h])
    · intro r _
      refine ⟨(r, r), ?_, rfl⟩
      simp [D]
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, zmod2_mul_self]
  have hS' : ∑ p ∈ S', (a p.1 * b p.2) * (c p.1 * c p.2) =
      ∑ p ∈ S, (a p.2 * b p.1) * (c p.1 * c p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      ring
  have hSsub : ∑ p : {p : Fin d × Fin d // p.1 < p.2},
      (a p.val.1 * b p.val.2 + a p.val.2 * b p.val.1) * (c p.val.1 * c p.val.2) =
      ∑ p ∈ S, ((a p.1 * b p.2) * (c p.1 * c p.2) + (a p.2 * b p.1) * (c p.1 * c p.2)) := by
    refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
    · intro p _; simp [S, p.property]
    · intro p1 _ p2 _ h; exact Subtype.ext h
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
    · intro p _; ring
  rw [hD, hS', hSsub, Finset.sum_add_distrib]
  ring

private noncomputable def coord {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W) (z : K) :
    Fin d → ZMod 2 := by
  classical
  exact if hz : z⁻¹ ∈ W then e.repr ⟨z⁻¹, hz⟩ else 0

private theorem sum_coord_smul {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W)
    {z : K} (hz : z⁻¹ ∈ W) :
    ∑ r : Fin d, coord W e z r • (e r : K) = z⁻¹ := by
  classical
  have hrepr : ∑ r : Fin d, (e.repr ⟨z⁻¹, hz⟩ r) • e r = ⟨z⁻¹, hz⟩ := e.sum_repr ⟨z⁻¹, hz⟩
  have hval := congrArg Subtype.val hrepr
  simp only [Submodule.coe_sum, SetLike.val_smul] at hval
  simpa [coord, hz] using hval

private noncomputable def lift {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W) (z : K) :
    Idx d → ZMod 2
  | Sum.inl () => 1
  | Sum.inr (Sum.inl r) => coord W e z r
  | Sum.inr (Sum.inr ⟨(r, s), _⟩) => coord W e z r * coord W e z s

private noncomputable def phiOf {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W)
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    (Idx d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  let α : Fin 2 → Fin 2 → Fin d → ZMod 2 := fun a b r => f (0, a) ((e r : K) * u (0, b))
  let w : Idx d → ZMod 2 := fun i =>
    match i with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl r) => α 0 0 r + α 1 1 r + α 0 0 r * α 1 1 r + α 0 1 r * α 1 0 r
    | Sum.inr (Sum.inr ⟨(r, s), _⟩) =>
        α 0 0 r * α 1 1 s + α 0 0 s * α 1 1 r + α 0 1 r * α 1 0 s + α 0 1 s * α 1 0 r
  { toFun := fun v => ∑ i : Idx d, w i * v i
    map_add' := fun v1 v2 => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring }

private theorem phiOf_ne_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W)
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    phiOf W e u f ≠ 0 := by
  classical
  intro h0
  have hv := congrArg (fun g => g (Pi.single (Sum.inl ()) (1 : ZMod 2))) h0
  simp only [LinearMap.zero_apply, phiOf, LinearMap.coe_mk, AddHom.coe_mk] at hv
  rw [Finset.sum_eq_single (Sum.inl ())] at hv
  · simp at hv
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem phiOf_lift {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) {d : ℕ} (e : Module.Basis (Fin d) (ZMod 2) W)
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
    {z : K} (hz : z⁻¹ ∈ W) :
    phiOf W e u f (lift W e z) =
      1 + (f (0, 0) (z⁻¹ * u (0, 0)) + f (0, 1) (z⁻¹ * u (0, 1)) +
           f (0, 0) (z⁻¹ * u (0, 0)) * f (0, 1) (z⁻¹ * u (0, 1)) +
           f (0, 0) (z⁻¹ * u (0, 1)) * f (0, 1) (z⁻¹ * u (0, 0))) := by
  let α : Fin 2 → Fin 2 → Fin d → ZMod 2 := fun a b r => f (0, a) ((e r : K) * u (0, b))
  let c : Fin d → ZMod 2 := coord W e z
  have hH : ∀ a b : Fin 2, f (0, a) (z⁻¹ * u (0, b)) = ∑ r : Fin d, α a b r * c r := by
    intro a b
    have hinv := sum_coord_smul W e hz
    rw [← hinv, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  rw [hH 0 0, hH 1 1, hH 0 1, hH 1 0]
  rw [double_sum_expand (α 0 0) (α 1 1) c, double_sum_expand (α 0 1) (α 1 0) c]
  simp only [phiOf, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [lift, mul_one]
  have hlin : (∑ r : Fin d, (α 0 0 r + α 1 1 r + α 0 0 r * α 1 1 r + α 0 1 r * α 1 0 r) * c r) =
      (∑ r : Fin d, α 0 0 r * c r) + (∑ r : Fin d, α 1 1 r * c r) +
      (∑ r : Fin d, (α 0 0 r * α 1 1 r) * c r) + (∑ r : Fin d, (α 0 1 r * α 1 0 r) * c r) := by
    simp only [add_mul, Finset.sum_add_distrib]
  have hquad : (∑ p : {p : Fin d × Fin d // p.1 < p.2},
        (α 0 0 p.val.1 * α 1 1 p.val.2 + α 0 0 p.val.2 * α 1 1 p.val.1 +
         α 0 1 p.val.1 * α 1 0 p.val.2 + α 0 1 p.val.2 * α 1 0 p.val.1) *
        (c p.val.1 * c p.val.2)) =
      (∑ p : {p : Fin d × Fin d // p.1 < p.2},
        (α 0 0 p.val.1 * α 1 1 p.val.2 + α 0 0 p.val.2 * α 1 1 p.val.1) *
        (c p.val.1 * c p.val.2)) +
      (∑ p : {p : Fin d × Fin d // p.1 < p.2},
        (α 0 1 p.val.1 * α 1 0 p.val.2 + α 0 1 p.val.2 * α 1 0 p.val.1) *
        (c p.val.1 * c p.val.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hlin, hquad]
  ring

private theorem finrank_ker_of_ne_zero {d : ℕ}
    (φ : (Idx d → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker φ) = d + Nat.choose d 2 := by
  have hrange_top : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hex : ∃ v, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    rcases hex with ⟨v, hv⟩
    refine ⟨(y * (φ v)⁻¹) • v, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_top, finrank_top, Module.finrank_self, finrank_idx] at hrk
  omega

theorem compress : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ Z : Finset K, (0 : K) ∉ Z →
    let d := Module.finrank F (Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K)))
    ∃ B : Finset K, B ⊆ Z ∧ B.card ≤ 1+d+Nat.choose d 2 ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        (serves basis bit Z → B.card ≤ d+Nat.choose d 2) ∧
        ∀ T : Finset K, (0 : K) ∉ T →
          (serves basis bit (B ∪ T) ↔ serves basis bit (Z ∪ T))) := by
  classical
  intro nonlinear depths fits F K _ _ _ _ k serves hk Z hZ d
  let W : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.image (fun z : K => z⁻¹) (↑Z : Set K))
  let e : Module.Basis (Fin d) (ZMod 2) W := Module.finBasis (ZMod 2) W
  let L : K → PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2 :=
    PEqualNP.Outside.L_meta_60357.P2.lift W e
  let S_img : Set (PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2) := L '' (↑Z : Set K)
  rcases exists_linearIndependent (ZMod 2) S_img with ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_fin : s.Finite := (Z.finite_toSet.image L).subset hs_sub
  let s_fs : Finset (PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2) := hs_fin.toFinset
  have hpre : ∀ v : PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2,
      v ∈ s_fs → ∃ z ∈ Z, L z = v := by
    intro v hv
    have hv' : v ∈ S_img := hs_sub (hs_fin.mem_toFinset.mp hv)
    rcases hv' with ⟨z, hz, rfl⟩
    exact ⟨z, Finset.mem_coe.mp hz, rfl⟩
  let pick : (PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2) → K := fun v =>
    if hv : v ∈ s_fs then (hpre v hv).choose else 0
  let B : Finset K := s_fs.image pick
  have hBZ : B ⊆ Z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    simp only [pick, hv, ↓reduceDIte]
    exact (hpre v hv).choose_spec.1
  have hLB_eq : L '' (↑B : Set K) = s := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨w, hw, rfl⟩
      simp only [pick, hw, ↓reduceDIte]
      rw [(hpre w hw).choose_spec.2]
      exact hs_fin.mem_toFinset.mp hw
    · intro hv
      have hv' : v ∈ s_fs := hs_fin.mem_toFinset.mpr hv
      refine ⟨pick v, Finset.mem_coe.mpr (Finset.mem_image_of_mem pick hv'), ?_⟩
      simp only [pick, hv', ↓reduceDIte]
      exact (hpre v hv').choose_spec.2
  have hcard_s : s_fs.card = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) := by
    have hli' : LinearIndependent (ZMod 2) (fun x : s_fs => (x : PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2)) := by
      have hcoe : (↑s_fs : Set (PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2)) = s := hs_fin.coe_toFinset
      rw [← hcoe] at hs_li
      exact hs_li
    have hfr := finrank_span_eq_card hli'
    have hrange : (Set.range fun x : s_fs => (x : PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2)) = s := by
      ext v
      simp [s_fs]
    rw [hrange, Fintype.card_coe] at hfr
    exact hfr.symm
  have hB_le_s : B.card ≤ s_fs.card := Finset.card_image_le
  have hB_bound : B.card ≤ 1 + d + Nat.choose d 2 := by
    calc B.card ≤ s_fs.card := hB_le_s
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) := hcard_s
      _ ≤ Module.finrank (ZMod 2) (PEqualNP.Outside.L_meta_60357.P2.Idx d → ZMod 2) :=
          Submodule.finrank_le _
      _ = 1 + d + Nat.choose d 2 := PEqualNP.Outside.L_meta_60357.P2.finrank_idx d
  refine ⟨B, hBZ, hB_bound, ?_⟩
  intro basis bit hbit
  have hserves_iff : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves basis bit Y ↔
        ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
          ∀ z ∈ Y,
            f (0, 0) (z⁻¹ * u (0, 0)) + f (0, 1) (z⁻¹ * u (0, 1)) +
            f (0, 0) (z⁻¹ * u (0, 0)) * f (0, 1) (z⁻¹ * u (0, 1)) +
            f (0, 0) (z⁻¹ * u (0, 1)) * f (0, 1) (z⁻¹ * u (0, 0)) ≠ 0) := by
    intro Y hY
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hk 1 Y hY
    refine h29.trans ?_
    constructor
    · rintro ⟨u, f, hf⟩
      exact ⟨u, f, fun z hz => (PEqualNP.Outside.L_meta_60357.P2.minorSum_one_iff
        (fun i j => f i (z⁻¹ * u j))).mp (hf z hz)⟩
    · rintro ⟨u, f, hf⟩
      exact ⟨u, f, fun z hz => (PEqualNP.Outside.L_meta_60357.P2.minorSum_one_iff
        (fun i j => f i (z⁻¹ * u j))).mpr (hf z hz)⟩
  constructor
  · intro hservZ
    rcases (hserves_iff Z hZ).mp hservZ with ⟨u, f, hf⟩
    let φ := PEqualNP.Outside.L_meta_60357.P2.phiOf W e u f
    have hspan_ker : Submodule.span (ZMod 2) s ≤ LinearMap.ker φ := by
      rw [hs_span, Submodule.span_le]
      rintro v ⟨z, hz, rfl⟩
      have hz' : z ∈ Z := Finset.mem_coe.mp hz
      have hzinW : z⁻¹ ∈ W := Submodule.subset_span (Set.mem_image_of_mem _ hz)
      change φ (L z) = 0
      rw [PEqualNP.Outside.L_meta_60357.P2.phiOf_lift W e u f hzinW]
      exact (PEqualNP.Outside.L_meta_60357.P2.zmod2_ne_zero_iff _).mp (hf z hz')
    calc B.card ≤ s_fs.card := hB_le_s
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) := hcard_s
      _ ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := Submodule.finrank_mono hspan_ker
      _ = d + Nat.choose d 2 :=
          PEqualNP.Outside.L_meta_60357.P2.finrank_ker_of_ne_zero φ
            (PEqualNP.Outside.L_meta_60357.P2.phiOf_ne_zero W e u f)
  · intro T hT
    have h0BT : (0 : K) ∉ B ∪ T := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hZ (hBZ h)
      · exact hT h
    have h0ZT : (0 : K) ∉ Z ∪ T := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hZ h
      · exact hT h
    constructor
    · intro hservBT
      rcases (hserves_iff (B ∪ T) h0BT).mp hservBT with ⟨u, f, hf⟩
      apply (hserves_iff (Z ∪ T) h0ZT).mpr
      refine ⟨u, f, fun z hz => ?_⟩
      rcases Finset.mem_union.mp hz with hzZ | hzT
      · let φ := PEqualNP.Outside.L_meta_60357.P2.phiOf W e u f
        have hs_ker : s ≤ (LinearMap.ker φ : Set _) := by
          rw [← hLB_eq]
          rintro v ⟨y, hy, rfl⟩
          have hyB : y ∈ B := Finset.mem_coe.mp hy
          have hyZ : y ∈ Z := hBZ hyB
          have hyW : y⁻¹ ∈ W := Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hyZ))
          change φ (L y) = 0
          rw [PEqualNP.Outside.L_meta_60357.P2.phiOf_lift W e u f hyW]
          exact (PEqualNP.Outside.L_meta_60357.P2.zmod2_ne_zero_iff _).mp
            (hf y (Finset.mem_union_left T hyB))
        have hspan_ker : Submodule.span (ZMod 2) S_img ≤ LinearMap.ker φ := by
          rw [← hs_span]
          exact Submodule.span_le.mpr hs_ker
        have hLz_ker : L z ∈ LinearMap.ker φ :=
          hspan_ker (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hzZ, rfl⟩)
        have hzinW : z⁻¹ ∈ W :=
          Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hzZ))
        have h0 : φ (L z) = 0 := hLz_ker
        rw [PEqualNP.Outside.L_meta_60357.P2.phiOf_lift W e u f hzinW] at h0
        exact (PEqualNP.Outside.L_meta_60357.P2.zmod2_ne_zero_iff _).mpr h0
      · exact hf z (Finset.mem_union_right B hzT)
    · intro hservZT
      rcases hservZT with ⟨p, T_c, hfits, hfor⟩
      exact ⟨p, T_c, hfits, fun z hz => hfor z (Finset.union_subset_union_left hBZ hz)⟩

end P2

namespace Core

abbrev V := Fin 4 → ZMod 2

abbrev detects (x : V) : Prop :=
  x 0 + x 3 + x 0 * x 3 - x 1 * x 2 ≠ 0

theorem zero_blind : ¬ detects 0 := by unfold detects; decide

def va : V := ![1,0,0,0]
def vb : V := ![0,0,0,1]
def vw : V := ![1,1,1,0]

def visible : Finset V := Finset.univ.filter (fun v => detects v)
def Na : Finset V := Finset.univ.filter (fun v => detects v ∧ detects (v + va))
def Nb : Finset V := Finset.univ.filter (fun v => detects v ∧ detects (v + vb))

theorem mem_visible (v : V) : v ∈ visible ↔ detects v := by simp [visible]
theorem mem_Na (v : V) : v ∈ Na ↔ detects v ∧ detects (v + va) := by simp [Na]
theorem mem_Nb (v : V) : v ∈ Nb ↔ detects v ∧ detects (v + vb) := by simp [Nb]

theorem card_visible : visible.card = 10 := by decide +kernel
theorem card_Na : Na.card = 6 := by decide +kernel
theorem card_Nb : Nb.card = 6 := by decide +kernel

theorem forced_a (y : V) (h : ∀ v ∈ Na, detects (v + y)) : y = 0 ∨ y = va := by
  have c : ∀ y : V, (∀ v ∈ Na, (v+y) ∈ visible) → y = 0 ∨ y = va := by decide +kernel
  exact c y (fun v hv => (mem_visible _).mpr (h v hv))

theorem forced_b (y : V) (h : ∀ v ∈ Nb, detects (v + y)) : y = 0 ∨ y = vb := by
  have c : ∀ y : V, (∀ v ∈ Nb, (v+y) ∈ visible) → y = 0 ∨ y = vb := by decide +kernel
  exact c y (fun v hv => (mem_visible _).mpr (h v hv))

theorem va_vis : detects va := by unfold detects va; decide
theorem vw_blind : ¬ detects vw := by unfold detects vw; decide
theorem vw_a : detects (vw + va) := by
  have c : (vw + va) ∈ visible := by decide +kernel
  exact (mem_visible _).mp c
theorem va_b (x : V) (hx : x = 0 ∨ x = va) : detects (va + vb + x) := by
  have c : (va + vb + 0) ∈ visible ∧ (va + vb + va) ∈ visible := by decide +kernel
  rcases hx with rfl | rfl
  · exact (mem_visible _).mp c.1
  · exact (mem_visible _).mp c.2

theorem clash (y x : V) (hy : y = 0 ∨ y = vb) (hx : x = 0 ∨ x = va)
    (h1 : detects (va + y + x)) (h2 : detects (vw + y + x)) : False := by
  have c : ¬ ((va + 0 + 0) ∈ visible ∧ (vw + 0 + 0) ∈ visible) ∧
      ¬ ((va + 0 + va) ∈ visible ∧ (vw + 0 + va) ∈ visible) ∧
      ¬ ((va + vb + 0) ∈ visible ∧ (vw + vb + 0) ∈ visible) ∧
      ¬ ((va + vb + va) ∈ visible ∧ (vw + vb + va) ∈ visible) := by decide +kernel
  rw [← mem_visible] at h1 h2
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
  · exact c.1 ⟨h1, h2⟩
  · exact c.2.1 ⟨h1, h2⟩
  · exact c.2.2.1 ⟨h1, h2⟩
  · exact c.2.2.2 ⟨h1, h2⟩

def det (n : Nat) : Bool :=
  (n % 2 + n / 8 % 2 + (n % 2) * (n / 8 % 2) + (n / 2 % 2) * (n / 4 % 2)) % 2 == 1

def dec (n : Nat) : V :=
  ![(n : ZMod 2), ((n/2 : Nat) : ZMod 2), ((n/4 : Nat) : ZMod 2), ((n/8 : Nat) : ZMod 2)]

def enc (v : V) : Nat := (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val

theorem dec_enc : ∀ v : V, enc v < 16 ∧ dec (enc v) = v := by decide +kernel

theorem det_spec : ∀ n < 16, (det n = true ↔ dec n ∈ visible) := by decide +kernel

theorem dec_xor : ∀ m < 16, ∀ n < 16, Nat.xor m n < 16 ∧ dec (Nat.xor m n) = dec m + dec n := by
  decide +kernel

def pick (c : Bool) (n : Nat) : Nat := if c then n else 0

def comb (p q s t m : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor (pick (m % 2 == 1) p) (pick (m / 2 % 2 == 1) q))
    (pick (m / 4 % 2 == 1) s)) (pick (m / 8 % 2 == 1) t)

def vl : List Nat := (List.range 16).filter det

def check : Bool :=
  vl.all fun p => vl.all fun q => vl.all fun s => !(det (Nat.xor q s)) || vl.all fun t =>
    !(det (Nat.xor p t) && det (Nat.xor (Nat.xor p q) t) && det (Nat.xor q t) &&
      det (Nat.xor (Nat.xor p s) t) && det (Nat.xor s t)) ||
    (List.range 16).all fun m => m == 0 || comb p q s t m != 0

theorem check_true : check = true := by decide +kernel

def vcomb (a b c d : V) (m : Nat) : V :=
  (if m % 2 == 1 then a else 0) + (if m / 2 % 2 == 1 then b else 0) +
    (if m / 4 % 2 == 1 then c else 0) + (if m / 8 % 2 == 1 then d else 0)

theorem basis_span : ∀ x : V, ∃ m ∈ Finset.range 16,
    x = vcomb (dec 1) (dec 3) (dec 5) (dec 8) m ∧ (m = 0 → x = 0) := by
  unfold vcomb
  decide +kernel

theorem preserve_injective (A : V →ₗ[ZMod 2] V) (hA : ∀ v, detects v → detects (A v)) :
    Function.Injective A := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  set p := enc (A (dec 1)) with hp
  set q := enc (A (dec 3)) with hq
  set s := enc (A (dec 5)) with hs
  set t := enc (A (dec 8)) with ht
  have lp : p < 16 ∧ dec p = A (dec 1) := dec_enc _
  have lq : q < 16 ∧ dec q = A (dec 3) := dec_enc _
  have ls : s < 16 ∧ dec s = A (dec 5) := dec_enc _
  have lt' : t < 16 ∧ dec t = A (dec 8) := dec_enc _
  have good : ∀ n < 16, ∀ v : V, detects v → dec n = A v → det n = true := by
    intro n hn v hv e
    rw [det_spec n hn, mem_visible, e]
    exact hA v hv
  have mem : ∀ n < 16, det n = true → n ∈ vl := fun n hn h =>
    List.mem_filter.mpr ⟨List.mem_range.mpr hn, h⟩
  have base : ∀ n ∈ [1,3,5,8,6,9,10,11,12,13], detects (dec n) := by
    intro n hn
    have c : ∀ n ∈ [1,3,5,8,6,9,10,11,12,13], dec n ∈ visible := by decide +kernel
    exact (mem_visible _).mp (c n hn)
  have two : ∀ m n k : Nat, m < 16 → n < 16 → ∀ u v : V, dec m = A u → dec n = A v →
      Nat.xor m n = k → k < 16 ∧ dec k = A (u + v) := by
    intro m n k hm hn u v e1 e2 e
    obtain ⟨h1, h2⟩ := dec_xor m hm n hn
    subst e
    exact ⟨h1, by rw [h2, e1, e2, map_add]⟩
  have sums : dec 3 + dec 5 = dec 6 ∧ dec 1 + dec 8 = dec 9 ∧ dec 1 + dec 3 + dec 8 = dec 10 ∧
      dec 3 + dec 8 = dec 11 ∧ dec 1 + dec 5 + dec 8 = dec 12 ∧ dec 5 + dec 8 = dec 13 := by
    decide +kernel
  obtain ⟨s6, s9, s10, s11, s12, s13⟩ := sums
  have g1 := good p lp.1 _ (base 1 (by simp)) lp.2
  have g3 := good q lq.1 _ (base 3 (by simp)) lq.2
  have g5 := good s ls.1 _ (base 5 (by simp)) ls.2
  have g8 := good t lt'.1 _ (base 8 (by simp)) lt'.2
  have c6 := two q s _ lq.1 ls.1 _ _ lq.2 ls.2 rfl
  have g6 := good _ c6.1 _ (base 6 (by simp)) (s6 ▸ c6.2)
  have c9 := two p t _ lp.1 lt'.1 _ _ lp.2 lt'.2 rfl
  have g9 := good _ c9.1 _ (base 9 (by simp)) (s9 ▸ c9.2)
  have cpq := two p q _ lp.1 lq.1 _ _ lp.2 lq.2 rfl
  have c10 := two _ t _ cpq.1 lt'.1 _ _ cpq.2 lt'.2 rfl
  have g10 := good _ c10.1 _ (base 10 (by simp)) (s10 ▸ c10.2)
  have c11 := two q t _ lq.1 lt'.1 _ _ lq.2 lt'.2 rfl
  have g11 := good _ c11.1 _ (base 11 (by simp)) (s11 ▸ c11.2)
  have cps := two p s _ lp.1 ls.1 _ _ lp.2 ls.2 rfl
  have c12 := two _ t _ cps.1 lt'.1 _ _ cps.2 lt'.2 rfl
  have g12 := good _ c12.1 _ (base 12 (by simp)) (s12 ▸ c12.2)
  have c13 := two s t _ ls.1 lt'.1 _ _ ls.2 lt'.2 rfl
  have g13 := good _ c13.1 _ (base 13 (by simp)) (s13 ▸ c13.2)
  obtain ⟨m, hm, hxm, hm0⟩ := basis_span x
  rw [Finset.mem_range] at hm
  apply hm0
  by_contra hne
  have h := check_true
  unfold check at h
  have h1 := List.all_eq_true.mp h p (mem p lp.1 g1)
  have h2 := List.all_eq_true.mp h1 q (mem q lq.1 g3)
  have h3 := List.all_eq_true.mp h2 s (mem s ls.1 g5)
  rw [g6] at h3
  simp only [Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 t (mem t lt'.1 g8)
  rw [g9, g10, g11, g12, g13] at h4
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h5
  have hc : comb p q s t m ≠ 0 := h5.resolve_left hne
  have pk : ∀ (c : Bool) (n : Nat) (u : V), n < 16 → dec n = A u →
      pick c n < 16 ∧ dec (pick c n) = A (if c then u else 0) := by
    intro c n u hn e
    cases c
    · refine ⟨by simp [pick], ?_⟩
      have z : dec 0 = 0 := by decide +kernel
      simp [pick, z]
    · exact ⟨by simpa [pick] using hn, by simpa [pick] using e⟩
  have k1 := pk (m % 2 == 1) p _ lp.1 lp.2
  have k2 := pk (m / 2 % 2 == 1) q _ lq.1 lq.2
  have k3 := pk (m / 4 % 2 == 1) s _ ls.1 ls.2
  have k4 := pk (m / 8 % 2 == 1) t _ lt'.1 lt'.2
  have a1 := two _ _ _ k1.1 k2.1 _ _ k1.2 k2.2 rfl
  have a2 := two _ _ _ a1.1 k3.1 _ _ a1.2 k3.2 rfl
  have a3 := two _ _ _ a2.1 k4.1 _ _ a2.2 k4.2 rfl
  have final : dec (comb p q s t m) = A x := by
    rw [hxm]
    exact a3.2
  rw [hx] at final
  have z : ∀ n < 16, dec n = 0 → n = 0 := by decide +kernel
  exact hc (z _ a3.1 final)

noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by
  unfold detects
  decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩

def Feas {K : Type} [Field K] [Algebra (ZMod 2) K] (Y : Finset K) : Prop :=
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
    ∀ z ∈ Y,
      let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) := fun i j => f i (z⁻¹ * u j)
      let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
        Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
      ∃ U : Finset (Fin 1), U.Nonempty ∧
        (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
          (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0

theorem embed_gen {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (h : 2 * Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) K) :
    ∃ (em : W →ₗ[ZMod 2] K) (g : K), Function.Injective em ∧
      Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)) := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hdim : P.dim = Module.finrank (ZMod 2) K := by
    rw [Module.finrank_eq_card_basis P.basis, Fintype.card_fin]
  have hn : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W ≤ P.dim := by omega
  let c : W ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  let low : Fin (Module.finrank (ZMod 2) W) → Fin P.dim := fun i => ⟨i.val, by omega⟩
  let em0 : (Fin (Module.finrank (ZMod 2) W) → ZMod 2) →ₗ[ZMod 2] K :=
    Fintype.linearCombination (ZMod 2) (fun i => P.basis (low i))
  let em := em0.comp c.toLinearMap
  let g := P.gen ^ (Module.finrank (ZMod 2) W)
  refine ⟨em, g, ?_⟩
  have key : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)) := by
    let idx : Fin (Module.finrank (ZMod 2) W) ⊕ Fin (Module.finrank (ZMod 2) W) → Fin P.dim :=
      Sum.elim low (fun i => ⟨Module.finrank (ZMod 2) W + i.val, by omega⟩)
    have idxinj : Function.Injective idx := by
      rintro (a | a) (b | b) h
      · have := congrArg Fin.val h
        exact congrArg Sum.inl (Fin.ext this)
      · have := congrArg Fin.val h
        simp only [idx, low, Sum.elim_inl, Sum.elim_inr] at this
        omega
      · have := congrArg Fin.val h
        simp only [idx, low, Sum.elim_inl, Sum.elim_inr] at this
        omega
      · have := congrArg Fin.val h
        simp only [idx, Sum.elim_inr] at this
        exact congrArg Sum.inr (Fin.ext (by omega))
    have li : LinearIndependent (ZMod 2) (fun j => P.basis (idx j)) :=
      P.basis.linearIndependent.comp idx idxinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [LinearMap.mem_ker, LinearMap.coprod_apply] at hxy
    have hs : ∑ j, (Sum.elim (c x) (c y) j) • P.basis (idx j) = 0 := by
      rw [Fintype.sum_sum_type]
      rw [← hxy]
      congr 1
      change _ = g * em0 (c y)
      simp only [em0, Fintype.linearCombination_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [idx, low, g, Sum.elim_inr, mul_smul_comm, P.basis_eq_pow, pow_add]
    have z := Fintype.linearIndependent_iff.mp li _ hs
    have hx : c x = 0 := funext (fun i => z (Sum.inl i))
    have hy : c y = 0 := funext (fun i => z (Sum.inr i))
    rw [c.map_eq_zero_iff] at hx hy
    rw [hx, hy]
    rfl
  refine ⟨?_, key⟩
  intro x y h
  have := key (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using h)
  exact (Prod.mk.inj this).1

theorem realize_gen {K : Type} [Field K] [Algebra (ZMod 2) K]
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (em : W →ₗ[ZMod 2] K) (g : K)
    (inj : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)))
    (L : W →ₗ[ZMod 2] V) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)), ∀ w, detector u f (em w) = L w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  have left : ∀ x, π (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em) x) = x :=
    fun x => LinearMap.congr_fun hπ x
  let f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun a =>
    (LinearMap.coprod ((LinearMap.proj (if a = 0 then 0 else 2)).comp L)
      ((LinearMap.proj (if a = 0 then 1 else 3)).comp L)).comp π
  refine ⟨![1, g], f, fun w => ?_⟩
  have e1 : π (em w) = (w, 0) := by
    have := left (w, 0)
    simpa using this
  have e2 : π (g * em w) = (0, w) := by
    have := left (0, w)
    simpa using this
  rw [detector_apply]
  have m1 : em w * ![1, g] 0 = em w := by simp
  have m2 : em w * ![1, g] 1 = g * em w := by simp [mul_comm]
  rw [m1, m2]
  ext i
  fin_cases i <;> simp [f, e1, e2]

theorem bridge {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (em : W →ₗ[ZMod 2] K) (g : K)
    (inj : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)))
    (Y : Finset W) :
    Feas (Y.image (fun w => (em w)⁻¹)) ↔ ∃ L : W →ₗ[ZMod 2] V, ∀ w ∈ Y, detects (L w) := by
  unfold Feas
  constructor
  · rintro ⟨u, f, hh⟩
    refine ⟨(detector (fun j => u (0,j)) (fun i => f (0,i))).comp em, ?_⟩
    intro w hw
    have h1 := (minor_iff _).mp (hh _ (Finset.mem_image_of_mem _ hw))
    rw [LinearMap.comp_apply, detector_apply]
    simpa only [pack, inv_inv] using h1
  · rintro ⟨L, hL⟩
    obtain ⟨u, f, huf⟩ := realize_gen em g inj L
    refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    apply (minor_iff _).mpr
    have h1 := hL w hw
    rw [← huf w, detector_apply] at h1
    simpa only [pack, inv_inv] using h1

set_option synthInstance.maxSize 2000 in
theorem exists_bit {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K] :
    ∃ bit : K →ₗ[ZMod 2] ZMod 2, bit ≠ 0 := by
  let b := Module.finBasis (ZMod 2) K
  let i : Fin (Module.finrank (ZMod 2) K) := ⟨0, Module.finrank_pos⟩
  refine ⟨b.coord i, fun h => ?_⟩
  have h1 : b.coord i (b i) = 1 := by simp
  rw [h] at h1
  simp at h1

theorem preserve_iff (A : V →ₗ[ZMod 2] V) (hA : ∀ v, detects v → detects (A v)) (w : V) :
    detects (A w) ↔ detects w := by
  have hinj := preserve_injective A hA
  have himg : visible.image A = visible := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_visible _).mpr (hA v ((mem_visible v).mp hv))
    · exact (Finset.card_image_of_injective _ hinj).symm.le
  constructor
  · intro h
    have hm : A w ∈ visible.image A := by
      rw [himg]
      exact (mem_visible _).mpr h
    obtain ⟨v, hv, hAv⟩ := Finset.mem_image.mp hm
    have hvw : v = w := hinj hAv
    rw [← hvw]
    exact (mem_visible _).mp hv
  · exact hA w

abbrev Spec (ι κ : Type) := V × Finset ι × Finset κ
abbrev Pt (ι κ : Type) := V × (ι → ZMod 2) × (κ → ZMod 2)

def ind {ι : Type} [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 := fun t => if t ∈ S then 1 else 0

def toPt {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (p : Spec ι κ) : Pt ι κ :=
  (p.1, ind p.2.1, ind p.2.2)

def holds {ι κ : Type} (σ1 : ι → ZMod 2) (σ2 : κ → ZMod 2) (p : Spec ι κ) : Prop :=
  detects (p.1 + (∑ t ∈ p.2.1, σ1 t) • va + (∑ t ∈ p.2.2, σ2 t) • vb)

def frame (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Finset (Spec ι κ) :=
  visible.image (fun v => (v, ∅, ∅))

def typing (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Finset (Spec ι κ) :=
  (Finset.univ ×ˢ Na).image (fun q : ι × V => (q.2, {q.1}, ∅)) ∪
    (Finset.univ ×ˢ Nb).image (fun q : κ × V => (q.2, ∅, {q.1}))

theorem nf_ind_empty {α : Type} [DecidableEq α] : ind (∅ : Finset α) = 0 := by
  funext t
  simp [ind]

theorem nf_ind_insert {α : Type} [DecidableEq α] {a : α} {S : Finset α} (ha : a ∉ S) :
    ind (insert a S) = ind {a} + ind S := by
  funext t
  by_cases h : t = a
  · subst h
    simp [ind, ha]
  · simp [ind, h]

theorem nf_ind_inj {α : Type} [DecidableEq α] {S T : Finset α} (h : ind S = ind T) : S = T := by
  ext t
  have ht := congrFun h t
  simp only [ind] at ht
  by_cases hS : t ∈ S <;> by_cases hT : t ∈ T <;> simp_all

theorem nf_lin {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι → ZMod 2) (v : V) (S : Finset ι) :
    Fintype.linearCombination (ZMod 2) (fun t => σ t • v) (ind S) = (∑ t ∈ S, σ t) • v := by
  have h1 : ∀ t, ind S t • (σ t • v) = (if t ∈ S then σ t else 0) • v := by
    intro t
    simp only [ind]
    split_ifs <;> simp
  rw [Fintype.linearCombination_apply]
  simp only [h1]
  rw [← Finset.sum_smul, Finset.sum_ite_mem, Finset.univ_inter]

noncomputable def nfMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ1 : ι → ZMod 2) (σ2 : κ → ZMod 2) : Pt ι κ →ₗ[ZMod 2] V :=
  LinearMap.fst (ZMod 2) V ((ι → ZMod 2) × (κ → ZMod 2)) +
    (Fintype.linearCombination (ZMod 2) (fun t => σ1 t • va)).comp
      ((LinearMap.fst (ZMod 2) (ι → ZMod 2) (κ → ZMod 2)).comp
        (LinearMap.snd (ZMod 2) V ((ι → ZMod 2) × (κ → ZMod 2)))) +
    (Fintype.linearCombination (ZMod 2) (fun t => σ2 t • vb)).comp
      ((LinearMap.snd (ZMod 2) (ι → ZMod 2) (κ → ZMod 2)).comp
        (LinearMap.snd (ZMod 2) V ((ι → ZMod 2) × (κ → ZMod 2))))

theorem nfMap_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ1 : ι → ZMod 2) (σ2 : κ → ZMod 2) (q : Pt ι κ) :
    nfMap σ1 σ2 q = q.1 + Fintype.linearCombination (ZMod 2) (fun t => σ1 t • va) q.2.1
      + Fintype.linearCombination (ZMod 2) (fun t => σ2 t • vb) q.2.2 := by
  simp [nfMap]

theorem nf_complete {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finset (Spec ι κ)) (σ1 : ι → ZMod 2) (σ2 : κ → ZMod 2)
    (h : ∀ p ∈ P, holds σ1 σ2 p) :
    ∃ L : Pt ι κ →ₗ[ZMod 2] V, ∀ p ∈ frame ι κ ∪ typing ι κ ∪ P, detects (L (toPt p)) := by
  refine ⟨nfMap σ1 σ2, ?_⟩
  have hval : ∀ q : Spec ι κ, nfMap σ1 σ2 (toPt q) =
      q.1 + (∑ t ∈ q.2.1, σ1 t) • va + (∑ t ∈ q.2.2, σ2 t) • vb := by
    intro q
    rw [nfMap_apply]
    simp only [toPt, nf_lin]
  have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hP
  · rcases Finset.mem_union.mp hp with hF | hT
    · simp only [frame, Finset.mem_image] at hF
      obtain ⟨v, hv, rfl⟩ := hF
      show detects (nfMap σ1 σ2 (toPt ((v, ∅, ∅) : Spec ι κ)))
      rw [hval]
      simpa using (mem_visible v).mp hv
    · simp only [typing, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hT
      rcases hT with ⟨⟨t, v⟩, hv, rfl⟩ | ⟨⟨t, v⟩, hv, rfl⟩
      · show detects (nfMap σ1 σ2 (toPt ((v, {t}, ∅) : Spec ι κ)))
        rw [hval]
        simp only [Finset.sum_singleton, Finset.sum_empty, zero_smul, add_zero]
        have hv' := (mem_Na v).mp hv
        rcases hbit (σ1 t) with h0 | h1
        · rw [h0]
          simpa using hv'.1
        · rw [h1]
          simpa using hv'.2
      · show detects (nfMap σ1 σ2 (toPt ((v, ∅, {t}) : Spec ι κ)))
        rw [hval]
        simp only [Finset.sum_singleton, Finset.sum_empty, zero_smul, add_zero]
        have hv' := (mem_Nb v).mp hv
        rcases hbit (σ2 t) with h0 | h1
        · rw [h0]
          simpa using hv'.1
        · rw [h1]
          simpa using hv'.2
  · rw [hval]
    exact h p hP

theorem nf_sound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finset (Spec ι κ)) (L : Pt ι κ →ₗ[ZMod 2] V)
    (h : ∀ p ∈ frame ι κ ∪ typing ι κ ∪ P, detects (L (toPt p))) :
    ∃ (σ1 : ι → ZMod 2) (σ2 : κ → ZMod 2), ∀ p ∈ P, holds σ1 σ2 p := by
  obtain ⟨A, hAv⟩ : ∃ A : V →ₗ[ZMod 2] V, ∀ v : V, A v = L ((v, 0, 0) : Pt ι κ) :=
    ⟨L.comp (LinearMap.inl (ZMod 2) V ((ι → ZMod 2) × (κ → ZMod 2))), fun v => rfl⟩
  have hA : ∀ v, detects v → detects (A v) := by
    intro v hv
    have hF : ((v, ∅, ∅) : Spec ι κ) ∈ frame ι κ := by
      simp only [frame, Finset.mem_image]
      exact ⟨v, (mem_visible v).mpr hv, rfl⟩
    have hd := h _ (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
    have e : toPt ((v, ∅, ∅) : Spec ι κ) = ((v, 0, 0) : Pt ι κ) := by
      simp [toPt, nf_ind_empty]
    rw [e] at hd
    rw [hAv]
    exact hd
  have hinj : Function.Injective A := preserve_injective A hA
  have hsurj : Function.Surjective A := Finite.injective_iff_surjective.mp hinj
  have hYex : ∀ t : ι, ∃ x : V, A x = L ((0 : V), ind {t}, (0 : κ → ZMod 2)) :=
    fun t => hsurj _
  choose y hy using hYex
  have hZex : ∀ t : κ, ∃ x : V, A x = L ((0 : V), (0 : ι → ZMod 2), ind {t}) :=
    fun t => hsurj _
  choose z hz using hZex
  have hfy : ∀ t : ι, ∃ c : ZMod 2, y t = c • va := by
    intro t
    have hmem : ∀ v ∈ Na, detects (v + y t) := by
      intro v hv
      have hT : ((v, {t}, ∅) : Spec ι κ) ∈ typing ι κ := by
        unfold typing
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(t, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      have hd := h _ (Finset.mem_union_left _ (Finset.mem_union_right _ hT))
      have e : L (toPt ((v, {t}, ∅) : Spec ι κ)) = A (v + y t) := by
        have e1 : toPt ((v, {t}, ∅) : Spec ι κ) =
            ((v, 0, 0) : Pt ι κ) + ((0, ind {t}, 0) : Pt ι κ) := by
          simp [toPt, nf_ind_empty]
        rw [e1, map_add, map_add, hy t, hAv]
      rw [e] at hd
      exact (preserve_iff A hA (v + y t)).mp hd
    rcases forced_a (y t) hmem with h0 | h1
    · exact ⟨0, by rw [h0]; simp⟩
    · exact ⟨1, by rw [h1]; simp⟩
  choose σ1 hσ1 using hfy
  have hfz : ∀ t : κ, ∃ c : ZMod 2, z t = c • vb := by
    intro t
    have hmem : ∀ v ∈ Nb, detects (v + z t) := by
      intro v hv
      have hT : ((v, ∅, {t}) : Spec ι κ) ∈ typing ι κ := by
        unfold typing
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(t, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      have hd := h _ (Finset.mem_union_left _ (Finset.mem_union_right _ hT))
      have e : L (toPt ((v, ∅, {t}) : Spec ι κ)) = A (v + z t) := by
        have e1 : toPt ((v, ∅, {t}) : Spec ι κ) =
            ((v, 0, 0) : Pt ι κ) + ((0, 0, ind {t}) : Pt ι κ) := by
          simp [toPt, nf_ind_empty]
        rw [e1, map_add, map_add, hz t, hAv]
      rw [e] at hd
      exact (preserve_iff A hA (v + z t)).mp hd
    rcases forced_b (z t) hmem with h0 | h1
    · exact ⟨0, by rw [h0]; simp⟩
    · exact ⟨1, by rw [h1]; simp⟩
  choose σ2 hσ2 using hfz
  have hY : ∀ S : Finset ι, L ((0 : V), ind S, (0 : κ → ZMod 2)) = A (∑ t ∈ S, y t) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp [nf_ind_empty]
      exact map_zero L
    · intro a S ha ih
      have dec : ((0 : V), ind (insert a S), (0 : κ → ZMod 2)) =
          ((0 : V), ind {a}, (0 : κ → ZMod 2)) + ((0 : V), ind S, (0 : κ → ZMod 2)) := by
        rw [nf_ind_insert ha]
        simp
      rw [dec, map_add, ← hy a, ih, Finset.sum_insert ha, map_add]
  have hZ : ∀ S : Finset κ, L ((0 : V), (0 : ι → ZMod 2), ind S) = A (∑ t ∈ S, z t) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp [nf_ind_empty]
      exact map_zero L
    · intro a S ha ih
      have dec : ((0 : V), (0 : ι → ZMod 2), ind (insert a S)) =
          ((0 : V), (0 : ι → ZMod 2), ind {a}) + ((0 : V), (0 : ι → ZMod 2), ind S) := by
        rw [nf_ind_insert ha]
        simp
      rw [dec, map_add, ← hz a, ih, Finset.sum_insert ha, map_add]
  refine ⟨σ1, σ2, ?_⟩
  rintro ⟨v, S1, S2⟩ hP
  have hLp : L (toPt ((v, S1, S2) : Spec ι κ)) =
      A (v + (∑ t ∈ S1, σ1 t) • va + (∑ t ∈ S2, σ2 t) • vb) := by
    have e2 : toPt ((v, S1, S2) : Spec ι κ) =
        ((v, 0, 0) : Pt ι κ) + ((0, ind S1, 0) : Pt ι κ) + ((0, 0, ind S2) : Pt ι κ) := by
      simp [toPt]
    rw [e2, map_add, map_add, hY S1, hZ S2, ← hAv, ← map_add, ← map_add]
    congr 1
    simp only [hσ1, hσ2, ← Finset.sum_smul]
  have hd := h _ (Finset.mem_union_right _ hP)
  rw [hLp] at hd
  exact (preserve_iff A hA _).mp hd

def clauseV (c1 c2 : ZMod 2) : V := ![1 + c1, 0, 0, 1 + c2]
def andV (c1 c2 : ZMod 2) : V := ![c1, 1, 1, c2]

theorem clause_iff (c1 c2 β γ : ZMod 2) :
    detects (clauseV c1 c2 + β • va + γ • vb) ↔ (β = c1 ∨ γ = c2) := by
  unfold detects clauseV va vb
  revert c1 c2 β γ
  decide

theorem and_iff (c1 c2 β γ : ZMod 2) :
    detects (andV c1 c2 + β • va + γ • vb) ↔ (β = c1 ∧ γ = c2) := by
  unfold detects andV va vb
  revert c1 c2 β γ
  decide

abbrev Word (s : ℕ) := Fin s → Bool
abbrev Var1 (n s : ℕ) := Fin n ⊕ Fin s ⊕ (Fin 2 × Word s)
abbrev Var2 (s : ℕ) := (Fin 3 × Fin s) ⊕ Word s ⊕ Word s
abbrev Pre (s : ℕ) := Σ ℓ : Fin s, (Fin (ℓ.val + 1) → Bool)
abbrev GSpec (n s : ℕ) := Spec (Var1 n s) (Var2 s)

set_option synthInstance.maxSize 2000 in
def cyl {s : ℕ} (q : Pre s) : Finset (Word s) :=
  Finset.univ.filter (fun w => ∀ d : Fin (q.1.val + 1), w (Fin.castLE q.1.isLt d) = q.2 d)

set_option synthInstance.maxSize 2000 in
def lastBit {s : ℕ} (q : Pre s) : Bool := q.2 (Fin.last q.1.val)

set_option synthInstance.maxSize 2000 in
def bz (c : Bool) : ZMod 2 := if c then 1 else 0

set_option synthInstance.maxSize 2000 in
def vA {n s : ℕ} (i : Fin n) : Var1 n s := Sum.inl i
set_option synthInstance.maxSize 2000 in
def vX' {n s : ℕ} (d : Fin s) : Var1 n s := Sum.inr (Sum.inl d)
set_option synthInstance.maxSize 2000 in
def vD {n s : ℕ} (t : Fin 2) (w : Word s) : Var1 n s := Sum.inr (Sum.inr (t, w))
set_option synthInstance.maxSize 2000 in
def vX {s : ℕ} (p : Fin 3 × Fin s) : Var2 s := Sum.inl p
set_option synthInstance.maxSize 2000 in
def vD2 {s : ℕ} (w : Word s) : Var2 s := Sum.inr (Sum.inl w)
set_option synthInstance.maxSize 2000 in
def vF {s : ℕ} (j : Word s) : Var2 s := Sum.inr (Sum.inr j)

set_option synthInstance.maxSize 2000 in
def decode {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (w : Fin 3 → Word s) : Fin n → Bool :=
  fun i => w (pos i).1 (pos i).2

set_option synthInstance.maxSize 2000 in
open Classical in
noncomputable def acc {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop)
    (i j : Word s) : Finset (Word s) :=
  Finset.univ.filter (fun l => R (decode pos ![i, j, l]))

set_option synthInstance.maxSize 2000 in
def gateS (n s : ℕ) : GSpec n s :=
  (andV (1 + (n : ZMod 2)) 0, Finset.univ.image (vD 0) ∪ Finset.univ.image vA, ∅)

set_option synthInstance.maxSize 2000 in
def root1S (n s : ℕ) : GSpec n s := (andV 1 0, Finset.univ.image (vD 1), ∅)

set_option synthInstance.maxSize 2000 in
def root2S (n s : ℕ) : GSpec n s := (andV 0 1, ∅, Finset.univ.image vD2)

set_option synthInstance.maxSize 2000 in
def copyS (n s : ℕ) : Finset (GSpec n s) :=
  Finset.univ.image (fun d : Fin s => (clauseV 0 1, {vX' d}, {vX ((2 : Fin 3), d)})) ∪
    Finset.univ.image (fun d : Fin s => (clauseV 1 0, {vX' d}, {vX ((2 : Fin 3), d)}))

set_option synthInstance.maxSize 2000 in
def levelS (n s : ℕ) : Finset (GSpec n s) :=
  Finset.univ.image (fun tq : Fin 2 × Pre s =>
      (clauseV 0 (bz (lastBit tq.2)), (cyl tq.2).image (vD tq.1),
        {vX (tq.1.castSucc, tq.2.1)})) ∪
    Finset.univ.image (fun q : Pre s =>
      (clauseV (bz (lastBit q)) 0, {vX' q.1}, (cyl q).image vD2))

set_option synthInstance.maxSize 2000 in
noncomputable def hiddenS (n s : ℕ) (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) :
    Finset (GSpec n s) :=
  Finset.univ.image (fun ij : Word s × Word s =>
    (clauseV 0 0, {vD 0 ij.1}, insert (vF ij.2) ((acc pos R ij.1 ij.2).image vD2)))

set_option synthInstance.maxSize 2000 in
def selectS (n s : ℕ) : Finset (GSpec n s) :=
  Finset.univ.image (fun j : Word s => (clauseV 0 1, {vD 1 j}, {vF j}))

set_option synthInstance.maxSize 2000 in
noncomputable def gadget (n s : ℕ) (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) :
    Finset (GSpec n s) :=
  {gateS n s, root1S n s, root2S n s} ∪ copyS n s ∪ levelS n s ∪ hiddenS n s pos R ∪ selectS n s

set_option synthInstance.maxSize 2000 in
def pinS {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (i : Fin n) (c : Bool) : GSpec n s :=
  (andV 1 (bz c), {vA i}, {vX (pos i)})

set_option synthInstance.maxSize 2000 in
def pins {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (x : Fin n → Bool) (I : Finset (Fin n)) :
    Finset (GSpec n s) :=
  I.image (fun i => pinS pos i (x i))

section Semantics

variable {n s : ℕ} (σ1 : Var1 n s → ZMod 2) (σ2 : Var2 s → ZMod 2)

theorem vA_inj : Function.Injective (vA (n := n) (s := s)) :=
  fun a b h => by simpa [vA] using h

theorem vD_inj (t : Fin 2) : Function.Injective (vD (n := n) (s := s) t) :=
  fun a b h => by simpa [vD] using h

theorem vD2_inj : Function.Injective (vD2 (s := s)) :=
  fun a b h => by simpa [vD2] using h

set_option synthInstance.maxSize 2000 in
theorem sum_image_vA (S : Finset (Fin n)) (f : Var1 n s → ZMod 2) :
    ∑ x ∈ S.image (vA (n := n) (s := s)), f x = ∑ i ∈ S, f (vA i) :=
  Finset.sum_image (fun a _ b _ h => vA_inj h)

set_option synthInstance.maxSize 2000 in
theorem sum_image_vD (t : Fin 2) (S : Finset (Word s)) (f : Var1 n s → ZMod 2) :
    ∑ x ∈ S.image (vD (n := n) (s := s) t), f x = ∑ w ∈ S, f (vD t w) :=
  Finset.sum_image (fun a _ b _ h => vD_inj t h)

set_option synthInstance.maxSize 2000 in
theorem sum_image_vD2 (S : Finset (Word s)) (f : Var2 s → ZMod 2) :
    ∑ x ∈ S.image (vD2 (s := s)), f x = ∑ w ∈ S, f (vD2 w) :=
  Finset.sum_image (fun a _ b _ h => vD2_inj h)

set_option synthInstance.maxSize 2000 in
theorem disj_gate : Disjoint ((Finset.univ : Finset (Word s)).image (vD (n := n) (s := s) 0))
    ((Finset.univ : Finset (Fin n)).image (vA (n := n) (s := s))) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [Finset.mem_image] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, h⟩ := hy
  simp [vA, vD] at h

set_option synthInstance.maxSize 2000 in
theorem vF_notin (j : Word s) (S : Finset (Word s)) : vF j ∉ S.image (vD2 (s := s)) := by
  rw [Finset.mem_image]
  rintro ⟨a, -, h⟩
  simp [vF, vD2] at h

set_option synthInstance.maxSize 2000 in
theorem holds_pair (c : V) (A : Finset (Var1 n s)) (B : Finset (Var2 s)) :
    holds σ1 σ2 (c, A, B) ↔
      detects (c + (∑ t ∈ A, σ1 t) • va + (∑ t ∈ B, σ2 t) • vb) := Iff.rfl

set_option synthInstance.maxSize 2000 in
theorem holds_gate :
    holds σ1 σ2 (gateS n s) ↔ (∑ w, σ1 (vD 0 w)) + (∑ i, σ1 (vA i)) = 1 + (n : ZMod 2) := by
  unfold gateS
  rw [holds_pair, Finset.sum_empty, Finset.sum_union disj_gate, sum_image_vD, sum_image_vA,
    and_iff]
  simp

set_option synthInstance.maxSize 2000 in
theorem holds_root1 : holds σ1 σ2 (root1S n s) ↔ ∑ w, σ1 (vD 1 w) = 1 := by
  unfold root1S
  rw [holds_pair, Finset.sum_empty, sum_image_vD, and_iff]
  simp

set_option synthInstance.maxSize 2000 in
theorem holds_root2 : holds σ1 σ2 (root2S n s) ↔ ∑ w, σ2 (vD2 w) = 1 := by
  unfold root2S
  rw [holds_pair, Finset.sum_empty, sum_image_vD2, and_iff]
  simp

set_option synthInstance.maxSize 2000 in
theorem holds_copy0 (d : Fin s) :
    holds σ1 σ2 ((clauseV 0 1, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) ↔
      (σ1 (vX' d) = 0 ∨ σ2 (vX ((2 : Fin 3), d)) = 1) := by
  rw [holds_pair, Finset.sum_singleton, Finset.sum_singleton, clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_copy1 (d : Fin s) :
    holds σ1 σ2 ((clauseV 1 0, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) ↔
      (σ1 (vX' d) = 1 ∨ σ2 (vX ((2 : Fin 3), d)) = 0) := by
  rw [holds_pair, Finset.sum_singleton, Finset.sum_singleton, clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_levelA (t : Fin 2) (q : Pre s) :
    holds σ1 σ2 ((clauseV 0 (bz (lastBit q)), (cyl q).image (vD t),
        {vX (t.castSucc, q.1)}) : GSpec n s) ↔
      ((∑ w ∈ cyl q, σ1 (vD t w)) = 0 ∨ σ2 (vX (t.castSucc, q.1)) = bz (lastBit q)) := by
  rw [holds_pair, sum_image_vD, Finset.sum_singleton, clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_levelB (q : Pre s) :
    holds σ1 σ2 ((clauseV (bz (lastBit q)) 0, {vX' q.1}, (cyl q).image vD2) : GSpec n s) ↔
      (σ1 (vX' q.1) = bz (lastBit q) ∨ (∑ w ∈ cyl q, σ2 (vD2 w)) = 0) := by
  rw [holds_pair, Finset.sum_singleton, sum_image_vD2, clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_hidden (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) (i j : Word s) :
    holds σ1 σ2 ((clauseV 0 0, {vD 0 i}, insert (vF j) ((acc pos R i j).image vD2)) : GSpec n s) ↔
      (σ1 (vD 0 i) = 0 ∨ σ2 (vF j) + (∑ l ∈ acc pos R i j, σ2 (vD2 l)) = 0) := by
  rw [holds_pair, Finset.sum_singleton, Finset.sum_insert (vF_notin j _), sum_image_vD2,
    clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_select (j : Word s) :
    holds σ1 σ2 ((clauseV 0 1, {vD 1 j}, {vF j}) : GSpec n s) ↔
      (σ1 (vD 1 j) = 0 ∨ σ2 (vF j) = 1) := by
  rw [holds_pair, Finset.sum_singleton, Finset.sum_singleton, clause_iff]

set_option synthInstance.maxSize 2000 in
theorem holds_pin (pos : Fin n → Fin 3 × Fin s) (i : Fin n) (c : Bool) :
    holds σ1 σ2 (pinS pos i c) ↔ (σ1 (vA i) = 1 ∧ σ2 (vX (pos i)) = bz c) := by
  unfold pinS
  rw [holds_pair, Finset.sum_singleton, Finset.sum_singleton, and_iff]

end Semantics

set_option synthInstance.maxSize 2000 in
theorem levels_cyl_eq {s : ℕ} (e : Fin s) (w : Word s) :
    cyl (⟨e, fun d => w (Fin.castLE e.isLt d)⟩ : Pre s) =
      Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val + 1 → v d = w d) := by
  ext v
  simp only [cyl, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h d hd
    have h2 : Fin.castLE e.isLt (⟨d.val, hd⟩ : Fin (e.val + 1)) = d := Fin.ext rfl
    have := h ⟨d.val, hd⟩
    rw [h2] at this
    exact this
  · intro h d
    exact h _ (by rw [Fin.coe_castLE]; exact d.isLt)

set_option synthInstance.maxSize 2000 in
theorem levels_last {s : ℕ} (e : Fin s) (w : Word s) :
    lastBit (⟨e, fun d => w (Fin.castLE e.isLt d)⟩ : Pre s) = w e := by
  show w (Fin.castLE e.isLt (Fin.last e.val)) = w e
  congr 1

set_option synthInstance.maxSize 2000 in
theorem levels_split {s : ℕ} (e : Fin s) (w : Word s) :
    Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val → v d = w d) =
      Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val + 1 → v d = w d) ∪
      Finset.univ.filter (fun v : Word s =>
        ∀ d : Fin s, d.val < e.val + 1 → v d = Function.update w e (!w e) d) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro h
    by_cases hve : v e = w e
    · left
      intro d hd
      by_cases hlt : d.val < e.val
      · exact h d hlt
      · have hde : d = e := Fin.ext (by omega)
        rw [hde]
        exact hve
    · right
      intro d hd
      by_cases hlt : d.val < e.val
      · have hne : d ≠ e := by
          intro h'
          rw [h'] at hlt
          omega
        rw [Function.update_of_ne hne]
        exact h d hlt
      · have hde : d = e := Fin.ext (by omega)
        rw [hde, Function.update_self]
        generalize v e = x at hve ⊢
        generalize w e = y at hve ⊢
        cases x <;> cases y <;> simp_all
  · rintro (h | h)
    · intro d hd
      exact h d (by omega)
    · intro d hd
      have hne : d ≠ e := by
        intro h'
        rw [h'] at hd
        omega
      rw [h d (by omega), Function.update_of_ne hne]

set_option synthInstance.maxSize 2000 in
theorem levels_disj {s : ℕ} (e : Fin s) (w : Word s) :
    Disjoint (Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val + 1 → v d = w d))
      (Finset.univ.filter (fun v : Word s =>
        ∀ d : Fin s, d.val < e.val + 1 → v d = Function.update w e (!w e) d)) := by
  rw [Finset.disjoint_filter]
  intro v _ h1 h2
  have a := h1 e (by omega)
  have b := h2 e (by omega)
  rw [Function.update_self, a] at b
  generalize w e = y at b
  cases y <;> simp at b

set_option synthInstance.maxSize 2000 in
theorem levels_sum_split {s : ℕ} (D : Word s → ZMod 2) (e : Fin s) (w : Word s) :
    ∑ v ∈ Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val → v d = w d), D v =
      ∑ v ∈ Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < e.val + 1 → v d = w d), D v +
      ∑ v ∈ Finset.univ.filter (fun v : Word s =>
        ∀ d : Fin s, d.val < e.val + 1 → v d = Function.update w e (!w e) d), D v := by
  rw [levels_split e w, Finset.sum_union (levels_disj e w)]

set_option synthInstance.maxSize 2000 in
theorem levels {s : ℕ} (D : Word s → ZMod 2) (β : Word s) (r : ZMod 2)
    (hroot : ∑ w, D w = r)
    (hlev : ∀ q : Pre s, (∑ w ∈ cyl q, D w) = 0 ∨ β q.1 = lastBit q) :
    ∀ w, D w = if w = β then r else 0 := by
  have key : ∀ ℓ : ℕ, ℓ ≤ s → ∀ w : Word s,
      ∑ v ∈ Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < ℓ → v d = w d), D v =
        if (∀ d : Fin s, d.val < ℓ → w d = β d) then r else 0 := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ w
      have h0 : Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < 0 → v d = w d) =
          Finset.univ := by
        ext v
        simp
      rw [h0, hroot]
      simp
    | succ ℓ ih =>
      intro hs w
      have hℓ : ℓ < s := by omega
      have ih' := ih (by omega) w
      obtain ⟨e, rfl⟩ : ∃ e : Fin s, e.val = ℓ := ⟨⟨ℓ, hℓ⟩, rfl⟩
      have hsplit := levels_sum_split D e w
      rw [ih'] at hsplit
      have hw1 := hlev ⟨e, fun d => w (Fin.castLE e.isLt d)⟩
      have hw2 := hlev ⟨e, fun d => (Function.update w e (!w e)) (Fin.castLE e.isLt d)⟩
      simp only [levels_cyl_eq, levels_last, Function.update_self] at hw1 hw2
      by_cases hb : β e = w e
      · have hne : ¬ (β e = !w e) := by
          rw [hb]
          generalize w e = x
          cases x <;> decide
        rw [hw2.resolve_right hne, add_zero] at hsplit
        have hQ : (∀ d : Fin s, d.val < e.val + 1 → w d = β d) ↔
            (∀ d : Fin s, d.val < e.val → w d = β d) := by
          constructor
          · intro h d hd
            exact h d (by omega)
          · intro h d hd
            by_cases hde' : d.val < e.val
            · exact h d hde'
            · have hd' : d = e := Fin.ext (by omega)
              rw [hd']
              exact hb.symm
        by_cases hP : (∀ d : Fin s, d.val < e.val → w d = β d)
        · rw [if_pos hP] at hsplit
          rw [if_pos (hQ.mpr hP)]
          exact hsplit.symm
        · rw [if_neg hP] at hsplit
          rw [if_neg (fun h => hP (hQ.mp h))]
          exact hsplit.symm
      · have hQ' : ¬ (∀ d : Fin s, d.val < e.val + 1 → w d = β d) :=
          fun h => hb (h e (by omega)).symm
        rw [if_neg hQ']
        exact hw1.resolve_right hb
  intro w
  have hs := key s le_rfl w
  have hfilt : Finset.univ.filter (fun v : Word s => ∀ d : Fin s, d.val < s → v d = w d) = {w} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext d
      exact h d d.isLt
    · rintro rfl d _
      rfl
  rw [hfilt, Finset.sum_singleton] at hs
  have hiff : (∀ d : Fin s, d.val < s → w d = β d) ↔ w = β := by
    constructor
    · intro h
      funext d
      exact h d d.isLt
    · intro h d _
      rw [h]
  by_cases hwb : w = β
  · rw [if_pos hwb, hs, if_pos (hiff.mpr hwb)]
  · rw [if_neg hwb, hs, if_neg (fun h => hwb (hiff.mp h))]

theorem zmod_addz : ∀ a b : ZMod 2, a + b = 0 → a = 1 → b = 1 := by decide

theorem zmod_bitcase : ∀ (v : ZMod 2) (c : Bool), (decide (v = 1) = c ↔ v = bz c) := by
  unfold bz; decide

theorem zmod_bitcopy : ∀ a b : ZMod 2, (a = 0 ∨ b = 1) → (a = 1 ∨ b = 0) → a = b := by decide

theorem zmod_decb : ∀ c : Bool, decide (bz c = 1) = c := by
  unfold bz; decide

set_option synthInstance.maxSize 2000 in
theorem csp_sound {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop)
    (x : Fin n → Bool) (σ1 : Var1 n s → ZMod 2) (σ2 : Var2 s → ZMod 2)
    (h : ∀ p ∈ gadget n s pos R ∪ pins pos x Finset.univ, holds σ1 σ2 p) : R x := by

  have mGate : holds σ1 σ2 (gateS n s) := h (gateS n s) (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _))))))
  have mR1 : holds σ1 σ2 (root1S n s) := h (root1S n s) (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
  have mR2 : holds σ1 σ2 (root2S n s) := h (root2S n s) (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))
  have mC0 : ∀ d : Fin s, holds σ1 σ2 ((clauseV 0 1, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) :=
    fun d => h ((clauseV 0 1, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)))))))
  have mC1 : ∀ d : Fin s, holds σ1 σ2 ((clauseV 1 0, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) :=
    fun d => h ((clauseV 1 0, {vX' d}, {vX ((2 : Fin 3), d)}) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)))))))
  have mLA : ∀ (t : Fin 2) (q : Pre s), holds σ1 σ2 ((clauseV 0 (bz (lastBit q)),
      (cyl q).image (vD t), {vX (t.castSucc, q.1)}) : GSpec n s) := fun t q =>
    h ((clauseV 0 (bz (lastBit q)), (cyl q).image (vD t), {vX (t.castSucc, q.1)}) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(t, q), Finset.mem_univ _, rfl⟩))))))
  have mLB : ∀ q : Pre s, holds σ1 σ2 ((clauseV (bz (lastBit q)) 0, {vX' q.1},
      (cyl q).image vD2) : GSpec n s) := fun q =>
    h ((clauseV (bz (lastBit q)) 0, {vX' q.1}, (cyl q).image vD2) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))))))
  have mHid : ∀ i j : Word s, holds σ1 σ2 ((clauseV 0 0, {vD 0 i},
      insert (vF j) ((acc pos R i j).image vD2)) : GSpec n s) := fun i j =>
    h ((clauseV 0 0, {vD 0 i}, insert (vF j) ((acc pos R i j).image vD2)) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))))
  have mSel : ∀ j : Word s, holds σ1 σ2 ((clauseV 0 1, {vD 1 j}, {vF j}) : GSpec n s) :=
    fun j => h ((clauseV 0 1, {vD 1 j}, {vF j}) : GSpec n s) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
  have mPin : ∀ i : Fin n, holds σ1 σ2 (pinS pos i (x i)) := fun i =>
    h (pinS pos i (x i)) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

  have hA : ∀ i, σ1 (vA i) = 1 := fun i => ((holds_pin σ1 σ2 pos i (x i)).mp (mPin i)).1
  have hXp : ∀ i, σ2 (vX (pos i)) = bz (x i) :=
    fun i => ((holds_pin σ1 σ2 pos i (x i)).mp (mPin i)).2
  have hsumA : ∑ i, σ1 (vA i) = (n : ZMod 2) := by simp [hA]
  have hsum0 : ∑ w, σ1 (vD 0 w) = 1 := by
    have g := (holds_gate σ1 σ2).mp mGate
    rw [hsumA] at g
    linear_combination g
  have hroot1 : ∑ w, σ1 (vD 1 w) = 1 := (holds_root1 σ1 σ2).mp mR1
  have hroot2 : ∑ w, σ2 (vD2 w) = 1 := (holds_root2 σ1 σ2).mp mR2

  have hcopy : ∀ d : Fin s, σ1 (vX' d) = σ2 (vX ((2 : Fin 3), d)) := fun d =>
    zmod_bitcopy _ _ ((holds_copy0 σ1 σ2 d).mp (mC0 d)) ((holds_copy1 σ1 σ2 d).mp (mC1 d))

  obtain ⟨word, hw⟩ : ∃ word : Fin 3 → Word s, ∀ a d, word a d = decide (σ2 (vX (a, d)) = 1) :=
    ⟨fun a d => decide (σ2 (vX (a, d)) = 1), fun _ _ => rfl⟩
  have key : ∀ (a : Fin 3) (d : Fin s) (c : Bool), word a d = c ↔ σ2 (vX (a, d)) = bz c :=
    fun a d c => by rw [hw]; exact zmod_bitcase _ _
  have hlev : ∀ t : Fin 2, ∀ q : Pre s, (∑ w ∈ cyl q, σ1 (vD t w)) = 0 ∨
      word t.castSucc q.1 = lastBit q := fun t q => by
    rcases (holds_levelA σ1 σ2 t q).mp (mLA t q) with e | e
    · exact Or.inl e
    · exact Or.inr ((key _ _ _).mpr e)
  have A0 : ∀ w, σ1 (vD 0 w) = if w = word 0 then 1 else 0 :=
    levels (fun w => σ1 (vD 0 w)) (word 0) 1 hsum0 (hlev 0)
  have A1 : ∀ w, σ1 (vD 1 w) = if w = word 1 then 1 else 0 :=
    levels (fun w => σ1 (vD 1 w)) (word 1) 1 hroot1 (hlev 1)
  have hlev2 : ∀ q : Pre s, (∑ w ∈ cyl q, σ2 (vD2 w)) = 0 ∨ word 2 q.1 = lastBit q :=
    fun q => by
      rcases (holds_levelB σ1 σ2 q).mp (mLB q) with e | e
      · exact Or.inr ((key _ _ _).mpr ((hcopy q.1).symm.trans e))
      · exact Or.inl e
  have A2 : ∀ w, σ2 (vD2 w) = if w = word 2 then 1 else 0 :=
    levels (fun w => σ2 (vD2 w)) (word 2) 1 hroot2 hlev2

  have hH := (holds_hidden σ1 σ2 pos R (word 0) (word 1)).mp (mHid (word 0) (word 1))
  have hS := (holds_select σ1 σ2 (word 1)).mp (mSel (word 1))
  have e0 : σ1 (vD 0 (word 0)) = 1 := by rw [A0 (word 0)]; simp
  have e1 : σ1 (vD 1 (word 1)) = 1 := by rw [A1 (word 1)]; simp
  have f1 : σ2 (vF (word 1)) = 1 := hS.resolve_left (by rw [e1]; decide)
  have hacc : ∑ l ∈ acc pos R (word 0) (word 1), σ2 (vD2 l) = 1 := by
    rcases hH with h0 | h0
    · exact absurd (e0.symm.trans h0) (by decide)
    · exact zmod_addz _ _ h0 f1
  have hmem : word 2 ∈ acc pos R (word 0) (word 1) := by
    by_contra hn
    have h0 : ∑ l ∈ acc pos R (word 0) (word 1), σ2 (vD2 l) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [A2 l]
      split_ifs with e
      · exact (hn (by rw [← e]; exact hl)).elim
      · rfl
    rw [hacc] at h0
    exact absurd h0 (by decide)
  have hR : R (decode pos ![word 0, word 1, word 2]) := by
    have hm := hmem
    simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm

  have hvec : ∀ a : Fin 3, ![word 0, word 1, word 2] a = word a := by
    intro a
    fin_cases a <;> rfl
  have hdec : decode pos ![word 0, word 1, word 2] = x := by
    funext i
    show ![word 0, word 1, word 2] (pos i).1 (pos i).2 = x i
    rw [hvec, hw, show σ2 (vX ((pos i).1, (pos i).2)) = bz (x i) from hXp i]
    exact zmod_decb (x i)
  rw [← hdec]
  exact hR

theorem level_sum_aux {s : ℕ} (q : Pre s) (w0 : Word s) :
    (∑ w ∈ cyl q, (if w = w0 then (1 : ZMod 2) else 0)) = 0 ∨ w0 q.1 = lastBit q := by
  by_cases hm : w0 ∈ cyl q
  · right
    have h : ∀ d : Fin (q.1.val + 1), w0 (Fin.castLE q.1.isLt d) = q.2 d := by
      unfold cyl at hm
      simpa using hm
    have hc : Fin.castLE q.1.isLt (Fin.last q.1.val) = q.1 := Fin.ext rfl
    have h2 := h (Fin.last q.1.val)
    rw [hc] at h2
    exact h2
  · left
    apply Finset.sum_eq_zero
    intro w hw
    have hne : w ≠ w0 := fun e => hm (e ▸ hw)
    simp [hne]

set_option synthInstance.maxSize 2000 in
theorem csp_complete {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (hpos : Function.Injective pos)
    (R : (Fin n → Bool) → Prop) (x : Fin n → Bool) (I : Finset (Fin n))
    (h : I ≠ Finset.univ ∨ R x) :
    ∃ (σ1 : Var1 n s → ZMod 2) (σ2 : Var2 s → ZMod 2),
      ∀ p ∈ gadget n s pos R ∪ pins pos x I, holds σ1 σ2 p := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Fin 3 × Fin s → Bool,
      ∀ p, E p = if h : ∃ i, pos i = p then x h.choose else false := ⟨_, fun p => rfl⟩
  have hEpos : ∀ i, E (pos i) = x i := by
    intro i
    have hex : ∃ j, pos j = pos i := ⟨i, rfl⟩
    rw [hE, dif_pos hex, hpos hex.choose_spec]
  obtain ⟨word, hword⟩ : ∃ word : Fin 3 → Word s, ∀ t d, word t d = E (t, d) :=
    ⟨fun t d => E (t, d), fun _ _ => rfl⟩
  have hc1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := by decide
  have hc0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := by decide
  have hz : ∀ b : Bool, bz b = 0 ∨ bz b = 1 := by
    intro b; cases b <;> simp [bz]
  by_cases hR : R x
  · obtain ⟨σ1, σ2, h1A, h1D, h1X, h2X, h2D2, h2F⟩ : ∃ (σ1 : Var1 n s → ZMod 2)
        (σ2 : Var2 s → ZMod 2),
        (∀ i, σ1 (vA i) = 1) ∧
        (∀ (t : Fin 2) (w : Word s), σ1 (vD t w) = if w = word t.castSucc then 1 else 0) ∧
        (∀ d, σ1 (vX' d) = bz (E (2, d))) ∧
        (∀ p, σ2 (vX p) = bz (E p)) ∧
        (∀ w, σ2 (vD2 w) = if w = word 2 then 1 else 0) ∧
        (∀ j, σ2 (vF j) = if word 2 ∈ acc pos R (word 0) j then 1 else 0) :=
      ⟨fun v => match v with
          | Sum.inl _ => 1
          | Sum.inr (Sum.inl d) => bz (E (2, d))
          | Sum.inr (Sum.inr (t, w)) => if w = word t.castSucc then 1 else 0,
        fun v => match v with
          | Sum.inl p => bz (E p)
          | Sum.inr (Sum.inl w) => if w = word 2 then 1 else 0
          | Sum.inr (Sum.inr j) => if word 2 ∈ acc pos R (word 0) j then 1 else 0,
        fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ⟨σ1, σ2, ?_⟩
    intro p hp
    simp only [gadget, pins, copyS, levelS, hiddenS, selectS, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    have hdecX : decode pos ![word 0, word 1, word 2] = x := by
      funext i
      have key : ∀ p : Fin 3 × Fin s, (![word 0, word 1, word 2] : Fin 3 → Word s) p.1 p.2 = E p := by
        rintro ⟨t, d⟩
        fin_cases t <;> simp [hword]
      exact (key (pos i)).trans (hEpos i)
    have hmem : word 2 ∈ acc pos R (word 0) (word 1) := by
      simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdecX]
      exact hR
    rcases hp with ((((hg | hc) | hl) | hh) | hs) | hpin
    · rcases hg with rfl | rfl | rfl
      · rw [holds_gate]
        simp only [h1D, h1A, hc0, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · rw [holds_root1]
        simp only [h1D, hc1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [holds_root2]
        simp only [h2D2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rcases hc with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · rw [holds_copy0, h1X, h2X]
        exact hz _
      · rw [holds_copy1, h1X, h2X]
        exact Or.comm.mp (hz _)
    · rcases hl with ⟨⟨t, q⟩, rfl⟩ | ⟨q, rfl⟩
      · try dsimp only
        rw [holds_levelA]
        rcases level_sum_aux q (word t.castSucc) with h' | h'
        · left
          simp only [h1D]
          exact h'
        · right
          rw [h2X, ← h', hword]
      · try dsimp only
        rw [holds_levelB]
        rcases level_sum_aux q (word 2) with h' | h'
        · right
          simp only [h2D2]
          exact h'
        · left
          rw [h1X, ← h', hword]
    · rcases hh with ⟨⟨i, j⟩, rfl⟩
      try dsimp only
      rw [holds_hidden]
      by_cases hi : i = word 0
      · right
        subst hi
        simp only [h2F, h2D2, Finset.sum_ite_eq']
        by_cases hm : word 2 ∈ acc pos R (word 0) j
        · simp [hm] <;> decide
        · simp [hm]
      · left
        rw [h1D, hc0, if_neg hi]
    · rcases hs with ⟨j, rfl⟩
      rw [holds_select]
      by_cases hj : j = word 1
      · right
        subst hj
        rw [h2F, if_pos hmem]
      · left
        rw [h1D, hc1, if_neg hj]
    · rcases hpin with ⟨i, _, rfl⟩
      rw [holds_pin]
      exact ⟨h1A i, by rw [h2X, hEpos]⟩
  · have hIne : I ≠ Finset.univ := h.resolve_right hR
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ I := by
      by_contra hc
      push_neg at hc
      exact hIne (Finset.eq_univ_of_forall hc)
    obtain ⟨σ1, σ2, h1A, h1D, h1X, h2X, h2D2, h2F⟩ : ∃ (σ1 : Var1 n s → ZMod 2)
        (σ2 : Var2 s → ZMod 2),
        (∀ i, σ1 (vA i) = if i = i0 then 0 else 1) ∧
        (∀ (t : Fin 2) (w : Word s),
          σ1 (vD t w) = if t = 0 then 0 else if w = word t.castSucc then 1 else 0) ∧
        (∀ d, σ1 (vX' d) = bz (E (2, d))) ∧
        (∀ p, σ2 (vX p) = bz (E p)) ∧
        (∀ w, σ2 (vD2 w) = if w = word 2 then 1 else 0) ∧
        (∀ j, σ2 (vF j) = 1) :=
      ⟨fun v => match v with
          | Sum.inl i => if i = i0 then 0 else 1
          | Sum.inr (Sum.inl d) => bz (E (2, d))
          | Sum.inr (Sum.inr (t, w)) => if t = 0 then 0 else if w = word t.castSucc then 1 else 0,
        fun v => match v with
          | Sum.inl p => bz (E p)
          | Sum.inr (Sum.inl w) => if w = word 2 then 1 else 0
          | Sum.inr (Sum.inr _) => 1,
        fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    refine ⟨σ1, σ2, ?_⟩
    intro p hp
    simp only [gadget, pins, copyS, levelS, hiddenS, selectS, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ((((hg | hc) | hl) | hh) | hs) | hpin
    · rcases hg with rfl | rfl | rfl
      · rw [holds_gate]
        have hS : ∑ i : Fin n, (if i = i0 then (0 : ZMod 2) else 1) + 1 = (n : ZMod 2) := by
          have hc : ∀ i : Fin n, (if i = i0 then (0 : ZMod 2) else 1) +
              (if i = i0 then 1 else 0) = 1 := by
            intro i; split_ifs <;> decide
          have hsum := Finset.sum_congr rfl
            (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hc i)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
          simpa using hsum
        have hz0 : ∑ w : Word s, σ1 (vD 0 w) = 0 := by simp [h1D]
        simp only [h1A, hz0, zero_add]
        generalize (∑ i : Fin n, (if i = i0 then (0 : ZMod 2) else 1)) = a at hS ⊢
        generalize (n : ZMod 2) = m at hS ⊢
        revert a m
        decide
      · rw [holds_root1]
        simp [h1D, hc1]
      · rw [holds_root2]
        simp only [h2D2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rcases hc with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · rw [holds_copy0, h1X, h2X]
        exact hz _
      · rw [holds_copy1, h1X, h2X]
        exact Or.comm.mp (hz _)
    · rcases hl with ⟨⟨t, q⟩, rfl⟩ | ⟨q, rfl⟩
      · try dsimp only
        rw [holds_levelA]
        by_cases ht : t = 0
        · left
          subst ht
          simp [h1D]
        · rcases level_sum_aux q (word t.castSucc) with h' | h'
          · left
            simp only [h1D, ht, if_false]
            exact h'
          · right
            rw [h2X, ← h', hword]
      · try dsimp only
        rw [holds_levelB]
        rcases level_sum_aux q (word 2) with h' | h'
        · right
          simp only [h2D2]
          exact h'
        · left
          rw [h1X, ← h', hword]
    · rcases hh with ⟨⟨i, j⟩, rfl⟩
      try dsimp only
      rw [holds_hidden]
      left
      rw [h1D]
      simp
    · rcases hs with ⟨j, rfl⟩
      rw [holds_select]
      right
      exact h2F j
    · rcases hpin with ⟨i, hi, rfl⟩
      have hne : i ≠ i0 := fun e => hi0 (e ▸ hi)
      rw [holds_pin]
      exact ⟨by rw [h1A, if_neg hne], by rw [h2X, hEpos]⟩

theorem fcard_word (s : ℕ) : Fintype.card (Word s) = 2 ^ s := by
  simp

theorem geom_pre (s : ℕ) : ∑ ℓ ∈ Finset.range s, 2 ^ (ℓ + 1) + 2 = 2 ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]
    omega

theorem fcard_pre_le (s : ℕ) : Fintype.card (Pre s) ≤ 2 * 2 ^ s := by
  have h : Fintype.card (Pre s) = ∑ ℓ ∈ Finset.range s, 2 ^ (ℓ + 1) := by
    rw [Fintype.card_sigma, Finset.sum_range]
    simp
  have g := geom_pre s
  have p : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by ring
  omega

theorem fcard_var1 (n s : ℕ) : Fintype.card (Var1 n s) = n + (s + 2 * 2 ^ s) := by
  simp [Fintype.card_sum, Fintype.card_prod]

theorem fcard_var2 (s : ℕ) : Fintype.card (Var2 s) = 3 * s + (2 ^ s + 2 ^ s) := by
  simp [Fintype.card_sum, Fintype.card_prod]

theorem card_image_univ_le {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :
    (Finset.univ.image f).card ≤ Fintype.card α :=
  Finset.card_image_le.trans Finset.card_univ.le

theorem card_union_le_add {α : Type} [DecidableEq α] (A B : Finset α) (a b : ℕ)
    (hA : A.card ≤ a) (hB : B.card ≤ b) : (A ∪ B).card ≤ a + b :=
  (Finset.card_union_le A B).trans (add_le_add hA hB)

set_option synthInstance.maxSize 2000 in
theorem card_typing_le (n s : ℕ) :
    (typing (Var1 n s) (Var2 s)).card ≤
      6 * (n + (s + 2 * 2 ^ s)) + 6 * (3 * s + (2 ^ s + 2 ^ s)) := by
  unfold typing
  apply card_union_le_add
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, fcard_var1, card_Na]
    omega
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, fcard_var2, card_Nb]
    omega

set_option synthInstance.maxSize 2000 in
theorem card_gadget_le {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) :
    (gadget n s pos R).card ≤ 3 + 2 * s + 3 * (2 * 2 ^ s) + 2 ^ s * 2 ^ s + 2 ^ s := by
  have hT : ({gateS n s, root1S n s, root2S n s} : Finset (GSpec n s)).card ≤ 3 :=
    Finset.card_le_three
  have hC : (copyS n s).card ≤ s + s := by
    unfold copyS
    apply card_union_le_add
    · exact (card_image_univ_le _).trans (by simp)
    · exact (card_image_univ_le _).trans (by simp)
  have hP := fcard_pre_le s
  have hPf : Fintype.card (Fin 2 × Pre s) = 2 * Fintype.card (Pre s) := by
    simp [Fintype.card_prod]
  have hL : (levelS n s).card ≤ 4 * 2 ^ s + 2 * 2 ^ s := by
    unfold levelS
    apply card_union_le_add
    · refine (card_image_univ_le _).trans ?_
      rw [hPf]
      omega
    · exact (card_image_univ_le _).trans hP
  have hH : (hiddenS n s pos R).card ≤ 2 ^ s * 2 ^ s := by
    unfold hiddenS
    refine (card_image_univ_le _).trans ?_
    simp [Fintype.card_prod]
  have hS : (selectS n s).card ≤ 2 ^ s := by
    unfold selectS
    exact (card_image_univ_le _).trans (le_of_eq (fcard_word s))
  unfold gadget
  have k1 := Finset.card_union_le
    ({gateS n s, root1S n s, root2S n s} ∪ copyS n s ∪ levelS n s ∪ hiddenS n s pos R)
    (selectS n s)
  have k2 := Finset.card_union_le
    ({gateS n s, root1S n s, root2S n s} ∪ copyS n s ∪ levelS n s) (hiddenS n s pos R)
  have k3 := Finset.card_union_le
    ({gateS n s, root1S n s, root2S n s} ∪ copyS n s) (levelS n s)
  have k4 := Finset.card_union_le ({gateS n s, root1S n s, root2S n s}) (copyS n s)
  omega

set_option synthInstance.maxSize 2000 in
theorem gadget_card {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) :
    (frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪ gadget n s pos R).card ≤
      13 + 6*n + 26*s + 31*2^s + 2^s*2^s := by
  have hf : (frame (Var1 n s) (Var2 s)).card ≤ 10 := by
    unfold frame
    exact Finset.card_image_le.trans card_visible.le
  have ht := card_typing_le n s
  have hg := card_gadget_le pos R
  have h1 := Finset.card_union_le (frame (Var1 n s) (Var2 s)) (typing (Var1 n s) (Var2 s))
  have h2 := Finset.card_union_le (frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s))
    (gadget n s pos R)
  omega

theorem ne_zero_of_detects {v : V} (h : detects v) : v ≠ 0 := by
  rintro rfl
  exact zero_blind h

theorem andV_ne_zero (c1 c2 : ZMod 2) : andV c1 c2 ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [andV] at this

theorem clauseV_zero_ne (c : ZMod 2) : clauseV 0 c ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [clauseV] at this

theorem clauseV_right_ne (c : ZMod 2) : clauseV c 0 ≠ 0 := by
  intro h
  have := congrFun h 3
  simp [clauseV] at this

theorem pin_ne_clause (c1 c2 : ZMod 2) (c : Bool) : clauseV c1 c2 ≠ andV 1 (bz c) := by
  intro h
  have := congrFun h 1
  simp [clauseV, andV] at this

set_option synthInstance.maxSize 2000 in
theorem spec_fst_ne {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop) :
    ∀ p ∈ frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪ gadget n s pos R, p.1 ≠ 0 := by
  intro p hp
  rcases Finset.mem_union.1 hp with h | h
  · rcases Finset.mem_union.1 h with h | h
    · unfold frame at h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact ne_zero_of_detects ((mem_visible v).1 hv)
    · unfold typing at h
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        exact ne_zero_of_detects (((mem_Na _).1 (Finset.mem_product.1 hq).2).1)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        exact ne_zero_of_detects (((mem_Nb _).1 (Finset.mem_product.1 hq).2).1)
  · unfold gadget at h
    rcases Finset.mem_union.1 h with h | hS
    swap
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact clauseV_zero_ne _
    rcases Finset.mem_union.1 h with h | hH
    swap
    · obtain ⟨ij, -, rfl⟩ := Finset.mem_image.1 hH
      exact clauseV_zero_ne _
    rcases Finset.mem_union.1 h with h | hL
    swap
    · unfold levelS at hL
      rcases Finset.mem_union.1 hL with hL | hL
      · obtain ⟨tq, -, rfl⟩ := Finset.mem_image.1 hL
        exact clauseV_zero_ne _
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hL
        exact clauseV_right_ne _
    rcases Finset.mem_union.1 h with hT | hC
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact andV_ne_zero _ _
      · exact andV_ne_zero _ _
      · exact andV_ne_zero _ _
    · unfold copyS at hC
      rcases Finset.mem_union.1 hC with hC | hC
      · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hC
        exact clauseV_zero_ne _
      · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hC
        exact clauseV_right_ne _

set_option synthInstance.maxSize 2000 in
theorem pin_notin {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) (R : (Fin n → Bool) → Prop)
    (i : Fin n) (c : Bool) :
    pinS pos i c ∉ frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪ gadget n s pos R := by
  intro h
  have hA : ({vA i} : Finset (Var1 n s)) ≠ ∅ := Finset.singleton_ne_empty _
  have hX : ({vX (pos i)} : Finset (Var2 s)) ≠ ∅ := Finset.singleton_ne_empty _
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · unfold frame at h
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
      exact hA (congrArg (fun x : GSpec n s => x.2.1) hv).symm
    · unfold typing at h
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
        exact hX (congrArg (fun x : GSpec n s => x.2.2) hq).symm
      · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
        exact hA (congrArg (fun x : GSpec n s => x.2.1) hq).symm
  · unfold gadget at h
    rcases Finset.mem_union.1 h with h | hS
    swap
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hS
      exact pin_ne_clause _ _ c (congrArg Prod.fst hj)
    rcases Finset.mem_union.1 h with h | hH
    swap
    · obtain ⟨ij, -, hj⟩ := Finset.mem_image.1 hH
      exact pin_ne_clause _ _ c (congrArg Prod.fst hj)
    rcases Finset.mem_union.1 h with h | hL
    swap
    · unfold levelS at hL
      rcases Finset.mem_union.1 hL with hL | hL
      · obtain ⟨tq, -, hq⟩ := Finset.mem_image.1 hL
        exact pin_ne_clause _ _ c (congrArg Prod.fst hq)
      · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hL
        exact pin_ne_clause _ _ c (congrArg Prod.fst hq)
    rcases Finset.mem_union.1 h with hT | hC
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with hg | hg | hg
      · exact hX (congrArg (fun x : GSpec n s => x.2.2) hg)
      · exact hX (congrArg (fun x : GSpec n s => x.2.2) hg)
      · exact hA (congrArg (fun x : GSpec n s => x.2.1) hg)
    · unfold copyS at hC
      rcases Finset.mem_union.1 hC with hC | hC
      · obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hC
        exact pin_ne_clause _ _ c (congrArg Prod.fst hd)
      · obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hC
        exact pin_ne_clause _ _ c (congrArg Prod.fst hd)

set_option synthInstance.maxSize 2000 in
theorem pinS_injective {n s : ℕ} (pos : Fin n → Fin 3 × Fin s) :
    Function.Injective (fun q : Fin n × Bool => pinS pos q.1 q.2) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ h
  have h1 : ({vA i} : Finset (Var1 n s)) = {vA i'} := congrArg (fun x : GSpec n s => x.2.1) h
  have h2 : andV 1 (bz c) 3 = andV 1 (bz c') 3 := congrFun (congrArg Prod.fst h) 3
  have hi : i = i' := Sum.inl_injective (Finset.singleton_inj.1 h1)
  have h3 : bz c = bz c' := by simpa [andV] using h2
  have hc : c = c' := by
    cases c <;> cases c' <;> simp_all [bz]
  subst hi
  subst hc
  rfl

theorem toPt_injective {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    Function.Injective (toPt (ι := ι) (κ := κ)) := by
  rintro ⟨v, S1, S2⟩ ⟨w, S1', S2'⟩ h
  have h1 : v = w := congrArg (fun x => x.1) h
  have h2 : ind S1 = ind S1' := congrArg (fun x => x.2.1) h
  have h3 : ind S2 = ind S2' := congrArg (fun x => x.2.2) h
  have e1 := nf_ind_inj h2
  have e2 := nf_ind_inj h3
  subst h1 e1 e2
  rfl

set_option synthInstance.maxSize 2000 in
theorem toPt_ne_zero {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (p : Spec ι κ) (h : p.1 ≠ 0) :
    toPt p ≠ 0 := by
  intro h0
  exact h (congrArg Prod.fst h0)

set_option synthInstance.maxSize 2000 in
theorem part1_core {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (n : ℕ) (hn : 1 ≤ n)
    (hdim : 2*(4+3*(1+3*n+7*2^((n+2)/3))) ≤ Module.finrank (ZMod 2) K) :
    ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
      ∀ R : (Fin n → Bool) → Prop, ∃ Z : Finset K,
        Z.card ≤ 11+14*(1+3*n+7*2^((n+2)/3))+n+7*2^((n+2)/3)+2^((n+2)/3)*2^((n+2)/3) ∧
        (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧
        ∀ (x : Fin n → Bool) (I : Finset (Fin n)),
          (Feas (Z ∪ I.image (fun i => pin (i, x i))) ↔ I ≠ Finset.univ ∨ R x) := by
  classical
  set s := (n+2)/3 with hs
  have hs0 : 0 < s := by omega
  have hns : n ≤ 3 * s := by omega
  have hsn : s ≤ n := by omega
  let pos : Fin n → Fin 3 × Fin s := fun i =>
    (⟨i.val / s, by rw [Nat.div_lt_iff_lt_mul hs0]; omega⟩, ⟨i.val % s, Nat.mod_lt _ hs0⟩)
  have hpos : Function.Injective pos := by
    intro i j h
    simp only [pos, Prod.mk.injEq, Fin.mk.injEq] at h
    ext
    rw [← Nat.div_add_mod i.val s, ← Nat.div_add_mod j.val s, h.1, h.2]
  have hdimW : 2 * Module.finrank (ZMod 2) (Pt (Var1 n s) (Var2 s)) ≤
      Module.finrank (ZMod 2) K := by
    simp only [Pt, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have h2 : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs0
    omega
  obtain ⟨em, g, eminj, shift⟩ := embed_gen hdimW
  let φ : GSpec n s → K := fun p => (em (toPt p))⁻¹
  have φinj : Function.Injective φ :=
    inv_injective.comp (eminj.comp toPt_injective)
  have φne : ∀ p : GSpec n s, p.1 ≠ 0 → φ p ≠ 0 := by
    intro p hp h
    apply toPt_ne_zero p hp
    apply eminj
    rw [map_zero]
    exact inv_eq_zero.mp h
  refine ⟨fun q => φ (pinS pos q.1 q.2), φinj.comp (pinS_injective pos), ?_, fun R => ?_⟩
  · intro q
    apply φne
    intro h
    have := congrFun h 1
    simp [pinS, andV] at this
  let base := frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪ gadget n s pos R
  refine ⟨base.image φ, ?_, ?_, ?_, fun x I => ?_⟩
  · have h1 := Finset.card_image_le (s := base) (f := φ)
    have h2 := gadget_card pos R
    have h3 : base.card ≤ 13 + 6*n + 26*s + 31*2^s + 2^s*2^s := h2
    generalize 2^s = b at *
    generalize b * b = c at *
    omega
  · intro h
    obtain ⟨p, hp, e⟩ := Finset.mem_image.mp h
    exact φne p (spec_fst_ne pos R p hp) e
  · intro q h
    obtain ⟨p, hp, e⟩ := Finset.mem_image.mp h
    have := φinj e
    rw [this] at hp
    exact pin_notin pos R q.1 q.2 hp
  · have e : base.image φ ∪ I.image (fun i => (fun q : Fin n × Bool => φ (pinS pos q.1 q.2)) (i, x i)) =
        ((base ∪ pins pos x I).image toPt).image (fun w => (em w)⁻¹) := by
      rw [Finset.image_image, Finset.image_union (f := (fun w => (em w)⁻¹) ∘ toPt), pins,
        Finset.image_image]
      rfl
    rw [e, bridge em g shift]
    have assoc : ∀ p, p ∈ base ∪ pins pos x I ↔
        p ∈ frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪ (gadget n s pos R ∪ pins pos x I) := by
      intro p
      simp only [base, Finset.mem_union, or_assoc]
    constructor
    · rintro ⟨L, hL⟩
      have hL' : ∀ p ∈ frame (Var1 n s) (Var2 s) ∪ typing (Var1 n s) (Var2 s) ∪
          (gadget n s pos R ∪ pins pos x I), detects (L (toPt p)) :=
        fun p hp => hL _ (Finset.mem_image_of_mem _ ((assoc p).mpr hp))
      obtain ⟨σ1, σ2, hσ⟩ := nf_sound _ L hL'
      by_cases hI : I = Finset.univ
      · right
        subst hI
        exact csp_sound pos R x σ1 σ2 hσ
      · left
        exact hI
    · intro h
      obtain ⟨σ1, σ2, hσ⟩ := csp_complete pos hpos R x I h
      obtain ⟨L, hL⟩ := nf_complete _ σ1 σ2 hσ
      refine ⟨L, fun w hw => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hL p ((assoc p).mp hp)

theorem enum_of_card {K : Type} [DecidableEq K] [Zero K] (B : Finset K) (M : ℕ)
    (h0 : (0 : K) ∉ B) (hc : B.card ≤ M) :
    ∃ g : Fin M → K, ∀ x, x ∈ B ↔ ∃ i, g i = x ∧ x ≠ 0 := by
  refine ⟨fun i => B.toList.getD i 0, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    have hjM : j < M := by
      have := Finset.length_toList B
      omega
    refine ⟨⟨j, hjM⟩, ?_, ?_⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjx]
    · rintro rfl
      exact h0 hx
  · rintro ⟨i, hi, hx0⟩
    rw [← hi] at hx0 ⊢
    show B.toList.getD i 0 ∈ B
    by_cases hlt : (i : ℕ) < B.toList.length
    · have : B.toList.getD i 0 = B.toList[(i : ℕ)] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [this]
      exact Finset.mem_toList.mp (List.getElem_mem hlt)
    · exfalso
      apply hx0
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : B.toList.length ≤ (i : ℕ))]

set_option synthInstance.maxSize 2000 in
theorem count_bound {K : Type} [Fintype K] [DecidableEq K] [Zero K] (n M k : ℕ)
    (hK : Fintype.card K = 2^k) (P : Finset K → (Fin n → Bool) → Prop)
    (h : ∀ R : (Fin n → Bool) → Bool, ∃ B : Finset K, (0 : K) ∉ B ∧ B.card ≤ M ∧
      ∀ x, (P B x ↔ R x = true)) :
    2^n ≤ k * M := by
  choose B hB0 hBc hBP using h
  choose g hg using fun R => enum_of_card (B R) M (hB0 R) (hBc R)
  have hinj : Function.Injective g := by
    intro R R' hRR
    have hBeq : B R = B R' := by
      ext x
      rw [hg R x, hg R' x, hRR]
    have key : P (B R) = P (B R') := by rw [hBeq]
    funext x
    have h1 := congrFun key x
    have e1 := hBP R x
    have e2 := hBP R' x
    have : R x = true ↔ R' x = true := by
      rw [← e1, ← e2, h1]
    exact Bool.eq_iff_iff.mpr this
  have hc := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hK] at hc
  rw [← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hc

end Core

end PEqualNP.Outside.L_meta_60357

theorem PEqualNP.Outside.L_meta_60357 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ n : ℕ, 1 ≤ n →
    let b : ℕ := 2^((n+2)/3)
    let m := 1+3*n+7*b
    let universal := fun (cap : ℕ) =>
      ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
        ∀ R : (Fin n → Bool) → Prop,
          ∃ Z : Finset K, Z.card ≤ cap ∧ (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧
            ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
              ∀ (x : Fin n → Bool) (I : Finset (Fin n)),
                (serves basis bit (Z ∪ I.image (fun i => pin (i,x i))) ↔
                  I ≠ Finset.univ ∨ R x)
    (2*(4+3*m) ≤ k → universal (11+14*m+n+7*b+b*b)) ∧
      (∀ cap, universal cap → 2^n ≤ k * min cap (1+k+Nat.choose k 2))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd n hn b m universal
  have char : ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ Y : Finset K, (0 : K) ∉ Y →
        (serves basis bit Y ↔ PEqualNP.Outside.L_meta_60357.Core.Feas Y) :=
    fun basis bit hbit Y hY => PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y hY
  refine ⟨fun hk => ?_, fun cap hcap => ?_⟩
  · obtain ⟨pin, hinj, hne, hR⟩ := PEqualNP.Outside.L_meta_60357.Core.part1_core (K := K) n hn hk
    refine ⟨pin, hinj, hne, fun R => ?_⟩
    obtain ⟨Z, hZc, hZ0, hpZ, hiff⟩ := hR R
    refine ⟨Z, hZc, hZ0, hpZ, fun basis bit hbit x I => ?_⟩
    have h0 : (0 : K) ∉ Z ∪ I.image (fun i => pin (i, x i)) := by
      rw [Finset.mem_union, not_or]
      refine ⟨hZ0, ?_⟩
      rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact hne _ hi
    exact (char basis bit hbit _ h0).trans (hiff x I)
  · obtain ⟨pin, hinj, hne, hR⟩ := hcap
    classical
    haveI : Finite K := Module.finite_of_finite F
    letI : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 2 ^ k := by
      rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
    obtain ⟨bit, hbit⟩ := PEqualNP.Outside.L_meta_60357.Core.exists_bit (K := K)
    let basis := Module.finBasis F K
    apply PEqualNP.Outside.L_meta_60357.Core.count_bound n (min cap (1+k+Nat.choose k 2)) k hcard
      (fun B x => serves basis bit (B ∪ Finset.univ.image (fun i => pin (i, x i))))
    intro R
    obtain ⟨Z, hZc, hZ0, hpZ, hiff⟩ := hR (fun x => R x = true)
    obtain ⟨B, hBZ, hBc, hB⟩ := PEqualNP.Outside.L_meta_60357.P2.compress K hodd Z hZ0
    refine ⟨B, fun h => hZ0 (hBZ h), ?_, fun x => ?_⟩
    · apply le_min (le_trans (Finset.card_le_card hBZ) hZc)
      refine le_trans hBc ?_
      have hd : Module.finrank F (Submodule.span F (Set.image (fun z : K => z⁻¹) (↑Z : Set K)))
          ≤ k := Submodule.finrank_le _
      have := Nat.choose_le_choose 2 hd
      exact Nat.add_le_add (Nat.add_le_add_left hd 1) this
    · have hT : (0 : K) ∉ Finset.univ.image (fun i => pin (i, x i)) := by
        rw [Finset.mem_image]
        rintro ⟨i, _, hi⟩
        exact hne _ hi
      exact ((hB basis bit hbit).2 _ hT).trans
        ((hiff basis bit hbit x Finset.univ).trans (by simp))
