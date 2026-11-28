import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59071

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

end PEqualNP.Outside.L_meta_59071

theorem PEqualNP.Outside.L_meta_59071 : (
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
  let L : K → PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2 :=
    PEqualNP.Outside.L_meta_59071.lift W e
  let S_img : Set (PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2) := L '' (↑Z : Set K)
  rcases exists_linearIndependent (ZMod 2) S_img with ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_fin : s.Finite := (Z.finite_toSet.image L).subset hs_sub
  let s_fs : Finset (PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2) := hs_fin.toFinset
  have hpre : ∀ v : PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2,
      v ∈ s_fs → ∃ z ∈ Z, L z = v := by
    intro v hv
    have hv' : v ∈ S_img := hs_sub (hs_fin.mem_toFinset.mp hv)
    rcases hv' with ⟨z, hz, rfl⟩
    exact ⟨z, Finset.mem_coe.mp hz, rfl⟩
  let pick : (PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2) → K := fun v =>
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
    have hli' : LinearIndependent (ZMod 2) (fun x : s_fs => (x : PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2)) := by
      have hcoe : (↑s_fs : Set (PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2)) = s := hs_fin.coe_toFinset
      rw [← hcoe] at hs_li
      exact hs_li
    have hfr := finrank_span_eq_card hli'
    have hrange : (Set.range fun x : s_fs => (x : PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2)) = s := by
      ext v
      simp [s_fs]
    rw [hrange, Fintype.card_coe] at hfr
    exact hfr.symm
  have hB_le_s : B.card ≤ s_fs.card := Finset.card_image_le
  have hB_bound : B.card ≤ 1 + d + Nat.choose d 2 := by
    calc B.card ≤ s_fs.card := hB_le_s
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) := hcard_s
      _ ≤ Module.finrank (ZMod 2) (PEqualNP.Outside.L_meta_59071.Idx d → ZMod 2) :=
          Submodule.finrank_le _
      _ = 1 + d + Nat.choose d 2 := PEqualNP.Outside.L_meta_59071.finrank_idx d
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
      exact ⟨u, f, fun z hz => (PEqualNP.Outside.L_meta_59071.minorSum_one_iff
        (fun i j => f i (z⁻¹ * u j))).mp (hf z hz)⟩
    · rintro ⟨u, f, hf⟩
      exact ⟨u, f, fun z hz => (PEqualNP.Outside.L_meta_59071.minorSum_one_iff
        (fun i j => f i (z⁻¹ * u j))).mpr (hf z hz)⟩
  constructor
  · intro hservZ
    rcases (hserves_iff Z hZ).mp hservZ with ⟨u, f, hf⟩
    let φ := PEqualNP.Outside.L_meta_59071.phiOf W e u f
    have hspan_ker : Submodule.span (ZMod 2) s ≤ LinearMap.ker φ := by
      rw [hs_span, Submodule.span_le]
      rintro v ⟨z, hz, rfl⟩
      have hz' : z ∈ Z := Finset.mem_coe.mp hz
      have hzinW : z⁻¹ ∈ W := Submodule.subset_span (Set.mem_image_of_mem _ hz)
      change φ (L z) = 0
      rw [PEqualNP.Outside.L_meta_59071.phiOf_lift W e u f hzinW]
      exact (PEqualNP.Outside.L_meta_59071.zmod2_ne_zero_iff _).mp (hf z hz')
    calc B.card ≤ s_fs.card := hB_le_s
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) := hcard_s
      _ ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := Submodule.finrank_mono hspan_ker
      _ = d + Nat.choose d 2 :=
          PEqualNP.Outside.L_meta_59071.finrank_ker_of_ne_zero φ
            (PEqualNP.Outside.L_meta_59071.phiOf_ne_zero W e u f)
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
      · let φ := PEqualNP.Outside.L_meta_59071.phiOf W e u f
        have hs_ker : s ≤ (LinearMap.ker φ : Set _) := by
          rw [← hLB_eq]
          rintro v ⟨y, hy, rfl⟩
          have hyB : y ∈ B := Finset.mem_coe.mp hy
          have hyZ : y ∈ Z := hBZ hyB
          have hyW : y⁻¹ ∈ W := Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hyZ))
          change φ (L y) = 0
          rw [PEqualNP.Outside.L_meta_59071.phiOf_lift W e u f hyW]
          exact (PEqualNP.Outside.L_meta_59071.zmod2_ne_zero_iff _).mp
            (hf y (Finset.mem_union_left T hyB))
        have hspan_ker : Submodule.span (ZMod 2) S_img ≤ LinearMap.ker φ := by
          rw [← hs_span]
          exact Submodule.span_le.mpr hs_ker
        have hLz_ker : L z ∈ LinearMap.ker φ :=
          hspan_ker (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hzZ, rfl⟩)
        have hzinW : z⁻¹ ∈ W :=
          Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hzZ))
        have h0 : φ (L z) = 0 := hLz_ker
        rw [PEqualNP.Outside.L_meta_59071.phiOf_lift W e u f hzinW] at h0
        exact (PEqualNP.Outside.L_meta_59071.zmod2_ne_zero_iff _).mpr h0
      · exact hf z (Finset.mem_union_right B hzT)
    · intro hservZT
      rcases hservZT with ⟨p, T_c, hfits, hfor⟩
      exact ⟨p, T_c, hfits, fun z hz => hfor z (Finset.union_subset_union_left hBZ hz)⟩
