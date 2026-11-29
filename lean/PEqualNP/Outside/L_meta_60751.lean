import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60751

abbrev F := ZMod 2

private lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : F) : a + a = 0 := by
  revert a; decide

private lemma zmod2_sub_eq_add (a b : F) : a - b = a + b := by
  revert a b; decide

private lemma zmod2_eq_one_of_ne_zero {a : F} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact (h rfl).elim
  · rfl

private lemma zmod2_add_eq_zero_iff (a b : F) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma char2_two_eq_zero {K : Type} [Field K] [Algebra F K] : (2 : K) = 0 := by
  calc (2 : K) = algebraMap F K 2 := (map_ofNat (algebraMap F K) 2).symm
    _ = algebraMap F K 0 := by rw [show (2 : F) = 0 by decide]
    _ = 0 := map_zero _

private lemma char2_add_self {K : Type} [Field K] [Algebra F K] (x : K) : x + x = 0 := by
  calc x + x = (2 : K) * x := by ring
    _ = 0 := by rw [char2_two_eq_zero, zero_mul]

private lemma char2_eq_of_add_eq_zero {K : Type} [Field K] [Algebra F K] {x y : K}
    (h : x + y = 0) : x = y := by
  calc x = (x + y) + y := by rw [add_assoc, char2_add_self, add_zero]
    _ = y := by rw [h, zero_add]

private def Q4 {K : Type} [Field K] [Algebra F K] (a b c d : K →ₗ[F] F) (x : K) : F :=
  a x + d x + a x * d x + b x * c x

private lemma minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
      Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
     ∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0) ↔
    (H (0, 0) (0, 0) + H (0, 1) (0, 1) +
     H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0) := by
  dsimp only
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      fin_cases x
      fin_cases y
      have hx0 : (0 : Fin 1) ∈ U := hx
      simp [hx0]
    · rintro rfl
      exact ⟨0, by simp⟩
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})) =
      ({({(0, 0)} : Finset (Fin 1 × Fin 2)), {(0, 1)}, {(0, 0), (0, 1)}} :
        Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hdet_single : ∀ p : Fin 1 × Fin 2,
      Matrix.det (Matrix.submatrix H (fun i : ↥({p} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({p} : Finset (Fin 1 × Fin 2)) => j.val)) = H p p := by
    intro p
    let e : Fin 1 ≃ ↥({p} : Finset (Fin 1 × Fin 2)) :=
      { toFun := fun _ => ⟨p, Finset.mem_singleton_self p⟩
        invFun := fun _ => 0
        left_inv := fun i => by fin_cases i; rfl
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          exact (Finset.mem_singleton.mp hx).symm }
    rw [← Matrix.det_reindex_self e.symm]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]
  have hdet_pair :
      Matrix.det (Matrix.submatrix H (fun i : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let S2 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}
    let e : Fin 2 ≃ ↥S2 :=
      { toFun := fun i => if i = 0 then ⟨(0, 0), by simp [S2]⟩ else ⟨(0, 1), by simp [S2]⟩
        invFun := fun x => x.val.2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, hx⟩ => by
          apply Subtype.ext
          fin_cases a
          fin_cases b <;> rfl }
    rw [← Matrix.det_reindex_self e.symm]
    rw [Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, e,
      Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact zmod2_sub_eq_add _ _
  have hne1 : ({(0, 0)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 1)}, {(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  have hne2 : ({(0, 1)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  constructor
  · rintro ⟨U, hU, hsum⟩
    rw [(hU_eq U).mp hU, hfilt] at hsum
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair] at hsum
    simpa [add_assoc] using hsum
  · intro hne
    refine ⟨{0}, ⟨0, by simp⟩, ?_⟩
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair]
    simpa [add_assoc] using hne

private noncomputable def dualEquivFun (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K] :
    (K →ₗ[F] F) ≃ (Fin (Module.finrank F K) → F) :=
  let b := Module.finBasis F K
  { toFun := fun f i => f (b i)
    invFun := fun v => b.constr F v
    left_inv := fun f => b.ext (fun i => by simp)
    right_inv := fun v => by funext i; simp }

private lemma dual_card_eq {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [Fintype (K →ₗ[F] F)] :
    Fintype.card K = 2 ^ Module.finrank F K ∧
    Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
  let b := Module.finBasis F K
  have hK : Fintype.card K = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [F]
  have hD : Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr (dualEquivFun K)]
    simp [F]
  exact ⟨hK, hD⟩

private def mulForm {K : Type} [Field K] [Algebra F K] (tr : K →ₗ[F] F) (r : K) : K →ₗ[F] F :=
  { toFun := fun x => tr (r * x)
    map_add' := fun x y => by rw [mul_add, map_add]
    map_smul' := fun c x => by simp only [RingHom.id_apply, mul_smul_comm, map_smul] }

private lemma mulForm_bijective {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (tr : K →ₗ[F] F) (htr : tr ≠ 0) :
    Function.Bijective (mulForm tr) := by
  classical
  have : Finite K := Module.finite_of_finite F
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hinj : Function.Injective (mulForm tr) := by
    intro r1 r2 hEq
    by_contra hne
    have hr : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
    have hex : ∃ y : K, tr y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact htr (LinearMap.ext hall)
    rcases hex with ⟨y, hy⟩
    have hv := LinearMap.congr_fun hEq ((r1 - r2)⁻¹ * y)
    dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hdiff : tr ((r1 - r2) * ((r1 - r2)⁻¹ * y)) = 0 := by
      rw [sub_mul, map_sub, hv, sub_self]
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul] at hdiff
    exact hy hdiff
  have hcard : Fintype.card K = Fintype.card (K →ₗ[F] F) := by
    have ⟨h1, h2⟩ := dual_card_eq (K := K)
    omega
  exact (Fintype.bijective_iff_injective_and_card (mulForm tr)).mpr ⟨hinj, hcard⟩

private def bt16 (m : Fin 16) (i : ℕ) : Bool := m.val.testBit i

private def xor16 (u v : Fin 16) : Fin 16 :=
  ⟨(u.val ^^^ v.val) % 16, Nat.mod_lt _ (by omega)⟩

private def dot16 (m x : Fin 16) : Bool :=
  xor (xor (bt16 m 0 && bt16 x 0) (bt16 m 1 && bt16 x 1))
      (xor (bt16 m 2 && bt16 x 2) (bt16 m 3 && bt16 x 3))

private def q0b (x : Fin 16) : Bool :=
  let a := bt16 x 0; let b := bt16 x 1; let c := bt16 x 2; let d := bt16 x 3
  xor (xor a d) (xor (a && d) (b && c))

private def q4b (ma mb mc md x : Fin 16) : Bool :=
  let a := dot16 ma x; let b := dot16 mb x; let c := dot16 mc x; let d := dot16 md x
  xor (xor a d) (xor (a && d) (b && c))

private def q0F (v : Fin 4 → F) : F :=
  v 0 + v 3 + v 0 * v 3 + v 1 * v 2

private lemma q0F_polar (u v : Fin 4 → F) :
    q0F (u + v) + q0F u + q0F v = u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1 := by
  simp only [q0F, Pi.add_apply]
  have h2 : (2 : F) = 0 := by decide
  calc (u 0 + v 0 + (u 3 + v 3) + (u 0 + v 0) * (u 3 + v 3) + (u 1 + v 1) * (u 2 + v 2)) +
       (u 0 + u 3 + u 0 * u 3 + u 1 * u 2) + (v 0 + v 3 + v 0 * v 3 + v 1 * v 2)
      = (u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1) +
        (2 : F) * (u 0 + v 0 + u 3 + v 3 + u 0 * u 3 + v 0 * v 3 + u 1 * u 2 + v 1 * v 2) := by ring
    _ = u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1 := by rw [h2, zero_mul, add_zero]

private lemma q0F_nondeg (v : Fin 4 → F)
    (h : ∀ u : Fin 4 → F, q0F (u + v) + q0F u + q0F v = 0) : v = 0 := by
  ext j
  fin_cases j
  · have h3 := h (Pi.single 3 1); rw [q0F_polar] at h3; simpa [Pi.single_apply] using h3
  · have h2 := h (Pi.single 2 1); rw [q0F_polar] at h2; simpa [Pi.single_apply] using h2
  · have h1 := h (Pi.single 1 1); rw [q0F_polar] at h1; simpa [Pi.single_apply] using h1
  · have h0 := h (Pi.single 0 1); rw [q0F_polar] at h0; simpa [Pi.single_apply] using h0

private def e16 : (Fin 4 → F) ≃ Fin 16 where
  toFun v :=
    ⟨(if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) +
     (if v 2 = 1 then 4 else 0) + (if v 3 = 1 then 8 else 0), by
      split_ifs <;> omega⟩
  invFun m i := if bt16 m i.val then 1 else 0
  left_inv v := by
    ext i
    have h0 := zmod2_cases (v 0)
    have h1 := zmod2_cases (v 1)
    have h2 := zmod2_cases (v 2)
    have h3 := zmod2_cases (v 3)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    fin_cases i <;> simp [bt16, h0, h1, h2, h3] <;> decide
  right_inv m := by
    fin_cases m <;> decide

private lemma e16_zero : e16 0 = 0 := by
  apply Fin.ext; simp [e16]

private lemma e16_add (u v : Fin 4 → F) : e16 (u + v) = xor16 (e16 u) (e16 v) := by
  have hu : u = e16.symm (e16 u) := (e16.symm_apply_apply u).symm
  have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
  rw [hu, hv]
  generalize e16 u = a
  generalize e16 v = b
  rw [e16.apply_symm_apply, e16.apply_symm_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma q0F_iff_q0b (v : Fin 4 → F) : q0F v = 0 ↔ q0b (e16 v) = false := by
  have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
  rw [hv]
  generalize e16 v = a
  rw [e16.apply_symm_apply]
  fin_cases a <;> decide

private lemma q0F_eq_one_iff_q0b (v : Fin 4 → F) : q0F v = 1 ↔ q0b (e16 v) = true := by
  have h := q0F_iff_q0b v
  rcases zmod2_cases (q0F v) with hq | hq <;> cases hb : q0b (e16 v) <;> simp [hq, hb] at h ⊢

private lemma dot16_sum_eq (a b : Fin 16) :
    ∑ r : Fin 4, (e16.symm b r) * (e16.symm a r) = if dot16 a b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma q0b_no_subspace2 :
    ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v →
      q0b u = false → q0b v = false → q0b (xor16 u v) = true := by decide

private def checkSubList (L : List (Fin 16)) : Bool :=
  let Z := L.filter (fun x => !q0b x)
  decide (3 * L.length ≤ 8 * Z.length) ||
  (decide (4 * Z.length = L.length) && Z.all (fun u => Z.all (fun v => !q0b (xor16 u v))))

private lemma checkSub1 : ∀ u : Fin 16, u ≠ 0 → checkSubList [0, u] = true := by decide

private lemma checkSub2 : ∀ u v : Fin 16, u ≠ 0 → v ≠ 0 → u ≠ v →
    checkSubList [0, u, v, xor16 u v] = true := by decide

private lemma checkSub3 : ∀ w : Fin 16, w ≠ 0 →
    checkSubList ((List.finRange 16).filter (fun x => !dot16 w x)) = true := by decide

private lemma checkSub4 : checkSubList (List.finRange 16) = true := by decide

private lemma q0F_subspace_dichotomy (R : Submodule F (Fin 4 → F)) [Fintype R] :
    let Z := Finset.univ.filter (fun v : R => q0F v.1 = 0)
    3 * Fintype.card R ≤ 8 * Z.card ∨
      (4 * Z.card = Fintype.card R ∧
       ∀ u v : R, q0F u.1 = 0 → q0F v.1 = 0 → q0F (u.1 + v.1) = 0) := by
  classical
  dsimp only
  have hdim_le : Module.finrank F R ≤ 4 := by
    calc Module.finrank F R ≤ Module.finrank F (Fin 4 → F) := Submodule.finrank_le R
      _ = 4 := by simp
  have hfromList : ∀ (L : List (Fin 16)), L.Nodup →
      (∀ x : Fin 16, x ∈ L ↔ e16.symm x ∈ R) →
      checkSubList L = true →
      3 * Fintype.card R ≤ 8 * (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card ∨
        (4 * (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card = Fintype.card R ∧
         ∀ u v : R, q0F u.1 = 0 → q0F v.1 = 0 → q0F (u.1 + v.1) = 0) := by
    intro L hnd hmem hchk
    have hcardR : Fintype.card R = L.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
      · intro v _
        rw [List.mem_toFinset, hmem, e16.symm_apply_apply]
        exact v.2
      · intro v1 _ v2 _ hEq
        exact Subtype.ext (e16.injective hEq)
      · intro x hx
        rw [List.mem_toFinset, hmem] at hx
        exact ⟨⟨e16.symm x, hx⟩, Finset.mem_univ _, e16.apply_symm_apply x⟩
    let ZL := L.filter (fun x => !q0b x)
    have hZnd : ZL.Nodup := hnd.filter _
    have hcardZ : (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card = ZL.length := by
      rw [← List.toFinset_card_of_nodup hZnd]
      refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
      · intro v hv
        have hq0 : q0F v.1 = 0 := (Finset.mem_filter.mp hv).2
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact v.2), ?_⟩
        simp [(q0F_iff_q0b v.1).mp hq0]
      · intro v1 _ v2 _ hEq
        exact Subtype.ext (e16.injective hEq)
      · intro x hx
        rw [List.mem_toFinset, List.mem_filter] at hx
        have hxR : e16.symm x ∈ R := (hmem x).mp hx.1
        have hqb : q0b x = false := by simpa using hx.2
        refine ⟨⟨e16.symm x, hxR⟩, ?_, e16.apply_symm_apply x⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (q0F_iff_q0b _).mpr (by rw [e16.apply_symm_apply]; exact hqb)⟩
    unfold checkSubList at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hchk
    rw [hcardR, hcardZ]
    rcases hchk with hge | ⟨heq4, hclosed⟩
    · exact Or.inl hge
    · refine Or.inr ⟨heq4, fun u v hu hv => ?_⟩
      have huZ : e16 u.1 ∈ ZL := List.mem_filter.mpr
        ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact u.2), by simp [(q0F_iff_q0b u.1).mp hu]⟩
      have hvZ : e16 v.1 ∈ ZL := List.mem_filter.mpr
        ⟨(hmem _).mpr (by rw [e16.symm_apply_apply]; exact v.2), by simp [(q0F_iff_q0b v.1).mp hv]⟩
      have hcl := hclosed (e16 u.1) huZ (e16 v.1) hvZ
      rw [q0F_iff_q0b, e16_add]
      exact hcl
  have hcases : Module.finrank F R = 0 ∨ Module.finrank F R = 1 ∨ Module.finrank F R = 2 ∨
      Module.finrank F R = 3 ∨ Module.finrank F R = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hbot : R = ⊥ := Submodule.finrank_eq_zero.mp h0
    left
    have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun ⟨x, hx⟩ => Subtype.ext (by rw [hbot] at hx; exact hx)⟩
    have h0mem : (0 : R) ∈ Finset.univ.filter (fun v : R => q0F v.1 = 0) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [q0F]⟩
    have hpos : 1 ≤ (Finset.univ.filter (fun v : R => q0F v.1 = 0)).card :=
      Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  · let bR := Module.finBasisOfFinrankEq F R h1
    let u : Fin 16 := e16 (bR 0).1
    have hu_ne : u ≠ 0 := by
      intro h0
      have hb0 : (bR 0).1 = 0 := e16.injective (by rw [e16_zero]; exact h0)
      exact bR.ne_zero 0 (Subtype.ext hb0)
    have hnd : ([0, u] : List (Fin 16)).Nodup := by simp [hu_ne.symm]
    refine hfromList [0, u] hnd ?_ (checkSub1 u hu_ne)
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · rw [← e16_zero, e16.symm_apply_apply]; exact R.zero_mem
      · rw [e16.symm_apply_apply]; exact (bR 0).2
    · intro hx
      let rx : R := ⟨e16.symm x, hx⟩
      have hrep := (bR.sum_repr rx).symm
      rw [Fin.sum_univ_one] at hrep
      rcases zmod2_cases (bR.repr rx 0) with hc | hc
      · left
        have : rx = 0 := by rw [hrep, hc, zero_smul]
        have : e16.symm x = 0 := congrArg Subtype.val this
        rw [← e16.apply_symm_apply x, this, e16_zero]
      · right
        have : rx = bR 0 := by rw [hrep, hc, one_smul]
        have : e16.symm x = (bR 0).1 := congrArg Subtype.val this
        rw [← e16.apply_symm_apply x, this]
  · let bR := Module.finBasisOfFinrankEq F R h2
    let u : Fin 16 := e16 (bR 0).1
    let v : Fin 16 := e16 (bR 1).1
    have hu_ne : u ≠ 0 := fun h => bR.ne_zero 0 (Subtype.ext (e16.injective (by rw [Submodule.coe_zero, e16_zero]; exact h)))
    have hv_ne : v ≠ 0 := fun h => bR.ne_zero 1 (Subtype.ext (e16.injective (by rw [Submodule.coe_zero, e16_zero]; exact h)))
    have huv_ne : u ≠ v := fun h => by
      have : bR 0 = bR 1 := Subtype.ext (e16.injective h)
      exact absurd (bR.injective this) (by decide)
    have huxv_0 : xor16 u v ≠ 0 := by
      rw [← e16_add]; intro h
      have hadd : (bR 0).1 + (bR 1).1 = 0 := e16.injective (by rw [e16_zero]; exact h)
      have haddR : bR 0 + bR 1 = 0 := Subtype.ext hadd
      have hlin : (1 : F) • bR 0 + (1 : F) • bR 1 = 0 := by simpa using haddR
      have h0 := bR.linearIndependent
      rw [Fintype.linearIndependent_iff] at h0
      have := h0 (fun _ => 1) (by rw [Fin.sum_univ_two]; exact hlin) 0
      exact absurd this (by decide)
    have huxv_u : xor16 u v ≠ u := by
      rw [← e16_add]; intro h
      have : (bR 0).1 + (bR 1).1 = (bR 0).1 := e16.injective h
      have h10 : (bR 1).1 = 0 := by simpa using this
      exact hv_ne (by dsimp only [v]; rw [h10, e16_zero])
    have huxv_v : xor16 u v ≠ v := by
      rw [← e16_add]; intro h
      have : (bR 0).1 + (bR 1).1 = (bR 1).1 := e16.injective h
      have h00 : (bR 0).1 = 0 := by simpa using this
      exact hu_ne (by dsimp only [u]; rw [h00, e16_zero])
    have hnd : ([0, u, v, xor16 u v] : List (Fin 16)).Nodup := by
      simp [hu_ne.symm, hv_ne.symm, huv_ne, huxv_0.symm, huxv_u.symm, huxv_v.symm]
    refine hfromList [0, u, v, xor16 u v] hnd ?_ (checkSub2 u v hu_ne hv_ne huv_ne)
    intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · rw [← e16_zero, e16.symm_apply_apply]; exact R.zero_mem
      · rw [e16.symm_apply_apply]; exact (bR 0).2
      · rw [e16.symm_apply_apply]; exact (bR 1).2
      · rw [← e16_add, e16.symm_apply_apply]; exact R.add_mem (bR 0).2 (bR 1).2
    · intro hx
      let rx : R := ⟨e16.symm x, hx⟩
      have hrep := (bR.sum_repr rx).symm
      rw [Fin.sum_univ_two] at hrep
      rcases zmod2_cases (bR.repr rx 0) with c0 | c0 <;> rcases zmod2_cases (bR.repr rx 1) with c1 | c1
      · left
        have hrx : rx = 0 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = 0 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this, e16_zero]
      · right; right; left
        have hrx : rx = bR 1 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 1).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this]
      · right; left
        have hrx : rx = bR 0 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 0).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this]
      · right; right; right
        have hrx : rx = bR 0 + bR 1 := by rw [hrep, c0, c1]; simp
        have : e16.symm x = (bR 0).1 + (bR 1).1 := congrArg Subtype.val hrx
        rw [← e16.apply_symm_apply x, this, e16_add]
  · rcases Submodule.exists_isCompl R with ⟨R', hcomp⟩
    have hR'dim : Module.finrank F R' = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
      have h4' : Module.finrank F (Fin 4 → F) = 4 := by simp
      omega
    let bR' := Module.finBasisOfFinrankEq F R' hR'dim
    let eP := Submodule.prodEquivOfIsCompl R R' hcomp
    let L : (Fin 4 → F) →ₗ[F] F :=
      (LinearMap.proj (0 : Fin 1)).comp (bR'.equivFun.toLinearMap.comp ((LinearMap.snd F R R').comp eP.symm.toLinearMap))
    have hker : ∀ v : Fin 4 → F, v ∈ R ↔ L v = 0 := by
      intro v
      constructor
      · intro hv
        have hsym : eP.symm v = (⟨v, hv⟩, 0) := by
          apply eP.injective; rw [eP.apply_symm_apply]; change v = v + 0; simp
        simp [L, hsym]
      · intro hLv
        have hfun : bR'.equivFun (eP.symm v).2 = 0 := by
          funext i; fin_cases i; exact hLv
        have hsnd : (eP.symm v).2 = 0 := bR'.equivFun.injective (by simpa using hfun)
        have hv' : v = ((eP.symm v).1 : Fin 4 → F) := by
          calc v = eP (eP.symm v) := (eP.apply_symm_apply v).symm
            _ = ((eP.symm v).1 : Fin 4 → F) + ((eP.symm v).2 : Fin 4 → F) := rfl
            _ = ((eP.symm v).1 : Fin 4 → F) := by rw [hsnd]; simp
        rw [hv']; exact (eP.symm v).1.2
    let w : Fin 16 := e16 (fun i => L (Pi.single i 1))
    have hLw : ∀ x : Fin 16, L (e16.symm x) = 0 ↔ dot16 w x = false := by
      intro x
      have hx_exp : e16.symm x = ∑ i : Fin 4, (e16.symm x i) • Pi.single i (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_exp, map_sum]
      simp only [map_smul, smul_eq_mul]
      have hdot : ∀ (a b : Fin 16),
          (∑ i : Fin 4, (e16.symm b i) * (e16.symm a i) = 0) ↔ dot16 a b = false := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      have hwa : ∀ i : Fin 4, L (Pi.single i 1) = e16.symm w i := by
        intro i; dsimp only [w]; rw [e16.symm_apply_apply]
      simp_rw [hwa]
      exact hdot w x
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hL0 : L = 0 := by
        apply LinearMap.ext; intro v
        have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
        rw [LinearMap.zero_apply]
        conv_lhs => rw [hv]
        rw [hLw, hw0]
        generalize e16 v = x; fin_cases x <;> decide
      have htop : R = ⊤ := by ext v; simp [hker, hL0]
      have hfin : Module.finrank F R = 4 := by rw [htop]; simp
      omega
    have hnd : ((List.finRange 16).filter (fun x => !dot16 w x)).Nodup :=
      (List.nodup_finRange 16).filter _
    refine hfromList ((List.finRange 16).filter (fun x => !dot16 w x)) hnd ?_ (checkSub3 w hw_ne)
    intro x
    simp [List.mem_filter, List.mem_finRange, hker, hLw]
  · have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4]; simp)
    refine hfromList (List.finRange 16) (List.nodup_finRange 16) ?_ checkSub4
    intro x; simp [htop]

private def O0 : List (Fin 16) := (List.finRange 16).filter q0b
private def Xu : List (Fin 16) := [8, 9, 10, 12]
private def Xv : List (Fin 16) := [1, 3, 5, 9]

private lemma O0_nodup : O0.Nodup := by decide
private lemma O0_length : O0.length = 10 := by decide
private lemma O0_nonzero : ∀ m ∈ O0, m ≠ 0 := by decide
private lemma Xu_nodup : Xu.Nodup := by decide
private lemma Xu_length : Xu.length = 4 := by decide
private lemma Xv_nodup : Xv.Nodup := by decide
private lemma Xv_length : Xv.length = 4 := by decide

private lemma Xu_force : ∀ t : Fin 16,
    Xu.all (fun x => q0b (xor16 x t)) = true ↔ (t = 0 ∨ t = 1) := by decide

private lemma Xv_force : ∀ t : Fin 16,
    Xv.all (fun x => q0b (xor16 x t)) = true ↔ (t = 0 ∨ t = 8) := by decide

private lemma couple_02 : ∀ m0 m2 : Fin 16, (m0 = 0 ∨ m0 = 1) → (m2 = 0 ∨ m2 = 8) →
    ((q0b (xor16 1 (xor16 m0 m2)) = true ∧ q0b (xor16 8 (xor16 m0 m2)) = true) ↔
     ((m0 = 0 ∧ m2 = 0) ∨ (m0 = 1 ∧ m2 = 8))) := by decide

private lemma couple_13 : ∀ m1 m3 : Fin 16, (m1 = 0 ∨ m1 = 8) → (m3 = 0 ∨ m3 = 1) →
    ((q0b (xor16 1 (xor16 m1 m3)) = true ∧ q0b (xor16 8 (xor16 m1 m3)) = true) ↔
     ((m1 = 0 ∧ m3 = 0) ∨ (m1 = 8 ∧ m3 = 1))) := by decide

private def needO0 (ma md : Fin 16) : List (Fin 16) :=
  O0.filter (fun x => !(xor (xor (dot16 ma x) (dot16 md x)) (dot16 ma x && dot16 md x)))

private def candO0 (ma md : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter (fun m => (needO0 ma md).all (fun x => dot16 m x))

private lemma O0_rigid_decide :
    ∀ ma md : Fin 16, ∀ mb ∈ candO0 ma md, ∀ mc ∈ candO0 ma md,
      O0.all (fun x => q4b ma mb mc md x) = true →
      (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x) = true := by decide

private lemma O0_rigid (ma mb mc md : Fin 16) (h : ∀ x ∈ O0, q4b ma mb mc md x = true) :
    ∀ x : Fin 16, q4b ma mb mc md x = q0b x := by
  have hmb : mb ∈ candO0 ma md := by
    rw [candO0, List.mem_filter]
    refine ⟨List.mem_finRange mb, List.all_eq_true.mpr (fun x hx => ?_)⟩
    rw [needO0, List.mem_filter] at hx
    have hqx := h x hx.1
    unfold q4b at hqx
    have hnot : xor (xor (dot16 ma x) (dot16 md x)) (dot16 ma x && dot16 md x) = false := by
      simpa using hx.2
    cases ha : dot16 ma x <;> cases hb : dot16 mb x <;>
    cases hc : dot16 mc x <;> cases hd : dot16 md x <;> simp [ha, hb, hc, hd] at hqx hnot ⊢
  have hmc : mc ∈ candO0 ma md := by
    rw [candO0, List.mem_filter]
    refine ⟨List.mem_finRange mc, List.all_eq_true.mpr (fun x hx => ?_)⟩
    rw [needO0, List.mem_filter] at hx
    have hqx := h x hx.1
    unfold q4b at hqx
    have hnot : xor (xor (dot16 ma x) (dot16 md x)) (dot16 ma x && dot16 md x) = false := by
      simpa using hx.2
    cases ha : dot16 ma x <;> cases hb : dot16 mb x <;>
    cases hc : dot16 mc x <;> cases hd : dot16 md x <;> simp [ha, hb, hc, hd] at hqx hnot ⊢
  have hall := O0_rigid_decide ma md mb hmb mc hmc (List.all_eq_true.mpr h)
  intro x
  have hx := List.all_eq_true.mp hall x (List.mem_finRange x)
  simpa using hx

private def cAB (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 0 && bt16 md 1) (bt16 ma 1 && bt16 md 0))
      (xor (bt16 mb 0 && bt16 mc 1) (bt16 mb 1 && bt16 mc 0))
private def cAC (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 0 && bt16 md 2) (bt16 ma 2 && bt16 md 0))
      (xor (bt16 mb 0 && bt16 mc 2) (bt16 mb 2 && bt16 mc 0))
private def cBD (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 1 && bt16 md 3) (bt16 ma 3 && bt16 md 1))
      (xor (bt16 mb 1 && bt16 mc 3) (bt16 mb 3 && bt16 mc 1))
private def cCD (ma mb mc md : Fin 16) : Bool :=
  xor (xor (bt16 ma 2 && bt16 md 3) (bt16 ma 3 && bt16 md 2))
      (xor (bt16 mb 2 && bt16 mc 3) (bt16 mb 3 && bt16 mc 2))
private def cBC (ma mb mc md : Fin 16) : Bool :=
  xor (xor (xor (bt16 ma 0 && bt16 md 3) (bt16 ma 3 && bt16 md 0))
           (xor (bt16 ma 1 && bt16 md 2) (bt16 ma 2 && bt16 md 1)))
      (xor (xor (bt16 mb 0 && bt16 mc 3) (bt16 mb 3 && bt16 mc 0))
           (xor (bt16 mb 1 && bt16 mc 2) (bt16 mb 2 && bt16 mc 1)))

private def crossZero (ma mb mc md : Fin 16) : Bool :=
  !cAB ma mb mc md && !cAC ma mb mc md && !cBD ma mb mc md && !cCD ma mb mc md && !cBC ma mb mc md

private def sqBit (ma mb mc md : Fin 16) (i : ℕ) : Bool :=
  xor (bt16 ma i && bt16 md i) (bt16 mb i && bt16 mc i)

private def list12 : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(1, 2, 4, 8), (1, 4, 2, 8), (3, 2, 15, 10), (3, 15, 2, 10),
   (5, 4, 15, 12), (5, 15, 4, 12), (8, 2, 4, 1), (8, 4, 2, 1),
   (10, 2, 15, 3), (10, 15, 2, 3), (12, 4, 15, 5), (12, 15, 4, 5)]

private def sf16 (ma md : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter (fun x =>
    xor (xor (q0b x) (dot16 ma x)) (xor (dot16 md x) (dot16 ma x && dot16 md x)))

private def cand16 (ma md : Fin 16) : List (Fin 16) :=
  (List.finRange 16).filter (fun m => (sf16 ma md).all (fun x => dot16 m x))

private lemma bc_sf_len4 : ∀ mb mc : Fin 16, mb ≠ 0 → mc ≠ 0 → mb ≠ mc →
    ((List.finRange 16).filter (fun x => dot16 mb x && dot16 mc x)).length = 4 := by decide

private lemma sym12_decide :
    ∀ ma md : Fin 16, (sf16 ma md).length = 4 →
      ∀ mb ∈ cand16 ma md, ∀ mc ∈ cand16 ma md,
        (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x) = true →
        crossZero ma mb mc md = true ∧
        (sqBit ma mb mc md 0 = false → sqBit ma mb mc md 1 = false →
         sqBit ma mb mc md 2 = false → sqBit ma mb mc md 3 = false →
         (ma, mb, mc, md) ∈ list12) := by decide

private lemma list12_length : list12.length = 12 := by decide
private lemma list12_nodup : list12.Nodup := by decide
private lemma list12_sound :
    list12.all (fun t =>
      (List.finRange 16).all (fun x => q4b t.1 t.2.1 t.2.2.1 t.2.2.2 x == q0b x) &&
      crossZero t.1 t.2.1 t.2.2.1 t.2.2.2 &&
      !sqBit t.1 t.2.1 t.2.2.1 t.2.2.2 0 &&
      !sqBit t.1 t.2.1 t.2.2.1 t.2.2.2 1 &&
      !sqBit t.1 t.2.1 t.2.2.1 t.2.2.2 2 &&
      !sqBit t.1 t.2.1 t.2.2.1 t.2.2.2 3) = true := by decide

private def list120 : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun ma =>
    ((List.finRange 16).filter fun md => (sf16 ma md).length == 4).flatMap fun md =>
      (cand16 ma md).flatMap fun mb =>
        ((cand16 ma md).filter fun mc =>
          (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x)).map fun mc =>
            (ma, mb, mc, md)

set_option maxRecDepth 20000 in
private lemma list120_length : list120.length = 120 := by decide
set_option maxRecDepth 20000 in
private lemma list120_nodup : list120.Nodup := by decide
set_option maxRecDepth 20000 in
private lemma list120_sound :
    list120.all (fun t =>
      (List.finRange 16).all (fun x => q4b t.1 t.2.1 t.2.2.1 t.2.2.2 x == q0b x)) = true := by decide

private lemma mem_list120_of_props (ma mb mc md : Fin 16)
    (hsf : (sf16 ma md).length = 4) (hmb : mb ∈ cand16 ma md) (hmc : mc ∈ cand16 ma md)
    (hq : ∀ x : Fin 16, q4b ma mb mc md x = q0b x) :
    (ma, mb, mc, md) ∈ list120 := by
  unfold list120
  rw [List.mem_flatMap]
  refine ⟨ma, List.mem_finRange ma, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨md, List.mem_filter.mpr ⟨List.mem_finRange md, by simp [hsf]⟩, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨mb, hmb, ?_⟩
  rw [List.mem_map]
  refine ⟨mc, List.mem_filter.mpr ⟨hmc, List.all_eq_true.mpr (fun x _ => by simp [hq x])⟩, rfl⟩

private def bK {K : Type} [Field K] (b : Bool) : K := if b then 1 else 0

private lemma bK_and {K : Type} [Field K] (a b : Bool) : bK (K := K) (a && b) = bK a * bK b := by
  cases a <;> cases b <;> simp [bK]

private lemma bK_xor {K : Type} [Field K] [Algebra F K] (a b : Bool) :
    bK (K := K) (xor a b) = bK a + bK b := by
  cases a <;> cases b <;> simp [bK, char2_add_self]

private def evalMask {K : Type} [Field K] (A B C D : K) (m : Fin 16) : K :=
  bK (bt16 m 0) * A + bK (bt16 m 1) * B + bK (bt16 m 2) * C + bK (bt16 m 3) * D

private lemma evalMask_injective {K : Type} [Field K] [Algebra F K]
    (A B C D : K) (hind : LinearIndependent F ![A, B, C, D]) :
    Function.Injective (evalMask A B C D) := by
  intro m1 m2 hEq
  have hsum : ∑ i : Fin 4, (e16.symm m1 i + e16.symm m2 i) • ![A, B, C, D] i = 0 := by
    have hsm : ∀ (m : Fin 16), ∑ i : Fin 4, (e16.symm m i) • ![A, B, C, D] i = evalMask A B C D m := by
      intro m
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalMask]
      have hconv : ∀ (b : Bool) (X : K), (if b then (1 : F) else 0) • X = bK b * X := by
        intro b X; cases b <;> simp [bK]
      simp [e16, hconv]
    simp_rw [add_smul, Finset.sum_add_distrib, hsm, hEq, char2_add_self]
  rw [Fintype.linearIndependent_iff] at hind
  have hc0 := hind _ hsum
  apply e16.symm.injective
  ext i
  exact (zmod2_add_eq_zero_iff _ _).mp (hc0 i)

private lemma evalMask_prod_eq_sq {K : Type} [Field K] [Algebra F K]
    (A B C D : K) (hAD : A * D = B * C) (ma mb mc md : Fin 16)
    (hcross : crossZero ma mb mc md = true) :
    evalMask A B C D ma * evalMask A B C D md + evalMask A B C D mb * evalMask A B C D mc =
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) *
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) := by
  unfold crossZero at hcross
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcross
  rcases hcross with ⟨⟨⟨⟨hAB, hAC⟩, hBD⟩, hCD⟩, hBC⟩
  have h2 : (2 : K) = 0 := char2_two_eq_zero
  have hsq : ∀ b : Bool, bK (K := K) b * bK b = bK b := by
    intro b; cases b <;> simp [bK]
  have hzero : ∀ b : Bool, b = false → bK (K := K) b = 0 := by
    intro b hb; rw [hb]; rfl
  have eAB : bK (K := K) (bt16 ma 0) * bK (bt16 md 1) + bK (bt16 ma 1) * bK (bt16 md 0) +
             bK (bt16 mb 0) * bK (bt16 mc 1) + bK (bt16 mb 1) * bK (bt16 mc 0) = 0 := by
    have := hzero _ hAB; unfold cAB at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eAC : bK (K := K) (bt16 ma 0) * bK (bt16 md 2) + bK (bt16 ma 2) * bK (bt16 md 0) +
             bK (bt16 mb 0) * bK (bt16 mc 2) + bK (bt16 mb 2) * bK (bt16 mc 0) = 0 := by
    have := hzero _ hAC; unfold cAC at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eBD : bK (K := K) (bt16 ma 1) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 1) +
             bK (bt16 mb 1) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 1) = 0 := by
    have := hzero _ hBD; unfold cBD at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eCD : bK (K := K) (bt16 ma 2) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 2) +
             bK (bt16 mb 2) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 2) = 0 := by
    have := hzero _ hCD; unfold cCD at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have eBC : bK (K := K) (bt16 ma 0) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 0) +
             bK (bt16 ma 1) * bK (bt16 md 2) + bK (bt16 ma 2) * bK (bt16 md 1) +
             bK (bt16 mb 0) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 0) +
             bK (bt16 mb 1) * bK (bt16 mc 2) + bK (bt16 mb 2) * bK (bt16 mc 1) = 0 := by
    have := hzero _ hBC; unfold cBC at this
    simpa [bK_xor, bK_and, add_assoc] using this
  have hs0 : bK (K := K) (sqBit ma mb mc md 0) =
      bK (bt16 ma 0) * bK (bt16 md 0) + bK (bt16 mb 0) * bK (bt16 mc 0) := by
    simp [sqBit, bK_xor, bK_and]
  have hs1 : bK (K := K) (sqBit ma mb mc md 1) =
      bK (bt16 ma 1) * bK (bt16 md 1) + bK (bt16 mb 1) * bK (bt16 mc 1) := by
    simp [sqBit, bK_xor, bK_and]
  have hs2 : bK (K := K) (sqBit ma mb mc md 2) =
      bK (bt16 ma 2) * bK (bt16 md 2) + bK (bt16 mb 2) * bK (bt16 mc 2) := by
    simp [sqBit, bK_xor, bK_and]
  have hs3 : bK (K := K) (sqBit ma mb mc md 3) =
      bK (bt16 ma 3) * bK (bt16 md 3) + bK (bt16 mb 3) * bK (bt16 mc 3) := by
    simp [sqBit, bK_xor, bK_and]
  have hrhs :
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) *
      (bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
       bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D) =
      bK (sqBit ma mb mc md 0) * (A * A) + bK (sqBit ma mb mc md 1) * (B * B) +
      bK (sqBit ma mb mc md 2) * (C * C) + bK (sqBit ma mb mc md 3) * (D * D) := by
    set s0 : K := bK (sqBit ma mb mc md 0)
    set s1 : K := bK (sqBit ma mb mc md 1)
    set s2 : K := bK (sqBit ma mb mc md 2)
    set s3 : K := bK (sqBit ma mb mc md 3)
    have hq0 : s0 * s0 = s0 := hsq _
    have hq1 : s1 * s1 = s1 := hsq _
    have hq2 : s2 * s2 = s2 := hsq _
    have hq3 : s3 * s3 = s3 := hsq _
    calc (s0 * A + s1 * B + s2 * C + s3 * D) * (s0 * A + s1 * B + s2 * C + s3 * D)
        = (s0 * s0) * (A * A) + (s1 * s1) * (B * B) + (s2 * s2) * (C * C) + (s3 * s3) * (D * D) +
          (2 : K) * (s0 * s1 * A * B + s0 * s2 * A * C + s0 * s3 * A * D +
                     s1 * s2 * B * C + s1 * s3 * B * D + s2 * s3 * C * D) := by ring
      _ = s0 * (A * A) + s1 * (B * B) + s2 * (C * C) + s3 * (D * D) := by
          rw [hq0, hq1, hq2, hq3, h2]; ring
  rw [hrhs, hs0, hs1, hs2, hs3]
  unfold evalMask
  linear_combination
    (A * B) * eAB + (A * C) * eAC + (B * D) * eBD + (C * D) * eCD + (B * C) * eBC +
    (bK (bt16 ma 0) * bK (bt16 md 3) + bK (bt16 ma 3) * bK (bt16 md 0) +
     bK (bt16 mb 0) * bK (bt16 mc 3) + bK (bt16 mb 3) * bK (bt16 mc 0)) * hAD

private lemma surj_of_linIndep_forms {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {m : ℕ} (fs : Fin m → (K →ₗ[F] F)) (hind : LinearIndependent F fs) :
    Function.Surjective (fun x : K => fun i : Fin m => fs i x) := by
  let Ψ : K →ₗ[F] (Fin m → F) := LinearMap.pi fs
  change Function.Surjective Ψ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  rcases Submodule.exists_isCompl (LinearMap.range Ψ) with ⟨R', hcomp⟩
  have hR'_ne : R' ≠ ⊥ := by
    intro hbot
    apply hne
    have hsup := hcomp.sup_eq_top
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  have hdim_pos : 0 < Module.finrank F R' := by
    by_contra h0
    exact hR'_ne (Submodule.finrank_eq_zero.mp (by omega))
  let bR' := Module.finBasis F R'
  let eP := Submodule.prodEquivOfIsCompl (LinearMap.range Ψ) R' hcomp
  let φ : (Fin m → F) →ₗ[F] F :=
    (LinearMap.proj (⟨0, hdim_pos⟩ : Fin (Module.finrank F R'))).comp
      (bR'.equivFun.toLinearMap.comp ((LinearMap.snd F _ _).comp eP.symm.toLinearMap))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hv := LinearMap.congr_fun h0 ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F)
    have hsym : eP.symm ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F) = (0, bR' ⟨0, hdim_pos⟩) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F) = 0 + ((bR' ⟨0, hdim_pos⟩ : R') : Fin m → F)
      simp
    simp [φ, hsym] at hv
  have hφ_range : ∀ x : K, φ (Ψ x) = 0 := by
    intro x
    have hsym : eP.symm (Ψ x) = (⟨Ψ x, ⟨x, rfl⟩⟩, 0) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change Ψ x = Ψ x + 0; simp
    simp [φ, hsym]
  let c : Fin m → F := fun i => φ (Pi.single i 1)
  have hsum_zero : ∑ i : Fin m, c i • fs i = 0 := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have hΨx : Ψ x = ∑ i : Fin m, (fs i x) • Pi.single i (1 : F) := by
      ext j; simp [Ψ, Finset.sum_apply, Pi.single_apply]
    have h0 := hφ_range x
    rw [hΨx, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    simpa [c, mul_comm] using h0
  rw [Fintype.linearIndependent_iff] at hind
  have hc0 : ∀ i : Fin m, c i = 0 := hind c hsum_zero
  apply hφ_ne
  apply LinearMap.ext; intro v
  have hv : v = ∑ i : Fin m, (v i) • Pi.single i (1 : F) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : φ (Pi.single i 1) = 0 := hc0 i
  rw [this, mul_zero]

private lemma card_fiber_of_surj {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K]
    {m : ℕ} (Ψ : K →ₗ[F] (Fin m → F)) (hsurj : Function.Surjective Ψ)
    (v : Fin m → F) :
    2 ^ m * (Finset.univ.filter (fun x : K => Ψ x = v)).card = 2 ^ Module.finrank F K := by
  classical
  rcases hsurj v with ⟨x0, hx0⟩
  have hshift : (Finset.univ.filter (fun x : K => Ψ x = v)).card =
      Fintype.card (LinearMap.ker Ψ) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x - x0, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx0, sub_self]⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ hEq
      exact sub_left_inj.mp (congrArg Subtype.val hEq)
    · intro ⟨y, hy⟩ _
      refine ⟨x0 + y, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [map_add, hx0, LinearMap.mem_ker.mp hy, add_zero]⟩
      · apply Subtype.ext; simp
  rw [hshift]
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, finrank_top] at hrk
  have hm_eq : Module.finrank F (Fin m → F) = m := by simp
  rw [hm_eq] at hrk
  have hcard_ker : Fintype.card (LinearMap.ker Ψ) = 2 ^ Module.finrank F (LinearMap.ker Ψ) := by
    let b := Module.finBasis F (LinearMap.ker Ψ)
    rw [Fintype.card_congr b.equivFun.toEquiv]; simp [F]
  rw [hcard_ker, ← pow_add, hrk]

private lemma card_preimage_eq_mul_ker {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [DecidableEq K]
    {m : ℕ} (Ψ : K →ₗ[F] (Fin m → F)) (p : (Fin m → F) → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : K => p (Ψ x))).card * Fintype.card (LinearMap.range Ψ) =
      (Finset.univ.filter (fun v : LinearMap.range Ψ => p v.1)).card * Fintype.card K := by
  classical
  have hker_card : ∀ v : LinearMap.range Ψ,
      (Finset.univ.filter (fun x : K => Ψ x = v.1)).card = Fintype.card (LinearMap.ker Ψ) := by
    intro ⟨v, x0, hx0⟩
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x - x0, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx0, sub_self]⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ hEq
      exact sub_left_inj.mp (congrArg Subtype.val hEq)
    · intro ⟨y, hy⟩ _
      refine ⟨x0 + y, ?_, Subtype.ext (by simp)⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_add, hx0, LinearMap.mem_ker.mp hy, add_zero]⟩
  have hpart : ∀ q : (Fin m → F) → Prop, [DecidablePred q] →
      (Finset.univ.filter (fun x : K => q (Ψ x))).card =
        (Finset.univ.filter (fun v : LinearMap.range Ψ => q v.1)).card *
          Fintype.card (LinearMap.ker Ψ) := by
    intro q _
    have hbiU : Finset.univ.filter (fun x : K => q (Ψ x)) =
        (Finset.univ.filter (fun v : LinearMap.range Ψ => q v.1)).biUnion
          (fun v => Finset.univ.filter (fun x : K => Ψ x = v.1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hq; exact ⟨⟨Ψ x, ⟨x, rfl⟩⟩, hq, rfl⟩
      · rintro ⟨v, hqv, hEq⟩; rw [hEq]; exact hqv
    rw [hbiU, Finset.card_biUnion]
    · simp_rw [hker_card]
      rw [Finset.sum_const, smul_eq_mul]
    · intro v1 _ v2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (Subtype.ext (h1.symm.trans h2))
  have h1 := hpart p
  have h2 := hpart (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at h2
  rw [h1, h2]
  ring

section FieldMaximal

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]

private def Feasible (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
    ∀ z ∈ Z,
      let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F := fun i j => f i (z⁻¹ * u j)
      H (0, 0) (0, 0) + H (0, 1) (0, 1) +
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0

private def Maximal (Z : Finset K) : Prop :=
  Feasible Z ∧ ∀ z : K, z ≠ 0 → z ∉ Z → ¬ Feasible (insert z Z)

private noncomputable def Knz [Fintype K] : Finset K := Finset.univ.erase 0

omit [Algebra F K] [FiniteDimensional F K] in
private lemma mem_Knz [Fintype K] (z : K) : z ∈ (Knz (K := K)) ↔ z ≠ 0 := by
  simp [Knz]

private noncomputable def MaxSet [Fintype K] : Finset (Finset K) := by
  classical
  exact (Knz (K := K)).powerset.filter Maximal

omit [FiniteDimensional F K] in
private lemma mem_MaxSet [Fintype K] (S : Finset K) : S ∈ (MaxSet (K := K)) ↔ Maximal S := by
  classical
  unfold MaxSet
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · intro hM
    exact ⟨fun z hz => (mem_Knz z).mpr (fun h0 => hM.1.1 (h0 ▸ hz)), hM⟩

omit [DecidableEq K] [FiniteDimensional F K] in
private lemma Feasible_sub {Z Z' : Finset K} (hZ : Feasible Z) (hsub : Z' ⊆ Z) : Feasible Z' := by
  rcases hZ with ⟨h0, u, f, huf⟩
  exact ⟨fun h => h0 (hsub h), u, f, fun z hz => huf z (hsub hz)⟩

private noncomputable def supp3 [Fintype K] (tr : K →ₗ[F] F) (t : K × K × K) : Finset K :=
  (Knz (K := K)).filter (fun z =>
    Q4 (mulForm tr t.2.1) (mulForm tr (t.2.1 * t.1))
       (mulForm tr t.2.2) (mulForm tr (t.2.2 * t.1)) z⁻¹ ≠ 0)

omit [FiniteDimensional F K] in
private lemma supp3_feasible [Fintype K] (tr : K →ₗ[F] F) (t : K × K × K) :
    Feasible (supp3 tr t) := by
  rcases t with ⟨u1, r0, r1⟩
  refine ⟨fun h => (mem_Knz 0).mp (Finset.mem_filter.mp h).1 rfl,
          fun p => if p.2 = 0 then 1 else u1,
          fun p => if p.2 = 0 then mulForm tr r0 else mulForm tr r1, ?_⟩
  intro z hz
  have hq := (Finset.mem_filter.mp hz).2
  have hmul : ∀ (r u x : K), (mulForm tr r) (x * u) = (mulForm tr (r * u)) x := by
    intro r u x; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one]
  rw [hmul r0 u1 z⁻¹, hmul r1 u1 z⁻¹]
  exact hq

private lemma MaxSet_in_supp3 [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (S : Finset K) (hS : S ∈ (MaxSet (K := K))) :
    ∃ t : K × K × K, S = supp3 tr t := by
  have htr_bij := mulForm_bijective tr htr
  have hM := (mem_MaxSet S).mp hS
  rcases hM.1 with ⟨h0S, u, f, huf⟩
  rcases htr_bij.2 (f (0, 0)) with ⟨r0, hr0⟩
  rcases htr_bij.2 (f (0, 1)) with ⟨r1, hr1⟩
  have hEq_of_sub : ∀ t : K × K × K, S ⊆ supp3 tr t → S = supp3 tr t := by
    intro t hsub
    apply Finset.Subset.antisymm hsub
    intro z hz
    by_contra hzS
    have hz0 : z ≠ 0 := (mem_Knz z).mp (Finset.mem_filter.mp hz).1
    exact hM.2 z hz0 hzS (Feasible_sub (supp3_feasible tr t) (Finset.insert_subset hz hsub))
  by_cases hu0 : u (0, 0) = 0
  · refine ⟨(0, r1 * u (0, 1), 0), hEq_of_sub _ (fun z hz => ?_)⟩
    rw [supp3, Finset.mem_filter]
    refine ⟨(mem_Knz z).mpr (fun h0 => h0S (h0 ▸ hz)), ?_⟩
    have hval := huf z hz
    dsimp only at hval
    rw [hu0, mul_zero, map_zero, map_zero] at hval
    simp only [zero_add, zero_mul, add_zero] at hval
    have hd_eq : f (0, 1) (z⁻¹ * u (0, 1)) = mulForm tr (r1 * u (0, 1)) z⁻¹ := by
      rw [← hr1]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    rw [hd_eq] at hval
    unfold Q4
    simp only [mul_zero]
    have h0f : mulForm tr 0 z⁻¹ = 0 := by simp [mulForm]
    rw [h0f]
    simpa using hval
  · refine ⟨(u (0, 1) / u (0, 0), r0 * u (0, 0), r1 * u (0, 0)), hEq_of_sub _ (fun z hz => ?_)⟩
    rw [supp3, Finset.mem_filter]
    refine ⟨(mem_Knz z).mpr (fun h0 => h0S (h0 ▸ hz)), ?_⟩
    have hval := huf z hz
    dsimp only at hval
    have h00 : f (0, 0) (z⁻¹ * u (0, 0)) = mulForm tr (r0 * u (0, 0)) z⁻¹ := by
      rw [← hr0]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h01 : f (0, 0) (z⁻¹ * u (0, 1)) = mulForm tr (r0 * u (0, 0) * (u (0, 1) / u (0, 0))) z⁻¹ := by
      rw [← hr0, mul_assoc, mul_div_cancel₀ _ hu0]
      dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h10 : f (0, 1) (z⁻¹ * u (0, 0)) = mulForm tr (r1 * u (0, 0)) z⁻¹ := by
      rw [← hr1]; dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    have h11 : f (0, 1) (z⁻¹ * u (0, 1)) = mulForm tr (r1 * u (0, 0) * (u (0, 1) / u (0, 0))) z⁻¹ := by
      rw [← hr1, mul_assoc, mul_div_cancel₀ _ hu0]
      dsimp only [mulForm, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
    rw [h00, h01, h10, h11] at hval
    exact hval

private noncomputable def M_r4 [Fintype K] (tr : K →ₗ[F] F) (A B C D : K) : Finset K :=
  (Knz (K := K)).filter (fun z =>
    Q4 (mulForm tr A) (mulForm tr B) (mulForm tr C) (mulForm tr D) z⁻¹ ≠ 0)

omit [DecidableEq K] in
private lemma linIndep_mulForm4 (tr : K →ₗ[F] F) (htr : tr ≠ 0) (A B C D : K)
    (hindK : LinearIndependent F ![A, B, C, D]) :
    LinearIndependent F ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D] := by
  have htr_bij := mulForm_bijective tr htr
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hlin : mulForm tr (∑ i : Fin 4, c i • ![A, B, C, D] i) = 0 := by
    ext x
    have hx := LinearMap.congr_fun hsum x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hx
    rw [Fin.sum_univ_four] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx ⊢
    simpa [mulForm, add_mul, smul_mul_assoc, map_add, map_smul] using hx
  have h0 : ∑ i : Fin 4, c i • ![A, B, C, D] i = 0 :=
    htr_bij.1 (by rw [hlin]; ext x; simp [mulForm])
  rw [Fintype.linearIndependent_iff] at hindK
  exact hindK c h0

private lemma M_r4_props [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (hk4 : 4 ≤ Module.finrank F K) (A B C D : K) (hAD : A * D = B * C)
    (hindK : LinearIndependent F ![A, B, C, D]) :
    M_r4 tr A B C D ∈ (MaxSet (K := K)) ∧ (M_r4 tr A B C D).card = 10 * 2 ^ (Module.finrank F K - 4) := by
  classical
  set k := Module.finrank F K
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardK : Fintype.card K = 2 ^ k := (dual_card_eq (K := K)).1
  have hA_ne : A ≠ 0 := by have := hindK.ne_zero (0 : Fin 4); simpa using this
  have hindF := linIndep_mulForm4 tr htr A B C D hindK
  let Ψ : K →ₗ[F] (Fin 4 → F) :=
    LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
  have hsurj : Function.Surjective Ψ := surj_of_linIndep_forms _ hindF
  have hFeas : Feasible (M_r4 tr A B C D) := by
    refine ⟨fun h => (mem_Knz 0).mp (Finset.mem_filter.mp h).1 rfl,
            fun p => if p.2 = 0 then A else B,
            fun p => if p.2 = 0 then tr else mulForm tr (C / A), ?_⟩
    intro z hz
    have hq := (Finset.mem_filter.mp hz).2
    have h00 : tr (z⁻¹ * A) = mulForm tr A z⁻¹ := by dsimp [mulForm]; congr 1; ring
    have h01 : tr (z⁻¹ * B) = mulForm tr B z⁻¹ := by dsimp [mulForm]; congr 1; ring
    have h10 : mulForm tr (C / A) (z⁻¹ * A) = mulForm tr C z⁻¹ := by
      dsimp [mulForm]; congr 1
      calc (C / A) * (z⁻¹ * A) = ((C / A) * A) * z⁻¹ := by ring
        _ = C * z⁻¹ := by rw [div_mul_cancel₀ _ hA_ne]
    have h11 : mulForm tr (C / A) (z⁻¹ * B) = mulForm tr D z⁻¹ := by
      dsimp [mulForm]; congr 1
      have hD : C / A * B = D := by
        apply mul_left_cancel₀ hA_ne
        calc A * (C / A * B) = (A * (C / A)) * B := by ring
          _ = C * B := by rw [mul_div_cancel₀ _ hA_ne]
          _ = B * C := mul_comm C B
          _ = A * D := hAD.symm
      calc (C / A) * (z⁻¹ * B) = (C / A * B) * z⁻¹ := by ring
        _ = D * z⁻¹ := by rw [hD]
    dsimp only
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [h00, h01, h10, h11]
    exact hq
  have h2k : 2 ^ k = 16 * 2 ^ (k - 4) := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, ← pow_add]; congr 1; omega
  have hZ_card : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card = 6 * 2 ^ (k - 4) := by
    have hpre := card_preimage_eq_mul_ker Ψ (fun v => q0F v = 0)
    have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hcardR : Fintype.card (LinearMap.range Ψ) = 16 := by
      let eR : (LinearMap.range Ψ) ≃ (Fin 4 → F) :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, hsurj v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eR]; simp [F]
    have hcardZ0 : (Finset.univ.filter (fun v : LinearMap.range Ψ => q0F v.1 = 0)).card = 6 := by
      have hbij : (Finset.univ.filter (fun v : LinearMap.range Ψ => q0F v.1 = 0)).card =
          (Finset.univ.filter (fun x : Fin 16 => q0b x = false)).card := by
        refine Finset.card_bij (fun v _ => e16 v.1) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (q0F_iff_q0b v.1).mp (Finset.mem_filter.mp hv).2⟩
        · intro v1 _ v2 _ hEq; exact Subtype.ext (e16.injective hEq)
        · intro x hx
          have hmem : e16.symm x ∈ LinearMap.range Ψ := by rw [hrange]; trivial
          refine ⟨⟨e16.symm x, hmem⟩, ?_, e16.apply_symm_apply x⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (q0F_iff_q0b _).mpr (by rw [e16.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2)⟩
      rw [hbij]; decide
    rw [hcardR, hcardZ0, hcardK, h2k] at hpre
    omega
  have hM_card : (M_r4 tr A B C D).card = 10 * 2 ^ (k - 4) := by
    have hbij : (M_r4 tr A B C D).card =
        (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)).card := by
      refine Finset.card_bij (fun z _ => z⁻¹) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z1 _ z2 _ hEq; exact inv_injective hEq
      · intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => hne (by subst h0; simp [q0F])
        refine ⟨x⁻¹, ?_, inv_inv x⟩
        rw [M_r4, Finset.mem_filter]
        exact ⟨(mem_Knz _).mpr (inv_ne_zero hx0), by rw [inv_inv]; exact hne⟩
    have htot : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card +
        (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)).card = 2 ^ k := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0))
          (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)) ∪
          (Finset.univ.filter (fun x : K => q0F (Ψ x) ≠ 0)) = Finset.univ := by
        ext x; simp [em]
      rw [hu, Finset.card_univ, hcardK]
    rw [hbij]; omega
  have hMax : Maximal (M_r4 tr A B C D) := by
    refine ⟨hFeas, fun z0 hz0 hzM hFins => ?_⟩
    rcases hFins with ⟨_, u, f, huf⟩
    let mkL : (K →ₗ[F] F) → K → (K →ₗ[F] F) := fun g t =>
      { toFun := fun x => g (x * t)
        map_add' := fun x y => by rw [add_mul, map_add]
        map_smul' := fun r x => by simp [map_smul] }
    let a' := mkL (f (0, 0)) (u (0, 0))
    let b' := mkL (f (0, 0)) (u (0, 1))
    let c' := mkL (f (0, 1)) (u (0, 0))
    let d' := mkL (f (0, 1)) (u (0, 1))
    let Ψ' : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![a', b', c', d']
    have hZsub : Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0) ⊆
        Finset.univ.filter (fun x : K => q0F (Ψ x) = 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hne0
      have hx0 : x ≠ 0 := fun h0 => hne0 (by subst h0; simp [q0F])
      have hmem : x⁻¹ ∈ M_r4 tr A B C D := Finset.mem_filter.mpr
        ⟨(mem_Knz _).mpr (inv_ne_zero hx0), by rw [inv_inv]; exact hne0⟩
      have hq' := huf x⁻¹ (Finset.mem_insert_of_mem hmem)
      rw [inv_inv] at hq'
      exact hq' hx.2
    have hmiss : z0⁻¹ ∈ Finset.univ.filter (fun x : K => q0F (Ψ x) = 0) ∧
        z0⁻¹ ∉ Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0) := by
      constructor
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hne0
        exact hzM (Finset.mem_filter.mpr ⟨(mem_Knz z0).mpr hz0, hne0⟩)
      · intro hmem
        exact huf z0 (Finset.mem_insert_self z0 _) (Finset.mem_filter.mp hmem).2
    have hlt : (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card <
        (Finset.univ.filter (fun x : K => q0F (Ψ x) = 0)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hZsub |>.mpr ⟨z0⁻¹, hmiss.1, hmiss.2⟩)
    have hpre' := card_preimage_eq_mul_ker Ψ' (fun v => q0F v = 0)
    have hR'pos : 0 < Fintype.card (LinearMap.range Ψ') := Fintype.card_pos_iff.mpr ⟨0⟩
    rcases q0F_subspace_dichotomy (LinearMap.range Ψ') with hge | ⟨heq4, hclosed⟩
    · have hmul : 3 * 2 ^ k * Fintype.card (LinearMap.range Ψ') ≤
          8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ') := by
        calc 3 * 2 ^ k * Fintype.card (LinearMap.range Ψ')
            = 3 * Fintype.card (LinearMap.range Ψ') * Fintype.card K := by rw [hcardK]; ring
          _ ≤ 8 * (Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K :=
              Nat.mul_le_mul_right _ hge
          _ = 8 * ((Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K) := by ring
          _ = 8 * ((Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ')) := by rw [hpre']
          _ = 8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card * Fintype.card (LinearMap.range Ψ') := by ring
      have h3le : 3 * 2 ^ k ≤ 8 * (Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)).card :=
        Nat.le_of_mul_le_mul_right hmul hR'pos
      omega
    · let Z' := Finset.univ.filter (fun x : K => q0F (Ψ' x) = 0)
      have hZ'card : 4 * Z'.card = 2 ^ k := by
        have hmul : 4 * Z'.card * Fintype.card (LinearMap.range Ψ') =
            2 ^ k * Fintype.card (LinearMap.range Ψ') := by
          calc 4 * Z'.card * Fintype.card (LinearMap.range Ψ')
              = 4 * (Z'.card * Fintype.card (LinearMap.range Ψ')) := by ring
            _ = 4 * ((Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card * Fintype.card K) := by rw [hpre']
            _ = (4 * (Finset.univ.filter (fun v : LinearMap.range Ψ' => q0F v.1 = 0)).card) * Fintype.card K := by ring
            _ = Fintype.card (LinearMap.range Ψ') * Fintype.card K := by rw [heq4]
            _ = 2 ^ k * Fintype.card (LinearMap.range Ψ') := by rw [hcardK, mul_comm]
        exact Nat.eq_of_mul_eq_mul_right hR'pos hmul
      have hZ'add : ∀ x y : K, x ∈ Z' → y ∈ Z' → x + y ∈ Z' := by
        intro x y hx hy
        rw [Finset.mem_filter] at hx hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcl := hclosed ⟨Ψ' x, ⟨x, rfl⟩⟩ ⟨Ψ' y, ⟨y, rfl⟩⟩ hx.2 hy.2
        rwa [← map_add] at hcl
      let Im : Finset (Fin 16) := Z'.image (fun x => e16 (Ψ x))
      have hIm_le2 : Im.card ≤ 2 := by
        by_contra hgt2
        have hIm_q0 : ∀ m ∈ Im, q0b m = false := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
          exact (q0F_iff_q0b (Ψ x)).mp (Finset.mem_filter.mp (hZsub hx)).2
        have hIm_add : ∀ m1 ∈ Im, ∀ m2 ∈ Im, xor16 m1 m2 ∈ Im := by
          intro m1 hm1 m2 hm2
          rcases Finset.mem_image.mp hm1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hm2 with ⟨x2, hx2, rfl⟩
          exact Finset.mem_image.mpr ⟨x1 + x2, hZ'add x1 x2 hx1 hx2, by rw [map_add, e16_add]⟩
        have hIm_ne0 : 1 < (Im.erase 0).card := by
          by_cases h0 : (0 : Fin 16) ∈ Im
          · rw [Finset.card_erase_of_mem h0]; omega
          · rw [Finset.erase_eq_of_notMem h0]; omega
        rcases Finset.one_lt_card.mp hIm_ne0 with ⟨u, hu, v, hv, huv⟩
        rcases Finset.mem_erase.mp hu with ⟨hu0, huIm⟩
        rcases Finset.mem_erase.mp hv with ⟨hv0, hvIm⟩
        have hq1 := q0b_no_subspace2 u v hu0 hv0 huv (hIm_q0 u huIm) (hIm_q0 v hvIm)
        have hq0 := hIm_q0 (xor16 u v) (hIm_add u huIm v hvIm)
        rw [hq1] at hq0
        exact absurd hq0 (by decide)
      have hZ'le : Z'.card ≤ Im.card * 2 ^ (k - 4) := by
        have hsub_biU : Z' ⊆ Im.biUnion (fun m => Finset.univ.filter (fun x : K => Ψ x = e16.symm m)) := by
          intro x hx
          rw [Finset.mem_biUnion]
          refine ⟨e16 (Ψ x), Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact (e16.symm_apply_apply (Ψ x)).symm
        calc Z'.card
            ≤ (Im.biUnion (fun m => Finset.univ.filter (fun x : K => Ψ x = e16.symm m))).card :=
              Finset.card_le_card hsub_biU
          _ ≤ ∑ m ∈ Im, (Finset.univ.filter (fun x : K => Ψ x = e16.symm m)).card :=
              Finset.card_biUnion_le
          _ = ∑ _m ∈ Im, 2 ^ (k - 4) := by
              refine Finset.sum_congr rfl (fun m _ => ?_)
              have hf := card_fiber_of_surj Ψ hsurj (e16.symm m)
              change 16 * _ = 2 ^ k at hf
              omega
          _ = Im.card * 2 ^ (k - 4) := by rw [Finset.sum_const, smul_eq_mul]
      have hpos : 0 < 2 ^ (k - 4) := pow_pos (by omega) _
      have : Z'.card ≤ 2 * 2 ^ (k - 4) := le_trans hZ'le (Nat.mul_le_mul_right _ hIm_le2)
      omega
  exact ⟨(mem_MaxSet _).mpr hMax, hM_card⟩

omit [DecidableEq K] [FiniteDimensional F K] in
private lemma mulForm_evalMask (tr : K →ₗ[F] F) (A B C D : K) (m : Fin 16) (x : K) :
    mulForm tr (evalMask A B C D m) x =
      if dot16 m (e16 ![mulForm tr A x, mulForm tr B x, mulForm tr C x, mulForm tr D x]) then 1 else 0 := by
  have hmul_bK : ∀ (b : Bool) (X : K), mulForm tr (bK b * X) x =
      (if b then 1 else 0) * mulForm tr X x := by
    intro b X; cases b <;> simp [bK, mulForm]
  have hadd_m : ∀ (X Y : K), mulForm tr (X + Y) x = mulForm tr X x + mulForm tr Y x := by
    intro X Y; simp [mulForm, add_mul]
  unfold evalMask
  rw [hadd_m, hadd_m, hadd_m, hmul_bK, hmul_bK, hmul_bK, hmul_bK]
  have hdot : ∀ (a b : Fin 16),
      (if bt16 a 0 then (1 : F) else 0) * e16.symm b 0 +
      (if bt16 a 1 then (1 : F) else 0) * e16.symm b 1 +
      (if bt16 a 2 then (1 : F) else 0) * e16.symm b 2 +
      (if bt16 a 3 then (1 : F) else 0) * e16.symm b 3 =
      if dot16 a b then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  let v : Fin 4 → F := ![mulForm tr A x, mulForm tr B x, mulForm tr C x, mulForm tr D x]
  have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
  change (if bt16 m 0 then (1 : F) else 0) * v 0 +
         (if bt16 m 1 then (1 : F) else 0) * v 1 +
         (if bt16 m 2 then (1 : F) else 0) * v 2 +
         (if bt16 m 3 then (1 : F) else 0) * v 3 =
         if dot16 m (e16 v) then 1 else 0
  have h0' : v 0 = e16.symm (e16 v) 0 := congrFun hv 0
  have h1' : v 1 = e16.symm (e16 v) 1 := congrFun hv 1
  have h2' : v 2 = e16.symm (e16 v) 2 := congrFun hv 2
  have h3' : v 3 = e16.symm (e16 v) 3 := congrFun hv 3
  calc (if bt16 m 0 then (1 : F) else 0) * v 0 +
       (if bt16 m 1 then (1 : F) else 0) * v 1 +
       (if bt16 m 2 then (1 : F) else 0) * v 2 +
       (if bt16 m 3 then (1 : F) else 0) * v 3
      = (if bt16 m 0 then (1 : F) else 0) * e16.symm (e16 v) 0 +
        (if bt16 m 1 then (1 : F) else 0) * e16.symm (e16 v) 1 +
        (if bt16 m 2 then (1 : F) else 0) * e16.symm (e16 v) 2 +
        (if bt16 m 3 then (1 : F) else 0) * e16.symm (e16 v) 3 := by
        rw [h0', h1', h2', h3']
    _ = if dot16 m (e16 v) then 1 else 0 := hdot m (e16 v)

omit [DecidableEq K] [FiniteDimensional F K] in
private lemma Q4_evalMask_eq (tr : K →ₗ[F] F) (A B C D : K) (ma mb mc md : Fin 16)
    (hall : ∀ x : Fin 16, q4b ma mb mc md x = q0b x) (x : K) :
    Q4 (mulForm tr (evalMask A B C D ma)) (mulForm tr (evalMask A B C D mb))
       (mulForm tr (evalMask A B C D mc)) (mulForm tr (evalMask A B C D md)) x =
    Q4 (mulForm tr A) (mulForm tr B) (mulForm tr C) (mulForm tr D) x := by
  let v : Fin 4 → F := ![mulForm tr A x, mulForm tr B x, mulForm tr C x, mulForm tr D x]
  let vx : Fin 16 := e16 v
  have hQ_lhs : Q4 (mulForm tr (evalMask A B C D ma)) (mulForm tr (evalMask A B C D mb))
      (mulForm tr (evalMask A B C D mc)) (mulForm tr (evalMask A B C D md)) x =
      if q4b ma mb mc md vx then 1 else 0 := by
    unfold Q4
    rw [mulForm_evalMask, mulForm_evalMask, mulForm_evalMask, mulForm_evalMask]
    change (if dot16 ma vx then 1 else 0) + (if dot16 md vx then 1 else 0) +
           (if dot16 ma vx then 1 else 0) * (if dot16 md vx then 1 else 0) +
           (if dot16 mb vx then 1 else 0) * (if dot16 mc vx then 1 else 0) = _
    unfold q4b
    cases dot16 ma vx <;> cases dot16 mb vx <;> cases dot16 mc vx <;> cases dot16 md vx <;> decide
  have hQ_rhs : Q4 (mulForm tr A) (mulForm tr B) (mulForm tr C) (mulForm tr D) x =
      if q0b vx then 1 else 0 := by
    change q0F v = if q0b (e16 v) then 1 else 0
    have hiff := q0F_eq_one_iff_q0b v
    rcases zmod2_cases (q0F v) with hq | hq <;> cases hb : q0b (e16 v) <;> simp [hq, hb] at hiff ⊢
  rw [hQ_lhs, hQ_rhs, hall vx]

private lemma quad_all_eq_list120 [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (A B C D : K) (hindK : LinearIndependent F ![A, B, C, D]) :
    let Ψ : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
    let Qset : Finset (K × K × K × K) := Finset.univ.filter (fun t =>
      ∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x))
    Qset = list120.toFinset.image (fun m =>
      (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) ∧
    Qset.card = 120 ∧
    ∀ t ∈ Qset, LinearIndependent F ![t.1, t.2.1, t.2.2.1, t.2.2.2] := by
  classical
  dsimp only
  have htr_bij := mulForm_bijective tr htr
  have hindF := linIndep_mulForm4 tr htr A B C D hindK
  let Ψ : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
  have hsurj : Function.Surjective Ψ := surj_of_linIndep_forms _ hindF
  rcases hsurj ![1, 0, 0, 0] with ⟨v0, hv0⟩
  rcases hsurj ![0, 1, 0, 0] with ⟨v1, hv1⟩
  rcases hsurj ![0, 0, 1, 0] with ⟨v2, hv2⟩
  rcases hsurj ![0, 0, 0, 1] with ⟨v3, hv3⟩
  let vs : Fin 4 → K := ![v0, v1, v2, v3]
  have hΨvs : ∀ i j : Fin 4, Ψ (vs i) j = if i = j then 1 else 0 := by
    have hv0' : Ψ v0 = ![1, 0, 0, 0] := hv0
    have hv1' : Ψ v1 = ![0, 1, 0, 0] := hv1
    have hv2' : Ψ v2 = ![0, 0, 1, 0] := hv2
    have hv3' : Ψ v3 = ![0, 0, 0, 1] := hv3
    intro i j; fin_cases i
    · change Ψ v0 j = _; rw [hv0']; fin_cases j <;> decide
    · change Ψ v1 j = _; rw [hv1']; fin_cases j <;> decide
    · change Ψ v2 j = _; rw [hv2']; fin_cases j <;> decide
    · change Ψ v3 j = _; rw [hv3']; fin_cases j <;> decide
  have hQ_lin : ∀ t : K × K × K × K,
      (∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x)) →
      let Ψ' : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr t.1, mulForm tr t.2.1, mulForm tr t.2.2.1, mulForm tr t.2.2.2]
      LinearMap.ker Ψ' = LinearMap.ker Ψ ∧ LinearIndependent F ![t.1, t.2.1, t.2.2.1, t.2.2.2] := by
    rintro ⟨A', B', C', D'⟩ hQeq
    dsimp only
    let Ψ' : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A', mulForm tr B', mulForm tr C', mulForm tr D']
    have hker_sub : LinearMap.ker Ψ' ≤ LinearMap.ker Ψ := by
      intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      apply q0F_nondeg (Ψ y)
      intro u
      rcases hsurj u with ⟨x, rfl⟩
      have h1 : q0F (Ψ (x + y)) = q0F (Ψ' (x + y)) := (hQeq (x + y)).symm
      have h2 : q0F (Ψ x) = q0F (Ψ' x) := (hQeq x).symm
      have h3 : q0F (Ψ y) = q0F (Ψ' y) := (hQeq y).symm
      rw [← map_add, h1, h2, h3, map_add, hy, add_zero]
      simp [q0F, zmod2_add_self]
    have hfin1 := LinearMap.finrank_range_add_finrank_ker Ψ
    have hfin2 := LinearMap.finrank_range_add_finrank_ker Ψ'
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hfin1
    have hle4 : Module.finrank F (LinearMap.range Ψ') ≤ 4 := by
      calc Module.finrank F (LinearMap.range Ψ') ≤ Module.finrank F (Fin 4 → F) := Submodule.finrank_le _
        _ = 4 := by simp
    have hker_le : Module.finrank F (LinearMap.ker Ψ') ≤ Module.finrank F (LinearMap.ker Ψ) :=
      Submodule.finrank_mono hker_sub
    have h4eq : Module.finrank F (Fin 4 → F) = 4 := by simp
    rw [h4eq] at hfin1
    have hker_eq : LinearMap.ker Ψ' = LinearMap.ker Ψ :=
      Submodule.eq_of_le_of_finrank_eq hker_sub (by omega)
    have hrange' : LinearMap.range Ψ' = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    have hsurj' : Function.Surjective Ψ' := LinearMap.range_eq_top.mp hrange'
    have hind' : LinearIndependent F ![A', B', C', D'] := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum j
      rcases hsurj' (Pi.single j 1) with ⟨xj, hxj⟩
      have h0 : mulForm tr (∑ i : Fin 4, c i • ![A', B', C', D'] i) xj = 0 := by
        rw [hsum]; simp [mulForm]
      have hlin : mulForm tr (∑ i : Fin 4, c i • ![A', B', C', D'] i) xj =
          ∑ i : Fin 4, c i * Ψ' xj i := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp [mulForm, add_mul, map_add, map_smul, Ψ']
      rw [hlin, hxj] at h0
      simpa [Pi.single_apply] using h0
    exact ⟨hker_eq, hind'⟩
  have hset_eq : Finset.univ.filter (fun t : K × K × K × K =>
      ∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x)) =
      list120.toFinset.image (fun m =>
        (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) := by
    ext ⟨A', B', C', D'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
    constructor
    · intro hQeq
      rcases hQ_lin (A', B', C', D') hQeq with ⟨hker_eq, hindK'⟩
      let Ψ' : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A', mulForm tr B', mulForm tr C', mulForm tr D']
      have hmask_of : ∀ R : K, (∀ y ∈ LinearMap.ker Ψ, mulForm tr R y = 0) →
          let m : Fin 16 := e16 (fun i => mulForm tr R (vs i))
          R = evalMask A B C D m ∧
          ∀ x : Fin 16, (mulForm tr R (∑ i : Fin 4, (e16.symm x i) • vs i) = 1) ↔ dot16 m x = true := by
        intro R hRv
        let m : Fin 16 := e16 (fun i => mulForm tr R (vs i))
        have hdecomp : ∀ x : K, mulForm tr R x = ∑ i : Fin 4, (mulForm tr R (vs i)) * (Ψ x i) := by
          intro x
          let y := x - ∑ i : Fin 4, (Ψ x i) • vs i
          have hy : y ∈ LinearMap.ker Ψ := by
            rw [LinearMap.mem_ker]; ext j
            simp only [y, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hΨvs]
            simp
          have hyR := hRv y hy
          simp only [y, map_sub, map_sum, map_smul, smul_eq_mul] at hyR
          rw [sub_eq_zero.mp hyR]
          refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        have hReq : R = evalMask A B C D m := by
          apply htr_bij.1; ext x; rw [hdecomp x]; unfold evalMask
          have hmul_bK : ∀ (b : Bool) (X : K), mulForm tr (bK b * X) x =
              (if b then 1 else 0) * mulForm tr X x := by
            intro b X; cases b <;> simp [bK, mulForm]
          have hadd_m : ∀ (X Y : K), mulForm tr (X + Y) x = mulForm tr X x + mulForm tr Y x := by
            intro X Y; simp [mulForm, add_mul]
          rw [hadd_m, hadd_m, hadd_m, hmul_bK, hmul_bK, hmul_bK, hmul_bK, Fin.sum_univ_four]
          have hci : ∀ i : Fin 4, (if bt16 m i.val then (1 : F) else 0) = mulForm tr R (vs i) := fun i =>
            congrFun (e16.symm_apply_apply (fun j => mulForm tr R (vs j))) i
          have hci0 : (if bt16 m 0 then (1 : F) else 0) = mulForm tr R (vs 0) := hci 0
          have hci1 : (if bt16 m 1 then (1 : F) else 0) = mulForm tr R (vs 1) := hci 1
          have hci2 : (if bt16 m 2 then (1 : F) else 0) = mulForm tr R (vs 2) := hci 2
          have hci3 : (if bt16 m 3 then (1 : F) else 0) = mulForm tr R (vs 3) := hci 3
          rw [hci0, hci1, hci2, hci3]; rfl
        refine ⟨hReq, fun x => ?_⟩
        rw [map_sum]; simp only [map_smul, smul_eq_mul]
        have hci : ∀ i : Fin 4, mulForm tr R (vs i) = e16.symm m i := fun i =>
          (congrFun (e16.symm_apply_apply (fun j => mulForm tr R (vs j))) i).symm
        simp_rw [hci]
        rw [show (e16 fun i => e16.symm m i) = m from e16.apply_symm_apply m]
        have hdot1 : ∀ (a b : Fin 16),
            (∑ i : Fin 4, (e16.symm b i) * (e16.symm a i) = 1) ↔ dot16 a b = true := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        exact hdot1 m x
      have hvan : ∀ i : Fin 4, ∀ y ∈ LinearMap.ker Ψ,
          ![mulForm tr A', mulForm tr B', mulForm tr C', mulForm tr D'] i y = 0 := by
        intro i y hy; rw [← hker_eq, LinearMap.mem_ker] at hy; exact congrFun hy i
      rcases hmask_of A' (hvan 0) with ⟨hA'm, hA'd⟩
      rcases hmask_of B' (hvan 1) with ⟨hB'm, hB'd⟩
      rcases hmask_of C' (hvan 2) with ⟨hC'm, hC'd⟩
      rcases hmask_of D' (hvan 3) with ⟨hD'm, hD'd⟩
      let ma := e16 (fun i => mulForm tr A' (vs i))
      let mb := e16 (fun i => mulForm tr B' (vs i))
      let mc := e16 (fun i => mulForm tr C' (vs i))
      let md := e16 (fun i => mulForm tr D' (vs i))
      change A' = evalMask A B C D ma at hA'm
      change B' = evalMask A B C D mb at hB'm
      change C' = evalMask A B C D mc at hC'm
      change D' = evalMask A B C D md at hD'm
      have hall_q : ∀ x : Fin 16, q4b ma mb mc md x = q0b x := by
        intro x
        let vx : K := ∑ i : Fin 4, (e16.symm x i) • vs i
        have hΨvx : Ψ vx = e16.symm x := by
          ext j; simp only [vx, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hΨvs]; simp
        have hval : ∀ (m : Fin 16) (R : K), ((mulForm tr R vx = 1) ↔ dot16 m x = true) →
            mulForm tr R vx = if dot16 m x then 1 else 0 := by
          intro m R hiff
          rcases zmod2_cases (mulForm tr R vx) with h0 | h1
          · rw [h0]; cases hdm : dot16 m x
            · rfl
            · exact absurd (hiff.mpr hdm) (by rw [h0]; decide)
          · rw [h1, hiff.mp h1]; rfl
        have ha_v := hval ma A' (hA'd x)
        have hb_v := hval mb B' (hB'd x)
        have hc_v := hval mc C' (hC'd x)
        have hd_v := hval md D' (hD'd x)
        have hqe := hQeq vx; rw [hΨvx] at hqe
        have hqb_r : q0F (e16.symm x) = if q0b x then 1 else 0 := by
          have := q0F_iff_q0b (e16.symm x); rw [e16.apply_symm_apply] at this
          cases hqbx : q0b x
          · simp [this.mpr hqbx]
          · rcases zmod2_cases (q0F (e16.symm x)) with h0 | h1
            · rw [this.mp h0] at hqbx; exact absurd hqbx (by decide)
            · simp [h1]
        have hqb_l : Q4 (mulForm tr A') (mulForm tr B') (mulForm tr C') (mulForm tr D') vx =
            if q4b ma mb mc md x then 1 else 0 := by
          unfold Q4; rw [ha_v, hb_v, hc_v, hd_v]; unfold q4b
          cases dot16 ma x <;> cases dot16 mb x <;> cases dot16 mc x <;> cases dot16 md x <;> decide
        rw [hqb_l, hqb_r] at hqe
        cases h1 : q4b ma mb mc md x <;> cases h2 : q0b x <;> simp [h1, h2] at hqe ⊢
      have hmb0 : mb ≠ 0 := fun h0 => by
        have hB'0 : B' = 0 := by rw [hB'm, h0]; simp [evalMask, bK, bt16]
        exact hindK'.ne_zero 1 (by simpa using hB'0)
      have hmc0 : mc ≠ 0 := fun h0 => by
        have hC'0 : C' = 0 := by rw [hC'm, h0]; simp [evalMask, bK, bt16]
        exact hindK'.ne_zero 2 (by simpa using hC'0)
      have hmbc : mb ≠ mc := fun hEq => by
        have hBC : B' = C' := by rw [hB'm, hC'm, hEq]
        exact absurd (hindK'.injective (show ![A', B', C', D'] 1 = ![A', B', C', D'] 2 by simpa using hBC)) (by decide)
      have hsf_eq : sf16 ma md = (List.finRange 16).filter (fun x => dot16 mb x && dot16 mc x) := by
        unfold sf16; refine List.filter_congr (fun x _ => ?_)
        have hqx := hall_q x; unfold q4b at hqx; rw [← hqx]
        cases dot16 ma x <;> cases dot16 mb x <;> cases dot16 mc x <;> cases dot16 md x <;> decide
      have hsf_len : (sf16 ma md).length = 4 := by rw [hsf_eq]; exact bc_sf_len4 mb mc hmb0 hmc0 hmbc
      have hmb_cand : mb ∈ cand16 ma md := by
        rw [cand16, List.mem_filter]; refine ⟨List.mem_finRange mb, ?_⟩
        rw [List.all_eq_true]; intro x hx; rw [hsf_eq, List.mem_filter] at hx
        exact (Bool.and_eq_true _ _ |>.mp hx.2).1
      have hmc_cand : mc ∈ cand16 ma md := by
        rw [cand16, List.mem_filter]; refine ⟨List.mem_finRange mc, ?_⟩
        rw [List.all_eq_true]; intro x hx; rw [hsf_eq, List.mem_filter] at hx
        exact (Bool.and_eq_true _ _ |>.mp hx.2).2
      exact ⟨(ma, mb, mc, md), mem_list120_of_props ma mb mc md hsf_len hmb_cand hmc_cand hall_q,
        by rw [← hA'm, ← hB'm, ← hC'm, ← hD'm]⟩
    · rintro ⟨⟨ma, mb, mc, md⟩, hmem, hEq⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : evalMask A B C D ma = A' ∧ evalMask A B C D mb = B' ∧
          evalMask A B C D mc = C' ∧ evalMask A B C D md = D' := by simpa using hEq
      have hq : ∀ x : Fin 16, q4b ma mb mc md x = q0b x := by
        have h1 := List.all_eq_true.mp list120_sound (ma, mb, mc, md) hmem
        intro x
        have h2 := List.all_eq_true.mp h1 x (List.mem_finRange x)
        simpa using h2
      intro x
      exact Q4_evalMask_eq tr A B C D ma mb mc md hq x
  have hinj4 : Function.Injective (fun m : Fin 16 × Fin 16 × Fin 16 × Fin 16 =>
      (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) := by
    intro m1 m2 hEq
    have hinj := evalMask_injective A B C D hindK
    obtain ⟨h1, h2, h3, h4⟩ : evalMask A B C D m1.1 = evalMask A B C D m2.1 ∧
        evalMask A B C D m1.2.1 = evalMask A B C D m2.2.1 ∧
        evalMask A B C D m1.2.2.1 = evalMask A B C D m2.2.2.1 ∧
        evalMask A B C D m1.2.2.2 = evalMask A B C D m2.2.2.2 := by simpa using hEq
    exact Prod.ext (hinj h1) (Prod.ext (hinj h2) (Prod.ext (hinj h3) (hinj h4)))
  refine ⟨hset_eq, ?_, fun t ht => (hQ_lin t (Finset.mem_filter.mp ht).2).2⟩
  rw [hset_eq, Finset.card_image_of_injective _ hinj4,
      List.toFinset_card_of_nodup list120_nodup, list120_length]

private lemma quad_sym12_exact [Fintype K] (tr : K →ₗ[F] F) (htr : tr ≠ 0)
    (A B C D : K) (hAD : A * D = B * C) (hindK : LinearIndependent F ![A, B, C, D]) :
    let Ψ : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
    let Fiber : Finset (K × K × K × K) := Finset.univ.filter (fun t =>
      t.1 * t.2.2.2 = t.2.1 * t.2.2.1 ∧
      ∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x))
    Fiber = list12.toFinset.image (fun m =>
      (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) ∧
    Fiber.card = 12 := by
  classical
  dsimp only
  let Ψ : K →ₗ[F] (Fin 4 → F) := LinearMap.pi ![mulForm tr A, mulForm tr B, mulForm tr C, mulForm tr D]
  have h120 := quad_all_eq_list120 tr htr A B C D hindK
  have hinj4 : Function.Injective (fun m : Fin 16 × Fin 16 × Fin 16 × Fin 16 =>
      (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) := by
    intro m1 m2 hEq
    have hinj := evalMask_injective A B C D hindK
    obtain ⟨h1, h2, h3, h4⟩ : evalMask A B C D m1.1 = evalMask A B C D m2.1 ∧
        evalMask A B C D m1.2.1 = evalMask A B C D m2.2.1 ∧
        evalMask A B C D m1.2.2.1 = evalMask A B C D m2.2.2.1 ∧
        evalMask A B C D m1.2.2.2 = evalMask A B C D m2.2.2.2 := by simpa using hEq
    exact Prod.ext (hinj h1) (Prod.ext (hinj h2) (Prod.ext (hinj h3) (hinj h4)))
  have hset_eq : Finset.univ.filter (fun t : K × K × K × K =>
      t.1 * t.2.2.2 = t.2.1 * t.2.2.1 ∧
      ∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x)) =
      list12.toFinset.image (fun m =>
        (evalMask A B C D m.1, evalMask A B C D m.2.1, evalMask A B C D m.2.2.1, evalMask A B C D m.2.2.2)) := by
    ext ⟨A', B', C', D'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨hAD', hQeq⟩
      have hmem120 : (A', B', C', D') ∈ Finset.univ.filter (fun t : K × K × K × K =>
          ∀ x : K, Q4 (mulForm tr t.1) (mulForm tr t.2.1) (mulForm tr t.2.2.1) (mulForm tr t.2.2.2) x = q0F (Ψ x)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQeq⟩
      rw [h120.1] at hmem120
      rcases Finset.mem_image.mp hmem120 with ⟨⟨ma, mb, mc, md⟩, hm120, hEq⟩
      obtain ⟨hA'm, hB'm, hC'm, hD'm⟩ : evalMask A B C D ma = A' ∧ evalMask A B C D mb = B' ∧
          evalMask A B C D mc = C' ∧ evalMask A B C D md = D' := by simpa using hEq
      have hm120' : (ma, mb, mc, md) ∈ list120 := List.mem_toFinset.mp hm120
      have hprops : (sf16 ma md).length = 4 ∧ mb ∈ cand16 ma md ∧ mc ∈ cand16 ma md ∧
          (List.finRange 16).all (fun x => q4b ma mb mc md x == q0b x) = true := by
        unfold list120 at hm120'
        rw [List.mem_flatMap] at hm120'
        rcases hm120' with ⟨ma', _, h1⟩
        rw [List.mem_flatMap] at h1
        rcases h1 with ⟨md', hmd', h2⟩
        rw [List.mem_flatMap] at h2
        rcases h2 with ⟨mb', hmb', h3⟩
        rw [List.mem_map] at h3
        rcases h3 with ⟨mc', hmc', hEqm⟩
        have hlen : (sf16 ma' md').length = 4 := by
          have := (List.mem_filter.mp hmd').2; simpa using this
        obtain ⟨rfl, rfl, rfl, rfl⟩ : ma' = ma ∧ mb' = mb ∧ mc' = mc ∧ md' = md := by simpa using hEqm
        exact ⟨hlen, hmb', (List.mem_filter.mp hmc').1, (List.mem_filter.mp hmc').2⟩
      rcases sym12_decide ma md hprops.1 mb hprops.2.1 mc hprops.2.2.1 hprops.2.2.2 with ⟨hcross, hmem12⟩
      have hsq0 := evalMask_prod_eq_sq A B C D hAD ma mb mc md hcross
      rw [hA'm, hB'm, hC'm, hD'm, hAD', char2_add_self] at hsq0
      have hlin0 : bK (sqBit ma mb mc md 0) * A + bK (sqBit ma mb mc md 1) * B +
          bK (sqBit ma mb mc md 2) * C + bK (sqBit ma mb mc md 3) * D = 0 := by
        rcases mul_eq_zero.mp hsq0.symm with h | h <;> exact h
      have hsq_false : ∀ i : Fin 4, sqBit ma mb mc md i.val = false := by
        let cs : Fin 4 → F := fun i => if sqBit ma mb mc md i.val then 1 else 0
        have hsum_cs : ∑ i : Fin 4, cs i • ![A, B, C, D] i = 0 := by
          rw [Fin.sum_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hconv : ∀ (b : Bool) (X : K), (if b then (1 : F) else 0) • X = bK b * X := by
            intro b X; cases b <;> simp [bK]
          simpa [cs, hconv] using hlin0
        rw [Fintype.linearIndependent_iff] at hindK
        have hcs0 := hindK cs hsum_cs
        intro i; have hi := hcs0 i; dsimp only [cs] at hi
        cases hb : sqBit ma mb mc md i.val
        · rfl
        · rw [hb] at hi; exact absurd hi (by decide)
      exact ⟨(ma, mb, mc, md), hmem12 (hsq_false 0) (hsq_false 1) (hsq_false 2) (hsq_false 3),
        by rw [hA'm, hB'm, hC'm, hD'm]⟩
    · rintro ⟨⟨ma, mb, mc, md⟩, hmem, hEq⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : evalMask A B C D ma = A' ∧ evalMask A B C D mb = B' ∧
          evalMask A B C D mc = C' ∧ evalMask A B C D md = D' := by simpa using hEq
      have hs := List.all_eq_true.mp list12_sound (ma, mb, mc, md) hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      rcases hs with ⟨⟨⟨⟨⟨hqb, hcross⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩
      have hprod := evalMask_prod_eq_sq A B C D hAD ma mb mc md hcross
      rw [hs0, hs1, hs2, hs3] at hprod
      simp only [bK, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hprod
      refine ⟨char2_eq_of_add_eq_zero hprod, fun x => ?_⟩
      exact Q4_evalMask_eq tr A B C D ma mb mc md (fun v => by
        have := List.all_eq_true.mp hqb v (List.mem_finRange v); simpa using this) x
  refine ⟨hset_eq, ?_⟩
  rw [hset_eq, Finset.card_image_of_injective _ hinj4,
      List.toFinset_card_of_nodup list12_nodup, list12_length]

end FieldMaximal

private lemma perm_affine (σ : Equiv.Perm (F × F)) :
    let b0 := (σ (0, 0)).1
    let b1 := (σ (0, 0)).2
    let m00 := (σ (1, 0)).1 + b0
    let m10 := (σ (1, 0)).2 + b1
    let m01 := (σ (0, 1)).1 + b0
    let m11 := (σ (0, 1)).2 + b1
    (∀ x y : F, σ (x, y) = (m00 * x + m01 * y + b0, m10 * x + m11 * y + b1)) ∧
    (m00 ≠ 0 ∨ m11 ≠ 0 ∨ m10 ≠ 0 ∨ m01 ≠ 0) := by
  dsimp only
  set b0 := (σ (0, 0)).1
  set b1 := (σ (0, 0)).2
  set m00 := (σ (1, 0)).1 + b0
  set m10 := (σ (1, 0)).2 + b1
  set m01 := (σ (0, 1)).1 + b0
  set m11 := (σ (0, 1)).2 + b1
  have hsum_all : ∑ p : F × F, σ p = ∑ p : F × F, p :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have huniv : (Finset.univ : Finset (F × F)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  have hsum_id : ∑ p : F × F, p = ((0 : F), (0 : F)) := by decide
  rw [hsum_id, huniv] at hsum_all
  have h1 : ((0 : F), (0 : F)) ∉ ({((1 : F), 0), (0, 1), (1, 1)} : Finset (F × F)) := by decide
  have h2 : ((1 : F), (0 : F)) ∉ ({((0 : F), 1), (1, 1)} : Finset (F × F)) := by decide
  have h3 : ((0 : F), (1 : F)) ∉ ({((1 : F), 1)} : Finset (F × F)) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton] at hsum_all
  have h11_1 : (σ (1, 1)).1 = (σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1 := by
    have hs := congrArg Prod.fst hsum_all
    simp only [Prod.fst_add] at hs
    calc (σ (1, 1)).1 = ((σ (0, 0)).1 + ((σ (1, 0)).1 + ((σ (0, 1)).1 + (σ (1, 1)).1))) +
            ((σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1) := by
          have h2f : (2 : F) = 0 := by decide
          calc (σ (1, 1)).1 = (σ (1, 1)).1 + (2 : F) * ((σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1) := by
                rw [h2f, zero_mul, add_zero]
            _ = _ := by ring
      _ = (σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1 := by rw [hs, zero_add]
  have h11_2 : (σ (1, 1)).2 = (σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2 := by
    have hs := congrArg Prod.snd hsum_all
    simp only [Prod.snd_add] at hs
    calc (σ (1, 1)).2 = ((σ (0, 0)).2 + ((σ (1, 0)).2 + ((σ (0, 1)).2 + (σ (1, 1)).2))) +
            ((σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2) := by
          have h2f : (2 : F) = 0 := by decide
          calc (σ (1, 1)).2 = (σ (1, 1)).2 + (2 : F) * ((σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2) := by
                rw [h2f, zero_mul, add_zero]
            _ = _ := by ring
      _ = (σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2 := by rw [hs, zero_add]
  constructor
  · intro x y
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
    · apply Prod.ext <;> simp [b0, b1]
    · apply Prod.ext
      · simp [m01, b0, add_assoc, zmod2_add_self]
      · simp [m11, b1, add_assoc, zmod2_add_self]
    · apply Prod.ext
      · simp [m00, b0, add_assoc, zmod2_add_self]
      · simp [m10, b1, add_assoc, zmod2_add_self]
    · apply Prod.ext
      · rw [h11_1]
        have h2f : (2 : F) = 0 := by decide
        calc b0 + (σ (1, 0)).1 + (σ (0, 1)).1
            = b0 + (σ (1, 0)).1 + (σ (0, 1)).1 + (2 : F) * b0 := by rw [h2f, zero_mul, add_zero]
          _ = m00 * 1 + m01 * 1 + b0 := by dsimp only [m00, m01]; ring
      · rw [h11_2]
        have h2f : (2 : F) = 0 := by decide
        calc b1 + (σ (1, 0)).2 + (σ (0, 1)).2
            = b1 + (σ (1, 0)).2 + (σ (0, 1)).2 + (2 : F) * b1 := by rw [h2f, zero_mul, add_zero]
          _ = m10 * 1 + m11 * 1 + b1 := by dsimp only [m10, m11]; ring
  · by_contra hall
    push Not at hall
    rcases hall with ⟨h00, h11, h10, h01⟩
    have hEq : σ (1, 0) = σ (0, 0) := by
      apply Prod.ext
      · exact (zmod2_add_eq_zero_iff _ _).mp h00
      · exact (zmod2_add_eq_zero_iff _ _).mp h10
    exact absurd (σ.injective hEq) (by decide)

private lemma q0F_uv (x y : F) :
    q0F (x • e16.symm 1 + y • e16.symm 8) = 1 ↔ (x, y) ≠ (0, 0) := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma card_linear_fiber {E K : Type} [Field E] [Field K] [Algebra E K]
    [FiniteDimensional E K] [Fintype E] [Fintype K] [DecidableEq E] [DecidableEq K]
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [DecidableEq V]
    (Φ : K →ₗ[E] V) (hsurj : Function.Surjective Φ) (v : V) :
    (Finset.univ.filter (fun X : K => Φ X = v)).card =
      (Fintype.card E) ^ (Module.finrank E K - Module.finrank E V) := by
  classical
  rcases hsurj v with ⟨X0, hX0⟩
  have hshift : (Finset.univ.filter (fun X : K => Φ X = v)).card =
      Fintype.card (LinearMap.ker Φ) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun X hX => ⟨X - X0, by
      rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hX).2, hX0, sub_self]⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro X1 _ X2 _ hEq; exact sub_left_inj.mp (congrArg Subtype.val hEq)
    · intro ⟨Y, hY⟩ _
      refine ⟨X0 + Y, ?_, Subtype.ext (by simp)⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_add, hX0, LinearMap.mem_ker.mp hY, add_zero]⟩
  rw [hshift]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have hdim_ker : Module.finrank E (LinearMap.ker Φ) = Module.finrank E K - Module.finrank E V := by
    omega
  let b := Module.finBasis E (LinearMap.ker Φ)
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, hdim_ker]

private lemma Phi_u_surj {E K : Type} [Field E] [Field K] [Algebra E K] [FiniteDimensional E K]
    (T : K →ₗ[E] E) (hT : T ≠ 0) (u : K) (hu : u ∉ Set.range (algebraMap E K)) :
    Function.Surjective (LinearMap.prod T (T.comp (LinearMap.mulLeft E u))) := by
  let Φ : K →ₗ[E] (E × E) := LinearMap.prod T (T.comp (LinearMap.mulLeft E u))
  change Function.Surjective Φ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  rcases Submodule.exists_isCompl (LinearMap.range Φ) with ⟨R', hcomp⟩
  have hR'_ne : R' ≠ ⊥ := by
    intro hbot; apply hne
    have hsup := hcomp.sup_eq_top; rw [hbot, sup_bot_eq] at hsup; exact hsup
  have hdim_pos : 0 < Module.finrank E R' := by
    by_contra h0; exact hR'_ne (Submodule.finrank_eq_zero.mp (by omega))
  let bR' := Module.finBasis E R'
  let eP := Submodule.prodEquivOfIsCompl (LinearMap.range Φ) R' hcomp
  let φ : (E × E) →ₗ[E] E :=
    (LinearMap.proj (⟨0, hdim_pos⟩ : Fin (Module.finrank E R'))).comp
      (bR'.equivFun.toLinearMap.comp ((LinearMap.snd E _ _).comp eP.symm.toLinearMap))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hv := LinearMap.congr_fun h0 ((bR' ⟨0, hdim_pos⟩ : R') : E × E)
    have hsym : eP.symm ((bR' ⟨0, hdim_pos⟩ : R') : E × E) = (0, bR' ⟨0, hdim_pos⟩) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change ((bR' ⟨0, hdim_pos⟩ : R') : E × E) = 0 + ((bR' ⟨0, hdim_pos⟩ : R') : E × E); simp
    simp [φ, hsym] at hv
  have hφ_range : ∀ X : K, φ (Φ X) = 0 := by
    intro X
    have hsym : eP.symm (Φ X) = (⟨Φ X, ⟨X, rfl⟩⟩, 0) := by
      apply eP.injective; rw [eP.apply_symm_apply]
      change Φ X = Φ X + 0; simp
    simp [φ, hsym]
  let α : E := φ (1, 0)
  let β : E := φ (0, 1)
  have hφ_form : ∀ p : E × E, φ p = α * p.1 + β * p.2 := by
    rintro ⟨p1, p2⟩
    have hp : (p1, p2) = p1 • ((1 : E), (0 : E)) + p2 • ((0 : E), (1 : E)) := by
      apply Prod.ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    simp [α, β, smul_eq_mul, mul_comm]
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hφ_ne; apply LinearMap.ext; intro p
    rw [hφ_form p, hboth.1, hboth.2]; simp
  let w : K := algebraMap E K α + algebraMap E K β * u
  have hw_ne : w ≠ 0 := by
    intro hw0
    dsimp only [w] at hw0
    rcases hαβ with hα | hβ
    · by_cases hβ0 : β = 0
      · rw [hβ0, map_zero, zero_mul, add_zero] at hw0
        exact hα ((algebraMap E K).injective (by rw [hw0, map_zero]))
      · apply hu
        refine ⟨-α / β, ?_⟩
        have hmul : algebraMap E K β * u = - algebraMap E K α := eq_neg_of_add_eq_zero_right hw0
        have hβK : algebraMap E K β ≠ 0 := fun h => hβ0 ((algebraMap E K).injective (by rw [h, map_zero]))
        apply mul_left_cancel₀ hβK
        rw [hmul, ← map_mul, mul_div_cancel₀ _ hβ0, map_neg]
    · apply hu
      refine ⟨-α / β, ?_⟩
      have hmul : algebraMap E K β * u = - algebraMap E K α := eq_neg_of_add_eq_zero_right hw0
      have hβK : algebraMap E K β ≠ 0 := fun h => hβ ((algebraMap E K).injective (by rw [h, map_zero]))
      apply mul_left_cancel₀ hβK
      rw [hmul, ← map_mul, mul_div_cancel₀ _ hβ, map_neg]
  apply hT
  apply LinearMap.ext; intro Y
  have h0 := hφ_range (w⁻¹ * Y)
  rw [hφ_form] at h0
  change α * T (w⁻¹ * Y) + β * T (u * (w⁻¹ * Y)) = 0 at h0
  have hT_eq : α * T (w⁻¹ * Y) + β * T (u * (w⁻¹ * Y)) = T Y := by
    have h1 : α * T (w⁻¹ * Y) = T (algebraMap E K α * (w⁻¹ * Y)) := by
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]
    have h2 : β * T (u * (w⁻¹ * Y)) = T (algebraMap E K β * (u * (w⁻¹ * Y))) := by
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]
    rw [h1, h2, ← map_add]
    congr 1
    calc algebraMap E K α * (w⁻¹ * Y) + algebraMap E K β * (u * (w⁻¹ * Y))
        = (algebraMap E K α + algebraMap E K β * u) * (w⁻¹ * Y) := by ring
      _ = w * w⁻¹ * Y := by rw [mul_assoc]
      _ = Y := by rw [mul_inv_cancel₀ hw_ne, one_mul]
  rw [hT_eq] at h0
  exact h0

set_option maxHeartbeats 2000000 in
private lemma main_proof : (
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
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    ∀ n : ℕ, 1 ≤ n → Module.finrank F E = 4*n+5 → Module.finrank E K = 3 →
      let Q := F × F
      let Pair := {e : Fin n × Fin n // e.1 < e.2}
      let Edge := Pair × Equiv.Perm Q
      let q : ℕ := 2^(4*n+5)
      ∃ (C : Finset E) (unary : Fin n × Q → E) (edge : Edge → E),
        C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
        Function.Injective unary ∧ Function.Injective edge ∧
        (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
        (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
            let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
            let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
            let L := Nat.card {f : Fin n → Q //
              (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
            ∀ j : ℕ, j ≤ 4^n → (q^4 ∣ N+160*q^3*j ↔ j = L)) := by
  classical
  intro nonlinear depths fits K _ _ _ _ k serves maximal
    E _ _ _ _ _ _ _ n hn hdimE hdimK Q Pair Edge q
  have hk_eq : k = 12 * n + 15 := by
    have hmul := Module.finrank_mul_finrank F E K
    change Module.finrank F E * Module.finrank E K = k at hmul
    rw [hdimE, hdimK] at hmul
    omega
  have hkodd : k % 2 = 1 := by omega
  have hk4 : 4 ≤ k := by omega
  have hdimE4 : 4 ≤ Module.finrank F E := by omega
  have : Finite E := Module.finite_of_finite F
  have : Finite K := Module.finite_of_finite F
  let : Fintype E := Fintype.ofFinite E
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (E →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun E).symm
  let : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  have hcardE : Fintype.card E = q := by
    have h := (dual_card_eq (K := E)).1
    rw [hdimE] at h; exact h
  have hcardK : Fintype.card K = q ^ 3 := by
    have h := (dual_card_eq (K := K)).1
    change Fintype.card K = 2 ^ k at h
    rw [h, hk_eq]
    have hexp : 12 * n + 15 = (4 * n + 5) * 3 := by omega
    rw [hexp, pow_mul]
  have hq_ge : 2 ≤ q := by
    dsimp only [q]
    have : 2 ^ 1 ≤ 2 ^ (4 * n + 5) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  let bE : Module.Basis (Fin (4 * n + 5)) F E := Module.finBasisOfFinrankEq F E hdimE
  let bK_E : Module.Basis (Fin 3) E K := Module.finBasisOfFinrankEq E K hdimK
  let T : K →ₗ[E] E := (LinearMap.proj (0 : Fin 3)).comp bK_E.equivFun.toLinearMap
  have hT_ne : T ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (bK_E 0)
    simp [T] at this
  have hT_surj : Function.Surjective T := by
    intro e
    refine ⟨e • bK_E 0, ?_⟩
    simp [T, map_smul]
  let trE : E →ₗ[F] F := (LinearMap.proj (⟨0, by omega⟩ : Fin (4 * n + 5))).comp bE.equivFun.toLinearMap
  have htrE_ne : trE ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (bE ⟨0, by omega⟩)
    simp [trE] at this
  let trK : K →ₗ[F] F := trE.comp (T.restrictScalars F)
  have htrK_ne : trK ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 ((bE ⟨0, by omega⟩) • bK_E 0)
    simp [trK, T, map_smul, trE] at this
  have hmul_compat : ∀ (X : K) (x : E), mulForm trK X (algebraMap E K x) = mulForm trE (T X) x := by
    intro X x
    change trE (T (X * algebraMap E K x)) = trE (T X * x)
    have hsm : X * algebraMap E K x = x • X := by rw [Algebra.smul_def, mul_comm]
    rw [hsm, map_smul, smul_eq_mul, mul_comm]
  let idx0 : Fin 4 → Fin (4 * n + 5) := fun r => ⟨r.val, by omega⟩
  let idxV : Fin n → Fin 4 → Fin (4 * n + 5) := fun i r => ⟨4 + 4 * i.val + r.val, by omega⟩
  let idxW : Fin (4 * n + 5) := ⟨4 + 4 * n, by omega⟩
  let ι0 : (Fin 4 → F) →ₗ[F] E :=
    { toFun := fun v => ∑ r : Fin 4, v r • bE (idx0 r)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  let vec0 : Fin 16 → E := fun m => ι0 (e16.symm m)
  let u0 : E := bE (idx0 0)
  let v0 : E := bE (idx0 3)
  let pE : Fin n → Fin 4 → E := fun i r => bE (idxV i r)
  let wE : E := bE idxW
  have hidx_ne_0V : ∀ (r : Fin 4) (i : Fin n) (s : Fin 4), idx0 r ≠ idxV i s := by
    intro r i s h; have := congrArg Fin.val h; dsimp only [idx0, idxV] at this; omega
  have hidx_ne_0W : ∀ (r : Fin 4), idx0 r ≠ idxW := by
    intro r h; have := congrArg Fin.val h; dsimp only [idx0, idxW] at this; omega
  have hidx_ne_VW : ∀ (i : Fin n) (s : Fin 4), idxV i s ≠ idxW := by
    intro i s h; have := congrArg Fin.val h; dsimp only [idxV, idxW] at this; omega
  have hidxV_inj : ∀ (i1 i2 : Fin n) (r1 r2 : Fin 4), idxV i1 r1 = idxV i2 r2 → i1 = i2 ∧ r1 = r2 := by
    intro i1 i2 r1 r2 h
    have hv := congrArg Fin.val h; dsimp only [idxV] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hidx0_inj : Function.Injective idx0 := fun r1 r2 h => by
    have hv := congrArg (Fin.val : Fin (4 * n + 5) → ℕ) h
    exact Fin.ext hv
  let coord : E → Fin (4 * n + 5) → F := fun x => bE.equivFun x
  have hcoord_bE : ∀ (a b : Fin (4 * n + 5)), coord (bE a) b = if a = b then 1 else 0 := by
    intro a b
    dsimp only [coord]
    rw [bE.equivFun_self]
  have hcoord_add : ∀ x y a, coord (x + y) a = coord x a + coord y a := fun x y a => by
    simp [coord]
  have hcoord_smul : ∀ (c : F) x a, coord (c • x) a = c * coord x a := fun c x a => by
    simp [coord, smul_eq_mul]
  have hcoord_ι0_0 : ∀ (v : Fin 4 → F) (r : Fin 4), coord (ι0 v) (idx0 r) = v r := by
    intro v r
    dsimp only [ι0, LinearMap.coe_mk, AddHom.coe_mk, coord]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp [bE.equivFun_self]
    · intro s _ hsr
      have hne : idx0 s ≠ idx0 r := fun h => hsr (hidx0_inj h)
      have h0 : coord (bE (idx0 s)) (idx0 r) = 0 := by rw [hcoord_bE, if_neg hne]
      change v s * coord (bE (idx0 s)) (idx0 r) = 0
      rw [h0, mul_zero]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hcoord_ι0_V : ∀ (v : Fin 4 → F) (i : Fin n) (s : Fin 4), coord (ι0 v) (idxV i s) = 0 := by
    intro v i s
    dsimp only [ι0, LinearMap.coe_mk, AddHom.coe_mk, coord]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have hne : idx0 r ≠ idxV i s := hidx_ne_0V r i s
    have h0 : coord (bE (idx0 r)) (idxV i s) = 0 := by rw [hcoord_bE, if_neg hne]
    change v r * coord (bE (idx0 r)) (idxV i s) = 0
    rw [h0, mul_zero]
  have hvec0_1 : vec0 1 = u0 := by
    dsimp only [vec0, ι0, LinearMap.coe_mk, AddHom.coe_mk, u0]
    rw [Fin.sum_univ_four]
    have h0 : e16.symm 1 0 = 1 := by decide
    have h1 : e16.symm 1 1 = 0 := by decide
    have h2 : e16.symm 1 2 = 0 := by decide
    have h3 : e16.symm 1 3 = 0 := by decide
    rw [h0, h1, h2, h3]; simp
  have hvec0_8 : vec0 8 = v0 := by
    dsimp only [vec0, ι0, LinearMap.coe_mk, AddHom.coe_mk, v0]
    rw [Fin.sum_univ_four]
    have h0 : e16.symm 8 0 = 0 := by decide
    have h1 : e16.symm 8 1 = 0 := by decide
    have h2 : e16.symm 8 2 = 0 := by decide
    have h3 : e16.symm 8 3 = 1 := by decide
    rw [h0, h1, h2, h3]; simp
  have hvec0_inj : Function.Injective vec0 := by
    intro m1 m2 hEq
    apply e16.symm.injective
    ext r
    have := congrArg (fun x => coord x (idx0 r)) hEq
    simpa [vec0, hcoord_ι0_0] using this
  let C0_pre : Finset E := O0.toFinset.image vec0
  let B0 (i : Fin n) : Finset E := Xu.toFinset.image (fun m => vec0 m + pE i 0)
  let B1 (i : Fin n) : Finset E := Xv.toFinset.image (fun m => vec0 m + pE i 1)
  let B2 (i : Fin n) : Finset E := Xv.toFinset.image (fun m => vec0 m + pE i 2)
  let B3 (i : Fin n) : Finset E := Xu.toFinset.image (fun m => vec0 m + pE i 3)
  let B02 (i : Fin n) : Finset E := {u0 + pE i 0 + pE i 2, v0 + pE i 0 + pE i 2}
  let B13 (i : Fin n) : Finset E := {u0 + pE i 1 + pE i 3, v0 + pE i 1 + pE i 3}
  let Ci_pre (i : Fin n) : Finset E := B0 i ∪ B1 i ∪ B2 i ∪ B3 i ∪ B02 i ∪ B13 i
  let C_pre : Finset E := C0_pre ∪ Finset.univ.biUnion Ci_pre
  let unary_pre : Fin n × Q → E := fun p => p.2.1 • u0 + p.2.2 • v0 + pE p.1 0 + pE p.1 1
  let edge_pre : Edge → E := fun e =>
    let i := e.1.val.1
    let j := e.1.val.2
    let σ := e.2
    let b0 := (σ (0, 0)).1
    let b1 := (σ (0, 0)).2
    let m00 := (σ (1, 0)).1 + b0
    let m10 := (σ (1, 0)).2 + b1
    let m01 := (σ (0, 1)).1 + b0
    let m11 := (σ (0, 1)).2 + b1
    b0 • u0 + b1 • v0 + (pE j 0 + pE j 1) +
      (m00 • pE i 0 + m11 • pE i 1 + m10 • pE i 2 + m01 • pE i 3)
  let vmask : E → Fin n → Fin 4 → F := fun x i r => coord x (idxV i r)
  have hvmask_vec0 : ∀ m i, vmask (vec0 m) i = 0 := fun m i => by
    ext r; exact hcoord_ι0_V _ i r
  have hvmask_u0 : ∀ i, vmask u0 i = 0 := fun i => by rw [← hvec0_1]; exact hvmask_vec0 1 i
  have hvmask_v0 : ∀ i, vmask v0 i = 0 := fun i => by rw [← hvec0_8]; exact hvmask_vec0 8 i
  have hvmask_pE : ∀ i r j s, vmask (pE i r) j s = if i = j ∧ r = s then 1 else 0 := by
    intro i r j s
    dsimp only [vmask, pE]
    rw [hcoord_bE]
    by_cases h : i = j ∧ r = s
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : idxV i r ≠ idxV j s := fun heq => h (hidxV_inj i j r s heq)
      simp [hne, h]
  have hvmask_add : ∀ x y i s, vmask (x + y) i s = vmask x i s + vmask y i s :=
    fun x y i s => hcoord_add x y (idxV i s)
  have hvmask_smul : ∀ (c : F) x i s, vmask (c • x) i s = c * vmask x i s :=
    fun c x i s => hcoord_smul c x (idxV i s)
  have hvmask_C0 : ∀ x ∈ C0_pre, ∀ i, vmask x i = 0 := by
    intro x hx i
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact hvmask_vec0 m i
  have hvmask_B0 : ∀ i x, x ∈ B0 i → ∀ j, vmask x j = if j = i then ![1, 0, 0, 0] else 0 := by
    intro i x hx j
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    ext s; rw [hvmask_add, show vmask (vec0 m) j s = 0 from congrFun (hvmask_vec0 m j) s, zero_add, hvmask_pE]
    by_cases hji : j = i
    · subst hji; fin_cases s <;> simp
    · simp [hji, Ne.symm hji]
  have hvmask_B1 : ∀ i x, x ∈ B1 i → ∀ j, vmask x j = if j = i then ![0, 1, 0, 0] else 0 := by
    intro i x hx j
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    ext s; rw [hvmask_add, show vmask (vec0 m) j s = 0 from congrFun (hvmask_vec0 m j) s, zero_add, hvmask_pE]
    by_cases hji : j = i
    · subst hji; fin_cases s <;> simp
    · simp [hji, Ne.symm hji]
  have hvmask_B2 : ∀ i x, x ∈ B2 i → ∀ j, vmask x j = if j = i then ![0, 0, 1, 0] else 0 := by
    intro i x hx j
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    ext s; rw [hvmask_add, show vmask (vec0 m) j s = 0 from congrFun (hvmask_vec0 m j) s, zero_add, hvmask_pE]
    by_cases hji : j = i
    · subst hji; fin_cases s <;> simp
    · simp [hji, Ne.symm hji]
  have hvmask_B3 : ∀ i x, x ∈ B3 i → ∀ j, vmask x j = if j = i then ![0, 0, 0, 1] else 0 := by
    intro i x hx j
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    ext s; rw [hvmask_add, show vmask (vec0 m) j s = 0 from congrFun (hvmask_vec0 m j) s, zero_add, hvmask_pE]
    by_cases hji : j = i
    · subst hji; fin_cases s <;> simp
    · simp [hji, Ne.symm hji]
  have hvmask_B02 : ∀ i x, x ∈ B02 i → ∀ j, vmask x j = if j = i then ![1, 0, 1, 0] else 0 := by
    intro i x hx j
    simp only [B02, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> (
      ext s
      rw [hvmask_add, hvmask_add, hvmask_pE, hvmask_pE]
      first | rw [show vmask u0 j s = 0 from congrFun (hvmask_u0 j) s]
            | rw [show vmask v0 j s = 0 from congrFun (hvmask_v0 j) s]
      rw [zero_add]
      by_cases hji : j = i
      · subst hji; fin_cases s <;> simp
      · simp [hji, Ne.symm hji])
  have hvmask_B13 : ∀ i x, x ∈ B13 i → ∀ j, vmask x j = if j = i then ![0, 1, 0, 1] else 0 := by
    intro i x hx j
    simp only [B13, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> (
      ext s
      rw [hvmask_add, hvmask_add, hvmask_pE, hvmask_pE]
      first | rw [show vmask u0 j s = 0 from congrFun (hvmask_u0 j) s]
            | rw [show vmask v0 j s = 0 from congrFun (hvmask_v0 j) s]
      rw [zero_add]
      by_cases hji : j = i
      · subst hji; fin_cases s <;> simp
      · simp [hji, Ne.symm hji])
  have hvmask_Ci : ∀ i x, x ∈ Ci_pre i →
      (∀ j, j ≠ i → vmask x j = 0) ∧
      (vmask x i = ![1, 0, 0, 0] ∨ vmask x i = ![0, 1, 0, 0] ∨ vmask x i = ![0, 0, 1, 0] ∨
       vmask x i = ![0, 0, 0, 1] ∨ vmask x i = ![1, 0, 1, 0] ∨ vmask x i = ![0, 1, 0, 1]) := by
    intro i x hx
    simp only [Ci_pre, Finset.mem_union] at hx
    rcases hx with (((((h | h) | h) | h) | h) | h)
    · exact ⟨fun j hj => by rw [hvmask_B0 i x h j, if_neg hj], Or.inl (by simpa using hvmask_B0 i x h i)⟩
    · exact ⟨fun j hj => by rw [hvmask_B1 i x h j, if_neg hj], Or.inr (Or.inl (by simpa using hvmask_B1 i x h i))⟩
    · exact ⟨fun j hj => by rw [hvmask_B2 i x h j, if_neg hj], Or.inr (Or.inr (Or.inl (by simpa using hvmask_B2 i x h i)))⟩
    · exact ⟨fun j hj => by rw [hvmask_B3 i x h j, if_neg hj], Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hvmask_B3 i x h i))))⟩
    · exact ⟨fun j hj => by rw [hvmask_B02 i x h j, if_neg hj], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hvmask_B02 i x h i)))))⟩
    · exact ⟨fun j hj => by rw [hvmask_B13 i x h j, if_neg hj], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using hvmask_B13 i x h i)))))⟩
  have hvmask_Ci_ne0 : ∀ i x, x ∈ Ci_pre i → vmask x i ≠ 0 := by
    intro i x hx h0
    rcases (hvmask_Ci i x hx).2 with h | h | h | h | h | h <;> rw [h0] at h
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 3) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
  have hC0_card : C0_pre.card = 10 := by
    rw [Finset.card_image_of_injective _ hvec0_inj, List.toFinset_card_of_nodup O0_nodup, O0_length]
  have hCi_card : ∀ i : Fin n, (Ci_pre i).card = 20 := by
    intro i
    have hc0 : (B0 i).card = 4 := by
      rw [Finset.card_image_of_injective _ (fun m1 m2 h => hvec0_inj (add_right_cancel h)),
          List.toFinset_card_of_nodup Xu_nodup, Xu_length]
    have hc1 : (B1 i).card = 4 := by
      rw [Finset.card_image_of_injective _ (fun m1 m2 h => hvec0_inj (add_right_cancel h)),
          List.toFinset_card_of_nodup Xv_nodup, Xv_length]
    have hc2 : (B2 i).card = 4 := by
      rw [Finset.card_image_of_injective _ (fun m1 m2 h => hvec0_inj (add_right_cancel h)),
          List.toFinset_card_of_nodup Xv_nodup, Xv_length]
    have hc3 : (B3 i).card = 4 := by
      rw [Finset.card_image_of_injective _ (fun m1 m2 h => hvec0_inj (add_right_cancel h)),
          List.toFinset_card_of_nodup Xu_nodup, Xu_length]
    have huv : u0 ≠ v0 := fun h => by
      have hv : vec0 1 = vec0 8 := by rw [hvec0_1, hvec0_8]; exact h
      exact absurd (hvec0_inj hv) (by decide)
    have hc02 : (B02 i).card = 2 := by
      dsimp only [B02]; rw [Finset.card_pair]
      intro h; exact huv (add_right_cancel (add_right_cancel h))
    have hc13 : (B13 i).card = 2 := by
      dsimp only [B13]; rw [Finset.card_pair]
      intro h; exact huv (add_right_cancel (add_right_cancel h))
    have hdisj_of : ∀ (S1 S2 : Finset E) (v1 v2 : Fin 4 → F), v1 ≠ v2 →
        (∀ x ∈ S1, vmask x i = v1) → (∀ x ∈ S2, vmask x i = v2) → Disjoint S1 S2 := by
      intro S1 S2 v1 v2 hne h1 h2
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact hne ((h1 x hx1).symm.trans (h2 x hx2))
    have hd1 : Disjoint (B0 i) (B1 i) :=
      hdisj_of _ _ ![1, 0, 0, 0] ![0, 1, 0, 0] (by decide)
        (fun x hx => by simpa using hvmask_B0 i x hx i) (fun x hx => by simpa using hvmask_B1 i x hx i)
    have hd2 : Disjoint (B0 i ∪ B1 i) (B2 i) := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj_of _ _ ![1, 0, 0, 0] ![0, 0, 1, 0] (by decide)
               (fun x hx => by simpa using hvmask_B0 i x hx i) (fun x hx => by simpa using hvmask_B2 i x hx i),
             hdisj_of _ _ ![0, 1, 0, 0] ![0, 0, 1, 0] (by decide)
               (fun x hx => by simpa using hvmask_B1 i x hx i) (fun x hx => by simpa using hvmask_B2 i x hx i)⟩
    have hd3 : Disjoint (B0 i ∪ B1 i ∪ B2 i) (B3 i) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨hdisj_of _ _ ![1, 0, 0, 0] ![0, 0, 0, 1] (by decide)
                (fun x hx => by simpa using hvmask_B0 i x hx i) (fun x hx => by simpa using hvmask_B3 i x hx i),
              hdisj_of _ _ ![0, 1, 0, 0] ![0, 0, 0, 1] (by decide)
                (fun x hx => by simpa using hvmask_B1 i x hx i) (fun x hx => by simpa using hvmask_B3 i x hx i)⟩,
             hdisj_of _ _ ![0, 0, 1, 0] ![0, 0, 0, 1] (by decide)
               (fun x hx => by simpa using hvmask_B2 i x hx i) (fun x hx => by simpa using hvmask_B3 i x hx i)⟩
    have hd4 : Disjoint (B0 i ∪ B1 i ∪ B2 i ∪ B3 i) (B02 i) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨⟨hdisj_of _ _ ![1, 0, 0, 0] ![1, 0, 1, 0] (by decide)
                 (fun x hx => by simpa using hvmask_B0 i x hx i) (fun x hx => by simpa using hvmask_B02 i x hx i),
               hdisj_of _ _ ![0, 1, 0, 0] ![1, 0, 1, 0] (by decide)
                 (fun x hx => by simpa using hvmask_B1 i x hx i) (fun x hx => by simpa using hvmask_B02 i x hx i)⟩,
              hdisj_of _ _ ![0, 0, 1, 0] ![1, 0, 1, 0] (by decide)
                (fun x hx => by simpa using hvmask_B2 i x hx i) (fun x hx => by simpa using hvmask_B02 i x hx i)⟩,
             hdisj_of _ _ ![0, 0, 0, 1] ![1, 0, 1, 0] (by decide)
               (fun x hx => by simpa using hvmask_B3 i x hx i) (fun x hx => by simpa using hvmask_B02 i x hx i)⟩
    have hd5 : Disjoint (B0 i ∪ B1 i ∪ B2 i ∪ B3 i ∪ B02 i) (B13 i) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left,
          Finset.disjoint_union_left]
      exact ⟨⟨⟨⟨hdisj_of _ _ ![1, 0, 0, 0] ![0, 1, 0, 1] (by decide)
                  (fun x hx => by simpa using hvmask_B0 i x hx i) (fun x hx => by simpa using hvmask_B13 i x hx i),
                hdisj_of _ _ ![0, 1, 0, 0] ![0, 1, 0, 1] (by decide)
                  (fun x hx => by simpa using hvmask_B1 i x hx i) (fun x hx => by simpa using hvmask_B13 i x hx i)⟩,
               hdisj_of _ _ ![0, 0, 1, 0] ![0, 1, 0, 1] (by decide)
                 (fun x hx => by simpa using hvmask_B2 i x hx i) (fun x hx => by simpa using hvmask_B13 i x hx i)⟩,
              hdisj_of _ _ ![0, 0, 0, 1] ![0, 1, 0, 1] (by decide)
                (fun x hx => by simpa using hvmask_B3 i x hx i) (fun x hx => by simpa using hvmask_B13 i x hx i)⟩,
             hdisj_of _ _ ![1, 0, 1, 0] ![0, 1, 0, 1] (by decide)
               (fun x hx => by simpa using hvmask_B02 i x hx i) (fun x hx => by simpa using hvmask_B13 i x hx i)⟩
    dsimp only [Ci_pre]
    rw [Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
        Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hc0, hc1, hc2, hc3, hc02, hc13]
  have hCpre_card : C_pre.card = 10 + 20 * n := by
    have hd0 : Disjoint C0_pre (Finset.univ.biUnion Ci_pre) := by
      rw [Finset.disjoint_left]
      intro x hx0 hxU
      rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
      exact hvmask_Ci_ne0 i x hxi (hvmask_C0 x hx0 i)
    have hdpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) Ci_pre := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      exact hvmask_Ci_ne0 i x hxi ((hvmask_Ci j x hxj).1 i hij)
    rw [Finset.card_union_of_disjoint hd0, hC0_card, Finset.card_biUnion hdpw]
    simp_rw [hCi_card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hCpre_nz : ∀ x ∈ C_pre, x ≠ 0 := by
    intro x hx h0
    subst h0
    rcases Finset.mem_union.mp hx with hx0 | hxU
    · rcases Finset.mem_image.mp hx0 with ⟨m, hm, hEq⟩
      have hm0 : m = 0 := hvec0_inj (by
        have hz : vec0 0 = 0 := by simp [vec0, e16, bt16, ι0]
        rw [hz]; exact hEq)
      exact O0_nonzero m (List.mem_toFinset.mp hm) hm0
    · rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
      apply hvmask_Ci_ne0 i 0 hxi
      ext r; simp [vmask, coord]
  have hvmask_unary : ∀ (p : Fin n × Q) (j : Fin n),
      vmask (unary_pre p) j = if j = p.1 then ![1, 1, 0, 0] else 0 := by
    rintro ⟨i, a, b⟩ j
    ext s
    dsimp only [unary_pre]
    rw [hvmask_add, hvmask_add, hvmask_add, hvmask_smul, hvmask_smul,
        show vmask u0 j s = 0 from congrFun (hvmask_u0 j) s,
        show vmask v0 j s = 0 from congrFun (hvmask_v0 j) s,
        mul_zero, mul_zero, zero_add, zero_add, hvmask_pE, hvmask_pE]
    by_cases hji : j = i
    · subst hji; fin_cases s <;> simp
    · simp [hji, Ne.symm hji]
  have hunary_pre_nz : ∀ p, unary_pre p ≠ 0 := by
    intro p h0
    have hm := hvmask_unary p p.1
    rw [h0, if_pos rfl] at hm
    have h0' : vmask 0 p.1 0 = 0 := by simp [vmask, coord]
    have h1' := congrFun hm 0
    rw [h0'] at h1'
    exact absurd h1' (by decide)
  have hunary_pre_notC : ∀ p, unary_pre p ∉ C_pre := by
    intro p hmem
    rcases Finset.mem_union.mp hmem with h0 | hU
    · have hm := hvmask_C0 _ h0 p.1
      rw [hvmask_unary, if_pos rfl] at hm
      exact absurd (congrFun hm 0) (by decide)
    · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hxi⟩
      by_cases hip : i = p.1
      · subst hip
        have hm : vmask (unary_pre p) p.1 = ![1, 1, 0, 0] := by rw [hvmask_unary, if_pos rfl]
        rcases (hvmask_Ci p.1 _ hxi).2 with h | h | h | h | h | h <;> rw [hm] at h
        · exact absurd (congrFun h 1) (by decide)
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun h 1) (by decide)
        · exact absurd (congrFun h 0) (by decide)
      · have hm := (hvmask_Ci i _ hxi).1 p.1 (Ne.symm hip)
        rw [hvmask_unary, if_pos rfl] at hm
        exact absurd (congrFun hm 0) (by decide)
  have hunary_pre_inj : Function.Injective unary_pre := by
    rintro ⟨i1, a1, b1⟩ ⟨i2, a2, b2⟩ hEq
    have hi : i1 = i2 := by
      by_contra hne
      have hm1 := hvmask_unary (i1, a1, b1) i1
      have hm2 := hvmask_unary (i2, a2, b2) i1
      rw [hEq, hm2] at hm1
      dsimp only at hm1
      rw [if_neg hne, if_pos rfl] at hm1
      exact absurd (congrFun hm1 0) (by decide)
    subst hi
    have hcoord_u : ∀ (a b : F) (r : Fin 4),
        coord (unary_pre (i1, a, b)) (idx0 r) = (if r = 0 then a else if r = 3 then b else 0) := by
      intro a b r
      dsimp only [unary_pre, u0, v0, pE]
      rw [hcoord_add, hcoord_add, hcoord_add, hcoord_smul, hcoord_smul,
          hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE,
          if_neg (hidx_ne_0V r i1 0).symm, if_neg (hidx_ne_0V r i1 1).symm, add_zero, add_zero]
      fin_cases r <;> simp [hidx0_inj.eq_iff]
    have ha : a1 = a2 := by
      have := congrArg (fun x => coord x (idx0 0)) hEq
      simpa [hcoord_u] using this
    have hb : b1 = b2 := by
      have := congrArg (fun x => coord x (idx0 3)) hEq
      simpa [hcoord_u] using this
    subst ha; subst hb; rfl
  have hvmask_edge : ∀ (e : Edge) (l : Fin n),
      vmask (edge_pre e) l =
        if l = e.1.val.2 then ![1, 1, 0, 0]
        else if l = e.1.val.1 then
          ![(e.2 (1, 0)).1 + (e.2 (0, 0)).1, (e.2 (0, 1)).2 + (e.2 (0, 0)).2,
            (e.2 (1, 0)).2 + (e.2 (0, 0)).2, (e.2 (0, 1)).1 + (e.2 (0, 0)).1]
        else 0 := by
    intro e l
    dsimp only [edge_pre]
    have hij : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    ext s
    rw [hvmask_add, hvmask_add, hvmask_add, hvmask_add, hvmask_add, hvmask_add, hvmask_add,
        hvmask_smul, hvmask_smul, hvmask_smul, hvmask_smul, hvmask_smul, hvmask_smul,
        show vmask u0 l s = 0 from congrFun (hvmask_u0 l) s,
        show vmask v0 l s = 0 from congrFun (hvmask_v0 l) s,
        mul_zero, mul_zero, zero_add, zero_add,
        hvmask_pE, hvmask_pE, hvmask_pE, hvmask_pE, hvmask_pE, hvmask_pE]
    by_cases hlj : l = e.1.val.2
    · subst hlj
      have hne : e.1.val.1 ≠ e.1.val.2 := hij
      fin_cases s <;> simp [hne]
    · by_cases hli : l = e.1.val.1
      · subst hli
        have hne : e.1.val.2 ≠ e.1.val.1 := hij.symm
        fin_cases s <;> simp [hne, hlj]
      · simp [hlj, hli, Ne.symm hlj, Ne.symm hli]
  have hedge_active : ∀ (e : Edge),
      vmask (edge_pre e) e.1.val.2 ≠ 0 ∧ vmask (edge_pre e) e.1.val.1 ≠ 0 := by
    intro e
    have hij : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    constructor
    · intro h0
      have hm := hvmask_edge e e.1.val.2
      rw [h0, if_pos rfl] at hm
      exact absurd (congrFun hm 0) (by decide)
    · intro h0
      have hm := hvmask_edge e e.1.val.1
      rw [h0, if_neg hij, if_pos rfl] at hm
      rcases (perm_affine e.2).2 with h | h | h | h
      · exact h (congrFun hm 0).symm
      · exact h (congrFun hm 1).symm
      · exact h (congrFun hm 2).symm
      · exact h (congrFun hm 3).symm
  have hedge_pre_nz : ∀ e, edge_pre e ≠ 0 := by
    intro e h0
    apply (hedge_active e).1
    rw [h0]; ext s; simp [vmask, coord]
  have hedge_pre_notC : ∀ e, edge_pre e ∉ C_pre := by
    intro e hmem
    rcases Finset.mem_union.mp hmem with h0 | hU
    · exact (hedge_active e).1 (hvmask_C0 _ h0 e.1.val.2)
    · rcases Finset.mem_biUnion.mp hU with ⟨l, _, hxl⟩
      have hij : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
      by_cases hlj : l = e.1.val.2
      · subst hlj
        exact (hedge_active e).2 ((hvmask_Ci _ _ hxl).1 e.1.val.1 hij)
      · exact (hedge_active e).1 ((hvmask_Ci _ _ hxl).1 e.1.val.2 (Ne.symm hlj))
  have hedge_pre_notU : ∀ e p, edge_pre e ≠ unary_pre p := by
    intro e p hEq
    have hij : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    by_cases hpj : p.1 = e.1.val.2
    · have hm := hvmask_unary p e.1.val.1
      rw [← hEq, hpj, if_neg hij] at hm
      exact (hedge_active e).2 hm
    · have hm := hvmask_unary p e.1.val.2
      rw [← hEq, if_neg (Ne.symm hpj)] at hm
      exact (hedge_active e).1 hm
  have hedge_pre_inj : Function.Injective edge_pre := by
    rintro ⟨⟨⟨i1, j1⟩, hlt1⟩, σ1⟩ ⟨⟨⟨i2, j2⟩, hlt2⟩, σ2⟩ hEq
    have hact1 := hedge_active ⟨⟨(i1, j1), hlt1⟩, σ1⟩
    have hact2 := hedge_active ⟨⟨(i2, j2), hlt2⟩, σ2⟩
    have hmem_pair : ∀ l : Fin n, l = i1 ∨ l = j1 → l = i2 ∨ l = j2 := by
      intro l hl
      by_contra hnot; push Not at hnot
      have hm := hvmask_edge ⟨⟨(i2, j2), hlt2⟩, σ2⟩ l
      rw [if_neg hnot.2, if_neg hnot.1, ← hEq] at hm
      rcases hl with rfl | rfl
      · exact hact1.2 hm
      · exact hact1.1 hm
    have hi1_in := hmem_pair i1 (Or.inl rfl)
    have hj1_in := hmem_pair j1 (Or.inr rfl)
    have hp_eq : i1 = i2 ∧ j1 = j2 := by
      rcases hi1_in with rfl | rfl <;> rcases hj1_in with rfl | rfl
      · exact (ne_of_lt hlt1 rfl).elim
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · exact (ne_of_lt hlt1 rfl).elim
    rcases hp_eq with ⟨rfl, rfl⟩
    have hcoord_e : ∀ (σ : Equiv.Perm Q) (r : Fin 4),
        coord (edge_pre ⟨⟨(i1, j1), hlt1⟩, σ⟩) (idx0 r) =
          if r = 0 then (σ (0, 0)).1 else if r = 3 then (σ (0, 0)).2 else 0 := by
      intro σ r
      dsimp only [edge_pre, u0, v0, pE]
      rw [hcoord_add, hcoord_add, hcoord_add, hcoord_add, hcoord_add, hcoord_add, hcoord_add,
          hcoord_smul, hcoord_smul, hcoord_smul, hcoord_smul, hcoord_smul, hcoord_smul,
          hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE, hcoord_bE,
          if_neg (hidx_ne_0V r j1 0).symm, if_neg (hidx_ne_0V r j1 1).symm,
          if_neg (hidx_ne_0V r i1 0).symm, if_neg (hidx_ne_0V r i1 1).symm,
          if_neg (hidx_ne_0V r i1 2).symm, if_neg (hidx_ne_0V r i1 3).symm]
      fin_cases r <;> simp [hidx0_inj.eq_iff]
    have hb0 : (σ1 (0, 0)).1 = (σ2 (0, 0)).1 := by
      have := congrArg (fun x => coord x (idx0 0)) hEq
      simpa [hcoord_e] using this
    have hb1 : (σ1 (0, 0)).2 = (σ2 (0, 0)).2 := by
      have := congrArg (fun x => coord x (idx0 3)) hEq
      simpa [hcoord_e] using this
    have hm1 := hvmask_edge ⟨⟨(i1, j1), hlt1⟩, σ1⟩ i1
    have hm2 := hvmask_edge ⟨⟨(i1, j1), hlt1⟩, σ2⟩ i1
    rw [if_neg (ne_of_lt hlt1), if_pos rfl] at hm1 hm2
    rw [hEq] at hm1
    have hm_eq := hm1.symm.trans hm2
    have hm00 : (σ1 (1, 0)).1 + (σ1 (0, 0)).1 = (σ2 (1, 0)).1 + (σ2 (0, 0)).1 := congrFun hm_eq 0
    have hm11 : (σ1 (0, 1)).2 + (σ1 (0, 0)).2 = (σ2 (0, 1)).2 + (σ2 (0, 0)).2 := congrFun hm_eq 1
    have hm10 : (σ1 (1, 0)).2 + (σ1 (0, 0)).2 = (σ2 (1, 0)).2 + (σ2 (0, 0)).2 := congrFun hm_eq 2
    have hm01 : (σ1 (0, 1)).1 + (σ1 (0, 0)).1 = (σ2 (0, 1)).1 + (σ2 (0, 0)).1 := congrFun hm_eq 3
    have hσ_eq : σ1 = σ2 := by
      ext ⟨x, y⟩
      · have h1 := congrArg Prod.fst ((perm_affine σ1).1 x y)
        have h2 := congrArg Prod.fst ((perm_affine σ2).1 x y)
        dsimp only at h1 h2
        rw [h1, h2, hm00, hm01, hb0]
      · have h1 := congrArg Prod.snd ((perm_affine σ1).1 x y)
        have h2 := congrArg Prod.snd ((perm_affine σ2).1 x y)
        dsimp only at h1 h2
        rw [h1, h2, hm10, hm11, hb1]
    subst hσ_eq; rfl
  let C : Finset E := C_pre.image Inv.inv
  let unary : Fin n × Q → E := fun p => (unary_pre p)⁻¹
  let edge : Edge → E := fun e => (edge_pre e)⁻¹
  refine ⟨C, unary, edge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inv_injective, hCpre_card]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact inv_ne_zero (hCpre_nz x hx)
  · intro p1 p2 h; exact hunary_pre_inj (inv_injective h)
  · intro e1 e2 h; exact hedge_pre_inj (inv_injective h)
  · intro p
    refine ⟨inv_ne_zero (hunary_pre_nz p), fun h => ?_⟩
    rcases Finset.mem_image.mp h with ⟨x, hx, hEq⟩
    exact hunary_pre_notC p (inv_injective hEq ▸ hx)
  · intro e
    refine ⟨inv_ne_zero (hedge_pre_nz e), fun h => ?_, fun p h => ?_⟩
    · rcases Finset.mem_image.mp h with ⟨x, hx, hEq⟩
      exact hedge_pre_notC e (inv_injective hEq ▸ hx)
    · exact hedge_pre_notU e p (inv_injective h)
  intro basis bit hbit U A Y N L j hj
  have hserves_iff : ∀ Z : Finset K, (0 : K) ∉ Z → (serves basis bit Z ↔ Feasible Z) := by
    intro Z hZ
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hkodd 1 Z hZ
    change serves basis bit Z ↔ _ at h29
    rw [h29]
    constructor
    · rintro ⟨u, f, hz⟩
      exact ⟨hZ, u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mp (hz z hzm)⟩
    · rintro ⟨_, u, f, hz⟩
      exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mpr (hz z hzm)⟩
  have hmaximal_iff : ∀ Z : Finset K, maximal basis bit Z ↔ Maximal Z := by
    intro Z
    constructor
    · rintro ⟨h0Z, hserv, hmax⟩
      refine ⟨(hserves_iff Z h0Z).mp hserv, fun z hz0 hzZ hFins => ?_⟩
      have h0ins : (0 : K) ∉ insert z Z := by simp [hz0.symm, h0Z]
      exact hmax z hz0 hzZ ((hserves_iff (insert z Z) h0ins).mpr hFins)
    · rintro ⟨hFZ, hM⟩
      refine ⟨hFZ.1, (hserves_iff Z hFZ.1).mpr hFZ, fun z hz0 hzZ hserv => ?_⟩
      have h0ins : (0 : K) ∉ insert z Z := by simp [hz0.symm, hFZ.1]
      exact hM z hz0 hzZ ((hserves_iff (insert z Z) h0ins).mp hserv)
  let detE : Finset K → E → F := fun S x =>
    if x ≠ 0 ∧ (algebraMap E K x)⁻¹ ∈ S then 1 else 0
  have hdetE_supp3 : ∀ (u1 r0 r1 : K) (x : E),
      detE (supp3 trK (u1, r0, r1)) x =
        Q4 (mulForm trE (T r0)) (mulForm trE (T (r0 * u1)))
           (mulForm trE (T r1)) (mulForm trE (T (r1 * u1))) x := by
    intro u1 r0 r1 x
    dsimp only [detE]
    by_cases hx0 : x = 0
    · subst hx0; simp [Q4]
    · have halg0 : algebraMap E K x ≠ 0 := fun h => hx0 ((algebraMap E K).injective (by rw [h, map_zero]))
      have hmem : (algebraMap E K x)⁻¹ ∈ supp3 trK (u1, r0, r1) ↔
          Q4 (mulForm trE (T r0)) (mulForm trE (T (r0 * u1)))
             (mulForm trE (T r1)) (mulForm trE (T (r1 * u1))) x ≠ 0 := by
        dsimp only [supp3]
        rw [Finset.mem_filter, mem_Knz, inv_inv]
        unfold Q4
        simp only [hmul_compat]
        exact ⟨And.right, fun h => ⟨inv_ne_zero halg0, h⟩⟩
      by_cases hq : Q4 (mulForm trE (T r0)) (mulForm trE (T (r0 * u1)))
          (mulForm trE (T r1)) (mulForm trE (T (r1 * u1))) x = 0
      · have hnot : ¬ (x ≠ 0 ∧ (algebraMap E K x)⁻¹ ∈ supp3 trK (u1, r0, r1)) := by
          intro h; exact (hmem.mp h.2) hq
        rw [if_neg hnot, hq]
      · have h1 : Q4 (mulForm trE (T r0)) (mulForm trE (T (r0 * u1)))
            (mulForm trE (T r1)) (mulForm trE (T (r1 * u1))) x = 1 := zmod2_eq_one_of_ne_zero hq
        rw [if_pos ⟨hx0, hmem.mpr hq⟩, h1]
  let Y_pre : Finset E := C_pre ∪ U.image unary_pre ∪ A.image edge_pre
  have hY_eq : Y = Y_pre.image (fun x => (algebraMap E K x)⁻¹) := by
    ext z
    simp only [Y, Y_pre, C, unary, edge, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨w, (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
      · exact ⟨x, Or.inl (Or.inl hx), (map_inv₀ (algebraMap E K) x).symm⟩
      · exact ⟨unary_pre p, Or.inl (Or.inr ⟨p, hp, rfl⟩), (map_inv₀ (algebraMap E K) (unary_pre p)).symm⟩
      · exact ⟨edge_pre e, Or.inr ⟨e, he, rfl⟩, (map_inv₀ (algebraMap E K) (edge_pre e)).symm⟩
    · rintro ⟨x, (hx | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
      · exact ⟨x⁻¹, Or.inl (Or.inl ⟨x, hx, rfl⟩), map_inv₀ (algebraMap E K) x⟩
      · exact ⟨(unary_pre p)⁻¹, Or.inl (Or.inr ⟨p, hp, rfl⟩), map_inv₀ (algebraMap E K) (unary_pre p)⟩
      · exact ⟨(edge_pre e)⁻¹, Or.inr ⟨e, he, rfl⟩, map_inv₀ (algebraMap E K) (edge_pre e)⟩
  have hYpre_nz : ∀ x ∈ Y_pre, x ≠ 0 := by
    intro x hx
    simp only [Y_pre, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with (hxC | ⟨p, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact hCpre_nz x hxC
    · exact hunary_pre_nz p
    · exact hedge_pre_nz e
  have hYsub_iff : ∀ S : Finset K, Y ⊆ S ↔ ∀ x ∈ Y_pre, detE S x = 1 := by
    intro S
    rw [hY_eq]
    constructor
    · intro hsub x hx
      have hx0 : x ≠ 0 := hYpre_nz x hx
      have hmem : (algebraMap E K x)⁻¹ ∈ S := hsub (Finset.mem_image_of_mem _ hx)
      simp [detE, hx0, hmem]
    · intro hall z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hd := hall x hx
      dsimp only [detE] at hd
      split_ifs at hd with h
      · exact h.2
      · exact absurd hd (by decide)
  let mkPi : (Fin n → Q) → (Fin 4 → F) → (E →ₗ[F] (Fin 4 → F)) := fun f w0 =>
    bE.constr F (fun idx =>
      if h0 : idx.val < 4 then Pi.single ⟨idx.val, h0⟩ 1
      else if hV : idx.val < 4 + 4 * n then
        let i : Fin n := ⟨(idx.val - 4) / 4, by omega⟩
        let r : ℕ := (idx.val - 4) % 4
        if r = 0 then (f i).1 • e16.symm 1
        else if r = 1 then (f i).2 • e16.symm 8
        else if r = 2 then (f i).1 • e16.symm 8
        else (f i).2 • e16.symm 1
      else w0)
  have hmkPi_idx0 : ∀ f w0 (r : Fin 4), mkPi f w0 (bE (idx0 r)) = Pi.single r 1 := by
    intro f w0 r
    dsimp only [mkPi]
    rw [bE.constr_basis]
    have hlt : (idx0 r).val < 4 := r.isLt
    rw [dif_pos hlt]
  have hmkPi_ι0 : ∀ f w0 (v : Fin 4 → F), mkPi f w0 (ι0 v) = v := by
    intro f w0 v
    dsimp only [ι0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    simp_rw [map_smul, hmkPi_idx0]
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hmkPi_vec0 : ∀ f w0 (m : Fin 16), mkPi f w0 (vec0 m) = e16.symm m :=
    fun f w0 m => hmkPi_ι0 f w0 (e16.symm m)
  have hmkPi_u0 : ∀ f w0, mkPi f w0 u0 = e16.symm 1 := fun f w0 => by
    rw [← hvec0_1]; exact hmkPi_vec0 f w0 1
  have hmkPi_v0 : ∀ f w0, mkPi f w0 v0 = e16.symm 8 := fun f w0 => by
    rw [← hvec0_8]; exact hmkPi_vec0 f w0 8
  have hmkPi_p0 : ∀ f w0 (i : Fin n), mkPi f w0 (pE i 0) = (f i).1 • e16.symm 1 := by
    intro f w0 i; dsimp only [mkPi, pE]; rw [bE.constr_basis]
    have h1 : ¬ (idxV i 0).val < 4 := by dsimp only [idxV]; omega
    have h2 : (idxV i 0).val < 4 + 4 * n := by dsimp only [idxV]; omega
    rw [dif_neg h1, dif_pos h2]
    have hd : ((idxV i 0).val - 4) / 4 = i.val := by dsimp only [idxV]; omega
    have hm : ((idxV i 0).val - 4) % 4 = 0 := by dsimp only [idxV]; omega
    simp [hd, hm]
  have hmkPi_p1 : ∀ f w0 (i : Fin n), mkPi f w0 (pE i 1) = (f i).2 • e16.symm 8 := by
    intro f w0 i; dsimp only [mkPi, pE]; rw [bE.constr_basis]
    have h1 : ¬ (idxV i 1).val < 4 := by dsimp only [idxV]; omega
    have h2 : (idxV i 1).val < 4 + 4 * n := by dsimp only [idxV]; omega
    rw [dif_neg h1, dif_pos h2]
    have hd : ((idxV i 1).val - 4) / 4 = i.val := by dsimp only [idxV]; omega
    have hm : ((idxV i 1).val - 4) % 4 = 1 := by dsimp only [idxV]; omega
    simp [hd, hm]
  have hmkPi_p2 : ∀ f w0 (i : Fin n), mkPi f w0 (pE i 2) = (f i).1 • e16.symm 8 := by
    intro f w0 i; dsimp only [mkPi, pE]; rw [bE.constr_basis]
    have h1 : ¬ (idxV i 2).val < 4 := by dsimp only [idxV]; omega
    have h2 : (idxV i 2).val < 4 + 4 * n := by dsimp only [idxV]; omega
    rw [dif_neg h1, dif_pos h2]
    have hd : ((idxV i 2).val - 4) / 4 = i.val := by dsimp only [idxV]; omega
    have hm : ((idxV i 2).val - 4) % 4 = 2 := by dsimp only [idxV]; omega
    simp [hd, hm]
  have hmkPi_p3 : ∀ f w0 (i : Fin n), mkPi f w0 (pE i 3) = (f i).2 • e16.symm 1 := by
    intro f w0 i; dsimp only [mkPi, pE]; rw [bE.constr_basis]
    have h1 : ¬ (idxV i 3).val < 4 := by dsimp only [idxV]; omega
    have h2 : (idxV i 3).val < 4 + 4 * n := by dsimp only [idxV]; omega
    rw [dif_neg h1, dif_pos h2]
    have hd : ((idxV i 3).val - 4) / 4 = i.val := by dsimp only [idxV]; omega
    have hm : ((idxV i 3).val - 4) % 4 = 3 := by dsimp only [idxV]; omega
    simp [hd, hm]
  have hmkPi_wE : ∀ f w0, mkPi f w0 wE = w0 := by
    intro f w0; dsimp only [mkPi, wE]; rw [bE.constr_basis]
    have h1 : ¬ idxW.val < 4 := by dsimp only [idxW]; omega
    have h2 : ¬ idxW.val < 4 + 4 * n := by dsimp only [idxW]; omega
    rw [dif_neg h1, dif_neg h2]
  let qLoc : (Fin n → Q) → (Fin 4 → F) → (E → F) := fun f w0 x => q0F (mkPi f w0 x)
  have hqLoc_inj : Function.Injective (fun p : (Fin n → Q) × (Fin 4 → F) => qLoc p.1 p.2) := by
    rintro ⟨f1, w1⟩ ⟨f2, w2⟩ hEq
    have hpi_eq : ∀ x : E, mkPi f1 w1 x = mkPi f2 w2 x := by
      intro x
      have hpol : ∀ u : Fin 4 → F,
          q0F (u + mkPi f1 w1 x) + q0F u + q0F (mkPi f1 w1 x) =
          q0F (u + mkPi f2 w2 x) + q0F u + q0F (mkPi f2 w2 x) := by
        intro u
        have h1 := congrFun hEq (ι0 u + x)
        have h2 := congrFun hEq (ι0 u)
        have h3 := congrFun hEq x
        dsimp only [qLoc] at h1 h2 h3
        rw [map_add, map_add, hmkPi_ι0, hmkPi_ι0] at h1
        rw [hmkPi_ι0, hmkPi_ι0] at h2
        rw [h1, h2, h3]
      have hdiff : mkPi f1 w1 x + mkPi f2 w2 x = 0 := by
        apply q0F_nondeg
        intro u
        rw [q0F_polar]
        have h := hpol u
        rw [q0F_polar, q0F_polar] at h
        simp only [Pi.add_apply]
        have hlin : u 0 * (mkPi f1 w1 x 3 + mkPi f2 w2 x 3) +
            u 3 * (mkPi f1 w1 x 0 + mkPi f2 w2 x 0) +
            u 1 * (mkPi f1 w1 x 2 + mkPi f2 w2 x 2) +
            u 2 * (mkPi f1 w1 x 1 + mkPi f2 w2 x 1) =
            (u 0 * mkPi f1 w1 x 3 + u 3 * mkPi f1 w1 x 0 + u 1 * mkPi f1 w1 x 2 + u 2 * mkPi f1 w1 x 1) +
            (u 0 * mkPi f2 w2 x 3 + u 3 * mkPi f2 w2 x 0 + u 1 * mkPi f2 w2 x 2 + u 2 * mkPi f2 w2 x 1) := by ring
        rw [hlin, h, zmod2_add_self]
      ext r
      exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hdiff r)
    apply Prod.ext
    · funext i
      have hp0 := hpi_eq (pE i 0)
      have hp1 := hpi_eq (pE i 1)
      rw [hmkPi_p0, hmkPi_p0] at hp0
      rw [hmkPi_p1, hmkPi_p1] at hp1
      apply Prod.ext
      · have h10 : e16.symm 1 0 = 1 := by decide
        have := congrFun hp0 0
        simp only [Pi.smul_apply, smul_eq_mul, h10, mul_one] at this
        exact this
      · have h83 : e16.symm 8 3 = 1 := by decide
        have := congrFun hp1 3
        simp only [Pi.smul_apply, smul_eq_mul, h83, mul_one] at this
        exact this
    · have hw := hpi_eq wE
      rwa [hmkPi_wE, hmkPi_wE] at hw
  let SolFin : Finset (Fin n → Q) := Finset.univ.filter (fun f =>
    (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1))
  have hL_eq : L = SolFin.card := by
    dsimp only [L]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmkPi_unary : ∀ f w0 (p : Fin n × Q),
      mkPi f w0 (unary_pre p) = (p.2.1 + (f p.1).1) • e16.symm 1 + (p.2.2 + (f p.1).2) • e16.symm 8 := by
    rintro f w0 ⟨i, a, b⟩
    dsimp only [unary_pre]
    rw [map_add, map_add, map_add, map_smul, map_smul, hmkPi_u0, hmkPi_v0, hmkPi_p0, hmkPi_p1]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmkPi_edge : ∀ f w0 (e : Edge),
      mkPi f w0 (edge_pre e) =
        ((f e.1.val.2).1 + (e.2 (f e.1.val.1)).1) • e16.symm 1 +
        ((f e.1.val.2).2 + (e.2 (f e.1.val.1)).2) • e16.symm 8 := by
    intro f w0 e
    set i := e.1.val.1; set j := e.1.val.2; set σ := e.2
    have haff := (perm_affine σ).1 (f i).1 (f i).2
    have h1 := congrArg Prod.fst haff
    have h2 := congrArg Prod.snd haff
    dsimp only at h1 h2
    dsimp only [edge_pre]
    rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        hmkPi_u0, hmkPi_v0, hmkPi_p0, hmkPi_p1, hmkPi_p0, hmkPi_p1, hmkPi_p2, hmkPi_p3]
    rw [h1, h2]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hqLoc_Y : ∀ f w0, (∀ x ∈ Y_pre, qLoc f w0 x = 1) ↔ f ∈ SolFin := by
    intro f w0
    have hC_ok : ∀ x ∈ C_pre, qLoc f w0 x = 1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx0 | hxU
      · rcases Finset.mem_image.mp hx0 with ⟨m, hm, rfl⟩
        dsimp only [qLoc]; rw [hmkPi_vec0, q0F_eq_one_iff_q0b, e16.apply_symm_apply]
        exact (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      · rcases Finset.mem_biUnion.mp hxU with ⟨i, _, hxi⟩
        simp only [Ci_pre, Finset.mem_union] at hxi
        rcases hxi with (((((h | h) | h) | h) | h) | h)
        · rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩
          dsimp only [qLoc]
          rw [map_add, hmkPi_vec0, hmkPi_p0, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply]
          have hmem : m ∈ Xu := List.mem_toFinset.mp hm
          rcases zmod2_cases (f i).1 with hc | hc
          · rw [hc, zero_smul, e16_zero]
            exact List.all_eq_true.mp ((Xu_force 0).mpr (Or.inl rfl)) m hmem
          · rw [hc, one_smul, e16.apply_symm_apply]
            exact List.all_eq_true.mp ((Xu_force 1).mpr (Or.inr rfl)) m hmem
        · rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩
          dsimp only [qLoc]
          rw [map_add, hmkPi_vec0, hmkPi_p1, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply]
          have hmem : m ∈ Xv := List.mem_toFinset.mp hm
          rcases zmod2_cases (f i).2 with hc | hc
          · rw [hc, zero_smul, e16_zero]
            exact List.all_eq_true.mp ((Xv_force 0).mpr (Or.inl rfl)) m hmem
          · rw [hc, one_smul, e16.apply_symm_apply]
            exact List.all_eq_true.mp ((Xv_force 8).mpr (Or.inr rfl)) m hmem
        · rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩
          dsimp only [qLoc]
          rw [map_add, hmkPi_vec0, hmkPi_p2, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply]
          have hmem : m ∈ Xv := List.mem_toFinset.mp hm
          rcases zmod2_cases (f i).1 with hc | hc
          · rw [hc, zero_smul, e16_zero]
            exact List.all_eq_true.mp ((Xv_force 0).mpr (Or.inl rfl)) m hmem
          · rw [hc, one_smul, e16.apply_symm_apply]
            exact List.all_eq_true.mp ((Xv_force 8).mpr (Or.inr rfl)) m hmem
        · rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩
          dsimp only [qLoc]
          rw [map_add, hmkPi_vec0, hmkPi_p3, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply]
          have hmem : m ∈ Xu := List.mem_toFinset.mp hm
          rcases zmod2_cases (f i).2 with hc | hc
          · rw [hc, zero_smul, e16_zero]
            exact List.all_eq_true.mp ((Xu_force 0).mpr (Or.inl rfl)) m hmem
          · rw [hc, one_smul, e16.apply_symm_apply]
            exact List.all_eq_true.mp ((Xu_force 1).mpr (Or.inr rfl)) m hmem
        · simp only [B02, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> (
            dsimp only [qLoc]
            rw [map_add, map_add, hmkPi_p0, hmkPi_p2, q0F_eq_one_iff_q0b, e16_add, e16_add]
            first | rw [hmkPi_u0, e16.apply_symm_apply] | rw [hmkPi_v0, e16.apply_symm_apply]
            rcases zmod2_cases (f i).1 with hc | hc <;>
            simp [hc, e16_zero, e16.apply_symm_apply] <;> decide)
        · simp only [B13, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> (
            dsimp only [qLoc]
            rw [map_add, map_add, hmkPi_p1, hmkPi_p3, q0F_eq_one_iff_q0b, e16_add, e16_add]
            first | rw [hmkPi_u0, e16.apply_symm_apply] | rw [hmkPi_v0, e16.apply_symm_apply]
            rcases zmod2_cases (f i).2 with hc | hc <;>
            simp [hc, e16_zero, e16.apply_symm_apply] <;> decide)
    constructor
    · intro hall
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro p hp
        have h1 := hall (unary_pre p) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
        dsimp only [qLoc] at h1
        rw [hmkPi_unary, q0F_uv] at h1
        intro hEq; apply h1
        rw [hEq]; apply Prod.ext <;> exact zmod2_add_self _
      · intro e he
        have h1 := hall (edge_pre e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
        dsimp only [qLoc] at h1
        rw [hmkPi_edge, q0F_uv] at h1
        intro hEq; apply h1
        rw [hEq]; apply Prod.ext <;> exact zmod2_add_self _
    · intro hf x hx
      rcases (Finset.mem_filter.mp hf).2 with ⟨hUok, hAok⟩
      simp only [Y_pre, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with (hxC | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩
      · exact hC_ok x hxC
      · dsimp only [qLoc]; rw [hmkPi_unary, q0F_uv]
        intro h0; apply hUok p hp
        have h1 := (zmod2_add_eq_zero_iff _ _).mp (congrArg Prod.fst h0)
        have h2 := (zmod2_add_eq_zero_iff _ _).mp (congrArg Prod.snd h0)
        exact Prod.ext h1.symm h2.symm
      · dsimp only [qLoc]; rw [hmkPi_edge, q0F_uv]
        intro h0; apply hAok e he
        have h1 := (zmod2_add_eq_zero_iff _ _).mp (congrArg Prod.fst h0)
        have h2 := (zmod2_add_eq_zero_iff _ _).mp (congrArg Prod.snd h0)
        exact Prod.ext h1 h2
  have hY_char : ∀ S ∈ (MaxSet (K := K)), Y ⊆ S ↔ ∃ f ∈ SolFin, ∃ w0 : Fin 4 → F, detE S = qLoc f w0 := by
    intro S hS
    rw [hYsub_iff]
    constructor
    · intro hall
      rcases MaxSet_in_supp3 trK htrK_ne S hS with ⟨⟨u1, r0, r1⟩, rfl⟩
      let a0 := T r0; let b0 := T (r0 * u1); let c0 := T r1; let d0 := T (r1 * u1)
      let Ψ0 : E →ₗ[F] (Fin 4 → F) :=
        LinearMap.pi ![mulForm trE a0, mulForm trE b0, mulForm trE c0, mulForm trE d0]
      have hdet_eq : ∀ x : E, detE (supp3 trK (u1, r0, r1)) x = q0F (Ψ0 x) :=
        fun x => hdetE_supp3 u1 r0 r1 x
      let ma : Fin 16 := e16 (fun r => mulForm trE a0 (bE (idx0 r)))
      let mb : Fin 16 := e16 (fun r => mulForm trE b0 (bE (idx0 r)))
      let mc : Fin 16 := e16 (fun r => mulForm trE c0 (bE (idx0 r)))
      let md : Fin 16 := e16 (fun r => mulForm trE d0 (bE (idx0 r)))
      have hdot_vec0 : ∀ (R : E) (m : Fin 16), m = e16 (fun r => mulForm trE R (bE (idx0 r))) →
          ∀ x : Fin 16, mulForm trE R (vec0 x) = if dot16 m x then 1 else 0 := by
        intro R m hm x
        dsimp only [vec0, ι0, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum]; simp only [map_smul, smul_eq_mul]
        have hci : ∀ r : Fin 4, mulForm trE R (bE (idx0 r)) = e16.symm m r := by
          intro r; rw [hm]; exact (congrFun (e16.symm_apply_apply (fun s => mulForm trE R (bE (idx0 s)))) r).symm
        simp_rw [hci]
        exact dot16_sum_eq m x
      have hq4_vec0 : ∀ x : Fin 16, q0F (Ψ0 (vec0 x)) = if q4b ma mb mc md x then 1 else 0 := by
        intro x
        change mulForm trE a0 (vec0 x) + mulForm trE d0 (vec0 x) +
               mulForm trE a0 (vec0 x) * mulForm trE d0 (vec0 x) +
               mulForm trE b0 (vec0 x) * mulForm trE c0 (vec0 x) = _
        rw [hdot_vec0 a0 ma rfl x, hdot_vec0 b0 mb rfl x, hdot_vec0 c0 mc rfl x, hdot_vec0 d0 md rfl x]
        unfold q4b
        cases dot16 ma x <;> cases dot16 mb x <;> cases dot16 mc x <;> cases dot16 md x <;> decide
      have hO0_hit : ∀ x ∈ O0, q4b ma mb mc md x = true := by
        intro x hx
        have hmem : vec0 x ∈ Y_pre :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hx))))
        have h1 := hall (vec0 x) hmem
        rw [hdet_eq, hq4_vec0] at h1
        cases hb : q4b ma mb mc md x
        · rw [hb] at h1; exact absurd h1 (by decide)
        · rfl
      have hall_q4 : ∀ x : Fin 16, q4b ma mb mc md x = q0b x := O0_rigid ma mb mc md hO0_hit
      have hV0_q0 : ∀ v : Fin 4 → F, q0F (Ψ0 (ι0 v)) = q0F v := by
        intro v
        have hv : v = e16.symm (e16 v) := (e16.symm_apply_apply v).symm
        conv_lhs => rw [hv]
        change q0F (Ψ0 (vec0 (e16 v))) = q0F v
        rw [hq4_vec0, hall_q4]
        have hiff := q0F_eq_one_iff_q0b v
        rcases zmod2_cases (q0F v) with hq | hq <;> cases hb : q0b (e16 v) <;> simp [hq, hb] at hiff ⊢
      let M : (Fin 4 → F) →ₗ[F] (Fin 4 → F) := Ψ0.comp ι0
      have hM_inj : Function.Injective M := by
        have hker : ∀ v, M v = 0 → v = 0 := by
          intro v hv
          apply q0F_nondeg v
          intro u
          have h1 := hV0_q0 (u + v)
          have h2 := hV0_q0 u
          have h3 := hV0_q0 v
          change q0F (M (u + v)) = q0F (u + v) at h1
          change q0F (M u) = q0F u at h2
          change q0F (M v) = q0F v at h3
          rw [← h1, ← h2, ← h3, map_add, hv, add_zero]
          simp [q0F, zmod2_add_self]
        intro u v hEq
        have h0 : M (u - v) = 0 := by rw [map_sub, hEq, sub_self]
        exact sub_eq_zero.mp (hker (u - v) h0)
      have hM_bij : Function.Bijective M := Finite.injective_iff_bijective.mp hM_inj
      let M_eq : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) := LinearEquiv.ofBijective M hM_bij
      let π : E →ₗ[F] (Fin 4 → F) := M_eq.symm.toLinearMap.comp Ψ0
      have hπ_ι0 : ∀ v : Fin 4 → F, π (ι0 v) = v := fun v => M_eq.symm_apply_apply v
      have hπ_vec0 : ∀ m : Fin 16, π (vec0 m) = e16.symm m := fun m => hπ_ι0 (e16.symm m)
      have hπ_u0 : π u0 = e16.symm 1 := by rw [← hvec0_1]; exact hπ_vec0 1
      have hπ_v0 : π v0 = e16.symm 8 := by rw [← hvec0_8]; exact hπ_vec0 8
      have hdet_π : ∀ x : E, detE (supp3 trK (u1, r0, r1)) x = q0F (π x) := by
        intro x
        rw [hdet_eq]
        have hMπ : M (π x) = Ψ0 x := M_eq.apply_symm_apply (Ψ0 x)
        rw [← hMπ]
        exact hV0_q0 (π x)
      let f : Fin n → Q := fun i => (π (pE i 0) 0, π (pE i 1) 3)
      let w0 : Fin 4 → F := π wE
      have hπ_p : ∀ i : Fin n,
          π (pE i 0) = (f i).1 • e16.symm 1 ∧ π (pE i 1) = (f i).2 • e16.symm 8 ∧
          π (pE i 2) = (f i).1 • e16.symm 8 ∧ π (pE i 3) = (f i).2 • e16.symm 1 := by
        intro i
        have hmemCi : ∀ x ∈ Ci_pre i, q0F (π x) = 1 := fun x hx => by
          rw [← hdet_π x]
          exact hall x (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))))
        let m0 := e16 (π (pE i 0))
        let m1 := e16 (π (pE i 1))
        let m2 := e16 (π (pE i 2))
        let m3 := e16 (π (pE i 3))
        have hm0 : m0 = 0 ∨ m0 = 1 := (Xu_force m0).mp (List.all_eq_true.mpr (fun m hm => by
          have h1 := hmemCi (vec0 m + pE i 0) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hm)))))))
          rw [map_add, hπ_vec0, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply] at h1
          exact h1))
        have hm1 : m1 = 0 ∨ m1 = 8 := (Xv_force m1).mp (List.all_eq_true.mpr (fun m hm => by
          have h1 := hmemCi (vec0 m + pE i 1) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hm)))))))
          rw [map_add, hπ_vec0, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply] at h1
          exact h1))
        have hm2 : m2 = 0 ∨ m2 = 8 := (Xv_force m2).mp (List.all_eq_true.mpr (fun m hm => by
          have h1 := hmemCi (vec0 m + pE i 2) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hm))))))
          rw [map_add, hπ_vec0, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply] at h1
          exact h1))
        have hm3 : m3 = 0 ∨ m3 = 1 := (Xu_force m3).mp (List.all_eq_true.mpr (fun m hm => by
          have h1 := hmemCi (vec0 m + pE i 3) (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hm)))))
          rw [map_add, hπ_vec0, q0F_eq_one_iff_q0b, e16_add, e16.apply_symm_apply] at h1
          exact h1))
        have hc02 : (m0 = 0 ∧ m2 = 0) ∨ (m0 = 1 ∧ m2 = 8) := by
          refine (couple_02 m0 m2 hm0 hm2).mp ⟨?_, ?_⟩
          · have h1 := hmemCi (u0 + pE i 0 + pE i 2) (Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [B02])))
            rw [map_add, map_add, hπ_u0, q0F_eq_one_iff_q0b, add_assoc, e16_add, e16_add,
                e16.apply_symm_apply] at h1
            exact h1
          · have h1 := hmemCi (v0 + pE i 0 + pE i 2) (Finset.mem_union_left _ (Finset.mem_union_right _
              (by simp [B02])))
            rw [map_add, map_add, hπ_v0, q0F_eq_one_iff_q0b, add_assoc, e16_add, e16_add,
                e16.apply_symm_apply] at h1
            exact h1
        have hc13 : (m1 = 0 ∧ m3 = 0) ∨ (m1 = 8 ∧ m3 = 1) := by
          refine (couple_13 m1 m3 hm1 hm3).mp ⟨?_, ?_⟩
          · have h1 := hmemCi (u0 + pE i 1 + pE i 3) (Finset.mem_union_right _ (by simp [B13]))
            rw [map_add, map_add, hπ_u0, q0F_eq_one_iff_q0b, add_assoc, e16_add, e16_add,
                e16.apply_symm_apply] at h1
            exact h1
          · have h1 := hmemCi (v0 + pE i 1 + pE i 3) (Finset.mem_union_right _ (by simp [B13]))
            rw [map_add, map_add, hπ_v0, q0F_eq_one_iff_q0b, add_assoc, e16_add, e16_add,
                e16.apply_symm_apply] at h1
            exact h1
        have hp02 : π (pE i 0) = (f i).1 • e16.symm 1 ∧ π (pE i 2) = (f i).1 • e16.symm 8 := by
          rcases hc02 with ⟨h0, h2⟩ | ⟨h0, h2⟩
          · have hv0 : π (pE i 0) = 0 := e16.injective (by rw [e16_zero]; exact h0)
            have hv2 : π (pE i 2) = 0 := e16.injective (by rw [e16_zero]; exact h2)
            simp [f, hv0, hv2]
          · have hv0 : π (pE i 0) = e16.symm 1 := e16.injective (by rw [e16.apply_symm_apply]; exact h0)
            have hv2 : π (pE i 2) = e16.symm 8 := e16.injective (by rw [e16.apply_symm_apply]; exact h2)
            have hf1 : (f i).1 = 1 := by dsimp only [f]; rw [hv0]; decide
            rw [hf1, one_smul, one_smul]; exact ⟨hv0, hv2⟩
        have hp13 : π (pE i 1) = (f i).2 • e16.symm 8 ∧ π (pE i 3) = (f i).2 • e16.symm 1 := by
          rcases hc13 with ⟨h1, h3⟩ | ⟨h1, h3⟩
          · have hv1 : π (pE i 1) = 0 := e16.injective (by rw [e16_zero]; exact h1)
            have hv3 : π (pE i 3) = 0 := e16.injective (by rw [e16_zero]; exact h3)
            simp [f, hv1, hv3]
          · have hv1 : π (pE i 1) = e16.symm 8 := e16.injective (by rw [e16.apply_symm_apply]; exact h1)
            have hv3 : π (pE i 3) = e16.symm 1 := e16.injective (by rw [e16.apply_symm_apply]; exact h3)
            have hf2 : (f i).2 = 1 := by dsimp only [f]; rw [hv1]; decide
            rw [hf2, one_smul, one_smul]; exact ⟨hv1, hv3⟩
        exact ⟨hp02.1, hp13.1, hp02.2, hp13.2⟩
      have hπ_eq_mkPi : π = mkPi f w0 := by
        apply bE.ext
        intro idx
        by_cases h0 : idx.val < 4
        · have hidx : idx = idx0 ⟨idx.val, h0⟩ := Fin.ext rfl
          rw [hidx, hmkPi_idx0]
          have hι : bE (idx0 ⟨idx.val, h0⟩) = ι0 (Pi.single ⟨idx.val, h0⟩ 1) := by
            dsimp only [ι0, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single ⟨idx.val, h0⟩]
            · simp
            · intro s _ hs; simp [Pi.single_apply, hs]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hι, hπ_ι0]
        · by_cases hV : idx.val < 4 + 4 * n
          · let i : Fin n := ⟨(idx.val - 4) / 4, by omega⟩
            let r : ℕ := (idx.val - 4) % 4
            have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
            rcases hr with hr | hr | hr | hr
            · have hidx : idx = idxV i 0 := Fin.ext (by dsimp only [idxV, i]; omega)
              rw [hidx]; exact (hπ_p i).1.trans (hmkPi_p0 f w0 i).symm
            · have hidx : idx = idxV i 1 := Fin.ext (by dsimp only [idxV, i]; omega)
              rw [hidx]; exact (hπ_p i).2.1.trans (hmkPi_p1 f w0 i).symm
            · have hidx : idx = idxV i 2 := Fin.ext (by dsimp only [idxV, i]; omega)
              rw [hidx]; exact (hπ_p i).2.2.1.trans (hmkPi_p2 f w0 i).symm
            · have hidx : idx = idxV i 3 := Fin.ext (by dsimp only [idxV, i]; omega)
              rw [hidx]; exact (hπ_p i).2.2.2.trans (hmkPi_p3 f w0 i).symm
          · have hidx : idx = idxW := Fin.ext (by dsimp only [idxW]; omega)
            rw [hidx]; exact (hmkPi_wE f w0).symm
      have hdet_qLoc : detE (supp3 trK (u1, r0, r1)) = qLoc f w0 := by
        funext x; rw [hdet_π x, hπ_eq_mkPi]
      refine ⟨f, (hqLoc_Y f w0).mp (fun x hx => by rw [← hdet_qLoc]; exact hall x hx), w0, hdet_qLoc⟩
    · rintro ⟨f, hf, w0, hdet⟩ x hx
      rw [hdet]
      exact (hqLoc_Y f w0).mpr hf x hx
  have hfiber_dvd : ∀ (f : Fin n → Q) (w0 : Fin 4 → F),
      q ^ 4 ∣ ((MaxSet (K := K)).filter (fun S => detE S = qLoc f w0)).card + 10 * q ^ 3 := by
    intro f w0
    let π := mkPi f w0
    let Ω : Finset (Finset K) := (MaxSet (K := K)).filter (fun S => detE S = qLoc f w0)
    let Quad : Finset (E × E × E × E) := Finset.univ.filter (fun t =>
      ∀ x : E, Q4 (mulForm trE t.1) (mulForm trE t.2.1) (mulForm trE t.2.2.1) (mulForm trE t.2.2.2) x = q0F (π x))
    let GQuad : Finset (K × K × K × K) := Finset.univ.filter (fun t =>
      t.1 * t.2.2.2 = t.2.1 * t.2.2.1 ∧ (T t.1, T t.2.1, T t.2.2.1, T t.2.2.2) ∈ Quad)
    let Sing : Finset (E × E × E × E) := Quad.filter (fun t => t.1 * t.2.2.2 = t.2.1 * t.2.2.1)
    have htrE_bij := mulForm_bijective trE htrE_ne
    rcases htrE_bij.2 ((LinearMap.proj (0 : Fin 4)).comp π) with ⟨aB, haB⟩
    rcases htrE_bij.2 ((LinearMap.proj (1 : Fin 4)).comp π) with ⟨bB, hbB⟩
    rcases htrE_bij.2 ((LinearMap.proj (2 : Fin 4)).comp π) with ⟨cB, hcB⟩
    rcases htrE_bij.2 ((LinearMap.proj (3 : Fin 4)).comp π) with ⟨dB, hdB⟩
    have hΨB_eq : LinearMap.pi ![mulForm trE aB, mulForm trE bB, mulForm trE cB, mulForm trE dB] = π := by
      ext x r; fin_cases r
      · exact LinearMap.congr_fun haB x
      · exact LinearMap.congr_fun hbB x
      · exact LinearMap.congr_fun hcB x
      · exact LinearMap.congr_fun hdB x
    have hindB : LinearIndependent F ![aB, bB, cB, dB] := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum j
      have h0 : mulForm trE (∑ i : Fin 4, c i • ![aB, bB, cB, dB] i) (ι0 (Pi.single j 1)) = 0 := by
        rw [hsum]; simp [mulForm]
      have hlin : mulForm trE (∑ i : Fin 4, c i • ![aB, bB, cB, dB] i) (ι0 (Pi.single j 1)) =
          ∑ i : Fin 4, c i * π (ι0 (Pi.single j 1)) i := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        have h0' := LinearMap.congr_fun haB (ι0 (Pi.single j 1))
        have h1' := LinearMap.congr_fun hbB (ι0 (Pi.single j 1))
        have h2' := LinearMap.congr_fun hcB (ι0 (Pi.single j 1))
        have h3' := LinearMap.congr_fun hdB (ι0 (Pi.single j 1))
        simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h0' h1' h2' h3'
        simp [mulForm, add_mul, smul_mul_assoc, map_add, map_smul, ← h0', ← h1', ← h2', ← h3']
      rw [hlin, hmkPi_ι0] at h0
      simpa [Pi.single_apply] using h0
    have hQuad_120 := quad_all_eq_list120 trE htrE_ne aB bB cB dB hindB
    have hQuad_card : Quad.card = 120 := by
      have hEq := hQuad_120.2.1
      simpa [Quad, hΨB_eq] using hEq
    have hQuad_ind : ∀ t ∈ Quad, LinearIndependent F ![t.1, t.2.1, t.2.2.1, t.2.2.2] := by
      intro t ht
      have h := hQuad_120.2.2 t
      simpa [Quad, hΨB_eq] using h (by simpa [Quad, hΨB_eq] using ht)
    have hQuad_a_ne0 : ∀ t ∈ Quad, t.1 ≠ 0 := fun t ht => by
      have := (hQuad_ind t ht).ne_zero (0 : Fin 4); simpa using this
    have hGQuad_ind : ∀ t ∈ GQuad, LinearIndependent F ![t.1, t.2.1, t.2.2.1, t.2.2.2] := by
      intro t ht
      have hTi := hQuad_ind (T t.1, T t.2.1, T t.2.2.1, T t.2.2.2) (Finset.mem_filter.mp ht).2.2
      rw [Fintype.linearIndependent_iff] at hTi ⊢
      intro c hsum
      apply hTi c
      have hT0 : T (∑ i : Fin 4, c i • ![t.1, t.2.1, t.2.2.1, t.2.2.2] i) = 0 := by rw [hsum, map_zero]
      rw [Fin.sum_univ_four] at hT0 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add] at hT0 ⊢
      have hsm : ∀ (a : F) (X : K), T (a • X) = a • T X :=
        fun a X => (T.restrictScalars F).map_smul a X
      simpa [hsm] using hT0
    have hGQuad_a_ne0 : ∀ t ∈ GQuad, t.1 ≠ 0 := fun t ht => by
      have := (hGQuad_ind t ht).ne_zero (0 : Fin 4); simpa using this
    have hSing_cases : Sing.card = 0 ∨ Sing.card = 12 := by
      by_cases hemp : Sing = ∅
      · exact Or.inl (by rw [hemp]; rfl)
      · right
        rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨⟨a0, b0, c0, d0⟩, hmem⟩
        rcases Finset.mem_filter.mp hmem with ⟨hQ0, hAD0⟩
        have hind0 := hQuad_ind (a0, b0, c0, d0) hQ0
        have h12 := quad_sym12_exact trE htrE_ne a0 b0 c0 d0 hAD0 hind0
        have hSing_eq : Sing = Finset.univ.filter (fun t : E × E × E × E =>
            t.1 * t.2.2.2 = t.2.1 * t.2.2.1 ∧
            ∀ x : E, Q4 (mulForm trE t.1) (mulForm trE t.2.1) (mulForm trE t.2.2.1) (mulForm trE t.2.2.2) x =
              q0F (LinearMap.pi ![mulForm trE a0, mulForm trE b0, mulForm trE c0, mulForm trE d0] x)) := by
          ext t
          have hq0_eq : ∀ x : E,
              q0F (LinearMap.pi ![mulForm trE a0, mulForm trE b0, mulForm trE c0, mulForm trE d0] x) = q0F (π x) :=
            (Finset.mem_filter.mp hQ0).2
          dsimp only [Sing, Quad]
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, hq0_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        rw [hSing_eq]
        exact h12.2
    have hGQuad_to_Ω : ∀ t ∈ GQuad, M_r4 trK t.1 t.2.1 t.2.2.1 t.2.2.2 ∈ Ω := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨hAD, hTQ⟩
      have hmax := (M_r4_props trK htrK_ne hk4 t.1 t.2.1 t.2.2.1 t.2.2.2 hAD (hGQuad_ind t ht)).1
      rw [Finset.mem_filter]
      refine ⟨hmax, ?_⟩
      funext x
      have hqx := (Finset.mem_filter.mp hTQ).2 x
      dsimp only [detE, qLoc]
      by_cases hx0 : x = 0
      · subst hx0; simp [q0F]
      · have halg0 : algebraMap E K x ≠ 0 := fun h => hx0 ((algebraMap E K).injective (by rw [h, map_zero]))
        have hmem : (algebraMap E K x)⁻¹ ∈ M_r4 trK t.1 t.2.1 t.2.2.1 t.2.2.2 ↔ q0F (π x) ≠ 0 := by
          dsimp only [M_r4]
          rw [Finset.mem_filter, mem_Knz, inv_inv]
          change Q4 (mulForm trE (T t.1)) (mulForm trE (T t.2.1))
            (mulForm trE (T t.2.2.1)) (mulForm trE (T t.2.2.2)) x = q0F (π x) at hqx
          unfold Q4 at hqx ⊢
          simp only [hmul_compat]
          exact ⟨fun ⟨_, h⟩ => by rw [← hqx]; exact h,
                 fun h => ⟨inv_ne_zero halg0, by rw [hqx]; exact h⟩⟩
        rcases zmod2_cases (q0F (π x)) with h0 | h1
        · rw [if_neg (fun h => hmem.mp h.2 h0), h0]
        · rw [if_pos ⟨hx0, hmem.mpr (by rw [h1]; decide)⟩, h1]
    have hGQuad_eq_12Ω : GQuad.card = 12 * Ω.card := by
      let φ : K × K × K × K → Finset K := fun t => M_r4 trK t.1 t.2.1 t.2.2.1 t.2.2.2
      have hbiU : GQuad = Ω.biUnion (fun S => GQuad.filter (fun t => φ t = S)) := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ht; exact ⟨φ t, hGQuad_to_Ω t ht, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      have hpw : Set.PairwiseDisjoint (↑Ω : Set (Finset K)) (fun S => GQuad.filter (fun t => φ t = S)) := by
        intro S1 _ S2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbiU, Finset.card_biUnion hpw]
      have hfib12 : ∀ S ∈ Ω, (GQuad.filter (fun t => φ t = S)).card = 12 := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSmax, hSdet⟩
        rcases MaxSet_in_supp3 trK htrK_ne S hSmax with ⟨⟨u1, r0, r1⟩, rfl⟩
        let A0 := r0; let B0 := r0 * u1; let C0 := r1; let D0 := r1 * u1
        have hAD0 : A0 * D0 = B0 * C0 := by dsimp only [A0, B0, C0, D0]; ring
        have hS_eq : supp3 trK (u1, r0, r1) = M_r4 trK A0 B0 C0 D0 := rfl
        have hmemG0 : (A0, B0, C0, D0) ∈ GQuad := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hAD0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩⟩
          have hx := congrFun hSdet x
          rw [hdetE_supp3] at hx
          exact hx
        have hind0 := hGQuad_ind (A0, B0, C0, D0) hmemG0
        have h12 := quad_sym12_exact trK htrK_ne A0 B0 C0 D0 hAD0 hind0
        have hfib_eq : GQuad.filter (fun t => φ t = supp3 trK (u1, r0, r1)) =
            Finset.univ.filter (fun t : K × K × K × K =>
              t.1 * t.2.2.2 = t.2.1 * t.2.2.1 ∧
              ∀ x : K, Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) x =
                q0F (LinearMap.pi ![mulForm trK A0, mulForm trK B0, mulForm trK C0, mulForm trK D0] x)) := by
          ext t
          dsimp only [GQuad, φ]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_eq]
          constructor
          · rintro ⟨⟨hAD, _⟩, hMeq⟩
            refine ⟨hAD, fun x => ?_⟩
            by_cases hx0 : x = 0
            · subst hx0; simp [Q4, q0F]
            · have hiff : x⁻¹ ∈ M_r4 trK t.1 t.2.1 t.2.2.1 t.2.2.2 ↔ x⁻¹ ∈ M_r4 trK A0 B0 C0 D0 := by
                rw [hMeq]
              dsimp only [M_r4] at hiff
              rw [Finset.mem_filter, Finset.mem_filter, mem_Knz, inv_inv] at hiff
              have hiff' : Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) x ≠ 0 ↔
                  Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) x ≠ 0 := by
                constructor
                · intro h; exact (hiff.mp ⟨inv_ne_zero hx0, h⟩).2
                · intro h; exact (hiff.mpr ⟨inv_ne_zero hx0, h⟩).2
              change Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) x =
                  Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) x
              rcases zmod2_cases (Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) x) with h1 | h1 <;>
              rcases zmod2_cases (Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) x) with h2 | h2
              · exact h1.trans h2.symm
              · exact absurd h1 (hiff'.mpr (by rw [h2]; decide))
              · exact absurd h2 (hiff'.mp (by rw [h1]; decide))
              · exact h1.trans h2.symm
          · rintro ⟨hAD, hQeq⟩
            refine ⟨⟨hAD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩⟩, ?_⟩
            · have hqx := hQeq (algebraMap E K x)
              have hx := congrFun hSdet x
              rw [hdetE_supp3] at hx
              change Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) (algebraMap E K x) =
                Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) (algebraMap E K x) at hqx
              change Q4 (mulForm trE (T t.1)) (mulForm trE (T t.2.1))
                (mulForm trE (T t.2.2.1)) (mulForm trE (T t.2.2.2)) x = q0F (π x)
              unfold Q4 at hqx hx ⊢
              simp only [hmul_compat] at hqx
              exact hqx.trans hx
            · ext z
              dsimp only [M_r4]
              rw [Finset.mem_filter, Finset.mem_filter, mem_Knz]
              constructor
              · rintro ⟨hz0, hq⟩; refine ⟨hz0, ?_⟩
                have heq : Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) z⁻¹ =
                    Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) z⁻¹ := hQeq z⁻¹
                rwa [← heq]
              · rintro ⟨hz0, hq⟩; refine ⟨hz0, ?_⟩
                have heq : Q4 (mulForm trK t.1) (mulForm trK t.2.1) (mulForm trK t.2.2.1) (mulForm trK t.2.2.2) z⁻¹ =
                    Q4 (mulForm trK A0) (mulForm trK B0) (mulForm trK C0) (mulForm trK D0) z⁻¹ := hQeq z⁻¹
                rwa [heq]
        rw [hfib_eq]
        exact h12.2
      rw [Finset.sum_congr rfl hfib12, Finset.sum_const, smul_eq_mul, mul_comm]
    let GExt : Finset (K × K × K × K) := GQuad.filter (fun t => t.2.1 / t.1 ∉ Set.range (algebraMap E K))
    let GBase : Finset (K × K × K × K) := GQuad.filter (fun t => t.2.1 / t.1 ∈ Set.range (algebraMap E K))
    have hG_split : GQuad.card = GExt.card + GBase.card := by
      have hdisj : Disjoint GExt GBase := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hu : GExt ∪ GBase = GQuad := by
        ext t
        simp only [GExt, GBase, Finset.mem_union, Finset.mem_filter]
        by_cases h : t.2.1 / t.1 ∈ Set.range (algebraMap E K)
        · exact ⟨fun h1 => h1.elim And.left And.left, fun ht => Or.inr ⟨ht, h⟩⟩
        · exact ⟨fun h1 => h1.elim And.left And.left, fun ht => Or.inl ⟨ht, h⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    let Kext : Finset K := Finset.univ.filter (fun u : K => u ∉ Set.range (algebraMap E K))
    have hKext_card : Kext.card = q ^ 3 - q := by
      have himg : Finset.univ.filter (fun u : K => u ∈ Set.range (algebraMap E K)) =
          Finset.univ.image (algebraMap E K) := by
        ext u; simp
      have hdisj : Disjoint Kext (Finset.univ.image (algebraMap E K)) := by
        rw [← himg]; exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hu : Kext ∪ Finset.univ.image (algebraMap E K) = Finset.univ := by
        rw [← himg]; ext u
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h : u ∈ Set.range (algebraMap E K)
        · simp [h]
        · simp [h]
      have hsum : Kext.card + (Finset.univ.image (algebraMap E K)).card = Fintype.card K := by
        rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ]
      rw [Finset.card_image_of_injective _ (algebraMap E K).injective, Finset.card_univ, hcardE, hcardK] at hsum
      omega
    have hGExt_card : GExt.card = 120 * (q ^ 3 - q) * q ^ 2 := by
      let key : K × K × K × K → K × (E × E × E × E) :=
        fun t => (t.2.1 / t.1, (T t.1, T t.2.1, T t.2.2.1, T t.2.2.2))
      have hbiU : GExt = (Kext ×ˢ Quad).biUnion (fun p => GExt.filter (fun t => key t = p)) := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Kext, Finset.mem_univ, true_and]
        constructor
        · intro ht
          rcases Finset.mem_filter.mp ht with ⟨htG, htu⟩
          exact ⟨key t, ⟨htu, (Finset.mem_filter.mp htG).2.2⟩, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      have hpw : Set.PairwiseDisjoint (↑(Kext ×ˢ Quad) : Set (K × (E × E × E × E)))
          (fun p => GExt.filter (fun t => key t = p)) := by
        intro p1 _ p2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbiU, Finset.card_biUnion hpw]
      have hfib : ∀ p ∈ Kext ×ˢ Quad, (GExt.filter (fun t => key t = p)).card = q ^ 2 := by
        rintro ⟨u, a0, b0, c0, d0⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hu, hQ⟩
        have hu_out : u ∉ Set.range (algebraMap E K) := (Finset.mem_filter.mp hu).2
        have ha0 : a0 ≠ 0 := hQuad_a_ne0 _ hQ
        let Φu : K →ₗ[E] (E × E) := LinearMap.prod T (T.comp (LinearMap.mulLeft E u))
        have hΦu_surj : Function.Surjective Φu := Phi_u_surj T hT_ne u hu_out
        have hdimEE : Module.finrank E (E × E) = 2 := by
          rw [Module.finrank_prod, Module.finrank_self]
        let FA : Finset K := Finset.univ.filter (fun X : K => Φu X = (a0, b0))
        let FC : Finset K := Finset.univ.filter (fun X : K => Φu X = (c0, d0))
        have hFA : FA.card = q := by
          have := card_linear_fiber Φu hΦu_surj (a0, b0)
          rw [hcardE, hdimK, hdimEE] at this; simpa using this
        have hFC : FC.card = q := by
          have := card_linear_fiber Φu hΦu_surj (c0, d0)
          rw [hcardE, hdimK, hdimEE] at this; simpa using this
        have hbij : (GExt.filter (fun t => key t = (u, a0, b0, c0, d0))).card = (FA ×ˢ FC).card := by
          refine Finset.card_bij (fun t _ => (t.1, t.2.2.1)) ?_ ?_ ?_
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htE, hkey⟩
            rcases Finset.mem_filter.mp htE with ⟨htG, _⟩
            have hA0 : t.1 ≠ 0 := hGQuad_a_ne0 t htG
            have hAD : t.1 * t.2.2.2 = t.2.1 * t.2.2.1 := (Finset.mem_filter.mp htG).2.1
            obtain ⟨huEq, hTa, hTb, hTc, hTd⟩ :
                t.2.1 / t.1 = u ∧ T t.1 = a0 ∧ T t.2.1 = b0 ∧ T t.2.2.1 = c0 ∧ T t.2.2.2 = d0 := by
              simpa [key] using hkey
            have hB : t.2.1 = u * t.1 := by rw [← huEq, div_mul_cancel₀ _ hA0]
            have hD : t.2.2.2 = u * t.2.2.1 := by
              apply mul_left_cancel₀ hA0; rw [hAD, hB]; ring
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hTa (by change T (u * t.1) = b0; rw [← hB]; exact hTb)⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hTc (by change T (u * t.2.2.1) = d0; rw [← hD]; exact hTd)⟩⟩
          · intro t1 ht1 t2 ht2 hEq
            obtain ⟨h1, h3⟩ : t1.1 = t2.1 ∧ t1.2.2.1 = t2.2.2.1 := Prod.mk.inj hEq
            have ht1G := (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1
            have ht2G := (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1
            have hA1 : t1.1 ≠ 0 := hGQuad_a_ne0 t1 ht1G
            have hA2 : t2.1 ≠ 0 := hGQuad_a_ne0 t2 ht2G
            have hu1 : t1.2.1 / t1.1 = u := congrArg Prod.fst (Finset.mem_filter.mp ht1).2
            have hu2 : t2.2.1 / t2.1 = u := congrArg Prod.fst (Finset.mem_filter.mp ht2).2
            have hB1 : t1.2.1 = u * t1.1 := by rw [← hu1, div_mul_cancel₀ _ hA1]
            have hB2 : t2.2.1 = u * t2.1 := by rw [← hu2, div_mul_cancel₀ _ hA2]
            have hD1 : t1.2.2.2 = u * t1.2.2.1 := by
              apply mul_left_cancel₀ hA1; rw [(Finset.mem_filter.mp ht1G).2.1, hB1]; ring
            have hD2 : t2.2.2.2 = u * t2.2.2.1 := by
              apply mul_left_cancel₀ hA2; rw [(Finset.mem_filter.mp ht2G).2.1, hB2]; ring
            exact Prod.ext h1 (Prod.ext (by rw [hB1, hB2, h1]) (Prod.ext h3 (by rw [hD1, hD2, h3])))
          · rintro ⟨A, C⟩ hAC
            rcases Finset.mem_product.mp hAC with ⟨hA, hC⟩
            have hΦA := (Finset.mem_filter.mp hA).2
            have hΦC := (Finset.mem_filter.mp hC).2
            have hTA : T A = a0 := congrArg Prod.fst hΦA
            have hTuA : T (u * A) = b0 := congrArg Prod.snd hΦA
            have hTC : T C = c0 := congrArg Prod.fst hΦC
            have hTuC : T (u * C) = d0 := congrArg Prod.snd hΦC
            have hAne0 : A ≠ 0 := fun h0 => ha0 (by rw [← hTA, h0, map_zero])
            refine ⟨(A, u * A, C, u * C), ?_, rfl⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
            · ring
            · rw [hTA, hTuA, hTC, hTuC]; exact hQ
            · rwa [mul_div_cancel_right₀ _ hAne0]
            · simp [key, mul_div_cancel_right₀ _ hAne0, hTA, hTuA, hTC, hTuC]
        rw [hbij, Finset.card_product, hFA, hFC, sq]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, hKext_card, hQuad_card,
          smul_eq_mul]
      ring
    have hGBase_card : GBase.card = Sing.card * q ^ 4 := by
      let proj : K × K × K × K → E × E × E × E := fun t => (T t.1, T t.2.1, T t.2.2.1, T t.2.2.2)
      have hproj_in : ∀ t ∈ GBase, proj t ∈ Sing := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htG, r, hr⟩
        have hA0 : t.1 ≠ 0 := hGQuad_a_ne0 t htG
        have hAD : t.1 * t.2.2.2 = t.2.1 * t.2.2.1 := (Finset.mem_filter.mp htG).2.1
        have hB : t.2.1 = r • t.1 := by rw [Algebra.smul_def, hr, div_mul_cancel₀ _ hA0]
        have hD : t.2.2.2 = r • t.2.2.1 := by
          rw [Algebra.smul_def, hr]
          apply mul_left_cancel₀ hA0; rw [hAD]; field_simp [hA0]
        rw [Finset.mem_filter]
        refine ⟨(Finset.mem_filter.mp htG).2.2, ?_⟩
        dsimp only [proj]
        rw [hB, hD, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hbiU : GBase = Sing.biUnion (fun s => GBase.filter (fun t => proj t = s)) := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ht; exact ⟨proj t, hproj_in t ht, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩; exact ht
      have hpw : Set.PairwiseDisjoint (↑Sing : Set (E × E × E × E))
          (fun s => GBase.filter (fun t => proj t = s)) := by
        intro s1 _ s2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbiU, Finset.card_biUnion hpw]
      have hfib : ∀ s ∈ Sing, (GBase.filter (fun t => proj t = s)).card = q ^ 4 := by
        rintro ⟨a0, b0, c0, d0⟩ hs
        rcases Finset.mem_filter.mp hs with ⟨hQ, hAD0⟩
        have ha0 : a0 ≠ 0 := hQuad_a_ne0 _ hQ
        let r : E := b0 / a0
        have hr_a : r * a0 = b0 := div_mul_cancel₀ _ ha0
        have hr_c : r * c0 = d0 := by
          apply mul_left_cancel₀ ha0
          calc a0 * (r * c0) = (r * a0) * c0 := by ring
            _ = b0 * c0 := by rw [hr_a]
            _ = a0 * d0 := hAD0.symm
        let FA : Finset K := Finset.univ.filter (fun X : K => T X = a0)
        let FC : Finset K := Finset.univ.filter (fun X : K => T X = c0)
        have hFA : FA.card = q ^ 2 := by
          have := card_linear_fiber T hT_surj a0
          rw [hcardE, hdimK, Module.finrank_self] at this; exact this
        have hFC : FC.card = q ^ 2 := by
          have := card_linear_fiber T hT_surj c0
          rw [hcardE, hdimK, Module.finrank_self] at this; exact this
        have hbij : (GBase.filter (fun t => proj t = (a0, b0, c0, d0))).card = (FA ×ˢ FC).card := by
          refine Finset.card_bij (fun t _ => (t.1, t.2.2.1)) ?_ ?_ ?_
          · intro t ht
            have hpr := (Finset.mem_filter.mp ht).2
            obtain ⟨hTa, _, hTc, _⟩ : T t.1 = a0 ∧ T t.2.1 = b0 ∧ T t.2.2.1 = c0 ∧ T t.2.2.2 = d0 := by
              simpa [proj] using hpr
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTa⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc⟩⟩
          · intro t1 ht1 t2 ht2 hEq
            obtain ⟨h1, h3⟩ : t1.1 = t2.1 ∧ t1.2.2.1 = t2.2.2.1 := Prod.mk.inj hEq
            have hrec : ∀ t ∈ GBase.filter (fun t => proj t = (a0, b0, c0, d0)),
                t.2.1 = r • t.1 ∧ t.2.2.2 = r • t.2.2.1 := by
              intro t ht
              rcases Finset.mem_filter.mp ht with ⟨htB, hpr⟩
              rcases Finset.mem_filter.mp htB with ⟨htG, r', hr'⟩
              have hA0 : t.1 ≠ 0 := hGQuad_a_ne0 t htG
              have hAD : t.1 * t.2.2.2 = t.2.1 * t.2.2.1 := (Finset.mem_filter.mp htG).2.1
              have hB' : t.2.1 = r' • t.1 := by rw [Algebra.smul_def, hr', div_mul_cancel₀ _ hA0]
              have hD' : t.2.2.2 = r' • t.2.2.1 := by
                rw [Algebra.smul_def, hr']
                apply mul_left_cancel₀ hA0; rw [hAD]; field_simp [hA0]
              obtain ⟨hTa, hTb, _, _⟩ : T t.1 = a0 ∧ T t.2.1 = b0 ∧ T t.2.2.1 = c0 ∧ T t.2.2.2 = d0 := by
                simpa [proj] using hpr
              have hr'_eq : r' = r := by
                have hTr : r' * a0 = b0 := by rw [← hTa, ← smul_eq_mul, ← map_smul, ← hB', hTb]
                exact mul_right_cancel₀ ha0 (hTr.trans hr_a.symm)
              rw [← hr'_eq]; exact ⟨hB', hD'⟩
            rcases hrec t1 ht1 with ⟨hB1, hD1⟩
            rcases hrec t2 ht2 with ⟨hB2, hD2⟩
            exact Prod.ext h1 (Prod.ext (by rw [hB1, hB2, h1]) (Prod.ext h3 (by rw [hD1, hD2, h3])))
          · rintro ⟨A, C⟩ hAC
            rcases Finset.mem_product.mp hAC with ⟨hA, hC⟩
            have hTA : T A = a0 := (Finset.mem_filter.mp hA).2
            have hTC : T C = c0 := (Finset.mem_filter.mp hC).2
            have hAne0 : A ≠ 0 := fun h0 => ha0 (by rw [← hTA, h0, map_zero])
            refine ⟨(A, r • A, C, r • C), ?_, rfl⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
            · rw [Algebra.smul_def, Algebra.smul_def]; ring
            · rw [map_smul, map_smul, hTA, hTC, smul_eq_mul, smul_eq_mul, hr_a, hr_c]; exact hQ
            · refine ⟨r, ?_⟩; rw [Algebra.smul_def, mul_div_cancel_right₀ _ hAne0]
            · simp [proj, map_smul, hTA, hTC, smul_eq_mul, hr_a, hr_c]
        rw [hbij, Finset.card_product, hFA, hFC]
        ring
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hq_le_q3 : q ≤ q ^ 3 := by
      have h1 : 1 ≤ q ^ 2 := by nlinarith
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * q ^ 2 := Nat.mul_le_mul_left q h1
        _ = q ^ 3 := by ring
    have hq_sub_id : (q ^ 3 - q) * q ^ 2 + q ^ 3 = q ^ 5 := by
      zify [hq_le_q3]; ring
    rcases hSing_cases with hs0 | hs12
    · have hΩ_eq : Ω.card = 10 * (q ^ 3 - q) * q ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12)
        rw [← hGQuad_eq_12Ω, hG_split, hGExt_card, hGBase_card, hs0]; ring
      refine ⟨10 * q, ?_⟩
      calc Ω.card + 10 * q ^ 3
          = 10 * ((q ^ 3 - q) * q ^ 2 + q ^ 3) := by rw [hΩ_eq]; ring
        _ = 10 * q ^ 5 := by rw [hq_sub_id]
        _ = q ^ 4 * (10 * q) := by ring
    · have hΩ_eq : Ω.card = 10 * (q ^ 3 - q) * q ^ 2 + q ^ 4 := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12)
        rw [← hGQuad_eq_12Ω, hG_split, hGExt_card, hGBase_card, hs12]; ring
      refine ⟨10 * q + 1, ?_⟩
      calc Ω.card + 10 * q ^ 3
          = 10 * ((q ^ 3 - q) * q ^ 2 + q ^ 3) + q ^ 4 := by rw [hΩ_eq]; ring
        _ = 10 * q ^ 5 + q ^ 4 := by rw [hq_sub_id]
        _ = q ^ 4 * (10 * q + 1) := by ring
  have hN_eq : N = ((MaxSet (K := K)).filter (fun S => Y ⊆ S)).card := by
    let eN : {S : Finset K // maximal basis bit S ∧ Y ⊆ S} ≃
        ↥((MaxSet (K := K)).filter (fun S => Y ⊆ S)) :=
      { toFun := fun ⟨S, h⟩ => ⟨S, Finset.mem_filter.mpr ⟨(mem_MaxSet S).mpr ((hmaximal_iff S).mp h.1), h.2⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, ⟨(hmaximal_iff S).mpr ((mem_MaxSet S).mp (Finset.mem_filter.mp hS).1),
          (Finset.mem_filter.mp hS).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    dsimp only [N]
    rw [Nat.card_congr eN, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hN_sum : N = ∑ p ∈ SolFin ×ˢ (Finset.univ : Finset (Fin 4 → F)),
      ((MaxSet (K := K)).filter (fun S => detE S = qLoc p.1 p.2)).card := by
    rw [hN_eq]
    have hbiU : (MaxSet (K := K)).filter (fun S => Y ⊆ S) =
        (SolFin ×ˢ (Finset.univ : Finset (Fin 4 → F))).biUnion
          (fun p => (MaxSet (K := K)).filter (fun S => detE S = qLoc p.1 p.2)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hS, hYS⟩
        rcases (hY_char S hS).mp hYS with ⟨f, hf, w0, hdet⟩
        exact ⟨(f, w0), hf, hS, hdet⟩
      · rintro ⟨⟨f, w0⟩, hf, hS, hdet⟩
        exact ⟨hS, (hY_char S hS).mpr ⟨f, hf, w0, hdet⟩⟩
    have hpw : Set.PairwiseDisjoint
        (↑(SolFin ×ˢ (Finset.univ : Finset (Fin 4 → F))) : Set ((Fin n → Q) × (Fin 4 → F)))
        (fun p => (MaxSet (K := K)).filter (fun S => detE S = qLoc p.1 p.2)) := by
      intro p1 _ p2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      exact hne (hqLoc_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [hbiU, Finset.card_biUnion hpw]
  have hN_dvd : q ^ 4 ∣ N + 160 * q ^ 3 * L := by
    have h160 : 160 * q ^ 3 * L =
        ∑ _p ∈ SolFin ×ˢ (Finset.univ : Finset (Fin 4 → F)), 10 * q ^ 3 := by
      rw [Finset.sum_const, Finset.card_product, Finset.card_univ, ← hL_eq, smul_eq_mul]
      have hcard4 : Fintype.card (Fin 4 → F) = 16 := by
        rw [Fintype.card_fun, Fintype.card_fin]; decide
      rw [hcard4]; ring
    rw [hN_sum, h160, ← Finset.sum_add_distrib]
    exact Finset.dvd_sum (fun p _ => hfiber_dvd p.1 p.2)
  have hL_le : L ≤ 4 ^ n := by
    rw [hL_eq]
    have hQ4 : Fintype.card Q = 4 := by dsimp only [Q, F]; decide
    calc SolFin.card ≤ (Finset.univ : Finset (Fin n → Q)).card := Finset.card_le_univ _
      _ = Fintype.card (Fin n → Q) := Finset.card_univ
      _ = 4 ^ n := by rw [Fintype.card_fun, Fintype.card_fin, hQ4]
  constructor
  · intro hdvd
    have hdiff_zero : ∀ a b : ℕ, a ≤ b → b ≤ 4 ^ n →
        q ^ 4 ∣ N + 160 * q ^ 3 * a → q ^ 4 ∣ N + 160 * q ^ 3 * b → a = b := by
      intro a b hab hb ha_dvd hb_dvd
      have hleN : N + 160 * q ^ 3 * a ≤ N + 160 * q ^ 3 * b :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) N
      have hsub_eq : (N + 160 * q ^ 3 * b) - (N + 160 * q ^ 3 * a) = 160 * q ^ 3 * (b - a) := by
        zify [hab, hleN]; ring
      have hsub_dvd : q ^ 4 ∣ 160 * q ^ 3 * (b - a) := by
        rw [← hsub_eq]; exact Nat.dvd_sub hb_dvd ha_dvd
      have hq3_pos : 0 < q ^ 3 := pow_pos (by omega) 3
      have hq_dvd : q ∣ 160 * (b - a) := by
        have h1 : q ^ 3 * q ∣ q ^ 3 * (160 * (b - a)) := by
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hsub_dvd
        exact (Nat.mul_dvd_mul_iff_left hq3_pos).mp h1
      have hq_fact : q = 32 * 2 ^ (4 * n) := by
        dsimp only [q]
        rw [pow_add, show 2 ^ 5 = 32 by decide, mul_comm]
      have h2_dvd_5 : 2 ^ (4 * n) ∣ 5 * (b - a) := by
        rw [hq_fact] at hq_dvd
        have h1 : 32 * 2 ^ (4 * n) ∣ 32 * (5 * (b - a)) := by
          rwa [show 32 * (5 * (b - a)) = 160 * (b - a) by ring]
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 32)).mp h1
      have hcop : Nat.Coprime (2 ^ (4 * n)) 5 :=
        Nat.Coprime.pow_left (4 * n) (by decide : Nat.Coprime 2 5)
      have h2_dvd : 2 ^ (4 * n) ∣ b - a := hcop.dvd_of_dvd_mul_left h2_dvd_5
      have hlt : b - a < 2 ^ (4 * n) := by
        have h4eq : 4 ^ n = 2 ^ (2 * n) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        have hpow_lt : 2 ^ (2 * n) < 2 ^ (4 * n) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt h2_dvd hlt
      omega
    rcases le_total j L with hjL | hLj
    · exact hdiff_zero j L hjL hL_le hdvd hN_dvd
    · exact (hdiff_zero L j hLj hj hN_dvd hdvd).symm
  · rintro rfl; exact hN_dvd

end PEqualNP.Outside.L_meta_60751

theorem PEqualNP.Outside.L_meta_60751 : (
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
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    ∀ n : ℕ, 1 ≤ n → Module.finrank F E = 4*n+5 → Module.finrank E K = 3 →
      let Q := F × F
      let Pair := {e : Fin n × Fin n // e.1 < e.2}
      let Edge := Pair × Equiv.Perm Q
      let q : ℕ := 2^(4*n+5)
      ∃ (C : Finset E) (unary : Fin n × Q → E) (edge : Edge → E),
        C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
        Function.Injective unary ∧ Function.Injective edge ∧
        (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
        (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
            let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
            let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
            let L := Nat.card {f : Fin n → Q //
              (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
            ∀ j : ℕ, j ≤ 4^n → (q^4 ∣ N+160*q^3*j ↔ j = L)) := PEqualNP.Outside.L_meta_60751.main_proof
