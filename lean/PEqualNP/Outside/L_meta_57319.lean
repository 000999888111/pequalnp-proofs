import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57319

open Module

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

private theorem zmod2_or_ne_zero (x y : ZMod 2) :
    x + y + x * y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  revert x y; decide

private theorem card_subspace_eq {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype E] :
    Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  simpa [ZMod.card] using h

private theorem exists_avoiding_pair :
    ∀ (d : ℕ) (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      [DecidableEq E],
      3 ≤ d → Module.finrank (ZMod 2) E = d →
      ∀ (W : Finset E), (0 : E) ∉ W → W.card ≤ 7 →
        (¬ ∃ U : Submodule (ZMod 2) E, Module.finrank (ZMod 2) U = 3 ∧
          ∀ w : E, w ∈ W ↔ w ≠ 0 ∧ w ∈ U) →
        ∃ (φ₀ φ₁ : E →ₗ[ZMod 2] ZMod 2), ∀ w ∈ W, φ₀ w ≠ 0 ∨ φ₁ w ≠ 0 := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ h; omega
  | succ d ih =>
    intro E _ _ _ _ h3 hdim W h0 hcard hnoU
    have : Finite E := Module.finite_of_finite (ZMod 2)
    let : Fintype E := Fintype.ofFinite E
    by_cases hd : d = 2
    · subst hd
      have hne_all : ∃ v : E, v ≠ 0 ∧ v ∉ W := by
        by_contra hall
        push Not at hall
        apply hnoU
        refine ⟨⊤, ?_, fun w => ?_⟩
        · rw [finrank_top, hdim]
        · constructor
          · intro hw
            exact ⟨fun e => h0 (e ▸ hw), Submodule.mem_top⟩
          · rintro ⟨hw0, _⟩
            exact hall w hw0
      obtain ⟨v, hv0, hvW⟩ := hne_all
      let S : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {v}
      have hSdim : Module.finrank (ZMod 2) S = 1 :=
        finrank_span_singleton hv0
      have hQdim : Module.finrank (ZMod 2) (E ⧸ S) = 2 := by
        have hq := Submodule.finrank_quotient_add_finrank S
        rw [hdim, hSdim] at hq
        omega
      let bQ := Module.finBasisOfFinrankEq (ZMod 2) (E ⧸ S) hQdim
      let q : E →ₗ[ZMod 2] (E ⧸ S) := S.mkQ
      refine ⟨(bQ.coord 0).comp q, (bQ.coord 1).comp q, fun w hw => ?_⟩
      by_contra hboth
      push Not at hboth
      obtain ⟨h0w, h1w⟩ := hboth
      have hqw0 : q w = 0 := by
        apply bQ.ext_elem
        intro i
        fin_cases i
        · simpa [LinearMap.comp_apply, Module.Basis.coord_apply] using h0w
        · simpa [LinearMap.comp_apply, Module.Basis.coord_apply] using h1w
      have hwS : w ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hqw0
      rw [Submodule.mem_span_singleton] at hwS
      obtain ⟨c, rfl⟩ := hwS
      rcases zmod2_cases c with rfl | rfl
      · simp at hw; exact h0 hw
      · simp at hw; exact hvW hw
    · have hge3 : 3 ≤ d := by omega
      have hv_exists : ∃ v : E, v ≠ 0 ∧ v ∉ W ∧ (W.card = 7 → ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ a + b = v) := by
        by_cases h7 : W.card = 7
        · by_contra hno
          push Not at hno
          have hclosed : ∀ a ∈ W, ∀ b ∈ W, a + b = 0 ∨ a + b ∈ W := by
            intro a ha b hb
            by_cases hab : a = b
            · left
              subst hab
              have : (1 + 1 : ZMod 2) • a = 0 := by
                have h2 : (1 + 1 : ZMod 2) = 0 := by decide
                rw [h2, zero_smul]
              simpa [add_smul] using this
            · by_cases hz : a + b = 0
              · left; exact hz
              · right
                by_contra hnotW
                exact (hno (a + b) hz hnotW).2 a ha b hb hab rfl
          let Uset : Set E := {w | w = 0 ∨ w ∈ W}
          let U : Submodule (ZMod 2) E :=
            { carrier := Uset, zero_mem' := Or.inl rfl, add_mem' := by
                intro a b ha hb
                rcases ha with rfl | ha
                · simpa using hb
                · rcases hb with rfl | hb
                  · rw [add_zero]; exact Or.inr ha
                  · exact hclosed a ha b hb
              smul_mem' := by
                intro c x hx
                rcases zmod2_cases c with rfl | rfl
                · simp [Uset]
                · simpa using hx }
          have : Finite U := Module.finite_of_finite (ZMod 2)
          let : Fintype U := Fintype.ofFinite U
          have hUcard : Fintype.card U = 8 := by
            have hfin : (Finset.univ : Finset U).card = (insert (0 : E) W).card := by
              refine Finset.card_bij (fun x _ => (x : E)) ?_ ?_ ?_
              · intro x _
                rcases x.2 with h | h
                · simp [h]
                · exact Finset.mem_insert_of_mem h
              · intro x _ y _ hxy
                exact Subtype.ext hxy
              · intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hyW
                · exact ⟨⟨0, Or.inl rfl⟩, Finset.mem_univ _, rfl⟩
                · exact ⟨⟨y, Or.inr hyW⟩, Finset.mem_univ _, rfl⟩
            rw [← Finset.card_univ, hfin, Finset.card_insert_of_notMem h0, h7]
          have hUdim : Module.finrank (ZMod 2) U = 3 := by
            have hc := card_subspace_eq (E := U)
            rw [hUcard] at hc
            have hpow : 2 ^ 3 = 2 ^ Module.finrank (ZMod 2) U := by simpa using hc
            exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
          apply hnoU
          refine ⟨U, hUdim, fun w => ?_⟩
          constructor
          · intro hw
            exact ⟨fun e => h0 (e ▸ hw), Or.inr hw⟩
          · rintro ⟨hw0, hwU⟩
            rcases hwU with h | h
            · exact absurd h hw0
            · exact h
        · have hcardE : 16 ≤ Fintype.card E := by
            rw [card_subspace_eq, hdim]
            have : 4 ≤ d + 1 := by omega
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) this
          have hsub : (insert (0 : E) W).card < (Finset.univ : Finset E).card := by
            rw [Finset.card_insert_of_notMem h0, Finset.card_univ]
            omega
          obtain ⟨v, _, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
          have hv0 : v ≠ 0 := fun e => hvnot (e ▸ Finset.mem_insert_self 0 W)
          have hvW : v ∉ W := fun h => hvnot (Finset.mem_insert_of_mem h)
          exact ⟨v, hv0, hvW, fun h => absurd h h7⟩
      obtain ⟨v, hv0, hvW, hv7⟩ := hv_exists
      let S : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {v}
      let q : E →ₗ[ZMod 2] (E ⧸ S) := S.mkQ
      have hSdim : Module.finrank (ZMod 2) S = 1 := finrank_span_singleton hv0
      have hQdim : Module.finrank (ZMod 2) (E ⧸ S) = d := by
        have hq := Submodule.finrank_quotient_add_finrank S
        rw [hdim, hSdim] at hq
        omega
      classical
      let W' : Finset (E ⧸ S) := W.image q
      have h0' : (0 : E ⧸ S) ∉ W' := by
        intro hmem
        obtain ⟨w, hwW, hqw⟩ := Finset.mem_image.mp hmem
        have hwS : w ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hqw
        rw [Submodule.mem_span_singleton] at hwS
        obtain ⟨c, rfl⟩ := hwS
        rcases zmod2_cases c with rfl | rfl
        · simp at hwW; exact h0 hwW
        · simp at hwW; exact hvW hwW
      have hcard6 : W'.card ≤ 6 := by
        by_cases h7 : W.card = 7
        · obtain ⟨a, ha, b, hb, hab, habv⟩ := hv7 h7
          have hqab : q a = q b := by
            rw [← sub_eq_zero, ← map_sub]
            have hsub : a - b = v := by
              have h2b : b + b = 0 := by
                have h2 : (1 + 1 : ZMod 2) • b = 0 := by
                  have : (1 + 1 : ZMod 2) = 0 := by decide
                  rw [this, zero_smul]
                simpa [add_smul] using h2
              calc a - b = a - b + (b + b) := by rw [h2b, add_zero]
                _ = a + b := by abel
                _ = v := habv
            rw [hsub]
            exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v))
          have hsub_img : W' ⊆ (W.erase b).image q := by
            intro y hy
            obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp hy
            by_cases hxb : x = b
            · subst hxb
              exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hqab⟩
            · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxb, hxW⟩, rfl⟩
          calc W'.card ≤ ((W.erase b).image q).card := Finset.card_le_card hsub_img
            _ ≤ (W.erase b).card := Finset.card_image_le
            _ = W.card - 1 := Finset.card_erase_of_mem hb
            _ = 6 := by omega
        · calc W'.card ≤ W.card := Finset.card_image_le
            _ ≤ 6 := by omega
      have hnoU' : ¬ ∃ U' : Submodule (ZMod 2) (E ⧸ S), Module.finrank (ZMod 2) U' = 3 ∧
          ∀ w : E ⧸ S, w ∈ W' ↔ w ≠ 0 ∧ w ∈ U' := by
        rintro ⟨U', hU'dim, hU'eq⟩
        have : Finite U' := Module.finite_of_finite (ZMod 2)
        let : Fintype U' := Fintype.ofFinite U'
        have hU'card : Fintype.card U' = 8 := by
          rw [card_subspace_eq, hU'dim]; norm_num
        have hW'card : W'.card + 1 = Fintype.card U' := by
          have hfin : (Finset.univ : Finset U').card = (insert (0 : E ⧸ S) W').card := by
            refine Finset.card_bij (fun x _ => (x : E ⧸ S)) ?_ ?_ ?_
            · intro x _
              by_cases hx0 : (x : E ⧸ S) = 0
              · simp [hx0]
              · exact Finset.mem_insert_of_mem ((hU'eq x).mpr ⟨hx0, x.2⟩)
            · intro x _ y _ hxy
              exact Subtype.ext hxy
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyW'
              · exact ⟨0, Finset.mem_univ _, rfl⟩
              · exact ⟨⟨y, ((hU'eq y).mp hyW').2⟩, Finset.mem_univ _, rfl⟩
          rw [← Finset.card_univ, hfin, Finset.card_insert_of_notMem h0']
        omega
      obtain ⟨ψ₀, ψ₁, hψ⟩ := ih (E ⧸ S) hge3 hQdim W' h0' (by omega) hnoU'
      exact ⟨ψ₀.comp q, ψ₁.comp q, fun w hw => hψ (q w) (Finset.mem_image_of_mem q hw)⟩

private theorem det_one_sum {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (w : K) :
    let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) := fun i j => f i (w * u j)
    let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
      Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))), Matrix.det (sub J)) =
      f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
      f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) +
      f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0)) := by
  intro H sub
  let a0 : Fin 1 × Fin 2 := (0, 0)
  let a1 : Fin 1 × Fin 2 := (0, 1)
  have hflt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) =
      {{a0}, {a1}, {a0, a1}} := by
    decide
  rw [hflt]
  have h1 : ({a0} : Finset (Fin 1 × Fin 2)) ∉ ({{a1}, {a0, a1}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  have h2 : ({a1} : Finset (Fin 1 × Fin 2)) ∉ ({{a0, a1}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  have hd0 : Matrix.det (sub {a0}) = H a0 a0 := by
    let e : ↥({a0} : Finset (Fin 1 × Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨a0, Finset.mem_singleton_self a0⟩
        left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun _ => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [sub, e]
  have hd1 : Matrix.det (sub {a1}) = H a1 a1 := by
    let e : ↥({a1} : Finset (Fin 1 × Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨a1, Finset.mem_singleton_self a1⟩
        left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun _ => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [sub, e]
  have hd01 : Matrix.det (sub {a0, a1}) = H a0 a0 * H a1 a1 + H a0 a1 * H a1 a0 := by
    let e : ↥({a0, a1} : Finset (Fin 1 × Fin 2)) ≃ Fin 2 :=
      { toFun := fun x => if x.1 = a0 then 0 else 1
        invFun := fun i => if i = 0 then ⟨a0, Finset.mem_insert_self _ _⟩
          else ⟨a1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        left_inv := fun x => by
          rcases x with ⟨v, hv⟩
          have hv' : v = a0 ∨ v = a1 := by simpa using hv
          rcases hv' with rfl | rfl <;> simp [a0, a1]
        right_inv := fun i => by fin_cases i <;> simp [a0, a1] }
    rw [← Matrix.det_reindex_self e]
    rw [Matrix.det_fin_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sub, e, Equiv.coe_fn_symm_mk,
      ↓reduceIte, h10]
    have hneg : ∀ t : ZMod 2, -t = t := by intro t; revert t; decide
    rw [sub_eq_add_neg, hneg]
  rw [hd0, hd1, hd01]
  simp only [H, a0, a1]
  ring

private theorem sum_prod_linear_eq_zero {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [Fintype U]
    (hdim : 3 ≤ Module.finrank (ZMod 2) U) (g₁ g₂ : U →ₗ[ZMod 2] ZMod 2) :
    ∑ w : U, g₁ w * g₂ w = 0 := by
  classical
  have : Finite ↥(LinearMap.ker g₁ ⊓ LinearMap.ker g₂) := Module.finite_of_finite (ZMod 2)
  let : Fintype ↥(LinearMap.ker g₁ ⊓ LinearMap.ker g₂) := Fintype.ofFinite _
  have hk1 : Module.finrank (ZMod 2) U - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker g₁) := by
    have h := LinearMap.finrank_range_add_finrank_ker g₁
    have hr : Module.finrank (ZMod 2) (LinearMap.range g₁) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range g₁)
    omega
  have hk2 : Module.finrank (ZMod 2) U - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker g₂) := by
    have h := LinearMap.finrank_range_add_finrank_ker g₂
    have hr : Module.finrank (ZMod 2) (LinearMap.range g₂) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range g₂)
    omega
  have hk0 : 1 ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker g₁ ⊓ LinearMap.ker g₂) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker g₁) (LinearMap.ker g₂)
    have hle : Module.finrank (ZMod 2) ↥(LinearMap.ker g₁ ⊔ LinearMap.ker g₂) ≤ Module.finrank (ZMod 2) U :=
      Submodule.finrank_le _
    omega
  have hcard_K0 : 2 ∣ Fintype.card ↥(LinearMap.ker g₁ ⊓ LinearMap.ker g₂) := by
    rw [card_subspace_eq]
    exact dvd_pow_self 2 (by omega)
  have hcnt : ∑ w : U, g₁ w * g₂ w =
      ((Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases zmod2_cases (g₁ w) with h1 | h1 <;> rcases zmod2_cases (g₂ w) with h2 | h2 <;> simp [h1, h2]
  rw [hcnt]
  by_cases hempty : (Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).Nonempty
  · obtain ⟨w0, hw0⟩ := hempty
    obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hw0).2
    have hbij : (Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).card =
        Fintype.card ↥(LinearMap.ker g₁ ⊓ LinearMap.ker g₂) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun x _ => w0 + (x : U)) ?_ ?_ ?_
      · intro x _
        have hx1 : g₁ x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).1
        have hx2 : g₂ x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).2
        simp [map_add, hg1, hg2, hx1, hx2]
      · intro x _ y _ hxy
        exact Subtype.ext (add_left_cancel hxy)
      · intro y hy
        obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        have hker : y - w0 ∈ LinearMap.ker g₁ ⊓ LinearMap.ker g₂ := by
          refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · rw [LinearMap.mem_ker, map_sub, hy1, hg1, sub_self]
          · rw [LinearMap.mem_ker, map_sub, hy2, hg2, sub_self]
        refine ⟨⟨y - w0, hker⟩, Finset.mem_univ _, ?_⟩
        exact add_sub_cancel w0 y
    rw [hbij]
    obtain ⟨m, hm⟩ := hcard_K0
    rw [hm, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simp

private theorem sum_linear_eq_zero {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [Fintype U]
    (hdim : 3 ≤ Module.finrank (ZMod 2) U) (g : U →ₗ[ZMod 2] ZMod 2) :
    ∑ w : U, g w = 0 := by
  have h : ∑ w : U, g w = ∑ w : U, g w * g w :=
    Finset.sum_congr rfl fun w _ => (zmod2_mul_self (g w)).symm
  rw [h]
  exact sum_prod_linear_eq_zero hdim g g

private theorem exists_mul_rep {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (φ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ a : K, ∀ w : K, φ w = bit (a * w) := by
  let Φ : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun a =>
        { toFun := fun w => bit (a * w)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun a b => by ext w; simp [add_mul, map_add]
      map_smul' := fun c a => by ext w; simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    apply hbit
    ext y
    have h1 := LinearMap.congr_fun ha (a⁻¹ * y)
    simpa [Φ, ← mul_assoc, mul_inv_cancel₀ ha0] using h1
  have hsurj : Function.Surjective Φ := by
    have hdim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := K)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨a, ha⟩ := hsurj φ
  exact ⟨a, fun w => (LinearMap.congr_fun ha w).symm⟩

private theorem exists_sq_root {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (y : K) : ∃ x : K, x * x = y := by
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have hchar : ∀ a : K, a + a = 0 := by
    intro a
    have h2 : (1 + 1 : ZMod 2) • a = 0 := by
      have : (1 + 1 : ZMod 2) = 0 := by decide
      rw [this, zero_smul]
    simpa [add_smul] using h2
  have hinj : Function.Injective (fun x : K => x * x) := by
    intro a b hab
    dsimp only at hab
    have hsq : (a - b) * (a - b) = 0 := by
      have hsub : a - b = a + b := by
        calc a - b = a - b + (b + b) := by rw [hchar b, add_zero]
          _ = a + b := by abel
      rw [hsub]
      calc (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by ring
        _ = a * a + 0 + b * b := by rw [hchar (a * b)]
        _ = a * a + b * b := by rw [add_zero]
        _ = b * b + b * b := by rw [hab]
        _ = 0 := hchar (b * b)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
  exact Finite.surjective_of_injective hinj y

private theorem prescribe_avoiding {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (φ₀ φ₁ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ w : K,
        f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
        f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) +
        f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0)) =
        φ₀ w + φ₁ w + φ₀ w * φ₁ w := by
  obtain ⟨a, ha⟩ := exists_mul_rep bit hbit φ₀
  obtain ⟨b, hb⟩ := exists_mul_rep bit hbit φ₁
  by_cases ha0 : a = 0
  · refine ⟨fun i => if i = (0, 0) then 1 else 0, fun i => if i = (0, 0) then φ₁ else 0, fun w => ?_⟩
    have hφ0 : φ₀ w = 0 := by rw [ha w, ha0, zero_mul, map_zero]
    have hne01 : ((0 : Fin 1), (1 : Fin 2)) ≠ (0, 0) := by decide
    simp [hφ0, hne01]
  · obtain ⟨x, hx⟩ := exists_sq_root (b * a⁻¹)
    let f₀ : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => bit (a * y)
        map_add' := fun y z => by rw [mul_add, map_add]
        map_smul' := fun c y => by rw [mul_smul_comm, map_smul]; rfl }
    let f₁ : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => bit (a * (x + 1) * y)
        map_add' := fun y z => by rw [mul_add, map_add]
        map_smul' := fun c y => by rw [mul_smul_comm, map_smul]; rfl }
    refine ⟨fun i => if i = (0, 0) then 1 else x, fun i => if i = (0, 0) then f₀ else f₁, fun w => ?_⟩
    have hax2 : a * (x * x) = b := by
      rw [hx]
      calc a * (b * a⁻¹) = b * (a * a⁻¹) := by ring
        _ = b * 1 := by rw [mul_inv_cancel₀ ha0]
        _ = b := mul_one b
    let t : ZMod 2 := bit (a * x * w)
    have hl1 : f₀ (w * 1) = φ₀ w := by simp [f₀, ha w]
    have hl3 : f₀ (w * x) = t := by simp [f₀, t]; congr 1; ring
    have hl4 : f₁ (w * 1) = t + φ₀ w := by
      simp only [f₁, mul_one, LinearMap.coe_mk, AddHom.coe_mk]
      have : a * (x + 1) * w = a * x * w + a * w := by ring
      rw [this, map_add, ha w]
    have hl2 : f₁ (w * x) = φ₁ w + t := by
      simp only [f₁, LinearMap.coe_mk, AddHom.coe_mk]
      have : a * (x + 1) * (w * x) = b * w + a * x * w := by
        calc a * (x + 1) * (w * x) = (a * (x * x)) * w + a * x * w := by ring
          _ = b * w + a * x * w := by rw [hax2]
      rw [this, map_add, hb w]
    have hne01 : ((0 : Fin 1), (1 : Fin 2)) ≠ (0, 0) := by decide
    simp only [hne01, ↓reduceIte]
    rw [hl1, hl2, hl3, hl4]
    have ht2 : t * t = t := zmod2_mul_self t
    have h2t : t + t = 0 := zmod2_add_self t
    have h2ft : φ₀ w * t + φ₀ w * t = 0 := zmod2_add_self (φ₀ w * t)
    calc φ₀ w + (φ₁ w + t) + φ₀ w * (φ₁ w + t) + t * (t + φ₀ w)
        = φ₀ w + φ₁ w + φ₀ w * φ₁ w + (t + t * t) + (φ₀ w * t + φ₀ w * t) := by ring
      _ = φ₀ w + φ₁ w + φ₀ w * φ₁ w + (t + t) + 0 := by rw [ht2, h2ft]
      _ = φ₀ w + φ₁ w + φ₀ w * φ₁ w := by rw [h2t, add_zero, add_zero]

private theorem main_proof : (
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
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  3 ≤ k → k % 2 = 1 → ∀ Z : Finset K, (0 : K) ∉ Z → Z.card ≤ 7 →
    (¬ serves 1 Z ↔ ∃ U : Submodule F K, Module.finrank F U = 3 ∧
      ∀ z : K, z ∈ Z ↔ z ≠ 0 ∧ z⁻¹ ∈ U)
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves hk3 hodd Z h0Z hZcard
  have hchar := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Z h0Z
  have hserves_iff : serves 1 Z ↔
      ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ Z,
          f (0, 0) (z⁻¹ * u (0, 0)) + f (0, 1) (z⁻¹ * u (0, 1)) +
          f (0, 0) (z⁻¹ * u (0, 0)) * f (0, 1) (z⁻¹ * u (0, 1)) +
          f (0, 0) (z⁻¹ * u (0, 1)) * f (0, 1) (z⁻¹ * u (0, 0)) ≠ 0 := by
    dsimp only [serves]
    rw [hchar]
    constructor
    · rintro ⟨u, f, hf⟩
      refine ⟨u, f, fun z hz => ?_⟩
      obtain ⟨U, hUne, hdet⟩ := hf z hz
      have hU0 : U = ({0} : Finset (Fin 1)) := by
        ext i
        fin_cases i
        obtain ⟨j, hj⟩ := hUne
        fin_cases j
        exact ⟨fun _ => Finset.mem_singleton_self 0, fun _ => hj⟩
      rw [hU0] at hdet
      rwa [← det_one_sum u f z⁻¹]
    · rintro ⟨u, f, hf⟩
      refine ⟨u, f, fun z hz => ⟨{0}, Finset.singleton_nonempty 0, ?_⟩⟩
      rw [det_one_sum u f z⁻¹]
      exact hf z hz
  rw [hserves_iff]
  constructor
  · intro hnot
    by_contra hnoU
    classical
    let W : Finset K := Z.image Inv.inv
    have h0W : (0 : K) ∉ W := by
      intro hm
      obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp hm
      have hz0 : z = 0 := inv_eq_zero.mp hzi
      exact h0Z (hz0 ▸ hz)
    have hWcard : W.card ≤ 7 := Finset.card_image_le.trans hZcard
    have hdimK : Module.finrank (ZMod 2) K = k := by
      rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]
    have hnoUW : ¬ ∃ U : Submodule (ZMod 2) K, Module.finrank (ZMod 2) U = 3 ∧
        ∀ w : K, w ∈ W ↔ w ≠ 0 ∧ w ∈ U := by
      rintro ⟨U, hUdim, hUeq⟩
      apply hnoU
      refine ⟨U, hUdim, fun z => ?_⟩
      constructor
      · intro hz
        have hz0 : z ≠ 0 := fun e => h0Z (e ▸ hz)
        exact ⟨hz0, ((hUeq z⁻¹).mp (Finset.mem_image_of_mem _ hz)).2⟩
      · rintro ⟨hz0, hzU⟩
        have hzW : z⁻¹ ∈ W := (hUeq z⁻¹).mpr ⟨inv_ne_zero hz0, hzU⟩
        obtain ⟨y, hyZ, hyi⟩ := Finset.mem_image.mp hzW
        have hyz : y = z := inv_injective hyi
        exact hyz ▸ hyZ
    obtain ⟨φ₀, φ₁, hφ⟩ := exists_avoiding_pair k K hk3 hdimK W h0W hWcard hnoUW
    obtain ⟨u, f, huf⟩ := prescribe_avoiding bit hbit φ₀ φ₁
    apply hnot
    refine ⟨u, f, fun z hz => ?_⟩
    rw [huf z⁻¹, zmod2_or_ne_zero]
    exact hφ z⁻¹ (Finset.mem_image_of_mem _ hz)
  · rintro ⟨U, hUdim, hUeq⟩ ⟨u, f, huf⟩
    have : Finite U := Module.finite_of_finite (ZMod 2)
    let : Fintype U := Fintype.ofFinite U
    let g₁ : U →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => f (0, 0) ((w : K) * u (0, 0))
        map_add' := fun x y => by simp [add_mul, map_add]
        map_smul' := fun c x => by simp [map_smul] }
    let g₂ : U →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => f (0, 1) ((w : K) * u (0, 1))
        map_add' := fun x y => by simp [add_mul, map_add]
        map_smul' := fun c x => by simp [map_smul] }
    let g₃ : U →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => f (0, 0) ((w : K) * u (0, 1))
        map_add' := fun x y => by simp [add_mul, map_add]
        map_smul' := fun c x => by simp [map_smul] }
    let g₄ : U →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => f (0, 1) ((w : K) * u (0, 0))
        map_add' := fun x y => by simp [add_mul, map_add]
        map_smul' := fun c x => by simp [map_smul] }
    let Q : U → ZMod 2 := fun w => g₁ w + g₂ w + g₁ w * g₂ w + g₃ w * g₄ w
    have hUdim3 : Module.finrank (ZMod 2) U = 3 := hUdim
    have hUdim' : 3 ≤ Module.finrank (ZMod 2) U := by omega
    have hsum0 : ∑ w : U, Q w = 0 := by
      simp only [Q, Finset.sum_add_distrib]
      rw [sum_linear_eq_zero hUdim' g₁, sum_linear_eq_zero hUdim' g₂,
        sum_prod_linear_eq_zero hUdim' g₁ g₂, sum_prod_linear_eq_zero hUdim' g₃ g₄]
      simp
    have hQ0 : Q 0 = 0 := by simp [Q, g₁, g₂, g₃, g₄]
    have hQne : ∀ w : U, w ≠ 0 → Q w = 1 := by
      intro w hw0
      have hwK0 : (w : K) ≠ 0 := fun e => hw0 (Subtype.ext e)
      have hzmem : (w : K)⁻¹ ∈ Z := (hUeq (w : K)⁻¹).mpr ⟨inv_ne_zero hwK0, by simp⟩
      have hne := huf (w : K)⁻¹ hzmem
      rw [inv_inv] at hne
      rcases zmod2_cases (Q w) with h | h
      · exact absurd h hne
      · exact h
    have hsum1 : ∑ w : U, Q w = 1 := by
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : U)), hQ0, zero_add]
      have hconst : ∑ w ∈ Finset.univ.erase (0 : U), Q w =
          ∑ _w ∈ Finset.univ.erase (0 : U), (1 : ZMod 2) :=
        Finset.sum_congr rfl fun w hw => hQne w (Finset.ne_of_mem_erase hw)
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_subspace_eq, hUdim3]
      decide
    rw [hsum0] at hsum1
    exact zero_ne_one hsum1

end PEqualNP.Outside.L_meta_57319

theorem PEqualNP.Outside.L_meta_57319 : (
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
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  3 ≤ k → k % 2 = 1 → ∀ Z : Finset K, (0 : K) ∉ Z → Z.card ≤ 7 →
    (¬ serves 1 Z ↔ ∃ U : Submodule F K, Module.finrank F U = 3 ∧
      ∀ z : K, z ∈ Z ↔ z ≠ 0 ∧ z⁻¹ ∈ U)
) :=
  PEqualNP.Outside.L_meta_57319.main_proof
