import PEqualNP.Defs


namespace PEqualNP.Outside.L_gct_317

open scoped BigOperators

abbrev CenterMat := Fin 4 → Fin 5 → ℂ

/-- Curried matrices whose row sums and column sums are zero. -/
def Center : Submodule ℂ CenterMat := by
  refine { carrier := {X | (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0)}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · rintro X Y ⟨hXr, hXc⟩ ⟨hYr, hYc⟩
    exact ⟨fun i => by simp [Finset.sum_add_distrib, hXr i, hYr i],
      fun j => by simp [Finset.sum_add_distrib, hXc j, hYc j]⟩
  · simp
  · rintro t X ⟨hr, hc⟩
    exact ⟨fun i => by simp [← Finset.mul_sum, hr i],
      fun j => by simp [← Finset.mul_sum, hc j]⟩

theorem mem_center (X : CenterMat) : X ∈ Center ↔
    (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0) := Iff.rfl

private def corner : Center →ₗ[ℂ] (Fin 3 → Fin 4 → ℂ) where
  toFun X := fun i j => X.val i.castSucc j.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem corner_injective : Function.Injective corner := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  apply Subtype.ext
  have h0 (i : Fin 3) (j : Fin 4) : X.val i.castSucc j.castSucc = 0 :=
    congrFun (congrFun hX i) j
  have hr (i : Fin 3) (j : Fin 5) : X.val i.castSucc j = 0 := by
    refine Fin.lastCases ?_ (h0 i) j
    have h := ((mem_center _).mp X.property).1 i.castSucc
    rw [Fin.sum_univ_castSucc] at h
    simpa only [h0, Finset.sum_const_zero, zero_add, add_zero] using h
  funext i j
  refine Fin.lastCases ?_ (fun i => hr i j) i
  have h := ((mem_center _).mp X.property).2 j
  rw [Fin.sum_univ_castSucc] at h
  change X.val (Fin.last 3) j = 0
  simpa only [hr, Finset.sum_const_zero, zero_add, add_zero] using h

theorem finrank_center_le : Module.finrank ℂ Center ≤ 12 := by
  have h := LinearMap.finrank_le_finrank_of_injective corner_injective
  rw [Module.finrank_pi_fintype, Module.finrank_pi] at h
  simpa using h

/-- The complex bilinear entrywise pairing, with no conjugation. -/
noncomputable def gram : Center →ₗ[ℂ] Center →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => ∑ i, ∑ j, X.val i j * Y.val i j
      map_add' := by
        intro Y Z
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t Y
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t X
    apply LinearMap.ext
    intro Y
    change (∑ i, ∑ j, (t • X).val i j * Y.val i j) =
      t * ∑ i, ∑ j, X.val i j * Y.val i j
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gram_apply (X Y : Center) : gram X Y = ∑ i, ∑ j, X.val i j * Y.val i j := rfl

theorem gram_symm (X Y : Center) : gram X Y = gram Y X := by
  simp only [gram_apply, mul_comm]

private theorem sum_delta {n : ℕ} (a : Fin n) (u : Fin n → ℂ) (c : ℂ)
    (hu : ∑ i, u i = 0) : (∑ i, u i * ((if i = a then 1 else 0) - c)) = u a := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, zero_mul, sub_zero,
    mul_ite, mul_one, mul_zero]
  simp

theorem gram_injective : Function.Injective gram := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  obtain ⟨hr, hc⟩ := (mem_center _).mp X.property
  apply Subtype.ext
  funext a b
  let d (i : Fin 4) : ℂ := (if i = a then 1 else 0) - 1 / 4
  let e (j : Fin 5) : ℂ := (if j = b then 1 else 0) - 1 / 5
  have hd : ∑ i, d i = 0 := by simp [d, Finset.sum_sub_distrib]
  have he : ∑ j, e j = 0 := by simp [e, Finset.sum_sub_distrib]
  let Y : Center := ⟨fun i j => d i * e j, (mem_center _).mpr
    ⟨fun i => by simp [← Finset.mul_sum, he], fun j => by simp [← Finset.sum_mul, hd]⟩⟩
  have h := DFunLike.congr_fun hX Y
  change (∑ i, ∑ j, X.val i j * (d i * e j)) = 0 at h
  have hrow (i : Fin 4) : (∑ j, X.val i j * (d i * e j)) = X.val i b * d i := by
    calc
      _ = ∑ j, (X.val i j * e j) * d i := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← Finset.sum_mul, sum_delta b (X.val i) (1 / 5) (hr i)]
  simp only [hrow] at h
  change (∑ i, X.val i b * ((if i = a then 1 else 0) - 1 / 4)) = 0 at h
  rwa [sum_delta a (fun i => X.val i b) (1 / 4) (hc b)] at h

end PEqualNP.Outside.L_gct_317


namespace PEqualNP.Outside.L_gct_317.Moments

open scoped BigOperators

abbrev Vec := Fin 5 → ℂ
abbrev Mat := Fin 4 → Fin 5 → ℂ

def dot (u v : Vec) : ℂ := ∑ j : Fin 5, u j * v j

noncomputable def e0 : ℂ := ∑ _f : Fin 4 ↪ Fin 5, (1 : ℂ)

noncomputable def e1 (X : Mat) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, (X 0 (f 0) + X 1 (f 1) + X 2 (f 2) + X 3 (f 3))

noncomputable def e2 (X : Mat) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5,
    (X 0 (f 0) * X 1 (f 1) + X 0 (f 0) * X 2 (f 2) + X 0 (f 0) * X 3 (f 3) +
     X 1 (f 1) * X 2 (f 2) + X 1 (f 1) * X 3 (f 3) + X 2 (f 2) * X 3 (f 3))

noncomputable def e3 (X : Mat) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5,
    (X 0 (f 0) * X 1 (f 1) * X 2 (f 2) + X 0 (f 0) * X 1 (f 1) * X 3 (f 3) +
     X 0 (f 0) * X 2 (f 2) * X 3 (f 3) + X 1 (f 1) * X 2 (f 2) * X 3 (f 3))

noncomputable def e4 (X : Mat) : ℂ :=
  ∑ f : Fin 4 ↪ Fin 5, X 0 (f 0) * X 1 (f 1) * X 2 (f 2) * X 3 (f 3)

lemma poly_expand (X : Mat) (t : ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + (t • X) i (f i))) =
      e0 + t * e1 X + t ^ 2 * e2 X + t ^ 3 * e3 X + t ^ 4 * e4 X := by
  have hterm : ∀ f : Fin 4 ↪ Fin 5,
      (∏ i : Fin 4, (1 + (t • X) i (f i))) =
        (1 : ℂ) +
        t * (X 0 (f 0) + X 1 (f 1) + X 2 (f 2) + X 3 (f 3)) +
        t ^ 2 * (X 0 (f 0) * X 1 (f 1) + X 0 (f 0) * X 2 (f 2) + X 0 (f 0) * X 3 (f 3) +
          X 1 (f 1) * X 2 (f 2) + X 1 (f 1) * X 3 (f 3) + X 2 (f 2) * X 3 (f 3)) +
        t ^ 3 * (X 0 (f 0) * X 1 (f 1) * X 2 (f 2) + X 0 (f 0) * X 1 (f 1) * X 3 (f 3) +
          X 0 (f 0) * X 2 (f 2) * X 3 (f 3) + X 1 (f 1) * X 2 (f 2) * X 3 (f 3)) +
        t ^ 4 * (X 0 (f 0) * X 1 (f 1) * X 2 (f 2) * X 3 (f 3)) := by
    intro f
    rw [Fin.prod_univ_four]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma coeffs_zero_of_const (X : Mat)
    (h : ∀ t : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + (t • X) i (f i))) = 120) :
    e2 X = 0 ∧ e3 X = 0 ∧ e4 X = 0 := by
  have h0 := h 0; rw [poly_expand] at h0
  have h1 := h 1; rw [poly_expand] at h1
  have hm1 := h (-1); rw [poly_expand] at hm1
  have h2 := h 2; rw [poly_expand] at h2
  have hm2 := h (-2); rw [poly_expand] at hm2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (16 * h1 + 16 * hm1 - h2 - hm2 - 30 * h0) / 24
  · linear_combination (h2 - hm2 - 2 * h1 + 2 * hm1) / 12
  · linear_combination (h2 + hm2 - 4 * h1 - 4 * hm1 + 6 * h0) / 24

def validTuple (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
  t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

instance : DecidablePred validTuple := fun t => by
  unfold validTuple; infer_instance

lemma sum_emb_eq_nested (g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, g (f 0) (f 1) (f 2) (f 3)) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
        ∑ j2 ∈ (Finset.univ.erase j0).erase j1,
          ∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, g j0 j1 j2 j3 := by
  have h1 : (∑ f : Fin 4 ↪ Fin 5, g (f 0) (f 1) (f 2) (f 3)) =
      ∑ t ∈ Finset.univ.filter validTuple, g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    refine Finset.sum_nbij (fun f => (f 0, f 1, f 2, f 3)) ?_ ?_ ?_ ?_
    · intro f _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, validTuple]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := f.injective h <;> omega
    · intro f1 _ f2 _ h
      have h0 : f1 0 = f2 0 := congrArg Prod.fst h
      have h1' : f1 1 = f2 1 := congrArg (fun p => p.2.1) h
      have h2' : f1 2 = f2 2 := congrArg (fun p => p.2.2.1) h
      have h3' : f1 3 = f2 3 := congrArg (fun p => p.2.2.2) h
      exact DFunLike.ext f1 f2 fun i => by fin_cases i <;> assumption
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, validTuple] at ht
      rcases t with ⟨j0, j1, j2, j3⟩
      rcases ht with ⟨h01, h02, h03, h12, h13, h23⟩
      refine ⟨⟨![j0, j1, j2, j3], ?_⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
    · intro f _
      rfl
  rw [h1]
  rw [Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j0 _ => ?_
  have hf1 : ∀ x : Fin 5, (∑ j2 : Fin 5, ∑ j3 : Fin 5,
      if validTuple (j0, x, j2, j3) then g j0 x j2 j3 else 0) =
      if x ∈ Finset.univ.erase j0 then
        ∑ j2 ∈ (Finset.univ.erase j0).erase x,
          ∑ j3 ∈ ((Finset.univ.erase j0).erase x).erase j2, g j0 x j2 j3
      else 0 := by
    intro j1
    by_cases h01 : j0 = j1
    · subst h01
      simp [validTuple]
    · have hm1 : j1 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨Ne.symm h01, Finset.mem_univ _⟩
      rw [ite_eq_left hm1]
      trans ∑ j2 : Fin 5, if j2 ∈ (Finset.univ.erase j0).erase j1 then
        ∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, g j0 j1 j2 j3 else 0
      · refine Finset.sum_congr rfl fun j2 _ => ?_
        by_cases h2 : j2 ∈ (Finset.univ.erase j0).erase j1
        · rw [ite_eq_left h2]
          have h02 : j0 ≠ j2 := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2))
          have h12 : j1 ≠ j2 := Ne.symm (Finset.ne_of_mem_erase h2)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j3
          simp [validTuple, h01, h02, h12]; exact ⟨fun ⟨a, b, c⟩ => ⟨Ne.symm c, Ne.symm b, Ne.symm a⟩, fun ⟨c, b, a⟩ => ⟨Ne.symm a, Ne.symm b, Ne.symm c⟩⟩
        · rw [ite_eq_right h2]
          have h2' : j0 = j2 ∨ j1 = j2 := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at h2
            by_cases h12 : j2 = j1
            · exact Or.inr h12.symm
            · exact Or.inl (h2 h12).symm
          apply Finset.sum_eq_zero
          intro j3 _
          rcases h2' with rfl | rfl <;> simp [validTuple]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j2; simp
  simp_rw [hf1]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j1; simp

lemma sum_emb_01 (a b : Vec) (_ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, a (f 0) * b (f 1)) = -6 * dot a b := by
  rw [sum_emb_eq_nested (fun j0 j1 _ _ => a j0 * b j1)]
  have hinner : ∀ (j0 : Fin 5) (j1 : Fin 5), j1 ∈ Finset.univ.erase j0 →
      (∑ j2 ∈ (Finset.univ.erase j0).erase j1,
        ∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1) = 6 * (a j0 * b j1) := by
    intro j0 j1 hj1
    have hcard1 : ((Finset.univ : Finset (Fin 5)).erase j0).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have hcard2 : (((Finset.univ : Finset (Fin 5)).erase j0).erase j1).card = 3 := by
      rw [Finset.card_erase_of_mem hj1, hcard1]
    have hstep : ∀ j2 ∈ ((Finset.univ : Finset (Fin 5)).erase j0).erase j1,
        (∑ j3 ∈ (((Finset.univ : Finset (Fin 5)).erase j0).erase j1).erase j2, a j0 * b j1) =
          2 * (a j0 * b j1) := by
      intro j2 hj2
      rw [Finset.sum_const, Finset.card_erase_of_mem hj2, hcard2]
      norm_num
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, hcard2]
    ring
  have h1 : (∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
      ∑ j2 ∈ (Finset.univ.erase j0).erase j1,
        ∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0, 6 * (a j0 * b j1) :=
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 hj1 => hinner j0 j1 hj1
  rw [h1]
  have h2 : ∀ j0 : Fin 5, (∑ j1 ∈ Finset.univ.erase j0, 6 * (a j0 * b j1)) = -6 * (a j0 * b j0) := by
    intro j0
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j0), hb]
    ring
  simp_rw [h2, ← Finset.mul_sum]
  rfl

lemma sum_emb_pair_eq (i1 i2 : Fin 4) (hi : i1 ≠ i2) (a b : Vec)
    (ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, a (f i1) * b (f i2)) = -6 * dot a b := by
  have hswap : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i1 ∧ σ 1 = i2 := by
    have he : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i1 := ⟨Equiv.swap 0 i1, by simp⟩
    rcases he with ⟨σ1, hσ1⟩
    have hne : σ1.symm i2 ≠ 0 := by
      intro h
      have := congrArg σ1 h
      rw [Equiv.apply_symm_apply, hσ1] at this
      exact hi this.symm
    refine ⟨σ1 * Equiv.swap 1 (σ1.symm i2), ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm, hσ1]
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  rcases hswap with ⟨σ, hσ0, hσ1⟩
  have hbij : (∑ f : Fin 4 ↪ Fin 5, a (f i1) * b (f i2)) =
      ∑ f : Fin 4 ↪ Fin 5, a (f 0) * b (f 1) := by
    refine Finset.sum_nbij (fun f => σ.toEmbedding.trans f) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ h
      exact DFunLike.ext f1 f2 fun x => by
        have := DFunLike.congr_fun h (σ.symm x)
        simpa using this
    · intro f _
      refine ⟨σ.symm.toEmbedding.trans f, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      exact DFunLike.ext _ _ fun x => by simp
    · intro f _
      simp [hσ0, hσ1]
  rw [hbij]
  exact sum_emb_01 a b ha hb

lemma e2_eq (X : Mat) (hr : ∀ i, ∑ j, X i j = 0) (hc : ∀ j, ∑ i, X i j = 0) :
    e2 X = 3 * (dot (X 0) (X 0) + dot (X 1) (X 1) + dot (X 2) (X 2) + dot (X 3) (X 3)) := by
  unfold e2
  simp_rw [Finset.sum_add_distrib]
  rw [sum_emb_pair_eq 0 1 (by decide) (X 0) (X 1) (hr 0) (hr 1),
      sum_emb_pair_eq 0 2 (by decide) (X 0) (X 2) (hr 0) (hr 2),
      sum_emb_pair_eq 0 3 (by decide) (X 0) (X 3) (hr 0) (hr 3),
      sum_emb_pair_eq 1 2 (by decide) (X 1) (X 2) (hr 1) (hr 2),
      sum_emb_pair_eq 1 3 (by decide) (X 1) (X 3) (hr 1) (hr 3),
      sum_emb_pair_eq 2 3 (by decide) (X 2) (X 3) (hr 2) (hr 3)]
  have hsq : ∑ j : Fin 5, (X 0 j + X 1 j + X 2 j + X 3 j) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj := hc j
    rw [Fin.sum_univ_four] at hj
    rw [hj]; ring
  unfold dot
  have hcomb : ∑ j : Fin 5,
      ((X 0 j + X 1 j + X 2 j + X 3 j) ^ 2 -
       (X 0 j * X 0 j + X 1 j * X 1 j + X 2 j * X 2 j + X 3 j * X 3 j) -
       2 * (X 0 j * X 1 j + X 0 j * X 2 j + X 0 j * X 3 j +
            X 1 j * X 2 j + X 1 j * X 3 j + X 2 j * X 3 j)) = 0 := by
    apply Finset.sum_eq_zero; intro j _; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hcomb
  linear_combination 3 * hcomb - 3 * hsq

lemma sum_emb_012 (a b c : Vec) (ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0) (hc : ∑ j, c j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, a (f 0) * b (f 1) * c (f 2)) = 4 * ∑ j, a j * b j * c j := by
  rw [sum_emb_eq_nested (fun j0 j1 j2 _ => a j0 * b j1 * c j2)]
  have hstep3 : ∀ (j0 : Fin 5) (j1 : Fin 5) (j2 : Fin 5),
      j1 ∈ Finset.univ.erase j0 → j2 ∈ (Finset.univ.erase j0).erase j1 →
      (∑ _j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1 * c j2) =
        2 * (a j0 * b j1 * c j2) := by
    intro j0 j1 j2 hj1 hj2
    have hcard1 : ((Finset.univ : Finset (Fin 5)).erase j0).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have hcard2 : (((Finset.univ : Finset (Fin 5)).erase j0).erase j1).card = 3 := by
      rw [Finset.card_erase_of_mem hj1, hcard1]
    rw [Finset.sum_const, Finset.card_erase_of_mem hj2, hcard2]
    norm_num
  have h1 : (∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
      ∑ j2 ∈ (Finset.univ.erase j0).erase j1,
        ∑ _j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1 * c j2) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
        ∑ j2 ∈ (Finset.univ.erase j0).erase j1, 2 * (a j0 * b j1 * c j2) :=
    Finset.sum_congr rfl fun j0 _ =>
      Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun j2 hj2 => hstep3 j0 j1 j2 hj1 hj2
  rw [h1]
  have h2 : ∀ (j0 : Fin 5) (j1 : Fin 5), j1 ∈ Finset.univ.erase j0 →
      (∑ j2 ∈ (Finset.univ.erase j0).erase j1, 2 * (a j0 * b j1 * c j2)) =
        2 * (a j0 * b j1 * (- c j0 - c j1)) := by
    intro j0 j1 hj1
    have : ∀ j2, 2 * (a j0 * b j1 * c j2) = (2 * a j0 * b j1) * c j2 := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    rw [Finset.sum_erase_eq_sub hj1, Finset.sum_erase_eq_sub (Finset.mem_univ j0), hc]
    ring
  have h3 : (∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
      ∑ j2 ∈ (Finset.univ.erase j0).erase j1, 2 * (a j0 * b j1 * c j2)) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0, 2 * (a j0 * b j1 * (- c j0 - c j1)) :=
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 hj1 => h2 j0 j1 hj1
  rw [h3]
  have h4 : ∀ j0 : Fin 5,
      (∑ j1 ∈ Finset.univ.erase j0, 2 * (a j0 * b j1 * (- c j0 - c j1))) =
        4 * (a j0 * b j0 * c j0) - 2 * a j0 * (∑ j1, b j1 * c j1) := by
    intro j0
    have hsplit : ∀ j1, 2 * (a j0 * b j1 * (- c j0 - c j1)) =
        (-2 * a j0 * c j0) * b j1 - (2 * a j0) * (b j1 * c j1) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j0), Finset.sum_erase_eq_sub (Finset.mem_univ j0), hb]
    ring
  simp_rw [h4, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [ha]; ring

lemma sum_emb_triple_eq (i1 i2 i3 : Fin 4) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (a b c : Vec) (ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0) (hc : ∑ j, c j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, a (f i1) * b (f i2) * c (f i3)) = 4 * ∑ j, a j * b j * c j := by
  have hperm : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i1 ∧ σ 1 = i2 ∧ σ 2 = i3 := by
    have hi4 : ∃ i4 : Fin 4, i4 ≠ i1 ∧ i4 ≠ i2 ∧ i4 ≠ i3 := by
      fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> simp_all <;> decide
    rcases hi4 with ⟨i4, h41, h42, h43⟩
    have hinj : Function.Injective ![i1, i2, i3, i4] := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [Ne.symm]
    refine ⟨Equiv.ofBijective ![i1, i2, i3, i4] (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl⟩
  rcases hperm with ⟨σ, hσ0, hσ1, hσ2⟩
  have hbij : (∑ f : Fin 4 ↪ Fin 5, a (f i1) * b (f i2) * c (f i3)) =
      ∑ f : Fin 4 ↪ Fin 5, a (f 0) * b (f 1) * c (f 2) := by
    refine Finset.sum_nbij (fun f => σ.toEmbedding.trans f) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ h
      exact DFunLike.ext f1 f2 fun x => by
        have := DFunLike.congr_fun h (σ.symm x)
        simpa using this
    · intro f _
      refine ⟨σ.symm.toEmbedding.trans f, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      exact DFunLike.ext _ _ fun x => by simp
    · intro f _
      simp [hσ0, hσ1, hσ2]
  rw [hbij]
  exact sum_emb_012 a b c ha hb hc

lemma e3_eq (X : Mat) (hr : ∀ i, ∑ j, X i j = 0) :
    e3 X = 4 * ∑ j, (X 0 j * X 1 j * X 2 j + X 0 j * X 1 j * X 3 j +
      X 0 j * X 2 j * X 3 j + X 1 j * X 2 j * X 3 j) := by
  unfold e3
  simp_rw [Finset.sum_add_distrib]
  rw [sum_emb_triple_eq 0 1 2 (by decide) (by decide) (by decide) (X 0) (X 1) (X 2) (hr 0) (hr 1) (hr 2),
      sum_emb_triple_eq 0 1 3 (by decide) (by decide) (by decide) (X 0) (X 1) (X 3) (hr 0) (hr 1) (hr 3),
      sum_emb_triple_eq 0 2 3 (by decide) (by decide) (by decide) (X 0) (X 2) (X 3) (hr 0) (hr 2) (hr 3),
      sum_emb_triple_eq 1 2 3 (by decide) (by decide) (by decide) (X 1) (X 2) (X 3) (hr 1) (hr 2) (hr 3)]
  ring

lemma e4_eq (a b c d : Vec)
    (ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0) (hc : ∑ j, c j = 0) (hd : ∑ j, d j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, a (f 0) * b (f 1) * c (f 2) * d (f 3)) =
      dot a b * dot c d + dot a c * dot b d + dot a d * dot b c -
        6 * ∑ j, a j * b j * c j * d j := by
  rw [sum_emb_eq_nested (fun j0 j1 j2 j3 => a j0 * b j1 * c j2 * d j3)]
  have h3 : ∀ (j0 j1 j2 : Fin 5), j1 ∈ Finset.univ.erase j0 →
      j2 ∈ (Finset.univ.erase j0).erase j1 →
      (∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1 * c j2 * d j3) =
        a j0 * b j1 * c j2 * (- d j0 - d j1 - d j2) := by
    intro j0 j1 j2 hj1 hj2
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hj2, Finset.sum_erase_eq_sub hj1,
        Finset.sum_erase_eq_sub (Finset.mem_univ j0), hd]
    ring
  have hs3 : (∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
      ∑ j2 ∈ (Finset.univ.erase j0).erase j1,
        ∑ j3 ∈ ((Finset.univ.erase j0).erase j1).erase j2, a j0 * b j1 * c j2 * d j3) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
        ∑ j2 ∈ (Finset.univ.erase j0).erase j1, a j0 * b j1 * c j2 * (- d j0 - d j1 - d j2) :=
    Finset.sum_congr rfl fun j0 _ =>
      Finset.sum_congr rfl fun j1 hj1 =>
        Finset.sum_congr rfl fun j2 hj2 => h3 j0 j1 j2 hj1 hj2
  rw [hs3]
  have h2 : ∀ (j0 j1 : Fin 5), j1 ∈ Finset.univ.erase j0 →
      (∑ j2 ∈ (Finset.univ.erase j0).erase j1, a j0 * b j1 * c j2 * (- d j0 - d j1 - d j2)) =
        a j0 * b j1 * ((d j0 + d j1) * (c j0 + c j1) - dot c d + c j0 * d j0 + c j1 * d j1) := by
    intro j0 j1 hj1
    have hsp : ∀ j2, a j0 * b j1 * c j2 * (- d j0 - d j1 - d j2) =
        (a j0 * b j1 * (- d j0 - d j1)) * c j2 - (a j0 * b j1) * (c j2 * d j2) := fun _ => by ring
    simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_erase_eq_sub hj1, Finset.sum_erase_eq_sub (Finset.mem_univ j0), hc,
        Finset.sum_erase_eq_sub hj1, Finset.sum_erase_eq_sub (Finset.mem_univ j0)]
    unfold dot; ring
  have hs2 : (∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
      ∑ j2 ∈ (Finset.univ.erase j0).erase j1, a j0 * b j1 * c j2 * (- d j0 - d j1 - d j2)) =
      ∑ j0 : Fin 5, ∑ j1 ∈ Finset.univ.erase j0,
        a j0 * b j1 * ((d j0 + d j1) * (c j0 + c j1) - dot c d + c j0 * d j0 + c j1 * d j1) :=
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 hj1 => h2 j0 j1 hj1
  rw [hs2]
  have h1 : ∀ j0 : Fin 5,
      (∑ j1 ∈ Finset.univ.erase j0,
        a j0 * b j1 * ((d j0 + d j1) * (c j0 + c j1) - dot c d + c j0 * d j0 + c j1 * d j1)) =
        a j0 * (dot b c * d j0 + dot b d * c j0 + b j0 * dot c d +
          2 * (∑ j1, b j1 * c j1 * d j1) - 6 * b j0 * c j0 * d j0) := by
    intro j0
    have hsp : ∀ j1, a j0 * b j1 * ((d j0 + d j1) * (c j0 + c j1) - dot c d + c j0 * d j0 + c j1 * d j1) =
        (a j0 * (2 * c j0 * d j0 - dot c d)) * b j1 +
        (a j0 * d j0) * (b j1 * c j1) +
        (a j0 * c j0) * (b j1 * d j1) +
        (2 * a j0) * (b j1 * c j1 * d j1) := fun _ => by ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j0), hb,
        Finset.sum_erase_eq_sub (Finset.mem_univ j0),
        Finset.sum_erase_eq_sub (Finset.mem_univ j0),
        Finset.sum_erase_eq_sub (Finset.mem_univ j0)]
    unfold dot; ring
  simp_rw [h1]
  have h0sp : ∀ j0, a j0 * (dot b c * d j0 + dot b d * c j0 + b j0 * dot c d +
      2 * (∑ j1, b j1 * c j1 * d j1) - 6 * b j0 * c j0 * d j0) =
      dot b c * (a j0 * d j0) + dot b d * (a j0 * c j0) + dot c d * (a j0 * b j0) +
      (2 * ∑ j1, b j1 * c j1 * d j1) * a j0 - 6 * (a j0 * b j0 * c j0 * d j0) := fun _ => by ring
  simp_rw [h0sp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ha]
  unfold dot; ring

/-- The posted level hypothesis, on curried matrices. -/
def Level (L : Submodule ℂ Mat) : Prop :=
  ∀ X ∈ L, (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0) ∧
    (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1 + X i (f i))) = 120

theorem diagonal {L : Submodule ℂ Mat} (valid : Level L) {X : Mat} (hx : X ∈ L) :
    (∑ i, ∑ j, (X i j)^2) = 0 ∧ (∑ i, ∑ j, (X i j)^3) = 0 := by
  obtain ⟨hr, hc, _⟩ := valid X hx
  obtain ⟨hq, hk, _⟩ := coeffs_zero_of_const X (fun t => (valid _ (L.smul_mem t hx)).2.2)
  rw [e2_eq X hr hc] at hq
  rw [e3_eq X hr] at hk
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  constructor
  · simp only [dot, ← pow_two] at hq
    linear_combination hq / 3
  · have point (j : Fin 5) :
        (X 0 j)^3 + (X 1 j)^3 + (X 2 j)^3 + (X 3 j)^3 =
        3 * (X 0 j * X 1 j * X 2 j + X 0 j * X 1 j * X 3 j +
          X 0 j * X 2 j * X 3 j + X 1 j * X 2 j * X 3 j) := by
      have h := hc j
      rw [Fin.sum_univ_four] at h
      linear_combination ((X 0 j)^2 + (X 1 j)^2 + (X 2 j)^2 + (X 3 j)^2 -
        (X 0 j * X 1 j + X 0 j * X 2 j + X 0 j * X 3 j +
          X 1 j * X 2 j + X 1 j * X 3 j + X 2 j * X 3 j)) * h
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [point, ← Finset.mul_sum]
    linear_combination 3 * hk / 4

theorem isotropic {L : Submodule ℂ Mat} (valid : Level L) {X Y : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) : (∑ i, ∑ j, X i j * Y i j) = 0 := by
  have id : (∑ i, ∑ j, ((X + Y) i j)^2) =
      (∑ i, ∑ j, (X i j)^2) + (∑ i, ∑ j, (Y i j)^2) +
        2 * (∑ i, ∑ j, X i j * Y i j) := by
    simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [(diagonal valid (L.add_mem hx hy)).1, (diagonal valid hx).1, (diagonal valid hy).1] at id
  linear_combination -id / 2

theorem cubic {L : Submodule ℂ Mat} (valid : Level L) {X Y Z : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) (hz : Z ∈ L) : (∑ i, ∑ j, X i j * Y i j * Z i j) = 0 := by
  let c (W : Mat) : ℂ := ∑ i, ∑ j, (W i j)^3
  have zero {W : Mat} (hw : W ∈ L) : c W = 0 := (diagonal valid hw).2
  have id : c (X + Y + Z) - c (X + Y) - c (X + Z) - c (Y + Z) + c X + c Y + c Z =
      6 * (∑ i, ∑ j, X i j * Y i j * Z i j) := by
    simp only [c, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [zero (L.add_mem (L.add_mem hx hy) hz), zero (L.add_mem hx hy), zero (L.add_mem hx hz),
    zero (L.add_mem hy hz), zero hx, zero hy, zero hz] at id
  linear_combination -id / 6

/-- If the first row of `X` is zero, the linear term of `e4 (X + t • Y)`
is obtained by taking row zero from `Y` and the other rows from `X`. -/
theorem quarticSlope {L : Submodule ℂ Mat} (valid : Level L) {X Y : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) (h0 : ∀ j, X 0 j = 0) :
    (∑ f : Fin 4 ↪ Fin 5, Y 0 (f 0) * X 1 (f 1) * X 2 (f 2) * X 3 (f 3)) = 0 := by
  let F (t : ℂ) := e4 (X + t • Y)
  have hz (t : ℂ) : F t = 0 :=
    (coeffs_zero_of_const _ (fun s => (valid _ (L.smul_mem s (L.add_mem hx (L.smul_mem t hy)))).2.2)).2.2
  have id : 8 * F 1 - 8 * F (-1) - F 2 + F (-2) =
      12 * (∑ f : Fin 4 ↪ Fin 5, Y 0 (f 0) * X 1 (f 1) * X 2 (f 2) * X 3 (f 3)) := by
    simp only [F, e4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, zero_add,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hz 1, hz (-1), hz 2, hz (-2)] at id
  linear_combination -id / 12

theorem quarticSlopeCentered {L : Submodule ℂ Mat} (valid : Level L) {X Y : Mat}
    (hx : X ∈ L) (hy : Y ∈ L) (h0 : ∀ j, X 0 j = 0) :
    dot (Y 0) (X 1) * dot (X 2) (X 3) + dot (Y 0) (X 2) * dot (X 1) (X 3) +
      dot (Y 0) (X 3) * dot (X 1) (X 2) = 6 * ∑ j, Y 0 j * X 1 j * X 2 j * X 3 j := by
  have h := quarticSlope valid hx hy h0
  rw [e4_eq _ _ _ _ ((valid Y hy).1 0) ((valid X hx).1 1) ((valid X hx).1 2) ((valid X hx).1 3)] at h
  exact sub_eq_zero.mp h

end PEqualNP.Outside.L_gct_317.Moments

namespace PEqualNP.Outside.L_gct_317

open Module

namespace Rank317

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Restrict the second argument to a subspace. -/
def restrictRight (B : E →ₗ[K] E →ₗ[K] K) (U : Submodule K E) :
    E →ₗ[K] U →ₗ[K] K := U.subtype.dualMap.comp B

/-- The left orthogonal complement; for a symmetric form this is the usual complement. -/
def perp (B : E →ₗ[K] E →ₗ[K] K) (U : Submodule K E) : Submodule K E :=
  LinearMap.ker (restrictRight B U)

theorem mem_perp {B : E →ₗ[K] E →ₗ[K] K} {U : Submodule K E} {x : E} :
    x ∈ perp B U ↔ ∀ y ∈ U, B x y = 0 := by
  rw [perp, LinearMap.mem_ker, LinearMap.ext_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h y => h y y.property⟩

/-- The Gram map of the restricted form, in basis-free form. -/
def gram (B : E →ₗ[K] E →ₗ[K] K) (U : Submodule K E) :
    U →ₗ[K] U →ₗ[K] K := (restrictRight B U).comp U.subtype

theorem gram_apply (B : E →ₗ[K] E →ₗ[K] K) (U : Submodule K E) (x y : U) :
    gram B U x y = B x y := rfl

variable [FiniteDimensional K E]

private theorem perpDimension {B : E →ₗ[K] E →ₗ[K] K}
    (hB : Function.Injective B) (U : Submodule K E) :
    finrank K U + finrank K (perp B U) = finrank K E := by
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := E)).symm).mp hB
  have hr : Function.Surjective (restrictRight B U) :=
    (LinearMap.dualMap_surjective_of_injective U.injective_subtype).comp hs
  have h := LinearMap.finrank_range_add_finrank_ker (restrictRight B U)
  rw [LinearMap.range_eq_top.mpr hr, finrank_top] at h
  exact (Subspace.dual_finrank_eq (K := K) (V := U)) ▸ h

private theorem dimensionBound
    {B : E →ₗ[K] E →ₗ[K] K} (hB : Function.Injective B)
    {L H : Submodule K E} (hL : L ≤ perp B L) (hLH : L ≤ perp B H) :
    finrank K L + finrank K L + finrank K H ≤
      finrank K E + finrank K (L ⊓ H : Submodule K E) := by
  have h : L ≤ perp B (L ⊔ H) := by
    intro x hx
    apply mem_perp.mpr
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, mem_perp.mp (hL hx) a ha, mem_perp.mp (hLH hx) b hb, add_zero]
  have hdim := Submodule.finrank_mono h
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L H
  have htop := perpDimension hB (L ⊔ H)
  omega

private theorem radicalDimensionBound
    (B : E →ₗ[K] E →ₗ[K] K) (H : Submodule K E) :
    finrank K (H ⊓ perp B H : Submodule K E) ≤
      finrank K H - finrank K (LinearMap.range (gram B H)) := by
  have hle : H ⊓ perp B H ≤ (LinearMap.ker (gram B H)).map H.subtype := by
    intro x hx
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have h₂ := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ := LinearMap.finrank_range_add_finrank_ker (gram B H)
  omega

/-- A restricted Gram rank of at least three rules out an isotropic five-plane. -/
theorem finrank_le_four
    {B : E →ₗ[K] E →ₗ[K] K} (hB : Function.Injective B)
    {L H : Submodule K E} (hE : finrank K E ≤ 12) (hH : finrank K H = 5)
    (hL : L ≤ perp B L) (hLH : L ≤ perp B H)
    (hrank : 3 ≤ finrank K (LinearMap.range (gram B H))) : finrank K L ≤ 4 := by
  have h₁ := dimensionBound hB hL hLH
  have hi := Submodule.finrank_mono
    (show L ⊓ H ≤ H ⊓ perp B H from le_inf inf_le_right (inf_le_left.trans hLH))
  have h₂ := radicalDimensionBound B H
  omega

/-- At Gram rank at least two, an isotropic five-plane must contain the radical. -/
theorem radical_le
    {B : E →ₗ[K] E →ₗ[K] K} (hB : Function.Injective B)
    {L H : Submodule K E} (hE : finrank K E ≤ 12) (hH : finrank K H = 5)
    (hL : L ≤ perp B L) (hLH : L ≤ perp B H)
    (hrank : 2 ≤ finrank K (LinearMap.range (gram B H))) (h5 : 5 ≤ finrank K L) :
    H ⊓ perp B H ≤ L := by
  have h₁ := dimensionBound hB hL hLH
  have hinf : L ⊓ H ≤ H ⊓ perp B H :=
    le_inf inf_le_right (inf_le_left.trans hLH)
  have h₂ := radicalDimensionBound B H
  have heq := Submodule.eq_of_le_of_finrank_le hinf (by omega)
  rw [← heq]
  exact inf_le_left

end Rank317
open Module

namespace Rank317

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A selected family whose Gram rows are independent gives a lower bound on the full rank. -/
theorem finrank_gram_ge [FiniteDimensional K E]
    {B : E →ₗ[K] E →ₗ[K] K} {H : Submodule K E} {n : ℕ}
    (f : Fin n → E) (hf : ∀ i, f i ∈ H)
    (h : ∀ c : Fin n → K, (∀ j, ∑ i, c i * B (f i) (f j) = 0) → c = 0) :
    n ≤ finrank K (LinearMap.range (gram B H)) := by
  let v (i : Fin n) : H := ⟨f i, hf i⟩
  let g := gram B H
  let w (i : Fin n) : LinearMap.range g := ⟨g (v i), ⟨v i, rfl⟩⟩
  have hw : LinearIndependent K w := by
    apply Fintype.linearIndependent_iffₛ.mpr
    intro c d hcd i
    have hsum (j : Fin n) : ∑ k, (c - d) k * B (f k) (f j) = 0 := by
      have heval := congrArg (fun a : LinearMap.range g => a.val (v j)) hcd
      have heq : (∑ k, c k * B (f k) (f j)) = ∑ k, d k * B (f k) (f j) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, w, g, gram_apply, v, smul_eq_mul] using heval
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp (congrFun (h (c - d) hsum) i)
  simpa using hw.fintype_card_le_finrank

end Rank317

end PEqualNP.Outside.L_gct_317


namespace PEqualNP.Outside.L_gct_317.Fourier

abbrev Vec := Fin 5 → ℂ
abbrev Mat := Fin 4 → Fin 5 → ℂ

noncomputable def dot (x y : Vec) : ℂ := ∑ j, x j * y j
noncomputable def gram (X Y : Mat) : ℂ := ∑ i, ∑ j, X i j * Y i j
noncomputable def a (ω : ℂ) : Fin 4 → ℂ := ![0, 1, ω, ω ^ 2]
noncomputable def b (ω : ℂ) : Fin 4 → ℂ := ![0, 1, ω ^ 2, ω]
noncomputable def c : Fin 4 → ℂ := ![-3 / 2, 1 / 2, 1 / 2, 1 / 2]
noncomputable def mode (ζ : ℂ) (k : ℕ) : Vec := fun j => ζ ^ (k * j.val)

lemma omega_cube {ω : ℂ} (hw : ω^2+ω+1=0) : ω^3 = 1 := by
  linear_combination (ω - 1) * hw

lemma phase_reduce {ζ : ℂ} (h5 : ζ ^ 5 = 1) (k : ℕ) (j : Fin 5) :
    mode ζ k j = mode ζ (k % 5) j := by
  unfold mode
  calc
    ζ ^ (k * j.val) = ζ ^ ((k % 5 + 5 * (k / 5)) * j.val) := by rw [Nat.mod_add_div]
    _ = ζ ^ (5 * ((k / 5) * j.val) + (k % 5) * j.val) := by congr 1; ring
    _ = ζ ^ ((k % 5) * j.val) := by rw [pow_add, pow_mul ζ 5, h5, one_pow, one_mul]

lemma mode_mul {ζ : ℂ} (h5 : ζ ^ 5 = 1) (k l : ℕ) (j : Fin 5) :
    mode ζ k j * mode ζ l j = mode ζ ((k + l) % 5) j := by
  rw [← phase_reduce h5 (k+l) j]
  simp only [mode, ← pow_add, Nat.add_mul]

lemma mode_zero (ζ : ℂ) (j : Fin 5) : mode ζ 0 j = 1 := by simp [mode]

abbrev Fifth (ζ : ℂ) : Prop := ζ ^ 5 = 1 ∧ ζ ≠ 1

lemma Fifth.pow_eq_one {ζ : ℂ} (h : Fifth ζ) : ζ ^ 5 = 1 := h.1

lemma Fifth.pow_ne_one {ζ : ℂ} (h : Fifth ζ) (k : ℕ) (hm : k % 5 ≠ 0) :
    ζ ^ k ≠ 1 := by
  intro he
  have hm' : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  have hx : ζ ^ (k % 5) = 1 := by
    have hr := phase_reduce h.1 k (1 : Fin 5)
    simpa [mode] using hr.symm.trans (by simpa [mode] using he)
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((k % 5) * l) % 5 = 1 := by
    rcases hm' with hh | hh | hh | hh
    · exact ⟨1, by norm_num [hh]⟩
    · exact ⟨3, by norm_num [hh]⟩
    · exact ⟨2, by norm_num [hh]⟩
    · exact ⟨4, by norm_num [hh]⟩
  have hxl := phase_reduce h.1 ((k % 5) * l) (1 : Fin 5)
  have hpower : ζ ^ ((k % 5) * l) = ζ := by simpa [mode, hl] using hxl
  exact h.2 (hpower.symm.trans (by rw [pow_mul, hx, one_pow]))

lemma modeSum_mul {ζ : ℂ} (h : Fifth ζ) (k : ℕ) :
    (ζ ^ k - 1) * (∑ j : Fin 5, mode ζ k j) = 0 := by
  have hp : (ζ ^ k) ^ 5 = 1 := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul, h.pow_eq_one, one_pow]
  rw [Fin.sum_univ_five]
  simp only [mode, pow_mul]
  change (ζ ^ k - 1) * ((ζ ^ k) ^ 0 + (ζ ^ k) ^ 1 + (ζ ^ k) ^ 2 +
    (ζ ^ k) ^ 3 + (ζ ^ k) ^ 4) = 0
  linear_combination hp

lemma mode_sum {ζ : ℂ} (hz : Fifth ζ) (k : ℕ) :
    (∑ j : Fin 5, mode ζ k j) = if k % 5 = 0 then (5 : ℂ) else 0 := by
  by_cases hm : k % 5 = 0
  · simp_rw [phase_reduce hz.pow_eq_one k, hm, mode_zero]
    norm_num
  · rw [ite_eq_right hm]
    exact (mul_eq_zero.mp (modeSum_mul hz k)).resolve_left (sub_ne_zero.mpr (hz.pow_ne_one k hm))

lemma dot_mode {ζ : ℂ} (hz : Fifth ζ) (k l : ℕ) :
    dot (mode ζ k) (mode ζ l) = if (k + l) % 5 = 0 then (5 : ℂ) else 0 := by
  simp only [dot, mode_mul hz.pow_eq_one, mode_sum hz, Nat.mod_mod]

lemma dot_add_left (x y z : Vec) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (x y z : Vec) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul_left (t : ℂ) (x y : Vec) : dot (t • x) y = t * dot x y := by
  simp [dot, smul_eq_mul, mul_assoc, Finset.mul_sum]
lemma dot_smul_right (t : ℂ) (x y : Vec) : dot x (t • y) = t * dot x y := by
  simp [dot, smul_eq_mul, mul_left_comm, Finset.mul_sum]
lemma dot_zero_left (x : Vec) : dot 0 x = 0 := by simp [dot]
lemma dot_zero_right (x : Vec) : dot x 0 = 0 := by simp [dot]

noncomputable def trinityLift (ω : ℂ) (x y t : Vec) : Mat := fun i j =>
    a ω i * x j + b ω i * y j + c i * t j

lemma row_gram {ω : ℂ} (hw : ω^2+ω+1=0) (A B C X Y Z : ℂ) :
    (∑ i : Fin 4, (a ω i * A + b ω i * B + c i * C) * (a ω i * X + b ω i * Y + c i * Z)) =
      3 * (A*Y + B*X + C*Z) := by
  have h3 := omega_cube hw
  have h4 : ω^4 = ω := by rw [show (4:ℕ) = 3+1 by decide, pow_succ, h3, one_mul]
  calc
    _ = (1+ω^2+ω^4)*(A*X+B*Y) + (1+2*ω^3)*(A*Y+B*X) +
        (ω^2+ω+1)/2*(A*Z+B*Z+C*X+C*Y) + 3*C*Z := by
      simp [a, b, c, Fin.sum_univ_four]
      ring
    _ = _ := by
      rw [h3, h4, hw]
      linear_combination (A*X+B*Y) * hw

lemma gram_lift {ω : ℂ} (hw : ω^2+ω+1=0) (x y t x' y' t' : Vec) :
    gram (trinityLift ω x y t) (trinityLift ω x' y' t') = 3 * (dot x y' + dot y x' + dot t t') := by
  unfold gram trinityLift
  rw [Finset.sum_comm]
  simp_rw [row_gram hw]
  rw [← Finset.mul_sum]
  simp only [dot, Finset.sum_add_distrib]

lemma lift_rows {ω : ℂ}
    (x y t : Vec) (hx : ∑ j, x j = 0) (hy : ∑ j, y j = 0) (ht : ∑ j, t j = 0) :
    ∀ i, (∑ j, trinityLift ω x y t i j) = 0 := by
  intro i
  simp [trinityLift, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, ht]

lemma lift_cols {ω : ℂ} (hw : ω^2+ω+1=0) (x y t : Vec) :
    ∀ j, (∑ i, trinityLift ω x y t i j) = 0 := by
  intro j
  have ha : ∑ i, a ω i = 0 := by
    simp [a, Fin.sum_univ_four]
    linear_combination hw
  have hb : ∑ i, b ω i = 0 := by
    simp [b, Fin.sum_univ_four]
    linear_combination hw
  have hc : ∑ i, c i = 0 := by norm_num [c, Fin.sum_univ_four]
  simp [trinityLift, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb, hc]

lemma mode_center {ζ : ℂ} (hz : Fifth ζ) (k : ℕ) (h : k % 5 ≠ 0) :
    (∑ j, mode ζ k j) = 0 := by simp [mode_sum hz, h]

noncomputable def leftModes (ζ s r : ℂ) : Vec := s • mode ζ 1 + r • mode ζ 4
noncomputable def rightModes (ζ p q : ℂ) : Vec := p • mode ζ 2 + q • mode ζ 3
noncomputable def pencil (ω ζ s r p q : ℂ) : Mat :=
  trinityLift ω (leftModes ζ s r) (rightModes ζ p q) 0
noncomputable def mixedModes (ζ s r p q : ℂ) : Vec :=
  (r*p) • mode ζ 1 + (r*q) • mode ζ 2 + (s*p) • mode ζ 3 + (s*q) • mode ζ 4
noncomputable def squareDir (ω ζ s r p q : ℂ) : Mat :=
  trinityLift ω (p^2 • mode ζ 4 + q^2 • mode ζ 1) (s^2 • mode ζ 2 + r^2 • mode ζ 3)
    (mixedModes ζ s r p q)

lemma left_square {ζ : ℂ} (hz : Fifth ζ) (s r : ℂ) (j : Fin 5) :
    (leftModes ζ s r j)^2 = s^2 * mode ζ 2 j + r^2 * mode ζ 3 j + 2*s*r := by
  change (s * mode ζ 1 j + r * mode ζ 4 j)^2 = _
  calc
    _ = s^2*(mode ζ 1 j*mode ζ 1 j) + r^2*(mode ζ 4 j*mode ζ 4 j) +
        2*s*r*(mode ζ 1 j*mode ζ 4 j) := by ring
    _ = _ := by norm_num [mode_mul hz.pow_eq_one, mode_zero]

lemma right_square {ζ : ℂ} (hz : Fifth ζ) (p q : ℂ) (j : Fin 5) :
    (rightModes ζ p q j)^2 = p^2 * mode ζ 4 j + q^2 * mode ζ 1 j + 2*p*q := by
  change (p * mode ζ 2 j + q * mode ζ 3 j)^2 = _
  calc
    _ = p^2*(mode ζ 2 j*mode ζ 2 j) + q^2*(mode ζ 3 j*mode ζ 3 j) +
        2*p*q*(mode ζ 2 j*mode ζ 3 j) := by ring
    _ = _ := by norm_num [mode_mul hz.pow_eq_one, mode_zero]

lemma mixed_mul {ζ : ℂ} (hz : Fifth ζ) (s r p q : ℂ) (j : Fin 5) :
    leftModes ζ s r j * rightModes ζ p q j = mixedModes ζ s r p q j := by
  change (s*mode ζ 1 j+r*mode ζ 4 j)*(p*mode ζ 2 j+q*mode ζ 3 j) = _
  calc
    _ = r*p*(mode ζ 4 j*mode ζ 2 j) + r*q*(mode ζ 4 j*mode ζ 3 j) +
        s*p*(mode ζ 1 j*mode ζ 2 j) + s*q*(mode ζ 1 j*mode ζ 3 j) := by ring
    _ = _ := by norm_num [mode_mul hz.pow_eq_one, mixedModes, Pi.smul_apply, smul_eq_mul]

lemma point_square {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    (s r p q : ℂ) (i : Fin 4) (j : Fin 5) :
    (pencil ω ζ s r p q i j)^2 = squareDir ω ζ s r p q i j +
      (b ω i * (2*s*r) + a ω i * (2*p*q)) + (3/2 : ℂ) * mixedModes ζ s r p q j := by
  have h3 := omega_cube hw
  have h4 : ω^4 = ω := by rw [show (4:ℕ) = 3+1 by decide, pow_succ, h3, one_mul]
  have ha : (a ω i)^2 = b ω i := by fin_cases i <;> norm_num [a, b, ← pow_mul, h4]
  have hb : (b ω i)^2 = a ω i := by fin_cases i <;> norm_num [a, b, ← pow_mul, h4]
  have hab : 2 * (a ω i * b ω i) = c i + 3/2 := by
    fin_cases i <;> norm_num [a, b, c, ← pow_succ', ← pow_succ, h3]
  let X := leftModes ζ s r j
  let Y := rightModes ζ p q j
  calc
    _ = (a ω i)^2 * X^2 + (b ω i)^2 * Y^2 + (2 * (a ω i * b ω i)) * (X*Y) := by
      simp [pencil, trinityLift, X, Y]
      ring
    _ = _ := by
      rw [ha, hb, hab]
      dsimp only [X, Y]
      rw [left_square hz, right_square hz, mixed_mul hz]
      simp only [squareDir, trinityLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

lemma sum_squareDir {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    (s r p q : ℂ) (Y : Mat) (hr : ∀ i, ∑ j, Y i j = 0) (hc : ∀ j, ∑ i, Y i j = 0) :
    gram (squareDir ω ζ s r p q) Y = ∑ i, ∑ j, (pencil ω ζ s r p q i j)^2 * Y i j := by
  rw [gram]
  simp_rw [point_square hw hz, add_mul, Finset.sum_add_distrib]
  have hrow : (∑ i : Fin 4, ∑ j : Fin 5, (b ω i*(2*s*r)+a ω i*(2*p*q))*Y i j)=0 := by
    simp only [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have hcol : (∑ i : Fin 4, ∑ j : Fin 5, (3/2 : ℂ)*mixedModes ζ s r p q j*Y i j)=0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
  simp only [add_mul, Finset.sum_add_distrib] at hrow
  rw [hrow, hcol, add_zero, add_zero]

end PEqualNP.Outside.L_gct_317.Fourier

namespace PEqualNP.Outside.L_gct_317.Fourier

abbrev Coeff := Fin 4 → ℂ
noncomputable def poly (ζ : ℂ) (x : Coeff) : Vec :=
  x 0 • mode ζ 1 + x 1 • mode ζ 2 + x 2 • mode ζ 3 + x 3 • mode ζ 4

lemma poly_sum {ζ : ℂ} (hz : Fifth ζ) (x : Coeff) : ∑ j, poly ζ x j = 0 := by
  simp only [poly, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, mode_sum hz]
  norm_num

lemma dot_poly {ζ : ℂ} (hz : Fifth ζ) (x y : Coeff) :
    dot (poly ζ x) (poly ζ y) = 5 * (x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0) := by
  simp only [poly, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_mode hz]
  norm_num
  ring

noncomputable def modes (ω ζ : ℂ) (x y t : Coeff) : Mat :=
  trinityLift ω (poly ζ x) (poly ζ y) (poly ζ t)

lemma modes_center {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ) (x y t : Coeff) :
    modes ω ζ x y t ∈ PEqualNP.Outside.L_gct_317.Center :=
  ⟨lift_rows _ _ _ (poly_sum hz _) (poly_sum hz _) (poly_sum hz _), lift_cols hw _ _ _⟩

lemma modes_eq_zero {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ) (x y t : Coeff)
    (h : modes ω ζ x y t = 0) : x = 0 ∧ y = 0 ∧ t = 0 := by
  have test (X Y T : Coeff) :
      dot (poly ζ x) (poly ζ Y) + dot (poly ζ y) (poly ζ X) + dot (poly ζ t) (poly ζ T) = 0 := by
    have htest : gram (modes ω ζ x y t) (modes ω ζ X Y T) = 0 := by
      rw [h]
      simp [gram]
    rw [modes, modes, gram_lift hw] at htest
    exact (mul_eq_zero.mp htest).resolve_left (by norm_num)
  have hp0 : poly ζ 0 = 0 := by funext j; simp [poly]
  have detect (v : Coeff) (hv : ∀ X : Coeff, dot (poly ζ v) (poly ζ X) = 0) : v = 0 := by
    funext i
    fin_cases i
    · simpa [dot_poly hz] using hv ![0, 0, 0, 1]
    · simpa [dot_poly hz] using hv ![0, 0, 1, 0]
    · simpa [dot_poly hz] using hv ![0, 1, 0, 0]
    · simpa [dot_poly hz] using hv ![1, 0, 0, 0]
  exact ⟨detect x (fun Y => by simpa [hp0, dot_zero_right] using test 0 Y 0),
    detect y (fun X => by simpa [hp0, dot_zero_right] using test X 0 0),
    detect t (fun T => by simpa [hp0, dot_zero_right] using test 0 0 T)⟩

noncomputable def graph (ω ζ u v w z s r : ℂ) : Mat :=
  modes ω ζ ![s, 0, 0, r] ![0, u*s+w*r, v*s+z*r, 0] 0

lemma graph_eq (ω ζ u v w z s r : ℂ) :
    graph ω ζ u v w z s r = pencil ω ζ s r (u*s+w*r) (v*s+z*r) := by
  funext i j
  simp [graph, modes, poly, pencil, trinityLift, leftModes, rightModes]

lemma graph_linear (ω ζ u v w z s r : ℂ) :
    graph ω ζ u v w z s r = s • graph ω ζ u v w z 1 0 + r • graph ω ζ u v w z 0 1 := by
  funext i j
  simp [graph, modes, poly, trinityLift]
  ring

noncomputable def dir (ω ζ u v w z A B C : ℂ) : Mat :=
  modes ω ζ ![A*v^2+B*(2*v*z)+C*z^2, 0, 0, A*u^2+B*(2*u*w)+C*w^2]
    ![0, A, C, 0] ![B*u+C*w, B*v+C*z, A*u+B*w, A*v+B*z]

lemma dir_eq (ω ζ u v w z s r : ℂ) :
    dir ω ζ u v w z (s^2) (s*r) (r^2) =
    squareDir ω ζ s r (u*s+w*r) (v*s+z*r) := by
  funext i j
  simp [dir, modes, poly, squareDir, mixedModes, trinityLift]
  ring

lemma dir_linear (ω ζ u v w z A B C : ℂ) :
    dir ω ζ u v w z A B C =
      A • dir ω ζ u v w z 1 0 0 + B • dir ω ζ u v w z 0 1 0 + C • dir ω ζ u v w z 0 0 1 := by
  funext i j
  simp [dir, modes, poly, trinityLift]
  ring

lemma smul_dir (ω ζ u v w z t A B C : ℂ) :
    t • dir ω ζ u v w z A B C = dir ω ζ u v w z (t*A) (t*B) (t*C) := by
  funext i j
  simp [dir, modes, poly, trinityLift]
  ring

lemma graph_dir_gram {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    (u v w z s r A B C : ℂ) :
    gram (graph ω ζ u v w z s r) (dir ω ζ u v w z A B C) = 0 := by
  simp only [graph, dir, modes, gram_lift hw, dot_poly hz]
  simp

lemma dir_gram {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    (u v w z A B C X Y Z : ℂ) :
    gram (dir ω ζ u v w z A B C) (dir ω ζ u v w z X Y Z) =
      15*((u*z+v*w)*(A*Z+C*X+2*B*Y) + 2*u*v*(A*Y+B*X) + 2*w*z*(B*Z+C*Y)) := by
  simp only [dir, modes, gram_lift hw, dot_poly hz]
  simp
  ring

lemma span_coeff_inj {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ) {u v w z : ℂ}
    (hd : u*z-v*w ≠ 0) (s r A B C : ℂ)
    (h : graph ω ζ u v w z s r + dir ω ζ u v w z A B C = 0) :
    s = 0 ∧ r = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 := by
  let X : Coeff := ![s+A*v^2+B*(2*v*z)+C*z^2, 0, 0, r+A*u^2+B*(2*u*w)+C*w^2]
  let Y : Coeff := ![0, u*s+w*r+A, v*s+z*r+C, 0]
  let T : Coeff := ![B*u+C*w, B*v+C*z, A*u+B*w, A*v+B*z]
  have hsum : modes ω ζ X Y T = graph ω ζ u v w z s r + dir ω ζ u v w z A B C := by
    funext i j
    simp [X, Y, T, modes, poly, trinityLift, graph, dir]
    ring
  have h0 := modes_eq_zero hw hz X Y T (hsum.trans h)
  have hT0 := congrFun h0.2.2 (0 : Fin 4)
  have hT1 := congrFun h0.2.2 (1 : Fin 4)
  change B*u+C*w = 0 at hT0
  change B*v+C*z = 0 at hT1
  have hB : B = 0 := (mul_eq_zero.mp (show B * (u*z-v*w) = 0 by
    linear_combination z*hT0-w*hT1)).resolve_right hd
  have hC : C = 0 := (mul_eq_zero.mp (show C * (u*z-v*w) = 0 by
    linear_combination u*hT1-v*hT0)).resolve_right hd
  have hT2 := congrFun h0.2.2 (2 : Fin 4)
  have hT3 := congrFun h0.2.2 (3 : Fin 4)
  change A*u+B*w = 0 at hT2
  change A*v+B*z = 0 at hT3
  have hA : A = 0 := (mul_eq_zero.mp (show A * (u*z-v*w) = 0 by
    linear_combination z*hT2-w*hT3)).resolve_right hd
  have hx := congrFun h0.1 (0 : Fin 4)
  have hy := congrFun h0.1 (3 : Fin 4)
  exact ⟨by simpa [X,hA,hB,hC] using hx, by simpa [X,hA,hB,hC] using hy, hA, hB, hC⟩

end PEqualNP.Outside.L_gct_317.Fourier

namespace PEqualNP.Outside.L_gct_317.Fourier

lemma omega_four {ω : ℂ} (hw : ω^2+ω+1=0) : ω^4 = ω := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, omega_cube hw, one_mul]

lemma rowTriple {ω : ℂ} (hw : ω^2+ω+1=0) (A B : ℂ) :
    (A+B)*(ω*A+ω^2*B)*(ω^2*A+ω*B) = A^3+B^3 := by
  have h3 := omega_cube hw
  have h4 := omega_four hw
  calc
    _ = ω^3*(A+B)*(A^2+B^2)+(ω^4+ω^2)*(A+B)*A*B := by ring
    _ = _ := by
      rw [h3,h4]
      linear_combination (A+B)*A*B*hw

lemma rowPairs {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ) (s r p q : ℂ) :
    let X := pencil ω ζ s r p q
    dot (X 2) (X 3) = 10*(s*r+p*q) ∧
    dot (X 1) (X 3) = 10*(ω^2*(s*r)+ω*(p*q)) ∧
    dot (X 1) (X 2) = 10*(ω*(s*r)+ω^2*(p*q)) := by
  let A := leftModes ζ s r
  let B := rightModes ζ p q
  have AA : dot A A = 10*(s*r) := by
    simp only [A, leftModes, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_mode hz]
    norm_num
    ring
  have BB : dot B B = 10*(p*q) := by
    simp only [B, rightModes, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_mode hz]
    norm_num
    ring
  have AB : dot A B = 0 := by
    simp only [A, B, leftModes, rightModes, dot_add_left, dot_add_right, dot_smul_left,
      dot_smul_right, dot_mode hz]
    norm_num
  have BA : dot B A = 0 := by simpa only [dot, mul_comm] using AB
  have h1 : pencil ω ζ s r p q 1 = A+B := by
    funext j
    simp [pencil, trinityLift, a, b, A, B]
  have h2 : pencil ω ζ s r p q 2 = ω • A + ω^2 • B := by
    funext j
    simp [pencil, trinityLift, a, b, A, B]
  have h3 : pencil ω ζ s r p q 3 = ω^2 • A + ω • B := by
    funext j
    simp [pencil, trinityLift, a, b, A, B]
  dsimp only
  rw [h1,h2,h3]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, AA, BB, AB, BA,
    mul_zero, add_zero, zero_add]
  constructor
  · linear_combination (10*s*r+10*p*q) * omega_cube hw
  · constructor <;> ring

noncomputable def quarticCoeffs (s r p q : ℂ) : Coeff :=
  ![p^3-2*s^2*r, r^3-2*p^2*q, s^3-2*p*q^2, q^3-2*s*r^2]

lemma quarticPoly {ζ : ℂ} (hz : Fifth ζ) (s r p q : ℂ) (j : Fin 5) :
    let A := leftModes ζ s r j
    let B := rightModes ζ p q j
    A^3+B^3-5*(s*r*A+p*q*B) = poly ζ (quarticCoeffs s r p q) j := by
  let A := leftModes ζ s r j
  let B := rightModes ζ p q j
  have ha : A^3 = s^3*mode ζ 3 j + 3*s^2*r*mode ζ 1 j + 3*s*r^2*mode ζ 4 j + r^3*mode ζ 2 j := by
    calc
      _ = (s*mode ζ 1 j + r*mode ζ 4 j) *
        (s^2*mode ζ 2 j+r^2*mode ζ 3 j+2*s*r) := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, left_square hz s r j]
        rfl
      _ = s^3*(mode ζ 1 j*mode ζ 2 j) + s*r^2*(mode ζ 1 j*mode ζ 3 j) + 2*s^2*r*mode ζ 1 j +
          r*s^2*(mode ζ 4 j*mode ζ 2 j) + r^3*(mode ζ 4 j*mode ζ 3 j) + 2*s*r^2*mode ζ 4 j := by ring
      _ = _ := by norm_num [mode_mul hz.pow_eq_one]; ring
  have hb : B^3 = p^3*mode ζ 1 j + 3*p^2*q*mode ζ 2 j + 3*p*q^2*mode ζ 3 j + q^3*mode ζ 4 j := by
    calc
      _ = (p*mode ζ 2 j + q*mode ζ 3 j) *
        (p^2*mode ζ 4 j+q^2*mode ζ 1 j+2*p*q) := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, right_square hz p q j]
        rfl
      _ = p^3*(mode ζ 2 j*mode ζ 4 j) + p*q^2*(mode ζ 2 j*mode ζ 1 j) + 2*p^2*q*mode ζ 2 j +
          q*p^2*(mode ζ 3 j*mode ζ 4 j) + q^3*(mode ζ 3 j*mode ζ 1 j) + 2*p*q^2*mode ζ 3 j := by ring
      _ = _ := by norm_num [mode_mul hz.pow_eq_one]; ring
  change A^3+B^3-5*(s*r*A+p*q*B) = _
  rw [ha,hb]
  simp [A, B, leftModes, rightModes, poly, quarticCoeffs]
  ring

lemma quartic_constraint {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    {L : Submodule ℂ Mat} (hL : Moments.Level L) (s r p q : ℂ) {Y : Mat}
    (hX : pencil ω ζ s r p q ∈ L) (hY : Y ∈ L) :
    dot (Y 0) (poly ζ (quarticCoeffs s r p q)) = 0 := by
  let X := pencil ω ζ s r p q
  let A := leftModes ζ s r
  let B := rightModes ζ p q
  have h0 : ∀ j, X 0 j = 0 := by intro j; simp [X, pencil, trinityLift, a, b, c]
  have h1 (j : Fin 5) : X 1 j = A j+B j := by simp [X,pencil,trinityLift,a,b,A,B]
  have h2 (j : Fin 5) : X 2 j = ω*A j+ω^2*B j := by simp [X,pencil,trinityLift,a,b,A,B]
  have h3 (j : Fin 5) : X 3 j = ω^2*A j+ω*B j := by simp [X,pencil,trinityLift,a,b,A,B]
  have hpair := rowPairs hw hz s r p q
  change dot (X 2) (X 3) = _ ∧ dot (X 1) (X 3) = _ ∧ dot (X 1) (X 2) = _ at hpair
  have hslope := Moments.quarticSlopeCentered hL hX hY h0
  change dot (Y 0) (X 1) * dot (X 2) (X 3) + dot (Y 0) (X 2) * dot (X 1) (X 3) +
    dot (Y 0) (X 3) * dot (X 1) (X 2) = 6 * ∑ j, Y 0 j * X 1 j * X 2 j * X 3 j at hslope
  rw [hpair.1,hpair.2.1,hpair.2.2] at hslope
  have hcomb (j : Fin 5) : X 1 j * (10*(s*r+p*q)) + X 2 j * (10*(ω^2*(s*r)+ω*(p*q))) +
      X 3 j * (10*(ω*(s*r)+ω^2*(p*q))) = 30*(s*r*A j+p*q*B j) := by
    rw [h1,h2,h3]
    linear_combination (20*(s*r*A j+p*q*B j))*omega_cube hw +
      (10*(p*q*A j+s*r*B j))*(omega_four hw) + (10*(p*q*A j+s*r*B j))*hw
  have hleft : dot (Y 0) (X 1) * (10*(s*r+p*q)) + dot (Y 0) (X 2) * (10*(ω^2*(s*r)+ω*(p*q))) +
      dot (Y 0) (X 3) * (10*(ω*(s*r)+ω^2*(p*q))) = ∑ j, Y 0 j * (30*(s*r*A j+p*q*B j)) := by
    simp only [dot, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcomb j]
    ring
  have hright : (∑ j, Y 0 j * X 1 j * X 2 j * X 3 j) = ∑ j, Y 0 j * (A j^3+B j^3) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [h1,h2,h3, ← rowTriple hw (A j) (B j)]
    ring
  rw [hleft, hright] at hslope
  simp only [dot]
  simp_rw [← quarticPoly hz s r p q, ← show A = leftModes ζ s r from rfl,
    ← show B = rightModes ζ p q from rfl]
  have hs (j : Fin 5) : Y 0 j * (A j ^ 3+B j ^ 3-5*(s*r*A j+p*q*B j)) =
      Y 0 j*(A j^3+B j^3)-(Y 0 j*(30*(s*r*A j+p*q*B j)))/6 := by ring
  simp only [hs, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  linear_combination -hslope/6

lemma exceptional_impossible {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fifth ζ)
    {L : Submodule ℂ Mat} (hL : Moments.Level L) (u v l : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hl : l ≠ 0)
    (hX : ∀ s r : ℂ, graph ω ζ u v (l*u) (-l*v) s r ∈ L)
    (hR : dir ω ζ u v (l*u) (-l*v) (l^2) 0 1 ∈ L) : False := by
  let R := dir ω ζ u v (l*u) (-l*v) (l^2) 0 1
  have hR0 : R 0 = (-3/2 : ℂ) • poly ζ ![l*u, -l*v, l^2*u, l^2*v] := by
    funext j
    simp [R, dir, modes, trinityLift, a, b, c]
  let c0 := (l*v)*(-l*u^3+3*u*v^2-1)
  let c1 := (l^2*v)*(l*u^3-5*u*v^2-2)
  let c2 := (l*u)*(5*l^3*u^2*v+l^2*v^3-2)
  let c3 := (l^2*u)*(3*l^3*u^2*v+l^2*v^3+1)
  have hc (s r : ℂ) : c0*s^3+c1*s^2*r+c2*s*r^2+c3*r^3 = 0 := by
    have hx := hX s r
    rw [graph_eq] at hx
    have ht := quartic_constraint hw hz hL s r (u*s+l*u*r) (v*s+(-l*v)*r) hx hR
    change dot (R 0) _ = 0 at ht
    rw [hR0, dot_smul_left, dot_poly hz] at ht
    simp only [quarticCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at ht
    dsimp [c0,c1,c2,c3]
    linear_combination (-2/15 : ℂ)*ht
  have hzero0 : c0 = 0 := by simpa using hc 1 0
  have hzero3 : c3 = 0 := by simpa using hc 0 1
  have hp := hc 1 1
  have hm := hc 1 (-1)
  have hzero1 : c1 = 0 := by linear_combination (hp-hm)/2-hzero3
  have hzero2 : c2 = 0 := by linear_combination (hp+hm)/2-hzero0
  have e0 : -l*u^3+3*u*v^2-1=0 :=
    (mul_eq_zero.mp hzero0).resolve_left (mul_ne_zero hl hv)
  have e1 : l*u^3-5*u*v^2-2=0 :=
    (mul_eq_zero.mp hzero1).resolve_left (mul_ne_zero (pow_ne_zero 2 hl) hv)
  have e2 : 5*l^3*u^2*v+l^2*v^3-2=0 :=
    (mul_eq_zero.mp hzero2).resolve_left (mul_ne_zero hl hu)
  have e3 : 3*l^3*u^2*v+l^2*v^3+1=0 :=
    (mul_eq_zero.mp hzero3).resolve_left (mul_ne_zero (pow_ne_zero 2 hl) hu)
  have f0 : u*v^2 = -3/2 := by linear_combination -(e0+e1)/2
  have f1 : l*u^3 = -11/2 := by linear_combination -e0+3*f0
  have f2 : l^3*u^2*v = 3/2 := by linear_combination (e2-e3)/2
  have f3 : l^2*v^3 = -11/2 := by linear_combination e3-3*f2
  have hbad : (121/4 : ℂ) = -9/4 := by
    calc
      _ = (l*u^3)*(l^2*v^3) := by rw [f1,f3]; ring
      _ = (u*v^2)*(l^3*u^2*v) := by ring
      _ = _ := by rw [f0,f2]; ring
  exact (by norm_num : ¬((121/4 : ℂ) = -9/4)) hbad

end PEqualNP.Outside.L_gct_317.Fourier

namespace PEqualNP.Outside.L_gct_317

open Module

noncomputable def graphC {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fourier.Fifth ζ)
    (u v w z s r : ℂ) : Center :=
  ⟨Fourier.graph ω ζ u v w z s r, by unfold Fourier.graph; exact Fourier.modes_center hw hz ..⟩

noncomputable def dirC {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fourier.Fifth ζ)
    (u v w z A B C : ℂ) : Center :=
  ⟨Fourier.dir ω ζ u v w z A B C, by unfold Fourier.dir; exact Fourier.modes_center hw hz ..⟩

private theorem gram_dirC {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fourier.Fifth ζ)
    (u v w z A B C X Y Z : ℂ) :
    gram (dirC hw hz u v w z A B C) (dirC hw hz u v w z X Y Z) =
      15*((u*z+v*w)*(A*Z+C*X+2*B*Y) + 2*u*v*(A*Y+B*X) + 2*w*z*(B*Z+C*Y)) :=
  Fourier.dir_gram hw hz u v w z A B C X Y Z

private theorem gram_graphC_dirC {ω ζ : ℂ} (hw : ω^2+ω+1=0) (hz : Fourier.Fifth ζ)
    (u v w z s r A B C : ℂ) :
    gram (graphC hw hz u v w z s r) (dirC hw hz u v w z A B C) = 0 :=
  Fourier.graph_dir_gram hw hz u v w z s r A B C

private theorem dir_gram_rank_three {u v w z a b c : ℂ}
    (hd : u*z-v*w ≠ 0) (hn : u*z+v*w ≠ 0)
    (e₀ : 2*u*v*b+(u*z+v*w)*c=0)
    (e₁ : 2*u*v*a+2*(u*z+v*w)*b+2*w*z*c=0)
    (e₂ : (u*z+v*w)*a+2*w*z*b=0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let d := u*z+v*w
  have hdet : -2*d*(u*z-v*w)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hd)
  have ea : (-2*d*(u*z-v*w)^2)*a = 0 := by
    dsimp [d]
    linear_combination -(2*w*z)^2*e₀+(u*z+v*w)*(2*w*z)*e₁+
      ((2*u*v)*(2*w*z)-2*(u*z+v*w)^2)*e₂
  have eb : (-2*d*(u*z-v*w)^2)*b = 0 := by
    dsimp [d]
    linear_combination (u*z+v*w)*(2*w*z)*e₀-(u*z+v*w)^2*e₁+
      (u*z+v*w)*(2*u*v)*e₂
  have ec : (-2*d*(u*z-v*w)^2)*c = 0 := by
    dsimp [d]
    linear_combination ((2*u*v)*(2*w*z)-2*(u*z+v*w)^2)*e₀+
      (u*z+v*w)*(2*u*v)*e₁-(2*u*v)^2*e₂
  exact ⟨(mul_eq_zero.mp ea).resolve_left hdet, (mul_eq_zero.mp eb).resolve_left hdet,
    (mul_eq_zero.mp ec).resolve_left hdet⟩

theorem exceptional_direction {ω ζ u v w z : ℂ}
    (hw : ω^2+ω+1=0) (hz : Fourier.Fifth ζ) (hd : u*z-v*w ≠ 0)
    (L : Submodule ℂ Center) (hIso : L ≤ Rank317.perp gram L)
    (hGraph : ∀ s r, graphC hw hz u v w z s r ∈ L)
    (hDir : ∀ A B C, ∀ X ∈ L, gram X (dirC hw hz u v w z A B C) = 0)
    (hL : 5 ≤ finrank ℂ L) :
    u*z+v*w = 0 ∧ dirC hw hz u v w z (w^2) 0 (u^2) ∈ L := by
  let g := graphC hw hz u v w z
  let d := dirC hw hz u v w z
  let f : Fin 5 → Center := ![g 1 0, g 0 1, d 1 0 0, d 0 1 0, d 0 0 1]
  let H := Submodule.span ℂ (Set.range f)
  have hfi (i : Fin 5) : f i ∈ H := Submodule.subset_span ⟨i, rfl⟩
  have hInd : LinearIndependent ℂ f := by
    apply Fintype.linearIndependent_iffₛ.mpr
    intro a b hab i
    have ht := congrArg (fun X : Center => X.val) hab
    have hc : Fourier.graph ω ζ u v w z (a 0-b 0) (a 1-b 1) +
        Fourier.dir ω ζ u v w z (a 2-b 2) (a 3-b 3) (a 4-b 4) = 0 := by
      rw [Fourier.graph_linear, Fourier.dir_linear]
      ext j k
      have he := congrFun (congrFun ht j) k
      simp [Fin.sum_univ_succ, f, g, d, graphC, dirC] at he
      change _ = (0 : ℂ)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination he
    obtain ⟨h0,h1,h2,h3,h4⟩ := Fourier.span_coeff_inj hw hz hd _ _ _ _ _ hc
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
    · exact sub_eq_zero.mp h3
    · exact sub_eq_zero.mp h4
  have hH : finrank ℂ H = 5 := by simpa [H] using finrank_span_eq_card hInd
  have hLH : L ≤ Rank317.perp gram H := by
    intro X hX
    apply Rank317.mem_perp.mpr
    intro Y hY
    have hker : H ≤ LinearMap.ker (gram X) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change gram X (f i) = 0
      fin_cases i
      · exact Rank317.mem_perp.mp (hIso hX) _ (hGraph 1 0)
      · exact Rank317.mem_perp.mp (hIso hX) _ (hGraph 0 1)
      · exact hDir 1 0 0 X hX
      · exact hDir 0 1 0 X hX
      · exact hDir 0 0 1 X hX
    exact hker hY
  have hD0 : u*z+v*w = 0 := by
    by_contra hn
    let F : Fin 3 → Center := fun i => f ⟨i.val + 2, by omega⟩
    have hF (i : Fin 3) : F i ∈ H := hfi _
    have hr : 3 ≤ finrank ℂ (LinearMap.range (Rank317.gram gram H)) :=
      Rank317.finrank_gram_ge (B := gram) (H := H) F hF (by
        intro c hc
        have e₀ := hc 0
        have e₁ := hc 1
        have e₂ := hc 2
        rw [Fin.sum_univ_three] at e₀ e₁ e₂
        change c 0 * gram (d 1 0 0) (d 1 0 0) + c 1 * gram (d 0 1 0) (d 1 0 0) +
          c 2 * gram (d 0 0 1) (d 1 0 0) = 0 at e₀
        change c 0 * gram (d 1 0 0) (d 0 1 0) + c 1 * gram (d 0 1 0) (d 0 1 0) +
          c 2 * gram (d 0 0 1) (d 0 1 0) = 0 at e₁
        change c 0 * gram (d 1 0 0) (d 0 0 1) + c 1 * gram (d 0 1 0) (d 0 0 1) +
          c 2 * gram (d 0 0 1) (d 0 0 1) = 0 at e₂
        dsimp only [d] at e₀ e₁ e₂
        simp only [gram_dirC] at e₀ e₁ e₂
        obtain ⟨h0,h1,h2⟩ := dir_gram_rank_three (a := c 0) (b := c 1) (c := c 2) hd hn
          (by linear_combination e₀ / 15) (by linear_combination e₁ / 15)
          (by linear_combination e₂ / 15)
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2)
    have := Rank317.finrank_le_four gram_injective finrank_center_le hH hIso hLH hr
    omega
  have hu : u ≠ 0 := by
    intro h
    apply hd
    linear_combination -hD0 + 2*z*h
  have hv : v ≠ 0 := by
    intro h
    apply hd
    linear_combination hD0 - 2*w*h
  have h2uv : 2*u*v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu) hv
  let F : Fin 2 → Center := fun i => f ⟨i.val + 2, by omega⟩
  have hF (i : Fin 2) : F i ∈ H := hfi _
  have hr : 2 ≤ finrank ℂ (LinearMap.range (Rank317.gram gram H)) :=
    Rank317.finrank_gram_ge (B := gram) (H := H) F hF (by
      intro c hc
      have e₀ := hc 0
      have e₁ := hc 1
      rw [Fin.sum_univ_two] at e₀ e₁
      change c 0 * gram (d 1 0 0) (d 1 0 0) + c 1 * gram (d 0 1 0) (d 1 0 0) = 0 at e₀
      change c 0 * gram (d 1 0 0) (d 0 1 0) + c 1 * gram (d 0 1 0) (d 0 1 0) = 0 at e₁
      dsimp only [d] at e₀ e₁
      simp only [gram_dirC, hD0] at e₀ e₁
      have h1 : (2*u*v) * c 1 = 0 := by linear_combination e₀ / 15
      have h0 : (2*u*v) * c 0 = 0 := by linear_combination e₁ / 15
      funext i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left h2uv
      · exact (mul_eq_zero.mp h1).resolve_left h2uv)
  refine ⟨hD0, Rank317.radical_le gram_injective finrank_center_le hH hIso hLH hr hL ⟨?_, ?_⟩⟩
  · have hc : d (w^2) 0 (u^2) = (w^2) • f 2 + (u^2) • f 4 := by
      apply Subtype.ext
      simp [d, f, dirC, Fourier.dir_linear _ _ _ _ _ _ (w^2) 0 (u^2)]
    change d (w^2) 0 (u^2) ∈ H
    rw [hc]
    exact H.add_mem (H.smul_mem _ (hfi 2)) (H.smul_mem _ (hfi 4))
  · change d (w^2) 0 (u^2) ∈ Rank317.perp gram H
    apply Rank317.mem_perp.mpr
    intro Y hY
    have hker : H ≤ LinearMap.ker (gram (d (w^2) 0 (u^2))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change gram (d (w^2) 0 (u^2)) (f i) = 0
      fin_cases i
      · rw [gram_symm]; exact gram_graphC_dirC hw hz ..
      · rw [gram_symm]; exact gram_graphC_dirC hw hz ..
      · simp [f, d, gram_dirC, hD0]
      · simp [f, d, gram_dirC, hD0]
        linear_combination (2*u*w)*hD0
      · simp [f, d, gram_dirC, hD0]
    exact hker hY

end PEqualNP.Outside.L_gct_317

namespace PEqualNP.Outside.L_gct_317

noncomputable def curry : (Fin 4 × Fin 5 → ℂ) ≃ₗ[ℂ] Fourier.Mat where
  toFun X i j := X (i,j)
  invFun X ij := X ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma gram_graph_eq {ω ζ : ℂ} (u v w z s r : ℂ) (i : Fin 4) (j : Fin 5) :
    Fourier.graph ω ζ u v w z s r i j = Fourier.a ω i * (s*Fourier.mode ζ 1 j+r*Fourier.mode ζ 4 j) +
      Fourier.b ω i * ((u*s+w*r)*Fourier.mode ζ 2 j+(v*s+z*r)*Fourier.mode ζ 3 j) := by
  rw [Fourier.graph_eq]
  simp [Fourier.pencil, Fourier.trinityLift, Fourier.leftModes, Fourier.rightModes]

lemma main (ω ζ : ℂ) (hw : ω^2+ω+1=0) (h5 : ζ^5=1) (h1 : ζ≠1)
    (u v w z : ℂ) (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)) (hd : u*z-v*w≠0)
    (hP : curry.symm (Fourier.graph ω ζ u v w z 1 0) ∈ L)
    (hQ : curry.symm (Fourier.graph ω ζ u v w z 0 1) ∈ L)
    (hL : ∀ Z ∈ L, (∀ i, (∑ j, Z (i,j))=0) ∧ (∀ j, (∑ i, Z (i,j))=0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1+Z (i,f i)))=120) :
    Module.finrank ℂ L ≤ 4 := by
  let W := L.map curry.toLinearMap
  let M := W.comap Center.subtype
  have valid : Moments.Level W := by
    rintro _ ⟨X, hX, rfl⟩
    exact hL X hX
  have hcenter : W ≤ Center := fun X hX => (mem_center X).mpr ⟨(valid X hX).1,(valid X hX).2.1⟩
  have hwmap : M.map Center.subtype = W := by
    ext X
    constructor
    · rintro ⟨Y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨X,hcenter hx⟩, hx, rfl⟩
  have hdim : Module.finrank ℂ M = Module.finrank ℂ L := by
    rw [← Submodule.finrank_map_subtype_eq Center M, hwmap]
    exact LinearEquiv.finrank_map_eq curry L
  have hIso : M ≤ Rank317.perp gram M := by
    intro X hx
    apply Rank317.mem_perp.mpr
    intro Y hy
    exact Moments.isotropic valid hx hy
  have hx (s r : ℂ) : Fourier.graph ω ζ u v w z s r ∈ W := by
    have hp : Fourier.graph ω ζ u v w z 1 0 ∈ W :=
      ⟨_, hP, curry.apply_symm_apply _⟩
    have hq : Fourier.graph ω ζ u v w z 0 1 ∈ W :=
      ⟨_, hQ, curry.apply_symm_apply _⟩
    rw [Fourier.graph_linear]
    exact W.add_mem (W.smul_mem s hp) (W.smul_mem r hq)
  have hz : Fourier.Fifth ζ := ⟨h5,h1⟩
  have hg (s r : ℂ) : graphC hw hz u v w z s r ∈ M := hx s r
  have ht (X : Center) (hX : X ∈ M) (s r : ℂ) :
      gram X (dirC hw hz u v w z (s^2) (s*r) (r^2)) = 0 := by
    rw [gram_symm, gram_apply]
    change Fourier.gram (Fourier.dir ω ζ u v w z (s^2) (s*r) (r^2)) X.val = 0
    rw [Fourier.dir_eq, Fourier.sum_squareDir hw hz _ _ _ _ X.val
      (X.property.1) (X.property.2)]
    have hc := Moments.cubic valid (hx s r) (hx s r) hX
    simp only [Fourier.graph_eq, pow_two] at hc ⊢
    exact hc
  have hD (A B C : ℂ) (X : Center) (hX : X ∈ M) :
      gram X (dirC hw hz u v w z A B C) = 0 := by
    have h0 : gram X (dirC hw hz u v w z 1 0 0) = 0 := by simpa using ht X hX 1 0
    have h2 : gram X (dirC hw hz u v w z 0 0 1) = 0 := by simpa using ht X hX 0 1
    have h012 : gram X (dirC hw hz u v w z 1 1 1) = 0 := by simpa using ht X hX 1 1
    have hlin (a b c : ℂ) : dirC hw hz u v w z a b c = a • dirC hw hz u v w z 1 0 0 +
        b • dirC hw hz u v w z 0 1 0 + c • dirC hw hz u v w z 0 0 1 :=
      Subtype.ext (Fourier.dir_linear ω ζ u v w z a b c)
    rw [hlin, map_add, map_add, map_smul, map_smul, map_smul, h0, h2] at h012
    simp only [one_smul, smul_zero, zero_add, add_zero] at h012
    rw [hlin, map_add, map_add, map_smul, map_smul, map_smul, h0, h012, h2]
    simp
  by_contra hbad
  have hdim5 : 5 ≤ Module.finrank ℂ M := by omega
  obtain ⟨hs, hrad⟩ := exceptional_direction hw hz hd M hIso hg hD hdim5
  have huz : u*z ≠ 0 := by
    intro h
    apply hd
    linear_combination 2*h-hs
  have hvw : v*w ≠ 0 := by
    intro h
    apply hd
    linear_combination hs-2*h
  have hu : u ≠ 0 := fun h => huz (by simp [h])
  have hv : v ≠ 0 := fun h => hvw (by simp [h])
  have hww : w ≠ 0 := fun h => hvw (by simp [h])
  let l := w/u
  have hl : l ≠ 0 := div_ne_zero hww hu
  have hwe : w = l*u := (div_mul_cancel₀ w hu).symm
  have hze : z = -l*v := by
    apply mul_left_cancel₀ hu
    linear_combination hs - v*hwe
  have hr : Fourier.dir ω ζ u v w z (l^2) 0 1 ∈ W := by
    have hs' : (u^2)⁻¹ • Fourier.dir ω ζ u v w z (w^2) 0 (u^2) ∈ W := by
      exact W.smul_mem _ (show Fourier.dir ω ζ u v w z (w^2) 0 (u^2) ∈ W from hrad)
    rw [Fourier.smul_dir, mul_zero, inv_mul_cancel₀ (pow_ne_zero 2 hu)] at hs'
    have hcoef : (u^2)⁻¹ * w^2 = l^2 := by
      rw [hwe, mul_pow]
      calc
        _ = l^2 * ((u^2)⁻¹ * u^2) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hu), mul_one]
    rwa [hcoef] at hs'
  rw [hwe,hze] at hr
  have hg' (s r : ℂ) : Fourier.graph ω ζ u v (l*u) (-l*v) s r ∈ W := by
    rw [← hwe, ← hze]
    exact hx s r
  exact Fourier.exceptional_impossible hw hz valid u v l hu hv hl hg' hr

end PEqualNP.Outside.L_gct_317

theorem PEqualNP.Outside.L_gct_317 : ∀ (ω ζ : ℂ), ω^2+ω+1=0 → ζ^5=1 → ζ≠1 →
  let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
  let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
  let e := fun (k : ℕ) (j : Fin 5) => ζ^(k*j.val)
  let V := fun (s r p q : ℂ) (ij : Fin 4 × Fin 5) =>
    a ij.1*(s*e 1 ij.2+r*e 4 ij.2)+b ij.1*(p*e 2 ij.2+q*e 3 ij.2)
  ∀ (u v w z : ℂ) (L : Submodule ℂ (Fin 4 × Fin 5 → ℂ)),
    u*z-v*w≠0 → V 1 0 u v ∈ L → V 0 1 w z ∈ L →
    (∀ Z ∈ L, (∀ i, (∑ j, Z (i,j))=0) ∧ (∀ j, (∑ i, Z (i,j))=0) ∧
      (∑ f : Fin 4 ↪ Fin 5, ∏ i : Fin 4, (1+Z (i,f i)))=120) →
    Module.finrank ℂ L ≤ 4 := by
  intro ω ζ hw h5 h1 a b e V u v w z L hd hP hQ hL
  apply PEqualNP.Outside.L_gct_317.main ω ζ hw h5 h1 u v w z L hd ?_ ?_ hL
  · convert hP using 1
    funext ij
    change PEqualNP.Outside.L_gct_317.Fourier.graph ω ζ u v w z 1 0 ij.1 ij.2 = V 1 0 u v ij
    rw [PEqualNP.Outside.L_gct_317.gram_graph_eq]
    simp [V, a, b, e, PEqualNP.Outside.L_gct_317.Fourier.a,
      PEqualNP.Outside.L_gct_317.Fourier.b, PEqualNP.Outside.L_gct_317.Fourier.mode]
  · convert hQ using 1
    funext ij
    change PEqualNP.Outside.L_gct_317.Fourier.graph ω ζ u v w z 0 1 ij.1 ij.2 = V 0 1 w z ij
    rw [PEqualNP.Outside.L_gct_317.gram_graph_eq]
    simp [V, a, b, e, PEqualNP.Outside.L_gct_317.Fourier.a,
      PEqualNP.Outside.L_gct_317.Fourier.b, PEqualNP.Outside.L_gct_317.Fourier.mode]
