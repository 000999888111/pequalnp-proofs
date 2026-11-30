import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61219

private def legalOf {m : Nat} (H : SimpleGraph (Fin m)) (c : Fin m → Fin 3) : Prop :=
  ∀ x y, H.Adj x y → c x ≠ c y

private noncomputable def partOf {m : Nat} (c : Fin m → Fin 3) (a : Fin 3) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun x => c x = a) (fun _ => Classical.propDecidable _) Finset.univ

private lemma mem_partOf {m : Nat} {c : Fin m → Fin 3} {a : Fin 3} {x : Fin m} :
    x ∈ partOf c a ↔ c x = a := by
  dsimp [partOf]
  simp

private lemma partOf_inj {m : Nat} {c : Fin m → Fin 3} (hsurj : Function.Surjective c)
    {a b : Fin 3} (h : partOf c a = partOf c b) : a = b := by
  obtain ⟨x, hx⟩ := hsurj a
  have h1 : x ∈ partOf c a := mem_partOf.2 hx
  rw [h, mem_partOf] at h1
  exact hx.symm.trans h1

private def shiftC {m : Nat} (c : Fin m → Fin 3) : Fin m → Fin 3 :=
  fun x => c x + 1

private lemma fin3_add_three (u : Fin 3) : u + 1 + 1 + 1 = u := by
  revert u
  decide

private lemma fin3_bicolor (u v a : Fin 3) : u ≠ a → v ≠ a → u ≠ v →
    (if u = a + 1 then (0 : Fin 2) else 1) ≠ (if v = a + 1 then 0 else 1) := by
  revert u v a
  decide

private lemma fin3_cast_ne1 (v : Fin 2) : (2 : Fin 3) ≠ v.castSucc := by
  revert v
  decide

private lemma fin3_cast_ne2 (u : Fin 2) : u.castSucc ≠ (2 : Fin 3) := by
  revert u
  decide

private lemma fin3_ne_add1 (a : Fin 3) : a ≠ a + 1 := by
  revert a
  decide

private lemma fin3_ne_add2 (a : Fin 3) : a ≠ a + 2 := by
  revert a
  decide

private lemma fin3_add1_ne_add2 (a : Fin 3) : a + 1 ≠ a + 2 := by
  revert a
  decide

private lemma fin2_no3 (p q r : Fin 2) : p ≠ q → q ≠ r → p ≠ r → False := by
  revert p q r
  decide

private lemma shiftC_three {m : Nat} (c : Fin m → Fin 3) :
    shiftC (shiftC (shiftC c)) = c := by
  funext x
  exact fin3_add_three (c x)

private lemma shiftC_bij {m : Nat} : Function.Bijective (shiftC (m := m)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun c => shiftC (shiftC c), ?_, ?_⟩
  · intro c
    exact shiftC_three c
  · intro c
    change shiftC (shiftC (shiftC c)) = c
    exact shiftC_three c

private lemma legal_shiftC {m : Nat} {H : SimpleGraph (Fin m)} {c : Fin m → Fin 3}
    (hc : legalOf H c) : legalOf H (shiftC c) := by
  intro x y hxy h
  apply hc x y hxy
  exact add_right_cancel h

private lemma legal_shiftC_iff {m : Nat} {H : SimpleGraph (Fin m)} {c : Fin m → Fin 3} :
    legalOf H (shiftC c) ↔ legalOf H c := by
  refine ⟨fun h => ?_, legal_shiftC⟩
  rw [← shiftC_three (c := c)]
  exact legal_shiftC (legal_shiftC h)

private lemma partOf_shiftC {m : Nat} (c : Fin m → Fin 3) (a : Fin 3) :
    partOf (shiftC c) (a + 1) = partOf c a := by
  ext x
  simp only [mem_partOf, shiftC]
  exact ⟨add_right_cancel, fun h => congrArg (· + 1) h⟩

private noncomputable def qOf {m : Nat} (z : (Fin m → Fin 3) → ℝ) (A : Finset (Fin m)) : ℝ :=
  (1 / 3 : ℝ) * ∑ c : Fin m → Fin 3, ∑ a : Fin 3,
    @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0

private lemma qOf_nonneg {m : Nat} {z : (Fin m → Fin 3) → ℝ} (hz : ∀ c, 0 ≤ z c)
    (A : Finset (Fin m)) : 0 ≤ qOf z A := by
  dsimp [qOf]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => ?_
  by_cases h : partOf c a = A
  · simp [h, hz c]
  · simp [h]

private lemma qOf_sum {m : Nat} {z : (Fin m → Fin 3) → ℝ} (hz : (∑ c, z c) = 1) :
    (∑ A : Finset (Fin m), qOf z A) = 1 := by
  dsimp [qOf]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ c : Fin m → Fin 3,
      (∑ A : Finset (Fin m), ∑ a : Fin 3,
        @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) = 3 * z c := by
    intro c
    rw [Finset.sum_comm]
    have ha : ∀ a : Fin 3,
        (∑ A : Finset (Fin m),
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) = z c := by
      intro a
      rw [Finset.sum_eq_single (partOf c a)]
      · simp
      · intro B _ hB
        simp [Ne.symm hB]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
    simp_rw [ha, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  simp_rw [hinner, ← Finset.mul_sum, hz]
  norm_num

private lemma qOf_le_one {m : Nat} {z : (Fin m → Fin 3) → ℝ}
    (hz_nn : ∀ c, 0 ≤ z c) (hz_sum : (∑ c, z c) = 1) (A : Finset (Fin m)) :
    qOf z A ≤ 1 := by
  have hle : qOf z A ≤ ∑ B : Finset (Fin m), qOf z B :=
    Finset.single_le_sum (fun B _ => qOf_nonneg hz_nn B) (Finset.mem_univ A)
  linarith [qOf_sum hz_sum]

private lemma qOf_linear {m : Nat} (α β : ℝ) (z1 z2 : (Fin m → Fin 3) → ℝ)
    (A : Finset (Fin m)) :
    qOf (fun c => α * z1 c + β * z2 c) A = α * qOf z1 A + β * qOf z2 A := by
  dsimp [qOf]
  have h1 : (∑ c : Fin m → Fin 3, ∑ a : Fin 3,
        @ite ℝ (partOf c a = A) (Classical.propDecidable _) (α * z1 c + β * z2 c) 0) =
      α * (∑ c, ∑ a, @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z1 c) 0) +
      β * (∑ c, ∑ a, @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z2 c) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : partOf c a = A
    · simp [h]
    · simp [h]
  rw [h1]
  ring

private lemma qOf_delta {m : Nat} (c : Fin m → Fin 3) (A : Finset (Fin m)) :
    qOf (fun c' => if c' = c then (1 : ℝ) else 0) A =
      (1 / 3 : ℝ) * ∑ b : Fin 3, @ite ℝ (partOf c b = A) (Classical.propDecidable _) (1 : ℝ) 0 := by
  dsimp [qOf]
  congr 1
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun b _ => by simp
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun b _ => by
      by_cases h : partOf c' b = A <;> simp [h, hc']
  · intro hm; exact False.elim (hm (Finset.mem_univ c))

private noncomputable def symZ {m : Nat} (z : (Fin m → Fin 3) → ℝ) (c : Fin m → Fin 3) : ℝ :=
  (1 / 3 : ℝ) * (z c + z (shiftC c) + z (shiftC (shiftC c)))

private lemma symZ_shiftC {m : Nat} (z : (Fin m → Fin 3) → ℝ) (c : Fin m → Fin 3) :
    symZ z (shiftC c) = symZ z c := by
  dsimp [symZ]
  rw [shiftC_three]
  ring

private lemma symZ_nonneg {m : Nat} {z : (Fin m → Fin 3) → ℝ} (hz : ∀ c, 0 ≤ z c)
    (c : Fin m → Fin 3) : 0 ≤ symZ z c := by
  dsimp [symZ]
  have h1 := hz c
  have h2 := hz (shiftC c)
  have h3 := hz (shiftC (shiftC c))
  linarith

private lemma symZ_sum {m : Nat} {z : (Fin m → Fin 3) → ℝ} (hz : (∑ c, z c) = 1) :
    (∑ c : Fin m → Fin 3, symZ z c) = 1 := by
  have h1 : (∑ c : Fin m → Fin 3, z (shiftC c)) = ∑ c, z c :=
    Fintype.sum_bijective shiftC shiftC_bij (fun c => z (shiftC c)) z (fun _ => rfl)
  have h2 : (∑ c : Fin m → Fin 3, z (shiftC (shiftC c))) = ∑ c, z (shiftC c) :=
    Fintype.sum_bijective shiftC shiftC_bij (fun c => z (shiftC (shiftC c)))
      (fun c => z (shiftC c)) (fun _ => rfl)
  have hsplit : (∑ c : Fin m → Fin 3, symZ z c) =
      (1 / 3 : ℝ) * ((∑ c, z c) + (∑ c, z (shiftC c)) + (∑ c, z (shiftC (shiftC c)))) := by
    dsimp [symZ]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit, h2, h1, hz]
  norm_num

private lemma symZ_legal {m : Nat} {H : SimpleGraph (Fin m)} {z : (Fin m → Fin 3) → ℝ}
    (hz : ∀ c, ¬legalOf H c → z c = 0) (c : Fin m → Fin 3) (hc : ¬legalOf H c) :
    symZ z c = 0 := by
  have hc1 : ¬legalOf H (shiftC c) := fun h => hc (legal_shiftC_iff.1 h)
  have hc2 : ¬legalOf H (shiftC (shiftC c)) := fun h => hc1 (legal_shiftC_iff.1 h)
  dsimp [symZ]
  rw [hz c hc, hz (shiftC c) hc1, hz (shiftC (shiftC c)) hc2]
  ring

private lemma qOf_shift_aux {m : Nat} (z : (Fin m → Fin 3) → ℝ) (A : Finset (Fin m)) :
    (∑ c : Fin m → Fin 3, ∑ a : Fin 3,
      @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z (shiftC c)) 0) =
    (∑ c : Fin m → Fin 3, ∑ a : Fin 3,
      @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) := by
  have h1 : (∑ c : Fin m → Fin 3, ∑ a : Fin 3,
        @ite ℝ (partOf (shiftC c) a = A) (Classical.propDecidable _) (z (shiftC c)) 0) =
      ∑ c : Fin m → Fin 3, ∑ a : Fin 3,
        @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0 :=
    Fintype.sum_bijective shiftC shiftC_bij
      (fun c => ∑ a : Fin 3, @ite ℝ (partOf (shiftC c) a = A) (Classical.propDecidable _) (z (shiftC c)) 0)
      (fun c => ∑ a : Fin 3, @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0)
      (fun _ => rfl)
  rw [← h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h3 : (∑ a : Fin 3, @ite ℝ (partOf (shiftC c) (a + 1) = A) (Classical.propDecidable _) (z (shiftC c)) 0) =
      ∑ a : Fin 3, @ite ℝ (partOf (shiftC c) a = A) (Classical.propDecidable _) (z (shiftC c)) 0 :=
    Fintype.sum_bijective (fun a : Fin 3 => a + 1) (Equiv.addRight (1 : Fin 3)).bijective
      (fun a => @ite ℝ (partOf (shiftC c) (a + 1) = A) (Classical.propDecidable _) (z (shiftC c)) 0)
      (fun a => @ite ℝ (partOf (shiftC c) a = A) (Classical.propDecidable _) (z (shiftC c)) 0)
      (fun _ => rfl)
  rw [← h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partOf_shiftC]

private lemma qOf_symZ {m : Nat} (z : (Fin m → Fin 3) → ℝ) (A : Finset (Fin m)) :
    qOf (symZ z) A = qOf z A := by
  have h1 : qOf (symZ z) A = (1 / 3 : ℝ) * qOf z A + (1 / 3 : ℝ) * qOf (fun c => z (shiftC c)) A +
      (1 / 3 : ℝ) * qOf (fun c => z (shiftC (shiftC c))) A := by
    have ha : symZ z = fun c => (1 / 3 : ℝ) * z c +
        (1 : ℝ) * ((1 / 3 : ℝ) * z (shiftC c) + (1 / 3 : ℝ) * z (shiftC (shiftC c))) := by
      funext c; dsimp [symZ]; ring
    rw [ha, qOf_linear, qOf_linear]
    ring
  have hs1 : qOf (fun c => z (shiftC c)) A = qOf z A := by
    dsimp [qOf]
    rw [qOf_shift_aux z A]
  have hs2 : qOf (fun c => z (shiftC (shiftC c))) A = qOf z A := by
    dsimp [qOf]
    rw [qOf_shift_aux (fun c => z (shiftC c)) A, qOf_shift_aux z A]
  rw [h1, hs1, hs2]
  ring

private lemma marginal_symZ {m : Nat} (z : (Fin m → Fin 3) → ℝ) (a : Fin 3)
    (A : Finset (Fin m)) :
    (∑ c : Fin m → Fin 3,
      @ite ℝ (partOf c a = A) (Classical.propDecidable _) (symZ z c) 0) = qOf (symZ z) A := by
  let F : Fin 3 → ℝ := fun b =>
    ∑ c : Fin m → Fin 3, @ite ℝ (partOf c b = A) (Classical.propDecidable _) (symZ z c) 0
  have hstep : ∀ b : Fin 3, F (b + 1) = F b := by
    intro b
    dsimp [F]
    have h2 : (∑ c : Fin m → Fin 3,
          @ite ℝ (partOf (shiftC c) (b + 1) = A) (Classical.propDecidable _) (symZ z (shiftC c)) 0) =
        ∑ c : Fin m → Fin 3,
          @ite ℝ (partOf c (b + 1) = A) (Classical.propDecidable _) (symZ z c) 0 :=
      Fintype.sum_bijective shiftC shiftC_bij
        (fun c => @ite ℝ (partOf (shiftC c) (b + 1) = A) (Classical.propDecidable _) (symZ z (shiftC c)) 0)
        (fun c => @ite ℝ (partOf c (b + 1) = A) (Classical.propDecidable _) (symZ z c) 0)
        (fun _ => rfl)
    rw [← h2]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [partOf_shiftC, symZ_shiftC]
  have h01 : F 1 = F 0 := by simpa using hstep 0
  have h12 : F 2 = F 1 := by simpa using hstep 1
  have hF_sum : (∑ b : Fin 3, F b) = 3 * qOf (symZ z) A := by
    dsimp [F, qOf]
    rw [Finset.sum_comm]
    ring
  have hsum : F 0 + F 1 + F 2 = 3 * qOf (symZ z) A := by
    rw [← Fin.sum_univ_three F, hF_sum]
  have h0 : F 0 = qOf (symZ z) A := by linarith
  have h1 : F 1 = qOf (symZ z) A := by linarith
  have h2 : F 2 = qOf (symZ z) A := by linarith
  match a with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private noncomputable def ent {m : Nat} (q : Finset (Fin m) → ℝ) : ℝ :=
  ∑ A : Finset (Fin m), Real.negMulLog (q A)

private lemma ent_nonneg {m : Nat} {q : Finset (Fin m) → ℝ}
    (hq0 : ∀ A, 0 ≤ q A) (hq1 : ∀ A, q A ≤ 1) : 0 ≤ ent q :=
  Finset.sum_nonneg fun A _ => Real.negMulLog_nonneg (hq0 A) (hq1 A)

private def lawSet {m : Nat} (H : SimpleGraph (Fin m)) : Set ((Fin m → Fin 3) → ℝ) :=
  { z | (∀ c, 0 ≤ z c) ∧ (∑ c, z c) = 1 ∧ (∀ c, ¬legalOf H c → z c = 0) }

private lemma isCompact_lawSet {m : Nat} (H : SimpleGraph (Fin m)) :
    IsCompact (lawSet H) := by
  have hsub : lawSet H ⊆ Set.pi Set.univ (fun _ : Fin m → Fin 3 => Set.Icc (0 : ℝ) 1) := by
    intro z hz c _
    refine ⟨hz.1 c, ?_⟩
    have hle : z c ≤ ∑ c', z c' :=
      Finset.single_le_sum (fun c' _ => hz.1 c') (Finset.mem_univ c)
    linarith [hz.2.1]
  have hcl : IsClosed (lawSet H) := by
    have h1 : IsClosed { z : (Fin m → Fin 3) → ℝ | ∀ c, 0 ≤ z c } := by
      have : { z : (Fin m → Fin 3) → ℝ | ∀ c, 0 ≤ z c } =
          ⋂ c, (fun z : (Fin m → Fin 3) → ℝ => z c) ⁻¹' Set.Ici 0 := by
        ext z; simp
      rw [this]
      exact isClosed_iInter fun c => isClosed_Ici.preimage (continuous_apply c)
    have h2 : IsClosed { z : (Fin m → Fin 3) → ℝ | (∑ c, z c) = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c) continuous_const
    have h3 : IsClosed { z : (Fin m → Fin 3) → ℝ | ∀ c, ¬legalOf H c → z c = 0 } := by
      have : { z : (Fin m → Fin 3) → ℝ | ∀ c, ¬legalOf H c → z c = 0 } =
          ⋂ c, ⋂ (_ : ¬legalOf H c), (fun z : (Fin m → Fin 3) → ℝ => z c) ⁻¹' {0} := by
        ext z; simp
      rw [this]
      exact isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (continuous_apply c)
    have heq : lawSet H = { z | ∀ c, 0 ≤ z c } ∩
        ({ z | (∑ c, z c) = 1 } ∩ { z | ∀ c, ¬legalOf H c → z c = 0 }) := by
      ext z; simp [lawSet]
    rw [heq]
    exact h1.inter (h2.inter h3)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hcl hsub

private lemma continuous_ent_qOf {m : Nat} :
    Continuous (fun z : (Fin m → Fin 3) → ℝ => ent (qOf z)) := by
  refine continuous_finsetSum _ fun A _ => ?_
  refine Real.continuous_negMulLog.comp ?_
  dsimp [qOf]
  refine continuous_const.mul ?_
  refine continuous_finsetSum _ fun c _ => ?_
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : partOf c a = A
  · simp [h, continuous_apply]
  · simp [h, continuous_const]

private lemma negMulLog_sub_ge_linear {x y ε v : ℝ}
    (hx : 0 < x) (_hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hy_eq : y = (1 - ε) * x + ε * v) :
    Real.negMulLog y - Real.negMulLog x ≥ - ε * (1 / x + |Real.log x|) := by
  have hy_pos : 0 < y := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hlog : Real.log y = Real.log (y / x) + Real.log x := by
    rw [← Real.log_mul (div_pos hy_pos hx).ne' hx.ne']
    congr 1
    field_simp [hx.ne']
  have hineq : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy_pos hx)
  have hsub : Real.negMulLog y - Real.negMulLog x =
      - y * Real.log (y / x) + (x - y) * Real.log x := by
    dsimp [Real.negMulLog]
    rw [hlog]
    ring
  have h1 : - y * (y / x - 1) ≤ - y * Real.log (y / x) := by nlinarith
  have hxy : y - x = ε * (v - x) := by rw [hy_eq]; ring
  have h2 : - y * (y / x - 1) = - ε * (v - x) * (y / x) := by
    have hmul : y * (y / x - 1) = (y - x) * (y / x) := by field_simp [hx.ne']
    calc -y * (y / x - 1) = -(y * (y / x - 1)) := by ring
      _ = -((y - x) * (y / x)) := by rw [hmul]
      _ = -(ε * (v - x) * (y / x)) := by rw [hxy]
      _ = -ε * (v - x) * (y / x) := by ring
  have h3 : (x - y) * Real.log x = - ε * (v - x) * Real.log x := by
    have : x - y = -(y - x) := by ring
    rw [this, hxy]
    ring
  have hvx : |v - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hyx_nn : 0 ≤ y / x := div_nonneg hy_pos.le hx.le
  have hyx_le : y / x ≤ 1 / x := div_le_div_of_nonneg_right hy1 hx.le
  have hb1 : - ε * (v - x) * (y / x) ≥ - ε * (1 / x) := by
    have hbd : |-(v - x) * (y / x)| ≤ 1 / x := by
      rw [abs_mul, abs_neg, abs_of_nonneg hyx_nn]
      calc |v - x| * (y / x) ≤ 1 * (1 / x) := mul_le_mul hvx hyx_le hyx_nn (by norm_num)
        _ = 1 / x := one_mul _
    have := neg_le_of_abs_le hbd
    nlinarith
  have hb2 : - ε * (v - x) * Real.log x ≥ - ε * |Real.log x| := by
    have hbd : |-(v - x) * Real.log x| ≤ |Real.log x| := by
      rw [abs_mul, abs_neg]
      calc |v - x| * |Real.log x| ≤ 1 * |Real.log x| :=
            mul_le_mul_of_nonneg_right hvx (abs_nonneg _)
        _ = |Real.log x| := one_mul _
    have := neg_le_of_abs_le hbd
    nlinarith
  linarith

private lemma negMulLog_sub_ge_quad {x y ε v : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hy_eq : y = (1 - ε) * x + ε * v) :
    Real.negMulLog y - Real.negMulLog x ≥
      ε * (v - x) * (- Real.log x - 1) - ε ^ 2 * ((v - x) ^ 2 / x) := by
  have hlog : Real.log y = Real.log (y / x) + Real.log x := by
    rw [← Real.log_mul (div_pos hy hx).ne' hx.ne']
    congr 1
    field_simp [hx.ne']
  have hineq : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hsub : Real.negMulLog y - Real.negMulLog x =
      - y * Real.log (y / x) + (x - y) * Real.log x := by
    dsimp [Real.negMulLog]
    rw [hlog]
    ring
  have h1 : - y * (y / x - 1) ≤ - y * Real.log (y / x) := by nlinarith
  have hxy : y - x = ε * (v - x) := by rw [hy_eq]; ring
  have hid : - y * (y / x - 1) + (x - y) * Real.log x =
      ε * (v - x) * (- Real.log x - 1) - ε ^ 2 * ((v - x) ^ 2 / x) := by
    have hsub2 : x - y = - ε * (v - x) := by linarith
    have hy2 : y = x + ε * (v - x) := by linarith
    field_simp [hx.ne']
    rw [hy2]
    ring
  linarith

private lemma q_part_pos {m : Nat} {H : SimpleGraph (Fin m)}
    (hsurj : ∀ c, legalOf H c → Function.Surjective c)
    {z : (Fin m → Fin 3) → ℝ} (hz : z ∈ lawSet H)
    (hmax : IsMaxOn (fun z' => ent (qOf z')) (lawSet H) z)
    {c : Fin m → Fin 3} (hc : legalOf H c) (a : Fin 3) :
    0 < qOf z (partOf c a) := by
  by_contra hnp
  have hq0 : qOf z (partOf c a) = 0 :=
    le_antisymm (not_lt.1 hnp) (qOf_nonneg hz.1 _)
  let d : Finset (Fin m) → ℝ := qOf (fun c' => if c' = c then (1 : ℝ) else 0)
  have hd_nn : ∀ A, 0 ≤ d A := qOf_nonneg (fun c' => by split_ifs <;> norm_num)
  have hd_sum : (∑ A : Finset (Fin m), d A) = 1 :=
    qOf_sum (by simp : (∑ c' : Fin m → Fin 3, if c' = c then (1 : ℝ) else 0) = 1)
  have hd_le1 : ∀ A, d A ≤ 1 := fun A =>
    qOf_le_one (fun c' => by split_ifs <;> norm_num)
      (by simp : (∑ c' : Fin m → Fin 3, if c' = c then (1 : ℝ) else 0) = 1) A
  have hd_part : d (partOf c a) = 1 / 3 := by
    dsimp [d]
    rw [qOf_delta]
    have hb_sum : (∑ b : Fin 3,
        @ite ℝ (partOf c b = partOf c a) (Classical.propDecidable _) (1 : ℝ) 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        by_cases heq : partOf c b = partOf c a
        · exact False.elim (hb (partOf_inj (hsurj c hc) heq))
        · simp [heq]
      · intro ha_mem
        exact False.elim (ha_mem (Finset.mem_univ a))
    rw [hb_sum]
    norm_num
  let K : ℝ := ∑ A : Finset (Fin m),
    @ite ℝ (0 < qOf z A) (Classical.propDecidable _) (1 / qOf z A + |Real.log (qOf z A)|) 0
  have hK_nn : 0 ≤ K := by
    refine Finset.sum_nonneg fun A _ => ?_
    by_cases h : 0 < qOf z A
    · simp [h]; positivity
    · simp [h]
  let ε : ℝ := min (1 / 4 : ℝ) (3 * Real.exp (-(3 * K + 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := le_trans hε_le (by norm_num)
  let z' : (Fin m → Fin 3) → ℝ := fun c' => (1 - ε) * z c' + ε * (if c' = c then (1 : ℝ) else 0)
  have hz'_mem : z' ∈ lawSet H := by
    refine ⟨?_, ?_, ?_⟩
    · intro c'
      dsimp [z']
      have hz0 := hz.1 c'
      have h1ε : 0 ≤ 1 - ε := by linarith
      split_ifs <;> positivity
    · have hsum : (∑ c' : Fin m → Fin 3, z' c') =
          (1 - ε) * (∑ c', z c') + ε * (∑ c' : Fin m → Fin 3, if c' = c then (1 : ℝ) else 0) := by
        dsimp [z']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum, hz.2.1]
      simp
    · intro c' hc'
      dsimp [z']
      have hne : c' ≠ c := fun h => hc' (h ▸ hc)
      simp [hz.2.2 c' hc', hne]
  have hq'_eq : ∀ A, qOf z' A = (1 - ε) * qOf z A + ε * d A := fun A =>
    qOf_linear (1 - ε) ε z (fun c' => if c' = c then (1 : ℝ) else 0) A
  have hterm : ∀ A : Finset (Fin m),
      Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A) ≥
        @ite ℝ (A = partOf c a) (Classical.propDecidable _) (-(ε / 3) * Real.log (ε / 3))
          (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
            (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) := by
    intro A
    by_cases hA : A = partOf c a
    · simp only [hA, ↓reduceIte, hq0, Real.negMulLog_zero, sub_zero, hq'_eq, hd_part]
      have hval : (1 - ε) * 0 + ε * (1 / 3 : ℝ) = ε / 3 := by ring
      rw [hval]
      dsimp [Real.negMulLog]
      ring_nf
      exact le_rfl
    · simp only [hA, ↓reduceIte]
      by_cases hpos : 0 < qOf z A
      · simp only [hpos, ↓reduceIte]
        exact negMulLog_sub_ge_linear hpos (qOf_le_one hz.1 hz.2.1 A)
          (hd_nn A) (hd_le1 A) hε_pos hε_half (hq'_eq A)
      · simp only [hpos, ↓reduceIte]
        have hqz0 : qOf z A = 0 := le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A)
        rw [hqz0, Real.negMulLog_zero, sub_zero, hq'_eq, hqz0]
        have hval : (1 - ε) * 0 + ε * d A = ε * d A := by ring
        rw [hval]
        refine Real.negMulLog_nonneg (mul_nonneg hε_pos.le (hd_nn A)) ?_
        nlinarith [hd_le1 A]
  have hmax' : ent (qOf z') ≤ ent (qOf z) := hmax hz'_mem
  have hsum_le : ent (qOf z') - ent (qOf z) ≤ 0 := by linarith
  have hsum_ge : ent (qOf z') - ent (qOf z) ≥ -(ε / 3) * Real.log (ε / 3) - ε * K := by
    have hsub : ent (qOf z') - ent (qOf z) =
        ∑ A : Finset (Fin m), (Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A)) := by
      dsimp [ent]
      rw [← Finset.sum_sub_distrib]
    rw [hsub]
    calc ∑ A : Finset (Fin m), (Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A))
        ≥ ∑ A : Finset (Fin m),
            @ite ℝ (A = partOf c a) (Classical.propDecidable _) (-(ε / 3) * Real.log (ε / 3))
              (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) :=
          Finset.sum_le_sum fun A _ => hterm A
      _ = -(ε / 3) * Real.log (ε / 3) +
            ∑ A : Finset (Fin m),
              @ite ℝ (A = partOf c a) (Classical.propDecidable _) (0 : ℝ)
                (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                  (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) := by
          have hs : ∀ A : Finset (Fin m),
              @ite ℝ (A = partOf c a) (Classical.propDecidable _) (-(ε / 3) * Real.log (ε / 3))
                (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                  (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) =
              @ite ℝ (A = partOf c a) (Classical.propDecidable _) (-(ε / 3) * Real.log (ε / 3)) 0 +
              @ite ℝ (A = partOf c a) (Classical.propDecidable _) 0
                (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                  (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) := by
            intro A; by_cases h : A = partOf c a <;> simp [h]
          simp_rw [hs, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (partOf c a)]
          · simp
          · intro B _ hB; simp [hB]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
      _ ≥ -(ε / 3) * Real.log (ε / 3) - ε * K := by
          have hrest : ∑ A : Finset (Fin m),
              @ite ℝ (A = partOf c a) (Classical.propDecidable _) (0 : ℝ)
                (@ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                  (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0) ≥
              ∑ A : Finset (Fin m),
                @ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                  (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0 := by
            refine Finset.sum_le_sum fun A _ => ?_
            by_cases h1 : A = partOf c a
            · simp only [h1, ↓reduceIte]
              by_cases h2 : 0 < qOf z (partOf c a)
              · simp only [h2, ↓reduceIte]
                have : 0 ≤ 1 / qOf z (partOf c a) + |Real.log (qOf z (partOf c a))| := by positivity
                nlinarith
              · simp [h2]
            · simp [h1]
          have hK_eq : ∑ A : Finset (Fin m),
              @ite ℝ (0 < qOf z A) (Classical.propDecidable _)
                (-ε * (1 / qOf z A + |Real.log (qOf z A)|)) 0 = -ε * K := by
            dsimp [K]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases h : 0 < qOf z A
            · simp [h]
            · simp [h]
          linarith
  have hlog_bd : Real.log (ε / 3) ≤ -(3 * K + 1) := by
    have hε_exp : ε / 3 ≤ Real.exp (-(3 * K + 1)) := by
      have : ε ≤ 3 * Real.exp (-(3 * K + 1)) := min_le_right _ _
      linarith
    have := Real.log_le_log (by positivity) hε_exp
    rwa [Real.log_exp] at this
  have hpos_diff : 0 < -(ε / 3) * Real.log (ε / 3) - ε * K := by
    have h1 : (ε / 3) * (3 * K + 1) ≤ -(ε / 3) * Real.log (ε / 3) := by nlinarith
    linarith
  linarith

private lemma kkt_ineq {m : Nat} {H : SimpleGraph (Fin m)}
    (hsurj : ∀ c, legalOf H c → Function.Surjective c)
    {z : (Fin m → Fin 3) → ℝ} (hz : z ∈ lawSet H)
    (hmax : IsMaxOn (fun z' => ent (qOf z')) (lawSet H) z)
    {c : Fin m → Fin 3} (hc : legalOf H c) :
    -(1 / 3 : ℝ) * (∑ a : Fin 3, Real.log (qOf z (partOf c a))) ≤ ent (qOf z) := by
  have hqpos : ∀ a : Fin 3, 0 < qOf z (partOf c a) := q_part_pos hsurj hz hmax hc
  let d : Finset (Fin m) → ℝ := qOf (fun c' => if c' = c then (1 : ℝ) else 0)
  have hd_nn : ∀ A, 0 ≤ d A := qOf_nonneg (fun c' => by split_ifs <;> norm_num)
  have hd_sum : (∑ A : Finset (Fin m), d A) = 1 :=
    qOf_sum (by simp : (∑ c' : Fin m → Fin 3, if c' = c then (1 : ℝ) else 0) = 1)
  have hd_supp : ∀ A, qOf z A = 0 → d A = 0 := by
    intro A hA
    dsimp [d]
    rw [qOf_delta]
    have hb0 : ∀ b : Fin 3, partOf c b ≠ A := by
      intro b heq
      have := hqpos b
      rw [heq, hA] at this
      exact lt_irrefl 0 this
    have hsum0 : (∑ b : Fin 3,
        @ite ℝ (partOf c b = A) (Classical.propDecidable _) (1 : ℝ) 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [hb0 b]
    rw [hsum0, mul_zero]
  let S : Finset (Finset (Fin m)) :=
    @Finset.filter _ (fun A => 0 < qOf z A) (fun _ => Classical.propDecidable _) Finset.univ
  have hmem_S : ∀ {A : Finset (Fin m)}, A ∈ S ↔ 0 < qOf z A := by
    intro A; dsimp [S]; simp
  have hd_part_sum : (∑ A ∈ S, d A * (- Real.log (qOf z A))) =
      -(1 / 3 : ℝ) * (∑ a : Fin 3, Real.log (qOf z (partOf c a))) := by
    have hd_S : (∑ A ∈ S, d A * (- Real.log (qOf z A))) =
        ∑ A : Finset (Fin m), d A * (- Real.log (qOf z A)) := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro A _ hAS
      have hpos : ¬(0 < qOf z A) := fun h => hAS (hmem_S.2 h)
      have hA0 : qOf z A = 0 := le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A)
      rw [hd_supp A hA0, zero_mul]
    rw [hd_S]
    have hswap : (∑ A : Finset (Fin m), d A * (- Real.log (qOf z A))) =
        (1 / 3 : ℝ) * ∑ b : Fin 3, ∑ A : Finset (Fin m),
          @ite ℝ (partOf c b = A) (Classical.propDecidable _) (- Real.log (qOf z A)) 0 := by
      have hexp : ∀ A : Finset (Fin m), d A * (- Real.log (qOf z A)) =
          (1 / 3 : ℝ) * ∑ b : Fin 3,
            @ite ℝ (partOf c b = A) (Classical.propDecidable _) (- Real.log (qOf z A)) 0 := by
        intro A
        dsimp [d]
        rw [qOf_delta, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : partOf c b = A <;> simp [h]
      simp_rw [hexp, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ b : Fin 3,
        (∑ A : Finset (Fin m),
          @ite ℝ (partOf c b = A) (Classical.propDecidable _) (- Real.log (qOf z A)) 0) =
        - Real.log (qOf z (partOf c b)) := by
      intro b
      rw [Finset.sum_eq_single (partOf c b)]
      · simp
      · intro A _ hA
        simp [Ne.symm hA]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hinner, Finset.sum_neg_distrib]
    ring
  have hsum_diff : (∑ A ∈ S, (d A - qOf z A)) = 0 := by
    have hd_S : (∑ A ∈ S, d A) = ∑ A : Finset (Fin m), d A := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro A _ hAS
      have hpos : ¬(0 < qOf z A) := fun h => hAS (hmem_S.2 h)
      exact hd_supp A (le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A))
    have hq_S : (∑ A ∈ S, qOf z A) = ∑ A : Finset (Fin m), qOf z A := by
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro A _ hAS
      have hpos : ¬(0 < qOf z A) := fun h => hAS (hmem_S.2 h)
      exact le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A)
    rw [Finset.sum_sub_distrib, hd_S, hq_S, hd_sum, qOf_sum hz.2.1, sub_self]
  have hent_S : ent (qOf z) = ∑ A ∈ S, (- qOf z A * Real.log (qOf z A)) := by
    dsimp [ent, Real.negMulLog]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro A _ hAS
    have hpos : ¬(0 < qOf z A) := fun h => hAS (hmem_S.2 h)
    have hA0 : qOf z A = 0 := le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A)
    simp [hA0]
  let K : ℝ := ∑ A ∈ S, (d A - qOf z A) ^ 2 / qOf z A
  have hK_nn : 0 ≤ K := by
    refine Finset.sum_nonneg fun A hA => ?_
    have hpos : 0 < qOf z A := hmem_S.1 hA
    positivity
  let Δ : ℝ := -(1 / 3 : ℝ) * (∑ a : Fin 3, Real.log (qOf z (partOf c a))) - ent (qOf z)
  by_contra hΔ
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    linarith
  let ε : ℝ := min (1 / 4 : ℝ) (Δ / (2 * (K + 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  let z' : (Fin m → Fin 3) → ℝ := fun c' => (1 - ε) * z c' + ε * (if c' = c then (1 : ℝ) else 0)
  have hz'_mem : z' ∈ lawSet H := by
    refine ⟨?_, ?_, ?_⟩
    · intro c'
      dsimp [z']
      have hz0 := hz.1 c'
      have h1ε : 0 ≤ 1 - ε := by linarith
      split_ifs <;> positivity
    · have hsum : (∑ c' : Fin m → Fin 3, z' c') =
          (1 - ε) * (∑ c', z c') + ε * (∑ c' : Fin m → Fin 3, if c' = c then (1 : ℝ) else 0) := by
        dsimp [z']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum, hz.2.1]
      simp
    · intro c' hc'
      dsimp [z']
      have hne : c' ≠ c := fun h => hc' (h ▸ hc)
      simp [hz.2.2 c' hc', hne]
  have hq'_eq : ∀ A, qOf z' A = (1 - ε) * qOf z A + ε * d A := fun A =>
    qOf_linear (1 - ε) ε z (fun c' => if c' = c then (1 : ℝ) else 0) A
  have hmax' : ent (qOf z') ≤ ent (qOf z) := hmax hz'_mem
  have hsum_le : ent (qOf z') - ent (qOf z) ≤ 0 := by linarith
  have hsum_ge : ent (qOf z') - ent (qOf z) ≥ ε * Δ - ε ^ 2 * K := by
    have hsub : ent (qOf z') - ent (qOf z) =
        ∑ A ∈ S, (Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A)) := by
      dsimp [ent]
      rw [← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro A _ hAS
      have hpos : ¬(0 < qOf z A) := fun h => hAS (hmem_S.2 h)
      have hA0 : qOf z A = 0 := le_antisymm (not_lt.1 hpos) (qOf_nonneg hz.1 A)
      have hA'0 : qOf z' A = 0 := by rw [hq'_eq, hA0, hd_supp A hA0]; ring
      simp [hA0, hA'0]
    rw [hsub]
    have hterm : ∀ A ∈ S, Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A) ≥
        ε * (d A - qOf z A) * (- Real.log (qOf z A) - 1) -
          ε ^ 2 * ((d A - qOf z A) ^ 2 / qOf z A) := by
      intro A hA
      have hpos : 0 < qOf z A := hmem_S.1 hA
      have hpos' : 0 < qOf z' A := by
        rw [hq'_eq]
        have hd0 := hd_nn A
        have h1ε : 0 < 1 - ε := by linarith
        nlinarith
      exact negMulLog_sub_ge_quad hpos hpos' (hq'_eq A)
    have hge1 : ∑ A ∈ S, (Real.negMulLog (qOf z' A) - Real.negMulLog (qOf z A)) ≥
        ∑ A ∈ S, (ε * (d A - qOf z A) * (- Real.log (qOf z A) - 1) -
          ε ^ 2 * ((d A - qOf z A) ^ 2 / qOf z A)) :=
      Finset.sum_le_sum hterm
    have hcalc : ∑ A ∈ S, (ε * (d A - qOf z A) * (- Real.log (qOf z A) - 1) -
          ε ^ 2 * ((d A - qOf z A) ^ 2 / qOf z A)) = ε * Δ - ε ^ 2 * K := by
      have hexp : ∀ A ∈ S,
          ε * (d A - qOf z A) * (- Real.log (qOf z A) - 1) -
            ε ^ 2 * ((d A - qOf z A) ^ 2 / qOf z A) =
          ε * (d A * (- Real.log (qOf z A))) - ε * (- qOf z A * Real.log (qOf z A)) -
            ε * (d A - qOf z A) - ε ^ 2 * ((d A - qOf z A) ^ 2 / qOf z A) := by
        intro A _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hd_part_sum, ← hent_S, hsum_diff]
      dsimp [Δ, K]
      ring
    linarith
  have hεK : ε * K ≤ Δ / 2 := by
    have hle : ε ≤ Δ / (2 * (K + 1)) := min_le_right _ _
    have h1 : ε * (K + 1) ≤ Δ / 2 := by
      have hK1 : (0 : ℝ) < K + 1 := by linarith
      calc ε * (K + 1) ≤ (Δ / (2 * (K + 1))) * (K + 1) :=
            mul_le_mul_of_nonneg_right hle hK1.le
        _ = Δ / 2 := by field_simp [hK1.ne']
    nlinarith
  have hpos_final : 0 < ε * Δ - ε ^ 2 * K := by
    have : ε * Δ - ε ^ 2 * K = ε * (Δ - ε * K) := by ring
    rw [this]
    exact mul_pos hε_pos (by linarith)
  linarith

private noncomputable def BOf {t m : Nat} (A : Finset (Fin t × Fin m)) (i : Fin t) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun x => (i, x) ∈ A) (fun _ => Classical.propDecidable _) Finset.univ

private noncomputable def AOf {t m : Nat} (B : Fin t → Finset (Fin m)) :
    Finset (Fin t × Fin m) :=
  @Finset.filter (Fin t × Fin m) (fun p => p.2 ∈ B p.1) (fun _ => Classical.propDecidable _) Finset.univ

private noncomputable def BAEquiv (t m : Nat) :
    Finset (Fin t × Fin m) ≃ (Fin t → Finset (Fin m)) where
  toFun := BOf
  invFun := AOf
  left_inv A := by
    ext ⟨i, x⟩
    simp [BOf, AOf]
  right_inv B := by
    funext i
    ext x
    simp [BOf, AOf]

private lemma sum_prod_BOf {t m : Nat} {q : Finset (Fin m) → ℝ}
    (hq_sum : (∑ A : Finset (Fin m), q A) = 1) :
    (∑ A : Finset (Fin t × Fin m), ∏ i : Fin t, q (BOf A i)) = 1 := by
  have h1 : (∑ A : Finset (Fin t × Fin m), ∏ i : Fin t, q (BOf A i)) =
      ∑ B : Fin t → Finset (Fin m), ∏ i : Fin t, q (B i) :=
    Fintype.sum_equiv (BAEquiv t m) _ _ (fun _ => rfl)
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin t) (S : Finset (Fin m)) => q S)]
  simp [hq_sum]

private lemma upper_bound_F {m : Nat} {H : SimpleGraph (Fin m)}
    {r : ℝ} {q : Finset (Fin m) → ℝ}
    (hr1 : 1 ≤ r) (hq0 : ∀ A, 0 ≤ q A) (hq1 : (∑ A, q A) = 1)
    (hfeas : ∀ c, legalOf H c → 1 ≤ r ^ 3 * ∏ a : Fin 3, q (partOf c a))
    (t : Nat) (_ht : 0 < t) :
    ∃ F : Finset (Finset (Fin t × Fin m)),
      (∀ G : SimpleGraph (Fin t × Fin m),
        (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
        ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
         ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
           ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)) ∧
      (F.card : ℝ) ≤ r ^ t := by
  let F : Finset (Finset (Fin t × Fin m)) :=
    @Finset.filter _ (fun A => 1 ≤ r ^ t * ∏ i : Fin t, q (BOf A i))
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmem_F : ∀ {A : Finset (Fin t × Fin m)},
      A ∈ F ↔ 1 ≤ r ^ t * ∏ i : Fin t, q (BOf A i) := by
    intro A; dsimp [F]; simp
  refine ⟨F, ?_, ?_⟩
  · intro G hG
    constructor
    · rintro ⟨c, hc⟩
      let ci : Fin t → Fin m → Fin 3 := fun i x => c (i, x)
      have hci_leg : ∀ i, legalOf H (ci i) := fun i u v huv => hc (i, u) (i, v) (hG i u v huv)
      have hprod1 : (1 : ℝ) ≤ ∏ i : Fin t, (r ^ 3 * ∏ a : Fin 3, q (partOf (ci i) a)) :=
        Finset.one_le_prod₀ fun i _ => hfeas (ci i) (hci_leg i)
      have hswap : (∏ i : Fin t, (r ^ 3 * ∏ a : Fin 3, q (partOf (ci i) a))) =
          ∏ a : Fin 3, (r ^ t * ∏ i : Fin t, q (partOf (ci i) a)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        rw [Finset.prod_comm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        congr 1
        ring
      rw [hswap, Fin.prod_univ_three] at hprod1
      have hterm_nn : ∀ a : Fin 3, 0 ≤ r ^ t * ∏ i : Fin t, q (partOf (ci i) a) := fun a =>
        mul_nonneg (pow_nonneg (by linarith) t) (Finset.prod_nonneg fun i _ => hq0 _)
      have hex_a : ∃ a : Fin 3, 1 ≤ r ^ t * ∏ i : Fin t, q (partOf (ci i) a) := by
        by_contra hnone
        push Not at hnone
        have hlt0 := hnone 0
        have hlt1 := hnone 1
        have hlt2 := hnone 2
        have hp01 : (r ^ t * ∏ i : Fin t, q (partOf (ci i) 0)) *
            (r ^ t * ∏ i : Fin t, q (partOf (ci i) 1)) < 1 := by
          nlinarith [hterm_nn 0, hterm_nn 1]
        have hp012 : (r ^ t * ∏ i : Fin t, q (partOf (ci i) 0)) *
            (r ^ t * ∏ i : Fin t, q (partOf (ci i) 1)) *
            (r ^ t * ∏ i : Fin t, q (partOf (ci i) 2)) < 1 := by
          nlinarith [hterm_nn 0, hterm_nn 1, hterm_nn 2]
        linarith
      obtain ⟨a, ha⟩ := hex_a
      let A : Finset (Fin t × Fin m) := Finset.univ.filter (fun p => c p = a)
      have hB : ∀ i, BOf A i = partOf (ci i) a := by
        intro i; ext x; simp [BOf, partOf, A, ci]
      have hAF : A ∈ F := by
        rw [hmem_F]
        simpa [hB] using ha
      refine ⟨A, hAF, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hc x y hxy (hx.trans hy.symm)
      · refine ⟨fun x => if c x = a + 1 then 0 else 1, ?_⟩
        intro x hx y hy hxy
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact fin3_bicolor (c x) (c y) a hx hy (hc x y hxy)
    · rintro ⟨A, _, hIndep, b, hb⟩
      refine ⟨fun x => if x ∈ A then (2 : Fin 3) else (b x).castSucc, ?_⟩
      intro x y hxy
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact False.elim (hIndep x hx y hy hxy)
      · simp only [hx, hy, ↓reduceIte]
        exact fin3_cast_ne1 (b y)
      · simp only [hx, hy, ↓reduceIte]
        exact fin3_cast_ne2 (b x)
      · simp only [hx, hy, ↓reduceIte]
        intro heq
        exact hb x hx y hy hxy (Fin.castSucc_injective 2 heq)
  · have hrt_pos : 0 < r ^ t := pow_pos (by linarith) t
    have hsum_ge : (F.card : ℝ) * (r ^ t)⁻¹ ≤ ∑ A ∈ F, ∏ i : Fin t, q (BOf A i) := by
      have h1 : (F.card : ℝ) * (r ^ t)⁻¹ = ∑ _A ∈ F, (r ^ t)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      refine Finset.sum_le_sum fun A hA => ?_
      rw [inv_le_iff_one_le_mul₀ hrt_pos, mul_comm]
      exact hmem_F.1 hA
    have hsum_le : ∑ A ∈ F, ∏ i : Fin t, q (BOf A i) ≤
        ∑ A : Finset (Fin t × Fin m), ∏ i : Fin t, q (BOf A i) :=
      Finset.sum_le_univ_sum_of_nonneg fun A => Finset.prod_nonneg fun i _ => hq0 _
    rw [sum_prod_BOf hq1] at hsum_le
    have hmul : (F.card : ℝ) * (r ^ t)⁻¹ ≤ 1 := le_trans hsum_ge hsum_le
    calc (F.card : ℝ) = (F.card : ℝ) * (r ^ t)⁻¹ * r ^ t := by field_simp [hrt_pos.ne']
      _ ≤ 1 * r ^ t := mul_le_mul_of_nonneg_right hmul hrt_pos.le
      _ = r ^ t := one_mul _

private lemma works_covers_coloring {m t : Nat} {H : SimpleGraph (Fin m)}
    (hsurj : ∀ c, legalOf H c → Function.Surjective c)
    {F : Finset (Finset (Fin t × Fin m))}
    (hF : ∀ G : SimpleGraph (Fin t × Fin m),
      (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
      ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
       ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
         ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y))
    (ht : 0 < t) (g : Fin t → Fin m → Fin 3) (hg : ∀ i, legalOf H (g i)) :
    ∃ A ∈ F, ∃ a : Fin 3, ∀ i : Fin t, BOf A i = partOf (g i) a := by
  let G : SimpleGraph (Fin t × Fin m) :=
    { Adj := fun x y => g x.1 x.2 ≠ g y.1 y.2
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hG : ∀ i u v, H.Adj u v → G.Adj (i, u) (i, v) := fun i u v huv => hg i u v huv
  have hcol : ∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y :=
    ⟨fun x => g x.1 x.2, fun _ _ h => h⟩
  obtain ⟨A, hAF, hIndep, b, hb⟩ := (hF G hG).1 hcol
  let i0 : Fin t := ⟨0, ht⟩
  have hsurj0 : Function.Surjective (g i0) := hsurj (g i0) (hg i0)
  obtain ⟨u0, hu0⟩ := hsurj0 0
  obtain ⟨u1, hu1⟩ := hsurj0 1
  obtain ⟨u2, hu2⟩ := hsurj0 2
  let x0 : Fin t × Fin m := (i0, u0)
  let x1 : Fin t × Fin m := (i0, u1)
  let x2 : Fin t × Fin m := (i0, u2)
  have hno3 : ∀ y0 y1 y2 : Fin t × Fin m,
      y0 ∉ A → y1 ∉ A → y2 ∉ A →
      G.Adj y0 y1 → G.Adj y1 y2 → G.Adj y0 y2 → False := by
    intro y0 y1 y2 hy0 hy1 hy2 h01 h12 h02
    exact fin2_no3 (b y0) (b y1) (b y2)
      (hb y0 hy0 y1 hy1 h01) (hb y1 hy1 y2 hy2 h12) (hb y0 hy0 y2 hy2 h02)
  have hx_in : x0 ∈ A ∨ x1 ∈ A ∨ x2 ∈ A := by
    by_contra hnot
    simp only [not_or] at hnot
    exact hno3 x0 x1 x2 hnot.1 hnot.2.1 hnot.2.2
      (by simp [G, x0, x1, hu0, hu1])
      (by simp [G, x1, x2, hu1, hu2])
      (by simp [G, x0, x2, hu0, hu2])
  have hex_a : ∃ (a : Fin 3) (xa : Fin t × Fin m), xa ∈ A ∧ g xa.1 xa.2 = a := by
    rcases hx_in with h | h | h
    · exact ⟨0, x0, h, hu0⟩
    · exact ⟨1, x1, h, hu1⟩
    · exact ⟨2, x2, h, hu2⟩
  obtain ⟨a, xa, hxaA, hxa⟩ := hex_a
  obtain ⟨v1, hv1⟩ := hsurj0 (a + 1)
  obtain ⟨v2, hv2⟩ := hsurj0 (a + 2)
  let y1 : Fin t × Fin m := (i0, v1)
  let y2 : Fin t × Fin m := (i0, v2)
  have ha1 : a ≠ a + 1 := fin3_ne_add1 a
  have ha2 : a ≠ a + 2 := fin3_ne_add2 a
  have h12 : a + 1 ≠ a + 2 := fin3_add1_ne_add2 a
  have hy1A : y1 ∉ A := by
    intro hy1
    apply hIndep xa hxaA y1 hy1
    simp [G, y1, hxa, hv1, ha1]
  have hy2A : y2 ∉ A := by
    intro hy2
    apply hIndep xa hxaA y2 hy2
    simp [G, y2, hxa, hv2, ha2]
  refine ⟨A, hAF, a, ?_⟩
  intro i
  ext u
  rw [mem_partOf]
  have hB : u ∈ BOf A i ↔ (i, u) ∈ A := by simp [BOf]
  rw [hB]
  constructor
  · intro hiu
    by_contra hne
    exact hIndep xa hxaA (i, u) hiu (by simp [G, hxa]; exact Ne.symm hne)
  · intro hgu
    by_contra hnot
    exact hno3 (i, u) y1 y2 hnot hy1A hy2A
      (by simp [G, y1, hgu, hv1, ha1])
      (by simp [G, y1, y2, hv1, hv2, h12])
      (by simp [G, y2, hgu, hv2, ha2])

private lemma sum_filter_univ_ite {α : Type*} [Fintype α]
    (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) = ∑ x : α, @ite ℝ (x ∈ s) (Classical.propDecidable _) (f x) 0 := by
  have h1 : (∑ x : α, @ite ℝ (x ∈ s) (Classical.propDecidable _) (f x) 0) =
      ∑ x ∈ s, @ite ℝ (x ∈ s) (Classical.propDecidable _) (f x) 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) ?_
    intro x _ hx
    simp [hx]
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => by simp [hx]

private lemma lower_bound_price {m : Nat} {H : SimpleGraph (Fin m)}
    (hsurj : ∀ c, legalOf H c → Function.Surjective c)
    {r : ℝ} {q : Finset (Fin m) → ℝ} {z : (Fin m → Fin 3) → ℝ}
    (hr1 : 1 ≤ r) (hq0 : ∀ A, 0 ≤ q A) (hq1 : (∑ A, q A) = 1)
    (hz0 : ∀ c, 0 ≤ z c) (hz1 : (∑ c, z c) = 1) (hz_leg : ∀ c, ¬legalOf H c → z c = 0)
    (hmarg : ∀ a A,
      (∑ c : Fin m → Fin 3,
        @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) = q A)
    (hq_pos : ∀ c, legalOf H c → ∀ a, 0 < q (partOf c a))
    (hr_eq : r = Real.exp (ent q))
    (hfeas : ∀ c, legalOf H c → 1 ≤ r ^ 3 * ∏ a : Fin 3, q (partOf c a)) :
    ∀ s : ℝ, 0 < s → s < r → ∃ T : Nat, ∀ t ≥ T,
      s ^ t ≤ ((sInf {k : Nat | ∃ F : Finset (Finset (Fin t × Fin m)),
        (∀ G : SimpleGraph (Fin t × Fin m),
          (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
          ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
           ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
             ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)) ∧
        F.card = k} : Nat) : ℝ) := by
  intro s hs_pos hs_lt
  let s' : ℝ := (s + r) / 2
  have hs'_def : s' = (s + r) / 2 := rfl
  have hs'_pos : 0 < s' := by linarith
  have hss' : s < s' := by linarith
  have hs'r : s' < r := by linarith
  let d : ℝ := Real.log r - Real.log s'
  have hd_pos : 0 < d := sub_pos.2 (Real.log_lt_log hs'_pos hs'r)
  let f : Fin 3 → (Fin m → Fin 3) → ℝ := fun a c =>
    @ite ℝ (0 < q (partOf c a)) (Classical.propDecidable _)
      (-Real.log (q (partOf c a)) - Real.log r) 0
  have hf_mean : ∀ a : Fin 3, (∑ c : Fin m → Fin 3, z c * f a c) = 0 := by
    intro a
    have hsplit : (∑ c : Fin m → Fin 3, z c * f a c) =
        ∑ A : Finset (Fin m), ∑ c : Fin m → Fin 3,
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c * f a c) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      symm
      rw [Finset.sum_eq_single (partOf c a)]
      · simp
      · intro A _ hA; simp [Ne.symm hA]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsplit]
    have hA : ∀ A : Finset (Fin m),
        (∑ c : Fin m → Fin 3,
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c * f a c) 0) =
        q A * @ite ℝ (0 < q A) (Classical.propDecidable _) (-Real.log (q A) - Real.log r) 0 := by
      intro A
      have h1 : ∀ c : Fin m → Fin 3,
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c * f a c) 0 =
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0 *
            @ite ℝ (0 < q A) (Classical.propDecidable _) (-Real.log (q A) - Real.log r) 0 := by
        intro c
        by_cases hc : partOf c a = A
        · simp only [hc, ↓reduceIte]
          dsimp [f]
          rw [hc]
        · simp [hc]
      simp_rw [h1, ← Finset.sum_mul, hmarg a A]
    simp_rw [hA]
    have hlogr : Real.log r = ent q := by rw [hr_eq, Real.log_exp]
    have hent_split : (∑ A : Finset (Fin m),
        q A * @ite ℝ (0 < q A) (Classical.propDecidable _) (-Real.log (q A) - Real.log r) 0) =
        ent q - Real.log r := by
      have hexp : ∀ A : Finset (Fin m),
          q A * @ite ℝ (0 < q A) (Classical.propDecidable _) (-Real.log (q A) - Real.log r) 0 =
          Real.negMulLog (q A) - q A * Real.log r := by
        intro A
        by_cases hqA : 0 < q A
        · simp only [hqA, ↓reduceIte]; dsimp [Real.negMulLog]; ring
        · have hqA0 : q A = 0 := le_antisymm (not_lt.1 hqA) (hq0 A)
          simp [hqA0]
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
      rfl
    rw [hent_split, hlogr, sub_self]
  let V : ℝ := ∑ a : Fin 3, ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2
  have hV_bound : ∀ a : Fin 3, (∑ c : Fin m → Fin 3, z c * (f a c) ^ 2) ≤ V := fun a =>
    Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg (hz0 c) (sq_nonneg _))
      (Finset.mem_univ a)
  have hratio : 1 < s' / s := (one_lt_div hs_pos).2 hss'
  obtain ⟨T1, hT1⟩ := pow_unbounded_of_one_lt (6 : ℝ) hratio
  obtain ⟨T2, hT2⟩ := exists_nat_gt (6 * V / d ^ 2)
  let T : Nat := max 1 (max T1 T2)
  refine ⟨T, ?_⟩
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 _) ht)
  have ht1 : T1 ≤ t := le_trans (le_trans (le_max_left T1 T2) (le_max_right 1 _)) ht
  have ht2 : T2 ≤ t := le_trans (le_trans (le_max_right T1 T2) (le_max_right 1 _)) ht
  have h6s : 6 * s ^ t ≤ s' ^ t := by
    have hpow : (6 : ℝ) ≤ (s' / s) ^ t :=
      le_trans hT1.le (pow_le_pow_right₀ hratio.le ht1)
    rw [div_pow, le_div_iff₀ (pow_pos hs_pos t)] at hpow
    exact hpow
  have h6V : 6 * V ≤ (t : ℝ) * d ^ 2 := by
    have hlt : 6 * V / d ^ 2 < (t : ℝ) := lt_of_lt_of_le hT2 (Nat.cast_le.2 ht2)
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    rw [div_lt_iff₀ hd2] at hlt
    exact hlt.le
  have hne_work : {k : Nat | ∃ F : Finset (Finset (Fin t × Fin m)),
      (∀ G : SimpleGraph (Fin t × Fin m),
        (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
        ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
         ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
           ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)) ∧
      F.card = k}.Nonempty := by
    obtain ⟨F, hF_works, _⟩ := upper_bound_F hr1 hq0 hq1 hfeas t ht_pos
    exact ⟨F.card, F, hF_works, rfl⟩
  obtain ⟨F, hF_works, hF_card⟩ := Nat.sInf_mem hne_work
  rw [← hF_card]
  let Z : (Fin t → Fin m → Fin 3) → ℝ := fun g => ∏ i : Fin t, z (g i)
  have hZ_nn : ∀ g, 0 ≤ Z g := fun g => Finset.prod_nonneg fun i _ => hz0 (g i)
  have hZ_sum : (∑ g : Fin t → Fin m → Fin 3, Z g) = 1 := by
    dsimp [Z]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (c : Fin m → Fin 3) => z c)]
    simp [hz1]
  have hvar : ∀ a : Fin 3,
      (∑ g : Fin t → Fin m → Fin 3, Z g * (∑ i : Fin t, f a (g i)) ^ 2) ≤ (t : ℝ) * V := by
    intro a
    have hsq : ∀ g : Fin t → Fin m → Fin 3,
        Z g * (∑ i : Fin t, f a (g i)) ^ 2 =
        ∑ i : Fin t, ∑ j : Fin t, Z g * (f a (g i) * f a (g j)) := by
      intro g
      calc Z g * (∑ i : Fin t, f a (g i)) ^ 2
          = (Z g * ∑ i : Fin t, f a (g i)) * ∑ j : Fin t, f a (g j) := by rw [sq]; ring
        _ = (∑ i : Fin t, Z g * f a (g i)) * ∑ j : Fin t, f a (g j) := by
            congr 1; rw [Finset.mul_sum]
        _ = ∑ i : Fin t, (Z g * f a (g i)) * ∑ j : Fin t, f a (g j) := by rw [Finset.sum_mul]
        _ = ∑ i : Fin t, ∑ j : Fin t, Z g * (f a (g i) * f a (g j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap2 : (∑ i : Fin t, ∑ g : Fin t → Fin m → Fin 3,
        ∑ j : Fin t, Z g * (f a (g i) * f a (g j))) =
        ∑ i : Fin t, ∑ j : Fin t, ∑ g : Fin t → Fin m → Fin 3,
          Z g * (f a (g i) * f a (g j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap2]
    have hij : ∀ i j : Fin t,
        (∑ g : Fin t → Fin m → Fin 3, Z g * (f a (g i) * f a (g j))) =
        if i = j then ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2 else 0 := by
      intro i j
      by_cases heq : i = j
      · simp only [heq, ↓reduceIte]
        have hprod : ∀ g : Fin t → Fin m → Fin 3,
            Z g * (f a (g j) * f a (g j)) =
            ∏ k : Fin t, (if k = j then z (g k) * (f a (g k)) ^ 2 else z (g k)) := by
          intro g
          dsimp [Z]
          rw [← Finset.mul_prod_erase Finset.univ (fun k => z (g k)) (Finset.mem_univ j)]
          have her : (∏ k ∈ Finset.univ.erase j, z (g k)) =
              ∏ k ∈ Finset.univ.erase j,
                (if k = j then z (g k) * (f a (g k)) ^ 2 else z (g k)) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            simp [(Finset.mem_erase.1 hk).1]
          rw [her]
          have hmul : z (g j) * (∏ k ∈ Finset.univ.erase j,
              (if k = j then z (g k) * (f a (g k)) ^ 2 else z (g k))) *
              (f a (g j) * f a (g j)) =
              (if j = j then z (g j) * (f a (g j)) ^ 2 else z (g j)) *
              (∏ k ∈ Finset.univ.erase j,
                (if k = j then z (g k) * (f a (g k)) ^ 2 else z (g k))) := by
            simp; ring
          rw [hmul]
          exact Finset.mul_prod_erase Finset.univ
            (fun k => if k = j then z (g k) * (f a (g k)) ^ 2 else z (g k)) (Finset.mem_univ j)
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun (k : Fin t) (c : Fin m → Fin 3) =>
          if k = j then z c * (f a c) ^ 2 else z c)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : (∏ k ∈ Finset.univ.erase j,
            ∑ c : Fin m → Fin 3, if k = j then z c * (f a c) ^ 2 else z c) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          simp [hkj, hz1]
        rw [hrest, mul_one]
        simp
      · simp only [heq, ↓reduceIte]
        have hprod : ∀ g : Fin t → Fin m → Fin 3,
            Z g * (f a (g i) * f a (g j)) =
            ∏ k : Fin t, (if k = i then z (g k) * f a (g k)
              else if k = j then z (g k) * f a (g k) else z (g k)) := by
          intro g
          dsimp [Z]
          let h : Fin t → ℝ := fun k =>
            if k = i then z (g k) * f a (g k)
            else if k = j then z (g k) * f a (g k) else z (g k)
          have h1 : (∏ k : Fin t, z (g k)) =
              z (g i) * (z (g j) * ∏ k ∈ (Finset.univ.erase i).erase j, z (g k)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun k => z (g k)) (Finset.mem_univ i)]
            congr 1
            exact (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => z (g k))
              (Finset.mem_erase.2 ⟨Ne.symm heq, Finset.mem_univ j⟩)).symm
          have h2 : (∏ k : Fin t, h k) =
              h i * (h j * ∏ k ∈ (Finset.univ.erase i).erase j, h k) := by
            rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
            congr 1
            exact (Finset.mul_prod_erase (Finset.univ.erase i) h
              (Finset.mem_erase.2 ⟨Ne.symm heq, Finset.mem_univ j⟩)).symm
          have her : (∏ k ∈ (Finset.univ.erase i).erase j, h k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, z (g k) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
            have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            dsimp [h]
            simp [hki, hkj]
          rw [h1, h2, her]
          dsimp [h]
          simp [Ne.symm heq]
          ring
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun (k : Fin t) (c : Fin m → Fin 3) =>
          if k = i then z c * f a c else if k = j then z c * f a c else z c)]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hf_mean a]
    simp_rw [hij]
    have hdiag : (∑ i : Fin t, ∑ j : Fin t,
        if i = j then ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2 else 0) =
        (t : ℝ) * ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2 := by
      have hi : ∀ i : Fin t, (∑ j : Fin t,
          if i = j then ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2 else 0) =
          ∑ c : Fin m → Fin 3, z c * (f a c) ^ 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hm; exact False.elim (hm (Finset.mem_univ i))
      simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hdiag]
    exact mul_le_mul_of_nonneg_left (hV_bound a) (Nat.cast_nonneg t)
  let BAD : Fin 3 → Finset (Fin t → Fin m → Fin 3) := fun a =>
    @Finset.filter _ (fun g => (∀ i, legalOf H (g i)) ∧
      1 < s' ^ t * ∏ i : Fin t, q (partOf (g i) a))
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmem_BAD : ∀ {a : Fin 3} {g : Fin t → Fin m → Fin 3},
      g ∈ BAD a ↔ (∀ i, legalOf H (g i)) ∧ 1 < s' ^ t * ∏ i : Fin t, q (partOf (g i) a) := by
    intro a g; dsimp [BAD]; simp
  have hBAD_bound : ∀ a : Fin 3, (∑ g ∈ BAD a, Z g) ≤ 1 / 6 := by
    intro a
    have hsq_ge : ∀ g ∈ BAD a, (t : ℝ) ^ 2 * d ^ 2 ≤ (∑ i : Fin t, f a (g i)) ^ 2 := by
      intro g hg
      obtain ⟨hleg, hgt1⟩ := hmem_BAD.1 hg
      have hq_pos_i : ∀ i, 0 < q (partOf (g i) a) := fun i => hq_pos (g i) (hleg i) a
      have hprod_pos : 0 < ∏ i : Fin t, q (partOf (g i) a) :=
        Finset.prod_pos fun i _ => hq_pos_i i
      have hlog_pos : 0 < Real.log (s' ^ t * ∏ i : Fin t, q (partOf (g i) a)) :=
        Real.log_pos hgt1
      rw [Real.log_mul (pow_pos hs'_pos t).ne' hprod_pos.ne', Real.log_pow,
        Real.log_prod (fun i _ => (hq_pos_i i).ne')] at hlog_pos
      have hS_eq : (∑ i : Fin t, f a (g i)) =
          ∑ i : Fin t, (-Real.log (q (partOf (g i) a)) - Real.log r) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [f]
        simp [hq_pos_i i]
      rw [hS_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      have hneg : (t : ℝ) * d < -( -(∑ i : Fin t, Real.log (q (partOf (g i) a))) - (t : ℝ) * Real.log r ) := by
        dsimp [d]
        linarith
      have hle_neg : (t : ℝ) * d ≤ -( -(∑ i : Fin t, Real.log (q (partOf (g i) a))) - (t : ℝ) * Real.log r ) :=
        hneg.le
      have hsq1 : ((t : ℝ) * d) ^ 2 ≤
          (-( -(∑ i : Fin t, Real.log (q (partOf (g i) a))) - (t : ℝ) * Real.log r )) ^ 2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg t) hd_pos.le]
      have hsq2 : (-( -(∑ i : Fin t, Real.log (q (partOf (g i) a))) - (t : ℝ) * Real.log r )) ^ 2 =
          (-(∑ i : Fin t, Real.log (q (partOf (g i) a))) - (t : ℝ) * Real.log r) ^ 2 := by ring
      rw [← hsq2]
      linarith [show ((t : ℝ) * d) ^ 2 = (t : ℝ) ^ 2 * d ^ 2 by ring]
    have hmul_sum : ((t : ℝ) ^ 2 * d ^ 2) * ∑ g ∈ BAD a, Z g ≤
        ∑ g ∈ BAD a, Z g * (∑ i : Fin t, f a (g i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g hg => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hsq_ge g hg) (hZ_nn g)
    have hle_all : ∑ g ∈ BAD a, Z g * (∑ i : Fin t, f a (g i)) ^ 2 ≤
        ∑ g : Fin t → Fin m → Fin 3, Z g * (∑ i : Fin t, f a (g i)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun g => mul_nonneg (hZ_nn g) (sq_nonneg _)
    have hbound : ((t : ℝ) ^ 2 * d ^ 2) * ∑ g ∈ BAD a, Z g ≤ (t : ℝ) * V :=
      le_trans hmul_sum (le_trans hle_all (hvar a))
    have ht_real : (0 : ℝ) < t := Nat.cast_pos.2 ht_pos
    have htd2 : 0 < (t : ℝ) ^ 2 * d ^ 2 := by positivity
    have h6_bound : 6 * (t : ℝ) * V ≤ (t : ℝ) ^ 2 * d ^ 2 := by nlinarith
    have h6_mul : ((t : ℝ) ^ 2 * d ^ 2) * (6 * ∑ g ∈ BAD a, Z g) ≤ (t : ℝ) ^ 2 * d ^ 2 := by
      linarith
    have h6_le : 6 * ∑ g ∈ BAD a, Z g ≤ 1 := by nlinarith [htd2]
    linarith
  let GOOD : Finset (Fin t → Fin m → Fin 3) :=
    @Finset.filter _ (fun g => (∀ i, legalOf H (g i)) ∧
      ∀ a : Fin 3, s' ^ t * ∏ i : Fin t, q (partOf (g i) a) ≤ 1)
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmem_GOOD : ∀ {g : Fin t → Fin m → Fin 3},
      g ∈ GOOD ↔ (∀ i, legalOf H (g i)) ∧ ∀ a : Fin 3, s' ^ t * ∏ i : Fin t, q (partOf (g i) a) ≤ 1 := by
    intro g; dsimp [GOOD]; simp
  have hGOOD_ge : (1 / 2 : ℝ) ≤ ∑ g ∈ GOOD, Z g := by
    have hbad_sum' : (∑ a : Fin 3, ∑ g ∈ BAD a, Z g) =
        ∑ g : Fin t → Fin m → Fin 3, ∑ a : Fin 3,
          @ite ℝ (g ∈ BAD a) (Classical.propDecidable _) (Z g) 0 := by
      rw [Finset.sum_congr rfl fun a _ => sum_filter_univ_ite (BAD a) Z]
      exact Finset.sum_comm
    have hG_eq : (∑ g ∈ GOOD, Z g) =
        ∑ g : Fin t → Fin m → Fin 3, @ite ℝ (g ∈ GOOD) (Classical.propDecidable _) (Z g) 0 :=
      sum_filter_univ_ite GOOD Z
    have hsum_all : (∑ g : Fin t → Fin m → Fin 3, Z g) ≤
        ∑ g : Fin t → Fin m → Fin 3,
          (@ite ℝ (g ∈ GOOD) (Classical.propDecidable _) (Z g) 0 +
            ∑ a : Fin 3, @ite ℝ (g ∈ BAD a) (Classical.propDecidable _) (Z g) 0) := by
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg_good : g ∈ GOOD
      · simp only [hg_good, ↓reduceIte]
        have hnn : 0 ≤ ∑ a : Fin 3, @ite ℝ (g ∈ BAD a) (Classical.propDecidable _) (Z g) 0 := by
          refine Finset.sum_nonneg fun a _ => ?_
          by_cases ha : g ∈ BAD a <;> simp [ha, hZ_nn g]
        linarith
      · simp only [hg_good, ↓reduceIte, zero_add]
        by_cases hg_leg : ∀ i, legalOf H (g i)
        · have hnot_all : ¬∀ a : Fin 3, s' ^ t * ∏ i : Fin t, q (partOf (g i) a) ≤ 1 :=
            fun h => hg_good (hmem_GOOD.2 ⟨hg_leg, h⟩)
          push Not at hnot_all
          obtain ⟨a, ha⟩ := hnot_all
          have hga : g ∈ BAD a := hmem_BAD.2 ⟨hg_leg, ha⟩
          have hle_b : @ite ℝ (g ∈ BAD a) (Classical.propDecidable _) (Z g) 0 ≤
              ∑ b : Fin 3, @ite ℝ (g ∈ BAD b) (Classical.propDecidable _) (Z g) 0 :=
            Finset.single_le_sum
              (f := fun b : Fin 3 => @ite ℝ (g ∈ BAD b) (Classical.propDecidable _) (Z g) 0)
              (fun b _ => by by_cases hb : g ∈ BAD b <;> simp [hb, hZ_nn g]) (Finset.mem_univ a)
          simpa [hga] using hle_b
        · have hZ0 : Z g = 0 := by
            push Not at hg_leg
            obtain ⟨i, hi⟩ := hg_leg
            exact Finset.prod_eq_zero (Finset.mem_univ i) (hz_leg (g i) hi)
          rw [hZ0]
          refine Finset.sum_nonneg fun b _ => ?_
          by_cases hb : g ∈ BAD b <;> simp [hb]
    rw [Finset.sum_add_distrib, ← hG_eq, ← hbad_sum'] at hsum_all
    have hbad_le : ∑ a : Fin 3, ∑ g ∈ BAD a, Z g ≤ 1 / 2 := by
      rw [Fin.sum_univ_three]
      linarith [hBAD_bound 0, hBAD_bound 1, hBAD_bound 2]
    linarith [hZ_sum]
  let F_good : Finset (Finset (Fin t × Fin m)) :=
    @Finset.filter _ (fun A => s' ^ t * ∏ i : Fin t, q (BOf A i) ≤ 1)
      (fun _ => Classical.propDecidable _) F
  have hmem_F_good : ∀ {A : Finset (Fin t × Fin m)},
      A ∈ F_good ↔ A ∈ F ∧ s' ^ t * ∏ i : Fin t, q (BOf A i) ≤ 1 := by
    intro A; dsimp [F_good]; simp
  have hcover : ∀ g ∈ GOOD, ∃ A ∈ F_good, ∃ a : Fin 3, ∀ i : Fin t, BOf A i = partOf (g i) a := by
    intro g hg
    obtain ⟨hg_leg, hg_bd⟩ := hmem_GOOD.1 hg
    obtain ⟨A, hAF, a, ha⟩ := works_covers_coloring hsurj hF_works ht_pos g hg_leg
    refine ⟨A, hmem_F_good.2 ⟨hAF, ?_⟩, a, ha⟩
    have hprod : (∏ i : Fin t, q (BOf A i)) = ∏ i : Fin t, q (partOf (g i) a) :=
      Finset.prod_congr rfl fun i _ => congrArg q (ha i)
    rw [hprod]
    exact hg_bd a
  have hsum_cov : (∑ g ∈ GOOD, Z g) ≤
      ∑ A ∈ F_good, ∑ a : Fin 3, ∑ g : Fin t → Fin m → Fin 3,
        @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 := by
    have h1 : (∑ g ∈ GOOD, Z g) ≤ ∑ g ∈ GOOD, ∑ A ∈ F_good, ∑ a : Fin 3,
        @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 := by
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨A, hAF, a, ha⟩ := hcover g hg
      have ha_le : @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 ≤
          ∑ b : Fin 3,
            @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) b) (Classical.propDecidable _) (Z g) 0 :=
        Finset.single_le_sum
          (f := fun b : Fin 3 =>
            @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) b) (Classical.propDecidable _) (Z g) 0)
          (fun b _ => by by_cases hb : ∀ i : Fin t, BOf A i = partOf (g i) b <;> simp [hb, hZ_nn g])
          (Finset.mem_univ a)
      have hA_le : (∑ b : Fin 3,
            @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) b) (Classical.propDecidable _) (Z g) 0) ≤
          ∑ A' ∈ F_good, ∑ b : Fin 3,
            @ite ℝ (∀ i : Fin t, BOf A' i = partOf (g i) b) (Classical.propDecidable _) (Z g) 0 :=
        Finset.single_le_sum
          (f := fun A' : Finset (Fin t × Fin m) => ∑ b : Fin 3,
            @ite ℝ (∀ i : Fin t, BOf A' i = partOf (g i) b) (Classical.propDecidable _) (Z g) 0)
          (fun A' _ => Finset.sum_nonneg fun b _ => by
            by_cases hb : ∀ i : Fin t, BOf A' i = partOf (g i) b <;> simp [hb, hZ_nn g])
          hAF
      have hZ_eq : Z g = @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a)
          (Classical.propDecidable _) (Z g) 0 := by simp [ha]
      calc Z g = @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a)
              (Classical.propDecidable _) (Z g) 0 := hZ_eq
        _ ≤ ∑ b : Fin 3, @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) b)
              (Classical.propDecidable _) (Z g) 0 := ha_le
        _ ≤ ∑ A' ∈ F_good, ∑ b : Fin 3, @ite ℝ (∀ i : Fin t, BOf A' i = partOf (g i) b)
              (Classical.propDecidable _) (Z g) 0 := hA_le
    have h2 : (∑ g ∈ GOOD, ∑ A ∈ F_good, ∑ a : Fin 3,
          @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0) ≤
        ∑ g : Fin t → Fin m → Fin 3, ∑ A ∈ F_good, ∑ a : Fin 3,
          @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 := by
      refine Finset.sum_le_univ_sum_of_nonneg fun g =>
        Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun a _ => ?_
      by_cases hb : ∀ i : Fin t, BOf A i = partOf (g i) a <;> simp [hb, hZ_nn g]
    have h3 : (∑ g : Fin t → Fin m → Fin 3, ∑ A ∈ F_good, ∑ a : Fin 3,
          @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0) =
        ∑ A ∈ F_good, ∑ a : Fin 3, ∑ g : Fin t → Fin m → Fin 3,
          @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
    exact le_trans h1 (le_trans h2 h3.le)
  have hfactor : ∀ (A : Finset (Fin t × Fin m)) (a : Fin 3),
      (∑ g : Fin t → Fin m → Fin 3,
        @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0) =
      ∏ i : Fin t, q (BOf A i) := by
    intro A a
    have hprod : ∀ g : Fin t → Fin m → Fin 3,
        @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a) (Classical.propDecidable _) (Z g) 0 =
        ∏ i : Fin t, @ite ℝ (partOf (g i) a = BOf A i) (Classical.propDecidable _) (z (g i)) 0 := by
      intro g
      by_cases h : ∀ i : Fin t, BOf A i = partOf (g i) a
      · have hite : @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a)
            (Classical.propDecidable _) (Z g) 0 = Z g := by simp [h]
        rw [hite]
        dsimp [Z]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [(h i).symm]
      · have hite : @ite ℝ (∀ i : Fin t, BOf A i = partOf (g i) a)
            (Classical.propDecidable _) (Z g) 0 = 0 := by simp [h]
        rw [hite]
        push Not at h
        obtain ⟨i, hi⟩ := h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : Fin t) (c : Fin m → Fin 3) =>
      @ite ℝ (partOf c a = BOf A i) (Classical.propDecidable _) (z c) 0)]
    refine Finset.prod_congr rfl fun i _ => hmarg a (BOf A i)
  simp_rw [hfactor] at hsum_cov
  have hs't_pos : 0 < s' ^ t := pow_pos hs'_pos t
  have hmul_s' : (1 / 2 : ℝ) * s' ^ t ≤
      ∑ A ∈ F_good, ∑ _a : Fin 3, (s' ^ t * ∏ i : Fin t, q (BOf A i)) := by
    have h1 : (1 / 2 : ℝ) * s' ^ t ≤
        (∑ A ∈ F_good, ∑ _a : Fin 3, ∏ i : Fin t, q (BOf A i)) * s' ^ t :=
      mul_le_mul_of_nonneg_right (le_trans hGOOD_ge hsum_cov) hs't_pos.le
    rw [Finset.sum_mul] at h1
    have h2 : (∑ A ∈ F_good, (∑ _a : Fin 3, ∏ i : Fin t, q (BOf A i)) * s' ^ t) =
        ∑ A ∈ F_good, ∑ _a : Fin 3, (s' ^ t * ∏ i : Fin t, q (BOf A i)) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  have hsum_F_good : (∑ A ∈ F_good, ∑ _a : Fin 3, (s' ^ t * ∏ i : Fin t, q (BOf A i))) ≤
      3 * (F_good.card : ℝ) := by
    have h1 : (∑ A ∈ F_good, ∑ _a : Fin 3, (s' ^ t * ∏ i : Fin t, q (BOf A i))) ≤
        ∑ _A ∈ F_good, ∑ _a : Fin 3, (1 : ℝ) := by
      refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun _ _ => ?_
      exact (hmem_F_good.1 hA).2
    have h2 : (∑ _A ∈ F_good, ∑ _a : Fin 3, (1 : ℝ)) = 3 * (F_good.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hF_good_le : (F_good.card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ F)
  linarith

private theorem main_core (m : Nat) (H : SimpleGraph (Fin m))
    (hex : ∃ c : Fin m → Fin 3, legalOf H c)
    (hsurj : ∀ c : Fin m → Fin 3, legalOf H c → Function.Surjective c) :
    ∃ (r : ℝ) (q : Finset (Fin m) → ℝ) (z : (Fin m → Fin 3) → ℝ),
      (1 ≤ r ∧ (∀ A, 0 ≤ q A) ∧ (∑ A, q A) = 1 ∧
        (∀ c, legalOf H c → 1 ≤ r ^ 3 * ∏ a : Fin 3, q (partOf c a))) ∧
      ((∀ c, 0 ≤ z c) ∧ (∑ c, z c) = 1 ∧ (∀ c, ¬legalOf H c → z c = 0)) ∧
      (∀ A, 3 * q A = ∑ c : Fin m → Fin 3, ∑ a : Fin 3,
        @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) ∧
      (∀ c, 0 < z c → r ^ 3 * (∏ a : Fin 3, q (partOf c a)) = 1) ∧
      (∀ (u : ℝ) (w : Finset (Fin m) → ℝ),
        (1 ≤ u ∧ (∀ A, 0 ≤ w A) ∧ (∑ A, w A) = 1 ∧
          (∀ c, legalOf H c → 1 ≤ u ^ 3 * ∏ a : Fin 3, w (partOf c a))) → r ≤ u) ∧
      (∀ t : Nat, 0 < t → ∃ F : Finset (Finset (Fin t × Fin m)),
        (∀ G : SimpleGraph (Fin t × Fin m),
          (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
          ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
           ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
             ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)) ∧
        (F.card : ℝ) ≤ r ^ t) ∧
      (∀ s : ℝ, 0 < s → s < r → ∃ T : Nat, ∀ t ≥ T,
        s ^ t ≤ ((sInf {k : Nat | ∃ F : Finset (Finset (Fin t × Fin m)),
          (∀ G : SimpleGraph (Fin t × Fin m),
            (∀ i u v, H.Adj u v → G.Adj (i, u) (i, v)) →
            ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
             ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
               ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)) ∧
          F.card = k} : Nat) : ℝ)) := by
  have hne : (lawSet H).Nonempty := by
    obtain ⟨c0, hc0⟩ := hex
    refine ⟨fun c => if c = c0 then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro c; dsimp only; split_ifs <;> norm_num
    · simp
    · intro c hc
      have hne0 : c ≠ c0 := fun h => hc (h ▸ hc0)
      dsimp only
      simp [hne0]
  obtain ⟨z0, hz0_mem, hz0_max⟩ :=
    (isCompact_lawSet H).exists_isMaxOn hne continuous_ent_qOf.continuousOn
  let z : (Fin m → Fin 3) → ℝ := symZ z0
  have hz_mem : z ∈ lawSet H :=
    ⟨symZ_nonneg hz0_mem.1, symZ_sum hz0_mem.2.1, symZ_legal hz0_mem.2.2⟩
  have hz_max : IsMaxOn (fun z' => ent (qOf z')) (lawSet H) z := by
    intro z' hz'
    change ent (qOf z') ≤ ent (qOf (symZ z0))
    have hq_eq : qOf (symZ z0) = qOf z0 := funext (qOf_symZ z0)
    rw [hq_eq]
    exact hz0_max hz'
  let q : Finset (Fin m) → ℝ := qOf z
  let r : ℝ := Real.exp (ent q)
  have hq0 : ∀ A, 0 ≤ q A := qOf_nonneg hz_mem.1
  have hq1 : (∑ A, q A) = 1 := qOf_sum hz_mem.2.1
  have hq_le1 : ∀ A, q A ≤ 1 := qOf_le_one hz_mem.1 hz_mem.2.1
  have hr1 : 1 ≤ r := by
    have hent0 : 0 ≤ ent q := ent_nonneg hq0 hq_le1
    simpa [r] using Real.exp_le_exp.2 hent0
  have hq_pos : ∀ c, legalOf H c → ∀ a, 0 < q (partOf c a) :=
    fun c hc a => q_part_pos hsurj hz_mem hz_max hc a
  have hfeas_c : ∀ c, legalOf H c → 1 ≤ r ^ 3 * ∏ a : Fin 3, q (partOf c a) := by
    intro c hc
    have hkkt := kkt_ineq hsurj hz_mem hz_max hc
    have hlog_ge : 0 ≤ 3 * ent q + ∑ a : Fin 3, Real.log (q (partOf c a)) := by linarith
    have hexp_ge : 1 ≤ Real.exp (3 * ent q + ∑ a : Fin 3, Real.log (q (partOf c a))) := by
      simpa using Real.exp_le_exp.2 hlog_ge
    rw [Real.exp_add, show (3 : ℝ) * ent q = ((3 : ℕ) : ℝ) * ent q by norm_num,
      Real.exp_nat_mul, Real.exp_sum] at hexp_ge
    have hprod_eq : (∏ a : Fin 3, Real.exp (Real.log (q (partOf c a)))) =
        ∏ a : Fin 3, q (partOf c a) := by
      refine Finset.prod_congr rfl fun a _ => Real.exp_log (hq_pos c hc a)
    rwa [hprod_eq] at hexp_ge
  have hmarg_eq : ∀ A, 3 * q A = ∑ c : Fin m → Fin 3, ∑ a : Fin 3,
      @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0 := by
    intro A
    dsimp [q, qOf]
    ring
  have hslack : ∀ c, 0 < z c → r ^ 3 * ∏ a : Fin 3, q (partOf c a) = 1 := by
    intro c hzc
    let diff : (Fin m → Fin 3) → ℝ := fun c' =>
      @ite ℝ (0 < z c') (Classical.propDecidable _)
        (3 * ent q + ∑ a : Fin 3, Real.log (q (partOf c' a))) 0
    have hdiff_nn : ∀ c', 0 ≤ z c' * diff c' := by
      intro c'
      by_cases hpos : 0 < z c'
      · have hleg : legalOf H c' := by
          by_contra hnl
          linarith [hz_mem.2.2 c' hnl]
        have hkkt := kkt_ineq hsurj hz_mem hz_max hleg
        have hd0 : 0 ≤ diff c' := by dsimp [diff]; simp [hpos]; linarith
        exact mul_nonneg hpos.le hd0
      · have hz0' : z c' = 0 := le_antisymm (not_lt.1 hpos) (hz_mem.1 c')
        rw [hz0', zero_mul]
    have hdiff_sum : (∑ c' : Fin m → Fin 3, z c' * diff c') = 0 := by
      have hexp : ∀ c' : Fin m → Fin 3, z c' * diff c' =
          3 * ent q * z c' + z c' * ∑ a : Fin 3,
            @ite ℝ (0 < q (partOf c' a)) (Classical.propDecidable _)
              (Real.log (q (partOf c' a))) 0 := by
        intro c'
        by_cases hpos : 0 < z c'
        · have hleg : legalOf H c' := by
            by_contra hnl
            linarith [hz_mem.2.2 c' hnl]
          dsimp [diff]
          simp only [hpos, ↓reduceIte]
          have hsum_if : (∑ a : Fin 3, @ite ℝ (0 < q (partOf c' a)) (Classical.propDecidable _)
                (Real.log (q (partOf c' a))) 0) =
              ∑ a : Fin 3, Real.log (q (partOf c' a)) := by
            refine Finset.sum_congr rfl fun a _ => by simp [hq_pos c' hleg a]
          rw [hsum_if]
          ring
        · have hz0' : z c' = 0 := le_antisymm (not_lt.1 hpos) (hz_mem.1 c')
          rw [hz0']
          simp
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hz_mem.2.1, mul_one]
      have hswap : (∑ c' : Fin m → Fin 3, z c' * ∑ a : Fin 3,
            @ite ℝ (0 < q (partOf c' a)) (Classical.propDecidable _)
              (Real.log (q (partOf c' a))) 0) =
          ∑ A : Finset (Fin m), (∑ c' : Fin m → Fin 3, ∑ a : Fin 3,
            @ite ℝ (partOf c' a = A) (Classical.propDecidable _) (z c') 0) *
              @ite ℝ (0 < q A) (Classical.propDecidable _) (Real.log (q A)) 0 := by
        have h1 : ∀ c' : Fin m → Fin 3,
            z c' * (∑ a : Fin 3, @ite ℝ (0 < q (partOf c' a)) (Classical.propDecidable _)
                (Real.log (q (partOf c' a))) 0) =
            ∑ A : Finset (Fin m), ∑ a : Fin 3,
              @ite ℝ (partOf c' a = A) (Classical.propDecidable _) (z c') 0 *
                @ite ℝ (0 < q A) (Classical.propDecidable _) (Real.log (q A)) 0 := by
          intro c'
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (partOf c' a)]
          · simp
          · intro A _ hA
            simp [Ne.symm hA]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul]
      rw [hswap]
      have hq_terms : (∑ A : Finset (Fin m), (∑ c' : Fin m → Fin 3, ∑ a : Fin 3,
            @ite ℝ (partOf c' a = A) (Classical.propDecidable _) (z c') 0) *
              @ite ℝ (0 < q A) (Classical.propDecidable _) (Real.log (q A)) 0) = -3 * ent q := by
        have hexpA : ∀ A : Finset (Fin m),
            (∑ c' : Fin m → Fin 3, ∑ a : Fin 3,
              @ite ℝ (partOf c' a = A) (Classical.propDecidable _) (z c') 0) *
              @ite ℝ (0 < q A) (Classical.propDecidable _) (Real.log (q A)) 0 =
            -3 * Real.negMulLog (q A) := by
          intro A
          rw [← hmarg_eq A]
          by_cases hpos : 0 < q A
          · simp only [hpos, ↓reduceIte]; dsimp [Real.negMulLog]; ring
          · have hA0 : q A = 0 := le_antisymm (not_lt.1 hpos) (hq0 A)
            simp [hA0]
        simp_rw [hexpA, ← Finset.mul_sum]
        rfl
      rw [hq_terms]
      ring
    have hzero : z c * diff c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hdiff_nn c').1 hdiff_sum c (Finset.mem_univ c)
    have hdiff0 : diff c = 0 := (mul_eq_zero.1 hzero).resolve_left hzc.ne'
    dsimp [diff] at hdiff0
    simp only [hzc, ↓reduceIte] at hdiff0
    have hleg : legalOf H c := by
      by_contra hnl
      linarith [hz_mem.2.2 c hnl]
    have hexp_eq : Real.exp (3 * ent q + ∑ a : Fin 3, Real.log (q (partOf c a))) = 1 := by
      rw [hdiff0, Real.exp_zero]
    rw [Real.exp_add, show (3 : ℝ) * ent q = ((3 : ℕ) : ℝ) * ent q by norm_num,
      Real.exp_nat_mul, Real.exp_sum] at hexp_eq
    have hprod_eq : (∏ a : Fin 3, Real.exp (Real.log (q (partOf c a)))) =
        ∏ a : Fin 3, q (partOf c a) :=
      Finset.prod_congr rfl fun a _ => Real.exp_log (hq_pos c hleg a)
    rwa [hprod_eq] at hexp_eq
  have hopt : ∀ (u : ℝ) (w : Finset (Fin m) → ℝ),
      (1 ≤ u ∧ (∀ A, 0 ≤ w A) ∧ (∑ A, w A) = 1 ∧
      (∀ c, legalOf H c → 1 ≤ u ^ 3 * ∏ a : Fin 3, w (partOf c a))) → r ≤ u := by
    rintro u w ⟨hu1, hw0, hw1, hw_feas⟩
    have hu_pos : 0 < u := by linarith
    let S : Finset (Finset (Fin m)) :=
      @Finset.filter _ (fun A => 0 < q A) (fun _ => Classical.propDecidable _) Finset.univ
    have hmem_S : ∀ {A : Finset (Fin m)}, A ∈ S ↔ 0 < q A := by
      intro A; dsimp [S]; simp
    have hw_pos_S : ∀ A ∈ S, 0 < w A := by
      intro A hA
      have hqA : 0 < q A := hmem_S.1 hA
      have h3q : 0 < 3 * q A := by linarith
      rw [hmarg_eq A] at h3q
      have hex_ca : ∃ c : Fin m → Fin 3, ∃ a : Fin 3,
          0 < @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0 := by
        by_contra hnone
        push Not at hnone
        have hsum0 : (∑ c : Fin m → Fin 3, ∑ a : Fin 3,
            @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) ≤ 0 :=
          Finset.sum_nonpos fun c _ => Finset.sum_nonpos fun a _ => hnone c a
        linarith
      obtain ⟨c, a, hca⟩ := hex_ca
      have hca_eq : partOf c a = A ∧ 0 < z c := by
        by_cases heq : partOf c a = A
        · simp only [heq, ↓reduceIte] at hca; exact ⟨heq, hca⟩
        · simp only [heq, ↓reduceIte] at hca; exact False.elim (lt_irrefl 0 hca)
      have hleg : legalOf H c := by
        by_contra hnl
        linarith [hz_mem.2.2 c hnl]
      have hprod1 := hw_feas c hleg
      by_contra hwnp
      have hwA0 : w A = 0 := le_antisymm (not_lt.1 hwnp) (hw0 A)
      have hprod0 : u ^ 3 * ∏ b : Fin 3, w (partOf c b) = 0 := by
        have hzero : ∏ b : Fin 3, w (partOf c b) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hca_eq.1, hwA0])
        rw [hzero, mul_zero]
      linarith
    have hKL : ∑ A ∈ S, q A * Real.log (w A / q A) ≤ 0 := by
      have h1 : ∑ A ∈ S, q A * Real.log (w A / q A) ≤ ∑ A ∈ S, q A * (w A / q A - 1) := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hqA : 0 < q A := hmem_S.1 hA
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hw_pos_S A hA) hqA)) hqA.le
      have h2 : ∑ A ∈ S, q A * (w A / q A - 1) = (∑ A ∈ S, w A) - (∑ A ∈ S, q A) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hqA : q A ≠ 0 := (hmem_S.1 hA).ne'
        field_simp [hqA]
      have hq_S : (∑ A ∈ S, q A) = 1 := by
        rw [← hq1]
        exact Finset.sum_subset (Finset.subset_univ S) fun A _ hAS => by
          have hpos : ¬(0 < q A) := fun h => hAS (hmem_S.2 h)
          exact le_antisymm (not_lt.1 hpos) (hq0 A)
      have hw_S : (∑ A ∈ S, w A) ≤ 1 := by
        rw [← hw1]
        exact Finset.sum_le_univ_sum_of_nonneg hw0
      linarith
    have hlog_w_le : ∑ A ∈ S, q A * Real.log (w A) ≤ - ent q := by
      have hsplit : ∑ A ∈ S, q A * Real.log (w A / q A) =
          (∑ A ∈ S, q A * Real.log (w A)) - (∑ A ∈ S, q A * Real.log (q A)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hqA : 0 < q A := hmem_S.1 hA
        rw [Real.log_div (hw_pos_S A hA).ne' hqA.ne']
        ring
      have hent_S : ∑ A ∈ S, q A * Real.log (q A) = - ent q := by
        dsimp [ent, Real.negMulLog]
        rw [← Finset.sum_neg_distrib]
        have hsub_eq : (∑ A ∈ S, q A * Real.log (q A)) = ∑ A : Finset (Fin m), q A * Real.log (q A) := by
          refine Finset.sum_subset (Finset.subset_univ S) fun A _ hAS => ?_
          have hpos : ¬(0 < q A) := fun h => hAS (hmem_S.2 h)
          have hA0 : q A = 0 := le_antisymm (not_lt.1 hpos) (hq0 A)
          simp [hA0]
        rw [hsub_eq]
        refine Finset.sum_congr rfl fun A _ => by ring
      linarith
    have hlog_w_ge : - Real.log u ≤ ∑ A ∈ S, q A * Real.log (w A) := by
      have hfeas_sum : 0 ≤ ∑ c : Fin m → Fin 3, z c *
          @ite ℝ (0 < z c) (Classical.propDecidable _)
            (3 * Real.log u + ∑ a : Fin 3, Real.log (w (partOf c a))) 0 := by
        refine Finset.sum_nonneg fun c _ => ?_
        by_cases hpos : 0 < z c
        · simp only [hpos, ↓reduceIte]
          have hleg : legalOf H c := by
            by_contra hnl
            linarith [hz_mem.2.2 c hnl]
          have hprod1 := hw_feas c hleg
          have hw_pos_c : ∀ a : Fin 3, 0 < w (partOf c a) := by
            intro a
            by_contra hwnp
            have hw0a : w (partOf c a) = 0 := le_antisymm (not_lt.1 hwnp) (hw0 _)
            have hp0 : u ^ 3 * ∏ b : Fin 3, w (partOf c b) = 0 := by
              rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hw0a]), mul_zero]
            linarith
          have hlog_pos : 0 ≤ Real.log (u ^ 3 * ∏ a : Fin 3, w (partOf c a)) :=
            Real.log_nonneg hprod1
          rw [Real.log_mul (pow_pos hu_pos 3).ne' (Finset.prod_pos fun a _ => hw_pos_c a).ne',
            Real.log_pow, Real.log_prod fun a _ => (hw_pos_c a).ne'] at hlog_pos
          have h3 : ((3 : ℕ) : ℝ) * Real.log u = 3 * Real.log u := by norm_num
          rw [h3] at hlog_pos
          exact mul_nonneg hpos.le hlog_pos
        · have hz0' : z c = 0 := le_antisymm (not_lt.1 hpos) (hz_mem.1 c)
          rw [hz0', zero_mul]
      have hexp : ∀ c : Fin m → Fin 3,
          z c * @ite ℝ (0 < z c) (Classical.propDecidable _)
              (3 * Real.log u + ∑ a : Fin 3, Real.log (w (partOf c a))) 0 =
          3 * Real.log u * z c +
            ∑ A ∈ S, (∑ a : Fin 3, @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) *
              Real.log (w A) := by
        intro c
        by_cases hpos : 0 < z c
        · simp only [hpos, ↓reduceIte]
          have hsum_A : (∑ A ∈ S, (∑ a : Fin 3,
                @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) * Real.log (w A)) =
              z c * ∑ a : Fin 3, Real.log (w (partOf c a)) := by
            rw [Finset.mul_sum]
            have hswap : (∑ A ∈ S, (∑ a : Fin 3,
                  @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) * Real.log (w A)) =
                ∑ a : Fin 3, ∑ A ∈ S,
                  @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0 * Real.log (w A) := by
              simp_rw [Finset.sum_mul]
              exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hleg : legalOf H c := by
              by_contra hnl
              linarith [hz_mem.2.2 c hnl]
            have hmem : partOf c a ∈ S := hmem_S.2 (hq_pos c hleg a)
            rw [Finset.sum_eq_single (partOf c a)]
            · simp
            · intro A _ hne
              simp [Ne.symm hne]
            · intro hm; exact False.elim (hm hmem)
          rw [hsum_A]
          ring
        · have hz0' : z c = 0 := le_antisymm (not_lt.1 hpos) (hz_mem.1 c)
          rw [hz0']
          simp
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hz_mem.2.1, mul_one] at hfeas_sum
      rw [Finset.sum_comm] at hfeas_sum
      have hmarg_S : (∑ A ∈ S, ∑ c : Fin m → Fin 3,
            (∑ a : Fin 3, @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) * Real.log (w A)) =
          3 * ∑ A ∈ S, q A * Real.log (w A) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_mul, ← hmarg_eq A]
        ring
      rw [hmarg_S] at hfeas_sum
      linarith
    have hent_le : ent q ≤ Real.log u := by linarith
    have hexp_le : r ≤ Real.exp (Real.log u) := by
      dsimp [r]
      exact Real.exp_le_exp.2 hent_le
    rwa [Real.exp_log hu_pos] at hexp_le
  refine ⟨r, q, z, ⟨hr1, hq0, hq1, hfeas_c⟩, ⟨hz_mem.1, hz_mem.2.1, hz_mem.2.2⟩,
    hmarg_eq, hslack, hopt, ?_, ?_⟩
  · intro t ht
    exact upper_bound_F hr1 hq0 hq1 hfeas_c t ht
  · have hmarg_z : ∀ a A,
        (∑ c : Fin m → Fin 3,
          @ite ℝ (partOf c a = A) (Classical.propDecidable _) (z c) 0) = q A :=
      fun a A => marginal_symZ z0 a A
    exact lower_bound_price hsurj hr1 hq0 hq1 hz_mem.1 hz_mem.2.1 hz_mem.2.2
      hmarg_z hq_pos rfl hfeas_c

private theorem main : (letI : ∀ s : Prop, Decidable s := Classical.propDecidable
∀ (m : Nat) (H : SimpleGraph (Fin m)),
  let C := Fin m → Fin 3
  let legal := fun (c : C) => ∀ x y, H.Adj x y → c x ≠ c y
  let part := fun (c : C) (a : Fin 3) => Finset.univ.filter (fun x => c x = a)
  let law := fun (z : C → ℝ) =>
    (∀ c, 0 ≤ z c) ∧ (∑ c, z c) = 1 ∧ (∀ c, ¬legal c → z c = 0)
  let feasible := fun (r : ℝ) (q : Finset (Fin m) → ℝ) =>
    1 ≤ r ∧ (∀ A, 0 ≤ q A) ∧ (∑ A, q A) = 1 ∧
    (∀ c, legal c → 1 ≤ r^3 * ∏ a : Fin 3, q (part c a))
  let works := fun (t : Nat) (F : Finset (Finset (Fin t × Fin m))) =>
    ∀ G : SimpleGraph (Fin t × Fin m),
      (∀ i u v, H.Adj u v → G.Adj (i,u) (i,v)) →
      ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
       ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
         ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)
  let price := fun (t : Nat) => sInf {k : Nat | ∃ F, works t F ∧ F.card = k}
  (∃ c, legal c) → (∀ c, legal c → Function.Surjective c) →
  ∃ (r : ℝ) (q : Finset (Fin m) → ℝ) (z : C → ℝ),
    feasible r q ∧ law z ∧
    (∀ A, 3 * q A = ∑ c : C, ∑ a : Fin 3, if part c a = A then z c else 0) ∧
    (∀ c, 0 < z c → r^3 * (∏ a : Fin 3, q (part c a)) = 1) ∧
    (∀ u w, feasible u w → r ≤ u) ∧
    (∀ t : Nat, 0 < t → ∃ F, works t F ∧ (F.card : ℝ) ≤ r^t) ∧
    (∀ s : ℝ, 0 < s → s < r → ∃ T : Nat, ∀ t ≥ T, s^t ≤ (price t : ℝ))) := by
  intro m H
  dsimp only
  intro hex hsurj
  obtain ⟨r, q, z, ⟨hr1, hq0, hq1, hfeas⟩, ⟨hz0, hz1, hz_leg⟩,
    hmarg, hslack, hopt, hub, hlb⟩ := main_core m H hex hsurj
  have hpart : ∀ (c : Fin m → Fin 3) (a : Fin 3)
      (ft : Fintype (Fin m)) (dp : ∀ x : Fin m, Decidable (c x = a)),
      @Finset.filter (Fin m) (fun x => c x = a) dp (@Finset.univ (Fin m) ft) = partOf c a := by
    intro c a ft dp
    ext x
    simp [partOf]
  have hsumC : ∀ (ft1 ft2 : Fintype (Fin m → Fin 3)) (f1 f2 : (Fin m → Fin 3) → ℝ),
      (∀ c, f1 c = f2 c) →
      @Finset.sum (Fin m → Fin 3) ℝ _ (@Finset.univ _ ft1) f1 =
        @Finset.sum (Fin m → Fin 3) ℝ _ (@Finset.univ _ ft2) f2 := by
    intro ft1 ft2 f1 f2 hf
    rw [Subsingleton.elim ft1 ft2]
    exact Finset.sum_congr rfl fun c _ => hf c
  refine ⟨r, q, z, ⟨hr1, hq0, ?_, ?_⟩, ⟨hz0, ?_, hz_leg⟩, ?_, ?_, ?_, hub, hlb⟩
  · convert hq1
  · intro c hc
    have hprod : (∏ a : Fin 3, q (@Finset.filter (Fin m) (fun x => c x = a)
        (fun x => Classical.propDecidable (c x = a)) (@Finset.univ (Fin m) _))) =
        ∏ a : Fin 3, q (partOf c a) :=
      Finset.prod_congr rfl fun a _ => congrArg q (hpart c a _ _)
    rw [hprod]
    exact hfeas c hc
  · convert hz1
  · intro A
    rw [hmarg A]
    refine hsumC _ _ _ _ fun c => Finset.sum_congr rfl fun a _ => ?_
    have heq : (@Finset.filter (Fin m) (fun x => c x = a)
        (fun x => Classical.propDecidable (c x = a)) (@Finset.univ (Fin m) _)) = partOf c a :=
      hpart c a _ _
    by_cases h : partOf c a = A
    · simp [heq, h]
    · simp [heq, h]
  · intro c hc
    have hprod : (∏ a : Fin 3, q (@Finset.filter (Fin m) (fun x => c x = a)
        (fun x => Classical.propDecidable (c x = a)) (@Finset.univ (Fin m) _))) =
        ∏ a : Fin 3, q (partOf c a) :=
      Finset.prod_congr rfl fun a _ => congrArg q (hpart c a _ _)
    rw [hprod]
    exact hslack c hc
  · intro u w ⟨hu1, hw0, hw1, hw_feas⟩
    refine hopt u w ⟨hu1, hw0, ?_, ?_⟩
    · convert hw1
    · intro c hc
      have hw' := hw_feas c hc
      have hprod : (∏ a : Fin 3, w (@Finset.filter (Fin m) (fun x => c x = a)
          (fun x => Classical.propDecidable (c x = a)) (@Finset.univ (Fin m) _))) =
          ∏ a : Fin 3, w (partOf c a) :=
        Finset.prod_congr rfl fun a _ => congrArg w (hpart c a _ _)
      rw [← hprod]
      exact hw'

end PEqualNP.Outside.L_meta_61219

theorem PEqualNP.Outside.L_meta_61219 : (letI : ∀ s : Prop, Decidable s := Classical.propDecidable
∀ (m : Nat) (H : SimpleGraph (Fin m)),
  let C := Fin m → Fin 3
  let legal := fun (c : C) => ∀ x y, H.Adj x y → c x ≠ c y
  let part := fun (c : C) (a : Fin 3) => Finset.univ.filter (fun x => c x = a)
  let law := fun (z : C → ℝ) =>
    (∀ c, 0 ≤ z c) ∧ (∑ c, z c) = 1 ∧ (∀ c, ¬legal c → z c = 0)
  let feasible := fun (r : ℝ) (q : Finset (Fin m) → ℝ) =>
    1 ≤ r ∧ (∀ A, 0 ≤ q A) ∧ (∑ A, q A) = 1 ∧
    (∀ c, legal c → 1 ≤ r^3 * ∏ a : Fin 3, q (part c a))
  let works := fun (t : Nat) (F : Finset (Finset (Fin t × Fin m))) =>
    ∀ G : SimpleGraph (Fin t × Fin m),
      (∀ i u v, H.Adj u v → G.Adj (i,u) (i,v)) →
      ((∃ c : (Fin t × Fin m) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) ↔
       ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
         ∃ b : (Fin t × Fin m) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)
  let price := fun (t : Nat) => sInf {k : Nat | ∃ F, works t F ∧ F.card = k}
  (∃ c, legal c) → (∀ c, legal c → Function.Surjective c) →
  ∃ (r : ℝ) (q : Finset (Fin m) → ℝ) (z : C → ℝ),
    feasible r q ∧ law z ∧
    (∀ A, 3 * q A = ∑ c : C, ∑ a : Fin 3, if part c a = A then z c else 0) ∧
    (∀ c, 0 < z c → r^3 * (∏ a : Fin 3, q (part c a)) = 1) ∧
    (∀ u w, feasible u w → r ≤ u) ∧
    (∀ t : Nat, 0 < t → ∃ F, works t F ∧ (F.card : ℝ) ≤ r^t) ∧
    (∀ s : ℝ, 0 < s → s < r → ∃ T : Nat, ∀ t ≥ T, s^t ≤ (price t : ℝ))) := by
  exact PEqualNP.Outside.L_meta_61219.main
