import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1621

private abbrev Port (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z) × Bool)

private abbrev Pair (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z))

private abbrev Mid (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z) × Bool × {j : Fin d // j ∈ Z})

private abbrev Vert (d : Nat) (a : Finset (Fin d) → Nat) :=
  Fin d ⊕ Port d a ⊕ Mid d a

private def Mval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  ∑ Z : Finset (Fin d), a Z

private def priceFn (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) : Nat :=
  2 * (∑ Z : Finset (Fin d), if j ∈ Z then a Z else 0)

private def Wval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  ∑ j : Fin d, priceFn d a j

private def Nval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  d + 2 * Mval d a + Wval d a

private def fiberFn (d : Nat) (a : Finset (Fin d) → Nat) (R U : Finset (Fin d)) : Nat :=
  ∑ Z : Finset (Fin d), if Z ∩ R = U then a Z else 0

private def coverPred {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def bipPred {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

private def framePred {d n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
    (R U : Finset (Fin d)) (T S : Finset (Fin n)) : Prop :=
  bipPred G T S ∧ (∀ j, s j ∉ T ↔ j ∈ R) ∧ (∀ j ∈ R, s j ∈ S ↔ j ∈ U)

private theorem card_pair (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Pair d a) = Mval d a := by
  rw [Fintype.card_sigma]
  simp [Mval]

private theorem card_port (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Port d a) = 2 * Mval d a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Mval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  omega

private theorem Wval_eq_sum_Z (d : Nat) (a : Finset (Fin d) → Nat) :
    Wval d a = ∑ Z : Finset (Fin d), a Z * (2 * Z.card) := by
  unfold Wval priceFn
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have h1 : (∑ j : Fin d, if j ∈ Z then a Z else 0) = Z.card * a Z := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  rw [h1, Nat.mul_comm Z.card (a Z), ← Nat.mul_assoc, Nat.mul_comm 2 (a Z), Nat.mul_assoc]

private theorem card_mid (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Mid d a) = Wval d a := by
  rw [Fintype.card_sigma, Wval_eq_sum_Z]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]

private theorem card_vert (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Vert d a) = Nval d a := by
  unfold Nval
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_port, card_mid]
  omega

private def mkEdge {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private theorem mkEdge_lt {n : Nat} {u v : Fin n} (h : u ≠ v) :
    (mkEdge u v).1 < (mkEdge u v).2 := by
  unfold mkEdge
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (le_of_not_gt hlt) h.symm

private theorem mkEdge_sym {n : Nat} {u v : Fin n} (P : Fin n → Fin n → Prop)
    (hsym : ∀ x y, P x y → P y x) (h : P (mkEdge u v).1 (mkEdge u v).2) : P u v := by
  unfold mkEdge at h
  split_ifs at h
  · exact h
  · exact hsym _ _ h

private theorem mkEdge_intro {n : Nat} {u v : Fin n} (P : Fin n → Fin n → Prop)
    (h1 : P u v) (h2 : P v u) : P (mkEdge u v).1 (mkEdge u v).2 := by
  unfold mkEdge
  split_ifs
  · exact h1
  · exact h2

private noncomputable def eV (d : Nat) (a : Finset (Fin d) → Nat) : Vert d a ≃ Fin (Nval d a) :=
  Fintype.equivFinOfCardEq (card_vert d a)

private noncomputable def sOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) : Fin (Nval d a) :=
  eV d a (Sum.inl j)

private noncomputable def pOf (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) : Fin (Nval d a) :=
  eV d a (Sum.inr (Sum.inl i))

private noncomputable def mOf (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) : Fin (Nval d a) :=
  eV d a (Sum.inr (Sum.inr r))

private def wVert (d : Nat) (a : Finset (Fin d) → Nat) : Vert d a → Nat
  | Sum.inl j => priceFn d a j
  | Sum.inr _ => 1

private noncomputable def wOf (d : Nat) (a : Finset (Fin d) → Nat) (v : Fin (Nval d a)) : Nat :=
  wVert d a ((eV d a).symm v)

private noncomputable def GOf (d : Nat) (a : Finset (Fin d) → Nat) :
    Finset (Fin (Nval d a) × Fin (Nval d a)) :=
  (Finset.univ.image (fun x : Pair d a =>
    mkEdge (pOf d a ⟨x.1, x.2, false⟩) (pOf d a ⟨x.1, x.2, true⟩))) ∪
  ((Finset.univ.filter (fun x : Fin d × Port d a => x.1 ∉ x.2.1)).image
    (fun x => mkEdge (sOf d a x.1) (pOf d a x.2))) ∪
  (Finset.univ.image (fun r : Mid d a => mkEdge (sOf d a r.2.2.2.1) (mOf d a r))) ∪
  (Finset.univ.image (fun r : Mid d a => mkEdge (mOf d a r) (pOf d a ⟨r.1, r.2.1, r.2.2.1⟩)))

private theorem sOf_inj (d : Nat) (a : Finset (Fin d) → Nat) : Function.Injective (sOf d a) := by
  intro j1 j2 h
  exact Sum.inl.inj ((eV d a).injective h)

private theorem pOf_inj (d : Nat) (a : Finset (Fin d) → Nat) : Function.Injective (pOf d a) := by
  intro i1 i2 h
  exact Sum.inl.inj (Sum.inr.inj ((eV d a).injective h))

private theorem sOf_ne_pOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) (i : Port d a) :
    sOf d a j ≠ pOf d a i := by
  intro h
  cases (eV d a).injective h

private theorem sOf_ne_mOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) (r : Mid d a) :
    sOf d a j ≠ mOf d a r := by
  intro h
  cases (eV d a).injective h

private theorem mOf_ne_pOf (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) (i : Port d a) :
    mOf d a r ≠ pOf d a i := by
  intro h
  cases Sum.inr.inj ((eV d a).injective h)

private theorem pOf_pair_ne (d : Nat) (a : Finset (Fin d) → Nat) (x : Pair d a) :
    pOf d a ⟨x.1, x.2, false⟩ ≠ pOf d a ⟨x.1, x.2, true⟩ := by
  intro h
  have h1 := pOf_inj d a h
  have h2 : (x.2, false) = (x.2, true) := eq_of_heq (Sigma.ext_iff.mp h1).2
  cases congrArg Prod.snd h2

private theorem GOf_lt (d : Nat) (a : Finset (Fin d) → Nat) :
    ∀ e ∈ GOf d a, e.1 < e.2 := by
  intro e he
  simp only [GOf, Finset.mem_union] at he
  rcases he with (((he | he) | he) | he)
  · rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact mkEdge_lt (pOf_pair_ne d a x)
  · rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact mkEdge_lt (sOf_ne_pOf d a x.1 x.2)
  · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact mkEdge_lt (sOf_ne_mOf d a r.2.2.2.1 r)
  · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact mkEdge_lt (mOf_ne_pOf d a r ⟨r.1, r.2.1, r.2.2.1⟩)

private theorem mem_GOf_pair {d : Nat} {a : Finset (Fin d) → Nat} (x : Pair d a) :
    mkEdge (pOf d a ⟨x.1, x.2, false⟩) (pOf d a ⟨x.1, x.2, true⟩) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ x))))

private theorem mem_GOf_abs {d : Nat} {a : Finset (Fin d) → Nat}
    (j : Fin d) (i : Port d a) (hj : j ∉ i.1) :
    mkEdge (sOf d a j) (pOf d a i) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  refine Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(j, i), ?_, rfl⟩)))
  simp [hj]

private theorem mem_GOf_selMid {d : Nat} {a : Finset (Fin d) → Nat} (r : Mid d a) :
    mkEdge (sOf d a r.2.2.2.1) (mOf d a r) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ r)))

private theorem mem_GOf_midPort {d : Nat} {a : Finset (Fin d) → Nat} (r : Mid d a) :
    mkEdge (mOf d a r) (pOf d a ⟨r.1, r.2.1, r.2.2.1⟩) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ r))

private theorem pOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) :
    pOf d a i ∉ Finset.univ.image (sOf d a) := by
  intro hi
  rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
  exact sOf_ne_pOf d a j i hj

private theorem mOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) :
    mOf d a r ∉ Finset.univ.image (sOf d a) := by
  intro hr
  rcases Finset.mem_image.mp hr with ⟨j, _, hj⟩
  exact sOf_ne_mOf d a j r hj

private theorem wOf_s (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) :
    wOf d a (sOf d a j) = priceFn d a j := by
  simp [wOf, sOf, wVert]

private theorem wOf_p (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) :
    wOf d a (pOf d a i) = 1 := by
  simp [wOf, pOf, wVert]

private theorem wOf_m (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) :
    wOf d a (mOf d a r) = 1 := by
  simp [wOf, mOf, wVert]

private theorem wOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (v : Fin (Nval d a))
    (hv : v ∉ Finset.univ.image (sOf d a)) : wOf d a v = 1 := by
  obtain ⟨u, rfl⟩ := (eV d a).surjective v
  rcases u with j | (i | r)
  · exfalso
    exact hv (Finset.mem_image_of_mem (sOf d a) (Finset.mem_univ j))
  · exact wOf_p d a i
  · exact wOf_m d a r

private theorem sum_vert_split {d : Nat} {a : Finset (Fin d) → Nat} (F : Fin (Nval d a) → Nat) :
    (∑ v : Fin (Nval d a), F v) =
      (∑ j : Fin d, F (sOf d a j)) + (∑ i : Port d a, F (pOf d a i)) +
      (∑ r : Mid d a, F (mOf d a r)) := by
  rw [← Equiv.sum_comp (eV d a) F, Fintype.sum_sum_type, Fintype.sum_sum_type, Nat.add_assoc]
  rfl

private theorem sum_port_by_pair {d : Nat} {a : Finset (Fin d) → Nat} (g : Port d a → Nat) :
    (∑ i : Port d a, g i) =
      ∑ x : Pair d a, (g ⟨x.1, x.2, false⟩ + g ⟨x.1, x.2, true⟩) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, Nat.add_comm]

private theorem sum_mid_by_pair {d : Nat} {a : Finset (Fin d) → Nat} (g : Mid d a → Nat) :
    (∑ r : Mid d a, g r) =
      ∑ x : Pair d a,
        ((∑ j : {j : Fin d // j ∈ x.1}, g ⟨x.1, x.2, false, j⟩) +
         (∑ j : {j : Fin d // j ∈ x.1}, g ⟨x.1, x.2, true, j⟩)) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Nat.add_comm]

private theorem sum_mid_by_sel {d : Nat} {a : Finset (Fin d) → Nat} (f : Fin d → Nat) :
    (∑ r : Mid d a, f r.2.2.2.1) = ∑ j : Fin d, priceFn d a j * f j := by
  rw [sum_mid_by_pair]
  have h1 : ∀ x : Pair d a,
      ((∑ j : {j : Fin d // j ∈ x.1}, f j.1) + (∑ j : {j : Fin d // j ∈ x.1}, f j.1)) =
      2 * ∑ j : Fin d, if j ∈ x.1 then f j else 0 := by
    intro x
    have hsub : (∑ j : {j : Fin d // j ∈ x.1}, f j.1) =
        ∑ j : Fin d, if j ∈ x.1 then f j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_coe_sort x.1 f
    rw [hsub]
    omega
  simp_rw [h1]
  rw [Fintype.sum_sigma]
  have h2 : ∀ Z : Finset (Fin d),
      (∑ _ : Fin (a Z), 2 * ∑ j : Fin d, if j ∈ Z then f j else 0) =
      ∑ j : Fin d, 2 * ((if j ∈ Z then a Z else 0) * f j) := by
    intro Z
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Nat.mul_assoc, Nat.mul_comm (a Z) 2,
      Nat.mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold priceFn
  rw [Nat.mul_assoc, Finset.sum_mul, Finset.mul_sum]

private theorem sum_sel_mem_eq_mid {d : Nat} {a : Finset (Fin d) → Nat} (A : Finset (Fin d)) :
    (∑ j : Fin d, if j ∈ A then priceFn d a j else 0) =
      ∑ x : Pair d a, 2 * (x.1 ∩ A).card := by
  have h := sum_mid_by_sel (d := d) (a := a) (fun j => if j ∈ A then 1 else 0)
  have hlhs : (∑ j : Fin d, priceFn d a j * (if j ∈ A then 1 else 0)) =
      ∑ j : Fin d, if j ∈ A then priceFn d a j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [← hlhs, ← h, sum_mid_by_pair]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsub : (∑ j : {j : Fin d // j ∈ x.1}, if j.1 ∈ A then (1 : Nat) else 0) =
      (x.1 ∩ A).card := by
    rw [Finset.sum_coe_sort x.1 (fun j => if j ∈ A then (1 : Nat) else 0),
      Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  rw [hsub]
  omega

private theorem sum_wOf (d : Nat) (a : Finset (Fin d) → Nat) :
    (∑ v : Fin (Nval d a), wOf d a v) = 2 * (Wval d a + Mval d a) := by
  rw [sum_vert_split]
  simp_rw [wOf_s, wOf_p, wOf_m]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, card_port,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, card_mid]
  unfold Wval
  omega

private theorem lp_bound (d : Nat) (a : Finset (Fin d) → Nat) (y : Fin (Nval d a) → Fin 3)
    (hy : ∀ e ∈ GOf d a, 2 ≤ (y e.1).val + (y e.2).val) :
    2 * (Wval d a + Mval d a) ≤ ∑ v : Fin (Nval d a), wOf d a v * (y v).val := by
  have h1 : 2 * Mval d a ≤ ∑ i : Port d a, (y (pOf d a i)).val := by
    rw [sum_port_by_pair]
    have hle : (∑ _ : Pair d a, 2) ≤
        ∑ x : Pair d a, ((y (pOf d a ⟨x.1, x.2, false⟩)).val + (y (pOf d a ⟨x.1, x.2, true⟩)).val) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact mkEdge_sym (fun u v => 2 ≤ (y u).val + (y v).val) (fun _ _ h => by omega)
        (hy _ (mem_GOf_pair x))
    rw [Finset.sum_const, Finset.card_univ, card_pair, smul_eq_mul] at hle
    omega
  have h2 : 2 * Wval d a ≤
      (∑ j : Fin d, priceFn d a j * (y (sOf d a j)).val) + (∑ r : Mid d a, (y (mOf d a r)).val) := by
    have hle : (∑ _ : Mid d a, 2) ≤
        ∑ r : Mid d a, ((y (sOf d a r.2.2.2.1)).val + (y (mOf d a r)).val) := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mkEdge_sym (fun u v => 2 ≤ (y u).val + (y v).val) (fun _ _ h => by omega)
        (hy _ (mem_GOf_selMid r))
    rw [Finset.sum_const, Finset.card_univ, card_mid, smul_eq_mul, Finset.sum_add_distrib] at hle
    rw [sum_mid_by_sel (d := d) (a := a) (fun j => (y (sOf d a j)).val)] at hle
    omega
  rw [sum_vert_split]
  simp_rw [wOf_s, wOf_p, wOf_m, Nat.one_mul]
  omega

private theorem cover_lb {d : Nat} {a : Finset (Fin d) → Nat}
    (A : Finset (Fin d)) (Q : Finset (Port d a)) (B : Nat)
    (C : Finset (Fin (Nval d a)))
    (hcov : coverPred (GOf d a) C)
    (hsC : ∀ j, sOf d a j ∉ C ↔ j ∈ A)
    (hQC : ∀ i ∈ Q, pOf d a i ∈ C)
    (hCB : C.sum (wOf d a) ≤ B) :
    Wval d a + 2 * Mval d a ≤
      B + (Finset.univ.filter (fun t : Fin (a A) =>
        (⟨A, t, false⟩ : Port d a) ∉ Q ∨ (⟨A, t, true⟩ : Port d a) ∉ Q)).card := by
  let isFree : Pair d a → Prop := fun x =>
    x.1 = A ∧ (⟨x.1, x.2, false⟩ ∉ Q ∨ ⟨x.1, x.2, true⟩ ∉ Q)
  have hfree_sum : (Finset.univ.filter (fun t : Fin (a A) =>
        (⟨A, t, false⟩ : Port d a) ∉ Q ∨ (⟨A, t, true⟩ : Port d a) ∉ Q)).card =
      ∑ x : Pair d a, if isFree x then 1 else 0 := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single A]
    · simp only [isFree, true_and]
      rw [Finset.sum_boole, Nat.cast_id]
    · intro Z _ hZA
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [isFree, hZA]
    · intro h
      exact absurd (Finset.mem_univ A) h
  have hCsum : C.sum (wOf d a) = ∑ v : Fin (Nval d a), if v ∈ C then wOf d a v else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hCsum, sum_vert_split] at hCB
  simp_rw [wOf_s, wOf_p, wOf_m] at hCB
  have hsel_part : (∑ j : Fin d, if sOf d a j ∈ C then priceFn d a j else 0) +
      (∑ x : Pair d a, 2 * (x.1 ∩ A).card) = Wval d a := by
    rw [← sum_sel_mem_eq_mid A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A
    · have hnot : sOf d a j ∉ C := (hsC j).mpr hj
      simp [hj, hnot]
    · have hmem : sOf d a j ∈ C := by
        by_contra hnot
        exact hj ((hsC j).mp hnot)
      simp [hj, hmem]
  rw [sum_port_by_pair, sum_mid_by_pair] at hCB
  simp only [Finset.sum_add_distrib] at hCB
  have hpair_lb : ∀ x : Pair d a,
      2 * (x.1 ∩ A).card + 2 ≤
        (if pOf d a ⟨x.1, x.2, false⟩ ∈ C then 1 else 0) +
        (if pOf d a ⟨x.1, x.2, true⟩ ∈ C then 1 else 0) +
        ((∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, false, j⟩ ∈ C then 1 else 0) +
         (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, true, j⟩ ∈ C then 1 else 0)) +
        (if isFree x then 1 else 0) := by
    intro x
    have hmid_inA : ∀ (b : Bool) (j : {j : Fin d // j ∈ x.1}), j.1 ∈ A →
        mOf d a ⟨x.1, x.2, b, j⟩ ∈ C := by
      intro b j hjA
      have hcov_e := mkEdge_sym (fun u v => u ∈ C ∨ v ∈ C) (fun _ _ h => h.symm)
        (hcov _ (mem_GOf_selMid ⟨x.1, x.2, b, j⟩))
      rcases hcov_e with h1 | h2
      · exact absurd h1 ((hsC j.1).mpr hjA)
      · exact h2
    have hmid_lb : ∀ b : Bool,
        (x.1 ∩ A).card ≤
          ∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ C then 1 else 0 := by
      intro b
      have hcard : (x.1 ∩ A).card =
          ∑ j : {j : Fin d // j ∈ x.1}, if j.1 ∈ A then 1 else 0 := by
        rw [Finset.sum_coe_sort x.1 (fun j => if j ∈ A then (1 : Nat) else 0),
          Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      rw [hcard]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_refl 1
      · exact absurd (hmid_inA b j h1) h2
      · exact Nat.zero_le _
      · exact le_refl 0
    have hmid_extra : ∀ (b : Bool) (j0 : {j : Fin d // j ∈ x.1}), j0.1 ∉ A →
        pOf d a ⟨x.1, x.2, b⟩ ∉ C →
        (x.1 ∩ A).card + 1 ≤
          ∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ C then 1 else 0 := by
      intro b j0 hj0 hpnot
      have hm0 : mOf d a ⟨x.1, x.2, b, j0⟩ ∈ C := by
        have hcov_e := mkEdge_sym (fun u v => u ∈ C ∨ v ∈ C) (fun _ _ h => h.symm)
          (hcov _ (mem_GOf_midPort ⟨x.1, x.2, b, j0⟩))
        rcases hcov_e with h1 | h2
        · exact h1
        · exact absurd h2 hpnot
      have hcard : (x.1 ∩ A).card + 1 =
          ∑ j : {j : Fin d // j ∈ x.1}, if (j.1 ∈ A ∨ j = j0) then 1 else 0 := by
        have hsplit : ∀ j : {j : Fin d // j ∈ x.1},
            (if (j.1 ∈ A ∨ j = j0) then (1 : Nat) else 0) =
            (if j.1 ∈ A then 1 else 0) + (if j = j0 then 1 else 0) := by
          intro j
          by_cases hj : j = j0
          · subst hj; simp [hj0]
          · simp [hj]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        rw [Finset.sum_coe_sort x.1 (fun j => if j ∈ A then (1 : Nat) else 0),
          Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      rw [hcard]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_refl 1
      · rcases h1 with hA | rfl
        · exact absurd (hmid_inA b j hA) h2
        · exact absurd hm0 h2
      · exact Nat.zero_le _
      · exact le_refl 0
    have hp_or : pOf d a ⟨x.1, x.2, false⟩ ∈ C ∨ pOf d a ⟨x.1, x.2, true⟩ ∈ C :=
      mkEdge_sym (fun u v => u ∈ C ∨ v ∈ C) (fun _ _ h => h.symm)
        (hcov _ (mem_GOf_pair x))
    have hf0 := hmid_lb false
    have hf1 := hmid_lb true
    by_cases hp0 : pOf d a ⟨x.1, x.2, false⟩ ∈ C
    · by_cases hp1 : pOf d a ⟨x.1, x.2, true⟩ ∈ C
      · simp only [hp0, hp1, ↓reduceIte]; omega
      · by_cases hZA : x.1 = A
        · have hfr : isFree x := ⟨hZA, Or.inr fun hq => hp1 (hQC _ hq)⟩
          simp only [hp0, hp1, hfr, ↓reduceIte]; omega
        · have hdiff : (∃ j ∈ A, j ∉ x.1) ∨ (∃ j ∈ x.1, j ∉ A) := by
            by_contra h
            apply hZA
            ext j
            constructor
            · intro hjx; by_contra hjA; exact h (Or.inr ⟨j, hjx, hjA⟩)
            · intro hjA; by_contra hjx; exact h (Or.inl ⟨j, hjA, hjx⟩)
          rcases hdiff with ⟨j, hjA, hjx⟩ | ⟨j, hjx, hjA⟩
          · exfalso
            have hcov_e := mkEdge_sym (fun u v => u ∈ C ∨ v ∈ C) (fun _ _ h => h.symm)
              (hcov _ (mem_GOf_abs j ⟨x.1, x.2, true⟩ hjx))
            rcases hcov_e with h1 | h2
            · exact ((hsC j).mpr hjA) h1
            · exact hp1 h2
          · have hex := hmid_extra true ⟨j, hjx⟩ hjA hp1
            simp only [hp0, hp1, ↓reduceIte]; omega
    · have hp1 : pOf d a ⟨x.1, x.2, true⟩ ∈ C := by
        rcases hp_or with h | h
        · exact absurd h hp0
        · exact h
      by_cases hZA : x.1 = A
      · have hfr : isFree x := ⟨hZA, Or.inl fun hq => hp0 (hQC _ hq)⟩
        simp only [hp0, hp1, hfr, ↓reduceIte]; omega
      · have hdiff : (∃ j ∈ A, j ∉ x.1) ∨ (∃ j ∈ x.1, j ∉ A) := by
          by_contra h
          apply hZA
          ext j
          constructor
          · intro hjx; by_contra hjA; exact h (Or.inr ⟨j, hjx, hjA⟩)
          · intro hjA; by_contra hjx; exact h (Or.inl ⟨j, hjA, hjx⟩)
        rcases hdiff with ⟨j, hjA, hjx⟩ | ⟨j, hjx, hjA⟩
        · exfalso
          have hcov_e := mkEdge_sym (fun u v => u ∈ C ∨ v ∈ C) (fun _ _ h => h.symm)
            (hcov _ (mem_GOf_abs j ⟨x.1, x.2, false⟩ hjx))
          rcases hcov_e with h1 | h2
          · exact ((hsC j).mpr hjA) h1
          · exact hp0 h2
        · have hex := hmid_extra false ⟨j, hjx⟩ hjA hp0
          simp only [hp0, hp1, ↓reduceIte]; omega
  have hsum_lb := Finset.sum_le_sum (s := Finset.univ) fun (x : Pair d a) _ => hpair_lb x
  simp only [Finset.sum_add_distrib] at hsum_lb
  rw [Finset.sum_const, Finset.card_univ, card_pair, smul_eq_mul, ← hfree_sum] at hsum_lb
  omega

private theorem cover_ub {d : Nat} {a : Finset (Fin d) → Nat}
    (A : Finset (Fin d)) (Q : Finset (Port d a)) (B : Nat)
    (hB : Wval d a + 2 * Mval d a ≤
      B + (Finset.univ.filter (fun t : Fin (a A) =>
        (⟨A, t, false⟩ : Port d a) ∉ Q ∨ (⟨A, t, true⟩ : Port d a) ∉ Q)).card) :
    ∃ C, coverPred (GOf d a) C ∧ (∀ j, sOf d a j ∉ C ↔ j ∈ A) ∧
      (∀ i ∈ Q, pOf d a i ∈ C) ∧ C.sum (wOf d a) ≤ B := by
  let inC : Vert d a → Bool := fun v =>
    match v with
    | Sum.inl j => decide (j ∉ A)
    | Sum.inr (Sum.inl ⟨Z, t, b⟩) =>
        if Z = A then
          if b = false then decide ((⟨Z, t, false⟩ : Port d a) ∈ Q)
          else decide ((⟨Z, t, true⟩ : Port d a) ∈ Q ∨ (⟨Z, t, false⟩ : Port d a) ∉ Q)
        else true
    | Sum.inr (Sum.inr r) => decide (r.2.2.2.1 ∈ A)
  let C : Finset (Fin (Nval d a)) := Finset.univ.filter (fun v => inC ((eV d a).symm v) = true)
  have hmemC : ∀ u : Vert d a, eV d a u ∈ C ↔ inC u = true := fun u => by simp [C]
  have hmemC_s : ∀ j : Fin d, sOf d a j ∈ C ↔ inC (Sum.inl j) = true := fun j => hmemC (Sum.inl j)
  have hmemC_p : ∀ i : Port d a, pOf d a i ∈ C ↔ inC (Sum.inr (Sum.inl i)) = true := fun i =>
    hmemC (Sum.inr (Sum.inl i))
  have hmemC_m : ∀ r : Mid d a, mOf d a r ∈ C ↔ inC (Sum.inr (Sum.inr r)) = true := fun r =>
    hmemC (Sum.inr (Sum.inr r))
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [GOf, Finset.mem_union] at he
    rcases he with (((he | he) | he) | he)
    · rcases Finset.mem_image.mp he with ⟨⟨Z, t⟩, _, rfl⟩
      have h1 : pOf d a ⟨Z, t, false⟩ ∈ C ∨ pOf d a ⟨Z, t, true⟩ ∈ C := by
        rw [hmemC_p, hmemC_p]
        simp only [inC]
        by_cases hZA : Z = A
        · subst hZA
          simp only [↓reduceIte, Bool.true_eq_false, decide_eq_true_eq]
          by_cases hq : (⟨Z, t, false⟩ : Port d a) ∈ Q
          · exact Or.inl hq
          · exact Or.inr (Or.inr hq)
        · simp [hZA]
      exact mkEdge_intro (fun u v => u ∈ C ∨ v ∈ C) h1 h1.symm
    · rcases Finset.mem_image.mp he with ⟨⟨j, i⟩, hji, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have h1 : sOf d a j ∈ C ∨ pOf d a i ∈ C := by
        rw [hmemC_s, hmemC_p]
        rcases i with ⟨Z, t, b⟩
        simp only [inC, decide_eq_true_eq]
        by_cases hjA : j ∈ A
        · have hne : Z ≠ A := fun h => hji (h ▸ hjA)
          exact Or.inr (by simp [hne])
        · exact Or.inl hjA
      exact mkEdge_intro (fun u v => u ∈ C ∨ v ∈ C) h1 h1.symm
    · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      have h1 : sOf d a r.2.2.2.1 ∈ C ∨ mOf d a r ∈ C := by
        rw [hmemC_s, hmemC_m]
        simp only [inC, decide_eq_true_eq]
        exact em' (r.2.2.2.1 ∈ A)
      exact mkEdge_intro (fun u v => u ∈ C ∨ v ∈ C) h1 h1.symm
    · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      have h1 : mOf d a r ∈ C ∨ pOf d a ⟨r.1, r.2.1, r.2.2.1⟩ ∈ C := by
        rw [hmemC_m, hmemC_p]
        rcases r with ⟨Z, t, b, ⟨j, hjZ⟩⟩
        simp only [inC, decide_eq_true_eq]
        by_cases hZA : Z = A
        · exact Or.inl (hZA ▸ hjZ)
        · exact Or.inr (by simp [hZA])
      exact mkEdge_intro (fun u v => u ∈ C ∨ v ∈ C) h1 h1.symm
  · intro j
    rw [hmemC_s]
    simp [inC]
  · intro i hi
    rw [hmemC_p]
    rcases i with ⟨Z, t, b⟩
    simp only [inC]
    split_ifs with hZA hb
    · subst hb; simp [hi]
    · cases b
      · exact absurd rfl hb
      · simp [hi]
    · rfl
  · let isFree : Pair d a → Prop := fun x =>
      x.1 = A ∧ (⟨x.1, x.2, false⟩ ∉ Q ∨ ⟨x.1, x.2, true⟩ ∉ Q)
    have hfree_sum : (Finset.univ.filter (fun t : Fin (a A) =>
          (⟨A, t, false⟩ : Port d a) ∉ Q ∨ (⟨A, t, true⟩ : Port d a) ∉ Q)).card =
        ∑ x : Pair d a, if isFree x then 1 else 0 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single A]
      · simp only [isFree, true_and]
        rw [Finset.sum_boole, Nat.cast_id]
      · intro Z _ hZA
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [isFree, hZA]
      · intro h
        exact absurd (Finset.mem_univ A) h
    have hCsum : C.sum (wOf d a) = ∑ v : Fin (Nval d a), if v ∈ C then wOf d a v else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hCsum, sum_vert_split]
    simp_rw [wOf_s, wOf_p, wOf_m]
    rw [sum_port_by_pair, sum_mid_by_pair]
    have hsel_part : (∑ j : Fin d, if sOf d a j ∈ C then priceFn d a j else 0) +
        (∑ x : Pair d a, 2 * (x.1 ∩ A).card) = Wval d a := by
      rw [← sum_sel_mem_eq_mid A, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hmemC_s, inC, decide_eq_true_eq]
      by_cases hj : j ∈ A <;> simp [hj]
    have hmid_part : (∑ x : Pair d a,
        ((∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, false, j⟩ ∈ C then 1 else 0) +
         (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, true, j⟩ ∈ C then 1 else 0))) =
        ∑ x : Pair d a, 2 * (x.1 ∩ A).card := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ b : Bool,
          (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ C then (1 : Nat) else 0) =
          (x.1 ∩ A).card := by
        intro b
        have heq : (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ C then (1 : Nat) else 0) =
            ∑ j : {j : Fin d // j ∈ x.1}, if j.1 ∈ A then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hmemC_m, inC, decide_eq_true_eq]
        rw [heq, Finset.sum_coe_sort x.1 (fun j => if j ∈ A then (1 : Nat) else 0),
          Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      rw [h1 false, h1 true]
      omega
    have hport_part : (∑ x : Pair d a,
        ((if pOf d a ⟨x.1, x.2, false⟩ ∈ C then 1 else 0) +
         (if pOf d a ⟨x.1, x.2, true⟩ ∈ C then 1 else 0))) +
        (∑ x : Pair d a, if isFree x then 1 else 0) = 2 * Mval d a := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : Pair d a,
          ((if pOf d a ⟨x.1, x.2, false⟩ ∈ C then 1 else 0) +
           (if pOf d a ⟨x.1, x.2, true⟩ ∈ C then 1 else 0)) +
          (if isFree x then 1 else 0) = 2 := by
        rintro ⟨Z, t⟩
        simp only [hmemC_p, inC, isFree]
        by_cases hZA : Z = A
        · subst hZA
          simp only [↓reduceIte, Bool.true_eq_false, decide_eq_true_eq, true_and]
          by_cases h0 : (⟨Z, t, false⟩ : Port d a) ∈ Q <;>
            by_cases h1 : (⟨Z, t, true⟩ : Port d a) ∈ Q <;> simp [h0, h1]
        · simp [hZA]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, card_pair, smul_eq_mul]
      omega
    rw [hmid_part]
    omega

private theorem fiber_eq_sum_pair {d : Nat} {a : Finset (Fin d) → Nat}
    (R U : Finset (Fin d)) :
    fiberFn d a R U = ∑ x : Pair d a, if x.1 ∩ R = U then 1 else 0 := by
  unfold fiberFn
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases h : Z ∩ R = U <;> simp [h]

private theorem card_sdiff_D {d : Nat} {a : Finset (Fin d) → Nat} (T : Finset (Fin (Nval d a))) :
    (T \ Finset.univ.image (sOf d a)).card =
      (∑ i : Port d a, if pOf d a i ∈ T then 1 else 0) +
      (∑ r : Mid d a, if mOf d a r ∈ T then 1 else 0) := by
  have hc : (T \ Finset.univ.image (sOf d a)).card =
      ∑ v : Fin (Nval d a), if v ∈ T \ Finset.univ.image (sOf d a) then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  rw [hc, sum_vert_split]
  have hs0 : (∑ j : Fin d, if sOf d a j ∈ T \ Finset.univ.image (sOf d a) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmem : sOf d a j ∈ Finset.univ.image (sOf d a) :=
      Finset.mem_image_of_mem (sOf d a) (Finset.mem_univ j)
    simp [Finset.mem_sdiff, hmem]
  rw [hs0, Nat.zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.mem_sdiff, pOf_not_D d a i]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.mem_sdiff, mOf_not_D d a r]

private theorem frame_lb {d : Nat} {a : Finset (Fin d) → Nat}
    (R U : Finset (Fin d)) (hUR : U ⊆ R) (B : Nat)
    (T S : Finset (Fin (Nval d a)))
    (hfr : framePred (GOf d a) (sOf d a) R U T S)
    (hTB : (T \ Finset.univ.image (sOf d a)).card ≤ B) :
    2 * Mval d a ≤ B + fiberFn d a R U + fiberFn d a R (R \ U) := by
  rcases hfr with ⟨hbip, hTR, hSU⟩
  have hbip_e : ∀ u v : Fin (Nval d a), mkEdge u v ∈ GOf d a →
      u ∉ T → v ∉ T → (u ∈ S ↔ v ∉ S) := fun u v he hu hv =>
    mkEdge_sym (fun x y => x ∉ T → y ∉ T → (x ∈ S ↔ y ∉ S))
      (fun x y h hy hx => by have := h hx hy; tauto) (hbip _ he) hu hv
  rw [card_sdiff_D, sum_port_by_pair, sum_mid_by_pair] at hTB
  simp only [Finset.sum_add_distrib] at hTB
  have hhalf_pos : ∀ (x : Pair d a) (b : Bool),
      pOf d a ⟨x.1, x.2, b⟩ ∉ T → pOf d a ⟨x.1, x.2, b⟩ ∈ S → x.1 ∩ R ≠ U →
      1 ≤ ∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ T then 1 else 0 := by
    intro x b hpnot hpS hne
    have hdiff : (∃ j ∈ x.1 ∩ R, j ∉ U) ∨ (∃ j ∈ U, j ∉ x.1 ∩ R) := by
      by_contra h
      apply hne
      ext j
      constructor
      · intro h1; by_contra h2; exact h (Or.inl ⟨j, h1, h2⟩)
      · intro h2; by_contra h1; exact h (Or.inr ⟨j, h2, h1⟩)
    rcases hdiff with ⟨j, hjxR, hjU⟩ | ⟨j, hjU, hjxR⟩
    · rcases Finset.mem_inter.mp hjxR with ⟨hjx, hjR⟩
      have hmT : mOf d a ⟨x.1, x.2, b, ⟨j, hjx⟩⟩ ∈ T := by
        by_contra hmnot
        have h1 := hbip_e _ _ (mem_GOf_midPort ⟨x.1, x.2, b, ⟨j, hjx⟩⟩) hmnot hpnot
        have h2 := hbip_e _ _ (mem_GOf_selMid ⟨x.1, x.2, b, ⟨j, hjx⟩⟩) ((hTR j).mpr hjR) hmnot
        have hsS : sOf d a j ∉ S := fun h => hjU ((hSU j hjR).mp h)
        tauto
      have hle := Finset.single_le_sum (f := fun k : {k : Fin d // k ∈ x.1} =>
          if mOf d a ⟨x.1, x.2, b, k⟩ ∈ T then (1 : Nat) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hjx⟩ : {k : Fin d // k ∈ x.1}))
      simp only [hmT, ↓reduceIte] at hle
      exact hle
    · exfalso
      have hjR : j ∈ R := hUR hjU
      have hjx : j ∉ x.1 := fun h => hjxR (Finset.mem_inter.mpr ⟨h, hjR⟩)
      have h1 := hbip_e _ _ (mem_GOf_abs j ⟨x.1, x.2, b⟩ hjx) ((hTR j).mpr hjR) hpnot
      have hsS : sOf d a j ∈ S := (hSU j hjR).mpr hjU
      tauto
  have hhalf_neg : ∀ (x : Pair d a) (b : Bool),
      pOf d a ⟨x.1, x.2, b⟩ ∉ T → pOf d a ⟨x.1, x.2, b⟩ ∉ S → x.1 ∩ R ≠ R \ U →
      1 ≤ ∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, b, j⟩ ∈ T then 1 else 0 := by
    intro x b hpnot hpS hne
    have hdiff : (∃ j ∈ x.1 ∩ R, j ∉ R \ U) ∨ (∃ j ∈ R \ U, j ∉ x.1 ∩ R) := by
      by_contra h
      apply hne
      ext j
      constructor
      · intro h1; by_contra h2; exact h (Or.inl ⟨j, h1, h2⟩)
      · intro h2; by_contra h1; exact h (Or.inr ⟨j, h2, h1⟩)
    rcases hdiff with ⟨j, hjxR, hjRU⟩ | ⟨j, hjRU, hjxR⟩
    · rcases Finset.mem_inter.mp hjxR with ⟨hjx, hjR⟩
      have hjU : j ∈ U := by
        by_contra h
        exact hjRU (Finset.mem_sdiff.mpr ⟨hjR, h⟩)
      have hmT : mOf d a ⟨x.1, x.2, b, ⟨j, hjx⟩⟩ ∈ T := by
        by_contra hmnot
        have h1 := hbip_e _ _ (mem_GOf_midPort ⟨x.1, x.2, b, ⟨j, hjx⟩⟩) hmnot hpnot
        have h2 := hbip_e _ _ (mem_GOf_selMid ⟨x.1, x.2, b, ⟨j, hjx⟩⟩) ((hTR j).mpr hjR) hmnot
        have hsS : sOf d a j ∈ S := (hSU j hjR).mpr hjU
        tauto
      have hle := Finset.single_le_sum (f := fun k : {k : Fin d // k ∈ x.1} =>
          if mOf d a ⟨x.1, x.2, b, k⟩ ∈ T then (1 : Nat) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hjx⟩ : {k : Fin d // k ∈ x.1}))
      simp only [hmT, ↓reduceIte] at hle
      exact hle
    · exfalso
      rcases Finset.mem_sdiff.mp hjRU with ⟨hjR, hjU⟩
      have hjx : j ∉ x.1 := fun h => hjxR (Finset.mem_inter.mpr ⟨h, hjR⟩)
      have h1 := hbip_e _ _ (mem_GOf_abs j ⟨x.1, x.2, b⟩ hjx) ((hTR j).mpr hjR) hpnot
      have hsS : sOf d a j ∉ S := fun h => hjU ((hSU j hjR).mp h)
      tauto
  have hpair_del : ∀ x : Pair d a,
      2 ≤ (if pOf d a ⟨x.1, x.2, false⟩ ∈ T then 1 else 0) +
          (if pOf d a ⟨x.1, x.2, true⟩ ∈ T then 1 else 0) +
          ((∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, false, j⟩ ∈ T then 1 else 0) +
           (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, true, j⟩ ∈ T then 1 else 0)) +
          (if x.1 ∩ R = U then 1 else 0) +
          (if x.1 ∩ R = R \ U then 1 else 0) := by
    intro x
    by_cases h0 : pOf d a ⟨x.1, x.2, false⟩ ∈ T
    · by_cases h1 : pOf d a ⟨x.1, x.2, true⟩ ∈ T
      · simp only [h0, h1, ↓reduceIte]; omega
      · by_cases hS : pOf d a ⟨x.1, x.2, true⟩ ∈ S
        · by_cases heq : x.1 ∩ R = U
          · simp only [h0, h1, heq, ↓reduceIte]; omega
          · have := hhalf_pos x true h1 hS heq
            simp only [h0, h1, ↓reduceIte]; omega
        · by_cases heq : x.1 ∩ R = R \ U
          · simp only [h0, h1, heq, ↓reduceIte]; omega
          · have := hhalf_neg x true h1 hS heq
            simp only [h0, h1, ↓reduceIte]; omega
    · by_cases h1 : pOf d a ⟨x.1, x.2, true⟩ ∈ T
      · by_cases hS : pOf d a ⟨x.1, x.2, false⟩ ∈ S
        · by_cases heq : x.1 ∩ R = U
          · simp only [h0, h1, heq, ↓reduceIte]; omega
          · have := hhalf_pos x false h0 hS heq
            simp only [h0, h1, ↓reduceIte]; omega
        · by_cases heq : x.1 ∩ R = R \ U
          · simp only [h0, h1, heq, ↓reduceIte]; omega
          · have := hhalf_neg x false h0 hS heq
            simp only [h0, h1, ↓reduceIte]; omega
      · have hopp := hbip_e _ _ (mem_GOf_pair x) h0 h1
        by_cases hS0 : pOf d a ⟨x.1, x.2, false⟩ ∈ S
        · have hS1 : pOf d a ⟨x.1, x.2, true⟩ ∉ S := hopp.mp hS0
          have hc0 : 1 ≤ (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, false, j⟩ ∈ T then 1 else 0) +
              (if x.1 ∩ R = U then 1 else 0) := by
            by_cases heq : x.1 ∩ R = U
            · simp [heq]
            · have := hhalf_pos x false h0 hS0 heq; omega
          have hc1 : 1 ≤ (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, true, j⟩ ∈ T then 1 else 0) +
              (if x.1 ∩ R = R \ U then 1 else 0) := by
            by_cases heq : x.1 ∩ R = R \ U
            · simp [heq]
            · have := hhalf_neg x true h1 hS1 heq; omega
          omega
        · have hS1 : pOf d a ⟨x.1, x.2, true⟩ ∈ S := by tauto
          have hc0 : 1 ≤ (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, false, j⟩ ∈ T then 1 else 0) +
              (if x.1 ∩ R = R \ U then 1 else 0) := by
            by_cases heq : x.1 ∩ R = R \ U
            · simp [heq]
            · have := hhalf_neg x false h0 hS0 heq; omega
          have hc1 : 1 ≤ (∑ j : {j : Fin d // j ∈ x.1}, if mOf d a ⟨x.1, x.2, true, j⟩ ∈ T then 1 else 0) +
              (if x.1 ∩ R = U then 1 else 0) := by
            by_cases heq : x.1 ∩ R = U
            · simp [heq]
            · have := hhalf_pos x true h1 hS1 heq; omega
          omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (x : Pair d a) _ => hpair_del x
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_const, Finset.card_univ, card_pair, smul_eq_mul,
    ← fiber_eq_sum_pair R U, ← fiber_eq_sum_pair R (R \ U)] at hsum
  omega

private theorem frame_ub {d : Nat} {a : Finset (Fin d) → Nat}
    (R U : Finset (Fin d)) (B : Nat)
    (hB : 2 * Mval d a ≤ B + fiberFn d a R U + fiberFn d a R (R \ U)) :
    ∃ T S, framePred (GOf d a) (sOf d a) R U T S ∧
      (T \ Finset.univ.image (sOf d a)).card ≤ B := by
  let pDel : Finset (Fin d) → Bool → Bool := fun Z b =>
    if b = false then decide (Z ∩ R ≠ U ∧ Z ∩ R ≠ R \ U)
    else decide (¬ (Z ∩ R = U ∧ Z ∩ R = R \ U))
  let pShore : Finset (Fin d) → Bool → Bool := fun Z b =>
    if b = false then decide (Z ∩ R = U) else false
  let inT : Vert d a → Bool := fun v =>
    match v with
    | Sum.inl j => decide (j ∉ R)
    | Sum.inr (Sum.inl i) => pDel i.1 i.2.2
    | Sum.inr (Sum.inr _) => false
  let inS : Vert d a → Bool := fun v =>
    match v with
    | Sum.inl j => decide (j ∈ U)
    | Sum.inr (Sum.inl i) => pShore i.1 i.2.2
    | Sum.inr (Sum.inr r) =>
        if pDel r.1 r.2.2.1 = true then decide (r.2.2.2.1 ∉ U) else !(pShore r.1 r.2.2.1)
  let T : Finset (Fin (Nval d a)) := Finset.univ.filter (fun v => inT ((eV d a).symm v) = true)
  let S : Finset (Fin (Nval d a)) := Finset.univ.filter (fun v => inS ((eV d a).symm v) = true)
  have hmemT : ∀ u : Vert d a, eV d a u ∈ T ↔ inT u = true := fun u => by simp [T]
  have hmemS : ∀ u : Vert d a, eV d a u ∈ S ↔ inS u = true := fun u => by simp [S]
  have hmemT_s : ∀ j : Fin d, sOf d a j ∈ T ↔ inT (Sum.inl j) = true := fun j => hmemT (Sum.inl j)
  have hmemT_p : ∀ i : Port d a, pOf d a i ∈ T ↔ inT (Sum.inr (Sum.inl i)) = true := fun i =>
    hmemT (Sum.inr (Sum.inl i))
  have hmemT_m : ∀ r : Mid d a, mOf d a r ∈ T ↔ inT (Sum.inr (Sum.inr r)) = true := fun r =>
    hmemT (Sum.inr (Sum.inr r))
  have hmemS_s : ∀ j : Fin d, sOf d a j ∈ S ↔ inS (Sum.inl j) = true := fun j => hmemS (Sum.inl j)
  have hmemS_p : ∀ i : Port d a, pOf d a i ∈ S ↔ inS (Sum.inr (Sum.inl i)) = true := fun i =>
    hmemS (Sum.inr (Sum.inl i))
  have hmemS_m : ∀ r : Mid d a, mOf d a r ∈ S ↔ inS (Sum.inr (Sum.inr r)) = true := fun r =>
    hmemS (Sum.inr (Sum.inr r))
  refine ⟨T, S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    simp only [GOf, Finset.mem_union] at he
    rcases he with (((he | he) | he) | he)
    · rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      have h1 : pOf d a ⟨x.1, x.2, false⟩ ∉ T → pOf d a ⟨x.1, x.2, true⟩ ∉ T →
          (pOf d a ⟨x.1, x.2, false⟩ ∈ S ↔ pOf d a ⟨x.1, x.2, true⟩ ∉ S) := by
        rw [hmemT_p, hmemT_p, hmemS_p, hmemS_p]
        simp only [inT, inS, pDel, pShore, ↓reduceIte, Bool.true_eq_false, decide_eq_true_eq]
        intro _ h1
        have hboth : x.1 ∩ R = U ∧ x.1 ∩ R = R \ U := by tauto
        simp [hboth.1]
      exact mkEdge_intro (fun u v => u ∉ T → v ∉ T → (u ∈ S ↔ v ∉ S)) h1
        (fun h2 h3 => by have := h1 h3 h2; tauto)
    · rcases Finset.mem_image.mp he with ⟨⟨j, i⟩, hji, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have h1 : sOf d a j ∉ T → pOf d a i ∉ T → (sOf d a j ∈ S ↔ pOf d a i ∉ S) := by
        rw [hmemT_s, hmemT_p, hmemS_s, hmemS_p]
        rcases i with ⟨Z, t, b⟩
        simp only [inT, inS, pDel, pShore, decide_eq_true_eq]
        intro hjR hpnot
        have hjR' : j ∈ R := by tauto
        cases b
        · simp only [↓reduceIte, decide_eq_true_eq] at hpnot ⊢
          by_cases hZU : Z ∩ R = U
          · have hjU : j ∉ U := by
              intro hu
              have : j ∈ Z ∩ R := hZU.symm ▸ hu
              exact hji (Finset.mem_inter.mp this).1
            simp [hZU, hjU]
          · have hZRU : Z ∩ R = R \ U := by tauto
            have hjU : j ∈ U := by
              by_contra hu
              have : j ∈ Z ∩ R := hZRU.symm ▸ (Finset.mem_sdiff.mpr ⟨hjR', hu⟩)
              exact hji (Finset.mem_inter.mp this).1
            simp [hZU, hjU]
        · simp only [Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hpnot ⊢
          have hboth : Z ∩ R = U ∧ Z ∩ R = R \ U := by tauto
          have hjU : j ∈ U := by
            by_contra hu
            have : j ∈ Z ∩ R := hboth.2.symm ▸ (Finset.mem_sdiff.mpr ⟨hjR', hu⟩)
            exact hji (Finset.mem_inter.mp this).1
          simp [hjU]
      exact mkEdge_intro (fun u v => u ∉ T → v ∉ T → (u ∈ S ↔ v ∉ S)) h1
        (fun h2 h3 => by have := h1 h3 h2; tauto)
    · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      have h1 : sOf d a r.2.2.2.1 ∉ T → mOf d a r ∉ T → (sOf d a r.2.2.2.1 ∈ S ↔ mOf d a r ∉ S) := by
        rw [hmemT_s, hmemT_m, hmemS_s, hmemS_m]
        rcases r with ⟨Z, t, b, ⟨j, hjZ⟩⟩
        simp only [inT, inS, decide_eq_true_eq]
        intro hjR _
        have hjR' : j ∈ R := by tauto
        by_cases hd : pDel Z b = true
        · simp [hd]
        · simp only [hd]
          cases b
          · simp only [pDel, ↓reduceIte, decide_eq_true_eq] at hd
            simp only [pShore, ↓reduceIte]
            by_cases hZU : Z ∩ R = U
            · have hjU : j ∈ U := hZU ▸ Finset.mem_inter.mpr ⟨hjZ, hjR'⟩
              simp [hZU, hjU]
            · have hZRU : Z ∩ R = R \ U := by tauto
              have hjRU : j ∈ R \ U := hZRU ▸ Finset.mem_inter.mpr ⟨hjZ, hjR'⟩
              have hjU : j ∉ U := (Finset.mem_sdiff.mp hjRU).2
              simp [hZU, hjU]
          · simp only [pDel, Bool.true_eq_false, ↓reduceIte, decide_eq_true_eq] at hd
            simp only [pShore, Bool.true_eq_false, ↓reduceIte, Bool.not_false]
            have hboth : Z ∩ R = U ∧ Z ∩ R = R \ U := by tauto
            have hjRU : j ∈ R \ U := hboth.2 ▸ Finset.mem_inter.mpr ⟨hjZ, hjR'⟩
            have hjU : j ∉ U := (Finset.mem_sdiff.mp hjRU).2
            simp [hjU]
      exact mkEdge_intro (fun u v => u ∉ T → v ∉ T → (u ∈ S ↔ v ∉ S)) h1
        (fun h2 h3 => by have := h1 h3 h2; tauto)
    · rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      have h1 : mOf d a r ∉ T → pOf d a ⟨r.1, r.2.1, r.2.2.1⟩ ∉ T →
          (mOf d a r ∈ S ↔ pOf d a ⟨r.1, r.2.1, r.2.2.1⟩ ∉ S) := by
        rw [hmemT_m, hmemT_p, hmemS_m, hmemS_p]
        simp only [inT, inS]
        intro _ hpnot
        simp [hpnot]
      exact mkEdge_intro (fun u v => u ∉ T → v ∉ T → (u ∈ S ↔ v ∉ S)) h1
        (fun h2 h3 => by have := h1 h3 h2; tauto)
  · intro j
    rw [hmemT_s]
    simp [inT]
  · intro j _
    rw [hmemS_s]
    simp [inS]
  · rw [card_sdiff_D]
    have hm0 : (∑ r : Mid d a, if mOf d a r ∈ T then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [hmemT_m, inT, Bool.false_eq_true, ↓reduceIte]
    rw [hm0, Nat.add_zero, sum_port_by_pair]
    have hsum_eq : (∑ x : Pair d a,
        ((if pOf d a ⟨x.1, x.2, false⟩ ∈ T then 1 else 0) +
         (if pOf d a ⟨x.1, x.2, true⟩ ∈ T then 1 else 0))) +
        fiberFn d a R U + fiberFn d a R (R \ U) = 2 * Mval d a := by
      rw [fiber_eq_sum_pair R U, fiber_eq_sum_pair R (R \ U),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hpt : ∀ x : Pair d a,
          ((if pOf d a ⟨x.1, x.2, false⟩ ∈ T then 1 else 0) +
           (if pOf d a ⟨x.1, x.2, true⟩ ∈ T then 1 else 0)) +
          (if x.1 ∩ R = U then 1 else 0) + (if x.1 ∩ R = R \ U then 1 else 0) = 2 := by
        intro x
        simp only [hmemT_p, inT, pDel, ↓reduceIte, Bool.true_eq_false, decide_eq_true_eq, ne_eq]
        have hcase : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
            (((if ¬P ∧ ¬Q then (1 : Nat) else 0) + (if ¬(P ∧ Q) then 1 else 0)) +
              (if P then 1 else 0)) + (if Q then 1 else 0) = 2 := by
          intro P Q _ _
          by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        exact hcase (x.1 ∩ R = U) (x.1 ∩ R = R \ U)
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, card_pair, smul_eq_mul]
      omega
    omega

private theorem full_result (d : Nat) (a : Finset (Fin d) → Nat) (n : Nat) (hn : n = Nval d a) :
    ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
      (s : Fin d → Fin n) (p : Port d a → Fin n),
      let D := Finset.univ.image s
      (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ Function.Injective p ∧ (∀ i, p i ∉ D) ∧
      (∀ j, w (s j) = priceFn d a j) ∧ (∀ v ∉ D, w v = 1) ∧
      (∑ v : Fin n, w v) = 2 * (Wval d a + Mval d a) ∧
      (∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val + (y e.2).val) →
        2 * (Wval d a + Mval d a) ≤ ∑ v : Fin n, w v * (y v).val) ∧
      (∀ (A : Finset (Fin d)) (Q : Finset (Port d a)) (B : Nat),
        let free := (Finset.univ.filter (fun t : Fin (a A) =>
          (⟨A, t, false⟩ : Port d a) ∉ Q ∨ (⟨A, t, true⟩ : Port d a) ∉ Q)).card
        (∃ C, coverPred G C ∧ (∀ j, s j ∉ C ↔ j ∈ A) ∧ (∀ i ∈ Q, p i ∈ C) ∧ C.sum w ≤ B) ↔
          Wval d a + 2 * Mval d a ≤ B + free) ∧
      ∀ (R U : Finset (Fin d)), U ⊆ R → ∀ B : Nat,
        (∃ T S, framePred G s R U T S ∧ (T \ D).card ≤ B) ↔
          2 * Mval d a ≤ B + fiberFn d a R U + fiberFn d a R (R \ U) := by
  subst hn
  exact ⟨GOf d a, wOf d a, sOf d a, pOf d a,
    GOf_lt d a, sOf_inj d a, pOf_inj d a, pOf_not_D d a,
    wOf_s d a, wOf_not_D d a, sum_wOf d a, lp_bound d a,
    fun A Q B => ⟨fun ⟨C, h1, h2, h3, h4⟩ => cover_lb A Q B C h1 h2 h3 h4, cover_ub A Q B⟩,
    fun R U hUR B => ⟨fun ⟨T, S, h1, h2⟩ => frame_lb R U hUR B T S h1 h2, frame_ub R U B⟩⟩

end PEqualNP.Outside.L_lib_1621

theorem PEqualNP.Outside.L_lib_1621 : (
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
let frame := fun {d n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
    (R U : Finset (Fin d)) (T S : Finset (Fin n)) =>
  bip G T S ∧ (∀ j, s j ∉ T ↔ j ∈ R) ∧ (∀ j ∈ R, s j ∈ S ↔ j ∈ U)
∀ (d : Nat) (a : Finset (Fin d) → Nat),
let M := ∑ Z : Finset (Fin d), a Z
let price := fun j : Fin d => 2*(∑ Z : Finset (Fin d), if j ∈ Z then a Z else 0)
let W := ∑ j : Fin d, price j
let n := d+2*M+W
let I := Sigma (fun Z : Finset (Fin d) => Fin (a Z) × Bool)
let fiber := fun R U : Finset (Fin d) =>
  ∑ Z : Finset (Fin d), if Z ∩ R = U then a Z else 0
∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (s : Fin d → Fin n) (p : I → Fin n),
  let D := Finset.univ.image s
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ Function.Injective p ∧ (∀ i, p i ∉ D) ∧
  (∀ j, w (s j)=price j) ∧ (∀ v ∉ D, w v=1) ∧
  (∑ v : Fin n, w v)=2*(W+M) ∧
  (∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val+(y e.2).val) →
    2*(W+M) ≤ ∑ v : Fin n, w v * (y v).val) ∧
  (∀ (A : Finset (Fin d)) (Q : Finset I) (B : Nat),
    let free := (Finset.univ.filter (fun t : Fin (a A) =>
      (⟨A,t,false⟩ : I) ∉ Q ∨ (⟨A,t,true⟩ : I) ∉ Q)).card
    (∃ C, cover G C ∧ (∀ j, s j ∉ C ↔ j ∈ A) ∧ (∀ i ∈ Q, p i ∈ C) ∧ C.sum w ≤ B) ↔
      W+2*M ≤ B+free) ∧
  ∀ (R U : Finset (Fin d)), U ⊆ R → ∀ B : Nat,
    (∃ T S, frame G s R U T S ∧ (T \ D).card ≤ B) ↔
      2*M ≤ B + fiber R U + fiber R (R \ U)) := by
  intro cover bip frame d a M price W n I fiber
  have hdec_d : (fun x y : Fin d => Classical.propDecidable (x = y)) = instDecidableEqFin d :=
    funext fun x => funext fun y => Subsingleton.elim _ _
  have hdec_n : (fun x y : Fin n => Classical.propDecidable (x = y)) = instDecidableEqFin n :=
    funext fun x => funext fun y => Subsingleton.elim _ _
  have hprice : ∀ j : Fin d, price j = PEqualNP.Outside.L_lib_1621.priceFn d a j := fun j => by
    unfold PEqualNP.Outside.L_lib_1621.priceFn
    dsimp only [price]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => ?_
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hW : W = PEqualNP.Outside.L_lib_1621.Wval d a := by
    unfold PEqualNP.Outside.L_lib_1621.Wval
    dsimp only [W]
    exact Finset.sum_congr rfl fun j _ => hprice j
  have hM : M = PEqualNP.Outside.L_lib_1621.Mval d a := rfl
  have hN : n = PEqualNP.Outside.L_lib_1621.Nval d a := by
    unfold PEqualNP.Outside.L_lib_1621.Nval
    dsimp only [n]
    rw [hW, hM]
  have hfib : ∀ R U : Finset (Fin d), fiber R U = PEqualNP.Outside.L_lib_1621.fiberFn d a R U := by
    intro R U
    unfold PEqualNP.Outside.L_lib_1621.fiberFn
    dsimp only [fiber]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [hdec_d]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rcases PEqualNP.Outside.L_lib_1621.full_result d a n hN with
    ⟨G, w, s, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hD : (@Finset.image (Fin d) (Fin n) (fun x y => Classical.propDecidable (x = y)) s Finset.univ) =
      Finset.univ.image s := by
    ext x
    simp
  refine ⟨G, w, s, p, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hD]
    exact h4 i
  · intro j; rw [h5 j, hprice j]
  · intro v hv
    rw [hD] at hv
    exact h6 v hv
  · rw [h7, hW, hM]
  · intro y hy; rw [hW, hM]; exact h8 y hy
  · intro A Q B
    dsimp only
    have hfilt : (@Finset.filter (Fin (a A)) (fun t => (⟨A, t, false⟩ : I) ∉ Q ∨ (⟨A, t, true⟩ : I) ∉ Q)
        (fun t => Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter (fun t : Fin (a A) =>
          (⟨A, t, false⟩ : PEqualNP.Outside.L_lib_1621.Port d a) ∉ Q ∨
          (⟨A, t, true⟩ : PEqualNP.Outside.L_lib_1621.Port d a) ∉ Q) := by
      ext t
      simp
    rw [hfilt, hW, hM]
    exact h9 A Q B
  · intro R U hUR B
    rw [hdec_n, hdec_d, hM, hfib R U, hfib R (R \ U)]
    exact h10 R U hUR B
