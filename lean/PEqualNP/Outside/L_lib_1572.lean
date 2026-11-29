import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1572_aux


namespace Lib1572Selector

abbrev Port (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z) × Bool)

abbrev Pair (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z))

abbrev Mid (d : Nat) (a : Finset (Fin d) → Nat) :=
  Sigma (fun Z : Finset (Fin d) => Fin (a Z) × Bool × {j : Fin d // j ∈ Z})

abbrev Vert (d : Nat) (a : Finset (Fin d) → Nat) :=
  Fin d ⊕ Port d a ⊕ Mid d a

def Mval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  ∑ Z : Finset (Fin d), a Z

def priceFn (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) : Nat :=
  2 * (∑ Z : Finset (Fin d), if j ∈ Z then a Z else 0)

def Wval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  ∑ j : Fin d, priceFn d a j

def Nval (d : Nat) (a : Finset (Fin d) → Nat) : Nat :=
  d + 2 * Mval d a + Wval d a

def fiberFn (d : Nat) (a : Finset (Fin d) → Nat) (R U : Finset (Fin d)) : Nat :=
  ∑ Z : Finset (Fin d), if Z ∩ R = U then a Z else 0

def coverPred {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def bipPred {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

def framePred {d n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
    (R U : Finset (Fin d)) (T S : Finset (Fin n)) : Prop :=
  bipPred G T S ∧ (∀ j, s j ∉ T ↔ j ∈ R) ∧ (∀ j ∈ R, s j ∈ S ↔ j ∈ U)

theorem card_pair (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Pair d a) = Mval d a := by
  rw [Fintype.card_sigma]
  simp [Mval]

theorem card_port (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Port d a) = 2 * Mval d a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Mval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  omega

theorem Wval_eq_sum_Z (d : Nat) (a : Finset (Fin d) → Nat) :
    Wval d a = ∑ Z : Finset (Fin d), a Z * (2 * Z.card) := by
  unfold Wval priceFn
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have h1 : (∑ j : Fin d, if j ∈ Z then a Z else 0) = Z.card * a Z := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  rw [h1, Nat.mul_comm Z.card (a Z), ← Nat.mul_assoc, Nat.mul_comm 2 (a Z), Nat.mul_assoc]

theorem card_mid (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Mid d a) = Wval d a := by
  rw [Fintype.card_sigma, Wval_eq_sum_Z]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]

theorem card_vert (d : Nat) (a : Finset (Fin d) → Nat) :
    Fintype.card (Vert d a) = Nval d a := by
  unfold Nval
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_port, card_mid]
  omega

def mkEdge {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

theorem mkEdge_lt {n : Nat} {u v : Fin n} (h : u ≠ v) :
    (mkEdge u v).1 < (mkEdge u v).2 := by
  unfold mkEdge
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (le_of_not_gt hlt) h.symm

theorem mkEdge_sym {n : Nat} {u v : Fin n} (P : Fin n → Fin n → Prop)
    (hsym : ∀ x y, P x y → P y x) (h : P (mkEdge u v).1 (mkEdge u v).2) : P u v := by
  unfold mkEdge at h
  split_ifs at h
  · exact h
  · exact hsym _ _ h

theorem mkEdge_intro {n : Nat} {u v : Fin n} (P : Fin n → Fin n → Prop)
    (h1 : P u v) (h2 : P v u) : P (mkEdge u v).1 (mkEdge u v).2 := by
  unfold mkEdge
  split_ifs
  · exact h1
  · exact h2

noncomputable def restEquiv (d : Nat) (a : Finset (Fin d) → Nat) :
    (Port d a ⊕ Mid d a) ≃ Fin (2 * Mval d a + Wval d a) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, card_port, card_mid])

noncomputable def eV (d : Nat) (a : Finset (Fin d) → Nat) : Vert d a ≃ Fin (Nval d a) :=
  ((Equiv.sumCongr (Equiv.refl (Fin d)) (restEquiv d a)).trans finSumFinEquiv).trans
    (finCongr (by unfold Nval; omega))

noncomputable def sOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) : Fin (Nval d a) :=
  eV d a (Sum.inl j)

noncomputable def pOf (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) : Fin (Nval d a) :=
  eV d a (Sum.inr (Sum.inl i))

noncomputable def mOf (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) : Fin (Nval d a) :=
  eV d a (Sum.inr (Sum.inr r))

def wVert (d : Nat) (a : Finset (Fin d) → Nat) : Vert d a → Nat
  | Sum.inl j => priceFn d a j
  | Sum.inr _ => 1

noncomputable def wOf (d : Nat) (a : Finset (Fin d) → Nat) (v : Fin (Nval d a)) : Nat :=
  wVert d a ((eV d a).symm v)

noncomputable def GOf (d : Nat) (a : Finset (Fin d) → Nat) :
    Finset (Fin (Nval d a) × Fin (Nval d a)) :=
  (Finset.univ.image (fun x : Pair d a =>
    mkEdge (pOf d a ⟨x.1, x.2, false⟩) (pOf d a ⟨x.1, x.2, true⟩))) ∪
  ((Finset.univ.filter (fun x : Fin d × Port d a => x.1 ∉ x.2.1)).image
    (fun x => mkEdge (sOf d a x.1) (pOf d a x.2))) ∪
  (Finset.univ.image (fun r : Mid d a => mkEdge (sOf d a r.2.2.2.1) (mOf d a r))) ∪
  (Finset.univ.image (fun r : Mid d a => mkEdge (mOf d a r) (pOf d a ⟨r.1, r.2.1, r.2.2.1⟩)))

theorem sOf_inj (d : Nat) (a : Finset (Fin d) → Nat) : Function.Injective (sOf d a) := by
  intro j1 j2 h
  exact Sum.inl.inj ((eV d a).injective h)

theorem pOf_inj (d : Nat) (a : Finset (Fin d) → Nat) : Function.Injective (pOf d a) := by
  intro i1 i2 h
  exact Sum.inl.inj (Sum.inr.inj ((eV d a).injective h))

theorem sOf_ne_pOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) (i : Port d a) :
    sOf d a j ≠ pOf d a i := by
  intro h
  cases (eV d a).injective h

theorem sOf_ne_mOf (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) (r : Mid d a) :
    sOf d a j ≠ mOf d a r := by
  intro h
  cases (eV d a).injective h

theorem mOf_ne_pOf (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) (i : Port d a) :
    mOf d a r ≠ pOf d a i := by
  intro h
  cases Sum.inr.inj ((eV d a).injective h)

theorem pOf_pair_ne (d : Nat) (a : Finset (Fin d) → Nat) (x : Pair d a) :
    pOf d a ⟨x.1, x.2, false⟩ ≠ pOf d a ⟨x.1, x.2, true⟩ := by
  intro h
  have h1 := pOf_inj d a h
  have h2 : (x.2, false) = (x.2, true) := eq_of_heq (Sigma.ext_iff.mp h1).2
  cases congrArg Prod.snd h2

theorem GOf_lt (d : Nat) (a : Finset (Fin d) → Nat) :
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

theorem mem_GOf_pair {d : Nat} {a : Finset (Fin d) → Nat} (x : Pair d a) :
    mkEdge (pOf d a ⟨x.1, x.2, false⟩) (pOf d a ⟨x.1, x.2, true⟩) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ x))))

theorem mem_GOf_abs {d : Nat} {a : Finset (Fin d) → Nat}
    (j : Fin d) (i : Port d a) (hj : j ∉ i.1) :
    mkEdge (sOf d a j) (pOf d a i) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  refine Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(j, i), ?_, rfl⟩)))
  simp [hj]

theorem mem_GOf_selMid {d : Nat} {a : Finset (Fin d) → Nat} (r : Mid d a) :
    mkEdge (sOf d a r.2.2.2.1) (mOf d a r) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ r)))

theorem mem_GOf_midPort {d : Nat} {a : Finset (Fin d) → Nat} (r : Mid d a) :
    mkEdge (mOf d a r) (pOf d a ⟨r.1, r.2.1, r.2.2.1⟩) ∈ GOf d a := by
  simp only [GOf, Finset.mem_union]
  exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ r))

theorem pOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) :
    pOf d a i ∉ Finset.univ.image (sOf d a) := by
  intro hi
  rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
  exact sOf_ne_pOf d a j i hj

theorem mOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) :
    mOf d a r ∉ Finset.univ.image (sOf d a) := by
  intro hr
  rcases Finset.mem_image.mp hr with ⟨j, _, hj⟩
  exact sOf_ne_mOf d a j r hj

theorem wOf_s (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) :
    wOf d a (sOf d a j) = priceFn d a j := by
  simp [wOf, sOf, wVert]

theorem wOf_p (d : Nat) (a : Finset (Fin d) → Nat) (i : Port d a) :
    wOf d a (pOf d a i) = 1 := by
  simp [wOf, pOf, wVert]

theorem wOf_m (d : Nat) (a : Finset (Fin d) → Nat) (r : Mid d a) :
    wOf d a (mOf d a r) = 1 := by
  simp [wOf, mOf, wVert]

theorem wOf_not_D (d : Nat) (a : Finset (Fin d) → Nat) (v : Fin (Nval d a))
    (hv : v ∉ Finset.univ.image (sOf d a)) : wOf d a v = 1 := by
  obtain ⟨u, rfl⟩ := (eV d a).surjective v
  rcases u with j | (i | r)
  · exfalso
    exact hv (Finset.mem_image_of_mem (sOf d a) (Finset.mem_univ j))
  · exact wOf_p d a i
  · exact wOf_m d a r

theorem sum_vert_split {d : Nat} {a : Finset (Fin d) → Nat} (F : Fin (Nval d a) → Nat) :
    (∑ v : Fin (Nval d a), F v) =
      (∑ j : Fin d, F (sOf d a j)) + (∑ i : Port d a, F (pOf d a i)) +
      (∑ r : Mid d a, F (mOf d a r)) := by
  rw [← Equiv.sum_comp (eV d a) F, Fintype.sum_sum_type, Fintype.sum_sum_type, Nat.add_assoc]
  rfl

theorem sum_port_by_pair {d : Nat} {a : Finset (Fin d) → Nat} (g : Port d a → Nat) :
    (∑ i : Port d a, g i) =
      ∑ x : Pair d a, (g ⟨x.1, x.2, false⟩ + g ⟨x.1, x.2, true⟩) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, Nat.add_comm]

theorem sum_mid_by_pair {d : Nat} {a : Finset (Fin d) → Nat} (g : Mid d a → Nat) :
    (∑ r : Mid d a, g r) =
      ∑ x : Pair d a,
        ((∑ j : {j : Fin d // j ∈ x.1}, g ⟨x.1, x.2, false, j⟩) +
         (∑ j : {j : Fin d // j ∈ x.1}, g ⟨x.1, x.2, true, j⟩)) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Nat.add_comm]

theorem sum_mid_by_sel {d : Nat} {a : Finset (Fin d) → Nat} (f : Fin d → Nat) :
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

theorem sum_sel_mem_eq_mid {d : Nat} {a : Finset (Fin d) → Nat} (A : Finset (Fin d)) :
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

theorem sum_wOf (d : Nat) (a : Finset (Fin d) → Nat) :
    (∑ v : Fin (Nval d a), wOf d a v) = 2 * (Wval d a + Mval d a) := by
  rw [sum_vert_split]
  simp_rw [wOf_s, wOf_p, wOf_m]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, card_port,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, card_mid]
  unfold Wval
  omega

theorem lp_bound (d : Nat) (a : Finset (Fin d) → Nat) (y : Fin (Nval d a) → Fin 3)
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

theorem cover_lb {d : Nat} {a : Finset (Fin d) → Nat}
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

theorem cover_ub {d : Nat} {a : Finset (Fin d) → Nat}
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

theorem fiber_eq_sum_pair {d : Nat} {a : Finset (Fin d) → Nat}
    (R U : Finset (Fin d)) :
    fiberFn d a R U = ∑ x : Pair d a, if x.1 ∩ R = U then 1 else 0 := by
  unfold fiberFn
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases h : Z ∩ R = U <;> simp [h]

theorem card_sdiff_D {d : Nat} {a : Finset (Fin d) → Nat} (T : Finset (Fin (Nval d a))) :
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

theorem frame_lb {d : Nat} {a : Finset (Fin d) → Nat}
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

theorem frame_ub {d : Nat} {a : Finset (Fin d) → Nat}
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

theorem full_result (d : Nat) (a : Finset (Fin d) → Nat) (n : Nat) (hn : n = Nval d a) :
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

end Lib1572Selector

namespace Lib1572Selector

theorem sOf_val (d : Nat) (a : Finset (Fin d) → Nat) (j : Fin d) :
    (sOf d a j).val = j.val := by
  simp [sOf,eV,finSumFinEquiv_apply_left]

theorem selector_mem_iff (d : Nat) (a : Finset (Fin d) → Nat) (v : Fin (Nval d a)) :
    v ∈ Finset.univ.image (sOf d a) ↔ v.val < d := by
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [sOf_val]
    exact j.isLt
  · intro hv
    refine Finset.mem_image.mpr ⟨⟨v.val,hv⟩,Finset.mem_univ _,?_⟩
    exact Fin.ext (sOf_val d a ⟨v.val,hv⟩)

theorem weight_flat (d : Nat) (a : Finset (Fin d) → Nat) (M : Nat)
    (hp : ∀ j, priceFn d a j = M) (v : Fin (Nval d a)) :
    wOf d a v = if v.val < d then M else 1 := by
  classical
  by_cases hv : v.val < d
  · have he : sOf d a ⟨v.val,hv⟩ = v := Fin.ext (sOf_val d a ⟨v.val,hv⟩)
    rw [←he,wOf_s,hp]
    simp only [sOf_val,if_pos hv]
  · rw [wOf_not_D d a v ((selector_mem_iff d a v).not.mpr hv),if_neg hv]

end Lib1572Selector

namespace Lib1572Selector

theorem fixed_graph_result (d : Nat) (a : Finset (Fin d) → Nat)
    (n : Nat) (hn : n = Nval d a) (M : Nat) (hp : ∀ j, priceFn d a j = M)
    (s : Fin d → Fin n) (hs : ∀ j, (s j).val = j.val)
    (w : Fin n → Nat) (hw : ∀ v, w v = if v.val < d then M else 1) :
    ∃ G : Finset (Fin n × Fin n),
      (∀ e ∈ G, e.1 < e.2) ∧
      (∑ v, w v) = 2 * (Wval d a + Mval d a) ∧
      (∀ y : Fin n → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val + (y e.2).val) →
        2 * (Wval d a + Mval d a) ≤ ∑ v, w v * (y v).val) ∧
      (∀ (A : Finset (Fin d)) (B : Nat),
        (∃ C, coverPred G C ∧ (∀ j, s j ∉ C ↔ j ∈ A) ∧ C.sum w ≤ B) ↔
          Wval d a + 2 * Mval d a ≤ B + a A) ∧
      ∀ (R U : Finset (Fin d)), U ⊆ R → ∀ B : Nat,
        (∃ T S, framePred G s R U T S ∧ (T \ Finset.univ.image s).card ≤ B) ↔
          2 * Mval d a ≤ B + fiberFn d a R U + fiberFn d a R (R \ U) := by
  classical
  subst n
  have hse : s = sOf d a := by
    funext j
    exact Fin.ext ((hs j).trans (sOf_val d a j).symm)
  have hwe : w = wOf d a := by
    funext v
    exact (hw v).trans (weight_flat d a M hp v).symm
  subst s
  subst w
  refine ⟨GOf d a,GOf_lt d a,sum_wOf d a,lp_bound d a,?_,?_⟩
  · intro A B
    have hh :
        (∃ C, coverPred (GOf d a) C ∧ (∀ j, sOf d a j ∉ C ↔ j ∈ A) ∧
          (∀ i ∈ (∅ : Finset (Port d a)), pOf d a i ∈ C) ∧ C.sum (wOf d a) ≤ B) ↔
          Wval d a + 2*Mval d a ≤ B + a A := by
      have hf : (Finset.univ.filter (fun t : Fin (a A) =>
          (⟨A,t,false⟩ : Port d a) ∉ (∅ : Finset (Port d a)) ∨
          (⟨A,t,true⟩ : Port d a) ∉ (∅ : Finset (Port d a)))).card = a A := by simp
      constructor
      · rintro ⟨C,hC,hpin,hport,hcost⟩
        have hc := cover_lb A ∅ B C hC hpin hport hcost
        simpa only [hf] using hc
      · intro hb
        apply cover_ub A ∅ B
        simpa only [hf] using hb
    simpa using hh
  · intro R U hUR B
    exact ⟨fun ⟨T,S,hT,hcost⟩ => frame_lb R U hUR B T S hT hcost,
      frame_ub R U B⟩

theorem binary_multiplicity_cover {d n : Nat} (G : Finset (Fin n × Fin n))
    (s : Fin d → Fin n) (w : Fin n → Nat) (a : Finset (Fin d) → Nat)
    (B : Nat) (hB : 0 < B) (ha : ∀ A, a A ≤ 1) (hone : ∃ A, a A = 1)
    (hfit : ∀ A b, (∃ C, coverPred G C ∧ (∀ j, s j ∉ C ↔ j ∈ A) ∧ C.sum w ≤ b)
      ↔ B ≤ b+a A) :
    (∃ C, coverPred G C ∧ C.sum w = B-1) ∧
    (∀ C, coverPred G C → B-1 ≤ C.sum w) := by
  classical
  have lower : ∀ C, coverPred G C → B-1 ≤ C.sum w := by
    intro C hc
    let A := Finset.univ.filter (fun j => s j ∉ C)
    have hp : ∀ j, s j ∉ C ↔ j ∈ A := by intro j; simp [A]
    have hh := (hfit A (C.sum w)).mp ⟨C,hc,hp,le_rfl⟩
    have hle := ha A
    omega
  refine ⟨?_,lower⟩
  obtain ⟨A,hA⟩ := hone
  obtain ⟨C,hc,_,hcost⟩ := (hfit A (B-1)).mpr (by omega)
  exact ⟨C,hc,Nat.le_antisymm hcost (lower C hc)⟩

end Lib1572Selector

namespace Lib1572Labels

def dim (h : Nat) := h+4
def size (h : Nat) := 2^(dim h-1)
abbrev Input (h : Nat) := Fin h → Bool

def inputIndex {h : Nat} (i : Fin h) : Fin (dim h) := i.castAdd 4
def anchor (h : Nat) : Fin (dim h) := ⟨h,by simp [dim]⟩
def parityBit {h : Nat} (i : Fin 3) : Fin (dim h) := ⟨h+1+i.val,by dsimp [dim]; omega⟩

def decoded {h : Nat} (Z : Finset (Fin (dim h))) : Input h :=
  fun i => xor (decide (inputIndex i ∈ Z)) (decide (anchor h ∈ Z))

def parity {h : Nat} (Z : Finset (Fin (dim h))) : Bool :=
  xor (xor (decide (parityBit (h:=h) 0 ∈ Z)) (decide (parityBit (h:=h) 1 ∈ Z)))
    (decide (parityBit (h:=h) 2 ∈ Z))

def selected {h : Nat} (f : Input h → Bool) (Z : Finset (Fin (dim h))) : Prop :=
  parity Z = f (decoded Z)

noncomputable def multiplicity {h : Nat} (f : Input h → Bool) (Z : Finset (Fin (dim h))) : Nat := by
  classical
  exact if selected f Z then 1 else 0

def probe {h : Nat} (x : Input h) (j : Fin (dim h)) : Bool :=
  if t : j.val < h then x ⟨j.val,t⟩ else decide (j.val=h+1)

def probeSet {h : Nat} (x : Input h) : Finset (Fin (dim h)) :=
  Finset.univ.filter (fun j => probe x j)

end Lib1572Labels


namespace Lib1752Count

open Finset

def toggle {α : Type*} [DecidableEq α] (x : α) (S : Finset α) : Finset α :=
  if x ∈ S then S.erase x else insert x S

lemma mem_toggle {α : Type*} [DecidableEq α] (x y : α) (S : Finset α) :
    y ∈ toggle x S ↔ if y = x then y ∉ S else y ∈ S := by
  by_cases hx : x ∈ S <;> by_cases hy : y = x <;> simp [toggle, hx, hy]

lemma toggle_twice {α : Type*} [DecidableEq α] (x : α) (S : Finset α) :
    toggle x (toggle x S) = S := by
  ext y
  by_cases hy : y = x <;> simp [mem_toggle, hy]

lemma toggle_comm {α : Type*} [DecidableEq α] (x y : α) (S : Finset α) :
    toggle x (toggle y S) = toggle y (toggle x S) := by
  by_cases hxy : x = y
  · subst y
    rfl
  ext z
  by_cases hx : z = x <;> by_cases hy : z = y <;>
    simp [mem_toggle, hx, hy, hxy, Ne.symm hxy]

lemma toggle_parity {α : Type*} [DecidableEq α] (x : α) (S : Finset α) :
    (toggle x S).card % 2 = 1 - S.card % 2 := by
  by_cases hx : x ∈ S
  · have hc := Finset.card_erase_add_one hx
    simp only [toggle, if_pos hx]
    omega
  · simp only [toggle, if_neg hx, Finset.card_insert_of_notMem hx]
    omega

lemma paired_count {α : Type*} [DecidableEq α] (F : Finset α)
    (p : α → Prop) [DecidablePred p] (τ : α → α)
    (hinv : Function.Involutive τ)
    (hmem : ∀ x ∈ F, τ x ∈ F)
    (hflip : ∀ x ∈ F, p (τ x) ↔ ¬p x) :
    2 * (F.filter p).card = F.card := by
  classical
  have heq : (F.filter p).card = (F.filter (fun x => ¬p x)).card := by
    apply Finset.card_bij (fun x _ => τ x)
    · intro x hx
      obtain ⟨hxF, hxp⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hmem x hxF, ?_⟩
      exact fun h => (hflip x hxF).mp h hxp
    · intro x hx y hy hxy
      exact hinv.injective hxy
    · intro y hy
      obtain ⟨hyF, hyp⟩ := Finset.mem_filter.mp hy
      exact ⟨τ y, Finset.mem_filter.mpr ⟨hmem y hyF, (hflip y hyF).mpr hyp⟩,
        hinv y⟩
  have hs := Finset.card_filter_add_card_filter_not (s := F) p
  omega

def evenWords (k : Nat) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S => S.card % 2 = 0)

lemma evenWords_twice (k : Nat) (hk : 0 < k) :
    2 * (evenWords k).card = 2 ^ k := by
  let x : Fin k := ⟨0, hk⟩
  have h := paired_count (Finset.univ : Finset (Finset (Fin k)))
    (fun S => S.card % 2 = 0) (toggle x) (toggle_twice x)
    (by simp) (by
      intro S hS
      rw [toggle_parity]
      omega)
  simpa [evenWords, Fintype.card_finset] using h

theorem evenWords_card (k : Nat) (hk : 0 < k) :
    (evenWords k).card = 2 ^ (k - 1) := by
  have h := evenWords_twice k hk
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    simp [pow_succ, Nat.mul_comm]
  omega

theorem evenWords_balanced (k : Nat) (hk : 2 ≤ k) (x : Fin k) :
    2 * ((evenWords k).filter (fun S => x ∈ S)).card = (evenWords k).card := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : Fin k, y ≠ x := by
    by_cases hx : x.val = 0
    · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
  let τ := fun S : Finset (Fin k) => toggle x (toggle y S)
  apply paired_count (evenWords k) (fun S => x ∈ S) τ
  · intro S
    dsimp [τ]
    rw [toggle_comm x y (toggle x (toggle y S)), toggle_twice, toggle_twice]
  · intro S hS
    have hS' : S.card % 2 = 0 := (Finset.mem_filter.mp hS).2
    simp only [evenWords, Finset.mem_filter, Finset.mem_univ, true_and, τ,
      toggle_parity, hS']
  · intro S hS
    simp [τ, mem_toggle, Ne.symm hy]

theorem evenWords_contains_card (k : Nat) (hk : 2 ≤ k) (x : Fin k) :
    ((evenWords k).filter (fun S => x ∈ S)).card = 2 ^ (k - 2) := by
  have h := evenWords_balanced k hk x
  rw [evenWords_card k (by omega)] at h
  have hp : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
    simp [pow_succ, Nat.mul_comm]
  omega

end Lib1752Count

namespace Lib1572Labels

open Lib1752Count

lemma parityBit_injective (h : Nat) : Function.Injective (parityBit (h:=h)) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg (fun z : Fin (dim h) => z.val) hij
  change h+1+i.val = h+1+j.val at hv
  omega

lemma input_ne_parity {h : Nat} (i : Fin h) (r : Fin 3) : inputIndex i ≠ parityBit r := by
  intro he
  have hv := congrArg (fun z : Fin (dim h) => z.val) he
  change i.val = h+1+r.val at hv
  have hi := i.isLt
  omega

lemma anchor_ne_parity (h : Nat) (r : Fin 3) : anchor h ≠ parityBit r := by
  intro he
  have hv := congrArg (fun z : Fin (dim h) => z.val) he
  change h = h+1+r.val at hv
  omega

lemma decoded_compl {h : Nat} (Z : Finset (Fin (dim h))) : decoded Zᶜ = decoded Z := by
  funext i
  simp only [decoded, Finset.mem_compl, decide_not]
  cases decide (inputIndex i ∈ Z) <;> cases decide (anchor h ∈ Z) <;> rfl

lemma parity_compl {h : Nat} (Z : Finset (Fin (dim h))) : parity Zᶜ = !parity Z := by
  simp only [parity, Finset.mem_compl, decide_not]
  cases decide (parityBit (h:=h) 0 ∈ Z) <;>
    cases decide (parityBit (h:=h) 1 ∈ Z) <;>
    cases decide (parityBit (h:=h) 2 ∈ Z) <;> rfl

theorem selected_compl {h : Nat} (f : Input h → Bool) (Z : Finset (Fin (dim h))) :
    selected f Zᶜ ↔ ¬ selected f Z := by
  simp only [selected, decoded_compl, parity_compl]
  cases parity Z <;> cases f (decoded Z) <;> decide

lemma decoded_toggle {h : Nat} (r : Fin 3) (Z : Finset (Fin (dim h))) :
    decoded (toggle (parityBit r) Z) = decoded Z := by
  funext i
  simp [decoded, mem_toggle, input_ne_parity i r, anchor_ne_parity h r]

lemma parity_toggle {h : Nat} (r : Fin 3) (Z : Finset (Fin (dim h))) :
    parity (toggle (parityBit r) Z) = !parity Z := by
  have hb (i : Fin 3) : decide (parityBit i ∈ toggle (parityBit r) Z) =
      if i = r then !(decide (parityBit i ∈ Z)) else decide (parityBit i ∈ Z) := by
    by_cases hi : i = r
    · subst i
      simp [mem_toggle]
    · have hn : parityBit (h:=h) i ≠ parityBit r := fun he => hi (parityBit_injective h he)
      simp [mem_toggle, hn, hi]
  simp only [parity, hb]
  fin_cases r <;>
    cases decide (parityBit (h:=h) 0 ∈ Z) <;>
    cases decide (parityBit (h:=h) 1 ∈ Z) <;>
    cases decide (parityBit (h:=h) 2 ∈ Z) <;> decide

lemma selected_toggle {h : Nat} (f : Input h → Bool) (r : Fin 3)
    (Z : Finset (Fin (dim h))) :
    selected f (toggle (parityBit r) Z) ↔ ¬selected f Z := by
  simp only [selected, decoded_toggle, parity_toggle]
  cases parity Z <;> cases f (decoded Z) <;> decide

theorem sum_multiplicity {h : Nat} (f : Input h → Bool) :
    (∑ Z : Finset (Fin (dim h)), multiplicity f Z) = size h := by
  classical
  have hc := paired_count (Finset.univ : Finset (Finset (Fin (dim h))))
    (selected f) (fun Z => Zᶜ) (fun Z => compl_compl Z)
    (by simp) (fun Z _ => selected_compl f Z)
  simp only [Finset.card_filter, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin] at hc
  change 2 * (∑ Z : Finset (Fin (dim h)), multiplicity f Z) = 2^(dim h) at hc
  have hp : 2^(dim h) = 2 * size h := by
    unfold size
    conv_lhs => rw [show dim h = (dim h-1)+1 by simp [dim]]
    simp [pow_succ, Nat.mul_comm]
  omega

theorem coordinate_balance {h : Nat} (f : Input h → Bool) (j : Fin (dim h)) :
    2 * (∑ Z : Finset (Fin (dim h)), if j ∈ Z then multiplicity f Z else 0) = size h := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, parityBit (h:=h) r ≠ j := by
    by_cases hj : parityBit (h:=h) 0 = j
    · refine ⟨1, ?_⟩
      intro he
      have h01 := parityBit_injective h (hj.trans he.symm)
      exact (by decide : (0 : Fin 3) ≠ 1) h01
    · exact ⟨0, hj⟩
  let F : Finset (Finset (Fin (dim h))) := Finset.univ.filter (fun Z => j ∈ Z)
  have hcF := paired_count (Finset.univ : Finset (Finset (Fin (dim h))))
    (fun Z => j ∈ Z) (toggle j) (toggle_twice j) (by simp)
    (by intro Z _; simp [mem_toggle])
  have hcF' : 2 * F.card = 2^(dim h) := by
    simpa only [F, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using hcF
  have hp : 2^(dim h) = 2 * size h := by
    unfold size
    conv_lhs => rw [show dim h = (dim h-1)+1 by simp [dim]]
    simp [pow_succ, Nat.mul_comm]
  have hFsize : F.card = size h := by omega
  have hpair := paired_count F (selected f) (toggle (parityBit r))
    (toggle_twice (parityBit r)) (by
      intro Z hZ
      simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_toggle,
        if_neg (Ne.symm hr)] using hZ)
    (fun Z _ => selected_toggle f r Z)
  have hs : (F.filter (selected f)).card =
      ∑ Z : Finset (Fin (dim h)), if j ∈ Z then multiplicity f Z else 0 := by
    rw [Finset.card_filter]
    simp only [F, Finset.sum_filter, multiplicity]
  rw [hs, hFsize] at hpair
  exact hpair

end Lib1572Labels

namespace Lib1572Fibers

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma compl_fiber_iff (R U Z : Finset α) (hUR : U ⊆ R) :
    Zᶜ ∩ R = R \ U ↔ Z ∩ R = U := by
  constructor
  · intro h
    ext i
    have he := Finset.ext_iff.mp h i
    have huR : i ∈ U → i ∈ R := fun hi => hUR hi
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at he ⊢
    tauto
  · intro h
    ext i
    have he := Finset.ext_iff.mp h i
    simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at he ⊢
    tauto

theorem fiber_count (R U : Finset α) (hUR : U ⊆ R) :
    ((Finset.univ : Finset (Finset α)).filter (fun Z => Z ∩ R = U)).card =
      2 ^ (Fintype.card α - R.card) := by
  classical
  have hc : ((Finset.univ : Finset (Finset α)).filter (fun Z => Z ∩ R = U)).card =
      (Finset.univ \ R).powerset.card := by
    apply Finset.card_bij (fun Z _ => Z \ R)
    · intro Z hZ
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
    · intro Z hZ Y hY he
      have hz := (Finset.mem_filter.mp hZ).2
      have hy := (Finset.mem_filter.mp hY).2
      ext i
      have h1 := Finset.ext_iff.mp he i
      have h2 := Finset.ext_iff.mp (hz.trans hy.symm) i
      simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
      tauto
    · intro B hB
      have hBR := Finset.mem_powerset.mp hB
      refine ⟨U ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext i
        have huR : i ∈ U → i ∈ R := fun hi => hUR hi
        have hbR : i ∈ B → i ∉ R := fun hi => (Finset.mem_sdiff.mp (hBR hi)).2
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      · ext i
        have huR : i ∈ U → i ∈ R := fun hi => hUR hi
        have hbR : i ∈ B → i ∉ R := fun hi => (Finset.mem_sdiff.mp (hBR hi)).2
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
  rw [hc, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ R)]
  simp

def fiber (a : Finset α → Nat) (R U : Finset α) : Nat :=
  ∑ Z : Finset α, if Z ∩ R = U then a Z else 0

theorem opposite_fibers (a : Finset α → Nat)
    (ha : ∀ Z, a Z + a Zᶜ = 1) (R U : Finset α) (hUR : U ⊆ R) :
    fiber a R U + fiber a R (R \ U) = 2 ^ (Fintype.card α - R.card) := by
  classical
  let e : Finset α ≃ Finset α :=
    ⟨fun Z => Zᶜ, fun Z => Zᶜ, fun Z => compl_compl Z, fun Z => compl_compl Z⟩
  have hs : (∑ Z : Finset α, if Z ∩ R = R \ U then a Z else 0) =
      ∑ Z : Finset α, if Z ∩ R = U then a Zᶜ else 0 := by
    apply Fintype.sum_equiv e
    intro Z
    have hh : (Z ∩ R = R \ U) ↔ Zᶜ ∩ R = U := by
      simpa only [compl_compl] using compl_fiber_iff R U Zᶜ hUR
    change (if Z ∩ R = R \ U then a Z else 0) =
      (if Zᶜ ∩ R = U then a (Zᶜ)ᶜ else 0)
    simp only [hh, compl_compl]
  unfold fiber
  rw [hs, ← Finset.sum_add_distrib]
  calc
    (∑ Z : Finset α, ((if Z ∩ R = U then a Z else 0) +
        (if Z ∩ R = U then a Zᶜ else 0))) =
        ∑ Z : Finset α, if Z ∩ R = U then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro Z hZ
      by_cases h : Z ∩ R = U <;> simp [h, ha Z]
    _ = ((Finset.univ : Finset (Finset α)).filter (fun Z => Z ∩ R = U)).card :=
      (Finset.card_filter _ _).symm
    _ = 2 ^ (Fintype.card α - R.card) := fiber_count R U hUR

end Lib1572Fibers

namespace Lib1572Labels

theorem multiplicity_compl {h : Nat} (f : Input h → Bool) (Z : Finset (Fin (dim h))) :
    multiplicity f Z + multiplicity f Zᶜ = 1 := by
  classical
  by_cases hz : selected f Z
  · have hn : ¬selected f Zᶜ := fun hc => (selected_compl f Z).mp hc hz
    simp [multiplicity, hz, hn]
  · have hc := (selected_compl f Z).mpr hz
    simp [multiplicity, hz, hc]

theorem fiber_balance {h : Nat} (f : Input h → Bool)
    (R U : Finset (Fin (dim h))) (hUR : U ⊆ R) :
    (∑ Z : Finset (Fin (dim h)), if Z ∩ R = U then multiplicity f Z else 0) +
      (∑ Z : Finset (Fin (dim h)), if Z ∩ R = R \ U then multiplicity f Z else 0) =
        2 ^ (dim h - R.card) := by
  simpa only [Lib1572Fibers.fiber, Fintype.card_fin] using
    Lib1572Fibers.opposite_fibers (multiplicity f) (multiplicity_compl f) R U hUR

end Lib1572Labels

namespace Lib1572Labels

theorem mem_probeSet {h : Nat} (x : Input h) (j : Fin (dim h)) :
    j ∈ probeSet x ↔ probe x j = true := by simp [probeSet]

theorem probe_input {h : Nat} (x : Input h) (i : Fin h) :
    probe x (inputIndex i) = x i := by
  simp [probe,inputIndex,i.isLt]

theorem probe_anchor {h : Nat} (x : Input h) : probe x (anchor h) = false := by
  simp [probe,anchor]

theorem probe_parity {h : Nat} (x : Input h) (i : Fin 3) :
    probe x (parityBit (h:=h) i) = decide (i.val = 0) := by
  have hh : ¬ h+1+i.val < h := by omega
  have he : h+1+i.val = h+1 ↔ i.val = 0 := by omega
  simp only [probe,parityBit,dif_neg hh,he]

theorem decoded_probe {h : Nat} (x : Input h) : decoded (probeSet x) = x := by
  funext i
  simp only [decoded,mem_probeSet,probe_input,probe_anchor]
  cases x i <;> decide

theorem parity_probe {h : Nat} (x : Input h) : parity (probeSet x) = true := by
  simp [parity,mem_probeSet,probe_parity]

theorem probe_selected {h : Nat} (f : Input h → Bool) (x : Input h) :
    selected f (probeSet x) ↔ f x = true := by
  rw [selected,parity_probe,decoded_probe]
  exact eq_comm

theorem multiplicity_probe {h : Nat} (f : Input h → Bool) (x : Input h) :
    multiplicity f (probeSet x) = if f x then 1 else 0 := by
  unfold multiplicity
  rw [probe_selected]
  by_cases hf : f x = true <;> simp only [hf, ite_true, ite_false]

theorem summary_lower {h : Nat} (Read : (Input h → Bool) → Input h → Prop)
    (hr : ∀ f x, Read f x ↔ f x = true) (b : Nat)
    (enc : (Input h → Bool) → (Fin b → Bool))
    (ans : (Fin b → Bool) → Input h → Bool)
    (ha : ∀ f x, ans (enc f) x = true ↔ Read f x) : 2^h ≤ b := by
  classical
  have hinj : Function.Injective enc := by
    intro f g he
    funext x
    have hf := (ha f x).trans (hr f x)
    have hg := (ha g x).trans (hr g x)
    rw [he] at hf
    have hi := hf.symm.trans hg
    cases hfx : f x <;> cases hgx : g x <;> simp_all
  have hc : 2^(2^h) ≤ 2^b := by
    simpa [Input,Fintype.card_fun] using Fintype.card_le_of_injective enc hinj
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

end Lib1572Labels

namespace Lib1572Final
open Lib1572Labels Lib1572Selector

def N (h : Nat) := dim h + (dim h+2)*size h
def optimum (h : Nat) := (dim h+2)*size h-1
def selector (h : Nat) (j : Fin (dim h)) : Fin (N h) :=
  ⟨j.val,by have := j.isLt; unfold N; omega⟩
def weight (h : Nat) (v : Fin (N h)) := if v.val < dim h then size h else 1

def Read {h : Nat} (G : Finset (Fin (N h) × Fin (N h))) (x : Input h) (B : Nat) : Prop :=
  ∃ C, coverPred G C ∧ C.sum (weight h) ≤ B ∧
    ∀ j, decide (selector h j ∉ C) = probe x j

theorem selector_injective (h : Nat) : Function.Injective (selector h) := by
  intro i j he
  exact Fin.ext (congrArg (fun v : Fin (N h) => v.val) he)

theorem weight_eq (h : Nat) (v : Fin (N h)) :
    weight h v = if v ∈ Finset.univ.image (selector h) then size h else 1 := by
  have hh : v ∈ Finset.univ.image (selector h) ↔ v.val < dim h := by
    constructor
    · intro hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact j.isLt
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v.val,hv⟩,Finset.mem_univ _,Fin.ext rfl⟩
  simp only [weight,hh]

theorem pin_iff {h : Nat} (x : Input h) (C : Finset (Fin (N h))) :
    (∀ j, decide (selector h j ∉ C) = probe x j) ↔
      ∀ j, selector h j ∉ C ↔ j ∈ probeSet x := by
  constructor
  · intro hp j
    rw [mem_probeSet,←hp j]
    simp
  · intro hp j
    have hh := hp j
    rw [mem_probeSet] at hh
    by_cases hm : selector h j ∈ C
    · have hz : probe x j = false := by
        cases he : probe x j <;> simp_all
      simp [hm,hz]
    · have hz : probe x j = true := hh.mp hm
      simp [hm,hz]

theorem graph_for (h : Nat) (f : Input h → Bool) :
    ∃ G : Finset (Fin (N h) × Fin (N h)),
      (∀ e ∈ G, e.1 < e.2) ∧
      (∃ C, coverPred G C ∧ C.sum (weight h) = optimum h) ∧
      (∀ C, coverPred G C → optimum h ≤ C.sum (weight h)) ∧
      (∀ y : Fin (N h) → Fin 3, (∀ e ∈ G, 2 ≤ (y e.1).val+(y e.2).val) →
        (dim h+1)*size h*2 ≤ ∑ v, weight h v*(y v).val) ∧
      (∑ v, weight h v) = (dim h+1)*size h*2 ∧
      (∀ R U : Finset (Fin (dim h)), U ⊆ R → ∀ B,
        (∃ T S, framePred G (selector h) R U T S ∧
          (T \ Finset.univ.image (selector h)).card ≤ B) ↔
            2*size h ≤ B+2^(dim h-R.card)) ∧
      ∀ x, (Read G x (optimum h) ↔ f x = true) ∧ Read G x (optimum h+1) := by
  classical
  let a := multiplicity f
  have hM : Mval (dim h) a = size h := sum_multiplicity f
  have hp : ∀ j, priceFn (dim h) a j = size h := coordinate_balance f
  have hW : Wval (dim h) a = dim h * size h := by
    simp only [Wval,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hn : N h = Nval (dim h) a := by
    unfold Nval N
    rw [hM,hW]
    ring
  obtain ⟨G,hG,htotal,hlp,hfit,hframe⟩ := fixed_graph_result (dim h) a (N h) hn
    (size h) hp (selector h) (fun _ => rfl) (weight h) (fun _ => rfl)
  have hB : Wval (dim h) a + 2*Mval (dim h) a = (dim h+2)*size h := by
    rw [hW,hM]
    ring
  have hTotal : 2*(Wval (dim h) a+Mval (dim h) a) = (dim h+1)*size h*2 := by
    rw [hW,hM]
    ring
  have hpos : 0 < size h := by unfold size; exact Nat.two_pow_pos _
  have hBpos : 0 < (dim h+2)*size h := Nat.mul_pos (by omega) hpos
  have ha : ∀ A, a A ≤ 1 := by intro A; unfold a Lib1572Labels.multiplicity; split_ifs <;> omega
  have hone : ∃ A, a A = 1 := by
    by_contra hh
    have hz : ∀ A, a A = 0 := by
      intro A
      have hle := ha A
      have hne : a A ≠ 1 := fun he => hh ⟨A,he⟩
      omega
    have hm0 : Mval (dim h) a = 0 := by simp [Mval,hz]
    omega
  have hfit' : ∀ A B,
      (∃ C, coverPred G C ∧ (∀ j, selector h j ∉ C ↔ j ∈ A) ∧
        C.sum (weight h) ≤ B) ↔ (dim h+2)*size h ≤ B+a A := by
    intro A B
    simpa only [hB] using hfit A B
  obtain ⟨hmin,hlower⟩ := binary_multiplicity_cover G (selector h) (weight h) a
    ((dim h+2)*size h) hBpos ha hone hfit'
  refine ⟨G,hG,hmin,hlower,?_,?_,?_,?_⟩
  · intro y hy
    simpa only [hTotal] using hlp y hy
  · simpa only [hTotal] using htotal
  · intro R U hUR B
    have hf : fiberFn (dim h) a R U + fiberFn (dim h) a R (R\U) =
        2^(dim h-R.card) := fiber_balance f R U hUR
    have hh := hframe R U hUR B
    rw [hM,Nat.add_assoc,hf] at hh
    exact hh
  · intro x
    have hr : ∀ B, Read G x B ↔ (dim h+2)*size h ≤ B+a (probeSet x) := by
      intro B
      rw [Read]
      have hh := hfit' (probeSet x) B
      simpa only [pin_iff,and_comm,and_left_comm,and_assoc] using hh
    rw [hr,hr]
    have ha' : a (probeSet x) = if f x then 1 else 0 := multiplicity_probe f x
    rw [ha']
    unfold optimum
    cases hf : f x <;> simp only [hf,ite_true,ite_false,Bool.false_eq_true,iff_false,iff_true]
      <;> omega

end Lib1572Final

end PEqualNP.Outside.L_lib_1572_aux

open PEqualNP.Outside.L_lib_1572_aux

theorem PEqualNP.Outside.L_lib_1572 : (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let cover := fun {N : Nat} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) =>
    ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let bip := fun {N : Nat} (G : Finset (Fin N × Fin N)) (D S : Finset (Fin N)) =>
    ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)
  let frame := fun {d n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin d → Fin n)
      (R U : Finset (Fin d)) (T S : Finset (Fin n)) =>
    bip G T S ∧ (∀ j, s j ∉ T ↔ j ∈ R) ∧ (∀ j ∈ R, s j ∈ S ↔ j ∈ U)
  ∀ h : Nat,
  let X := Fin h → Bool
  let F := X → Bool
  let d := h+4
  let M := 2^(d-1)
  let n := d+(d+2)*M
  let K := (d+2)*M-1
  let probe := fun (x : X) (j : Fin d) =>
    if t : j.val < h then x ⟨j.val,t⟩ else decide (j.val=h+1)
  ∃ (s : Fin d → Fin n) (w : Fin n → Nat) (G : F → Finset (Fin n × Fin n)),
    let D := Finset.univ.image s
    let read := fun (f : F) (x : X) (B : Nat) => ∃ C, cover (G f) C ∧ C.sum w ≤ B ∧
      ∀ j, decide (s j ∉ C)=probe x j
    Function.Injective s ∧ (∀ v, w v=if v ∈ D then M else 1) ∧
    (∀ f, (∀ e ∈ G f, e.1 < e.2) ∧
      (∃ C, cover (G f) C ∧ C.sum w=K) ∧ (∀ C, cover (G f) C → K ≤ C.sum w) ∧
      (∀ y : Fin n → Fin 3, (∀ e ∈ G f, 2 ≤ (y e.1).val+(y e.2).val) →
        (d+1)*M*2 ≤ ∑ v : Fin n, w v * (y v).val) ∧
      (∑ v : Fin n, w v)=(d+1)*M*2 ∧
      (∀ R U : Finset (Fin d), U ⊆ R → ∀ B : Nat,
        (∃ T S, frame (G f) s R U T S ∧ (T \ D).card ≤ B) ↔
          2*M ≤ B + 2^(d-R.card)) ∧
      ∀ x : X, (read f x K ↔ f x=true) ∧ read f x (K+1)) ∧
    ∀ (b : Nat) (enc : F → (Fin b → Bool)) (ans : (Fin b → Bool) → X → Bool),
      (∀ f x, ans (enc f) x=true ↔ read f x K) → 2^h ≤ b
) := by
  classical
  intro cover bip frame h X F d M n K probe
  have hdec_n : (fun a b : Fin n => Classical.propDecidable (a=b)) =
      instDecidableEqFin n := Subsingleton.elim _ _
  have hdec_d : (fun a b : Fin d => Classical.propDecidable (a=b)) =
      instDecidableEqFin d := Subsingleton.elim _ _
  simp +instances only [hdec_n,hdec_d]
  let G : (Lib1572Labels.Input h → Bool) →
      Finset (Fin (Lib1572Final.N h) × Fin (Lib1572Final.N h)) :=
    fun f => Classical.choose (Lib1572Final.graph_for h f)
  have hG := fun f => Classical.choose_spec (Lib1572Final.graph_for h f)
  refine ⟨Lib1572Final.selector h,Lib1572Final.weight h,G,
    Lib1572Final.selector_injective h,?_,?_,?_⟩
  · intro v
    exact Lib1572Final.weight_eq h v
  · intro f
    have hh := hG f
    dsimp only [cover,bip,frame,X,F,d,M,n,K,probe,G,
      Lib1572Final.N,Lib1572Final.Read,Lib1572Final.optimum,Lib1572Labels.Input,
      Lib1572Labels.probe,Lib1572Labels.size,Lib1572Labels.dim,
      Lib1572Selector.coverPred,Lib1572Selector.framePred,Lib1572Selector.bipPred] at hh ⊢
    convert hh using 1 <;> congr! <;> try simp only [decide_eq_decide]
  · intro b enc ans ha
    apply Lib1572Labels.summary_lower
      (fun f x => Lib1572Final.Read (G f) x (Lib1572Final.optimum h))
      (fun f x => ((hG f).2.2.2.2.2.2 x).1) b enc ans
    intro f x
    have hh := ha f x
    dsimp only [cover,X,F,d,M,n,K,probe,G,
      Lib1572Final.N,Lib1572Final.Read,Lib1572Final.optimum,Lib1572Labels.Input,
      Lib1572Labels.probe,Lib1572Labels.size,Lib1572Labels.dim,
      Lib1572Selector.coverPred] at hh ⊢
    convert hh using 1 <;> congr! <;> try simp only [decide_eq_decide]
