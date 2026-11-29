import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2459_aux

open Finset

private abbrev Elem {d : Nat} (n : Fin d → Nat) := (i : Fin d) × Fin (n i)

private def Gset {d : Nat} (n : Fin d → Nat) : Finset (Equiv.Perm (Elem n)) :=
  Finset.univ.filter (fun g => ∀ x, (g x).1 = x.1)

private abbrev isTrans {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y

private def symSet {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    Finset (Equiv.Perm (Elem n)) :=
  (Gset n).filter (fun g => ∀ j x, g (w j x) = w j (g x))

private def orbSet {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (v : Fin k → Equiv.Perm (Elem n))
    (f : Equiv.Perm (Elem n)) : Finset (Equiv.Perm (Elem n)) :=
  (Gset n).filter (fun z => ∃ g ∈ symSet w, ∃ p ∈ symSet v, ∀ x, z (g x) = p (f x))

private def glueCount {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (v : Fin k → Equiv.Perm (Elem n)) : Nat :=
  ((Gset n).image (orbSet w v)).card

private noncomputable def histCount {d h : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (l : Nat) : Nat := by
  classical
  exact ((symSet w).filter (fun g => orderOf g = l)).card

private lemma perm_apply_inv {α : Type*} (a : Equiv.Perm α) (x : α) : a (a⁻¹ x) = x :=
  Equiv.apply_symm_apply a x

private lemma perm_inv_apply {α : Type*} (a : Equiv.Perm α) (x : α) : a⁻¹ (a x) = x :=
  Equiv.symm_apply_apply a x

private lemma one_mem_Gset {d : Nat} (n : Fin d → Nat) : (1 : Equiv.Perm (Elem n)) ∈ Gset n := by
  simp [Gset]

private lemma mul_mem_Gset {d : Nat} {n : Fin d → Nat} {a b : Equiv.Perm (Elem n)}
    (ha : a ∈ Gset n) (hb : b ∈ Gset n) : a * b ∈ Gset n := by
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  intro x
  rw [Equiv.Perm.mul_apply, ha, hb]

private lemma inv_mem_Gset {d : Nat} {n : Fin d → Nat} {a : Equiv.Perm (Elem n)}
    (ha : a ∈ Gset n) : a⁻¹ ∈ Gset n := by
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro x
  have h1 := ha (a⁻¹ x)
  rw [perm_apply_inv] at h1
  exact h1.symm

private lemma pow_mem_Gset {d : Nat} {n : Fin d → Nat} {a : Equiv.Perm (Elem n)}
    (ha : a ∈ Gset n) : ∀ m : Nat, a ^ m ∈ Gset n := by
  intro m
  induction m with
  | zero => simpa using one_mem_Gset n
  | succ m ih => rw [pow_succ]; exact mul_mem_Gset ih ha

private lemma one_mem_symSet {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    (1 : Equiv.Perm (Elem n)) ∈ symSet w := by
  simp [symSet, one_mem_Gset]

private lemma mul_mem_symSet {d h : Nat} {n : Fin d → Nat} {w : Fin h → Equiv.Perm (Elem n)}
    {a b : Equiv.Perm (Elem n)} (ha : a ∈ symSet w) (hb : b ∈ symSet w) : a * b ∈ symSet w := by
  simp only [symSet, Finset.mem_filter] at ha hb ⊢
  refine ⟨mul_mem_Gset ha.1 hb.1, fun j x => ?_⟩
  simp only [Equiv.Perm.mul_apply, hb.2, ha.2]

private lemma inv_mem_symSet {d h : Nat} {n : Fin d → Nat} {w : Fin h → Equiv.Perm (Elem n)}
    {a : Equiv.Perm (Elem n)} (ha : a ∈ symSet w) : a⁻¹ ∈ symSet w := by
  simp only [symSet, Finset.mem_filter] at ha ⊢
  refine ⟨inv_mem_Gset ha.1, fun j x => ?_⟩
  apply a.injective
  rw [perm_apply_inv, ha.2, perm_apply_inv]

private lemma pow_mem_symSet {d h : Nat} {n : Fin d → Nat} {w : Fin h → Equiv.Perm (Elem n)}
    {a : Equiv.Perm (Elem n)} (ha : a ∈ symSet w) : ∀ m : Nat, a ^ m ∈ symSet w := by
  intro m
  induction m with
  | zero => simpa using one_mem_symSet w
  | succ m ih => rw [pow_succ]; exact mul_mem_symSet ih ha

private lemma symSet_card_pos {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    0 < (symSet w).card :=
  Finset.card_pos.mpr ⟨1, one_mem_symSet w⟩

private lemma burnside_glue {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (v : Fin k → Equiv.Perm (Elem n)) :
    glueCount w v * ((symSet w).card * (symSet v).card) =
      ∑ g ∈ symSet w, ∑ p ∈ symSet v,
        ((Gset n).filter (fun f => ∀ x, f (g x) = p (f x))).card := by
  let stab : Equiv.Perm (Elem n) → Finset (Equiv.Perm (Elem n) × Equiv.Perm (Elem n)) :=
    fun f => (symSet w ×ˢ symSet v).filter (fun gp => ∀ x, f (gp.1 x) = gp.2 (f x))
  have horb_self : ∀ f ∈ Gset n, f ∈ orbSet w v f := by
    intro f hf
    simp only [orbSet, Finset.mem_filter]
    exact ⟨hf, 1, one_mem_symSet w, 1, one_mem_symSet v, fun _ => rfl⟩
  have horb_eq : ∀ f ∈ Gset n, ∀ z ∈ orbSet w v f, orbSet w v z = orbSet w v f := by
    intro f hf z hz
    simp only [orbSet, Finset.mem_filter] at hz
    obtain ⟨hzG, g0, hg0, p0, hp0, hzf⟩ := hz
    ext y
    simp only [orbSet, Finset.mem_filter]
    constructor
    · rintro ⟨hyG, g, hg, p, hp, hyz⟩
      refine ⟨hyG, g * g0, mul_mem_symSet hg hg0, p * p0, mul_mem_symSet hp hp0, fun x => ?_⟩
      simp only [Equiv.Perm.mul_apply, hyz, hzf]
    · rintro ⟨hyG, g, hg, p, hp, hyf⟩
      refine ⟨hyG, g * g0⁻¹, mul_mem_symSet hg (inv_mem_symSet hg0),
        p * p0⁻¹, mul_mem_symSet hp (inv_mem_symSet hp0), fun x => ?_⟩
      simp only [Equiv.Perm.mul_apply]
      rw [hyf]
      congr 1
      apply p0.injective
      rw [perm_apply_inv, ← hzf, perm_apply_inv]
  have horb_stab : ∀ f ∈ Gset n, (orbSet w v f).card * (stab f).card = (symSet w).card * (symSet v).card := by
    intro f hf
    let φ : Equiv.Perm (Elem n) × Equiv.Perm (Elem n) → Equiv.Perm (Elem n) :=
      fun gp => gp.2 * f * gp.1⁻¹
    have hmaps : ∀ gp ∈ symSet w ×ˢ symSet v, φ gp ∈ orbSet w v f := by
      intro ⟨g, p⟩ hgp
      obtain ⟨hg, hp⟩ := Finset.mem_product.mp hgp
      have hgG : g ∈ Gset n := (Finset.mem_filter.mp hg).1
      have hpG : p ∈ Gset n := (Finset.mem_filter.mp hp).1
      simp only [orbSet, Finset.mem_filter]
      refine ⟨mul_mem_Gset (mul_mem_Gset hpG hf) (inv_mem_Gset hgG), g, hg, p, hp, fun x => ?_⟩
      simp [φ, Equiv.Perm.mul_apply]
    have hfib : ∀ z ∈ orbSet w v f,
        ((symSet w ×ˢ symSet v).filter (fun gp => φ gp = z)).card = (stab f).card := by
      intro z hz
      simp only [orbSet, Finset.mem_filter] at hz
      obtain ⟨_, g0, hg0, p0, hp0, hzf⟩ := hz
      refine Finset.card_bij (fun gp _ => (g0⁻¹ * gp.1, p0⁻¹ * gp.2)) ?_ ?_ ?_
      · intro ⟨g, p⟩ hgp
        simp only [Finset.mem_filter, Finset.mem_product] at hgp
        simp only [stab, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨mul_mem_symSet (inv_mem_symSet hg0) hgp.1.1,
                 mul_mem_symSet (inv_mem_symSet hp0) hgp.1.2⟩, fun x => ?_⟩
        apply p0.injective
        simp only [Equiv.Perm.mul_apply, perm_apply_inv]
        have h1 : φ (g, p) (g x) = z (g x) := by rw [hgp.2]
        have h2 : φ (g, p) (g x) = p (f x) := by simp [φ, Equiv.Perm.mul_apply]
        have h3 : z (g0 (g0⁻¹ (g x))) = p0 (f (g0⁻¹ (g x))) := hzf (g0⁻¹ (g x))
        rw [perm_apply_inv] at h3
        rw [← h3, ← h1, h2]
      · intro ⟨g1, p1⟩ _ ⟨g2, p2⟩ _ hEq
        have h1 : g0⁻¹ * g1 = g0⁻¹ * g2 := congrArg Prod.fst hEq
        have h2 : p0⁻¹ * p1 = p0⁻¹ * p2 := congrArg Prod.snd hEq
        exact Prod.ext (mul_left_cancel h1) (mul_left_cancel h2)
      · intro ⟨g', p'⟩ hgp'
        simp only [stab, Finset.mem_filter, Finset.mem_product] at hgp'
        refine ⟨(g0 * g', p0 * p'), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨mul_mem_symSet hg0 hgp'.1.1, mul_mem_symSet hp0 hgp'.1.2⟩, ?_⟩
          refine Equiv.ext (fun x => ?_)
          have h1 := hzf (g' (g'⁻¹ (g0⁻¹ x)))
          rw [perm_apply_inv, perm_apply_inv] at h1
          have h2 := hgp'.2 (g'⁻¹ (g0⁻¹ x))
          rw [perm_apply_inv] at h2
          simp only [φ, Equiv.Perm.mul_apply, mul_inv_rev]
          rw [← h2, ← h1]
        · exact Prod.ext (by group) (by group)
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_product] at hsum
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm
  have hpart : Gset n = ((Gset n).image (orbSet w v)).biUnion id := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hf
      exact ⟨orbSet w v f, ⟨f, hf, rfl⟩, horb_self f hf⟩
    · rintro ⟨O, ⟨f0, hf0, rfl⟩, hfO⟩
      exact (Finset.mem_filter.mp hfO).1
  have hpw : (((Gset n).image (orbSet w v) : Finset (Finset (Equiv.Perm (Elem n)))) :
      Set (Finset (Equiv.Perm (Elem n)))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨f1, hf1, rfl⟩ := hO1
    obtain ⟨f2, hf2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := horb_eq f1 hf1 z hz1
    have h2 := horb_eq f2 hf2 z hz2
    exact hne (h1.symm.trans h2)
  have hsum_O : ∀ O ∈ (Gset n).image (orbSet w v),
      ∑ f ∈ O, (stab f).card = (symSet w).card * (symSet v).card := by
    intro O hO
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hO
    have hpos : 0 < (orbSet w v f0).card := Finset.card_pos.mpr ⟨f0, horb_self f0 hf0⟩
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [Finset.mul_sum]
    have hterm : ∀ f ∈ orbSet w v f0,
        (orbSet w v f0).card * (stab f).card = (symSet w).card * (symSet v).card := by
      intro f hf
      have hfG : f ∈ Gset n := (Finset.mem_filter.mp hf).1
      rw [← horb_eq f0 hf0 f hf]
      exact horb_stab f hfG
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hLHS : glueCount w v * ((symSet w).card * (symSet v).card) = ∑ f ∈ Gset n, (stab f).card := by
    unfold glueCount
    calc ((Gset n).image (orbSet w v)).card * ((symSet w).card * (symSet v).card)
        = ∑ O ∈ (Gset n).image (orbSet w v), ((symSet w).card * (symSet v).card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ (Gset n).image (orbSet w v), ∑ f ∈ O, (stab f).card :=
          Finset.sum_congr rfl (fun O hO => (hsum_O O hO).symm)
      _ = ∑ f ∈ ((Gset n).image (orbSet w v)).biUnion id, (stab f).card :=
          (Finset.sum_biUnion hpw).symm
      _ = ∑ f ∈ Gset n, (stab f).card := by rw [← hpart]
  rw [hLHS]
  calc ∑ f ∈ Gset n, (stab f).card
      = ∑ f ∈ Gset n, ∑ g ∈ symSet w, ∑ p ∈ symSet v,
          if ∀ x, f (g x) = p (f x) then 1 else 0 := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        simp only [stab, Finset.card_filter, Finset.sum_product]
    _ = ∑ g ∈ symSet w, ∑ p ∈ symSet v, ∑ f ∈ Gset n,
          if ∀ x, f (g x) = p (f x) then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ g ∈ symSet w, ∑ p ∈ symSet v,
          ((Gset n).filter (fun f => ∀ x, f (g x) = p (f x))).card := by
        refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun p _ => ?_))
        rw [Finset.card_filter]

private lemma sym_free_of_trans {d h : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {g : Equiv.Perm (Elem n)} (hg : g ∈ symSet w) {x0 : Elem n} (hfix : g x0 = x0) :
    g = 1 := by
  have hcomm : ∀ j x, g (w j x) = w j (g x) := (Finset.mem_filter.mp hg).2
  refine Equiv.ext (fun y => ?_)
  change g y = y
  have hreach := hw x0 y
  induction hreach with
  | refl => exact hfix
  | tail _ hstep ih =>
    obtain ⟨j, hj | hj⟩ := hstep
    · rw [← hj, hcomm, ih]
    · apply (w j).injective
      rw [← hcomm, hj, ih]

private lemma sym_pow_free_of_trans {d h : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {g : Equiv.Perm (Elem n)} (hg : g ∈ symSet w)
    {a : Nat} (ha : a < orderOf g) (x : Elem n) (hfix : (g ^ a) x = x) : a = 0 := by
  have hga : g ^ a = 1 := sym_free_of_trans hw (pow_mem_symSet hg a) hfix
  have hdvd : orderOf g ∣ a := orderOf_dvd_of_pow_eq_one hga
  exact Nat.eq_zero_of_dvd_of_lt hdvd ha

private lemma mod_add_sub_cancel {m r : Nat} (hm : 0 < m) (hr : r < m) :
    ((r + 1) % m + m - 1) % m = r := by
  by_cases hlast : r + 1 = m
  · rw [hlast, Nat.mod_self, Nat.zero_add]
    have h1 : m - 1 = r := by omega
    rw [h1, Nat.mod_eq_of_lt hr]
  · have hlt : r + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : r + 1 + m - 1 = r + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma mod_sub_add_cancel {m r : Nat} (hm : 0 < m) (hr : r < m) :
    ((r + m - 1) % m + 1) % m = r := by
  by_cases hz : r = 0
  · have hlt : m - 1 < m := by omega
    rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hlt]
    have h1 : m - 1 + 1 = m := by omega
    rw [h1, Nat.mod_self]
  · have h1 : r + m - 1 = (r - 1) + m := by omega
    have hlt : r - 1 < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : r - 1 + 1 = r := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

private def sigmaM {d : Nat} (n : Fin d → Nat) (m : Nat) (hm : 0 < m)
    (hdvd : ∀ i, m ∣ n i) : Equiv.Perm (Elem n) :=
  let hbnd : ∀ (i : Fin d) (k : Fin (n i)) (r : Nat), r < m → (k.val / m) * m + r < n i := by
    intro i k r hr
    obtain ⟨t, ht⟩ := hdvd i
    have hk : k.val < t * m := lt_of_lt_of_eq k.isLt (by rw [ht, mul_comm])
    have hq : k.val / m < t := (Nat.div_lt_iff_lt_mul hm).mpr hk
    have h1 : (k.val / m + 1) * m ≤ t * m := Nat.mul_le_mul_right m hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : k.val / m * m + r < t * m := by omega
    exact lt_of_lt_of_eq h2 (by rw [mul_comm, ← ht])
  { toFun := fun x =>
      ⟨x.1, ⟨(x.2.val / m) * m + (x.2.val % m + 1) % m, hbnd x.1 x.2 _ (Nat.mod_lt _ hm)⟩⟩
    invFun := fun x =>
      ⟨x.1, ⟨(x.2.val / m) * m + (x.2.val % m + m - 1) % m, hbnd x.1 x.2 _ (Nat.mod_lt _ hm)⟩⟩
    left_inv := by
      intro ⟨i, k⟩
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only
      set b := k.val / m
      set r := k.val % m
      have hr : r < m := Nat.mod_lt _ hm
      have hr' : (r + 1) % m < m := Nat.mod_lt _ hm
      have hdiv : (b * m + (r + 1) % m) / m = b := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr', Nat.add_zero]
      have hmod : (b * m + (r + 1) % m) % m = (r + 1) % m := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
      rw [hdiv, hmod, mod_add_sub_cancel hm hr]
      have hdm := Nat.div_add_mod k.val m
      rw [mul_comm] at hdm
      exact hdm
    right_inv := by
      intro ⟨i, k⟩
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only
      set b := k.val / m
      set r := k.val % m
      have hr : r < m := Nat.mod_lt _ hm
      have hr' : (r + m - 1) % m < m := Nat.mod_lt _ hm
      have hdiv : (b * m + (r + m - 1) % m) / m = b := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr', Nat.add_zero]
      have hmod : (b * m + (r + m - 1) % m) % m = (r + m - 1) % m := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
      rw [hdiv, hmod, mod_sub_add_cancel hm hr]
      have hdm := Nat.div_add_mod k.val m
      rw [mul_comm] at hdm
      exact hdm }

private lemma sigmaM_eq_of_eq {d : Nat} (n : Fin d → Nat) {m1 m2 : Nat} (h : m1 = m2)
    (hm1 : 0 < m1) (hd1 : ∀ i, m1 ∣ n i) (hm2 : 0 < m2) (hd2 : ∀ i, m2 ∣ n i) :
    sigmaM n m1 hm1 hd1 = sigmaM n m2 hm2 hd2 := by
  subst h; rfl

private lemma sigmaM_mem_Gset {d : Nat} (n : Fin d → Nat) (m : Nat) (hm : 0 < m)
    (hdvd : ∀ i, m ∣ n i) : sigmaM n m hm hdvd ∈ Gset n := by
  simp [Gset, sigmaM]

private lemma sigmaM_pow_apply {d : Nat} (n : Fin d → Nat) (m : Nat) (hm : 0 < m)
    (hdvd : ∀ i, m ∣ n i) (a : Nat) (x : Elem n) :
    ((sigmaM n m hm hdvd ^ a) x).1 = x.1 ∧
    ((sigmaM n m hm hdvd ^ a) x).2.val = (x.2.val / m) * m + (x.2.val % m + a) % m := by
  induction a with
  | zero =>
    have hdm := Nat.div_add_mod x.2.val m
    rw [mul_comm] at hdm
    rw [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.mod_lt x.2.val hm), hdm]
    exact ⟨rfl, rfl⟩
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨h1, h2⟩ := ih
    set y := (sigmaM n m hm hdvd ^ a) x
    have hy1 : y.1 = x.1 := h1
    have hy2 : y.2.val = (x.2.val / m) * m + (x.2.val % m + a) % m := h2
    refine ⟨hy1, ?_⟩
    change (y.2.val / m) * m + (y.2.val % m + 1) % m = (x.2.val / m) * m + (x.2.val % m + (a + 1)) % m
    have hr' : (x.2.val % m + a) % m < m := Nat.mod_lt _ hm
    have hdiv : y.2.val / m = x.2.val / m := by
      rw [hy2, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr', Nat.add_zero]
    have hmod : y.2.val % m = (x.2.val % m + a) % m := by
      rw [hy2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    rw [hdiv, hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]

private lemma orderOf_sigmaM {d : Nat} (n : Fin d → Nat) (hN : 0 < ∑ i, n i)
    (m : Nat) (hm : 0 < m) (hdvd : ∀ i, m ∣ n i) :
    orderOf (sigmaM n m hm hdvd) = m := by
  have hpow : sigmaM n m hm hdvd ^ m = 1 := by
    refine Equiv.ext (fun ⟨i, k⟩ => ?_)
    have h := sigmaM_pow_apply n m hm hdvd m ⟨i, k⟩
    have hv : ((sigmaM n m hm hdvd ^ m) ⟨i, k⟩).2.val = k.val := by
      rw [h.2, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
      have hdm := Nat.div_add_mod k.val m
      rw [mul_comm] at hdm
      exact hdm
    have hfst : ((sigmaM n m hm hdvd ^ m) ⟨i, k⟩).1 = i := h.1
    change (sigmaM n m hm hdvd ^ m) ⟨i, k⟩ = ⟨i, k⟩
    generalize (sigmaM n m hm hdvd ^ m) ⟨i, k⟩ = y at hfst hv
    rcases y with ⟨iy, ky⟩
    dsimp only at hfst hv
    subst hfst
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
  have hdvd_ord : orderOf (sigmaM n m hm hdvd) ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (sigmaM n m hm hdvd) ≤ m := Nat.le_of_dvd hm hdvd_ord
  have hpos : 0 < orderOf (sigmaM n m hm hdvd) := orderOf_pos _
  have hne_lt : ∀ a, 0 < a → a < m → sigmaM n m hm hdvd ^ a ≠ 1 := by
    intro a ha0 ham heq
    have hex : ∃ i : Fin d, 0 < n i := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ i : Fin d, n i = 0 := Finset.sum_eq_zero (fun i _ => Nat.le_zero.mp (h0 i))
      omega
    obtain ⟨i0, hi0⟩ := hex
    let x0 : Elem n := ⟨i0, ⟨0, hi0⟩⟩
    have h1 := (sigmaM_pow_apply n m hm hdvd a x0).2
    rw [heq] at h1
    dsimp only [x0] at h1
    simp only [Equiv.Perm.coe_one, id_eq, Nat.zero_div, Nat.zero_mul, Nat.zero_mod,
      Nat.zero_add, Nat.mod_eq_of_lt ham] at h1
    omega
  by_contra hne
  have hlt : orderOf (sigmaM n m hm hdvd) < m := lt_of_le_of_ne hle hne
  exact hne_lt _ hpos hlt (pow_orderOf_eq_one _)

private lemma exists_conj_sigmaM {d h : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {g : Equiv.Perm (Elem n)} (hg : g ∈ symSet w) :
    ∃ (hdvd : ∀ i, orderOf g ∣ n i) (c : Equiv.Perm (Elem n)),
      c ∈ Gset n ∧ c * sigmaM n (orderOf g) (orderOf_pos g) hdvd = g * c := by
  classical
  set l := orderOf g
  have hl : 0 < l := orderOf_pos g
  have hgG : g ∈ Gset n := (Finset.mem_filter.mp hg).1
  have hgp_fst : ∀ (a : Nat) (x : Elem n), ((g ^ a) x).1 = x.1 := by
    intro a x
    exact (Finset.mem_filter.mp (pow_mem_Gset hgG a)).2 x
  have hfree : ∀ (a : Nat), a < l → ∀ x : Elem n, (g ^ a) x = x → a = 0 :=
    fun a ha x hfix => sym_pow_free_of_trans hw hg ha x hfix
  have hpow_l : g ^ l = 1 := pow_orderOf_eq_one g
  have hpow_mod : ∀ a : Nat, g ^ a = g ^ (a % l) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a l]
    rw [pow_add, pow_mul, hpow_l, one_pow, one_mul]
  let orb : Elem n → Finset (Elem n) :=
    fun x => (Finset.univ : Finset (Fin l)).image (fun r => (g ^ r.val) x)
  have horb_card : ∀ x, (orb x).card = l := by
    intro x
    have hinj : Function.Injective (fun r : Fin l => (g ^ r.val) x) := by
      intro r1 r2 hEq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : (g ^ (r2.val - r1.val)) x = x := by
          apply (g ^ r1.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact hEq.symm
        have := hfree (r2.val - r1.val) (by omega) x h1
        omega
      · have h1 : (g ^ (r1.val - r2.val)) x = x := by
          apply (g ^ r2.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact hEq
        have := hfree (r1.val - r2.val) (by omega) x h1
        omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have horb_mem_self : ∀ x, x ∈ orb x := by
    intro x
    refine Finset.mem_image.mpr ⟨⟨0, hl⟩, Finset.mem_univ _, by simp⟩
  have horb_eq : ∀ x y, y ∈ orb x → orb y = orb x := by
    intro x y hy
    obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hy
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨⟨(r.val + r0.val) % l, Nat.mod_lt _ hl⟩, ?_⟩
      rw [← hpow_mod, pow_add, Equiv.Perm.mul_apply]
    · rintro ⟨r, rfl⟩
      refine ⟨⟨(r.val + l - r0.val) % l, Nat.mod_lt _ hl⟩, ?_⟩
      rw [← hpow_mod, ← Equiv.Perm.mul_apply, ← pow_add]
      have h1 : r.val + l - r0.val + r0.val = r.val + l := by omega
      rw [h1, pow_add, hpow_l, mul_one]
  let fiber : Fin d → Finset (Elem n) := fun i => Finset.univ.filter (fun x => x.1 = i)
  have hfib_card : ∀ i, (fiber i).card = n i := by
    intro i
    have hbi : (fiber i).card = (Finset.univ : Finset (Fin (n i))).card := by
      refine Finset.card_bij
        (fun x hx => Eq.mp (congrArg (fun j => Fin (n j)) (Finset.mem_filter.mp hx).2) x.2)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 h
        have h1 : x1.1 = i := (Finset.mem_filter.mp hx1).2
        have h2 : x2.1 = i := (Finset.mem_filter.mp hx2).2
        cases x1; cases x2; dsimp at h1 h2; subst h1; subst h2
        exact Sigma.ext rfl (heq_of_eq h)
      · intro k _
        exact ⟨⟨i, k⟩, by simp [fiber], rfl⟩
    simpa using hbi
  let orbs : Fin d → Finset (Finset (Elem n)) := fun i => (fiber i).image orb
  have hfib_eq : ∀ i, fiber i = (orbs i).biUnion id := by
    intro i
    ext x
    simp only [orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hx
      exact ⟨orb x, ⟨x, hx, rfl⟩, horb_mem_self x⟩
    · rintro ⟨O, ⟨y, hy, rfl⟩, hxO⟩
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxO
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hgp_fst, hy]
  have horbs_pw : ∀ i, ((orbs i : Finset (Finset (Elem n))) : Set (Finset (Elem n))).PairwiseDisjoint id := by
    intro i O1 hO1 O2 hO2 hne
    simp only [orbs, Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨x1, _, rfl⟩ := hO1
    obtain ⟨x2, _, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((horb_eq x1 z hz1).symm.trans (horb_eq x2 z hz2))
  have horbs_card : ∀ i, (orbs i).card * l = n i := by
    intro i
    calc (orbs i).card * l
        = ∑ O ∈ orbs i, l := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ orbs i, O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
          exact (horb_card x).symm
      _ = ((orbs i).biUnion id).card := (Finset.card_biUnion (horbs_pw i)).symm
      _ = (fiber i).card := by rw [← hfib_eq i]
      _ = n i := hfib_card i
  have hdvd : ∀ i, l ∣ n i := fun i => ⟨(orbs i).card, by rw [mul_comm]; exact (horbs_card i).symm⟩
  have horbs_div : ∀ i, (orbs i).card = n i / l := by
    intro i
    have h1 := horbs_card i
    rw [← h1, Nat.mul_div_cancel _ hl]
  have hidx : ∀ i, Fin (n i / l) ≃ {O // O ∈ orbs i} := fun i =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, horbs_div i])).symm
  have hrep_ex : ∀ i (b : Fin (n i / l)), ∃ x : Elem n, x ∈ (hidx i b).1 := by
    intro i b
    obtain ⟨x, _, hO⟩ := Finset.mem_image.mp (hidx i b).2
    exact ⟨x, hO ▸ horb_mem_self x⟩
  let rep : ∀ i, Fin (n i / l) → Elem n := fun i b => (hrep_ex i b).choose
  have hrep_mem : ∀ i b, rep i b ∈ (hidx i b).1 := fun i b => (hrep_ex i b).choose_spec
  have hrep_orb : ∀ i b, orb (rep i b) = (hidx i b).1 := by
    intro i b
    obtain ⟨x, _, hxO⟩ := Finset.mem_image.mp (hidx i b).2
    rw [← hxO]
    exact horb_eq x (rep i b) (hxO ▸ hrep_mem i b)
  have hrep_fst : ∀ i b, (rep i b).1 = i := by
    intro i b
    have hmem : rep i b ∈ fiber i := by
      rw [hfib_eq i]
      exact Finset.mem_biUnion.mpr ⟨(hidx i b).1, (hidx i b).2, hrep_mem i b⟩
    exact (Finset.mem_filter.mp hmem).2
  have hdiv_lt : ∀ i (k : Fin (n i)), k.val / l < n i / l := by
    intro i k
    have h1 := horbs_card i
    rw [Nat.div_lt_iff_lt_mul hl, ← horbs_div i, h1]
    exact k.isLt
  let cFun : Elem n → Elem n := fun ⟨i, k⟩ =>
    (g ^ (k.val % l)) (rep i ⟨k.val / l, hdiv_lt i k⟩)
  have hcFun_fst : ∀ x, (cFun x).1 = x.1 := by
    intro ⟨i, k⟩
    dsimp only [cFun]
    rw [hgp_fst, hrep_fst]
  have hcFun_inj : Function.Injective cFun := by
    intro ⟨i1, k1⟩ ⟨i2, k2⟩ hEq
    have hi : i1 = i2 := by
      have h1 := congrArg Sigma.fst hEq
      have h2 := hcFun_fst ⟨i1, k1⟩
      have h3 := hcFun_fst ⟨i2, k2⟩
      exact h2.symm.trans (h1.trans h3)
    subst hi
    dsimp only [cFun] at hEq
    set b1 : Fin (n i1 / l) := ⟨k1.val / l, hdiv_lt i1 k1⟩
    set b2 : Fin (n i1 / l) := ⟨k2.val / l, hdiv_lt i1 k2⟩
    have hm1 : (g ^ (k1.val % l)) (rep i1 b1) ∈ orb (rep i1 b1) :=
      Finset.mem_image.mpr ⟨⟨k1.val % l, Nat.mod_lt _ hl⟩, Finset.mem_univ _, rfl⟩
    have hm2 : (g ^ (k2.val % l)) (rep i1 b2) ∈ orb (rep i1 b2) :=
      Finset.mem_image.mpr ⟨⟨k2.val % l, Nat.mod_lt _ hl⟩, Finset.mem_univ _, rfl⟩
    have horb_eq12 : orb (rep i1 b1) = orb (rep i1 b2) := by
      have h1 := horb_eq (rep i1 b1) _ hm1
      have h2 := horb_eq (rep i1 b2) _ hm2
      rw [hEq] at h1
      exact h1.symm.trans h2
    rw [hrep_orb, hrep_orb] at horb_eq12
    have hb : b1 = b2 := (hidx i1).injective (Subtype.ext horb_eq12)
    have hq : k1.val / l = k2.val / l := congrArg Fin.val hb
    rw [hb] at hEq
    have hr : k1.val % l = k2.val % l := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (g ^ (k2.val % l - k1.val % l)) (rep i1 b2) = rep i1 b2 := by
          apply (g ^ (k1.val % l)).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact hEq.symm
        have := hfree _ (by have := Nat.mod_lt k2.val hl; omega) _ h1
        omega
      · have h1 : (g ^ (k1.val % l - k2.val % l)) (rep i1 b2) = rep i1 b2 := by
          apply (g ^ (k2.val % l)).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact hEq
        have := hfree _ (by have := Nat.mod_lt k1.val hl; omega) _ h1
        omega
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    have h1 := Nat.div_add_mod k1.val l
    have h2 := Nat.div_add_mod k2.val l
    rw [hq] at h1
    change k1.val = k2.val
    omega
  let c : Equiv.Perm (Elem n) := Equiv.ofBijective cFun (Finite.injective_iff_bijective.mp hcFun_inj)
  refine ⟨hdvd, c, ?_, ?_⟩
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcFun_fst
  · refine Equiv.ext (fun ⟨i, k⟩ => ?_)
    change cFun (sigmaM n l hl hdvd ⟨i, k⟩) = g (cFun ⟨i, k⟩)
    set k' : Fin (n i) := (sigmaM n l hl hdvd ⟨i, k⟩).2
    have hk'v : k'.val = (k.val / l) * l + (k.val % l + 1) % l := rfl
    change (g ^ (k'.val % l)) (rep i ⟨k'.val / l, hdiv_lt i k'⟩) =
      g ((g ^ (k.val % l)) (rep i ⟨k.val / l, hdiv_lt i k⟩))
    set b := k.val / l
    set r := k.val % l
    have hr' : (r + 1) % l < l := Nat.mod_lt _ hl
    have hdiv : k'.val / l = b := by
      rw [hk'v, Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hr', Nat.add_zero]
    have hmod : k'.val % l = (r + 1) % l := by
      rw [hk'v, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have hbf : (⟨k'.val / l, hdiv_lt i k'⟩ : Fin (n i / l)) = ⟨b, hdiv_lt i k⟩ :=
      Fin.ext hdiv
    rw [hbf, hmod, ← hpow_mod (r + 1), pow_succ', Equiv.Perm.mul_apply]

private lemma orderOf_conj_perm {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Equiv.Perm α) : orderOf (f * g * f⁻¹) = orderOf g := by
  have hpow : ∀ a : Nat, (f * g * f⁻¹) ^ a = f * g ^ a * f⁻¹ := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, ih, pow_succ]; group
  apply orderOf_eq_orderOf_iff.mpr
  intro a
  rw [hpow a]
  constructor
  · intro h
    have h1 : f⁻¹ * (f * g ^ a * f⁻¹) * f = f⁻¹ * 1 * f := by rw [h]
    simpa [mul_assoc] using h1
  · intro h
    rw [h, mul_one, mul_inv_cancel]

private def centCount {d : Nat} (n : Fin d → Nat) (l : Nat) : Nat :=
  if h : 0 < l ∧ ∀ i, l ∣ n i then
    ((Gset n).filter (fun f => ∀ x, f (sigmaM n l h.1 h.2 x) = sigmaM n l h.1 h.2 (f x))).card
  else 0

private lemma centCount_pos {d : Nat} (n : Fin d → Nat) {l : Nat} (hl : 0 < l)
    (hdvd : ∀ i, l ∣ n i) : 0 < centCount n l := by
  unfold centCount
  rw [dif_pos ⟨hl, hdvd⟩]
  exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_Gset n, fun _ => rfl⟩⟩

private lemma card_conj_eq_cent {d h k : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {v : Fin k → Equiv.Perm (Elem n)} (hv : isTrans v)
    {g p : Equiv.Perm (Elem n)} (hg : g ∈ symSet w) (hp : p ∈ symSet v) :
    ((Gset n).filter (fun f => ∀ x, f (g x) = p (f x))).card =
      if orderOf g = orderOf p then centCount n (orderOf g) else 0 := by
  by_cases hEq : orderOf g = orderOf p
  · rw [if_pos hEq]
    obtain ⟨hdvd, c1, hc1G, hc1⟩ := exists_conj_sigmaM hw hg
    obtain ⟨hdvd2, c2, hc2G, hc2⟩ := exists_conj_sigmaM hv hp
    unfold centCount
    rw [dif_pos ⟨orderOf_pos g, hdvd⟩]
    have hσeq : sigmaM n (orderOf g) (orderOf_pos g) hdvd =
        sigmaM n (orderOf p) (orderOf_pos p) hdvd2 :=
      sigmaM_eq_of_eq n hEq (orderOf_pos g) hdvd (orderOf_pos p) hdvd2
    rw [← hσeq] at hc2
    set σ := sigmaM n (orderOf g) (orderOf_pos g) hdvd
    refine Finset.card_bij (fun f _ => c2⁻¹ * f * c1) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter] at hf ⊢
      refine ⟨mul_mem_Gset (mul_mem_Gset (inv_mem_Gset hc2G) hf.1) hc1G, fun x => ?_⟩
      apply c2.injective
      have h1 : c1 (σ x) = g (c1 x) := Equiv.congr_fun hc1 x
      have h2 : c2 (σ (c2⁻¹ (f (c1 x)))) = p (c2 (c2⁻¹ (f (c1 x)))) := Equiv.congr_fun hc2 _
      simp only [Equiv.Perm.mul_apply, perm_apply_inv] at h2 ⊢
      rw [h1, hf.2, ← h2]
    · intro f1 _ f2 _ h
      exact mul_left_cancel (mul_right_cancel h)
    · intro f hf
      simp only [Finset.mem_filter] at hf
      refine ⟨c2 * f * c1⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter]
      refine ⟨mul_mem_Gset (mul_mem_Gset hc2G hf.1) (inv_mem_Gset hc1G), fun x => ?_⟩
      have h1 : c1 (σ (c1⁻¹ x)) = g x := by
        have := Equiv.congr_fun hc1 (c1⁻¹ x)
        simpa [Equiv.Perm.mul_apply] using this
      have h1' : σ (c1⁻¹ x) = c1⁻¹ (g x) := by
        apply c1.injective
        rw [perm_apply_inv, h1]
      have h2 : c2 (σ (f (c1⁻¹ x))) = p (c2 (f (c1⁻¹ x))) := Equiv.congr_fun hc2 (f (c1⁻¹ x))
      simp only [Equiv.Perm.mul_apply]
      rw [← h1', hf.2, h2]
  · rw [if_neg hEq]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hfp
    have hconj : p = f * g * f⁻¹ := by
      refine Equiv.ext (fun x => ?_)
      have h1 := hfp (f⁻¹ x)
      simpa [Equiv.Perm.mul_apply] using h1.symm
    have hord : orderOf p = orderOf g := by
      rw [hconj]
      exact orderOf_conj_perm f g
    exact hEq hord.symm

private lemma histCount_zero_of_not_dvd {d h : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w) {l : Nat}
    (hnot : ¬(0 < l ∧ ∀ i, l ∣ n i)) : histCount w l = 0 := by
  classical
  unfold histCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg hord
  apply hnot
  refine ⟨hord ▸ orderOf_pos g, ?_⟩
  obtain ⟨hdvd, _⟩ := exists_conj_sigmaM hw hg
  rwa [hord] at hdvd

private lemma glue_formula {d h k : Nat} {n : Fin d → Nat} (hNpos : 0 < ∑ i, n i)
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {v : Fin k → Equiv.Perm (Elem n)} (hv : isTrans v) :
    glueCount w v * ((symSet w).card * (symSet v).card) =
      ∑ l ∈ Finset.Icc 1 (∑ i, n i), centCount n l * histCount w l * histCount v l := by
  classical
  set N := ∑ i, n i
  have hord_mem : ∀ {r : Nat} (u : Fin r → Equiv.Perm (Elem n)), isTrans u →
      ∀ g ∈ symSet u, orderOf g ∈ Finset.Icc 1 N := by
    intro r u hu g hg
    obtain ⟨hdvd, _⟩ := exists_conj_sigmaM hu hg
    exact Finset.mem_Icc.mpr ⟨orderOf_pos g, Nat.le_of_dvd hNpos (Finset.dvd_sum (fun i _ => hdvd i))⟩
  rw [burnside_glue w v]
  calc ∑ g ∈ symSet w, ∑ p ∈ symSet v,
        ((Gset n).filter (fun f => ∀ x, f (g x) = p (f x))).card
      = ∑ g ∈ symSet w, ∑ p ∈ symSet v,
          if orderOf g = orderOf p then centCount n (orderOf g) else 0 :=
        Finset.sum_congr rfl (fun g hg => Finset.sum_congr rfl (fun p hp => card_conj_eq_cent hw hv hg hp))
    _ = ∑ g ∈ symSet w, centCount n (orderOf g) * histCount v (orderOf g) := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 1
        unfold histCount
        congr 1
        ext p
        simp [Finset.mem_filter, eq_comm]
    _ = ∑ l ∈ Finset.Icc 1 N, ∑ g ∈ (symSet w).filter (fun g => orderOf g = l),
          centCount n (orderOf g) * histCount v (orderOf g) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun g hg => hord_mem w hw g hg) _
    _ = ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount w l * histCount v l := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have hcongr : ∑ g ∈ (symSet w).filter (fun g => orderOf g = l),
            centCount n (orderOf g) * histCount v (orderOf g) =
            ∑ _g ∈ (symSet w).filter (fun g => orderOf g = l),
              centCount n l * histCount v l :=
          Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2])
        rw [hcongr, Finset.sum_const, smul_eq_mul]
        unfold histCount
        ring

private def addModN (N : Nat) (hN : 0 < N) (c : Nat) : Equiv.Perm (Fin N) :=
  { toFun := fun t => ⟨(t.val + c) % N, Nat.mod_lt _ hN⟩
    invFun := fun t => ⟨(t.val + (N - c % N)) % N, Nat.mod_lt _ hN⟩
    left_inv := by
      intro t
      apply Fin.ext
      dsimp only
      have hcm : c % N < N := Nat.mod_lt _ hN
      have h1 : ((t.val + c) % N + (N - c % N)) % N = (t.val + c + (N - c % N)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : t.val + c + (N - c % N) = t.val + N * (c / N + 1) := by
        have hdm := Nat.div_add_mod c N
        have : N * (c / N + 1) = N * (c / N) + N := by ring
        omega
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
    right_inv := by
      intro t
      apply Fin.ext
      dsimp only
      have hcm : c % N < N := Nat.mod_lt _ hN
      have h1 : ((t.val + (N - c % N)) % N + c) % N = (t.val + (N - c % N) + c) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : t.val + (N - c % N) + c = t.val + N * (c / N + 1) := by
        have hdm := Nat.div_add_mod c N
        have : N * (c / N + 1) = N * (c / N) + N := by ring
        omega
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt] }

private lemma addModN_pow (N : Nat) (hN : 0 < N) (c a : Nat) (t : Fin N) :
    ((addModN N hN c ^ a) t).val = (t.val + a * c) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt t.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((addModN N hN c ^ a) t).val + c) % N = (t.val + (a + 1) * c) % N
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]

private lemma exists_cyclic_two_test {d : Nat} (n : Fin d → Nat) (hN3 : 3 ≤ ∑ i, n i)
    (m : Nat) (hm : 0 < m) (hdvd : ∀ i, m ∣ n i) :
    ∃ z : Fin 2 → Equiv.Perm (Elem n), isTrans z ∧
      ∀ g : Equiv.Perm (Elem n), g ∈ symSet z ↔ ∃ r : Fin m, g = sigmaM n m hm hdvd ^ r.val := by
  set N := ∑ i, n i
  have hNpos : 0 < N := by omega
  have hdvdN : m ∣ N := Finset.dvd_sum (fun i _ => hdvd i)
  set q := N / m
  have hqm : q * m = N := Nat.div_mul_cancel hdvdN
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, Nat.zero_mul] at hqm
    omega
  let B := (i : Fin d) × Fin (n i / m)
  have hcardB : Fintype.card B = q := by
    simp only [B, Fintype.card_sigma, Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right hm
    rw [Finset.sum_mul, hqm]
    refine Finset.sum_congr rfl (fun i _ => Nat.div_mul_cancel (hdvd i))
  let eB : B ≃ Fin q := Fintype.equivFinOfCardEq hcardB
  have hdiv_lt : ∀ i (k : Fin (n i)), k.val / m < n i / m := by
    intro i k
    rw [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel (hdvd i)]
    exact k.isLt
  have hmul_add_lt : ∀ i (b : Fin (n i / m)) (r : Fin m), b.val * m + r.val < n i := by
    intro i b r
    have h1 : (b.val + 1) * m ≤ (n i / m) * m := Nat.mul_le_mul_right m b.isLt
    rw [Nat.add_mul, Nat.one_mul, Nat.div_mul_cancel (hdvd i)] at h1
    omega
  let eS : Elem n ≃ B × Fin m :=
    { toFun := fun ⟨i, k⟩ => (⟨i, ⟨k.val / m, hdiv_lt i k⟩⟩, ⟨k.val % m, Nat.mod_lt _ hm⟩)
      invFun := fun ⟨⟨i, b⟩, r⟩ => ⟨i, ⟨b.val * m + r.val, hmul_add_lt i b r⟩⟩
      left_inv := by
        intro ⟨i, k⟩
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only
        have h1 := Nat.div_add_mod k.val m
        rw [mul_comm] at h1
        exact h1
      right_inv := by
        rintro ⟨⟨i, b⟩, r⟩
        refine Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))) (Fin.ext ?_)
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  let eQM : Fin q × Fin m ≃ Fin N :=
    { toFun := fun ⟨a, r⟩ => ⟨r.val * q + a.val, by
        have h1 : (r.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q r.isLt
        rw [Nat.add_mul, Nat.one_mul, mul_comm m q, hqm] at h1
        omega⟩
      invFun := fun t => (⟨t.val % q, Nat.mod_lt _ hqpos⟩, ⟨t.val / q, by
        rw [Nat.div_lt_iff_lt_mul hqpos, mul_comm, hqm]
        exact t.isLt⟩)
      left_inv := by
        rintro ⟨a, r⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      right_inv := by
        intro t
        apply Fin.ext
        dsimp only
        have h1 := Nat.div_add_mod t.val q
        rw [mul_comm] at h1
        exact h1 }
  let eN : Elem n ≃ Fin N := eS.trans ((Equiv.prodCongr eB (Equiv.refl (Fin m))).trans eQM)
  let conj : Equiv.Perm (Fin N) → Equiv.Perm (Elem n) := fun τ => eN.trans (τ.trans eN.symm)
  have hconj_apply : ∀ τ x, conj τ x = eN.symm (τ (eN x)) := fun _ _ => rfl
  have hconj_mul : ∀ τ1 τ2, conj (τ1 * τ2) = conj τ1 * conj τ2 := by
    intro τ1 τ2
    refine Equiv.ext (fun x => by simp [conj, Equiv.Perm.mul_apply])
  have hconj_pow : ∀ τ (a : Nat), conj (τ ^ a) = conj τ ^ a := by
    intro τ a
    induction a with
    | zero => refine Equiv.ext (fun x => by simp [conj])
    | succ a ih => rw [pow_succ, pow_succ, hconj_mul, ih]
  have hconj_sigma : conj (addModN N hNpos q) = sigmaM n m hm hdvd := by
    refine Equiv.ext (fun ⟨i, k⟩ => ?_)
    apply eN.injective
    rw [hconj_apply, Equiv.apply_symm_apply]
    apply Fin.ext
    set k' : Fin (n i) := (sigmaM n m hm hdvd ⟨i, k⟩).2
    have hk'v : k'.val = (k.val / m) * m + (k.val % m + 1) % m := rfl
    change ((k.val % m) * q + (eB ⟨i, ⟨k.val / m, hdiv_lt i k⟩⟩).val + q) % N =
      (k'.val % m) * q + (eB ⟨i, ⟨k'.val / m, hdiv_lt i k'⟩⟩).val
    set a := (eB ⟨i, ⟨k.val / m, hdiv_lt i k⟩⟩).val
    have ha : a < q := (eB _).isLt
    set b := k.val / m
    set r := k.val % m
    have hr : r < m := Nat.mod_lt _ hm
    have hr' : (r + 1) % m < m := Nat.mod_lt _ hm
    have hdiv : k'.val / m = b := by
      rw [hk'v, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr', Nat.add_zero]
    have hmod : k'.val % m = (r + 1) % m := by
      rw [hk'v, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have hbf : (⟨i, ⟨k'.val / m, hdiv_lt i k'⟩⟩ : B) = ⟨i, ⟨b, hdiv_lt i k⟩⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext hdiv))
    rw [hbf, hmod]
    by_cases hlast : r + 1 = m
    · rw [hlast, Nat.mod_self, Nat.zero_mul, Nat.zero_add]
      have h1 : r * q + a + q = N + a := by
        have hm' : r * q + q = N := by
          calc r * q + q = (r + 1) * q := by ring
            _ = m * q := by rw [hlast]
            _ = q * m := mul_comm m q
            _ = N := hqm
        linarith
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hlt : r + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : r * q + a + q = (r + 1) * q + a := by ring
      rw [h1, Nat.mod_eq_of_lt]
      have h2 : (r + 1) * q + q ≤ N := by
        have hle : r + 2 ≤ m := by omega
        calc (r + 1) * q + q = (r + 2) * q := by ring
          _ ≤ m * q := Nat.mul_le_mul_right q hle
          _ = q * m := mul_comm m q
          _ = N := hqm
      linarith
  have hτ1_ex : ∃ τ1 : Equiv.Perm (Fin N),
      (∀ t, τ1 (addModN N hNpos q t) = addModN N hNpos q (τ1 t)) ∧
      (∀ k : Fin N, (∀ t, τ1 (addModN N hNpos k.val t) = addModN N hNpos k.val (τ1 t)) → q ∣ k.val) := by
    by_cases hq1 : q = 1
    · refine ⟨1, fun _ => rfl, fun k _ => by rw [hq1]; exact one_dvd _⟩
    · by_cases hm1 : m = 1
      · have hqN : q = N := by rw [hm1, mul_one] at hqm; exact hqm
        let τ1 : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hNpos⟩ ⟨1, by omega⟩
        refine ⟨τ1, ?_, ?_⟩
        · have hadd : ∀ t : Fin N, addModN N hNpos q t = t := by
            intro t
            apply Fin.ext
            change (t.val + q) % N = t.val
            rw [hqN, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          intro t
          rw [hadd t, hadd (τ1 t)]
        · intro k hk
          rw [hqN]
          suffices hk0 : k.val = 0 by rw [hk0]; exact dvd_zero _
          by_contra hkne
          by_cases hk1 : k.val = 1
          · have h1 := hk ⟨1, by omega⟩
            have hL : addModN N hNpos k.val ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
              apply Fin.ext; change (1 + k.val) % N = 2; rw [hk1, Nat.mod_eq_of_lt (by omega)]
            have hR1 : τ1 ⟨1, by omega⟩ = ⟨0, hNpos⟩ := Equiv.swap_apply_right _ _
            have hR2 : addModN N hNpos k.val ⟨0, hNpos⟩ = ⟨1, by omega⟩ := by
              apply Fin.ext; change (0 + k.val) % N = 1; rw [hk1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            have hL2 : τ1 ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            rw [hL, hL2, hR1, hR2] at h1
            have := congrArg Fin.val h1; dsimp at this; omega
          · have h1 := hk ⟨0, hNpos⟩
            have hL : addModN N hNpos k.val ⟨0, hNpos⟩ = k := by
              apply Fin.ext; change (0 + k.val) % N = k.val; rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
            have hL2 : τ1 k = k :=
              Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hR1 : τ1 ⟨0, hNpos⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
            rw [hL, hL2, hR1] at h1
            have hv := congrArg Fin.val h1
            change k.val = (1 + k.val) % N at hv
            by_cases hlast : 1 + k.val = N
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hq2 : 2 ≤ q := by omega
        have hm2 : 2 ≤ m := by omega
        have hqltN : q < N := by
          have : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
          omega
        have hmodq_add : ∀ a : Nat, (a + q) % N % q = a % q := by
          intro a
          have h1 : (a + q) % N % q = (a + q) % q := Nat.mod_mod_of_dvd (a + q) ⟨m, hqm.symm⟩
          rw [h1, Nat.add_mod_right]
        have hmodq_sub : ∀ a : Nat, (a + (N - q)) % N % q = a % q := by
          intro a
          have h1 : (a + (N - q)) % N % q = (a + (N - q)) % q :=
            Nat.mod_mod_of_dvd _ ⟨m, hqm.symm⟩
          rw [h1]
          have hNq : N - q = (m - 1) * q := by
            have hmq : (m - 1) * q + q = N := by
              calc (m - 1) * q + q = (m - 1 + 1) * q := by ring
                _ = m * q := by rw [Nat.sub_add_cancel (by omega)]
                _ = q * m := mul_comm m q
                _ = N := hqm
            omega
          rw [hNq, Nat.add_mul_mod_self_right]
        let τ1 : Equiv.Perm (Fin N) :=
          { toFun := fun t => if t.val % q = 0 then addModN N hNpos q t else t
            invFun := fun t => if t.val % q = 0 then (addModN N hNpos q)⁻¹ t else t
            left_inv := by
              intro t
              dsimp only
              by_cases h0 : t.val % q = 0
              · rw [if_pos h0]
                have h0' : (addModN N hNpos q t).val % q = 0 := by
                  change (t.val + q) % N % q = 0
                  rw [hmodq_add, h0]
                rw [if_pos h0', perm_inv_apply]
              · rw [if_neg h0, if_neg h0]
            right_inv := by
              intro t
              dsimp only
              by_cases h0 : t.val % q = 0
              · rw [if_pos h0]
                have h0' : ((addModN N hNpos q)⁻¹ t).val % q = 0 := by
                  change (t.val + (N - q % N)) % N % q = 0
                  rw [Nat.mod_eq_of_lt hqltN, hmodq_sub, h0]
                rw [if_pos h0', perm_apply_inv]
              · rw [if_neg h0, if_neg h0] }
        refine ⟨τ1, ?_, ?_⟩
        · intro t
          change (if (t.val + q) % N % q = 0 then addModN N hNpos q (addModN N hNpos q t)
                  else addModN N hNpos q t) =
            addModN N hNpos q (if t.val % q = 0 then addModN N hNpos q t else t)
          rw [hmodq_add]
          by_cases h0 : t.val % q = 0
          · rw [if_pos h0, if_pos h0]
          · rw [if_neg h0, if_neg h0]
        · intro k hk
          have h0 := hk ⟨0, hNpos⟩
          have hL : addModN N hNpos k.val ⟨0, hNpos⟩ = k := by
            apply Fin.ext; change (0 + k.val) % N = k.val; rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
          have hR : τ1 ⟨0, hNpos⟩ = ⟨q, hqltN⟩ := by
            change (if 0 % q = 0 then addModN N hNpos q ⟨0, hNpos⟩ else ⟨0, hNpos⟩) = ⟨q, hqltN⟩
            rw [if_pos (Nat.zero_mod q)]
            apply Fin.ext
            change (0 + q) % N = q
            rw [Nat.zero_add, Nat.mod_eq_of_lt hqltN]
          rw [hL, hR] at h0
          have hne : τ1 k ≠ k := by
            rw [h0]
            intro heq
            have hv := congrArg Fin.val heq
            change (q + k.val) % N = k.val at hv
            by_cases hlt : q + k.val < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hsub : (q + k.val) % N = q + k.val - N := by
                have h1 : q + k.val = (q + k.val - N) + N := by omega
                conv_lhs => rw [h1]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hv; omega
          by_contra hndvd
          have hnz : k.val % q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
          have hfix : τ1 k = k := by
            change (if k.val % q = 0 then addModN N hNpos q k else k) = k
            rw [if_neg hnz]
          exact hne hfix
  obtain ⟨τ1, hτ1_comm, hτ1_only⟩ := hτ1_ex
  let z0 : Equiv.Perm (Elem n) := conj (addModN N hNpos 1)
  let z1 : Equiv.Perm (Elem n) := conj τ1
  let z : Fin 2 → Equiv.Perm (Elem n) := ![z0, z1]
  refine ⟨z, ?_, ?_⟩
  · intro x y
    have hpow_step : ∀ (a : Nat) (u : Elem n),
        Relation.ReflTransGen (fun v w => ∃ j : Fin 2, z j v = w ∨ z j w = v) u ((z0 ^ a) u) := by
      intro a u
      induction a with
      | zero => exact Relation.ReflTransGen.refl
      | succ a ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact Relation.ReflTransGen.tail ih ⟨0, Or.inl rfl⟩
    let a := ((eN y).val + N - (eN x).val) % N
    have hreach : (z0 ^ a) x = y := by
      apply eN.injective
      rw [← hconj_pow, hconj_apply, Equiv.apply_symm_apply]
      apply Fin.ext
      rw [addModN_pow, mul_one]
      dsimp only [a]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : (eN x).val + ((eN y).val + N - (eN x).val) = (eN y).val + N := by
        have := (eN x).isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (eN y).isLt]
    rw [← hreach]
    exact hpow_step a x
  · intro g
    constructor
    · intro hg
      have hcomm0 : ∀ x, g (z0 x) = z0 (g x) := (Finset.mem_filter.mp hg).2 0
      have hcomm1 : ∀ x, g (z1 x) = z1 (g x) := (Finset.mem_filter.mp hg).2 1
      let x0 : Elem n := eN.symm ⟨0, hNpos⟩
      let k : Fin N := eN (g x0)
      have hg_eq : g = conj (addModN N hNpos k.val) := by
        have hstep : ∀ a : Nat, g ((z0 ^ a) x0) = (z0 ^ a) (g x0) := by
          intro a
          induction a with
          | zero => simp
          | succ a ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcomm0, ih]
        refine Equiv.ext (fun x => ?_)
        let a := (eN x).val
        have hxa : (z0 ^ a) x0 = x := by
          apply eN.injective
          rw [← hconj_pow, hconj_apply, Equiv.apply_symm_apply]
          apply Fin.ext
          rw [addModN_pow, mul_one]
          simp [x0, a, Nat.mod_eq_of_lt (eN x).isLt]
        rw [← hxa, hstep a]
        have hL : (z0 ^ a) (g x0) = eN.symm ((addModN N hNpos 1 ^ a) k) := by
          change (conj (addModN N hNpos 1) ^ a) (g x0) = _
          rw [← hconj_pow, hconj_apply]
        rw [hL, hconj_apply, hxa]
        congr 1
        apply Fin.ext
        rw [addModN_pow, mul_one]
        change (k.val + a) % N = (a + k.val) % N
        rw [add_comm]
      have hcomm_τ1 : ∀ t : Fin N, τ1 (addModN N hNpos k.val t) = addModN N hNpos k.val (τ1 t) := by
        intro t
        have h1 := hcomm1 (eN.symm t)
        rw [hg_eq] at h1
        have h2 := congrArg eN h1
        simpa [z1, conj] using h2.symm
      have hqdvd : q ∣ k.val := hτ1_only k hcomm_τ1
      have hrlt : k.val / q < m := by
        rw [Nat.div_lt_iff_lt_mul hqpos, mul_comm, hqm]
        exact k.isLt
      refine ⟨⟨k.val / q, hrlt⟩, ?_⟩
      rw [hg_eq, ← hconj_sigma, ← hconj_pow]
      congr 1
      refine Equiv.ext (fun t => Fin.ext ?_)
      rw [addModN_pow]
      change (t.val + k.val) % N = (t.val + k.val / q * q) % N
      rw [Nat.div_mul_cancel hqdvd]
    · rintro ⟨r, rfl⟩
      simp only [symSet, Finset.mem_filter]
      refine ⟨pow_mem_Gset (sigmaM_mem_Gset n m hm hdvd) r.val, ?_⟩
      suffices h1 : ∀ j x, sigmaM n m hm hdvd (z j x) = z j (sigmaM n m hm hdvd x) by
        have hpow : ∀ a j x, (sigmaM n m hm hdvd ^ a) (z j x) = z j ((sigmaM n m hm hdvd ^ a) x) := by
          intro a
          induction a with
          | zero => intro _ _; rfl
          | succ a ih =>
            intro j x
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h1]
        exact hpow r.val
      intro j x
      fin_cases j
      · change sigmaM n m hm hdvd (z0 x) = z0 (sigmaM n m hm hdvd x)
        rw [← hconj_sigma]
        simp only [z0, conj, Equiv.trans_apply, Equiv.apply_symm_apply]
        congr 1
        apply Fin.ext
        change (((eN x).val + 1) % N + q) % N = (((eN x).val + q) % N + 1) % N
        have h1 : (((eN x).val + 1) % N + q) % N = ((eN x).val + 1 + q) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (((eN x).val + q) % N + 1) % N = ((eN x).val + q + 1) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, h2]
        congr 1
        omega
      · change sigmaM n m hm hdvd (z1 x) = z1 (sigmaM n m hm hdvd x)
        rw [← hconj_sigma]
        simp only [z1, conj, Equiv.trans_apply, Equiv.apply_symm_apply]
        congr 1
        exact (hτ1_comm (eN x)).symm

private lemma histCount_one {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    histCount w 1 = 1 := by
  classical
  unfold histCount
  have hset : (symSet w).filter (fun g => orderOf g = 1) = {1} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_singleton, orderOf_eq_one_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ one_mem_symSet w, h⟩⟩
  rw [hset, Finset.card_singleton]

private lemma sum_histCount {d h : Nat} {n : Fin d → Nat} (hNpos : 0 < ∑ i, n i)
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w) :
    ∑ l ∈ Finset.Icc 1 (∑ i, n i), histCount w l = (symSet w).card := by
  classical
  set N := ∑ i, n i
  have hord_mem : ∀ g ∈ symSet w, orderOf g ∈ Finset.Icc 1 N := by
    intro g hg
    obtain ⟨hdvd, _⟩ := exists_conj_sigmaM hw hg
    exact Finset.mem_Icc.mpr ⟨orderOf_pos g, Nat.le_of_dvd hNpos (Finset.dvd_sum (fun i _ => hdvd i))⟩
  have h1 := Finset.sum_fiberwise_of_maps_to hord_mem (fun _ => (1 : Nat))
  simpa [histCount] using h1

private lemma main_equiv {d : Nat} (n : Fin d → Nat) (hN3 : 3 ≤ ∑ i, n i)
    {h k : Nat} (w : Fin h → Equiv.Perm (Elem n)) (v : Fin k → Equiv.Perm (Elem n))
    (hw : isTrans w) (hv : isTrans v) :
    ((∀ (r : Nat) (z : Fin r → Equiv.Perm (Elem n)), isTrans z → glueCount w z = glueCount v z) ↔
     (∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → glueCount w z = glueCount v z)) ∧
    ((∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → glueCount w z = glueCount v z) ↔
     (∀ l : Nat, histCount w l = histCount v l)) := by
  set N := ∑ i, n i
  have hNpos : 0 < N := by omega
  have h_hist_to_all :
      (∀ l : Nat, histCount w l = histCount v l) →
      (∀ (r : Nat) (z : Fin r → Equiv.Perm (Elem n)), isTrans z → glueCount w z = glueCount v z) := by
    intro hhist r z hz
    have hcard : (symSet w).card = (symSet v).card := by
      rw [← sum_histCount hNpos hw, ← sum_histCount hNpos hv]
      exact Finset.sum_congr rfl (fun l _ => hhist l)
    have h1 := glue_formula hNpos hw hz
    have h2 := glue_formula hNpos hv hz
    have hsum_eq :
        ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount w l * histCount z l =
        ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount v l * histCount z l :=
      Finset.sum_congr rfl (fun l _ => by rw [hhist l])
    rw [hsum_eq, ← h2, hcard] at h1
    have hpos : 0 < (symSet v).card * (symSet z).card :=
      Nat.mul_pos (symSet_card_pos v) (symSet_card_pos z)
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  have h_all_to_two :
      (∀ (r : Nat) (z : Fin r → Equiv.Perm (Elem n)), isTrans z → glueCount w z = glueCount v z) →
      (∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → glueCount w z = glueCount v z) :=
    fun hall z hz => hall 2 z hz
  have h_two_to_hist :
      (∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → glueCount w z = glueCount v z) →
      (∀ l : Nat, histCount w l = histCount v l) := by
    intro htwo
    have hcard_eq : (symSet w).card = (symSet v).card := by
      obtain ⟨z1, hz1_tr, hz1_sym⟩ := exists_cyclic_two_test n hN3 1 (by omega) (fun i => one_dvd _)
      have hsym1 : symSet z1 = {1} := by
        ext g
        rw [hz1_sym, Finset.mem_singleton]
        constructor
        · rintro ⟨r, rfl⟩
          have hr0 : r.val = 0 := by omega
          rw [hr0, pow_zero]
        · rintro rfl
          exact ⟨⟨0, by omega⟩, by simp⟩
      have hhz1 : ∀ l, histCount z1 l = if l = 1 then 1 else 0 := by
        intro l
        classical
        unfold histCount
        rw [hsym1]
        by_cases hl : l = 1
        · rw [if_pos hl, hl]; simp [Finset.filter_singleton]
        · rw [if_neg hl]; simp [Finset.filter_singleton, Ne.symm hl]
      have hg1 := glue_formula hNpos hw hz1_tr
      have hg2 := glue_formula hNpos hv hz1_tr
      have hglue : glueCount w z1 = glueCount v z1 := htwo z1 hz1_tr
      have hglue_pos : 0 < glueCount w z1 := by
        unfold glueCount
        exact Finset.card_pos.mpr ⟨orbSet w z1 1, Finset.mem_image.mpr ⟨1, one_mem_Gset n, rfl⟩⟩
      have h1mem : (1 : Nat) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      have hsum1 : ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount w l * histCount z1 l = centCount n 1 := by
        have hcongr : ∀ l ∈ Finset.Icc 1 N,
            centCount n l * histCount w l * histCount z1 l = if l = 1 then centCount n 1 else 0 := by
          intro l _
          rw [hhz1 l]
          by_cases hl : l = 1
          · rw [if_pos hl, if_pos hl, hl, histCount_one, mul_one, mul_one]
          · rw [if_neg hl, if_neg hl, mul_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', if_pos h1mem]
      have hsum2 : ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount v l * histCount z1 l = centCount n 1 := by
        have hcongr : ∀ l ∈ Finset.Icc 1 N,
            centCount n l * histCount v l * histCount z1 l = if l = 1 then centCount n 1 else 0 := by
          intro l _
          rw [hhz1 l]
          by_cases hl : l = 1
          · rw [if_pos hl, if_pos hl, hl, histCount_one, mul_one, mul_one]
          · rw [if_neg hl, if_neg hl, mul_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq', if_pos h1mem]
      rw [hsum1, hsym1, Finset.card_singleton, mul_one] at hg1
      rw [hsum2, hsym1, Finset.card_singleton, mul_one, ← hglue] at hg2
      exact Nat.eq_of_mul_eq_mul_left hglue_pos (hg1.trans hg2.symm)
    intro l
    induction l using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hvalid : 0 < m ∧ ∀ i, m ∣ n i
      · obtain ⟨hmpos, hdvd⟩ := hvalid
        have hmleN : m ≤ N := Nat.le_of_dvd hNpos (Finset.dvd_sum (fun i _ => hdvd i))
        obtain ⟨zm, hzm_tr, hzm_sym⟩ := exists_cyclic_two_test n hN3 m hmpos hdvd
        have hzm_gt : ∀ l, m < l → histCount zm l = 0 := by
          intro l hml
          classical
          unfold histCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro g hg hord
          obtain ⟨r, rfl⟩ := (hzm_sym g).mp hg
          have hpow : (sigmaM n m hmpos hdvd ^ r.val) ^ m = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]
            have h1 : sigmaM n m hmpos hdvd ^ m = 1 := by
              set σ := sigmaM n m hmpos hdvd
              have hord : orderOf σ = m := orderOf_sigmaM n hNpos m hmpos hdvd
              rw [← hord]
              exact pow_orderOf_eq_one σ
            rw [h1, one_pow]
          have hle : orderOf (sigmaM n m hmpos hdvd ^ r.val) ≤ m :=
            Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one hpow)
          omega
        have hzm_m_pos : 0 < histCount zm m := by
          classical
          unfold histCount
          refine Finset.card_pos.mpr ⟨sigmaM n m hmpos hdvd, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · rw [hzm_sym]
            by_cases hm1 : m = 1
            · refine ⟨⟨0, hmpos⟩, ?_⟩
              rw [pow_zero]
              have h1 := orderOf_sigmaM n hNpos m hmpos hdvd
              exact orderOf_eq_one_iff.mp (h1.trans hm1)
            · exact ⟨⟨1, by omega⟩, by simp⟩
          · exact orderOf_sigmaM n hNpos m hmpos hdvd
        have hg1 := glue_formula hNpos hw hzm_tr
        have hg2 := glue_formula hNpos hv hzm_tr
        rw [htwo zm hzm_tr, hcard_eq] at hg1
        have hsum_eq :
            ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount w l * histCount zm l =
            ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount v l * histCount zm l :=
          hg1.symm.trans hg2
        have hsplit : ∀ {r : Nat} (u : Fin r → Equiv.Perm (Elem n)),
            ∑ l ∈ Finset.Icc 1 N, centCount n l * histCount u l * histCount zm l =
              centCount n m * histCount u m * histCount zm m +
              ∑ l ∈ (Finset.Icc 1 N).erase m, centCount n l * histCount u l * histCount zm l := by
          intro r u
          exact (Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hmpos, hmleN⟩)).symm
        rw [hsplit w, hsplit v] at hsum_eq
        have hrest :
            ∑ l ∈ (Finset.Icc 1 N).erase m, centCount n l * histCount w l * histCount zm l =
            ∑ l ∈ (Finset.Icc 1 N).erase m, centCount n l * histCount v l * histCount zm l := by
          refine Finset.sum_congr rfl (fun l hl => ?_)
          have hne : l ≠ m := (Finset.mem_erase.mp hl).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih l hlt]
          · rw [hzm_gt l hgt, mul_zero, mul_zero]
        rw [hrest] at hsum_eq
        have hmul := Nat.add_right_cancel hsum_eq
        have hmul' : (centCount n m * histCount zm m) * histCount w m =
            (centCount n m * histCount zm m) * histCount v m := by
          linarith
        have hpos : 0 < centCount n m * histCount zm m :=
          Nat.mul_pos (centCount_pos n hmpos hdvd) hzm_m_pos
        exact Nat.eq_of_mul_eq_mul_left hpos hmul'
      · rw [histCount_zero_of_not_dvd hw hvalid, histCount_zero_of_not_dvd hv hvalid]
  exact ⟨⟨h_all_to_two, fun h2 => h_hist_to_all (h_two_to_hist h2)⟩,
         ⟨h_two_to_hist, fun hh => h_all_to_two (h_hist_to_all hh)⟩⟩

private lemma main_equiv_gen {d : Nat} (n : Fin d → Nat) (hN3 : 3 ≤ ∑ i, n i)
    {h k : Nat} (w : Fin h → Equiv.Perm (Elem n)) (v : Fin k → Equiv.Perm (Elem n))
    (hw : isTrans w) (hv : isTrans v)
    (gw gv : ∀ {r : Nat}, (Fin r → Equiv.Perm (Elem n)) → Nat)
    (hgw : ∀ {r : Nat} (z : Fin r → Equiv.Perm (Elem n)), gw z = glueCount w z)
    (hgv : ∀ {r : Nat} (z : Fin r → Equiv.Perm (Elem n)), gv z = glueCount v z)
    (hwl hvl : Nat → Nat)
    (hhw : ∀ l, hwl l = histCount w l) (hhv : ∀ l, hvl l = histCount v l) :
    ((∀ (r : Nat) (z : Fin r → Equiv.Perm (Elem n)), isTrans z → gw z = gv z) ↔
     (∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → gw z = gv z)) ∧
    ((∀ z : Fin 2 → Equiv.Perm (Elem n), isTrans z → gw z = gv z) ↔
     (∀ l : Nat, hwl l = hvl l)) := by
  have hm := main_equiv n hN3 w v hw hv
  simp only [hgw, hgv, hhw, hhv]
  exact hm

end PEqualNP.Outside.L_lib_2459_aux

theorem PEqualNP.Outside.L_lib_2459 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (n : Fin d → Nat), 3 ≤ ∑ i, n i →
  let S := (i : Fin d) × Fin (n i)
  let G := Finset.univ.filter (fun g : Equiv.Perm S => ∀ x, (g x).1 = x.1)
  let trans := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y
  let sym := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    G.filter (fun g => ∀ j x, g (w j x) = w j (g x))
  let glue := fun {h k : Nat} (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S) =>
    (G.image (fun f => G.filter (fun z =>
      ∃ g ∈ sym w, ∃ p ∈ sym v, ∀ x, z (g x) = p (f x)))).card
  ∀ (h k : Nat) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S),
    trans w → trans v →
    let allTests := ∀ (r : Nat) (z : Fin r → Equiv.Perm S), trans z → glue w z = glue v z
    let twoTests := ∀ z : Fin 2 → Equiv.Perm S, trans z → glue w z = glue v z
    let hist := ∀ l : Nat, ((sym w).filter (fun g => orderOf g = l)).card =
      ((sym v).filter (fun g => orderOf g = l)).card
    (allTests ↔ twoTests) ∧ (twoTests ↔ hist) := by
  intro d n hN3 S G trans sym glue h k w v hw hv allTests twoTests hist
  have hG : G = PEqualNP.Outside.L_lib_2459_aux.Gset n := by
    ext g
    simp only [G, PEqualNP.Outside.L_lib_2459_aux.Gset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hsym : ∀ {r : Nat} (u : Fin r → Equiv.Perm S),
      sym u = PEqualNP.Outside.L_lib_2459_aux.symSet u := by
    intro r u
    ext g
    simp only [sym, PEqualNP.Outside.L_lib_2459_aux.symSet, Finset.mem_filter, hG]
  have hglue : ∀ {r1 r2 : Nat} (u1 : Fin r1 → Equiv.Perm S) (u2 : Fin r2 → Equiv.Perm S),
      glue u1 u2 = PEqualNP.Outside.L_lib_2459_aux.glueCount u1 u2 := by
    intro r1 r2 u1 u2
    dsimp only [glue]
    unfold PEqualNP.Outside.L_lib_2459_aux.glueCount
    apply congrArg Finset.card
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [hG] at hf
      refine ⟨f, hf, ?_⟩
      ext z
      simp only [PEqualNP.Outside.L_lib_2459_aux.orbSet, Finset.mem_filter, hG, hsym]
      rfl
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, hG.symm ▸ hf, ?_⟩
      ext z
      simp only [PEqualNP.Outside.L_lib_2459_aux.orbSet, Finset.mem_filter, hG, hsym]
      rfl
  dsimp only [allTests, twoTests, hist, trans]
  refine PEqualNP.Outside.L_lib_2459_aux.main_equiv_gen n hN3 w v hw hv
    (fun z => glue w z) (fun z => glue v z)
    (fun z => hglue w z) (fun z => hglue v z)
    _ _ (fun l => ?_) (fun l => ?_)
  · unfold PEqualNP.Outside.L_lib_2459_aux.histCount
    apply congrArg Finset.card
    ext g
    simp only [Finset.mem_filter, hsym]
  · unfold PEqualNP.Outside.L_lib_2459_aux.histCount
    apply congrArg Finset.card
    ext g
    simp only [Finset.mem_filter, hsym]
