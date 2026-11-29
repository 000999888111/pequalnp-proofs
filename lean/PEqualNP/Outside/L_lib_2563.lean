import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2563_aux

open Finset
open scoped Classical
noncomputable section

private abbrev Elem {d : Nat} (n : Fin d → Nat) := (i : Fin d) × Fin (n i)

private def Gset {d : Nat} (n : Fin d → Nat) : Finset (Equiv.Perm (Elem n)) :=
  Finset.univ.filter (fun g => ∀ x, (g x).1 = x.1)

private abbrev isTrans {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y

private def symSet {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    Finset (Equiv.Perm (Elem n)) :=
  (Gset n).filter (fun g => ∀ j x, g (w j x) = w j (g x))

private abbrev abelSet {d : Nat} {n : Fin d → Nat} (F : Finset (Equiv.Perm (Elem n))) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g * h = h * g

private def torsionCard {d : Nat} {n : Fin d → Nat}
    (F : Finset (Equiv.Perm (Elem n))) (p e : Nat) : Nat :=
  (F.filter (fun g => g ^ (p ^ e) = 1)).card

private def rankB {d : Nat} {n : Fin d → Nat}
    (B : Finset (Equiv.Perm (Elem n))) (p e : Nat) : Nat :=
  Nat.log p (torsionCard B p e / torsionCard B p (e - 1))

private def goodSet {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (z : Fin k → Equiv.Perm (Elem n)) :
    Finset (Equiv.Perm (Elem n)) :=
  (Gset n).filter (fun f => ∀ b ∈ symSet z, ∃ a ∈ symSet w, ∀ x, b (f x) = f (a x))

private def orbitSet {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (z : Fin k → Equiv.Perm (Elem n))
    (f : Equiv.Perm (Elem n)) : Finset (Equiv.Perm (Elem n)) :=
  (Gset n).filter (fun v => ∃ a ∈ symSet w, ∃ b ∈ symSet z, ∀ x, v (a x) = b (f x))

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

private def symSubgroup {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    Subgroup (Equiv.Perm (Elem n)) where
  carrier := (symSet w : Set (Equiv.Perm (Elem n)))
  one_mem' := one_mem_symSet w
  mul_mem' ha hb := mul_mem_symSet ha hb
  inv_mem' ha := inv_mem_symSet ha

private instance symSubgroupFintype {d h : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) : Fintype (symSubgroup w) :=
  Finset.Subtype.fintype (symSet w)

private lemma card_symSubgroup {d h : Nat} {n : Fin d → Nat} (w : Fin h → Equiv.Perm (Elem n)) :
    Fintype.card (symSubgroup w) = (symSet w).card := by
  change Fintype.card {g // g ∈ symSet w} = (symSet w).card
  exact Fintype.card_coe (symSet w)

private def fiberAct {d : Nat} {n : Fin d → Nat} (g : Equiv.Perm (Elem n)) (hg : g ∈ Gset n)
    (i : Fin d) (k : Fin (n i)) : Fin (n i) :=
  cast (congrArg (fun j => Fin (n j)) ((Finset.mem_filter.mp hg).2 ⟨i, k⟩)) (g ⟨i, k⟩).2

private lemma fiberAct_mk {d : Nat} {n : Fin d → Nat} (g : Equiv.Perm (Elem n)) (hg : g ∈ Gset n)
    (i : Fin d) (k : Fin (n i)) : (⟨i, fiberAct g hg i k⟩ : Elem n) = g ⟨i, k⟩ := by
  have hfst : (g ⟨i, k⟩).1 = i := (Finset.mem_filter.mp hg).2 ⟨i, k⟩
  refine Sigma.ext hfst.symm ?_
  exact cast_heq (congrArg (fun j => Fin (n j)) hfst) (g ⟨i, k⟩).2

private lemma fiberAct_mul {d : Nat} {n : Fin d → Nat} {g1 g2 : Equiv.Perm (Elem n)}
    (hg1 : g1 ∈ Gset n) (hg2 : g2 ∈ Gset n) (i : Fin d) (k : Fin (n i)) :
    fiberAct (g1 * g2) (mul_mem_Gset hg1 hg2) i k = fiberAct g1 hg1 i (fiberAct g2 hg2 i k) := by
  have h1 : (⟨i, fiberAct (g1 * g2) (mul_mem_Gset hg1 hg2) i k⟩ : Elem n) =
      ⟨i, fiberAct g1 hg1 i (fiberAct g2 hg2 i k)⟩ := by
    rw [fiberAct_mk, Equiv.Perm.mul_apply, ← fiberAct_mk g2 hg2, ← fiberAct_mk g1 hg1]
  exact eq_of_heq (Sigma.mk.inj h1).2

private lemma fiberAct_one {d : Nat} {n : Fin d → Nat} (i : Fin d) (k : Fin (n i)) :
    fiberAct 1 (one_mem_Gset n) i k = k := by
  have h1 : (⟨i, fiberAct 1 (one_mem_Gset n) i k⟩ : Elem n) = ⟨i, k⟩ := by
    rw [fiberAct_mk]; rfl
  exact eq_of_heq (Sigma.mk.inj h1).2

private lemma free_hom_orbit_decomp {d : Nat} {n : Fin d → Nat}
    {K : Type*} [Fintype K] [DecidableEq K] [Group K]
    (ρ : K →* Equiv.Perm (Elem n))
    (hG : ∀ g : K, ρ g ∈ Gset n)
    (hfree : ∀ g : K, ∀ x : Elem n, ρ g x = x → g = 1)
    (i : Fin d) :
    Fintype.card K ∣ n i ∧
      ∃ e : Fin (n i / Fintype.card K) × K ≃ Fin (n i),
        ∀ (r : Fin (n i / Fintype.card K)) (g1 g2 : K),
          fiberAct (ρ g1) (hG g1) i (e (r, g2)) = e (r, g1 * g2) := by
  classical
  have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  let act : K → Fin (n i) → Fin (n i) := fun g k => fiberAct (ρ g) (hG g) i k
  have hact_mul : ∀ g1 g2 k, act (g1 * g2) k = act g1 (act g2 k) := fun g1 g2 k => by
    dsimp only [act]
    have h1 := fiberAct_mul (hG g1) (hG g2) i k
    have h2 : (⟨i, fiberAct (ρ (g1 * g2)) (hG (g1 * g2)) i k⟩ : Elem n) =
        ⟨i, fiberAct (ρ g1 * ρ g2) (mul_mem_Gset (hG g1) (hG g2)) i k⟩ := by
      rw [fiberAct_mk, fiberAct_mk, map_mul]
    rw [eq_of_heq (Sigma.mk.inj h2).2, h1]
  have hact_one : ∀ k, act 1 k = k := fun k => by
    dsimp only [act]
    have h1 : (⟨i, fiberAct (ρ 1) (hG 1) i k⟩ : Elem n) = ⟨i, fiberAct 1 (one_mem_Gset n) i k⟩ := by
      rw [fiberAct_mk, fiberAct_mk, map_one]
    rw [eq_of_heq (Sigma.mk.inj h1).2, fiberAct_one]
  let orb : Fin (n i) → Finset (Fin (n i)) := fun k => (Finset.univ : Finset K).image (fun g => act g k)
  have horb_card : ∀ k, (orb k).card = Fintype.card K := by
    intro k
    rw [← Finset.card_univ]
    refine Finset.card_image_of_injective _ ?_
    intro g1 g2 hEq
    have h1 : ρ g1 ⟨i, k⟩ = ρ g2 ⟨i, k⟩ := by
      rw [← fiberAct_mk (ρ g1) (hG g1), ← fiberAct_mk (ρ g2) (hG g2)]
      exact congrArg (Sigma.mk i) hEq
    have hfix : ρ (g2⁻¹ * g1) ⟨i, k⟩ = ⟨i, k⟩ := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, h1, perm_inv_apply]
    have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
    have := congrArg (g2 * ·) h12
    simpa [← mul_assoc] using this
  have horb_self : ∀ k, k ∈ orb k := fun k =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hact_one k⟩
  have horb_eq : ∀ k1 k2, k2 ∈ orb k1 → orb k2 = orb k1 := by
    intro k1 k2 hk2
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hk2
    ext y
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g * g0, hact_mul g g0 k1⟩
    · rintro ⟨g, rfl⟩
      refine ⟨g * g0⁻¹, ?_⟩
      rw [← hact_mul, mul_assoc, inv_mul_cancel, mul_one]
  let orbs : Finset (Finset (Fin (n i))) := (Finset.univ : Finset (Fin (n i))).image orb
  have huniv_eq : (Finset.univ : Finset (Fin (n i))) = orbs.biUnion id := by
    ext k
    simp only [orbs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, true_iff]
    exact ⟨orb k, ⟨k, rfl⟩, horb_self k⟩
  have hpw : ((orbs : Finset (Finset (Fin (n i)))) : Set (Finset (Fin (n i)))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [orbs, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hO1 hO2
    obtain ⟨k1, rfl⟩ := hO1
    obtain ⟨k2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne ((horb_eq k1 y hy1).symm.trans (horb_eq k2 y hy2))
  have horbs_card : orbs.card * Fintype.card K = n i := by
    calc orbs.card * Fintype.card K
        = ∑ O ∈ orbs, Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ orbs, O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
          exact (horb_card k).symm
      _ = (orbs.biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = (Finset.univ : Finset (Fin (n i))).card := by rw [← huniv_eq]
      _ = n i := by simp
  have hdvd : Fintype.card K ∣ n i := ⟨orbs.card, by rw [mul_comm]; exact horbs_card.symm⟩
  have hq : orbs.card = n i / Fintype.card K := by
    have h := congrArg (· / Fintype.card K) horbs_card
    rwa [Nat.mul_div_cancel _ hKpos] at h
  let idx : Fin (n i / Fintype.card K) ≃ {O // O ∈ orbs} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hq])).symm
  have hrep_ex : ∀ r : Fin (n i / Fintype.card K), ∃ k : Fin (n i), k ∈ (idx r).1 := by
    intro r
    obtain ⟨k, _, hO⟩ := Finset.mem_image.mp (idx r).2
    exact ⟨k, hO ▸ horb_self k⟩
  let reps : Fin (n i / Fintype.card K) → Fin (n i) := fun r => (hrep_ex r).choose
  have hrep_orb : ∀ r, orb (reps r) = (idx r).1 := by
    intro r
    obtain ⟨k, _, hO⟩ := Finset.mem_image.mp (idx r).2
    rw [← hO]
    exact horb_eq k (reps r) (hO ▸ (hrep_ex r).choose_spec)
  let eFun : Fin (n i / Fintype.card K) × K → Fin (n i) := fun p => act p.2 (reps p.1)
  have hbij : Function.Bijective eFun := by
    have hcard_eq : Fintype.card (Fin (n i / Fintype.card K) × K) = Fintype.card (Fin (n i)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.div_mul_cancel hdvd
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_eq⟩
    intro ⟨r1, g1⟩ ⟨r2, g2⟩ hEq
    have hm1 : act g1 (reps r1) ∈ orb (reps r1) := Finset.mem_image.mpr ⟨g1, Finset.mem_univ _, rfl⟩
    have hm2 : act g2 (reps r2) ∈ orb (reps r2) := Finset.mem_image.mpr ⟨g2, Finset.mem_univ _, rfl⟩
    have horbeq : orb (reps r1) = orb (reps r2) := by
      have h1 := horb_eq (reps r1) _ hm1
      have h2 := horb_eq (reps r2) _ hm2
      rw [show act g1 (reps r1) = act g2 (reps r2) from hEq] at h1
      exact h1.symm.trans h2
    rw [hrep_orb, hrep_orb] at horbeq
    have hr : r1 = r2 := idx.injective (Subtype.ext horbeq)
    subst hr
    have h1 : ρ g1 ⟨i, reps r1⟩ = ρ g2 ⟨i, reps r1⟩ := by
      rw [← fiberAct_mk (ρ g1) (hG g1), ← fiberAct_mk (ρ g2) (hG g2)]
      exact congrArg (Sigma.mk i) hEq
    have hfix : ρ (g2⁻¹ * g1) ⟨i, reps r1⟩ = ⟨i, reps r1⟩ := by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, h1, perm_inv_apply]
    have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
    have hg : g1 = g2 := by
      have := congrArg (g2 * ·) h12
      simpa [← mul_assoc] using this
    exact Prod.ext rfl hg
  refine ⟨hdvd, Equiv.ofBijective eFun hbij, ?_⟩
  intro r g1 g2
  change act g1 (act g2 (reps r)) = act (g1 * g2) (reps r)
  exact (hact_mul g1 g2 (reps r)).symm

private lemma card_equivariant_perms {q : Nat} {K : Type*} [Fintype K] [DecidableEq K] [Group K] :
    ((Finset.univ : Finset (Equiv.Perm (Fin q × K))).filter
      (fun τ => ∀ (b : K) (r : Fin q) (g : K),
        τ (r, b * g) = ((τ (r, g)).1, b * (τ (r, g)).2))).card =
    Fintype.card K ^ q * q.factorial := by
  classical
  have hRHS : Fintype.card K ^ q * q.factorial =
      (Finset.univ : Finset (Equiv.Perm (Fin q) × (Fin q → K))).card := by
    simp [Fintype.card_perm, Fintype.card_fin, mul_comm]
  rw [hRHS]
  refine Finset.card_bij
    (fun τ hτ =>
      let πFun : Fin q → Fin q := fun r => (τ (r, 1)).1
      let hπ : Function.Bijective πFun := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro r1 r2 h12
        have heq := (Finset.mem_filter.mp hτ).2 ((τ (r2, 1)).2 * (τ (r1, 1)).2⁻¹) r1 1
        rw [mul_one] at heq
        have hEq2 : τ (r1, (τ (r2, 1)).2 * (τ (r1, 1)).2⁻¹) = τ (r2, 1) := by
          rw [heq]
          apply Prod.ext
          · exact h12
          · group
        exact congrArg Prod.fst (τ.injective hEq2)
      (Equiv.ofBijective πFun hπ, fun r => (τ (r, 1)).2))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro τ1 hτ1 τ2 hτ2 hEq
    have h1 : ∀ r, (τ1 (r, 1)).1 = (τ2 (r, 1)).1 := fun r =>
      congrArg (fun p : Equiv.Perm (Fin q) × (Fin q → K) => p.1 r) hEq
    have h2 : ∀ r, (τ1 (r, 1)).2 = (τ2 (r, 1)).2 := fun r =>
      congrArg (fun p : Equiv.Perm (Fin q) × (Fin q → K) => p.2 r) hEq
    refine Equiv.ext (fun ⟨r, g⟩ => ?_)
    have ht1 := (Finset.mem_filter.mp hτ1).2 g r 1
    have ht2 := (Finset.mem_filter.mp hτ2).2 g r 1
    rw [mul_one] at ht1 ht2
    rw [ht1, ht2, h1 r, h2 r]
  · intro ⟨π, c⟩ _
    let τ : Equiv.Perm (Fin q × K) :=
      { toFun := fun p => (π p.1, p.2 * c p.1)
        invFun := fun p => (π.symm p.1, p.2 * (c (π.symm p.1))⁻¹)
        left_inv := fun ⟨r, g⟩ => Prod.ext (π.symm_apply_apply r) (by simp [mul_assoc])
        right_inv := fun ⟨r, g⟩ => Prod.ext (π.apply_symm_apply r) (by simp [mul_assoc]) }
    refine ⟨τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro b r g
      exact Prod.ext rfl (mul_assoc b g (c r))
    · refine Prod.ext (Equiv.ext (fun r => rfl)) (funext (fun r => by simp [τ]))

private noncomputable def mulEmb {d h k : Nat} {n : Fin d → Nat}
    (w : Fin h → Equiv.Perm (Elem n)) (z : Fin k → Equiv.Perm (Elem n)) :
    Finset (symSubgroup z → symSubgroup w) :=
  Finset.univ.filter (fun φ => Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y)

private lemma mem_mulEmb {d h k : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} {z : Fin k → Equiv.Perm (Elem n)}
    {φ : symSubgroup z → symSubgroup w} :
    φ ∈ mulEmb w z ↔ Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  simp [mulEmb]

private lemma card_good_orbits_eq_emb_mul {d h k : Nat} {n : Fin d → Nat}
    {w : Fin h → Equiv.Perm (Elem n)} (hw : isTrans w)
    {z : Fin k → Equiv.Perm (Elem n)} (hz : isTrans z)
    (habelA : abelSet (symSet w)) (habelB : abelSet (symSet z)) :
    ((goodSet w z).image (orbitSet w z)).card * (symSet w).card =
      (mulEmb w z).card *
      ∏ i : Fin d, (symSet z).card ^ (n i / (symSet z).card) * (n i / (symSet z).card).factorial := by
  classical
  have hA_sub_G : ∀ a ∈ symSet w, a ∈ Gset n := fun a ha => (Finset.mem_filter.mp ha).1
  have hB_sub_G : ∀ b ∈ symSet z, b ∈ Gset n := fun b hb => (Finset.mem_filter.mp hb).1
  have horb_coset : ∀ f ∈ goodSet w z, orbitSet w z f = (symSet w).image (fun a => f * a) := by
    intro f hf
    simp only [goodSet, Finset.mem_filter] at hf
    obtain ⟨hfG, hfb⟩ := hf
    ext v
    simp only [orbitSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hvG, a, ha, b, hb, hv⟩
      obtain ⟨a0, ha0, hbf⟩ := hfb b hb
      refine ⟨a0 * a⁻¹, mul_mem_symSet ha0 (inv_mem_symSet ha), ?_⟩
      refine Equiv.ext (fun x => ?_)
      have h1 := hv (a⁻¹ x)
      rw [perm_apply_inv] at h1
      rw [h1, hbf (a⁻¹ x)]
      simp [Equiv.Perm.mul_apply]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨mul_mem_Gset hfG (hA_sub_G a ha), a⁻¹, inv_mem_symSet ha, 1, one_mem_symSet z, fun x => ?_⟩
      simp [Equiv.Perm.mul_apply]
  have horb_good : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, v ∈ goodSet w z := by
    intro f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    simp only [goodSet, Finset.mem_filter] at hf ⊢
    refine ⟨mul_mem_Gset hf.1 (hA_sub_G a ha), fun b hb => ?_⟩
    obtain ⟨a0, ha0, hbf⟩ := hf.2 b hb
    refine ⟨a0, ha0, fun x => ?_⟩
    simp only [Equiv.Perm.mul_apply, hbf]
    have hcomm : a * a0 = a0 * a := habelA a ha a0 ha0
    have hax : a (a0 x) = a0 (a x) := Equiv.congr_fun hcomm x
    rw [hax]
  have horb_eq : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, orbitSet w z v = orbitSet w z f := by
    intro f hf v hv
    have hvgood := horb_good f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hv
    rw [horb_coset _ hvgood, horb_coset f hf]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a0 * a, mul_mem_symSet ha0 ha, by group⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a0⁻¹ * a, mul_mem_symSet (inv_mem_symSet ha0) ha, by group⟩
  have hgood_part : goodSet w z = ((goodSet w z).image (orbitSet w z)).biUnion id := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hf
      refine ⟨orbitSet w z f, ⟨f, hf, rfl⟩, ?_⟩
      rw [horb_coset f hf]
      exact Finset.mem_image.mpr ⟨1, one_mem_symSet w, mul_one f⟩
    · rintro ⟨O, ⟨f0, hf0, rfl⟩, hfO⟩
      exact horb_good f0 hf0 f hfO
  have hpw : (((goodSet w z).image (orbitSet w z) : Finset (Finset (Equiv.Perm (Elem n)))) :
      Set (Finset (Equiv.Perm (Elem n)))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨f1, hf1, rfl⟩ := hO1
    obtain ⟨f2, hf2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((horb_eq f1 hf1 v hv1).symm.trans (horb_eq f2 hf2 v hv2))
  have hLHS : ((goodSet w z).image (orbitSet w z)).card * (symSet w).card = (goodSet w z).card := by
    calc ((goodSet w z).image (orbitSet w z)).card * (symSet w).card
        = ∑ O ∈ (goodSet w z).image (orbitSet w z), (symSet w).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ (goodSet w z).image (orbitSet w z), O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hO
          rw [horb_coset f hf, Finset.card_image_of_injective _ (fun a1 a2 h => mul_left_cancel h)]
      _ = (((goodSet w z).image (orbitSet w z)).biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = (goodSet w z).card := by rw [← hgood_part]
  rw [hLHS]
  have hphi_ex : ∀ f ∈ goodSet w z, ∃ φ ∈ mulEmb w z, ∀ b : symSubgroup z, (φ b).1 = f⁻¹ * b.1 * f := by
    intro f hf
    have hfb := (Finset.mem_filter.mp hf).2
    have hmemA : ∀ b : symSubgroup z, f⁻¹ * b.1 * f ∈ symSet w := by
      intro b
      obtain ⟨a, ha, hab⟩ := hfb b.1 b.2
      have hEq : f⁻¹ * b.1 * f = a := by
        refine Equiv.ext (fun x => ?_)
        simp only [Equiv.Perm.mul_apply, hab, perm_inv_apply]
      rwa [hEq]
    let φ : symSubgroup z → symSubgroup w := fun b => ⟨f⁻¹ * b.1 * f, hmemA b⟩
    have hinj : Function.Injective φ := by
      intro b1 b2 h
      have h1 : f⁻¹ * b1.1 * f = f⁻¹ * b2.1 * f := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun b1 b2 => Subtype.ext (by
      dsimp only [φ]; simp only [Subgroup.coe_mul]; group)
    exact ⟨φ, mem_mulEmb.mpr ⟨hinj, hmul⟩, fun _ => rfl⟩
  let toEmb : Equiv.Perm (Elem n) → (symSubgroup z → symSubgroup w) := fun f =>
    if hf : f ∈ goodSet w z then (hphi_ex f hf).choose else fun _ => 1
  have hmaps : ∀ f ∈ goodSet w z, toEmb f ∈ mulEmb w z := fun f hf => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.1
  have htoEmb_eq : ∀ f (hf : f ∈ goodSet w z) (b : symSubgroup z),
      (toEmb f b).1 = f⁻¹ * b.1 * f := fun f hf b => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.2 b
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ φ ∈ mulEmb w z,
      ((goodSet w z).filter (fun f => toEmb f = φ)).card =
        ∏ i : Fin d, (symSet z).card ^ (n i / (symSet z).card) * (n i / (symSet z).card).factorial := by
    intro φ hφ
    obtain ⟨hφ_inj, hφ_mul⟩ := mem_mulEmb.mp hφ
    have hφ_one : φ 1 = 1 := by
      have h1 := hφ_mul 1 1
      rw [mul_one] at h1
      exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h1.symm)
    let ρ1 : symSubgroup z →* Equiv.Perm (Elem n) :=
      { toFun := fun b => (φ b).1
        map_one' := by rw [hφ_one]; rfl
        map_mul' := fun b1 b2 => by rw [hφ_mul]; rfl }
    let ρ2 : symSubgroup z →* Equiv.Perm (Elem n) := (symSubgroup z).subtype
    have hρ1_G : ∀ b, ρ1 b ∈ Gset n := fun b => hA_sub_G (φ b).1 (φ b).2
    have hρ2_G : ∀ b, ρ2 b ∈ Gset n := fun b => hB_sub_G b.1 b.2
    have hρ1_free : ∀ b x, ρ1 b x = x → b = 1 := fun b x hfix => by
      have h1 : (φ b).1 = 1 := sym_free_of_trans hw (φ b).2 hfix
      exact hφ_inj (Subtype.ext (h1.trans (congrArg Subtype.val hφ_one).symm))
    have hρ2_free : ∀ b x, ρ2 b x = x → b = 1 := fun b x hfix =>
      Subtype.ext (sym_free_of_trans hz b.2 hfix)
    have hd1 : ∀ i, ∃ e : Fin (n i / Fintype.card (symSubgroup z)) × symSubgroup z ≃ Fin (n i),
        ∀ r g1 g2, fiberAct (ρ1 g1) (hρ1_G g1) i (e (r, g2)) = e (r, g1 * g2) :=
      fun i => (free_hom_orbit_decomp ρ1 hρ1_G hρ1_free i).2
    have hd2 : ∀ i, ∃ e : Fin (n i / Fintype.card (symSubgroup z)) × symSubgroup z ≃ Fin (n i),
        ∀ r g1 g2, fiberAct (ρ2 g1) (hρ2_G g1) i (e (r, g2)) = e (r, g1 * g2) :=
      fun i => (free_hom_orbit_decomp ρ2 hρ2_G hρ2_free i).2
    choose e1 he1 using hd1
    choose e2 he2 using hd2
    letI : DecidableEq (symSubgroup z) := Classical.decEq _
    let Eqi : ∀ i : Fin d, Finset (Equiv.Perm (Fin (n i / Fintype.card (symSubgroup z)) × symSubgroup z)) :=
      fun i => Finset.univ.filter (fun τ => ∀ (b : symSubgroup z) r g,
        τ (r, b * g) = ((τ (r, g)).1, b * (τ (r, g)).2))
    have hRHS_eq :
        ∏ i : Fin d, (symSet z).card ^ (n i / (symSet z).card) * (n i / (symSet z).card).factorial =
          (Fintype.piFinset Eqi).card := by
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← card_symSubgroup z]
      exact (card_equivariant_perms).symm
    rw [hRHS_eq]
    have hchar : ∀ f : Equiv.Perm (Elem n),
        (f ∈ goodSet w z ∧ toEmb f = φ) ↔
        (f ∈ Gset n ∧ ∀ (b : symSubgroup z) (x : Elem n), b.1 (f x) = f ((φ b).1 x)) := by
      intro f
      constructor
      · rintro ⟨hf, rfl⟩
        refine ⟨(Finset.mem_filter.mp hf).1, fun b x => ?_⟩
        have h1 := htoEmb_eq f hf b
        have h2 := Equiv.congr_fun h1 x
        simp only [Equiv.Perm.mul_apply] at h2
        rw [h2, perm_apply_inv]
      · rintro ⟨hfG, hcomm⟩
        have hfg : f ∈ goodSet w z := by
          simp only [goodSet, Finset.mem_filter]
          refine ⟨hfG, fun b hb => ⟨(φ ⟨b, hb⟩).1, (φ ⟨b, hb⟩).2, fun x => hcomm ⟨b, hb⟩ x⟩⟩
        refine ⟨hfg, funext (fun b => Subtype.ext ?_)⟩
        rw [htoEmb_eq f hfg b]
        refine Equiv.ext (fun x => ?_)
        simp only [Equiv.Perm.mul_apply, hcomm b x, perm_inv_apply]
    let toF : ∀ f : Equiv.Perm (Elem n), f ∈ (goodSet w z).filter (fun f => toEmb f = φ) →
        (i : Fin d) → Equiv.Perm (Fin (n i / Fintype.card (symSubgroup z)) × symSubgroup z) :=
      fun f hf i =>
        have hfG : f ∈ Gset n := ((hchar f).mp (Finset.mem_filter.mp hf)).1
        let fi : Equiv.Perm (Fin (n i)) :=
          { toFun := fiberAct f hfG i
            invFun := fiberAct f⁻¹ (inv_mem_Gset hfG) i
            left_inv := fun k => by
              have h1 := fiberAct_mul (inv_mem_Gset hfG) hfG i k
              have h2 : (⟨i, fiberAct (f⁻¹ * f) (mul_mem_Gset (inv_mem_Gset hfG) hfG) i k⟩ : Elem n) =
                  ⟨i, fiberAct 1 (one_mem_Gset n) i k⟩ := by
                rw [fiberAct_mk, fiberAct_mk, inv_mul_cancel]
              rw [← h1, eq_of_heq (Sigma.mk.inj h2).2, fiberAct_one]
            right_inv := fun k => by
              have h1 := fiberAct_mul hfG (inv_mem_Gset hfG) i k
              have h2 : (⟨i, fiberAct (f * f⁻¹) (mul_mem_Gset hfG (inv_mem_Gset hfG)) i k⟩ : Elem n) =
                  ⟨i, fiberAct 1 (one_mem_Gset n) i k⟩ := by
                rw [fiberAct_mk, fiberAct_mk, mul_inv_cancel]
              rw [← h1, eq_of_heq (Sigma.mk.inj h2).2, fiberAct_one] }
        (e1 i).trans (fi.trans (e2 i).symm)
    refine Finset.card_bij toF ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset]
      intro i
      obtain ⟨hfG, hcomm⟩ := (hchar f).mp (Finset.mem_filter.mp hf)
      simp only [Eqi, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b r g
      apply (e2 i).injective
      dsimp only [toF, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, ← he2 i]
      rw [Equiv.apply_symm_apply]
      change fiberAct f hfG i (e1 i (r, b * g)) = fiberAct (ρ2 b) (hρ2_G b) i (fiberAct f hfG i (e1 i (r, g)))
      rw [← he1 i r b g]
      have h1 : (⟨i, fiberAct f hfG i (fiberAct (ρ1 b) (hρ1_G b) i (e1 i (r, g)))⟩ : Elem n) =
          ⟨i, fiberAct (ρ2 b) (hρ2_G b) i (fiberAct f hfG i (e1 i (r, g)))⟩ := by
        rw [fiberAct_mk, fiberAct_mk, fiberAct_mk, fiberAct_mk]
        exact (hcomm b ⟨i, e1 i (r, g)⟩).symm
      exact eq_of_heq (Sigma.mk.inj h1).2
    · intro f1 hf1 f2 hf2 hEq
      have hf1G : f1 ∈ Gset n := ((hchar f1).mp (Finset.mem_filter.mp hf1)).1
      have hf2G : f2 ∈ Gset n := ((hchar f2).mp (Finset.mem_filter.mp hf2)).1
      refine Equiv.ext (fun ⟨i, k⟩ => ?_)
      rw [← fiberAct_mk f1 hf1G i k, ← fiberAct_mk f2 hf2G i k]
      congr 1
      have hi := Equiv.congr_fun (congrFun hEq i) ((e1 i).symm k)
      dsimp only [toF, Equiv.trans_apply] at hi
      have hi' := (e2 i).symm.injective hi
      simpa using hi'
    · intro τ hτ
      rw [Fintype.mem_piFinset] at hτ
      let f : Equiv.Perm (Elem n) :=
        { toFun := fun ⟨i, k⟩ => ⟨i, e2 i (τ i ((e1 i).symm k))⟩
          invFun := fun ⟨i, k⟩ => ⟨i, e1 i ((τ i).symm ((e2 i).symm k))⟩
          left_inv := fun ⟨i, k⟩ => Sigma.ext rfl (heq_of_eq (by simp))
          right_inv := fun ⟨i, k⟩ => Sigma.ext rfl (heq_of_eq (by simp)) }
      have hfG : f ∈ Gset n := by simp [Gset, f]
      have hcomm : ∀ (b : symSubgroup z) (x : Elem n), b.1 (f x) = f ((φ b).1 x) := by
        intro b ⟨i, k⟩
        set p := (e1 i).symm k
        have hk : k = e1 i p := ((e1 i).apply_symm_apply k).symm
        have hτi := (Finset.mem_filter.mp (hτ i)).2 b p.1 p.2
        have hL : b.1 (f ⟨i, k⟩) = ⟨i, e2 i ((τ i p).1, b * (τ i p).2)⟩ := by
          change ρ2 b ⟨i, e2 i (τ i p)⟩ = _
          rw [← fiberAct_mk (ρ2 b) (hρ2_G b), he2 i]
        have hR : f ((φ b).1 ⟨i, k⟩) = ⟨i, e2 i (τ i (p.1, b * p.2))⟩ := by
          change f (ρ1 b ⟨i, k⟩) = _
          rw [← fiberAct_mk (ρ1 b) (hρ1_G b), hk, he1 i p.1 b p.2]
          change (⟨i, e2 i (τ i ((e1 i).symm (e1 i (p.1, b * p.2))))⟩ : Elem n) = _
          rw [Equiv.symm_apply_apply]
        rw [hL, hR, hτi]
      have hfm : f ∈ (goodSet w z).filter (fun f => toEmb f = φ) :=
        Finset.mem_filter.mpr ((hchar f).mpr ⟨hfG, hcomm⟩)
      refine ⟨f, hfm, funext (fun i => Equiv.ext (fun p => ?_))⟩
      dsimp only [toF, Equiv.trans_apply]
      have hfa : fiberAct f hfG i (e1 i p) = e2 i (τ i p) := by
        have h1 : (⟨i, fiberAct f hfG i (e1 i p)⟩ : Elem n) = ⟨i, e2 i (τ i p)⟩ := by
          rw [fiberAct_mk]
          change (⟨i, e2 i (τ i ((e1 i).symm (e1 i p)))⟩ : Elem n) = _
          rw [Equiv.symm_apply_apply]
        exact eq_of_heq (Sigma.mk.inj h1).2
      change (e2 i).symm (fiberAct f hfG i (e1 i p)) = τ i p
      rw [hfa, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private noncomputable def addEmb (P Q : Type) [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q] :
    Finset (P → Q) :=
  Finset.univ.filter (fun φ => Function.Injective φ ∧ ∀ x y, φ (x + y) = φ x + φ y)

private lemma mem_addEmb {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    {φ : P → Q} :
    φ ∈ addEmb P Q ↔ Function.Injective φ ∧ ∀ x y, φ (x + y) = φ x + φ y := by
  simp [addEmb]

private noncomputable def addTorsion (G : Type) [Fintype G] [AddCommGroup G] (p e : Nat) : Finset G :=
  Finset.univ.filter (fun x : G => (p ^ e) • x = 0)

private lemma mem_addTorsion {G : Type} [Fintype G] [AddCommGroup G] {p e : Nat} {x : G} :
    x ∈ addTorsion G p e ↔ (p ^ e) • x = 0 := by
  simp [addTorsion]

private lemma addEmb_card_congr {P1 P2 Q1 Q2 : Type}
    [Fintype P1] [Fintype P2] [Fintype Q1] [Fintype Q2]
    [AddCommGroup P1] [AddCommGroup P2] [AddCommGroup Q1] [AddCommGroup Q2]
    (eP : P1 ≃+ P2) (eQ : Q1 ≃+ Q2) :
    (addEmb P1 Q1).card = (addEmb P2 Q2).card := by
  refine Finset.card_bij (fun φ _ x => eQ (φ (eP.symm x))) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hinj, hadd⟩ := mem_addEmb.mp hφ
    exact mem_addEmb.mpr ⟨eQ.injective.comp (hinj.comp eP.symm.injective),
      fun x y => by rw [map_add, hadd, map_add]⟩
  · intro φ1 _ φ2 _ hEq
    funext x
    have h1 := congrFun hEq (eP x)
    simp only [AddEquiv.symm_apply_apply] at h1
    exact eQ.injective h1
  · intro ψ hψ
    obtain ⟨hinj, hadd⟩ := mem_addEmb.mp hψ
    refine ⟨fun x => eQ.symm (ψ (eP x)), ?_, ?_⟩
    · exact mem_addEmb.mpr ⟨eQ.symm.injective.comp (hinj.comp eP.injective),
        fun x y => by rw [map_add, hadd, map_add]⟩
    · funext x; simp

private lemma addTorsion_card_congr {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    (e : G1 ≃+ G2) (p k : Nat) :
    (addTorsion G1 p k).card = (addTorsion G2 p k).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [mem_addTorsion] at hx ⊢
    rw [← map_nsmul, hx, map_zero]
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy
    rw [mem_addTorsion] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_addTorsion, ← map_nsmul, hy, map_zero]

private lemma addMap_nsmul {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    {φ : P → Q} (hadd : ∀ x y, φ (x + y) = φ x + φ y) :
    φ 0 = 0 ∧ (∀ (k : Nat) (x : P), φ (k • x) = k • φ x) := by
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  refine ⟨h0, fun k x => ?_⟩
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [succ_nsmul, succ_nsmul, hadd, ih]

private lemma coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2) {x : G}
    (h1 : M1 • x = 0) (h2 : M2 • x = 0) : x = 0 := by
  have hbez : (1 : Int) = (M1 : Int) * Nat.gcdA M1 M2 + (M2 : Int) * Nat.gcdB M1 M2 := by
    have h := Nat.gcd_eq_gcd_ab M1 M2
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have h1z : (M1 : Int) • x = 0 := by simpa using h1
  have h2z : (M2 : Int) • x = 0 := by simpa using h2
  calc x = (1 : Int) • x := (one_zsmul x).symm
    _ = ((M1 : Int) * Nat.gcdA M1 M2 + (M2 : Int) * Nat.gcdB M1 M2) • x := by rw [← hbez]
    _ = Nat.gcdA M1 M2 • ((M1 : Int) • x) + Nat.gcdB M1 M2 • ((M2 : Int) • x) := by
        rw [add_zsmul, mul_comm (M1 : Int), mul_zsmul, mul_comm (M2 : Int), mul_zsmul]
    _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]

private def nsmulKernel (G : Type*) [AddCommGroup G] (M : Nat) : AddSubgroup G :=
  { carrier := {x : G | M • x = 0}, zero_mem' := smul_zero M, add_mem' := fun ha hb => by change M • (_ + _) = 0; rw [smul_add, ha, hb, add_zero], neg_mem' := fun ha => by change M • (-_) = 0; rw [smul_neg, ha, neg_zero] }

private lemma coprime_split_equiv {G : Type*} [AddCommGroup G]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2) (hkill : ∀ x : G, (M1 * M2) • x = 0) :
    Nonempty (G ≃+ nsmulKernel G M1 × nsmulKernel G M2) := by
  let u : Int := Nat.gcdA M1 M2
  let v : Int := Nat.gcdB M1 M2
  have hbez : (M1 : Int) * u + (M2 : Int) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab M1 M2
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hkz : ∀ x : G, ((M1 : Int) * (M2 : Int)) • x = 0 := fun x => by
    have := hkill x
    exact_mod_cast this
  have hm1 : ∀ x : G, M1 • ((v * (M2 : Int)) • x) = 0 := fun x => by
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (M1 : Int) * (v * (M2 : Int)) = v * ((M1 : Int) * (M2 : Int)) := by ring
    rw [hmul, mul_zsmul, hkz, smul_zero]
  have hm2 : ∀ x : G, M2 • ((u * (M1 : Int)) • x) = 0 := fun x => by
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (M2 : Int) * (u * (M1 : Int)) = u * ((M1 : Int) * (M2 : Int)) := by ring
    rw [hmul, mul_zsmul, hkz, smul_zero]
  refine ⟨{
    toFun := fun x => (⟨(v * (M2 : Int)) • x, hm1 x⟩, ⟨(u * (M1 : Int)) • x, hm2 x⟩)
    invFun := fun p => p.1.1 + p.2.1
    left_inv := fun x => by
      dsimp only
      rw [← add_zsmul]
      have h1 : v * (M2 : Int) + u * (M1 : Int) = 1 := by linarith
      rw [h1, one_zsmul]
    right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
      have ha' : M1 • a = 0 := ha
      have hb' : M2 • b = 0 := hb
      have haz : (M1 : Int) • a = 0 := by rw [natCast_zsmul]; exact ha'
      have hbz : (M2 : Int) • b = 0 := by rw [natCast_zsmul]; exact hb'
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only
        have hterm : (v * (M2 : Int)) • b = 0 := by rw [mul_zsmul, hbz, smul_zero]
        rw [smul_add, hterm, add_zero]
        have h1 : v * (M2 : Int) = 1 - u * (M1 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, haz, smul_zero]
        simp
      · dsimp only
        have hterm : (u * (M1 : Int)) • a = 0 := by rw [mul_zsmul, haz, smul_zero]
        rw [smul_add, hterm, zero_add]
        have h1 : u * (M1 : Int) = 1 - v * (M2 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, hbz, smul_zero]
        simp
    map_add' := fun x y => by
      refine Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y)) }⟩

private lemma addEmb_prod_coprime {P1 P2 Q1 Q2 : Type}
    [Fintype P1] [Fintype P2] [Fintype Q1] [Fintype Q2]
    [AddCommGroup P1] [AddCommGroup P2] [AddCommGroup Q1] [AddCommGroup Q2]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2)
    (hP1 : ∀ x : P1, M1 • x = 0) (hP2 : ∀ x : P2, M2 • x = 0)
    (hQ1 : ∀ x : Q1, M1 • x = 0) (hQ2 : ∀ x : Q2, M2 • x = 0) :
    (addEmb (P1 × P2) (Q1 × Q2)).card = (addEmb P1 Q1).card * (addEmb P2 Q2).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun φ _ => (fun x => (φ (x, 0)).1, fun y => (φ (0, y)).2)) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hinj, hadd⟩ := mem_addEmb.mp hφ
    have hns := (addMap_nsmul hadd).2
    have h0 : φ (0, 0) = 0 := (addMap_nsmul hadd).1
    have h12 : ∀ x : P1, (φ (x, 0)).2 = 0 := fun x => by
      have h1 : M1 • (φ (x, 0)).2 = 0 := by
        have := congrArg Prod.snd (hns M1 (x, 0))
        rw [Prod.smul_mk, hP1 x, smul_zero, h0] at this
        exact this.symm
      exact coprime_nsmul_eq_zero hcop h1 (hQ2 _)
    have h21 : ∀ y : P2, (φ (0, y)).1 = 0 := fun y => by
      have h2 : M2 • (φ (0, y)).1 = 0 := by
        have := congrArg Prod.fst (hns M2 (0, y))
        rw [Prod.smul_mk, hP2 y, smul_zero, h0] at this
        exact this.symm
      exact coprime_nsmul_eq_zero hcop (hQ1 _) h2
    simp only [Finset.mem_product, mem_addEmb]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x1 x2 hEq
      have hfull : φ (x1, 0) = φ (x2, 0) := Prod.ext hEq (by rw [h12 x1, h12 x2])
      exact congrArg Prod.fst (hinj hfull)
    · intro x1 x2
      have := congrArg Prod.fst (hadd (x1, 0) (x2, 0))
      simpa using this
    · intro y1 y2 hEq
      have hfull : φ (0, y1) = φ (0, y2) := Prod.ext (by rw [h21 y1, h21 y2]) hEq
      exact congrArg Prod.snd (hinj hfull)
    · intro y1 y2
      have := congrArg Prod.snd (hadd (0, y1) (0, y2))
      simpa using this
  · intro φ1 hφ1 φ2 hφ2 hEq
    have hadd1 := (mem_addEmb.mp hφ1).2
    have hadd2 := (mem_addEmb.mp hφ2).2
    have h12 : ∀ φ : P1 × P2 → Q1 × Q2, (∀ a b, φ (a + b) = φ a + φ b) →
        (∀ x : P1, (φ (x, 0)).2 = 0) ∧ (∀ y : P2, (φ (0, y)).1 = 0) := by
      intro φ hadd
      have hns := (addMap_nsmul hadd).2
      have h0 : φ (0, 0) = 0 := (addMap_nsmul hadd).1
      refine ⟨fun x => coprime_nsmul_eq_zero hcop ?_ (hQ2 _),
              fun y => coprime_nsmul_eq_zero hcop (hQ1 _) ?_⟩
      · have := congrArg Prod.snd (hns M1 (x, 0))
        rw [Prod.smul_mk, hP1 x, smul_zero, h0] at this
        exact this.symm
      · have := congrArg Prod.fst (hns M2 (0, y))
        rw [Prod.smul_mk, hP2 y, smul_zero, h0] at this
        exact this.symm
    obtain ⟨h1a, h1b⟩ := h12 φ1 hadd1
    obtain ⟨h2a, h2b⟩ := h12 φ2 hadd2
    have hfst : (fun x => (φ1 (x, 0)).1) = (fun x => (φ2 (x, 0)).1) := congrArg Prod.fst hEq
    have hsnd : (fun y => (φ1 (0, y)).2) = (fun y => (φ2 (0, y)).2) := congrArg Prod.snd hEq
    funext ⟨x, y⟩
    have hsplit : (x, y) = (x, (0 : P2)) + ((0 : P1), y) := by simp
    rw [hsplit, hadd1, hadd2]
    apply Prod.ext
    · simp only [Prod.fst_add, h1b y, h2b y, add_zero]
      exact congrFun hfst x
    · simp only [Prod.snd_add, h1a x, h2a x, zero_add]
      exact congrFun hsnd y
  · rintro ⟨φ1, φ2⟩ hφ
    simp only [Finset.mem_product, mem_addEmb] at hφ
    obtain ⟨⟨hinj1, hadd1⟩, ⟨hinj2, hadd2⟩⟩ := hφ
    refine ⟨fun p => (φ1 p.1, φ2 p.2), ?_, ?_⟩
    · rw [mem_addEmb]
      exact ⟨fun ⟨x1, y1⟩ ⟨x2, y2⟩ h => Prod.ext (hinj1 (congrArg Prod.fst h)) (hinj2 (congrArg Prod.snd h)),
        fun ⟨x1, y1⟩ ⟨x2, y2⟩ => Prod.ext (hadd1 x1 x2) (hadd2 y1 y2)⟩
    · exact Prod.ext rfl rfl

private lemma addTorsion_prod_coprime {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    {p e M2 : Nat} (hcop : Nat.Coprime (p ^ e) M2) (hG2 : ∀ y : G2, M2 • y = 0) :
    (addTorsion (G1 × G2) p e).card = (addTorsion G1 p e).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [mem_addTorsion, Prod.smul_mk, Prod.mk_eq_zero] at hxy ⊢
    exact hxy.1
  · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hEq
    simp only [mem_addTorsion, Prod.smul_mk, Prod.mk_eq_zero] at h1 h2
    have hy1 : y1 = 0 := coprime_nsmul_eq_zero hcop h1.2 (hG2 y1)
    have hy2 : y2 = 0 := coprime_nsmul_eq_zero hcop h2.2 (hG2 y2)
    exact Prod.ext hEq (hy1.trans hy2.symm)
  · intro x hx
    rw [mem_addTorsion] at hx
    refine ⟨(x, 0), ?_, rfl⟩
    simp only [mem_addTorsion, Prod.smul_mk, smul_zero, Prod.mk_eq_zero]
    exact ⟨hx, trivial⟩

private lemma pgroup_split_max_order {P : Type} [Fintype P] [AddCommGroup P]
    {p E : Nat} (hp : p.Prime) (hkill : ∀ x : P, (p ^ E) • x = 0)
    (hcard : 1 < Fintype.card P) :
    ∃ (e : Nat) (K : AddSubgroup P), 1 ≤ e ∧ e ≤ E ∧
      (∀ x : K, (p ^ e) • x = 0) ∧
      Fintype.card K < Fintype.card P ∧
      Nonempty (P ≃+ ZMod (p ^ e) × K) := by
  classical
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset P) addOrderOf Finset.univ_nonempty
  have hxdvd : addOrderOf x ∣ p ^ E := addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  obtain ⟨e, heE, hxe⟩ := (Nat.dvd_prime_pow hp).mp hxdvd
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hxe
    have hall0 : ∀ y : P, y = 0 := by
      intro y
      have hy := hxmax y (Finset.mem_univ y)
      rw [hxe] at hy
      have hypos : 0 < addOrderOf y :=
        Nat.pos_of_ne_zero (fun h0 => by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero (hkill y)
          rw [h0, zero_dvd_iff] at hd
          exact (ne_of_gt (pow_pos hp.pos E)) hd)
      have hy1 : addOrderOf y = 1 := by omega
      have h := addOrderOf_nsmul_eq_zero y
      rwa [hy1, one_nsmul] at h
    have hle1 : Fintype.card P ≤ 1 := by
      have : (Finset.univ : Finset P) ⊆ {0} := fun y _ => Finset.mem_singleton.mpr (hall0 y)
      simpa using Finset.card_le_card this
    omega
  have hkill_e : ∀ y : P, (p ^ e) • y = 0 := by
    intro y
    have hydvd : addOrderOf y ∣ p ^ E := addOrderOf_dvd_of_nsmul_eq_zero (hkill y)
    obtain ⟨s, _, hys⟩ := (Nat.dvd_prime_pow hp).mp hydvd
    have hle : p ^ s ≤ p ^ e := by rw [← hys, ← hxe]; exact hxmax y (Finset.mem_univ y)
    have hse : s ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hdv : addOrderOf y ∣ p ^ e := by rw [hys]; exact Nat.pow_dvd_pow p hse
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdv
  let isSub : Finset P → Prop := fun K =>
    0 ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) ∧ (∀ a ∈ K, -a ∈ K)
  let disjX : Finset P → Prop := fun K =>
    ∀ a ∈ K, ∀ r : Nat, a = r • x → a = 0
  let Cands : Finset (Finset P) := Finset.univ.filter (fun K => isSub K ∧ disjX K)
  have h0mem : ({0} : Finset P) ∈ Cands := by
    simp only [Cands, isSub, disjX, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨by simp, fun a ha b hb => by simp_all, fun a ha => by simp_all⟩,
      fun a ha _ _ => by simpa using ha⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image Cands Finset.card ⟨{0}, h0mem⟩
  obtain ⟨⟨hK0, hKadd, hKneg⟩, hKdisj⟩ := (Finset.mem_filter.mp hKmem).2
  have hKnsmul : ∀ (m : Nat) {a : P}, a ∈ K → m • a ∈ K := by
    intro m a ha
    induction m with
    | zero => simpa using hK0
    | succ m ih => rw [succ_nsmul]; exact hKadd _ ih _ ha
  let Ksub : AddSubgroup P :=
    { carrier := (K : Set P), zero_mem' := hK0, add_mem' := fun ha hb => hKadd _ ha _ hb, neg_mem' := fun ha => hKneg _ ha }
  have hspan : ∀ z : P, ∃ k ∈ K, ∃ r : Nat, z = k + r • x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z0, hz0⟩ := hnot
    have hpow_in : ∃ s : Nat, ∃ k ∈ K, ∃ r : Nat, (p ^ s) • z0 = k + r • x :=
      ⟨e, 0, hK0, 0, by rw [hkill_e z0, zero_nsmul, add_zero]⟩
    let s := Nat.find hpow_in
    have hs_spec : ∃ k ∈ K, ∃ r : Nat, (p ^ s) • z0 = k + r • x := Nat.find_spec hpow_in
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, pow_zero, one_nsmul] at hs_spec
      obtain ⟨k, hk, r, hr⟩ := hs_spec
      exact hz0 k hk r hr
    let y : P := (p ^ (s - 1)) • z0
    have hy_not : ∀ k ∈ K, ∀ r : Nat, y ≠ k + r • x := by
      intro k hk r heq
      exact Nat.find_min hpow_in (by omega : s - 1 < s) ⟨k, hk, r, heq⟩
    have hyp_in : ∃ k ∈ K, ∃ r : Nat, p • y = k + r • x := by
      have h1 : p • y = (p ^ s) • z0 := by
        dsimp only [y]
        rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hs_pos]
      rw [h1]
      exact hs_spec
    obtain ⟨k0, hk0, r0, hr0⟩ := hyp_in
    have hp_dvd_r0 : p ∣ r0 := by
      have h1 : (p ^ (e - 1)) • (p • y) = 0 := by
        rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel he1]
        exact hkill_e y
      rw [hr0, smul_add, ← mul_nsmul'] at h1
      have hkx : (p ^ (e - 1) * r0) • x = -((p ^ (e - 1)) • k0) := eq_neg_of_add_eq_zero_right h1
      have hmem : (p ^ (e - 1) * r0) • x ∈ K := by
        rw [hkx]; exact hKneg _ (hKnsmul _ hk0)
      have hzero : (p ^ (e - 1) * r0) • x = 0 := hKdisj _ hmem _ rfl
      have hdv : p ^ e ∣ p ^ (e - 1) * r0 := by
        rw [← hxe]
        exact addOrderOf_dvd_of_nsmul_eq_zero hzero
      have hpe_eq : p ^ e = p ^ (e - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel he1]
      rw [hpe_eq] at hdv
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (e - 1))).mp hdv
    obtain ⟨u, rfl⟩ := hp_dvd_r0
    let w : P := y - u • x
    have hpw : p • w = k0 := by
      change p • (y - u • x) = k0
      rw [smul_sub, hr0, ← mul_nsmul', add_sub_cancel_right]
    have hw_notK : w ∉ K := by
      intro hwK
      exact hy_not w hwK u (by dsimp only [w]; abel)
    let K' : Finset P := (K ×ˢ (Finset.univ : Finset (Fin p))).image (fun ka => ka.1 + ka.2.val • w)
    have hK_sub_K' : K ⊆ K' := by
      intro a ha
      refine Finset.mem_image.mpr ⟨(a, ⟨0, hp.pos⟩), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
      simp
    have hw_mem_K' : w ∈ K' := by
      refine Finset.mem_image.mpr ⟨(0, ⟨1, hp.one_lt⟩), Finset.mem_product.mpr ⟨hK0, Finset.mem_univ _⟩, ?_⟩
      simp
    have hK'_sub : isSub K' := by
      refine ⟨hK_sub_K' hK0, ?_, ?_⟩
      · intro x1 hx1 x2 hx2
        obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨⟨a2, c2⟩, h2, rfl⟩ := Finset.mem_image.mp hx2
        have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
        have ha2 : a2 ∈ K := (Finset.mem_product.mp h2).1
        by_cases hlt : c1.val + c2.val < p
        · refine Finset.mem_image.mpr ⟨(a1 + a2, ⟨c1.val + c2.val, hlt⟩),
            Finset.mem_product.mpr ⟨hKadd _ ha1 _ ha2, Finset.mem_univ _⟩, ?_⟩
          dsimp only
          rw [add_nsmul]
          abel
        · refine Finset.mem_image.mpr ⟨(a1 + a2 + k0, ⟨c1.val + c2.val - p, by omega⟩),
            Finset.mem_product.mpr ⟨hKadd _ (hKadd _ ha1 _ ha2) _ hk0, Finset.mem_univ _⟩, ?_⟩
          dsimp only
          have hsum : (c1.val + c2.val) • w = p • w + (c1.val + c2.val - p) • w := by
            rw [← add_nsmul, Nat.add_sub_cancel' (by omega)]
          rw [← hpw]
          calc a1 + a2 + p • w + (c1.val + c2.val - p) • w
              = a1 + a2 + (p • w + (c1.val + c2.val - p) • w) := by abel
            _ = a1 + a2 + (c1.val + c2.val) • w := by rw [← hsum]
            _ = a1 + c1.val • w + (a2 + c2.val • w) := by rw [add_nsmul]; abel
      · intro x1 hx1
        obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx1
        have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
        by_cases hc0 : c1.val = 0
        · rw [hc0, zero_nsmul, add_zero]
          exact hK_sub_K' (hKneg _ ha1)
        · refine Finset.mem_image.mpr ⟨(-a1 - k0, ⟨p - c1.val, by omega⟩),
            Finset.mem_product.mpr ⟨by rw [sub_eq_add_neg]; exact hKadd _ (hKneg _ ha1) _ (hKneg _ hk0), Finset.mem_univ _⟩, ?_⟩
          dsimp only
          rw [← hpw]
          have hsum : c1.val • w + (p - c1.val) • w = p • w := by
            rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt c1.isLt)]
          have hneg : (p - c1.val) • w = p • w - c1.val • w := eq_sub_of_add_eq' hsum
          rw [hneg]
          abel
    have hK'_disj : disjX K' := by
      intro z hz b hzb
      obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hz
      have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
      by_cases hc0 : c1.val = 0
      · rw [hc0, zero_nsmul, add_zero] at hzb ⊢
        exact hKdisj a1 ha1 b hzb
      · exfalso
        have hcop : Nat.Coprime c1.val p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) c1.isLt)).symm
        have hbez : (1 : Int) = (c1.val : Int) * Nat.gcdA c1.val p + (p : Int) * Nat.gcdB c1.val p := by
          have h := Nat.gcd_eq_gcd_ab c1.val p
          rw [hcop.gcd_eq_one] at h
          exact_mod_cast h
        let c_inv : Nat := ((Nat.gcdA c1.val p) % (p : Int)).toNat
        have hcinv_mod : (c1.val * c_inv) % p = 1 := by
          have hp0 : (0 : Int) < (p : Int) := by exact_mod_cast hp.pos
          have hm0 : 0 ≤ (Nat.gcdA c1.val p) % (p : Int) := Int.emod_nonneg _ (ne_of_gt hp0)
          have h1 : (((c1.val * c_inv : Nat) : Int)) % (p : Int) = 1 % (p : Int) := by
            push_cast
            have hci : (c_inv : Int) = (Nat.gcdA c1.val p) % (p : Int) := Int.toNat_of_nonneg hm0
            rw [hci]
            have h2 : (c1.val : Int) * (Nat.gcdA c1.val p % (p : Int)) % (p : Int) =
                ((c1.val : Int) * Nat.gcdA c1.val p) % (p : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
            rw [h2]
            have h3 : (c1.val : Int) * Nat.gcdA c1.val p = 1 - (p : Int) * Nat.gcdB c1.val p := by linarith
            rw [h3]
            exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB c1.val p, by ring⟩
          have h1' : (((c1.val * c_inv) % p : Nat) : Int) = ((1 % p : Nat) : Int) := by
            simpa [Int.natCast_emod] using h1
          have h2' : (c1.val * c_inv) % p = 1 % p := Int.ofNat.inj h1'
          rwa [Nat.mod_eq_of_lt hp.one_lt] at h2'
        let t := (c1.val * c_inv) / p
        have hmul_eq : c1.val * c_inv = t * p + 1 := by
          have := Nat.div_add_mod (c1.val * c_inv) p
          rw [hcinv_mod, mul_comm p t] at this
          exact this.symm
        have hcw : c1.val • w = b • x - a1 := eq_sub_of_add_eq' hzb
        have hw_expr : w = (-(c_inv • a1) - t • k0) + (c_inv * b) • x := by
          have h1 : (c1.val * c_inv) • w = c_inv • (c1.val • w) := by
            rw [mul_comm, mul_nsmul']
          rw [hmul_eq, add_nsmul, one_nsmul, mul_nsmul', hpw, hcw, smul_sub, ← mul_nsmul'] at h1
          have h2 : w = (c_inv * b) • x - c_inv • a1 - t • k0 := eq_sub_of_add_eq' h1
          rw [h2]; abel
        have hk_mem : -(c_inv • a1) - t • k0 ∈ K := by
          rw [sub_eq_add_neg]
          exact hKadd _ (hKneg _ (hKnsmul _ ha1)) _ (hKneg _ (hKnsmul _ hk0))
        have hy_eq : y = (-(c_inv • a1) - t • k0) + (c_inv * b + u) • x := by
          have : y = w + u • x := by dsimp only [w]; abel
          rw [this, hw_expr, add_nsmul]
          abel
        exact hy_not _ hk_mem (c_inv * b + u) hy_eq
    have hK'_mem : K' ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'_sub, hK'_disj⟩
    have hle := hKmax K' hK'_mem
    have hlt : K.card < K'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hK_sub_K', fun heq => hw_notK (heq ▸ hw_mem_K')⟩)
    omega
  haveI : NeZero (p ^ e) := ⟨ne_of_gt hpe_pos⟩
  let toP : ZMod (p ^ e) × Ksub → P := fun p => p.1.val • x + p.2.1
  have htoP_add : ∀ a b : ZMod (p ^ e) × Ksub, toP (a + b) = toP a + toP b := by
    intro ⟨r1, k1⟩ ⟨r2, k2⟩
    dsimp only [toP]
    have hmod : (r1 + r2).val = (r1.val + r2.val) % (p ^ e) := ZMod.val_add r1 r2
    have hsmul : (r1 + r2).val • x = (r1.val + r2.val) • x := by
      rw [hmod]
      have hdm := Nat.div_add_mod (r1.val + r2.val) (p ^ e)
      conv_rhs => rw [← hdm]
      rw [add_nsmul, mul_comm (p ^ e), mul_nsmul', hkill_e x, smul_zero, zero_add]
    change (r1 + r2).val • x + (k1.1 + k2.1) = (r1.val • x + k1.1) + (r2.val • x + k2.1)
    rw [hsmul, add_nsmul]
    abel
  have htoP_bij : Function.Bijective toP := by
    constructor
    · intro ⟨r1, k1⟩ ⟨r2, k2⟩ hEq
      dsimp only [toP] at hEq
      have hdiff : (r1.val + (p ^ e - r2.val)) • x = k2.1 - k1.1 := by
        have h1 : (p ^ e) • x = 0 := hkill_e x
        have h2 : (r1.val + (p ^ e - r2.val)) • x + r2.val • x = r1.val • x := by
          rw [← add_nsmul]
          have h3 : r1.val + (p ^ e - r2.val) + r2.val = r1.val + p ^ e := by
            have := r2.val_lt; omega
          rw [h3, add_nsmul, h1, add_zero]
        have h4 : r1.val • x - r2.val • x = k2.1 - k1.1 := by
          have := congrArg (· - r2.val • x - k1.1) hEq
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h5 : (r1.val + (p ^ e - r2.val)) • x = r1.val • x - r2.val • x := eq_sub_of_add_eq h2
        rw [h5, h4]
      have hmemK : k2.1 - k1.1 ∈ K := by rw [sub_eq_add_neg]; exact hKadd _ k2.2 _ (hKneg _ k1.2)
      have hz0 : k2.1 - k1.1 = 0 := hKdisj _ hmemK _ hdiff.symm
      have hkEq : k1 = k2 := Subtype.ext (sub_eq_zero.mp hz0).symm
      have hr0 : (r1.val + (p ^ e - r2.val)) • x = 0 := hdiff.trans hz0
      have hdvd : p ^ e ∣ r1.val + (p ^ e - r2.val) := by
        have hdvd0 : addOrderOf x ∣ r1.val + (p ^ e - r2.val) := addOrderOf_dvd_of_nsmul_eq_zero hr0
        rwa [hxe] at hdvd0
      have hrEq : r1 = r2 := by
        apply ZMod.val_injective
        have h1 := r1.val_lt
        have h2 := r2.val_lt
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : t = 1 := by
          rcases Nat.lt_trichotomy t 1 with hlt | heq | hgt
          · have : t = 0 := by omega
            rw [this, mul_zero] at ht; omega
          · exact heq
          · have : p ^ e * 2 ≤ p ^ e * t := Nat.mul_le_mul_left _ (by omega)
            omega
        rw [ht1, mul_one] at ht
        omega
      exact Prod.ext hrEq hkEq
    · intro z
      obtain ⟨k, hk, r, rfl⟩ := hspan z
      refine ⟨((r : ZMod (p ^ e)), ⟨k, hk⟩), ?_⟩
      dsimp only [toP]
      have hval : ((r : ZMod (p ^ e))).val = r % p ^ e := by rw [ZMod.val_natCast]
      rw [hval]
      have hsmul : (r % p ^ e) • x = r • x := by
        have hdm := Nat.div_add_mod r (p ^ e)
        conv_rhs => rw [← hdm]
        rw [add_nsmul, mul_comm (p ^ e), mul_nsmul', hkill_e x, smul_zero, zero_add]
      rw [hsmul, add_comm]
  let toPHom : ZMod (p ^ e) × Ksub →+ P :=
    { toFun := toP, map_zero' := by dsimp [toP]; simp, map_add' := htoP_add }
  let equiv : P ≃+ ZMod (p ^ e) × Ksub :=
    (AddEquiv.ofBijective toPHom htoP_bij).symm
  have hcardK : Fintype.card Ksub < Fintype.card P := by
    have h1 : Fintype.card P = Fintype.card (ZMod (p ^ e) × Ksub) := Fintype.card_congr equiv.toEquiv
    rw [Fintype.card_prod, ZMod.card] at h1
    have hpe2 : 2 ≤ p ^ e := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
    have hKpos : 0 < Fintype.card Ksub := Fintype.card_pos_iff.mpr ⟨0⟩
    nlinarith
  refine ⟨e, Ksub, he1, heE, fun y => Subtype.ext (hkill_e y.1), hcardK, ⟨equiv⟩⟩

private lemma pgroup_cyclic_decomp {p E : Nat} (hp : p.Prime) :
    ∀ m : Nat, ∀ (P : Type) [Fintype P] [AddCommGroup P],
      Fintype.card P ≤ m → (∀ x : P, (p ^ E) • x = 0) →
      ∃ (M : Nat) (L : Fin M → Nat),
        (∀ k, 1 ≤ L k ∧ L k ≤ E) ∧
        (∀ i j : Fin M, i ≤ j → L j ≤ L i) ∧
        Nonempty (P ≃+ ((k : Fin M) → ZMod (p ^ L k))) := by
  intro m
  induction m with
  | zero =>
    intro P _ _ hcard _
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  | succ m ih =>
    intro P _ _ hcard hkill
    by_cases h1 : Fintype.card P ≤ 1
    · refine ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun i => Fin.elim0 i, ⟨?_⟩⟩
      haveI : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact { toFun := fun _ k => Fin.elim0 k
              invFun := fun _ => 0
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun f => funext (fun k => Fin.elim0 k)
              map_add' := fun _ _ => funext (fun k => Fin.elim0 k) }
    · have hgt1 : 1 < Fintype.card P := by omega
      obtain ⟨e, K, he1, heE, hKkill, hKlt, ⟨eq1⟩⟩ := pgroup_split_max_order hp hkill hgt1
      have hKle : Fintype.card K ≤ m := by omega
      have hKkillE : ∀ x : K, (p ^ E) • x = 0 := fun x => by
        have hdv : p ^ e ∣ p ^ E := Nat.pow_dvd_pow p heE
        obtain ⟨t, ht⟩ := hdv
        rw [ht, mul_comm, mul_nsmul', hKkill x, smul_zero]
      obtain ⟨M', L', hL'bnd, hL'dec, ⟨eqK⟩⟩ := ih K hKle hKkillE
      have hL'le_e : ∀ k : Fin M', L' k ≤ e := by
        intro k
        by_contra hgt
        have hlt : e < L' k := by omega
        haveI : NeZero (p ^ L' k) := ⟨ne_of_gt (pow_pos hp.pos _)⟩
        let f : (j : Fin M') → ZMod (p ^ L' j) := fun j => if h : j = k then h ▸ (1 : ZMod (p ^ L' k)) else 0
        have h0 : (p ^ e) • f = 0 := by
          have := map_nsmul eqK (p ^ e) (eqK.symm f)
          rw [hKkill, map_zero, AddEquiv.apply_symm_apply] at this
          exact this.symm
        have hk0 : (p ^ e) • f k = 0 := congrFun h0 k
        have hfk : f k = 1 := by simp [f]
        rw [hfk, nsmul_one] at hk0
        have hval : ((p ^ e : Nat) : ZMod (p ^ L' k)).val = 0 := by rw [hk0, ZMod.val_zero]
        rw [ZMod.val_natCast] at hval
        have hlt_pow : p ^ e < p ^ L' k := Nat.pow_lt_pow_right hp.one_lt hlt
        rw [Nat.mod_eq_of_lt hlt_pow] at hval
        have := pow_pos hp.pos e
        omega
      let L : Fin (M' + 1) → Nat := Fin.cons e L'
      have hLbnd : ∀ k, 1 ≤ L k ∧ L k ≤ E := by
        intro k
        refine Fin.cases ?_ ?_ k
        · exact ⟨he1, heE⟩
        · intro j; exact hL'bnd j
      have hLdec : ∀ i j : Fin (M' + 1), i ≤ j → L j ≤ L i := by
        intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _; refine Fin.cases (le_refl e) (fun j' => hL'le_e j') j
        · refine Fin.cases (fun h => absurd h (by simp)) (fun j' h => hL'dec i' j' (Fin.succ_le_succ_iff.mp h)) j
      let eqCons : ZMod (p ^ e) × ((k : Fin M') → ZMod (p ^ L' k)) ≃+ ((k : Fin (M' + 1)) → ZMod (p ^ L k)) :=
        { toFun := fun q k => Fin.cases (motive := fun k => ZMod (p ^ L k)) q.1 q.2 k
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext (fun _ => rfl))
          right_inv := fun f => funext (fun k => Fin.cases rfl (fun _ => rfl) k)
          map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
            funext (fun k => Fin.cases rfl (fun _ => rfl) k) }
      let eqProd : ZMod (p ^ e) × K ≃+ ZMod (p ^ e) × ((k : Fin M') → ZMod (p ^ L' k)) :=
        AddEquiv.prodCongr (AddEquiv.refl _) eqK
      exact ⟨M' + 1, L, hLbnd, hLdec, ⟨eq1.trans (eqProd.trans eqCons)⟩⟩

private lemma card_addTorsion_zmod {p a e : Nat} [NeZero p] (hp : p.Prime) :
    (addTorsion (ZMod (p ^ a)) p e).card = p ^ min e a := by
  classical
  haveI : NeZero (p ^ a) := ⟨ne_of_gt (pow_pos hp.pos a)⟩
  unfold addTorsion
  have hmem : ∀ x : ZMod (p ^ a), (p ^ e) • x = 0 ↔ p ^ (a - e) ∣ x.val := by
    intro x
    have h1 : (p ^ e) • x = ((p ^ e * x.val : Nat) : ZMod (p ^ a)) := by
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h1, ZMod.natCast_eq_zero_iff]
    by_cases hle : e ≤ a
    · have hpa : p ^ a = p ^ e * p ^ (a - e) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      generalize x.val = v
      rw [hpa, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)]
    · have hae : a - e = 0 := by omega
      rw [hae, pow_zero]
      simp only [one_dvd, iff_true]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
  have hbi : ((Finset.univ : Finset (ZMod (p ^ a))).filter (fun x => (p ^ e) • x = 0)).card =
      (Finset.univ : Finset (Fin (p ^ min e a))).card := by
    refine Finset.card_bij
      (fun x hx => ⟨x.val / p ^ (a - e), by
        have hlt : x.val < p ^ a := x.val_lt
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add]
        have hsum : min e a + (a - e) = a := by omega
        rw [hsum]; exact hlt⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x1 hx1 x2 hx2 hEq
      have hd1 : p ^ (a - e) ∣ x1.val := (hmem x1).mp (Finset.mem_filter.mp hx1).2
      have hd2 : p ^ (a - e) ∣ x2.val := (hmem x2).mp (Finset.mem_filter.mp hx2).2
      have hq : x1.val / p ^ (a - e) = x2.val / p ^ (a - e) := congrArg Fin.val hEq
      apply ZMod.val_injective
      rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hq]
    · intro k _
      have hlt : k.val * p ^ (a - e) < p ^ a := by
        have h1 : k.val * p ^ (a - e) < p ^ min e a * p ^ (a - e) :=
          Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos hp.pos _)
        rw [← pow_add] at h1
        have hsum : min e a + (a - e) = a := by omega
        rwa [hsum] at h1
      refine ⟨((k.val * p ^ (a - e) : Nat) : ZMod (p ^ a)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact dvd_mul_left _ _
      · apply Fin.ext
        dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  simpa using hbi

private lemma card_addTorsion_pi_zmod {p M : Nat} [NeZero p] (hp : p.Prime) (L : Fin M → Nat) (e : Nat) :
    (addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e).card = p ^ (∑ k : Fin M, min e (L k)) := by
  classical
  have h1 : addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e =
      Fintype.piFinset (fun k => addTorsion (ZMod (p ^ L k)) p e) := by
    ext f
    simp only [addTorsion, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h k; exact congrFun h k
    · intro h; exact funext h
  rw [h1, Fintype.card_piFinset]
  calc ∏ k : Fin M, (addTorsion (ZMod (p ^ L k)) p e).card
      = ∏ k : Fin M, p ^ min e (L k) := Finset.prod_congr rfl (fun k _ => card_addTorsion_zmod hp)
    _ = p ^ ∑ k : Fin M, min e (L k) := Finset.prod_pow_eq_pow_sum _ _ _

private lemma goodTuples_card {p : Nat} [NeZero p] (hp : p.Prime)
    {Q : Type} [Fintype Q] [AddCommGroup Q] :
    ∀ (M : Nat) (L : Fin M → Nat),
      (∀ k, 1 ≤ L k) → (∀ i j : Fin M, i ≤ j → L j ≤ L i) →
      ((Finset.univ : Finset (Fin M → Q)).filter (fun q =>
        (∀ k, (p ^ L k) • q k = 0) ∧
        ∀ c : Fin M → Fin p, (∑ k, (c k).val • (p ^ (L k - 1) • q k)) = 0 → ∀ k, c k = 0)).card =
      ∏ k : Fin M, ((addTorsion Q p (L k)).card - (addTorsion Q p (L k - 1)).card * p ^ k.val) := by
  classical
  intro M
  induction M with
  | zero =>
    intro L _ _
    have hset : (Finset.univ : Finset (Fin 0 → Q)).filter (fun q =>
        (∀ k, (p ^ L k) • q k = 0) ∧
        ∀ c : Fin 0 → Fin p, (∑ k, (c k).val • (p ^ (L k - 1) • q k)) = 0 → ∀ k, c k = 0) =
        {Fin.elim0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => funext (fun k => Fin.elim0 k), fun _ => ⟨fun k => Fin.elim0 k, fun _ _ k => Fin.elim0 k⟩⟩
    rw [hset, Finset.card_singleton, Fin.prod_univ_zero]
  | succ M ih =>
    intro L hL1 hLdec
    let L' : Fin M → Nat := fun k => L k.castSucc
    have hL'1 : ∀ k, 1 ≤ L' k := fun k => hL1 k.castSucc
    have hL'dec : ∀ i j : Fin M, i ≤ j → L' j ≤ L' i :=
      fun i j hij => hLdec i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)
    let e := L (Fin.last M)
    have he1 : 1 ≤ e := hL1 (Fin.last M)
    have hL'ge : ∀ k : Fin M, e ≤ L' k := fun k => hLdec k.castSucc (Fin.last M) (Fin.le_last _)
    let GoodBig := (Finset.univ : Finset (Fin (M + 1) → Q)).filter (fun q =>
      (∀ k, (p ^ L k) • q k = 0) ∧
      ∀ c : Fin (M + 1) → Fin p, (∑ k, (c k).val • (p ^ (L k - 1) • q k)) = 0 → ∀ k, c k = 0)
    let GoodSmall := (Finset.univ : Finset (Fin M → Q)).filter (fun q =>
      (∀ k, (p ^ L' k) • q k = 0) ∧
      ∀ c : Fin M → Fin p, (∑ k, (c k).val • (p ^ (L' k - 1) • q k)) = 0 → ∀ k, c k = 0)
    let proj : (Fin (M + 1) → Q) → (Fin M → Q) := fun q k => q k.castSucc
    have hmaps : ∀ q ∈ GoodBig, proj q ∈ GoodSmall := by
      intro q hq
      obtain ⟨htor, hind⟩ := (Finset.mem_filter.mp hq).2
      simp only [GoodSmall, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun k => htor k.castSucc, fun c hc k => ?_⟩
      let cbig : Fin (M + 1) → Fin p := Fin.snoc c (0 : Fin p)
      have hsum0 : ∑ j : Fin (M + 1), (cbig j).val • (p ^ (L j - 1) • q j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [cbig, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, zero_nsmul, add_zero]
        exact hc
      have h0 := hind cbig hsum0 k.castSucc
      simpa [cbig] using h0
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ q' ∈ GoodSmall,
        (GoodBig.filter (fun q => proj q = q')).card =
          (addTorsion Q p e).card - (addTorsion Q p (e - 1)).card * p ^ M := by
      intro q' hq'
      obtain ⟨htor', hind'⟩ := (Finset.mem_filter.mp hq').2
      let top' : Fin M → Q := fun k => (p ^ (L' k - 1)) • q' k
      have htop'_p : ∀ k, p • top' k = 0 := fun k => by
        dsimp only [top']
        rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel (hL'1 k)]
        exact htor' k
      let U : Finset Q := (Finset.univ : Finset (Fin M → Fin p)).image
        (fun c => ∑ k : Fin M, (c k).val • top' k)
      have hU_card : U.card = p ^ M := by
        have hinj : Function.Injective (fun c : Fin M → Fin p => ∑ k : Fin M, (c k).val • top' k) := by
          intro c1 c2 hEq
          let d : Fin M → Fin p := fun k => ⟨((c1 k).val + p - (c2 k).val) % p, Nat.mod_lt _ hp.pos⟩
          have hsumd : ∑ k : Fin M, (d k).val • top' k = 0 := by
            have hterm : ∀ k : Fin M, (d k).val • top' k = (c1 k).val • top' k - (c2 k).val • top' k := by
              intro k
              dsimp only [d]
              have hlt1 := (c1 k).isLt
              have hlt2 := (c2 k).isLt
              by_cases hle : (c2 k).val ≤ (c1 k).val
              · have hm : ((c1 k).val + p - (c2 k).val) % p = (c1 k).val - (c2 k).val := by
                  have h1 : (c1 k).val + p - (c2 k).val = ((c1 k).val - (c2 k).val) + p := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm]
                have hadd : ((c1 k).val - (c2 k).val) • top' k + (c2 k).val • top' k = (c1 k).val • top' k := by
                  rw [← add_nsmul, Nat.sub_add_cancel hle]
                exact eq_sub_of_add_eq hadd
              · have hm : ((c1 k).val + p - (c2 k).val) % p = (c1 k).val + p - (c2 k).val :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hm]
                have hadd : ((c1 k).val + p - (c2 k).val) • top' k + (c2 k).val • top' k =
                    (c1 k).val • top' k := by
                  rw [← add_nsmul]
                  have h1 : (c1 k).val + p - (c2 k).val + (c2 k).val = (c1 k).val + p := by omega
                  rw [h1, add_nsmul, htop'_p k, add_zero]
                exact eq_sub_of_add_eq hadd
            rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib]
            exact sub_eq_zero.mpr hEq
          have hd0 := hind' d hsumd
          funext k
          have hk := congrArg Fin.val (hd0 k)
          simp only [d, Fin.val_zero] at hk
          have hlt1 := (c1 k).isLt
          have hlt2 := (c2 k).isLt
          apply Fin.ext
          by_cases hle : (c2 k).val ≤ (c1 k).val
          · have h1 : (c1 k).val + p - (c2 k).val = ((c1 k).val - (c2 k).val) + p := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hk
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hk
            omega
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
      have hU_in_im : ∀ u ∈ U, ∃ y ∈ addTorsion Q p e, (p ^ (e - 1)) • y = u := by
        intro u hu
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
        let y : Q := ∑ k : Fin M, (c k).val • ((p ^ (L' k - e)) • q' k)
        refine ⟨y, ?_, ?_⟩
        · simp only [addTorsion, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [y]
          rw [Finset.smul_sum]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          have hinner : (p ^ e) • ((p ^ (L' k - e)) • q' k) = 0 := by
            rw [← mul_nsmul', ← pow_add, Nat.add_sub_cancel' (hL'ge k), htor' k]
          rw [smul_comm (p ^ e), hinner, smul_zero]
        · dsimp only [y]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hinner : (p ^ (e - 1)) • ((p ^ (L' k - e)) • q' k) = top' k := by
            dsimp only [top']
            rw [← mul_nsmul', ← pow_add]
            have hexp : (e - 1) + (L' k - e) = L' k - 1 := by have := hL'ge k; omega
            rw [hexp]
          rw [smul_comm (p ^ (e - 1)), hinner]
      let Bad := (addTorsion Q p e).filter (fun x => (p ^ (e - 1)) • x ∈ U)
      let GoodX := (addTorsion Q p e).filter (fun x => (p ^ (e - 1)) • x ∉ U)
      have hBad_card : Bad.card = (addTorsion Q p (e - 1)).card * p ^ M := by
        have hmapsU : ∀ x ∈ Bad, (p ^ (e - 1)) • x ∈ U := fun x hx => (Finset.mem_filter.mp hx).2
        rw [Finset.card_eq_sum_card_fiberwise hmapsU]
        have hfibU : ∀ u ∈ U, (Bad.filter (fun x => (p ^ (e - 1)) • x = u)).card =
            (addTorsion Q p (e - 1)).card := by
          intro u hu
          obtain ⟨y, hyT, hyu⟩ := hU_in_im u hu
          have hy_tor : (p ^ e) • y = 0 := (Finset.mem_filter.mp hyT).2
          refine Finset.card_bij (fun x _ => x - y) ?_ ?_ ?_
          · intro x hx
            have hxu : (p ^ (e - 1)) • x = u := (Finset.mem_filter.mp hx).2
            simp only [addTorsion, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [smul_sub, hxu, hyu, sub_self]
          · intro x1 _ x2 _ hEq; exact sub_left_inj.mp hEq
          · intro z hz
            have hz_tor : (p ^ (e - 1)) • z = 0 := (Finset.mem_filter.mp hz).2
            refine ⟨z + y, ?_, add_sub_cancel_right z y⟩
            simp only [Bad, addTorsion, Finset.mem_filter, Finset.mem_univ, true_and]
            have hzy_e : (p ^ e) • (z + y) = 0 := by
              rw [smul_add, hy_tor, add_zero]
              have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he1]
              rw [hpe, mul_nsmul', hz_tor, smul_zero]
            have hzy_u : (p ^ (e - 1)) • (z + y) = u := by rw [smul_add, hz_tor, zero_add, hyu]
            exact ⟨⟨hzy_e, hzy_u ▸ hu⟩, hzy_u⟩
        rw [Finset.sum_congr rfl hfibU, Finset.sum_const, smul_eq_mul, hU_card, mul_comm]
      have hGoodX_card : GoodX.card = (addTorsion Q p e).card - (addTorsion Q p (e - 1)).card * p ^ M := by
        have hpart : GoodX.card + Bad.card = (addTorsion Q p e).card := by
          have hdisj : Disjoint GoodX Bad := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext x; by_cases h : (p ^ (e - 1)) • x ∈ U <;> simp [GoodX, Bad, h]
        omega
      rw [← hGoodX_card]
      refine Finset.card_bij (fun q _ => q (Fin.last M)) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqB, hproj⟩ := Finset.mem_filter.mp hq
        obtain ⟨htor, hind⟩ := (Finset.mem_filter.mp hqB).2
        simp only [GoodX, addTorsion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨htor (Fin.last M), ?_⟩
        intro hinU
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hinU
        let cbig : Fin (M + 1) → Fin p := Fin.snoc c ⟨p - 1, Nat.sub_lt hp.pos (by omega)⟩
        have hsum0 : ∑ k : Fin (M + 1), (cbig k).val • (p ^ (L k - 1) • q k) = 0 := by
          rw [Fin.sum_univ_castSucc]
          have hpref : ∑ k : Fin M, (cbig k.castSucc).val • (p ^ (L k.castSucc - 1) • q k.castSucc) =
              (p ^ (e - 1)) • q (Fin.last M) := by
            have hcongr : ∀ k : Fin M,
                (cbig k.castSucc).val • (p ^ (L k.castSucc - 1) • q k.castSucc) =
                (c k).val • top' k := by
              intro k
              have hqk : q k.castSucc = q' k := congrFun hproj k
              simp [cbig, top', L', hqk]
            rw [Finset.sum_congr rfl (fun k _ => hcongr k), hc]
          rw [hpref]
          have hlast : (cbig (Fin.last M)).val = p - 1 := by simp [cbig]
          rw [hlast]
          have hadd : (p ^ (e - 1)) • q (Fin.last M) + (p - 1) • (p ^ (e - 1) • q (Fin.last M)) = 0 := by
            have h1 : 1 • ((p ^ (e - 1)) • q (Fin.last M)) + (p - 1) • ((p ^ (e - 1)) • q (Fin.last M)) =
                p • ((p ^ (e - 1)) • q (Fin.last M)) := by
              rw [← add_nsmul, Nat.add_sub_cancel' hp.pos]
            rw [one_nsmul] at h1
            rw [h1, ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel he1]
            exact htor (Fin.last M)
          exact hadd
        have h0 := congrArg Fin.val (hind cbig hsum0 (Fin.last M))
        simp only [cbig, Fin.snoc_last, Fin.val_zero] at h0
        have := hp.two_le
        omega
      · intro q1 hq1 q2 hq2 hEq
        have hp1 : proj q1 = q' := (Finset.mem_filter.mp hq1).2
        have hp2 : proj q2 = q' := (Finset.mem_filter.mp hq2).2
        funext k
        refine Fin.lastCases hEq (fun j => ?_) k
        exact (congrFun hp1 j).trans (congrFun hp2 j).symm
      · intro x hx
        simp only [GoodX, addTorsion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨hx_tor, hx_notU⟩ := hx
        let q : Fin (M + 1) → Q := Fin.snoc q' x
        refine ⟨q, ?_, by simp [q]⟩
        simp only [GoodBig, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, funext (fun k => by simp [proj, q])⟩
        · intro k
          exact Fin.lastCases (by simpa [q] using hx_tor) (fun j => by simpa [q, L'] using htor' j) k
        · intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          have hlast_zero : (c (Fin.last M)).val = 0 := by
            by_contra hnz
            have hcop : Nat.Coprime (c (Fin.last M)).val p :=
              (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (c (Fin.last M)).isLt)).symm
            let inv_val : Nat := ((Nat.gcdA (c (Fin.last M)).val p) % (p : Int)).toNat
            have hinv_mod : ((c (Fin.last M)).val * inv_val) % p = 1 := by
              have hp0 : (0 : Int) < (p : Int) := by exact_mod_cast hp.pos
              have hm0 : 0 ≤ (Nat.gcdA (c (Fin.last M)).val p) % (p : Int) := Int.emod_nonneg _ (ne_of_gt hp0)
              have hbez : (1 : Int) = ((c (Fin.last M)).val : Int) * Nat.gcdA (c (Fin.last M)).val p +
                  (p : Int) * Nat.gcdB (c (Fin.last M)).val p := by
                have h := Nat.gcd_eq_gcd_ab (c (Fin.last M)).val p
                rw [hcop.gcd_eq_one] at h; exact_mod_cast h
              have h1 : ((((c (Fin.last M)).val * inv_val : Nat) : Int)) % (p : Int) = 1 % (p : Int) := by
                push_cast
                have hci : (inv_val : Int) = (Nat.gcdA (c (Fin.last M)).val p) % (p : Int) :=
                  Int.toNat_of_nonneg hm0
                rw [hci]
                have h2 : ((c (Fin.last M)).val : Int) * (Nat.gcdA (c (Fin.last M)).val p % (p : Int)) % (p : Int) =
                    (((c (Fin.last M)).val : Int) * Nat.gcdA (c (Fin.last M)).val p) % (p : Int) := by
                  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
                rw [h2]
                have h3 : ((c (Fin.last M)).val : Int) * Nat.gcdA (c (Fin.last M)).val p =
                    1 - (p : Int) * Nat.gcdB (c (Fin.last M)).val p := by linarith
                rw [h3]
                exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB (c (Fin.last M)).val p, by ring⟩
              have h1' : ((((c (Fin.last M)).val * inv_val) % p : Nat) : Int) = ((1 % p : Nat) : Int) := by
                simpa [Int.natCast_emod] using h1
              have h2' : ((c (Fin.last M)).val * inv_val) % p = 1 % p := Int.ofNat.inj h1'
              rwa [Nat.mod_eq_of_lt hp.one_lt] at h2'
            have hxp : p • ((p ^ (e - 1)) • x) = 0 := by
              rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel he1]; exact hx_tor
            have hscaled : inv_val • ((∑ k : Fin M, (c k.castSucc).val • top' k) +
                (c (Fin.last M)).val • ((p ^ (e - 1)) • x)) = 0 := by
              have hpref : ∑ k : Fin M, (c k.castSucc).val • (p ^ (L k.castSucc - 1) • q k.castSucc) =
                  ∑ k : Fin M, (c k.castSucc).val • top' k :=
                Finset.sum_congr rfl (fun k _ => by simp [q, top', L'])
              rw [hpref] at hc
              have hlast' : q (Fin.last M) = x := by simp [q]
              rw [hlast'] at hc
              rw [hc, smul_zero]
            rw [smul_add, ← mul_nsmul', mul_comm inv_val, Finset.smul_sum] at hscaled
            have hmul1 : ((c (Fin.last M)).val * inv_val) • ((p ^ (e - 1)) • x) = (p ^ (e - 1)) • x := by
              have hdm := Nat.div_add_mod ((c (Fin.last M)).val * inv_val) p
              rw [hinv_mod] at hdm
              conv_lhs => rw [← hdm]
              rw [add_nsmul, mul_comm p, mul_nsmul', hxp, smul_zero, zero_add, one_nsmul]
            rw [hmul1] at hscaled
            let c2 : Fin M → Fin p := fun k =>
              ⟨(p - (inv_val * (c k.castSucc).val) % p) % p, Nat.mod_lt _ hp.pos⟩
            have hmemU : (p ^ (e - 1)) • x = ∑ k : Fin M, (c2 k).val • top' k := by
              have hneg : (p ^ (e - 1)) • x = -∑ k : Fin M, (inv_val * (c k.castSucc).val) • top' k := by
                have h1 : (∑ k : Fin M, (inv_val * (c k.castSucc).val) • top' k) + (p ^ (e - 1)) • x = 0 := by
                  simpa [mul_nsmul'] using hscaled
                exact eq_neg_of_add_eq_zero_right h1
              rw [hneg, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              dsimp only [c2]
              have hmod_kill : ∀ a : Nat, a • top' k = (a % p) • top' k := fun a => by
                have hdm := Nat.div_add_mod a p
                conv_lhs => rw [← hdm]
                rw [add_nsmul, mul_comm p, mul_nsmul', htop'_p k, smul_zero, zero_add]
              rw [hmod_kill (inv_val * (c k.castSucc).val)]
              set r := (inv_val * (c k.castSucc).val) % p
              have hr : r < p := Nat.mod_lt _ hp.pos
              by_cases hr0 : r = 0
              · rw [hr0, Nat.sub_zero, Nat.mod_self, zero_nsmul, neg_zero]
              · rw [Nat.mod_eq_of_lt (by omega)]
                have hsum : r • top' k + (p - r) • top' k = 0 := by
                  rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt hr), htop'_p k]
                exact (eq_neg_of_add_eq_zero_right hsum).symm
            exact hx_notU (Finset.mem_image.mpr ⟨c2, Finset.mem_univ _, hmemU.symm⟩)
          have hpref0 : ∑ k : Fin M, (c k.castSucc).val • top' k = 0 := by
            have h1 : ∑ k : Fin M, (c k.castSucc).val • (p ^ (L k.castSucc - 1) • q k.castSucc) =
                ∑ k : Fin M, (c k.castSucc).val • top' k :=
              Finset.sum_congr rfl (fun k _ => by simp [q, top', L'])
            rw [h1, hlast_zero, zero_nsmul, add_zero] at hc
            exact hc
          have hc' := hind' (fun k => c k.castSucc) hpref0
          intro k
          exact Fin.lastCases (Fin.ext hlast_zero) (fun j => hc' j) k
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih L' hL'1 hL'dec, Fin.prod_univ_castSucc]
    simp [L', e]

private lemma card_addEmb_pi_zmod {p M : Nat} [NeZero p] (hp : p.Prime)
    {Q : Type} [Fintype Q] [AddCommGroup Q]
    (L : Fin M → Nat) (hL1 : ∀ k, 1 ≤ L k) (hLdec : ∀ i j : Fin M, i ≤ j → L j ≤ L i) :
    (addEmb ((k : Fin M) → ZMod (p ^ L k)) Q).card =
      ∏ k : Fin M, ((addTorsion Q p (L k)).card - (addTorsion Q p (L k - 1)).card * p ^ k.val) := by
  classical
  rw [← goodTuples_card hp M L hL1 hLdec]
  have hne : ∀ k, NeZero (p ^ L k) := fun k => ⟨ne_of_gt (pow_pos hp.pos _)⟩
  let basis : ∀ k : Fin M, (j : Fin M) → ZMod (p ^ L j) :=
    fun k j => if h : j = k then h ▸ (1 : ZMod (p ^ L k)) else 0
  refine Finset.card_bij (fun φ _ k => φ (basis k)) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hinj, hadd⟩ := mem_addEmb.mp hφ
    obtain ⟨h0, hns⟩ := addMap_nsmul hadd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro k
      rw [← hns]
      have hb0 : (p ^ L k) • basis k = 0 := by
        funext j
        dsimp only [basis, Pi.smul_apply, Pi.zero_apply]
        by_cases hj : j = k
        · subst hj; simp
        · rw [dif_neg hj, smul_zero]
      rw [hb0, h0]
    · intro c hc k
      have hsum_eq : φ (∑ j : Fin M, (c j).val • ((p ^ (L j - 1)) • basis j)) = 0 := by
        have hmap_sum : ∀ s : Finset (Fin M),
            φ (∑ j ∈ s, (c j).val • ((p ^ (L j - 1)) • basis j)) =
            ∑ j ∈ s, (c j).val • ((p ^ (L j - 1)) • φ (basis j)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using h0
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, hns, hns, ih]
        rw [hmap_sum, hc]
      have hzero : (∑ j : Fin M, (c j).val • ((p ^ (L j - 1)) • basis j)) = 0 :=
        hinj (hsum_eq.trans h0.symm)
      have hk := congrFun hzero k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hk
      have hsingle : ∑ j : Fin M, (c j).val • ((p ^ (L j - 1)) • basis j k) =
          (c k).val • ((p ^ (L k - 1)) • (1 : ZMod (p ^ L k))) := by
        rw [Finset.sum_eq_single k]
        · simp [basis]
        · intro j _ hjk
          have : basis j k = 0 := dif_neg (Ne.symm hjk)
          rw [this, smul_zero, smul_zero]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      rw [hsingle, nsmul_one, nsmul_eq_mul] at hk
      have hcast : (((c k).val * p ^ (L k - 1) : Nat) : ZMod (p ^ L k)) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hk
      haveI := hne k
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_zero] at hval
      have hlt : (c k).val * p ^ (L k - 1) < p ^ L k := by
        have h1 : (c k).val * p ^ (L k - 1) < p * p ^ (L k - 1) :=
          Nat.mul_lt_mul_of_pos_right (c k).isLt (pow_pos hp.pos _)
        rwa [← pow_succ', Nat.sub_add_cancel (hL1 k)] at h1
      rw [Nat.mod_eq_of_lt hlt] at hval
      have hck0 : (c k).val = 0 := (Nat.mul_eq_zero.mp hval).resolve_right (ne_of_gt (pow_pos hp.pos _))
      exact Fin.ext hck0
  · intro φ1 hφ1 φ2 hφ2 hEq
    have hadd1 := (mem_addEmb.mp hφ1).2
    have hadd2 := (mem_addEmb.mp hφ2).2
    obtain ⟨h01, hns1⟩ := addMap_nsmul hadd1
    obtain ⟨h02, hns2⟩ := addMap_nsmul hadd2
    funext x
    have hx_decomp : x = ∑ k : Fin M, (x k).val • basis k := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · haveI := hne j; simp [basis]
      · intro k _ hkj; simp [basis, Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hmap : ∀ (φ : ((k : Fin M) → ZMod (p ^ L k)) → Q), (∀ a b, φ (a + b) = φ a + φ b) →
        φ 0 = 0 → (∀ (m : Nat) a, φ (m • a) = m • φ a) →
        ∀ s : Finset (Fin M), φ (∑ k ∈ s, (x k).val • basis k) = ∑ k ∈ s, (x k).val • φ (basis k) := by
      intro φ hadd h0 hns s
      induction s using Finset.cons_induction with
      | empty => simpa using h0
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, hns, ih]
    rw [hx_decomp, hmap φ1 hadd1 h01 hns1, hmap φ2 hadd2 h02 hns2]
    exact Finset.sum_congr rfl (fun k _ => by rw [congrFun hEq k])
  · intro q hq
    obtain ⟨htor, hind⟩ := (Finset.mem_filter.mp hq).2
    let φ : ((k : Fin M) → ZMod (p ^ L k)) → Q := fun x => ∑ k : Fin M, (x k).val • q k
    have hadd : ∀ x y, φ (x + y) = φ x + φ y := by
      intro x y
      dsimp only [φ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      haveI := hne k
      rw [Pi.add_apply, ZMod.val_add, ← add_nsmul]
      have hdm := Nat.div_add_mod ((x k).val + (y k).val) (p ^ L k)
      conv_rhs => rw [← hdm]
      rw [add_nsmul, mul_comm (p ^ L k), mul_nsmul', htor k, smul_zero, zero_add]
    have hinj : Function.Injective φ := by
      obtain ⟨h0, hns⟩ := addMap_nsmul hadd
      intro x1 x2 hEq
      have hdiff0 : φ (x1 - x2) = 0 := by
        have h1 := hadd (x1 - x2) x2
        rw [sub_add_cancel, hEq] at h1
        exact add_right_cancel (h1.symm.trans (zero_add _).symm)
      suffices hz : x1 - x2 = 0 from sub_eq_zero.mp hz
      by_contra hne0
      set y := x1 - x2
      let Emax := (Finset.univ : Finset (Fin M)).sup L
      have hy_kill : (p ^ Emax) • y = 0 := by
        funext k
        simp only [Pi.smul_apply, Pi.zero_apply]
        have hle : L k ≤ Emax := Finset.le_sup (Finset.mem_univ k)
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p hle
        rw [ht, mul_comm, mul_nsmul']
        haveI := hne k
        simp
      have hdvd : addOrderOf y ∣ p ^ Emax := addOrderOf_dvd_of_nsmul_eq_zero hy_kill
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have ha1 : 1 ≤ a := by
        by_contra h0'
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero] at ha
        have hy0 := addOrderOf_nsmul_eq_zero y
        rw [ha, one_nsmul] at hy0
        exact hne0 hy0
      let z := (p ^ (a - 1)) • y
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hd1 : addOrderOf y ∣ p ^ (a - 1) := addOrderOf_dvd_of_nsmul_eq_zero hz0
        rw [ha] at hd1
        have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd1
        have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : a - 1 < a)
        omega
      have hzp : p • z = 0 := by
        dsimp only [z]
        rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel ha1, ← ha]
        exact addOrderOf_nsmul_eq_zero y
      have hφz : φ z = 0 := by dsimp only [z]; rw [hns, hdiff0, smul_zero]
      have hz_div : ∀ k : Fin M, p ^ (L k - 1) ∣ (z k).val := by
        intro k
        haveI := hne k
        have hk0 : p • z k = 0 := congrFun hzp k
        have h1 : ((p * (z k).val : Nat) : ZMod (p ^ L k)) = 0 := by
          simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hk0
        have hdv : p ^ L k ∣ p * (z k).val := (ZMod.natCast_eq_zero_iff _ _).mp h1
        have hpe : p ^ L k = p * p ^ (L k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (hL1 k)]
        have hdv' : p * p ^ (L k - 1) ∣ p * (z k).val := dvd_trans (dvd_of_eq hpe.symm) hdv
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdv'
      let c : Fin M → Fin p := fun k => ⟨(z k).val / p ^ (L k - 1), by
        haveI := hne k
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_succ', Nat.sub_add_cancel (hL1 k)]
        exact (z k).val_lt⟩
      have hsum_c : ∑ k : Fin M, (c k).val • (p ^ (L k - 1) • q k) = 0 := by
        rw [← hφz]
        dsimp only [φ]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← mul_nsmul', Nat.div_mul_cancel (hz_div k)]
      have hc0 := hind c hsum_c
      apply hz_ne
      funext k
      haveI := hne k
      apply ZMod.val_injective
      rw [Pi.zero_apply, ZMod.val_zero, ← Nat.div_mul_cancel (hz_div k)]
      have hck : (c k).val = 0 := congrArg Fin.val (hc0 k)
      change (c k).val * p ^ (L k - 1) = 0
      rw [hck, Nat.zero_mul]
    refine ⟨φ, mem_addEmb.mpr ⟨hinj, hadd⟩, ?_⟩
    funext k
    dsimp only [φ]
    rw [Finset.sum_eq_single k]
    · haveI := hne k
      have hbk : basis k k = 1 := by simp [basis]
      have hp2 : 1 < p ^ L k := Nat.one_lt_pow (by have := hL1 k; omega) hp.one_lt
      haveI : Fact (1 < p ^ L k) := ⟨hp2⟩
      rw [hbk, ZMod.val_one, one_nsmul]
    · intro j _ hjk
      have hbj : basis k j = 0 := dif_neg hjk
      haveI := hne j
      rw [hbj, ZMod.val_zero, zero_nsmul]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'

private lemma card_addEmb_pgroup {p E : Nat} (hp : p.Prime)
    {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPkill : ∀ x : P, (p ^ E) • x = 0) :
    let r : Nat → Nat := fun e => Nat.log p ((addTorsion P p e).card / (addTorsion P p (e - 1)).card)
    (addEmb P Q).card =
      ∏ e ∈ Finset.Icc 1 E,
        ∏ j ∈ Finset.range (r e - r (e + 1)),
          ((addTorsion Q p e).card - (addTorsion Q p (e - 1)).card * p ^ (r (e + 1) + j)) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  obtain ⟨M, L, hLbnd, hLdec, ⟨eP⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card P) P (le_refl _) hPkill
  have hEmbEq : (addEmb P Q).card = (addEmb ((k : Fin M) → ZMod (p ^ L k)) Q).card :=
    addEmb_card_congr eP (AddEquiv.refl Q)
  have hTorEq : ∀ e, (addTorsion P p e).card = p ^ (∑ k : Fin M, min e (L k)) := fun e =>
    (addTorsion_card_congr eP p e).trans (card_addTorsion_pi_zmod hp L e)
  have hr_eq : ∀ e, 1 ≤ e →
      Nat.log p ((addTorsion P p e).card / (addTorsion P p (e - 1)).card) =
        ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card := by
    intro e he
    rw [hTorEq e, hTorEq (e - 1)]
    have hsum : ∑ k : Fin M, min e (L k) =
        (∑ k : Fin M, min (e - 1) (L k)) + ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card := by
      have hpt : ∀ k : Fin M, min e (L k) = min (e - 1) (L k) + if e ≤ L k then 1 else 0 := by
        intro k; by_cases h : e ≤ L k <;> simp [h] <;> omega
      rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_boole]
      simp
    rw [hsum, pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos _), Nat.log_pow hp.one_lt]
  rw [hEmbEq, card_addEmb_pi_zmod hp L (fun k => (hLbnd k).1) hLdec]
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin M)), L k ∈ Finset.Icc 1 E :=
    fun k _ => Finset.mem_Icc.mpr (hLbnd k)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl (fun e he => ?_)
  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
  have hsub : e + 1 - 1 = e := Nat.add_sub_cancel e 1
  simp only [hsub]
  set r1 := Nat.log p ((addTorsion P p e).card / (addTorsion P p (e - 1)).card)
  set r2 := Nat.log p ((addTorsion P p (e + 1)).card / (addTorsion P p e).card)
  have hr1 : r1 = ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card := hr_eq e he1
  have hr2 : r2 = ((Finset.univ : Finset (Fin M)).filter (fun k => e + 1 ≤ L k)).card := hr_eq (e + 1) (by omega)
  have hinit : ∀ (t : Nat),
      (∀ k : Fin M, t ≤ L k ↔ k.val < ((Finset.univ : Finset (Fin M)).filter (fun j => t ≤ L j)).card) := by
    intro t k
    set s := (Finset.univ : Finset (Fin M)).filter (fun j => t ≤ L j)
    have hdown : ∀ a b : Fin M, a ≤ b → b ∈ s → a ∈ s := fun a b hab hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hb).2 (hLdec a b hab)⟩
    constructor
    · intro hk
      have hsub : (Finset.univ : Finset (Fin M)).filter (fun j => j ≤ k) ⊆ s :=
        fun j hj => hdown j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hc := Finset.card_le_card hsub
      have hcard_le : ((Finset.univ : Finset (Fin M)).filter (fun j => j ≤ k)).card = k.val + 1 := by
        have hbi : ((Finset.univ : Finset (Fin M)).filter (fun j => j ≤ k)).card =
            (Finset.univ : Finset (Fin (k.val + 1))).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, by have : j.val ≤ k.val := (Finset.mem_filter.mp hj).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
          intro a _
          refine ⟨⟨a.val, by have := a.isLt; have := k.isLt; omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change a.val ≤ k.val; omega
        simpa using hbi
      omega
    · intro hklt
      by_contra hnot
      have hsub : s ⊆ (Finset.univ : Finset (Fin M)).filter (fun j => j < k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hnot (Finset.mem_filter.mp (hdown k j (not_lt.mp hge) hj)).2
      have hc := Finset.card_le_card hsub
      have hcard_lt : ((Finset.univ : Finset (Fin M)).filter (fun j => j < k)).card = k.val := by
        have hbi : ((Finset.univ : Finset (Fin M)).filter (fun j => j < k)).card =
            (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
          intro a _
          refine ⟨⟨a.val, lt_trans a.isLt k.isLt⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.isLt
        simpa using hbi
      omega
  have hr1_le_M : r1 ≤ M := by
    rw [hr1]
    exact le_trans (Finset.card_le_univ _) (by simp)
  refine Finset.prod_bij (fun k _ => k.val - r2) ?_ ?_ ?_ ?_
  · intro k hk
    have hke : L k = e := (Finset.mem_filter.mp hk).2
    have hlt1 : k.val < r1 := by rw [hr1, ← hinit e]; omega
    have hge2 : r2 ≤ k.val := by
      by_contra hlt2
      have := (hinit (e + 1) k).mpr (by rw [← hr2]; omega)
      omega
    rw [Finset.mem_range]
    omega
  · intro k1 hk1 k2 hk2 hEq
    have hge1 : r2 ≤ k1.val := by
      have h1 : L k1 = e := (Finset.mem_filter.mp hk1).2
      by_contra hlt; have := (hinit (e + 1) k1).mpr (by rw [← hr2]; omega); omega
    have hge2 : r2 ≤ k2.val := by
      have h2 : L k2 = e := (Finset.mem_filter.mp hk2).2
      by_contra hlt; have := (hinit (e + 1) k2).mpr (by rw [← hr2]; omega); omega
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    have hltM : r2 + j < M := by omega
    let k : Fin M := ⟨r2 + j, hltM⟩
    have hle_e : e ≤ L k := (hinit e k).mpr (by rw [← hr1]; dsimp [k]; omega)
    have hlt_e1 : ¬(e + 1 ≤ L k) := fun h => by
      have := (hinit (e + 1) k).mp h
      rw [← hr2] at this
      dsimp [k] at this
      omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by dsimp [k]; omega⟩
  · intro k hk
    have hke : L k = e := (Finset.mem_filter.mp hk).2
    have hge2 : r2 ≤ k.val := by
      by_contra hlt; have := (hinit (e + 1) k).mpr (by rw [← hr2]; omega); omega
    rw [hke, Nat.add_sub_cancel' hge2]

private lemma card_addEmb_general (N : Nat) (hN : 0 < N)
    (P Q : Type) [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPdvd : Fintype.card P ∣ N) (hQdvd : Fintype.card Q ∣ N) :
    let r : Nat → Nat → Nat := fun p e =>
      Nat.log p ((addTorsion P p e).card / (addTorsion P p (e - 1)).card)
    (addEmb P Q).card =
      ∏ p ∈ N.primeFactors, ∏ e ∈ Finset.Icc 1 (Nat.log2 N),
        ∏ j ∈ Finset.range (r p e - r p (e + 1)),
          ((addTorsion Q p e).card - (addTorsion Q p (e - 1)).card * p ^ (r p (e + 1) + j)) := by
  classical
  dsimp only
  have hPkillN : ∀ x : P, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hPdvd
    rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hQkillN : ∀ x : Q, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hQdvd
    rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hpow_le_log2 : ∀ p ∈ N.primeFactors, N.factorization p ≤ Nat.log2 N := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hleN : p ^ N.factorization p ≤ N :=
      Nat.le_of_dvd hN (Nat.ordProj_dvd N p)
    have h2pow : 2 ^ N.factorization p ≤ N :=
      le_trans (Nat.pow_le_pow_left hprime.two_le _) hleN
    have hlt : N < 2 ^ (Nat.log2 N + 1) := by
      have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
      rwa [← Nat.log2_eq_log_two] at h1
    have hlt2 : 2 ^ N.factorization p < 2 ^ (Nat.log2 N + 1) := lt_of_le_of_lt h2pow hlt
    have hlt3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
    omega
  have hmain : ∀ S : Finset Nat, (∀ p ∈ S, p.Prime) →
      ∀ (P' Q' : Type) [Fintype P'] [Fintype Q'] [AddCommGroup P'] [AddCommGroup Q'],
      (∀ x : P', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ x : Q', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ p ∈ S, N.factorization p ≤ Nat.log2 N) →
      (addEmb P' Q').card =
        ∏ p ∈ S, ∏ e ∈ Finset.Icc 1 (Nat.log2 N),
          ∏ j ∈ Finset.range
            (Nat.log p ((addTorsion P' p e).card / (addTorsion P' p (e - 1)).card) -
             Nat.log p ((addTorsion P' p (e + 1)).card / (addTorsion P' p e).card)),
            ((addTorsion Q' p e).card -
             (addTorsion Q' p (e - 1)).card *
               p ^ (Nat.log p ((addTorsion P' p (e + 1)).card / (addTorsion P' p e).card) + j)) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ P' Q' _ _ _ _ hP1 hQ1 _
      simp only [Finset.prod_empty, one_nsmul] at hP1 hQ1 ⊢
      haveI : Subsingleton P' := ⟨fun a b => (hP1 a).trans (hP1 b).symm⟩
      haveI : Subsingleton Q' := ⟨fun a b => (hQ1 a).trans (hQ1 b).symm⟩
      have hset : addEmb P' Q' = {fun _ => 0} := by
        ext φ
        simp only [mem_addEmb, Finset.mem_singleton]
        constructor
        · intro _; funext x; exact Subsingleton.elim _ _
        · rintro rfl; exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp⟩
      rw [hset, Finset.card_singleton]
    | cons p S hpS ih =>
      intro hprimes P' Q' _ _ _ _ hPk hQk hlog
      have hp : p.Prime := hprimes p (Finset.mem_cons_self p S)
      have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_cons_of_mem hq)
      set M1 := p ^ N.factorization p
      set M2 := ∏ q ∈ S, q ^ N.factorization q
      have hcop : Nat.Coprime M1 M2 := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
        have hq_prime : q.Prime := hS_primes q hq
        have hne : p ≠ q := fun h => hpS (h ▸ hq)
        exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq_prime).mpr hne)
      rw [Finset.prod_cons] at hPk hQk ⊢
      obtain ⟨eP⟩ := coprime_split_equiv hcop hPk
      obtain ⟨eQ⟩ := coprime_split_equiv hcop hQk
      set P1 := nsmulKernel P' M1
      set P2 := nsmulKernel P' M2
      set Q1 := nsmulKernel Q' M1
      set Q2 := nsmulKernel Q' M2
      have hP1k : ∀ x : P1, M1 • x = 0 := fun x => Subtype.ext x.2
      have hP2k : ∀ x : P2, M2 • x = 0 := fun x => Subtype.ext x.2
      have hQ1k : ∀ x : Q1, M1 • x = 0 := fun x => Subtype.ext x.2
      have hQ2k : ∀ x : Q2, M2 • x = 0 := fun x => Subtype.ext x.2
      rw [addEmb_card_congr eP eQ, addEmb_prod_coprime hcop hP1k hP2k hQ1k hQ2k]
      have hP1_log : ∀ x : P1, (p ^ Nat.log2 N) • x = 0 := fun x => by
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p (hlog p (Finset.mem_cons_self p S))
        rw [ht, mul_comm, mul_nsmul', hP1k x, smul_zero]
      have hP1_tor : ∀ e, (addTorsion P' p e).card = (addTorsion P1 p e).card := fun e => by
        rw [addTorsion_card_congr eP p e]
        have hcop_pe : Nat.Coprime (p ^ e) M2 := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
        exact addTorsion_prod_coprime hcop_pe hP2k
      have hQ1_tor : ∀ e, (addTorsion Q' p e).card = (addTorsion Q1 p e).card := fun e => by
        rw [addTorsion_card_congr eQ p e]
        have hcop_pe : Nat.Coprime (p ^ e) M2 := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
        exact addTorsion_prod_coprime hcop_pe hQ2k
      have hP2_tor : ∀ q ∈ S, ∀ e, (addTorsion P' q e).card = (addTorsion P2 q e).card := by
        intro q hq e
        rw [addTorsion_card_congr eP q e, addTorsion_card_congr (AddEquiv.prodComm (M := P1) (N := P2)) q e]
        have hcop_qe : Nat.Coprime (q ^ e) M1 :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _
            ((Nat.coprime_primes (hS_primes q hq) hp).mpr (fun h => hpS (h ▸ hq))))
        exact addTorsion_prod_coprime hcop_qe hP1k
      have hQ2_tor : ∀ q ∈ S, ∀ e, (addTorsion Q' q e).card = (addTorsion Q2 q e).card := by
        intro q hq e
        rw [addTorsion_card_congr eQ q e, addTorsion_card_congr (AddEquiv.prodComm (M := Q1) (N := Q2)) q e]
        have hcop_qe : Nat.Coprime (q ^ e) M1 :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _
            ((Nat.coprime_primes (hS_primes q hq) hp).mpr (fun h => hpS (h ▸ hq))))
        exact addTorsion_prod_coprime hcop_qe hQ1k
      have h1 := card_addEmb_pgroup hp (Q := Q1) hP1_log
      have h2 := ih hS_primes P2 Q2 hP2k hQ2k (fun q hq => hlog q (Finset.mem_cons_of_mem hq))
      rw [h1, h2]
      congr 1
      · refine Finset.prod_congr rfl (fun e _ => ?_)
        simp only [hP1_tor, hQ1_tor, Nat.add_sub_cancel]
      · refine Finset.prod_congr rfl (fun q hq => ?_)
        refine Finset.prod_congr rfl (fun e _ => ?_)
        simp only [hP2_tor q hq, hQ2_tor q hq, Nat.add_sub_cancel]
  have hprodN : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    set M := ∏ p ∈ N.primeFactors, p ^ N.factorization p
    have hMdvd : M ∣ N := by
      have hgen : ∀ T : Finset Nat, (∀ p ∈ T, p ∈ N.primeFactors) →
          (∏ p ∈ T, p ^ N.factorization p) ∣ N := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons r U hrU ihU =>
          intro hsub
          rw [Finset.prod_cons]
          have hrN : r ∈ N.primeFactors := hsub r (Finset.mem_cons_self r U)
          have hUsub : ∀ q ∈ U, q ∈ N.primeFactors := fun q hq => hsub q (Finset.mem_cons_of_mem hq)
          have hcopU : Nat.Coprime (r ^ N.factorization r) (∏ q ∈ U, q ^ N.factorization q) := by
            refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
            refine Nat.Coprime.pow_right _ ((Nat.coprime_primes
              (Nat.prime_of_mem_primeFactors hrN) (Nat.prime_of_mem_primeFactors (hUsub q hq))).mpr ?_)
            exact fun h => hrU (h ▸ hq)
          exact hcopU.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd N r) (ihU hUsub)
      exact hgen N.primeFactors (fun _ hp => hp)
    obtain ⟨q, hq⟩ := hMdvd
    have hq1 : q = 1 := by
      by_contra hqne1
      have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; omega
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hqne1
      have hpN : p ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpq ⟨M, by linarith⟩, ne_of_gt hN⟩
      have hpowM : p ^ N.factorization p ∣ M :=
        Finset.dvd_prod_of_mem (fun r => r ^ N.factorization r) hpN
      have hsucc : p ^ (N.factorization p + 1) ∣ N := by
        conv_rhs => rw [hq]
        rw [pow_succ]
        exact mul_dvd_mul hpowM hpq
      have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
      omega
    rw [hq1, mul_one] at hq
    exact hq.symm
  exact hmain N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) P Q
    (by rwa [hprodN]) (by rwa [hprodN]) hpow_le_log2

private lemma main_theorem {d : Nat} (n : Fin d → Nat) (hN : 0 < ∑ i, n i)
    {h k : Nat} (w : Fin h → Equiv.Perm (Elem n)) (z : Fin k → Equiv.Perm (Elem n))
    (hw : isTrans w) (hz : isTrans z) (habelA : abelSet (symSet w)) :
    let N := ∑ i, n i
    let A := symSet w
    let B := symSet z
    let ways := ∏ p ∈ N.primeFactors, ∏ e ∈ Finset.Icc 1 (Nat.log2 N),
      ∏ j ∈ Finset.range (rankB B p e - rankB B p (e + 1)),
        (torsionCard A p e - torsionCard A p (e - 1) * p ^ (rankB B p (e + 1) + j))
    ((goodSet w z).image (orbitSet w z)).card * A.card =
      (if abelSet B then ways else 0) * ∏ i, B.card ^ (n i / B.card) * (n i / B.card).factorial := by
  classical
  dsimp only
  by_cases habelB : abelSet (symSet z)
  · rw [if_pos habelB]
    rw [card_good_orbits_eq_emb_mul hw hz habelA habelB]
    congr 1
    letI : CommGroup (symSubgroup w) :=
      { mul_comm := fun a b => Subtype.ext (habelA a.1 a.2 b.1 b.2) }
    letI : CommGroup (symSubgroup z) :=
      { mul_comm := fun a b => Subtype.ext (habelB a.1 a.2 b.1 b.2) }
    have hAdvd : Fintype.card (Additive (symSubgroup w)) ∣ ∑ i, n i := by
      have hcardA : Fintype.card (Additive (symSubgroup w)) = Fintype.card (symSubgroup w) :=
        (Fintype.card_of_bijective Additive.ofMul.bijective).symm
      rw [hcardA]
      refine Finset.dvd_sum (fun i _ => ?_)
      exact (free_hom_orbit_decomp (symSubgroup w).subtype
        (fun a => (Finset.mem_filter.mp a.2).1)
        (fun a x hfix => Subtype.ext (sym_free_of_trans hw a.2 hfix)) i).1
    have hBdvd : Fintype.card (Additive (symSubgroup z)) ∣ ∑ i, n i := by
      have hcardB : Fintype.card (Additive (symSubgroup z)) = Fintype.card (symSubgroup z) :=
        (Fintype.card_of_bijective Additive.ofMul.bijective).symm
      rw [hcardB]
      refine Finset.dvd_sum (fun i _ => ?_)
      exact (free_hom_orbit_decomp (symSubgroup z).subtype
        (fun b => (Finset.mem_filter.mp b.2).1)
        (fun b x hfix => Subtype.ext (sym_free_of_trans hz b.2 hfix)) i).1
    have hEmbEq :
        (mulEmb w z).card =
        (addEmb (Additive (symSubgroup z)) (Additive (symSubgroup w))).card := by
      refine Finset.card_bij (fun φ _ x => Additive.ofMul (φ (Additive.toMul x))) ?_ ?_ ?_
      · intro φ hφ
        obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hφ
        rw [mem_addEmb]
        exact ⟨Additive.ofMul.injective.comp (hinj.comp Additive.toMul.injective),
          fun x y => by simpa [toMul_add, ofMul_mul] using congrArg Additive.ofMul (hmul (Additive.toMul x) (Additive.toMul y))⟩
      · intro φ1 _ φ2 _ hEq
        funext b
        exact Additive.ofMul.injective (congrFun hEq (Additive.ofMul b))
      · intro ψ hψ
        obtain ⟨hinj, hadd⟩ := mem_addEmb.mp hψ
        refine ⟨fun b => Additive.toMul (ψ (Additive.ofMul b)), ?_, funext (fun _ => rfl)⟩
        rw [mem_mulEmb]
        exact ⟨Additive.toMul.injective.comp (hinj.comp Additive.ofMul.injective),
          fun x y => by simpa [ofMul_mul, toMul_add] using congrArg Additive.toMul (hadd (Additive.ofMul x) (Additive.ofMul y))⟩
    have hTorA : ∀ p e, (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
      intro p e
      unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(Additive.toMul x).2, ?_⟩
        have h1 : (Additive.toMul x) ^ (p ^ e) = 1 := by
          have := congrArg Additive.toMul hx
          simpa using this
        exact congrArg Subtype.val h1
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgA, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgA⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective
        exact Subtype.ext (by simpa using hgpow)
    have hTorB : ∀ p e, (addTorsion (Additive (symSubgroup z)) p e).card = torsionCard (symSet z) p e := by
      intro p e
      unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(Additive.toMul x).2, ?_⟩
        have h1 : (Additive.toMul x) ^ (p ^ e) = 1 := by
          have := congrArg Additive.toMul hx
          simpa using this
        exact congrArg Subtype.val h1
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgB, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgB⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective
        exact Subtype.ext (by simpa using hgpow)
    rw [hEmbEq, card_addEmb_general (∑ i, n i) hN _ _ hBdvd hAdvd]
    simp only [hTorA, hTorB, rankB]
  · rw [if_neg habelB, Nat.zero_mul]
    have hemp : goodSet w z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      apply habelB
      intro b1 hb1 b2 hb2
      have hfb := (Finset.mem_filter.mp hf).2
      obtain ⟨a1, ha1, h1⟩ := hfb b1 hb1
      obtain ⟨a2, ha2, h2⟩ := hfb b2 hb2
      have hcomm := habelA a1 ha1 a2 ha2
      refine Equiv.ext (fun x => ?_)
      have hfx : ∀ (b a : Equiv.Perm (Elem n)), (∀ y, b (f y) = f (a y)) → b x = f (a (f⁻¹ x)) :=
        fun b a h => by have := h (f⁻¹ x); rwa [perm_apply_inv] at this
      simp only [Equiv.Perm.mul_apply]
      have he1 : b1 (b2 x) = f ((a1 * a2) (f⁻¹ x)) := by
        rw [hfx b2 a2 h2, h1]; rfl
      have he2 : b2 (b1 x) = f ((a2 * a1) (f⁻¹ x)) := by
        rw [hfx b1 a1 h1, h2]; rfl
      rw [he1, he2, hcomm]
    rw [hemp, Finset.image_empty, Finset.card_empty, Nat.zero_mul]

private lemma main_theorem_gen {d : Nat} (n : Fin d → Nat) (hN : 0 < ∑ i, n i)
    {h k : Nat} (w : Fin h → Equiv.Perm (Elem n)) (z : Fin k → Equiv.Perm (Elem n))
    (hw : isTrans w) (hz : isTrans z)
    (A' B' : Finset (Equiv.Perm (Elem n))) (hA : A' = symSet w) (hB : B' = symSet z)
    (good' : Finset (Equiv.Perm (Elem n))) (hgood : good' = goodSet w z)
    (orb' : Equiv.Perm (Elem n) → Finset (Equiv.Perm (Elem n))) (horb : ∀ f, orb' f = orbitSet w z f)
    (TA' TB' : Nat → Nat → Nat)
    (hTA : ∀ p e, TA' p e = torsionCard (symSet w) p e)
    (hTB : ∀ p e, TB' p e = torsionCard (symSet z) p e)
    (lhs_card : Nat) (hlhs : lhs_card = ((goodSet w z).image (orbitSet w z)).card)
    (abelA : abelSet A')
    (decB : Decidable (abelSet B')) :
    let N := ∑ i, n i
    let r' := fun p e => Nat.log p (TB' p e / TB' p (e - 1))
    let ways' := ∏ p ∈ N.primeFactors, ∏ e ∈ Finset.Icc 1 (Nat.log2 N),
      ∏ j ∈ Finset.range (r' p e - r' p (e + 1)),
        (TA' p e - TA' p (e - 1) * p ^ (r' p (e + 1) + j))
    lhs_card * A'.card =
      (@ite Nat (abelSet B') decB ways' 0) * ∏ i, B'.card ^ (n i / B'.card) * (n i / B'.card).factorial := by
  dsimp only
  subst hA hB
  rw [hlhs]
  have hr' : ∀ p e, Nat.log p (TB' p e / TB' p (e - 1)) = rankB (symSet z) p e := fun p e => by
    rw [hTB p e, hTB p (e - 1)]; rfl
  simp only [hr', hTA]
  have hm := main_theorem n hN w z hw hz abelA
  dsimp only at hm
  by_cases h : abelSet (symSet z)
  · rw [if_pos h] at hm
    cases decB with
    | isTrue _ => exact hm
    | isFalse h' => exact absurd h h'
  · rw [if_neg h] at hm
    cases decB with
    | isTrue h' => exact absurd h' h
    | isFalse _ => exact hm

end

end PEqualNP.Outside.L_lib_2563_aux

theorem PEqualNP.Outside.L_lib_2563 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (n : Fin d → Nat), 0 < ∑ i, n i →
  let S := (i : Fin d) × Fin (n i)
  let G := Finset.univ.filter (fun g : Equiv.Perm S => ∀ x, (g x).1 = x.1)
  let trans := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y
  let sym := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    G.filter (fun g => ∀ j x, g (w j x) = w j (g x))
  ∀ (h k : Nat) (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S),
    trans w → trans z →
    let A := sym w
    let B := sym z
    let N := ∑ i, n i
    let abel := fun (F : Finset (Equiv.Perm S)) => ∀ g ∈ F, ∀ h ∈ F, g*h = h*g
    let T := fun (F : Finset (Equiv.Perm S)) (p e : Nat) => (F.filter (fun g => g^(p^e) = 1)).card
    let r := fun (p e : Nat) => Nat.log p (T B p e / T B p (e-1))
    let ways := ∏ p ∈ N.primeFactors, ∏ e ∈ Finset.Icc 1 (Nat.log2 N),
      ∏ j ∈ Finset.range (r p e - r p (e+1)),
        (T A p e - T A p (e-1) * p^(r p (e+1)+j))
    let good := G.filter (fun f => ∀ b ∈ B, ∃ leftPerm ∈ A, ∀ x, b (f x) = f (leftPerm x))
    let orbit := fun (f : Equiv.Perm S) => G.filter (fun v =>
      ∃ leftPerm ∈ A, ∃ b ∈ B, ∀ x, v (leftPerm x) = b (f x))
    abel A → (good.image orbit).card * A.card =
      (if abel B then ways else 0) * ∏ i, B.card ^ (n i / B.card) * Nat.factorial (n i / B.card) := by
  intro d n hN S G trans sym h k w z hw hz A B N abel T r ways good orbit habelA
  have hG : G = PEqualNP.Outside.L_lib_2563_aux.Gset n := by
    ext g; simp only [G, PEqualNP.Outside.L_lib_2563_aux.Gset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hA : A = PEqualNP.Outside.L_lib_2563_aux.symSet w := by
    ext g; simp only [A, sym, PEqualNP.Outside.L_lib_2563_aux.symSet, Finset.mem_filter, hG]; rfl
  have hB : B = PEqualNP.Outside.L_lib_2563_aux.symSet z := by
    ext g; simp only [B, sym, PEqualNP.Outside.L_lib_2563_aux.symSet, Finset.mem_filter, hG]; rfl
  have hgood : good = PEqualNP.Outside.L_lib_2563_aux.goodSet w z := by
    ext f; simp only [good, PEqualNP.Outside.L_lib_2563_aux.goodSet, Finset.mem_filter, hG, hA, hB]; rfl
  have horb : ∀ f, orbit f = PEqualNP.Outside.L_lib_2563_aux.orbitSet w z f := by
    intro f; ext v; simp only [orbit, PEqualNP.Outside.L_lib_2563_aux.orbitSet, Finset.mem_filter, hG, hA, hB]; rfl
  have hTA : ∀ p e, T A p e = PEqualNP.Outside.L_lib_2563_aux.torsionCard (PEqualNP.Outside.L_lib_2563_aux.symSet w) p e := by
    intro p e; dsimp only [T]; unfold PEqualNP.Outside.L_lib_2563_aux.torsionCard
    apply congrArg Finset.card; ext g; simp only [Finset.mem_filter, hA]
  have hTB : ∀ p e, T B p e = PEqualNP.Outside.L_lib_2563_aux.torsionCard (PEqualNP.Outside.L_lib_2563_aux.symSet z) p e := by
    intro p e; dsimp only [T]; unfold PEqualNP.Outside.L_lib_2563_aux.torsionCard
    apply congrArg Finset.card; ext g; simp only [Finset.mem_filter, hB]
  have hlhs : (good.image orbit).card = ((PEqualNP.Outside.L_lib_2563_aux.goodSet w z).image
      (PEqualNP.Outside.L_lib_2563_aux.orbitSet w z)).card := by
    apply congrArg Finset.card
    ext O
    simp only [Finset.mem_image, hgood, horb]; rfl
  have hres := PEqualNP.Outside.L_lib_2563_aux.main_theorem_gen n hN w z hw hz A B hA hB good hgood orbit horb
    (T A) (T B) hTA hTB _ hlhs habelA (Classical.propDecidable _)
  dsimp only at hres
  dsimp only [ways, r, N, abel]
  convert hres
