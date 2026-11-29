import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2598_aux

open Finset
open scoped Classical
noncomputable section

private abbrev Pair (n : Nat) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

private abbrev isPiece {n : Nat} (w : Pair n) : Prop :=
  ∀ x y : Fin n, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y

private def symSet {n : Nat} (w : Pair n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun g : Equiv.Perm (Fin n) =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))

private abbrev abelSet {n : Nat} (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g * h = h * g

private def torsionCard {n : Nat} (F : Finset (Equiv.Perm (Fin n))) (p e : Nat) : Nat :=
  (F.filter (fun g => g ^ (p ^ e) = 1)).card

private def goodSet {n : Nat} (w z : Pair n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun f : Equiv.Perm (Fin n) =>
    ∀ b ∈ symSet z, ∃ a ∈ symSet w, ∀ x, b (f x) = f (a x))

private def orbitSet {n : Nat} (w z : Pair n) (f : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun v : Equiv.Perm (Fin n) =>
    ∃ a ∈ symSet w, ∃ b ∈ symSet z, ∀ x, v (a x) = b (f x))

private def countVal {n : Nat} (w z : Pair n) : Nat :=
  ((goodSet w z).image (orbitSet w z)).card

private abbrev isProbe {n : Nat} (z : Pair n) : Prop :=
  isPiece z ∧ (∃ g ∈ symSet z, orderOf g = (symSet z).card) ∧
  ((symSet z).card = 1 ∨ ∃ p ∈ n.primeFactors, ∃ e : Nat, 0 < e ∧ (symSet z).card = p ^ e)

private lemma perm_apply_inv {α : Type*} (a : Equiv.Perm α) (x : α) : a (a⁻¹ x) = x :=
  Equiv.apply_symm_apply a x

private lemma perm_inv_apply {α : Type*} (a : Equiv.Perm α) (x : α) : a⁻¹ (a x) = x :=
  Equiv.symm_apply_apply a x

private lemma one_mem_symSet {n : Nat} (w : Pair n) : (1 : Equiv.Perm (Fin n)) ∈ symSet w := by
  simp [symSet]

private lemma mul_mem_symSet {n : Nat} {w : Pair n} {a b : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) (hb : b ∈ symSet w) : a * b ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  intro x
  exact ⟨by simp [Equiv.Perm.mul_apply, (hb x).1, (ha _).1],
         by simp [Equiv.Perm.mul_apply, (hb x).2, (ha _).2]⟩

private lemma inv_mem_symSet {n : Nat} {w : Pair n} {a : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) : a⁻¹ ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro x
  constructor
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).1, perm_apply_inv]
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).2, perm_apply_inv]

private lemma sym_card_pos {n : Nat} (w : Pair n) : 0 < (symSet w).card :=
  Finset.card_pos.mpr ⟨1, one_mem_symSet w⟩

private lemma sym_free_of_piece {n : Nat} {w : Pair n} (hw : isPiece w)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ symSet w) {x0 : Fin n} (hfix : g x0 = x0) :
    g = 1 := by
  have hcomm := (Finset.mem_filter.mp hg).2
  refine Equiv.ext (fun y => ?_)
  change g y = y
  have hreach := hw x0 y
  induction hreach with
  | refl => exact hfix
  | tail _ hstep ih =>
    rcases hstep with h1 | h1 | h2 | h2
    · rw [← h1, (hcomm _).1, ih]
    · apply w.1.injective; rw [← (hcomm _).1, h1, ih]
    · rw [← h2, (hcomm _).2, ih]
    · apply w.2.injective; rw [← (hcomm _).2, h2, ih]

private def symSubgroup {n : Nat} (w : Pair n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := (symSet w : Set (Equiv.Perm (Fin n)))
  one_mem' := one_mem_symSet w
  mul_mem' ha hb := mul_mem_symSet ha hb
  inv_mem' ha := inv_mem_symSet ha

private instance symSubgroupFintype {n : Nat} (w : Pair n) : Fintype (symSubgroup w) :=
  Finset.Subtype.fintype (symSet w)

private lemma card_symSubgroup {n : Nat} (w : Pair n) :
    Fintype.card (symSubgroup w) = (symSet w).card := by
  change Fintype.card {g // g ∈ symSet w} = (symSet w).card
  exact Fintype.card_coe (symSet w)

private lemma free_hom_orbit_decomp {n : Nat} {K : Type*} [Fintype K] [DecidableEq K] [Group K]
    (ρ : K →* Equiv.Perm (Fin n)) (hfree : ∀ g x, ρ g x = x → g = 1) :
    Fintype.card K ∣ n ∧
    ∃ e : Fin (n / Fintype.card K) × K ≃ Fin n,
      ∀ r g1 g2, ρ g1 (e (r, g2)) = e (r, g1 * g2) := by
  classical
  have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  let orb : Fin n → Finset (Fin n) := fun k => (Finset.univ : Finset K).image (fun g => ρ g k)
  have horb_card : ∀ k : Fin n, (orb k).card = Fintype.card K := by
    intro k
    have hinj : Function.Injective (fun g : K => ρ g k) := by
      intro g1 g2 hEq
      dsimp only at hEq
      have hfix : ρ (g2⁻¹ * g1) k = k := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, hEq, perm_inv_apply]
      have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
      have := congrArg (g2 * ·) h12
      simpa [← mul_assoc] using this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have horb_self : ∀ k, k ∈ orb k := fun k =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
  have horb_eq : ∀ k1 k2, k2 ∈ orb k1 → orb k2 = orb k1 := by
    intro k1 k2 hk2
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hk2
    ext y
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g * g0, by simp [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨g, rfl⟩; exact ⟨g * g0⁻¹, by simp [map_mul, Equiv.Perm.mul_apply]⟩
  let orbs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).image orb
  have huniv_eq : (Finset.univ : Finset (Fin n)) = orbs.biUnion id := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨orb k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, horb_self k⟩
  have hpw : (orbs : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, orbs, Finset.mem_image, Finset.mem_univ, true_and] at hO1 hO2
    obtain ⟨k1, rfl⟩ := hO1
    obtain ⟨k2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne ((horb_eq k1 y hy1).symm.trans (horb_eq k2 y hy2))
  have horbs_card : orbs.card * Fintype.card K = n := by
    calc orbs.card * Fintype.card K
        = ∑ O ∈ orbs, Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ orbs, O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
          exact (horb_card k).symm
      _ = (orbs.biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = n := by rw [← huniv_eq, Finset.card_univ, Fintype.card_fin]
  have hdvd : Fintype.card K ∣ n := ⟨orbs.card, by linarith⟩
  have hq : orbs.card = n / Fintype.card K := by
    have h1 := Nat.mul_div_cancel orbs.card hKpos
    rw [horbs_card] at h1
    exact h1.symm
  let idx : Fin (n / Fintype.card K) ≃ {O // O ∈ orbs} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hq]))
  have hrep : ∀ r : Fin (n / Fintype.card K), ∃ k : Fin n, orb k = (idx r).1 := fun r => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (idx r).2
    exact ⟨k, hk⟩
  choose reps hrep_orb using hrep
  let eFun : Fin (n / Fintype.card K) × K → Fin n := fun p => ρ p.2 (reps p.1)
  have hbij : Function.Bijective eFun := by
    refine (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨?_, ?_⟩
    · intro ⟨r1, g1⟩ ⟨r2, g2⟩ hEq
      have hm1 : ρ g1 (reps r1) ∈ orb (reps r1) :=
        Finset.mem_image.mpr ⟨g1, Finset.mem_univ g1, rfl⟩
      have hm2 : ρ g2 (reps r2) ∈ orb (reps r2) :=
        Finset.mem_image.mpr ⟨g2, Finset.mem_univ g2, rfl⟩
      have horbeq : orb (reps r1) = orb (reps r2) := by
        have h1 := horb_eq (reps r1) _ hm1
        have h2 := horb_eq (reps r2) _ hm2
        rw [show ρ g1 (reps r1) = ρ g2 (reps r2) from hEq] at h1
        exact h1.symm.trans h2
      rw [hrep_orb, hrep_orb] at horbeq
      have hr : r1 = r2 := idx.injective (Subtype.ext horbeq)
      subst hr
      have hfix : ρ (g2⁻¹ * g1) (reps r1) = reps r1 := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, show ρ g1 (reps r1) = ρ g2 (reps r1) from hEq, perm_inv_apply]
      have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
      have hg : g1 = g2 := by
        have := congrArg (g2 * ·) h12
        simpa [← mul_assoc] using this
      exact Prod.ext rfl hg
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel hdvd]
  refine ⟨hdvd, Equiv.ofBijective eFun hbij, ?_⟩
  intro r g1 g2
  change ρ g1 (ρ g2 (reps r)) = ρ (g1 * g2) (reps r)
  rw [map_mul, Equiv.Perm.mul_apply]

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

private def mulEmb {n : Nat} (w z : Pair n) : Finset (symSubgroup z → symSubgroup w) :=
  Finset.univ.filter (fun φ => Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y)

private lemma mem_mulEmb {n : Nat} {w z : Pair n} {φ : symSubgroup z → symSubgroup w} :
    φ ∈ mulEmb w z ↔ Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  simp [mulEmb]

private lemma countVal_mul_card_abel {n : Nat} {w z : Pair n}
    (hw : isPiece w) (hz : isPiece z) (habelA : abelSet (symSet w)) :
    countVal w z * (symSet w).card =
      (mulEmb w z).card * (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial := by
  classical
  have horb_coset : ∀ f ∈ goodSet w z, orbitSet w z f = (symSet w).image (fun a => f * a) := by
    intro f hf
    have hfb := (Finset.mem_filter.mp hf).2
    ext v
    simp only [orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, hv⟩
      obtain ⟨a0, ha0, hbf⟩ := hfb b hb
      refine ⟨a0 * a⁻¹, mul_mem_symSet ha0 (inv_mem_symSet ha), ?_⟩
      refine Equiv.ext (fun x => ?_)
      have h1 := hv (a⁻¹ x)
      rw [perm_apply_inv] at h1
      rw [h1, hbf (a⁻¹ x)]
      simp [Equiv.Perm.mul_apply]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a⁻¹, inv_mem_symSet ha, 1, one_mem_symSet z, fun x => ?_⟩
      simp [Equiv.Perm.mul_apply]
  have horb_good : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, v ∈ goodSet w z := by
    intro f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro b hb
    obtain ⟨a0, ha0, hbf⟩ := hf b hb
    refine ⟨a0, ha0, fun x => ?_⟩
    simp only [Equiv.Perm.mul_apply, hbf]
    exact congrArg f (Equiv.congr_fun (habelA a0 ha0 a ha) x)
  have horb_eq : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, orbitSet w z v = orbitSet w z f := by
    intro f hf v hv
    have hvgood := horb_good f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hv
    rw [horb_coset _ hvgood, horb_coset f hf]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a0 * a, mul_mem_symSet ha0 ha, by group⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a0⁻¹ * a, mul_mem_symSet (inv_mem_symSet ha0) ha, by group⟩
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
  have hpw : (((goodSet w z).image (orbitSet w z) : Finset (Finset (Equiv.Perm (Fin n)))) :
      Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨f1, hf1, rfl⟩ := hO1
    obtain ⟨f2, hf2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((horb_eq f1 hf1 v hv1).symm.trans (horb_eq f2 hf2 v hv2))
  have hLHS : countVal w z * (symSet w).card = (goodSet w z).card := by
    unfold countVal
    calc ((goodSet w z).image (orbitSet w z)).card * (symSet w).card
        = ∑ O ∈ (goodSet w z).image (orbitSet w z), (symSet w).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ (goodSet w z).image (orbitSet w z), O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hO
          rw [horb_coset f hf, Finset.card_image_of_injective _ (fun a1 a2 h => mul_left_cancel h)]
      _ = (((goodSet w z).image (orbitSet w z)).biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = (goodSet w z).card := by rw [← hgood_part]
  rw [hLHS, mul_assoc]
  have hphi_ex : ∀ f ∈ goodSet w z, ∃ φ ∈ mulEmb w z, ∀ b : symSubgroup z, (φ b).1 = f⁻¹ * b.1 * f := by
    intro f hf
    have hfb := (Finset.mem_filter.mp hf).2
    have hmemA : ∀ b : symSubgroup z, f⁻¹ * b.1 * f ∈ symSet w := by
      intro b
      obtain ⟨a, ha, hab⟩ := hfb b.1 b.2
      have hEq : f⁻¹ * b.1 * f = a := Equiv.ext (fun x => by
        simp only [Equiv.Perm.mul_apply, hab, perm_inv_apply])
      rwa [hEq]
    let φ : symSubgroup z → symSubgroup w := fun b => ⟨f⁻¹ * b.1 * f, hmemA b⟩
    have hinj : Function.Injective φ := fun b1 b2 h =>
      Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
    have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun b1 b2 => Subtype.ext (by
      dsimp only [φ]; simp only [Subgroup.coe_mul]; group)
    exact ⟨φ, mem_mulEmb.mpr ⟨hinj, hmul⟩, fun _ => rfl⟩
  let toEmb : Equiv.Perm (Fin n) → (symSubgroup z → symSubgroup w) := fun f =>
    if hf : f ∈ goodSet w z then (hphi_ex f hf).choose else fun _ => 1
  have hmaps : ∀ f ∈ goodSet w z, toEmb f ∈ mulEmb w z := fun f hf => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.1
  have htoEmb_eq : ∀ f (hf : f ∈ goodSet w z) (b : symSubgroup z),
      (toEmb f b).1 = f⁻¹ * b.1 * f := fun f hf b => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.2 b
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ φ ∈ mulEmb w z,
      ((goodSet w z).filter (fun f => toEmb f = φ)).card =
        (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial := by
    intro φ hφ
    obtain ⟨hφ_inj, hφ_mul⟩ := mem_mulEmb.mp hφ
    have hφ_one : φ 1 = 1 := by
      have h1 := hφ_mul 1 1
      rw [mul_one] at h1
      exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h1.symm)
    let ρ1 : symSubgroup z →* Equiv.Perm (Fin n) :=
      { toFun := fun b => (φ b).1
        map_one' := by rw [hφ_one]; rfl
        map_mul' := fun b1 b2 => by rw [hφ_mul]; rfl }
    let ρ2 : symSubgroup z →* Equiv.Perm (Fin n) := (symSubgroup z).subtype
    have hρ1_free : ∀ b x, ρ1 b x = x → b = 1 := fun b x hfix => by
      have h1 : (φ b).1 = 1 := sym_free_of_piece hw (φ b).2 hfix
      exact hφ_inj (Subtype.ext (h1.trans (congrArg Subtype.val hφ_one).symm))
    have hρ2_free : ∀ b x, ρ2 b x = x → b = 1 := fun b x hfix =>
      Subtype.ext (sym_free_of_piece hz b.2 hfix)
    letI : DecidableEq (symSubgroup z) := Classical.decEq _
    obtain ⟨_, e1, he1⟩ := free_hom_orbit_decomp ρ1 hρ1_free
    obtain ⟨_, e2, he2⟩ := free_hom_orbit_decomp ρ2 hρ2_free
    let Eqi : Finset (Equiv.Perm (Fin (n / Fintype.card (symSubgroup z)) × symSubgroup z)) :=
      Finset.univ.filter (fun τ => ∀ (b : symSubgroup z) r g,
        τ (r, b * g) = ((τ (r, g)).1, b * (τ (r, g)).2))
    have hRHS_eq : (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial = Eqi.card := by
      rw [← card_symSubgroup z]
      exact (card_equivariant_perms).symm
    rw [hRHS_eq]
    have hchar : ∀ f : Equiv.Perm (Fin n),
        (f ∈ goodSet w z ∧ toEmb f = φ) ↔
        (∀ (b : symSubgroup z) (x : Fin n), b.1 (f x) = f ((φ b).1 x)) := by
      intro f
      constructor
      · rintro ⟨hf, rfl⟩ b x
        have h2 := Equiv.congr_fun (htoEmb_eq f hf b) x
        simp only [Equiv.Perm.mul_apply] at h2
        rw [h2, perm_apply_inv]
      · intro hcomm
        have hfg : f ∈ goodSet w z := by
          simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun b hb => ⟨(φ ⟨b, hb⟩).1, (φ ⟨b, hb⟩).2, fun x => hcomm ⟨b, hb⟩ x⟩
        refine ⟨hfg, funext (fun b => Subtype.ext ?_)⟩
        rw [htoEmb_eq f hfg b]
        refine Equiv.ext (fun x => ?_)
        simp only [Equiv.Perm.mul_apply, hcomm b x, perm_inv_apply]
    refine Finset.card_bij (fun f _ => e1.trans (f.trans e2.symm)) ?_ ?_ ?_
    · intro f hf
      have hcomm := (hchar f).mp (Finset.mem_filter.mp hf)
      simp only [Eqi, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b r g
      apply e2.injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [← he2, Equiv.apply_symm_apply, ← he1]
      exact (hcomm b (e1 (r, g))).symm
    · intro f1 _ f2 _ hEq
      refine Equiv.ext (fun x => ?_)
      have h1 := Equiv.congr_fun hEq (e1.symm x)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
      exact e2.symm.injective h1
    · intro τ hτ
      let f : Equiv.Perm (Fin n) := e1.symm.trans (τ.trans e2)
      have hcomm : ∀ (b : symSubgroup z) (x : Fin n), b.1 (f x) = f ((φ b).1 x) := by
        intro b x
        set p := e1.symm x
        have hx : x = e1 p := (e1.apply_symm_apply x).symm
        have hτb := (Finset.mem_filter.mp hτ).2 b p.1 p.2
        have hL : b.1 (f x) = e2 ((τ p).1, b * (τ p).2) := by
          change ρ2 b (e2 (τ (e1.symm x))) = _
          rw [he2]
        have hR : f ((φ b).1 x) = e2 (τ (p.1, b * p.2)) := by
          change e2 (τ (e1.symm (ρ1 b x))) = _
          rw [hx, he1 p.1 b p.2, Equiv.symm_apply_apply]
        rw [hL, hR, hτb]
      refine ⟨f, Finset.mem_filter.mpr ((hchar f).mpr hcomm), Equiv.ext (fun p => ?_)⟩
      simp [f]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma mulEmb_card_of_card_one {n : Nat} {w z : Pair n} (h1 : (symSet z).card = 1) :
    (mulEmb w z).card = 1 := by
  have hsub : Subsingleton (symSubgroup z) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_symSubgroup, h1])
  have hset : mulEmb w z = {fun _ => 1} := by
    ext φ
    simp only [mem_mulEmb, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmul⟩
      have hφ1 : φ 1 = 1 := by
        have h := hmul 1 1; rw [mul_one] at h
        exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h.symm)
      funext x; rw [Subsingleton.elim x 1, hφ1]
    · rintro rfl
      exact ⟨fun a b _ => Subsingleton.elim a b, fun _ _ => (mul_one 1).symm⟩
  rw [hset, Finset.card_singleton]

private lemma mulEmb_card_cyclic_prime_pow {n : Nat} {w z : Pair n}
    {p e : Nat} (hp : p.Prime) (he : 0 < e)
    (hcard : (symSet z).card = p ^ e)
    {g0 : Equiv.Perm (Fin n)} (hg0 : g0 ∈ symSet z) (hord : orderOf g0 = p ^ e) :
    (mulEmb w z).card = torsionCard (symSet w) p e - torsionCard (symSet w) p (e - 1) := by
  classical
  let g0s : symSubgroup z := ⟨g0, hg0⟩
  have hpow_val : ∀ k : Nat, (g0s ^ k).1 = g0 ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Subgroup.coe_mul, ih]
  have hg0s_pe : g0s ^ (p ^ e) = 1 := Subtype.ext (by rw [hpow_val, ← hord, pow_orderOf_eq_one]; rfl)
  have hgen_inj : Function.Injective (fun r : Fin (p ^ e) => g0s ^ r.val) := by
    intro r1 r2 hEq
    have hEq' : g0 ^ r1.val = g0 ^ r2.val := by
      have := congrArg Subtype.val hEq
      rwa [hpow_val, hpow_val] at this
    apply Fin.ext
    by_cases hle : r1.val ≤ r2.val
    · have h1 : g0 ^ (r2.val - r1.val) = 1 := by
        apply mul_left_cancel (a := g0 ^ r1.val)
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hEq']
      have hdv0 : orderOf g0 ∣ r2.val - r1.val := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdv0
      have hlt : r2.val - r1.val < p ^ e := by have := r2.isLt; omega
      have h0 : r2.val - r1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdv0 hlt
      omega
    · have h1 : g0 ^ (r1.val - r2.val) = 1 := by
        apply mul_left_cancel (a := g0 ^ r2.val)
        rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, hEq'.symm]
      have hdv0 : orderOf g0 ∣ r1.val - r2.val := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdv0
      have hlt : r1.val - r2.val < p ^ e := by have := r1.isLt; omega
      have h0 : r1.val - r2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdv0 hlt
      omega
  have hgen_bij : Function.Bijective (fun r : Fin (p ^ e) => g0s ^ r.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hgen_inj, by rw [Fintype.card_fin, card_symSubgroup, hcard]⟩
  let genEquiv : Fin (p ^ e) ≃ symSubgroup z := Equiv.ofBijective _ hgen_bij
  have hSsub : (symSet w).filter (fun a => a ^ (p ^ (e - 1)) = 1) ⊆
      (symSet w).filter (fun a => a ^ (p ^ e) = 1) := by
    intro a ha
    obtain ⟨haW, hpow⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haW, ?_⟩
    have hexp : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    rw [hexp, pow_mul, hpow, one_pow]
  have hSdiff : ((symSet w).filter (fun a => a ^ (p ^ e) = 1) \
      (symSet w).filter (fun a => a ^ (p ^ (e - 1)) = 1)).card =
      torsionCard (symSet w) p e - torsionCard (symSet w) p (e - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub]
    rfl
  rw [← hSdiff]
  refine Finset.card_bij (fun φ _ => (φ g0s).1) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hφ
    have hφ1 : φ 1 = 1 := by
      have h := hmul 1 1; rw [mul_one] at h
      exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h.symm)
    have hφpow : ∀ (k : Nat) (x : symSubgroup z), φ (x ^ k) = (φ x) ^ k := fun k x => by
      induction k with
      | zero => simpa using hφ1
      | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
    rw [Finset.mem_sdiff]
    constructor
    · refine Finset.mem_filter.mpr ⟨(φ g0s).2, ?_⟩
      have h1 : (φ g0s) ^ (p ^ e) = 1 := by rw [← hφpow, hg0s_pe, hφ1]
      exact congrArg Subtype.val h1
    · intro hbad
      have h1 : (φ g0s).1 ^ (p ^ (e - 1)) = 1 := (Finset.mem_filter.mp hbad).2
      have h2 : φ (g0s ^ (p ^ (e - 1))) = φ 1 := by
        rw [hφpow, hφ1]; exact Subtype.ext h1
      have h3 : g0 ^ (p ^ (e - 1)) = 1 := by
        have := congrArg Subtype.val (hinj h2)
        rwa [hpow_val] at this
      have hdv : p ^ e ∣ p ^ (e - 1) := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one h3
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdv
      have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : e - 1 < e)
      omega
  · intro φ1 hφ1 φ2 hφ2 hEq
    have hmul1 := (mem_mulEmb.mp hφ1).2
    have hmul2 := (mem_mulEmb.mp hφ2).2
    have hφpow : ∀ (φ : symSubgroup z → symSubgroup w), (∀ x y, φ (x * y) = φ x * φ y) →
        ∀ (k : Nat) (x : symSubgroup z), φ (x ^ k) = (φ x) ^ k := fun φ hm k x => by
      have h1 : φ 1 = 1 := by
        have h := hm 1 1; rw [mul_one] at h
        exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h.symm)
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ, pow_succ, hm, ih]
    funext x
    obtain ⟨r, rfl⟩ := genEquiv.surjective x
    change φ1 (g0s ^ r.val) = φ2 (g0s ^ r.val)
    rw [hφpow φ1 hmul1, hφpow φ2 hmul2, Subtype.ext hEq]
  · intro a ha
    rw [Finset.mem_sdiff] at ha
    obtain ⟨haW, hape⟩ := Finset.mem_filter.mp ha.1
    have hap1 : a ^ (p ^ (e - 1)) ≠ 1 := fun h => ha.2 (Finset.mem_filter.mpr ⟨haW, h⟩)
    have ha_ord : orderOf a = p ^ e := by
      have hdv : orderOf a ∣ p ^ e := orderOf_dvd_of_pow_eq_one hape
      obtain ⟨s, hse, hs⟩ := (Nat.dvd_prime_pow hp).mp hdv
      by_cases hlt : s < e
      · exfalso
        have hdv1 : orderOf a ∣ p ^ (e - 1) := by rw [hs]; exact Nat.pow_dvd_pow p (by omega)
        exact hap1 (orderOf_dvd_iff_pow_eq_one.mp hdv1)
      · have : s = e := by omega
        rwa [this] at hs
    let asub : symSubgroup w := ⟨a, haW⟩
    have hasub_pe : asub ^ (p ^ e) = 1 := Subtype.ext hape
    let φ : symSubgroup z → symSubgroup w := fun x => asub ^ (genEquiv.symm x).val
    have hpow_mod : ∀ (G : Type) [Group G] (u : G), u ^ (p ^ e) = 1 →
        ∀ m : Nat, u ^ m = u ^ (m % p ^ e) := fun G _ u hu m => by
      have hdm := Nat.div_add_mod m (p ^ e)
      conv_lhs => rw [← hdm]
      rw [pow_add, pow_mul, hu, one_pow, one_mul]
    have hφ_pow : ∀ m : Nat, φ (g0s ^ m) = asub ^ m := fun m => by
      have hm_lt : m % p ^ e < p ^ e := Nat.mod_lt m (pow_pos hp.pos e)
      have h1 : g0s ^ m = genEquiv ⟨m % p ^ e, hm_lt⟩ := hpow_mod _ g0s hg0s_pe m
      dsimp only [φ]
      rw [h1, Equiv.symm_apply_apply]
      exact (hpow_mod _ asub hasub_pe m).symm
    have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => by
      obtain ⟨r1, rfl⟩ := genEquiv.surjective x
      obtain ⟨r2, rfl⟩ := genEquiv.surjective y
      change φ (g0s ^ r1.val * g0s ^ r2.val) = φ (g0s ^ r1.val) * φ (g0s ^ r2.val)
      rw [← pow_add, hφ_pow, hφ_pow, hφ_pow, pow_add]
    have hinj : Function.Injective φ := fun x1 x2 hEq => by
      obtain ⟨r1, rfl⟩ := genEquiv.surjective x1
      obtain ⟨r2, rfl⟩ := genEquiv.surjective x2
      have h1 : asub ^ r1.val = asub ^ r2.val := by
        simpa [φ] using hEq
      have h1' : a ^ r1.val = a ^ r2.val := congrArg Subtype.val h1
      have hr : r1 = r2 := by
        apply Fin.ext
        by_cases hle : r1.val ≤ r2.val
        · have h2 : a ^ (r2.val - r1.val) = 1 := by
            apply mul_left_cancel (a := a ^ r1.val)
            rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, h1']
          have hdv0 : orderOf a ∣ r2.val - r1.val := orderOf_dvd_of_pow_eq_one h2
          rw [ha_ord] at hdv0
          have h0 : r2.val - r1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdv0 (by have := r2.isLt; omega)
          omega
        · have h2 : a ^ (r1.val - r2.val) = 1 := by
            apply mul_left_cancel (a := a ^ r2.val)
            rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, h1'.symm]
          have hdv0 : orderOf a ∣ r1.val - r2.val := orderOf_dvd_of_pow_eq_one h2
          rw [ha_ord] at hdv0
          have h0 : r1.val - r2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdv0 (by have := r1.isLt; omega)
          omega
      rw [hr]
    refine ⟨φ, mem_mulEmb.mpr ⟨hinj, hmul⟩, ?_⟩
    have h1 := hφ_pow 1
    rw [pow_one, pow_one] at h1
    exact congrArg Subtype.val h1

private lemma realize_prod_zmod {n a b : Nat} (ha : 2 ≤ a) (hb : 1 ≤ b) (hdvd : a * b ∣ n)
    (hn : 0 < n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative (ZMod a × ZMod b)) := by
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  let q := n / (a * b)
  have hqmul : q * (a * b) = n := Nat.div_mul_cancel hdvd
  have hqpos : 0 < q :=
    Nat.pos_of_ne_zero (fun hq0 => by rw [hq0, Nat.zero_mul] at hqmul; omega)
  let T := Fin q × (ZMod a × ZMod b)
  have hcardT : Fintype.card T = Fintype.card (Fin n) := by
    simp only [T, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hqmul
  let e : T ≃ Fin n := Fintype.equivOfCardEq hcardT
  let w1' : Equiv.Perm T :=
    { toFun := fun p => if p.1.val = 0 then (p.1, (p.2.1 + 1, p.2.2)) else p
      invFun := fun p => if p.1.val = 0 then (p.1, (p.2.1 - 1, p.2.2)) else p
      left_inv := fun ⟨r, x, y⟩ => by by_cases h : r.val = 0 <;> simp [h]
      right_inv := fun ⟨r, x, y⟩ => by by_cases h : r.val = 0 <;> simp [h] }
  let w2' : Equiv.Perm T :=
    { toFun := fun p =>
        if h : p.1.val + 1 < q then (⟨p.1.val + 1, h⟩, p.2)
        else (⟨0, hqpos⟩, (p.2.1, p.2.2 + 1))
      invFun := fun p =>
        if h : 0 < p.1.val then (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
        else (⟨q - 1, by omega⟩, (p.2.1, p.2.2 - 1))
      left_inv := fun ⟨r, x, y⟩ => by
        dsimp only
        by_cases h : r.val + 1 < q
        · simp only [h, ↓reduceDIte]
          have hpos : 0 < r.val + 1 := by omega
          simp only [hpos, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by simp)) rfl
        · simp only [h, ↓reduceDIte]
          have h0 : ¬ (0 < (⟨0, hqpos⟩ : Fin q).val) := by simp
          simp only [h0, ↓reduceDIte]
          have hr : r.val = q - 1 := by have := r.isLt; omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext rfl (by simp))
      right_inv := fun ⟨r, x, y⟩ => by
        dsimp only
        by_cases h : 0 < r.val
        · simp only [h, ↓reduceDIte]
          have hlt : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin q).val + 1 < q := by dsimp; have := r.isLt; omega
          simp only [hlt, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · simp only [h, ↓reduceDIte]
          have hge : ¬ ((⟨q - 1, by omega⟩ : Fin q).val + 1 < q) := by dsimp; omega
          simp only [hge, ↓reduceDIte]
          have hr : r.val = 0 := by omega
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext rfl (by simp)) }
  let w : Pair n := (e.symm.trans (w1'.trans e), e.symm.trans (w2'.trans e))
  have hpiece' : ∀ p1 p2 : T, Relation.ReflTransGen
      (fun u v => w1' u = v ∨ w1' v = u ∨ w2' u = v ∨ w2' v = u) p1 p2 := by
    let R : T → T → Prop := fun u v => w1' u = v ∨ w1' v = u ∨ w2' u = v ∨ w2' v = u
    let o0 : T := (⟨0, hqpos⟩, (0, 0))
    have hsym : ∀ u v : T, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := fun u v h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        have hs : R c b := by
          rcases hstep with h1 | h1 | h2 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inl h2))
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs) ih
    have hstep1 : ∀ (i : Nat) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x + (i : ZMod a), y)) := fun i x y => by
      induction i with
      | zero => simp; exact Relation.ReflTransGen.refl
      | succ i ih =>
        have hs : R (⟨0, hqpos⟩, (x + (i : ZMod a), y)) (⟨0, hqpos⟩, (x + (i : ZMod a) + 1, y)) :=
          Or.inl (by simp [w1'])
        have hadd : x + ((i + 1 : Nat) : ZMod a) = x + (i : ZMod a) + 1 := by push_cast; ring
        rw [hadd]; exact ih.tail hs
    have hstep2r : ∀ (s : Nat) (hs : s < q) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨s, hs⟩, (x, y)) := fun s hs x y => by
      induction s with
      | zero => exact Relation.ReflTransGen.refl
      | succ s ih =>
        have hst : R (⟨s, by omega⟩, (x, y)) (⟨s + 1, hs⟩, (x, y)) :=
          Or.inr (Or.inr (Or.inl (by dsimp [w2']; rw [dif_pos hs])))
        exact (ih (by omega)).tail hst
    have hstep2y1 : ∀ (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x, y + 1)) := fun x y => by
      have h1 := hstep2r (q - 1) (by omega) x y
      have h2 : R (⟨q - 1, by omega⟩, (x, y)) (⟨0, hqpos⟩, (x, y + 1)) :=
        Or.inr (Or.inr (Or.inl (by dsimp [w2']; rw [dif_neg (by omega)])))
      exact h1.tail h2
    have hstep2y : ∀ (j : Nat) (x : ZMod a) (y : ZMod b),
        Relation.ReflTransGen R (⟨0, hqpos⟩, (x, y)) (⟨0, hqpos⟩, (x, y + (j : ZMod b))) := fun j x y => by
      induction j with
      | zero => simp; exact Relation.ReflTransGen.refl
      | succ j ih =>
        have hadd : y + ((j + 1 : Nat) : ZMod b) = y + (j : ZMod b) + 1 := by push_cast; ring
        rw [hadd]; exact Relation.ReflTransGen.trans ih (hstep2y1 x (y + (j : ZMod b)))
    have hfrom0 : ∀ p : T, Relation.ReflTransGen R o0 p := fun ⟨r, x, y⟩ => by
      have h1 := hstep1 x.val 0 0
      rw [zero_add, ZMod.natCast_zmod_val] at h1
      have h2 := hstep2y y.val x 0
      rw [zero_add, ZMod.natCast_zmod_val] at h2
      have h3 := hstep2r r.val r.isLt x y
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h1 h2) h3
    intro p1 p2
    exact Relation.ReflTransGen.trans (hsym o0 p1 (hfrom0 p1)) (hfrom0 p2)
  have hpiece : isPiece w := by
    intro x y
    have h := hpiece' (e.symm x) (e.symm y)
    have hmap : ∀ u v : T, Relation.ReflTransGen
        (fun a b => w1' a = b ∨ w1' b = a ∨ w2' a = b ∨ w2' b = a) u v →
        Relation.ReflTransGen
        (fun a b => w.1 a = b ∨ w.1 b = a ∨ w.2 a = b ∨ w.2 b = a) (e u) (e v) := by
      intro u v hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        rcases hstep with h1 | h1 | h2 | h2
        · exact Or.inl (by simp [w, h1])
        · exact Or.inr (Or.inl (by simp [w, h1]))
        · exact Or.inr (Or.inr (Or.inl (by simp [w, h2])))
        · exact Or.inr (Or.inr (Or.inr (by simp [w, h2])))
    simpa using hmap (e.symm x) (e.symm y) h
  let α : (ZMod a × ZMod b) → Equiv.Perm T := fun c =>
    { toFun := fun p => (p.1, p.2 + c)
      invFun := fun p => (p.1, p.2 - c)
      left_inv := fun ⟨r, z⟩ => by simp
      right_inv := fun ⟨r, z⟩ => by simp }
  let β : Multiplicative (ZMod a × ZMod b) → Equiv.Perm (Fin n) := fun c =>
    e.symm.trans ((α (Multiplicative.toAdd c)).trans e)
  have hβ_mem : ∀ c : Multiplicative (ZMod a × ZMod b), β c ∈ symSet w := by
    intro c
    simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    set p := e.symm x
    have hx : x = e p := (e.apply_symm_apply x).symm
    rw [hx]
    constructor
    · simp only [β, w, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1; dsimp only [α, w1']
      by_cases h0 : p.1.val = 0 <;> simp [h0, Prod.add_def, add_right_comm]
    · simp only [β, w, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1; dsimp only [α, w2']
      by_cases hlt : p.1.val + 1 < q <;> simp [hlt, Prod.add_def, add_right_comm]
  have hβ_mul : ∀ c1 c2, β (c1 * c2) = β c1 * β c2 := fun c1 c2 => by
    refine Equiv.ext (fun x => ?_)
    simp only [β, α, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk, toAdd_mul]
    congr 1; exact Prod.ext rfl (by abel)
  have hβ_inj : Function.Injective β := fun c1 c2 hEq => by
    have h1 := Equiv.congr_fun hEq (e (⟨0, hqpos⟩, (0, 0)))
    simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply] at h1
    have h2 := congrArg Prod.snd (e.injective h1)
    simp only [α, Equiv.coe_fn_mk] at h2
    change 0 + Multiplicative.toAdd c1 = 0 + Multiplicative.toAdd c2 at h2
    rw [zero_add, zero_add] at h2
    exact Multiplicative.toAdd.injective h2
  have hβ_surj : ∀ g ∈ symSet w, ∃ c : Multiplicative (ZMod a × ZMod b), β c = g := by
    intro g hg
    let g' : Equiv.Perm T := e.trans (g.trans e.symm)
    have hg'_w1 : ∀ p : T, g' (w1' p) = w1' (g' p) := fun p => by
      have hc := ((Finset.mem_filter.mp hg).2 (e p)).1
      apply e.injective
      simpa [g', w] using hc
    have hone_ne : (1 : ZMod a) ≠ 0 := by
      haveI : Fact (1 < a) := ⟨by omega⟩
      exact one_ne_zero
    have hw1_ne : w1' (⟨0, hqpos⟩, (0, 0)) ≠ (⟨0, hqpos⟩, (0, 0)) := by
      intro heq
      have h1 := congrArg (fun p : T => p.2.1) heq
      simp only [w1', Equiv.coe_fn_mk, ↓reduceIte, zero_add] at h1
      exact hone_ne h1
    have hg0_ne : w1' (g' (⟨0, hqpos⟩, (0, 0))) ≠ g' (⟨0, hqpos⟩, (0, 0)) := by
      rw [← hg'_w1]
      exact fun h => hw1_ne (g'.injective h)
    have hg0_fst : (g' (⟨0, hqpos⟩, (0, 0))).1.val = 0 := by
      by_contra hne0
      apply hg0_ne
      simp [w1', hne0]
    let c0 : ZMod a × ZMod b := (g' (⟨0, hqpos⟩, (0, 0))).2
    let c : Multiplicative (ZMod a × ZMod b) := Multiplicative.ofAdd c0
    refine ⟨c, ?_⟩
    have hfix : ((β c)⁻¹ * g) (e (⟨0, hqpos⟩, (0, 0))) = e (⟨0, hqpos⟩, (0, 0)) := by
      rw [Equiv.Perm.mul_apply]
      apply (β c).injective
      rw [perm_apply_inv]
      have h1 : g (e (⟨0, hqpos⟩, (0, 0))) = e (g' (⟨0, hqpos⟩, (0, 0))) := by simp [g']
      rw [h1]
      simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1
      apply Prod.ext
      · exact Fin.ext hg0_fst
      · simp [α, c, c0]
    have hmem : (β c)⁻¹ * g ∈ symSet w := mul_mem_symSet (inv_mem_symSet (hβ_mem c)) hg
    have h1 : (β c)⁻¹ * g = 1 := sym_free_of_piece hpiece hmem hfix
    have h2 := congrArg (β c * ·) h1
    simpa [← mul_assoc] using h2.symm
  let toSub : Multiplicative (ZMod a × ZMod b) →* symSubgroup w :=
    { toFun := fun c => ⟨β c, hβ_mem c⟩
      map_one' := Subtype.ext (by
        have h := hβ_mul 1 1; rw [mul_one] at h
        exact mul_left_cancel (a := β 1) (by change β 1 * β 1 = β 1 * 1; rw [mul_one]; exact h.symm))
      map_mul' := fun c1 c2 => Subtype.ext (hβ_mul c1 c2) }
  have hbij : Function.Bijective toSub :=
    ⟨fun c1 c2 h => hβ_inj (congrArg Subtype.val h),
     fun g => let ⟨c, hc⟩ := hβ_surj g.1 g.2; ⟨c, Subtype.ext hc⟩⟩
  let iso : symSubgroup w ≃* Multiplicative (ZMod a × ZMod b) := (MulEquiv.ofBijective toSub hbij).symm
  have habel : abelSet (symSet w) := fun g1 hg1 g2 hg2 => by
    obtain ⟨c1, rfl⟩ := hβ_surj g1 hg1
    obtain ⟨c2, rfl⟩ := hβ_surj g2 hg2
    rw [← hβ_mul, ← hβ_mul, mul_comm]
  exact ⟨w, hpiece, habel, ⟨iso⟩⟩

private lemma realize_prime_pow_probe {n p e : Nat} (hpN : p ∈ n.primeFactors) (he : 0 < e)
    (hdvd : p ^ e ∣ n) (hn : 0 < n) :
    ∃ z : Pair n, isProbe z ∧ (symSet z).card = p ^ e ∧
      (∃ g ∈ symSet z, orderOf g = p ^ e) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  obtain ⟨z, hzP, _, ⟨iso⟩⟩ := realize_prod_zmod (n := n) (a := p ^ e) (b := 1) hpe2 (le_refl 1) (by simpa using hdvd) hn
  haveI : NeZero (p ^ e) := ⟨by omega⟩
  have hcard : (symSet z).card = p ^ e := by
    rw [← card_symSubgroup z, Fintype.card_congr iso.toEquiv,
        (Fintype.card_of_bijective Multiplicative.ofAdd.bijective).symm, Fintype.card_prod, ZMod.card, ZMod.card, mul_one]
  let gsub : symSubgroup z := iso.symm (Multiplicative.ofAdd ((1 : ZMod (p ^ e)), (0 : ZMod 1)))
  have hpow_iff : ∀ k : Nat, gsub.1 ^ k = 1 ↔ p ^ e ∣ k := fun k => by
    have h1 : gsub.1 ^ k = 1 ↔ gsub ^ k = 1 :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [h1]
    have h2 : gsub ^ k = 1 ↔ (Multiplicative.ofAdd ((1 : ZMod (p ^ e)), (0 : ZMod 1))) ^ k = 1 := by
      constructor
      · intro h; have := congrArg iso h; simpa [gsub] using this
      · intro h; dsimp only [gsub]; rw [← map_pow, h, map_one]
    rw [h2]
    have h3 : (Multiplicative.ofAdd ((1 : ZMod (p ^ e)), (0 : ZMod 1))) ^ k = 1 ↔
        k • ((1 : ZMod (p ^ e)), (0 : ZMod 1)) = 0 := by
      constructor
      · intro h; have := congrArg Multiplicative.toAdd h; simpa using this
      · intro h; apply Multiplicative.toAdd.injective; simpa using h
    rw [h3, Prod.smul_mk, Prod.mk_eq_zero]
    simp only [smul_zero, and_true, nsmul_one, ZMod.natCast_eq_zero_iff]
  have hord : orderOf gsub.1 = p ^ e := by
    rw [orderOf_eq_iff (pow_pos hp.pos e)]
    refine ⟨(hpow_iff (p ^ e)).mpr (dvd_refl _), fun m hmlt hmpos hm1 => ?_⟩
    have hdv := (hpow_iff m).mp hm1
    have hle := Nat.le_of_dvd hmpos hdv
    omega
  refine ⟨z, ⟨hzP, ⟨gsub.1, gsub.2, by rw [hord, hcard]⟩, Or.inr ⟨p, hpN, e, he, hcard⟩⟩, hcard, gsub.1, gsub.2, hord⟩


private lemma commuting_action_model {n : Nat} (w : Pair n) (hw : isPiece w)
    (G : Type*) [CommGroup G] (rho : G →* Equiv.Perm (Fin n)) (o : Fin n)
    (comm : ∀ a, rho a ∈ symSet w)
    (free : ∀ a, rho a o = o → a = 1)
    (cover : ∀ h ∈ symSet w, ∃ a, rho a o = h o) :
    abelSet (symSet w) ∧ Nonempty (symSubgroup w ≃* G) := by
  classical
  have inj : Function.Injective rho := by
    intro a b eq
    have hf : rho (b⁻¹ * a) o = o := by
      rw [map_mul, map_inv, eq, inv_mul_cancel, Equiv.Perm.one_apply]
    exact (inv_mul_eq_one.mp (free _ hf)).symm
  let lift : G →* symSubgroup w :=
    { toFun := fun a => ⟨rho a, comm a⟩
      map_one' := Subtype.ext rho.map_one
      map_mul' := fun a b => Subtype.ext (rho.map_mul a b) }
  have surj : Function.Surjective lift := by
    intro h
    obtain ⟨a, ha⟩ := cover h.val h.property
    have hf : ((rho a)⁻¹ * h.val) o = o := by
      rw [Equiv.Perm.mul_apply, ← ha, perm_inv_apply]
    have hm : (rho a)⁻¹ * h.val ∈ symSet w :=
      mul_mem_symSet (inv_mem_symSet (comm a)) h.property
    have he : rho a = h.val := inv_mul_eq_one.mp (sym_free_of_piece hw hm hf)
    exact ⟨a, Subtype.ext he⟩
  have bij : Function.Bijective lift :=
    ⟨fun a b eq => inj (congrArg Subtype.val eq),surj⟩
  let iso : symSubgroup w ≃* G := (MulEquiv.ofBijective lift bij).symm
  refine ⟨?_,⟨iso⟩⟩
  intro a ha b hb
  have eq : (⟨a,ha⟩ : symSubgroup w) * ⟨b,hb⟩ = ⟨b,hb⟩ * ⟨a,ha⟩ := by
    apply iso.injective
    simp only [map_mul, mul_comm]
  exact congrArg Subtype.val eq

end
end PEqualNP.Outside.L_lib_2598_aux


namespace PEqualNP.Outside.L_lib_2598_aux.Realization

lemma finite_cycle (I : Type*) [Fintype I] [Nonempty I] :
    ∃ sigma : Equiv.Perm I, ∀ x y : I, ∃ k : Nat, sigma^[k] x = y := by
  classical
  letI : NeZero (Fintype.card I) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)⟩
  let e := Fintype.equivFin I
  let sigma : Equiv.Perm I := e.trans ((finRotate _).trans e.symm)
  have step (x : I) : e (sigma x) = finRotate _ (e x) := by simp [sigma]
  have iter (k : Nat) (x : I) : e (sigma^[k] x) = (finRotate _)^[k] (e x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', step, Function.iterate_succ_apply', ih]
  refine ⟨sigma, ?_⟩
  intro x y
  let d : Fin (Fintype.card I) := e y - e x
  refine ⟨d.val, e.injective ?_⟩
  rw [iter, ← finCycle_eq_finRotate_iterate]
  simp [d, finCycle_apply, add_comm]

abbrev Axis (r padding : Nat) := Option (Fin r × Bool) ⊕ Fin padding

def marker {r padding : Nat} : Axis r padding := Sum.inl none

def twisted {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) : Equiv.Perm (Axis r padding × A) where
  toFun
    | (.inl none,a) => (.inl none,a+g 0)
    | (.inl (some (j,false)),a) => (.inl (some (j,true)),a+g j.succ)
    | (.inl (some (j,true)),a) => (.inl (some (j,false)),a-g j.succ)
    | (.inr j,a) => (.inr j,a)
  invFun
    | (.inl none,a) => (.inl none,a-g 0)
    | (.inl (some (j,false)),a) => (.inl (some (j,true)),a+g j.succ)
    | (.inl (some (j,true)),a) => (.inl (some (j,false)),a-g j.succ)
    | (.inr j,a) => (.inr j,a)
  left_inv := by
    rintro ⟨i,a⟩
    cases i with
    | inr j => rfl
    | inl o =>
      cases o with
      | none => simp
      | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp
  right_inv := by
    rintro ⟨i,a⟩
    cases i with
    | inr j => rfl
    | inl o =>
      cases o with
      | none => simp
      | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp

lemma twisted_translate {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (i : Axis r padding) (a c : A) :
    twisted g (i,a+c) = ((twisted g (i,a)).1,(twisted g (i,a)).2+c) := by
  cases i with
  | inr j => rfl
  | inl o =>
    cases o with
    | none => simp [twisted, add_assoc, add_comm, add_left_comm]
    | some jb =>
      rcases jb with ⟨j,b⟩
      cases b <;> simp [twisted, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

lemma twisted_square_fixed {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (hg : g 0 + g 0 ≠ 0) (i : Axis r padding) (a : A) :
    twisted g (twisted g (i,a)) = (i,a) ↔ i ≠ marker := by
  cases i with
  | inr j => simp [twisted, marker]
  | inl o =>
    cases o with
    | none => simp [twisted, marker, add_assoc, hg]
    | some jb => rcases jb with ⟨j,b⟩; cases b <;> simp [twisted, marker]

def shifted {I A : Type*} (sigma : Equiv.Perm I) : Equiv.Perm (I × A) :=
  Equiv.prodCongr sigma (Equiv.refl A)

lemma twisted_connected {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (sigma : Equiv.Perm (Axis r padding))
    (cyclic : ∀ x y, ∃ k : Nat, sigma^[k] x = y)
    (spans : ∀ a : A, ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a) :
    ∀ x y : Axis r padding × A, Relation.ReflTransGen
      (fun v z => twisted g v = z ∨ twisted g z = v ∨
        shifted sigma v = z ∨ shifted sigma z = v) x y := by
  let R := fun v z : Axis r padding × A =>
    twisted g v = z ∨ twisted g z = v ∨ shifted sigma v = z ∨ shifted sigma z = v
  have travel (i j : Axis r padding) (a : A) : Relation.ReflTransGen R (i,a) (j,a) := by
    obtain ⟨k,hk⟩ := cyclic i j
    have walk (k : Nat) : Relation.ReflTransGen R (i,a) (sigma^[k] i,a) := by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (Or.inr (Or.inr (Or.inl rfl)))
    simpa only [hk] using walk k
  have gen (j : Fin (r+1)) (a : A) :
      Relation.ReflTransGen R (marker,a) (marker,a+g j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · have step : Relation.ReflTransGen R (.inl (some (j,false)),a)
          (.inl (some (j,true)),a+g j.succ) :=
        Relation.ReflTransGen.single (Or.inl rfl)
      exact (travel marker (.inl (some (j,false))) a).trans
        (step.trans (travel (.inl (some (j,true))) marker (a+g j.succ)))
  have mult (j : Fin (r+1)) (k : Nat) (a : A) :
      Relation.ReflTransGen R (marker,a) (marker,a+k • g j) := by
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl (a := (marker,a)))
    | succ k ih =>
      simpa only [succ_nsmul, add_assoc] using ih.trans (gen j (a+k • g j))
  have sumPath (c : Fin (r+1) → Nat) (S : Finset (Fin (r+1))) :
      ∀ a : A, Relation.ReflTransGen R (marker,a) (marker,a+∑ j ∈ S,c j • g j) := by
    induction S using Finset.induction_on with
    | empty => intro a; simpa using (Relation.ReflTransGen.refl (a := (marker,a)))
    | @insert j S hj ih =>
      intro a
      rw [Finset.sum_insert hj]
      simpa only [add_assoc] using (mult j (c j) a).trans (ih (a+c j • g j))
  have groupTravel (a b : A) : Relation.ReflTransGen R (marker,a) (marker,b) := by
    obtain ⟨c,hc⟩ := spans (b-a)
    have h := sumPath c Finset.univ a
    have hab : a+(b-a)=b := by abel
    simpa only [hc, hab] using h
  rintro ⟨i,a⟩ ⟨j,b⟩
  exact (travel i marker a).trans ((groupTravel a b).trans (travel marker j b))

lemma marker_preserved {A : Type*} [AddCommGroup A] {r padding : Nat}
    (g : Fin (r+1) → A) (hg : g 0 + g 0 ≠ 0)
    (h : Equiv.Perm (Axis r padding × A))
    (comm : ∀ x, h (twisted g x) = twisted g (h x)) (a : A) :
    (h (marker,a)).1 = marker := by
  by_contra ne
  have fix := (twisted_square_fixed g hg (h (marker,a)).1 (h (marker,a)).2).mpr ne
  change twisted g (twisted g (h (marker,a))) = h (marker,a) at fix
  rw [← comm, ← comm] at fix
  have bad := (twisted_square_fixed g hg marker a).mp (h.injective fix)
  exact bad rfl

end PEqualNP.Outside.L_lib_2598_aux.Realization

namespace PEqualNP.Outside.L_lib_2598_aux
open Realization
noncomputable section

private lemma realize_generators {n r padding : Nat} (A : Type) [Fintype A] [AddCommGroup A]
    (g : Fin (r+1) → A) (marker_nonzero : g 0 + g 0 ≠ 0)
    (spans : ∀ a : A, ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a)
    (size : Fintype.card (Axis r padding × A) = n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative A) := by
  classical
  let T := Axis r padding × A
  let e : T ≃ Fin n := Fintype.equivOfCardEq (size.trans (Fintype.card_fin n).symm)
  obtain ⟨sigma,cycle⟩ := finite_cycle (Axis r padding)
  let w : Pair n := (e.symm.trans ((twisted g).trans e),
    e.symm.trans ((shifted sigma).trans e))
  have hp : isPiece w := by
    intro x y
    have conn := twisted_connected g sigma cycle spans (e.symm x) (e.symm y)
    have liftPath : ∀ u v : T, Relation.ReflTransGen
        (fun a b => twisted g a = b ∨ twisted g b = a ∨
          shifted sigma a = b ∨ shifted sigma b = a) u v →
        Relation.ReflTransGen
          (fun a b => w.1 a = b ∨ w.1 b = a ∨ w.2 a = b ∨ w.2 b = a) (e u) (e v) := by
      intro u v path
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ step ih =>
        apply ih.tail
        rcases step with h | h | h | h
        · exact Or.inl (by simp [w,h])
        · exact Or.inr (Or.inl (by simp [w,h]))
        · exact Or.inr (Or.inr (Or.inl (by simp [w,h])))
        · exact Or.inr (Or.inr (Or.inr (by simp [w,h])))
    simpa using liftPath _ _ conn
  let trans (a : A) : Equiv.Perm T :=
    { toFun := fun p => (p.1,p.2+a)
      invFun := fun p => (p.1,p.2-a)
      left_inv := fun ⟨i,b⟩ => by simp
      right_inv := fun ⟨i,b⟩ => by simp }
  let beta : Multiplicative A → Equiv.Perm (Fin n) := fun a =>
    e.symm.trans ((trans (Multiplicative.toAdd a)).trans e)
  have mul (a b : Multiplicative A) : beta (a*b) = beta a * beta b := by
    apply Equiv.ext
    intro x
    simp only [beta,trans,Equiv.Perm.mul_apply,Equiv.trans_apply,
      Equiv.symm_apply_apply,Equiv.coe_fn_mk,toAdd_mul]
    apply congrArg e
    exact Prod.ext rfl (by abel)
  let rho : Multiplicative A →* Equiv.Perm (Fin n) := MonoidHom.mk' beta mul
  let o : Fin n := e (marker,0)
  have comm (a : Multiplicative A) : rho a ∈ symSet w := by
    simp only [symSet,Finset.mem_filter,Finset.mem_univ,true_and]
    intro x
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    rw [hx]
    constructor
    · change beta a (w.1 (e (e.symm x))) = w.1 (beta a (e (e.symm x)))
      simp only [beta,w,Equiv.trans_apply,Equiv.symm_apply_apply]
      apply congrArg e
      exact (twisted_translate g (e.symm x).1 (e.symm x).2 (Multiplicative.toAdd a)).symm
    · change beta a (w.2 (e (e.symm x))) = w.2 (beta a (e (e.symm x)))
      simp only [beta,w,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
  have free (a : Multiplicative A) (fix : rho a o = o) : a=1 := by
    change beta a (e (marker,0)) = e (marker,0) at fix
    have eq := congrArg Prod.snd (e.injective (by
      simpa only [beta,Equiv.trans_apply,Equiv.symm_apply_apply] using fix))
    apply Multiplicative.toAdd.injective
    simpa [trans] using eq
  have cover (h : Equiv.Perm (Fin n)) (hh : h ∈ symSet w) : ∃ a, rho a o = h o := by
    let h' : Equiv.Perm T := e.trans (h.trans e.symm)
    have comm' (p : T) : h' (twisted g p) = twisted g (h' p) := by
      apply e.injective
      have h := ((Finset.mem_filter.mp hh).2 (e p)).1
      simpa [h',w] using h
    have first := marker_preserved g marker_nonzero h' comm' (0 : A)
    let a : Multiplicative A := Multiplicative.ofAdd (h' (marker,0)).2
    refine ⟨a, ?_⟩
    change beta a (e (marker,0)) = h (e (marker,0))
    have he : h (e (marker,0)) = e (h' (marker,0)) := by simp [h']
    rw [he]
    simp only [beta,Equiv.trans_apply,Equiv.symm_apply_apply]
    apply congrArg e
    apply Prod.ext
    · exact first.symm
    · simp [trans,a]
  obtain ⟨abelian,iso⟩ := commuting_action_model w hp (Multiplicative A) rho o comm free cover
  exact ⟨w,hp,abelian,iso⟩

end
end PEqualNP.Outside.L_lib_2598_aux


namespace PEqualNP.Outside.L_lib_2598_aux.Cyclic

lemma torsion_card (N k : Nat) [NeZero N] :
    (Finset.univ.filter (fun x : ZMod N => k • x = 0)).card = Nat.gcd N k := by
  classical
  rw [← Nat.card_eq_finsetCard]
  calc
    Nat.card {x : ZMod N // x ∈ Finset.univ.filter (fun x : ZMod N => k • x = 0)} =
        Nat.card (nsmulAddMonoidHom k : ZMod N →+ ZMod N).ker := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun x => by simp)
    _ = (Nat.card (ZMod N)).gcd k := IsAddCyclic.card_nsmulAddMonoidHom_ker _ _
    _ = N.gcd k := by rw [Nat.card_eq_fintype_card, ZMod.card]

lemma torsion_pi_card {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] (k : Nat) :
    (Finset.univ.filter (fun x : (i : I) → ZMod (N i) => k • x = 0)).card =
      ∏ i, Nat.gcd (N i) k := by
  classical
  have eq : Finset.univ.filter (fun x : (i : I) → ZMod (N i) => k • x = 0) =
      Fintype.piFinset (fun i => Finset.univ.filter (fun x : ZMod (N i) => k • x = 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [eq, Fintype.card_piFinset]
  exact Finset.prod_congr rfl (fun i _ => torsion_card (N i) k)

lemma exponent_budget (a : Nat) :
    2 * (Nat.sqrt ((a+2)/4))^2 ≤ a := by
  let s := Nat.sqrt ((a+2)/4)
  have hs : s*s ≤ (a+2)/4 := Nat.sqrt_le _
  have hd := Nat.div_mul_le_self (a+2) 4
  change 2 * s^2 ≤ a
  by_cases hz : s=0
  · simp [hz]
  have hp : 1 ≤ s := by omega
  nlinarith

lemma spare_copies (s : Nat) (hs : 2 ≤ s) :
    4*s-1 ≤ 2^(2*s*s-2) := by
  have grow : ∀ t : Nat, 4*(t+1) ≤ 2^(2*(t+1)) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      have he : 2*(t+1+1) = 2*(t+1)+2 := by omega
      rw [he, pow_add]
      norm_num
      nlinarith
  have hbase : 4*s ≤ 2^(2*s) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ s by omega)] using grow (s-1)
  have hexp : 2*s ≤ 2*s*s-2 := by
    have hm : 2 ≤ 2*s*s := by nlinarith
    have hsub := Nat.sub_add_cancel hm
    nlinarith
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  omega

end PEqualNP.Outside.L_lib_2598_aux.Cyclic


namespace PEqualNP.Outside.L_lib_2598_aux.Cyclic

def basis {I : Type*} [DecidableEq I] (N : I → Nat) [∀ i, NeZero (N i)]
    (j : I) : (i : I) → ZMod (N i) := Pi.single j 1

lemma basis_spans {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] (a : (i : I) → ZMod (N i)) :
    ∃ c : I → Nat, ∑ j, c j • basis N j = a := by
  classical
  refine ⟨fun j => (a j).val, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp [basis, nsmul_eq_mul]
  · intro j _ ne
    simp [basis, Pi.single_apply, ne, Ne.symm ne]
  · simp

lemma basis_marker {I : Type*} [DecidableEq I] (N : I → Nat)
    [∀ i, NeZero (N i)] (j : I) (large : 3 ≤ N j) :
    basis N j + basis N j ≠ 0 := by
  intro eq
  have evalEq := congrFun eq j
  have evalEq1 : (1 : ZMod (N j)) + 1 = 0 := by simpa [basis] using evalEq
  have cast : (2 : ZMod (N j)) = 0 := by
    convert evalEq1 using 1 <;> norm_num
  have dvd : N j ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (N j)).mp cast
  have le := Nat.le_of_dvd (by decide : 0 < 2) dvd
  omega

end PEqualNP.Outside.L_lib_2598_aux.Cyclic

namespace PEqualNP.Outside.L_lib_2598_aux
open Realization
noncomputable section

private lemma realize_coordinates {n r : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)]
    (rank : Fintype.card I = r+1) (marker : I) (large : 3 ≤ N marker)
    (divides : (∏ i, N i) ∣ n) (room : 2*r+1 ≤ n / (∏ i, N i)) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) := by
  classical
  let A := (i : I) → ZMod (N i)
  let e0 : Fin (r+1) ≃ I := Fintype.equivOfCardEq (by simpa using rank.symm)
  let e : Fin (r+1) ≃ I := e0.trans (Equiv.swap (e0 0) marker)
  have ez : e 0 = marker := by simp [e]
  let g : Fin (r+1) → A := fun j => Cyclic.basis N (e j)
  have hmarker : g 0 + g 0 ≠ 0 := by
    simpa [g,ez] using Cyclic.basis_marker N marker large
  have spans (a : A) : ∃ c : Fin (r+1) → Nat, ∑ j, c j • g j = a := by
    obtain ⟨c,hc⟩ := Cyclic.basis_spans N a
    refine ⟨fun j => c (e j), ?_⟩
    exact (Equiv.sum_comp e (fun j => c j • Cyclic.basis N j)).trans hc
  let padding := n / (∏ i, N i) - (2*r+1)
  have size : Fintype.card (Axis r padding × A) = n := by
    have hc : Fintype.card A = ∏ i, N i := by simp [A, Fintype.card_pi]
    have ha : Fintype.card (Axis r padding) = n / (∏ i, N i) := by
      simp only [Axis, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      dsimp only [padding]
      omega
    rw [Fintype.card_prod, ha, hc]
    exact Nat.div_mul_cancel divides
  exact realize_generators A g hmarker spans size

private lemma torsionCard_of_coordinates {n : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Nat) [∀ i, NeZero (N i)] {w : Pair n}
    (iso : symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) (p e : Nat) :
    torsionCard (symSet w) p e = ∏ i, Nat.gcd (N i) (p^e) := by
  classical
  rw [← Cyclic.torsion_pi_card N (p^e)]
  unfold torsionCard
  refine Finset.card_bij (fun g hg => Multiplicative.toAdd (iso ⟨g, (Finset.mem_filter.mp hg).1⟩)) ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
    have hsub : (⟨g,hgW⟩ : symSubgroup w) ^ (p^e) = 1 := Subtype.ext hgpow
    have him : (iso ⟨g,hgW⟩) ^ (p^e) = 1 := by rw [← map_pow,hsub,map_one]
    have hadd := congrArg Multiplicative.toAdd him
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,toAdd_pow,toAdd_one] using hadd
  · intro g1 hg1 g2 hg2 hEq
    exact congrArg Subtype.val (iso.injective (Multiplicative.toAdd.injective hEq))
  · intro a ha
    have ha' : (p^e) • a = 0 := (Finset.mem_filter.mp ha).2
    let gsub : symSubgroup w := iso.symm (Multiplicative.ofAdd a)
    refine ⟨gsub.1, Finset.mem_filter.mpr ⟨gsub.2, ?_⟩, ?_⟩
    · have h1 : (Multiplicative.ofAdd a) ^ (p^e) = 1 := by
        apply Multiplicative.toAdd.injective
        simpa only [toAdd_pow,toAdd_ofAdd,toAdd_one] using ha'
      have h2 : gsub ^ (p^e) = 1 := by
        dsimp only [gsub]; rw [← map_pow,h1,map_one]
      exact congrArg Subtype.val h2
    · change Multiplicative.toAdd (iso gsub) = a
      simp [gsub]

private lemma card_of_coordinates {n : Nat} {I : Type} [Fintype I]
    (N : I → Nat) [∀ i, NeZero (N i)] {w : Pair n}
    (iso : symSubgroup w ≃* Multiplicative ((i : I) → ZMod (N i))) :
    (symSet w).card = ∏ i, N i := by
  classical
  rw [← card_symSubgroup, Fintype.card_congr iso.toEquiv,
      (Fintype.card_of_bijective Multiplicative.ofAdd.bijective).symm]
  simp [Fintype.card_pi]

end
end PEqualNP.Outside.L_lib_2598_aux

namespace PEqualNP.Outside.L_lib_2598_aux
noncomputable section

private def twoCoordinateEquiv (N : Fin 1 × Bool → Nat) [∀ i, NeZero (N i)] :
    ((i : Fin 1 × Bool) → ZMod (N i)) ≃+ ZMod (N (0,true)) × ZMod (N (0,false)) where
  toFun a := (a (0,true),a (0,false))
  invFun a i := by
    rcases i with ⟨j,b⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    cases b
    · exact a.2
    · exact a.1
  left_inv a := by
    funext i
    rcases i with ⟨j,b⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    cases b <;> rfl
  right_inv a := by cases a; rfl
  map_add' a b := rfl

private lemma realize_two_coordinates {n : Nat} (N : Fin 1 × Bool → Nat) [∀ i, NeZero (N i)]
    (large : 2 ≤ N (0,true)) (divides : (∏ i, N i) ∣ n) (hn : 0 < n) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : Fin 1 × Bool) → ZMod (N i))) := by
  have hd : N (0,true)*N (0,false) ∣ n := by
    simpa only [Fintype.prod_prod_type,Fin.prod_univ_one,Fintype.prod_bool] using divides
  obtain ⟨w,hp,ha,⟨iso⟩⟩ := realize_prod_zmod large (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hd hn
  exact ⟨w,hp,ha,⟨iso.trans (AddEquiv.toMultiplicative (twoCoordinateEquiv N).symm)⟩⟩

end
end PEqualNP.Outside.L_lib_2598_aux


namespace PEqualNP.Outside.L_lib_2598_aux.Profiles

lemma gcd_prime_power {m p : Nat} (hm : m ≠ 0) (hp : p.Prime) (e : Nat) :
    Nat.gcd m (p^e) = p ^ min (m.factorization p) e := by
  apply Nat.eq_of_factorization_eq
    (by intro hz; exact hm (Nat.gcd_eq_zero_iff.mp hz).1)
    (pow_ne_zero _ hp.ne_zero)
  intro q
  rw [Nat.factorization_gcd hm (pow_ne_zero _ hp.ne_zero),
    hp.factorization_pow, hp.factorization_pow, Finsupp.inf_apply]
  by_cases eq : q=p
  · subst q; simp
  · simp [Finsupp.single_apply,eq,Ne.symm eq]

lemma prime_product_factorization (P : Finset Nat)
    (primes : ∀ p ∈ P, p.Prime) (exponent : Nat → Nat) (q : Nat) :
    (∏ p ∈ P, p ^ exponent p).factorization q = if q ∈ P then exponent q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (primes p hp).ne_zero)]
  calc
    ∑ p ∈ P, (p ^ exponent p).factorization q =
        ∑ p ∈ P, if p=q then exponent p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(primes p hp).factorization_pow]
      simp [Finsupp.single_apply]
    _ = if q ∈ P then exponent q else 0 := by simp

end PEqualNP.Outside.L_lib_2598_aux.Profiles


namespace PEqualNP.Outside.L_lib_2598_aux.Profiles

 def oddProfile (s j : Nat) : Nat := if j < s then 2*j+1 else 0

 def pairProfile (s j : Nat) (_b : Bool) : Nat := oddProfile s j

 def changedProfile (s k j : Nat) (b : Bool) : Nat :=
   if j = k then 2*k + if b then 2 else 0 else oddProfile s j

 lemma sum_odds (s : Nat) : (∑ j ∈ Finset.range s, (2*j+1)) = s*s := by
   induction s with
   | zero => simp
   | succ s ih => rw [Finset.sum_range_succ, ih]; ring

 lemma sum_oddProfile (S s : Nat) (h : s ≤ S) :
     (∑ j ∈ Finset.range S, oddProfile s j) = s*s := by
   calc
     _ = ∑ j ∈ Finset.range s, oddProfile s j := by
       symm
       apply Finset.sum_subset (Finset.range_mono h)
       intro j _ hj
       simp only [Finset.mem_range, not_lt] at hj
       simp [oddProfile, Nat.not_lt.mpr hj]
     _ = s*s := by
       rw [← sum_odds s]
       apply Finset.sum_congr rfl
       intro j hj
       simp [oddProfile, Finset.mem_range.mp hj]

 lemma profile_sum {S s : Nat} (h : s ≤ S) :
     (∑ i : Fin S × Bool, pairProfile s i.1.val i.2) = 2*s*s := by
   rw [Fintype.sum_prod_type]
   simp only [pairProfile, Fintype.sum_bool, ← two_mul]
   rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, sum_oddProfile S s h]
   ring

 lemma pair_min_changed {s k : Nat} (hk : k < s) (e : Nat) :
     (∑ b : Bool, min (changedProfile s k k b) e) +
       (if e = 2*k+1 then 1 else 0) =
       ∑ b : Bool, min (pairProfile s k b) e := by
   simp only [Fintype.sum_bool, changedProfile, pairProfile, oddProfile, hk, ite_self,
     Bool.false_eq_true, ite_false, ite_true, add_zero]
   split_ifs <;> omega

 lemma min_sum_changed {S s k : Nat} (hs : s ≤ S) (hk : k < s) (e : Nat) :
     (∑ i : Fin S × Bool, min (changedProfile s k i.1.val i.2) e) +
       (if e = 2*k+1 then 1 else 0) =
       ∑ i : Fin S × Bool, min (pairProfile s i.1.val i.2) e := by
   classical
   let j : Fin S := ⟨k, lt_of_lt_of_le hk hs⟩
   rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
   rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
       ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
   have rest : (∑ i ∈ Finset.univ.erase j, ∑ b : Bool, min (changedProfile s k i.val b) e) =
       ∑ i ∈ Finset.univ.erase j, ∑ b : Bool, min (pairProfile s i.val b) e := by
     apply Finset.sum_congr rfl
     intro i hi
     have ne : i.val ≠ k := by
       intro eq
       exact (Finset.mem_erase.mp hi).1 (Fin.ext eq)
     simp [changedProfile, pairProfile, ne]
   rw [rest, add_assoc, pair_min_changed hk]

 lemma changed_sum {S s k : Nat} (hs : s ≤ S) (hk : k < s) :
     (∑ i : Fin S × Bool, changedProfile s k i.1.val i.2) = 2*s*s := by
   classical
   let j : Fin S := ⟨k, lt_of_lt_of_le hk hs⟩
   rw [← profile_sum hs]
   rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   by_cases hi : i.val = k
   · simp only [changedProfile, pairProfile, Fintype.sum_bool, hi, ite_self, oddProfile,
       hk, ite_true, Bool.false_eq_true, ite_false, add_zero]
     omega
   · simp [changedProfile, pairProfile, hi]

end PEqualNP.Outside.L_lib_2598_aux.Profiles

namespace PEqualNP.Outside.L_lib_2598_aux.Family
open Profiles

 def width (n p : Nat) := Nat.sqrt ((n.factorization p + 2)/4)
 def rankWidth (n : Nat) := n.primeFactors.sup (width n)
 def totalOrder (n : Nat) := ∏ p ∈ n.primeFactors, p ^ (2*width n p*width n p)

 lemma width_le (n p : Nat) (hp : p ∈ n.primeFactors) : width n p ≤ rankWidth n :=
   Finset.le_sup hp

 lemma order_ne_zero (n : Nat) : totalOrder n ≠ 0 := by
   apply Finset.prod_ne_zero_iff.mpr
   intro p hp
   exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

 lemma order_factorization (n p : Nat) :
     (totalOrder n).factorization p = if p ∈ n.primeFactors then 2*width n p*width n p else 0 :=
   prime_product_factorization n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
     (fun p => 2*width n p*width n p) p

 lemma order_dvd {n : Nat} (hn : n ≠ 0) : totalOrder n ∣ n := by
   apply (Nat.factorization_le_iff_dvd (order_ne_zero n) hn).mp
   intro p
   rw [order_factorization]
   split_ifs
   · simpa only [width, pow_two, mul_assoc] using Cyclic.exponent_budget (n.factorization p)
   · exact Nat.zero_le _

 lemma spare_exponent (a : Nat) :
     2*(Nat.sqrt ((a+2)/4))^2-2 ≤ a - 2*(Nat.sqrt ((a+2)/4))^2 := by
   let s := Nat.sqrt ((a+2)/4)
   have hs : s*s ≤ (a+2)/4 := Nat.sqrt_le _
   have hd := Nat.div_mul_le_self (a+2) 4
   change 2*s^2-2 ≤ a - 2*s^2
   have hb := Cyclic.exponent_budget a
   change 2*s^2 ≤ a at hb
   have hsub := Nat.sub_add_cancel hb
   by_cases hsmall : 2*s^2 ≤ 2
   · omega
   have hsub2 := Nat.sub_add_cancel (show 2 ≤ 2*s^2 by omega)
   nlinarith

 lemma copies_room {n : Nat} (hn : n ≠ 0) (hs : 2 ≤ rankWidth n) :
     4*rankWidth n-1 ≤ n / totalOrder n := by
   have hnon : n.primeFactors.Nonempty := by
     by_contra h
     have hz : n.primeFactors = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
     simp [rankWidth,hz] at hs
   obtain ⟨p,hp,hmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hnon (width n)
   have prime := Nat.prime_of_mem_primeFactors hp
   have hfac : (n / totalOrder n).factorization p = n.factorization p - 2*width n p*width n p := by
     rw [Nat.factorization_div (order_dvd hn), Finsupp.tsub_apply, order_factorization, if_pos hp]
   have hq : n / totalOrder n ≠ 0 := by
     intro eq
     have h := Nat.div_mul_cancel (order_dvd hn)
     rw [eq,zero_mul] at h
     exact hn h.symm
   have hexp : 2*(width n p)^2-2 ≤ (n / totalOrder n).factorization p := by
     rw [hfac]
     simpa only [pow_two,mul_assoc,width] using spare_exponent (n.factorization p)
   have hdvd : p ^ (2*(width n p)^2-2) ∣ n / totalOrder n := by
     exact (prime.pow_dvd_iff_le_factorization hq).mpr hexp
   have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdvd
   have hs' : 2 ≤ width n p := by simpa only [rankWidth,hmax] using hs
   have ha := Cyclic.spare_copies (width n p) hs'
   have hb : 2^(2*width n p*width n p-2) ≤ p^(2*(width n p)^2-2) := by
     have h := Nat.pow_le_pow_left prime.two_le (2*width n p*width n p-2)
     convert h using 1 <;> congr 1 <;> ring
   have hm : rankWidth n = width n p := hmax
   rw [hm]
   exact ha.trans (hb.trans hle)

end PEqualNP.Outside.L_lib_2598_aux.Family

namespace PEqualNP.Outside.L_lib_2598_aux.Family
open Profiles

 abbrev Variation (n : Nat) := (p : {p : Nat // p ∈ n.primeFactors}) × Fin (width n p.val)
 abbrev Coordinate (n : Nat) := Fin (rankWidth n) × Bool

 def exponent (n : Nat) (v : Option (Variation n)) (p : Nat) (i : Coordinate n) : Nat :=
   match v with
   | none => pairProfile (width n p) i.1.val i.2
   | some a => if p = a.1.val then changedProfile (width n p) a.2.val i.1.val i.2
              else pairProfile (width n p) i.1.val i.2

 def coordinate (n : Nat) (v : Option (Variation n)) (i : Coordinate n) : Nat :=
   ∏ p ∈ n.primeFactors, p ^ exponent n v p i

 lemma coordinate_pos (n : Nat) (v : Option (Variation n)) (i : Coordinate n) :
     0 < coordinate n v i := by
   apply Finset.prod_pos
   intro p hp
   exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

 instance coordinateNeZero (n : Nat) (v : Option (Variation n)) (i : Coordinate n) :
     NeZero (coordinate n v i) := ⟨Nat.ne_of_gt (coordinate_pos n v i)⟩

 lemma exponent_sum (n : Nat) (v : Option (Variation n)) (p : Nat)
     (hp : p ∈ n.primeFactors) :
     (∑ i : Coordinate n, exponent n v p i) = 2*width n p*width n p := by
   cases v with
   | none => exact profile_sum (width_le n p hp)
   | some a =>
     by_cases eq : p = a.1.val
     · subst p
       simpa only [exponent,ite_true] using changed_sum (width_le n a.1.val a.1.property) a.2.isLt
     · simpa only [exponent,if_neg eq] using profile_sum (width_le n p hp)

 lemma coordinate_prod (n : Nat) (v : Option (Variation n)) :
     (∏ i : Coordinate n, coordinate n v i) = totalOrder n := by
   unfold coordinate totalOrder
   rw [Finset.prod_comm]
   apply Finset.prod_congr rfl
   intro p hp
   rw [Finset.prod_pow_eq_pow_sum,exponent_sum n v p hp]

 lemma coordinate_factorization (n : Nat) (v : Option (Variation n)) (i : Coordinate n) (p : Nat) :
     (coordinate n v i).factorization p = if p ∈ n.primeFactors then exponent n v p i else 0 :=
   prime_product_factorization n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) _ p

 lemma gcd_product {n p : Nat} (v : Option (Variation n)) (hp : p ∈ n.primeFactors) (e : Nat) :
     (∏ i : Coordinate n, Nat.gcd (coordinate n v i) (p^e)) =
       p ^ (∑ i : Coordinate n, min (exponent n v p i) e) := by
   calc
     _ = ∏ i : Coordinate n, p ^ min (exponent n v p i) e := by
       apply Finset.prod_congr rfl
       intro i _
       rw [gcd_prime_power (NeZero.ne _) (Nat.prime_of_mem_primeFactors hp),
         coordinate_factorization,if_pos hp]
     _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

 lemma min_sum_unchanged {n p e : Nat} (a : Variation n)
     (miss : p ≠ a.1.val ∨ e ≠ 2*a.2.val+1) :
     (∑ i : Coordinate n, min (exponent n (some a) p i) e) =
       ∑ i : Coordinate n, min (exponent n none p i) e := by
   by_cases eq : p = a.1.val
   · subst p
     have he : e ≠ 2*a.2.val+1 := miss.resolve_left (not_not.mpr rfl)
     have h := min_sum_changed (width_le n a.1.val a.1.property) a.2.isLt e
     simpa only [exponent,ite_true,if_neg he,add_zero] using h
   · simp only [exponent,if_neg eq]

 lemma min_sum_changed_one {n : Nat} (a : Variation n) :
     (∑ i : Coordinate n, min (exponent n (some a) a.1.val i) (2*a.2.val+1)) + 1 =
       ∑ i : Coordinate n, min (exponent n none a.1.val i) (2*a.2.val+1) := by
   simpa only [exponent,ite_true] using
     min_sum_changed (width_le n a.1.val a.1.property) a.2.isLt (2*a.2.val+1)

 lemma changed_level_dvd {n : Nat} (hn : n ≠ 0) (a : Variation n) :
     a.1.val ^ (2*a.2.val+1) ∣ n := by
   apply ((Nat.prime_of_mem_primeFactors a.1.property).pow_dvd_iff_le_factorization hn).mpr
   have hk := a.2.isLt
   have hb := Cyclic.exponent_budget (n.factorization a.1.val)
   change 2*(width n a.1.val)^2 ≤ n.factorization a.1.val at hb
   nlinarith

 lemma variation_card (n : Nat) :
     Fintype.card (Variation n) = ∑ p ∈ n.primeFactors, width n p := by
   simp only [Variation,Fintype.card_sigma,Fintype.card_fin]
   exact Finset.sum_coe_sort _ _


 def lastCoordinate (n : Nat) (hs : 0 < rankWidth n) : Coordinate n :=
   (⟨rankWidth n-1, by omega⟩, true)

 lemma last_exponent {n p : Nat} (v : Option (Variation n)) (hs : 0 < rankWidth n)
     (hp : width n p = rankWidth n) :
     2*rankWidth n-1 ≤ exponent n v p (lastCoordinate n hs) := by
   cases v with
   | none =>
     simp only [exponent,lastCoordinate,pairProfile,oddProfile,hp]
     split_ifs <;> omega
   | some a =>
     simp only [exponent,lastCoordinate,pairProfile,oddProfile,changedProfile,hp]
     split_ifs <;> omega

 lemma last_coordinate_large {n : Nat} (v : Option (Variation n)) (hs : 0 < rankWidth n) :
     2^(2*rankWidth n-1) ≤ coordinate n v (lastCoordinate n hs) := by
   have hnon : n.primeFactors.Nonempty := by
     by_contra h
     have hz : n.primeFactors = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
     simp [rankWidth,hz] at hs
   obtain ⟨p,hp,hmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hnon (width n)
   have prime := Nat.prime_of_mem_primeFactors hp
   have hdvd : p ^ exponent n v p (lastCoordinate n hs) ∣ coordinate n v (lastCoordinate n hs) :=
     Finset.dvd_prod_of_mem _ hp
   have h1 := Nat.le_of_dvd (coordinate_pos n v _) hdvd
   have h2 := Nat.pow_le_pow_right prime.pos (last_exponent v hs hmax.symm)
   have h3 := Nat.pow_le_pow_left prime.two_le (2*rankWidth n-1)
   exact h3.trans (h2.trans h1)

end PEqualNP.Outside.L_lib_2598_aux.Family

namespace PEqualNP.Outside.L_lib_2598_aux
noncomputable section

private lemma realize_paired_coordinates {n S : Nat} (hs : 0 < S)
    (N : Fin S × Bool → Nat) [∀ i, NeZero (N i)]
    (large : 2^(2*S-1) ≤ N (⟨S-1,by omega⟩,true))
    (divides : (∏ i, N i) ∣ n) (hn : 0 < n)
    (room : 2 ≤ S → 4*S-1 ≤ n / (∏ i, N i)) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      Nonempty (symSubgroup w ≃* Multiplicative ((i : Fin S × Bool) → ZMod (N i))) := by
  classical
  by_cases hsmall : S=1
  · subst S
    apply realize_two_coordinates N _ divides hn
    simpa using large
  have hS : 2 ≤ S := by omega
  let r := 2*S-1
  have rank : Fintype.card (Fin S × Bool) = r+1 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    dsimp only [r]
    omega
  have hlarge : 3 ≤ N (⟨S-1,by omega⟩,true) := by
    have he : 2 ≤ 2*S-1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
    norm_num at hp
    omega
  have hroom : 2*r+1 ≤ n / (∏ i, N i) := by
    have h := room hS
    dsimp only [r]
    omega
  exact realize_coordinates N rank (⟨S-1,by omega⟩,true) hlarge divides hroom

private lemma realize_family {n : Nat} (hn : 0 < n) (hs : 0 < Family.rankWidth n)
    (v : Option (Family.Variation n)) :
    ∃ w : Pair n, isPiece w ∧ abelSet (symSet w) ∧
      (symSet w).card = Family.totalOrder n ∧
      ∀ p ∈ n.primeFactors, ∀ e : Nat, torsionCard (symSet w) p e =
        p ^ (∑ i : Family.Coordinate n, min (Family.exponent n v p i) e) := by
  classical
  have hd : (∏ i : Family.Coordinate n, Family.coordinate n v i) ∣ n := by
    rw [Family.coordinate_prod]
    exact Family.order_dvd (Nat.ne_of_gt hn)
  have hr (h : 2 ≤ Family.rankWidth n) :
      4*Family.rankWidth n-1 ≤ n / (∏ i : Family.Coordinate n, Family.coordinate n v i) := by
    rw [Family.coordinate_prod]
    exact Family.copies_room (Nat.ne_of_gt hn) h
  obtain ⟨w,hp,ha,⟨iso⟩⟩ := realize_paired_coordinates hs (Family.coordinate n v)
    (Family.last_coordinate_large v hs) hd hn hr
  refine ⟨w,hp,ha,?_,?_⟩
  · rw [card_of_coordinates _ iso, Family.coordinate_prod]
  · intro p hp e
    rw [torsionCard_of_coordinates _ iso, Family.gcd_product v hp]

end
end PEqualNP.Outside.L_lib_2598_aux

namespace PEqualNP.Outside.L_lib_2598_aux
open Family
noncomputable section

private lemma count_eq_iff_embeddings {n : Nat} {w v z : Pair n}
    (hw : isPiece w) (hv : isPiece v) (hz : isPiece z)
    (ha : abelSet (symSet w)) (hb : abelSet (symSet v))
    (hc : (symSet w).card = (symSet v).card) :
    countVal w z = countVal v z ↔ (mulEmb w z).card = (mulEmb v z).card := by
  have h1 := countVal_mul_card_abel hw hz ha
  have h2 := countVal_mul_card_abel hv hz hb
  constructor
  · intro eq
    rw [eq,hc] at h1
    have hprod := h1.symm.trans h2
    rw [mul_assoc,mul_assoc] at hprod
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (pow_pos (sym_card_pos z) _) (Nat.factorial_pos _)) hprod
  · intro eq
    rw [hc,eq] at h1
    exact Nat.eq_of_mul_eq_mul_right (sym_card_pos v) (h1.trans h2.symm)

private def familyProperty {n : Nat} (w : Option (Variation n) → Pair n) : Prop :=
  ∀ v, isPiece (w v) ∧ abelSet (symSet (w v)) ∧
    (symSet (w v)).card = totalOrder n ∧
    ∀ p ∈ n.primeFactors, ∀ e : Nat, torsionCard (symSet (w v)) p e =
      p ^ (∑ i : Coordinate n, min (exponent n v p i) e)

private lemma family_card_eq {n : Nat} {w : Option (Variation n) → Pair n}
    (hw : familyProperty w) (u v : Option (Variation n)) :
    (symSet (w u)).card = (symSet (w v)).card := (hw u).2.2.1.trans (hw v).2.2.1.symm

private lemma family_trivial_probe {n : Nat} {w : Option (Variation n) → Pair n}
    (hw : familyProperty w) {z : Pair n} (hz : isPiece z) (hc : (symSet z).card=1)
    (a : Variation n) : countVal (w none) z = countVal (w (some a)) z := by
  apply (count_eq_iff_embeddings (hw none).1 (hw (some a)).1 hz
    (hw none).2.1 (hw (some a)).2.1 (family_card_eq hw _ _)).mpr
  rw [mulEmb_card_of_card_one hc,mulEmb_card_of_card_one hc]

private lemma family_probe_hit {n p e : Nat} {w : Option (Variation n) → Pair n}
    (hw : familyProperty w) {z : Pair n} (hz : isPiece z) (hp : p ∈ n.primeFactors)
    (he : 0 < e) (hc : (symSet z).card=p^e)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ symSet z) (hgord : orderOf g=p^e)
    (a : Variation n) (diff : countVal (w none) z ≠ countVal (w (some a)) z) :
    p=a.1.val ∧ (e=2*a.2.val+1 ∨ e-1=2*a.2.val+1) := by
  by_contra h
  apply diff
  apply (count_eq_iff_embeddings (hw none).1 (hw (some a)).1 hz
    (hw none).2.1 (hw (some a)).2.1 (family_card_eq hw _ _)).mpr
  rw [mulEmb_card_cyclic_prime_pow (Nat.prime_of_mem_primeFactors hp) he hc hg hgord,
      mulEmb_card_cyclic_prime_pow (Nat.prime_of_mem_primeFactors hp) he hc hg hgord,
      (hw none).2.2.2 p hp e,(hw none).2.2.2 p hp (e-1),
      (hw (some a)).2.2.2 p hp e,(hw (some a)).2.2.2 p hp (e-1)]
  have h1 : p ≠ a.1.val ∨ e ≠ 2*a.2.val+1 := by tauto
  have h2 : p ≠ a.1.val ∨ e-1 ≠ 2*a.2.val+1 := by tauto
  rw [min_sum_unchanged a h1,min_sum_unchanged a h2]

private lemma same_hit {n p e : Nat} {a b : Variation n}
    (ha : p=a.1.val ∧ (e=2*a.2.val+1 ∨ e-1=2*a.2.val+1))
    (hb : p=b.1.val ∧ (e=2*b.2.val+1 ∨ e-1=2*b.2.val+1)) : a=b := by
  rcases a with ⟨ap,ak⟩
  rcases b with ⟨bp,bk⟩
  dsimp only at ha hb
  have hp : ap=bp := Subtype.ext (ha.1.symm.trans hb.1)
  subst bp
  have hk : ak=bk := Fin.ext (by omega)
  subst bk
  rfl

private lemma family_probe_disjoint {n : Nat} {w : Option (Variation n) → Pair n}
    (hw : familyProperty w) {z : Pair n} (hz : isProbe z) (a b : Variation n)
    (ha : countVal (w none) z ≠ countVal (w (some a)) z)
    (hb : countVal (w none) z ≠ countVal (w (some b)) z) : a=b := by
  obtain ⟨hzP,⟨g,hg,hord⟩,h1 | ⟨p,hp,e,he,hc⟩⟩ := hz
  · exact (ha (family_trivial_probe hw hzP h1 a)).elim
  · rw [hc] at hord
    exact same_hit (family_probe_hit hw hzP hp he hc hg hord a ha)
      (family_probe_hit hw hzP hp he hc hg hord b hb)

private lemma family_distinguishable {n : Nat} (hn : 0 < n)
    {w : Option (Variation n) → Pair n} (hw : familyProperty w) (a : Variation n) :
    ∃ z : Pair n, isPiece z ∧ countVal (w none) z ≠ countVal (w (some a)) z := by
  obtain ⟨z,hz,hc,g,hg,hord⟩ := realize_prime_pow_probe a.1.property (by omega : 0 < 2*a.2.val+1)
    (changed_level_dvd (Nat.ne_of_gt hn) a) hn
  refine ⟨z,hz.1,?_⟩
  intro eq
  have emb := (count_eq_iff_embeddings (hw none).1 (hw (some a)).1 hz.1
    (hw none).2.1 (hw (some a)).2.1 (family_card_eq hw _ _)).mp eq
  have prime := Nat.prime_of_mem_primeFactors a.1.property
  rw [mulEmb_card_cyclic_prime_pow prime (by omega) hc hg hord,
      mulEmb_card_cyclic_prime_pow prime (by omega) hc hg hord,
      (hw none).2.2.2 a.1.val a.1.property _,(hw none).2.2.2 a.1.val a.1.property _,
      (hw (some a)).2.2.2 a.1.val a.1.property _,(hw (some a)).2.2.2 a.1.val a.1.property _] at emb
  have prev := min_sum_unchanged (p:=a.1.val) (e:=2*a.2.val+1-1) a
    (Or.inr (by omega))
  rw [← prev] at emb
  have delta := min_sum_changed_one a
  have hlt : a.1.val ^ (∑ i : Coordinate n, min (exponent n (some a) a.1.val i) (2*a.2.val+1)) <
      a.1.val ^ (∑ i : Coordinate n, min (exponent n none a.1.val i) (2*a.2.val+1)) :=
    Nat.pow_lt_pow_right prime.one_lt (by omega)
  have hmono : (∑ i : Coordinate n, min (exponent n (some a) a.1.val i) (2*a.2.val+1-1)) ≤
      ∑ i : Coordinate n, min (exponent n (some a) a.1.val i) (2*a.2.val+1) := by
    apply Finset.sum_le_sum
    intro i _
    exact min_le_min_left _ (Nat.sub_le _ _)
  have hle := Nat.pow_le_pow_right prime.pos hmono
  omega

end
end PEqualNP.Outside.L_lib_2598_aux


namespace PEqualNP.Outside.L_lib_2598_aux.Adaptive

def run {A B : Type*} (answer : A → B → Nat) (ask : List Nat → B)
    (w : A) (q : Nat) : List Nat :=
  (fun hist => answer w (ask hist) :: hist)^[q] []

lemma run_eq_of_missed {A B : Type*} (answer : A → B → Nat)
    (ask : List Nat → B) (base other : A) (q : Nat)
    (missed : ∀ k < q,
      answer base (ask (run answer ask base k)) =
        answer other (ask (run answer ask base k))) :
    run answer ask base q = run answer ask other q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have prev := ih (fun k hk => missed k (by omega))
    have last := missed q (by omega)
    simp only [run, Function.iterate_succ_apply'] at *
    rw [← prev, last]

lemma query_lower_bound {A B I : Type*} [Fintype I]
    (answer : A → B → Nat) (ask : List Nat → B) (base : A) (other : I → A)
    (q : Nat)
    (disjoint : ∀ b i j,
      answer base b ≠ answer (other i) b →
      answer base b ≠ answer (other j) b → i = j)
    (distinguishes : ∀ i, run answer ask base q ≠ run answer ask (other i) q) :
    Fintype.card I ≤ q := by
  classical
  have witness : ∀ i, ∃ k : Fin q,
      answer base (ask (run answer ask base k.val)) ≠
        answer (other i) (ask (run answer ask base k.val)) := by
    intro i
    by_contra h
    push Not at h
    apply distinguishes i
    apply run_eq_of_missed
    intro k hk
    exact h ⟨k,hk⟩
  choose pick hit using witness
  have inj : Function.Injective pick := by
    intro i j eq
    exact disjoint _ i j (hit i) (by simpa only [eq] using hit j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick inj

end PEqualNP.Outside.L_lib_2598_aux.Adaptive

namespace PEqualNP.Outside.L_lib_2598_aux
open Family
noncomputable section

private lemma lower_bound {n q : Nat} (hn : 3 ≤ n)
    (ask : Nat → List Nat → Pair n) (hprobe : ∀ d hist, isProbe (ask d hist))
    (hdist : ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
      isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
      ((fun hist : List Nat => countVal w (ask (symSet w).card hist) :: hist)^[q] []) =
      ((fun hist : List Nat => countVal v (ask (symSet v).card hist) :: hist)^[q] []) →
      ∀ z : Pair n, isPiece z → countVal w z = countVal v z) :
    (∑ p ∈ n.primeFactors, width n p) ≤ q := by
  classical
  by_cases hs : rankWidth n=0
  · have hz : ∑ p ∈ n.primeFactors, width n p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have h := width_le n p hp
      rw [hs] at h
      omega
    rw [hz]
    exact Nat.zero_le _
  have hs' : 0 < rankWidth n := Nat.pos_of_ne_zero hs
  have hn0 : 0 < n := by omega
  choose w hp ha hc ht using (fun v => realize_family hn0 hs' v)
  have hw : familyProperty w := fun v => ⟨hp v,ha v,hc v,ht v⟩
  let B := {z : Pair n // isProbe z}
  let answer : Pair n → B → Nat := fun u z => countVal u z.val
  let ask' : List Nat → B := fun hist => ⟨ask (totalOrder n) hist,hprobe _ _⟩
  have disjoint : ∀ z : B, ∀ a b : Variation n,
      answer (w none) z ≠ answer (w (some a)) z →
      answer (w none) z ≠ answer (w (some b)) z → a=b := by
    intro z a b h1 h2
    exact family_probe_disjoint hw z.property a b h1 h2
  have distinguishes : ∀ a : Variation n,
      Adaptive.run answer ask' (w none) q ≠ Adaptive.run answer ask' (w (some a)) q := by
    intro a eq
    have hrun :
        ((fun hist : List Nat => countVal (w none) (ask (symSet (w none)).card hist) :: hist)^[q] []) =
        ((fun hist : List Nat => countVal (w (some a)) (ask (symSet (w (some a))).card hist) :: hist)^[q] []) := by
      simpa only [Adaptive.run,answer,ask',hc] using eq
    obtain ⟨z,hz,hdiff⟩ := family_distinguishable hn0 hw a
    exact hdiff (hdist _ _ (hp none) (ha none) (hp (some a)) (ha (some a))
      (family_card_eq hw _ _) hrun z hz)
  rw [← variation_card]
  exact Adaptive.query_lower_bound answer ask' (w none) (fun a => w (some a)) q disjoint distinguishes

end
end PEqualNP.Outside.L_lib_2598_aux

theorem PEqualNP.Outside.L_lib_2598 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 3 ≤ n →
  let S := Fin n
  let P := Equiv.Perm S × Equiv.Perm S
  let pieces := Finset.univ.filter (fun w : P => ∀ x y, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y)
  let sym := fun w : P => Finset.univ.filter (fun g : Equiv.Perm S =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))
  let abelianPieces := pieces.filter (fun w => ∀ g ∈ sym w, ∀ h ∈ sym w, g*h = h*g)
  let probe := fun z : P => z ∈ pieces ∧ (∃ g ∈ sym z, orderOf g = (sym z).card) ∧
    ((sym z).card = 1 ∨ ∃ p ∈ n.primeFactors, ∃ e : Nat, 0 < e ∧ (sym z).card = p^e)
  let count := fun w z : P =>
    let good := Finset.univ.filter (fun f : Equiv.Perm S =>
      ∀ b ∈ sym z, ∃ leftPerm ∈ sym w, ∀ x, b (f x) = f (leftPerm x))
    let orbit := fun f : Equiv.Perm S => Finset.univ.filter (fun v : Equiv.Perm S =>
      ∃ leftPerm ∈ sym w, ∃ b ∈ sym z, ∀ x, v (leftPerm x) = b (f x))
    (good.image orbit).card
  let cost := ∑ p ∈ n.primeFactors, Nat.sqrt ((n.factorization p + 2) / 4)
  let learns := fun q : Nat => ∃ ask : Nat → List Nat → P,
    (∀ a hist, probe (ask a hist)) ∧
    let run := fun w : P => (fun hist : List Nat =>
      count w (ask (sym w).card hist) :: hist)^[q] []
    ∀ w ∈ abelianPieces, ∀ v ∈ abelianPieces, (sym w).card = (sym v).card →
      run w = run v → ∀ z ∈ pieces, count w z = count v z
  ∀ q : Nat, learns q → cost ≤ q) := by
  classical
  intro n hn S P pieces sym abelianPieces probe count cost learns
  have hpiece_iff : ∀ w : P, w ∈ pieces ↔ PEqualNP.Outside.L_lib_2598_aux.isPiece w := by
    intro w; simp only [pieces, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hsym_eq : ∀ w : P, sym w = PEqualNP.Outside.L_lib_2598_aux.symSet w := by
    intro w; ext g; simp only [sym, PEqualNP.Outside.L_lib_2598_aux.symSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have habel_iff : ∀ w : P, w ∈ abelianPieces ↔
      PEqualNP.Outside.L_lib_2598_aux.isPiece w ∧
      PEqualNP.Outside.L_lib_2598_aux.abelSet (PEqualNP.Outside.L_lib_2598_aux.symSet w) := by
    intro w
    simp only [abelianPieces, Finset.mem_filter, hpiece_iff, hsym_eq]; rfl
  have hprobe_iff : ∀ z : P, probe z ↔ PEqualNP.Outside.L_lib_2598_aux.isProbe z := by
    intro z
    simp only [probe, PEqualNP.Outside.L_lib_2598_aux.isProbe, hpiece_iff, hsym_eq]; rfl
  have hcount_eq : ∀ w z : P, count w z = PEqualNP.Outside.L_lib_2598_aux.countVal w z := by
    intro w z
    dsimp only [count]
    unfold PEqualNP.Outside.L_lib_2598_aux.countVal
    apply congrArg Finset.card
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [PEqualNP.Outside.L_lib_2598_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2598_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
    · rintro ⟨f, hf, rfl⟩
      simp only [PEqualNP.Outside.L_lib_2598_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2598_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
  intro q hlearn
  obtain ⟨ask,hpr,hrec⟩ := hlearn
  apply PEqualNP.Outside.L_lib_2598_aux.lower_bound hn ask
  · intro d hist
    exact (hprobe_iff _).mp (hpr d hist)
  · intro w v hwP haW hvP haV hcard hrun z hz
    have hw : w ∈ abelianPieces := (habel_iff w).mpr ⟨hwP,haW⟩
    have hv : v ∈ abelianPieces := (habel_iff v).mpr ⟨hvP,haV⟩
    have hfun : ∀ u : P, (fun hist : List Nat => count u (ask (sym u).card hist) :: hist) =
        (fun hist : List Nat => PEqualNP.Outside.L_lib_2598_aux.countVal u
          (ask (PEqualNP.Outside.L_lib_2598_aux.symSet u).card hist) :: hist) := fun u => by
      funext hist; rw [hcount_eq,hsym_eq]
    have hr : ((fun hist : List Nat => count w (ask (sym w).card hist) :: hist)^[q] []) =
        ((fun hist : List Nat => count v (ask (sym v).card hist) :: hist)^[q] []) := by
      rwa [hfun w,hfun v]
    have result := hrec w hw v hv (by simpa only [hsym_eq] using hcard) hr z
      ((hpiece_iff z).mpr hz)
    simpa only [hcount_eq] using result
