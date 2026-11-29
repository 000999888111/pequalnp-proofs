import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2594_aux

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

private lemma countVal_eq_of_mulEquiv {n : Nat} {w v z : Pair n}
    (hw : isPiece w) (hv : isPiece v) (hz : isPiece z)
    (habelW : abelSet (symSet w)) (habelV : abelSet (symSet v))
    (e : symSubgroup w ≃* symSubgroup v) :
    countVal w z = countVal v z := by
  have hcard : (symSet w).card = (symSet v).card := by
    rw [← card_symSubgroup w, ← card_symSubgroup v]
    exact Fintype.card_congr e.toEquiv
  have hEmb : (mulEmb w z).card = (mulEmb v z).card := by
    refine Finset.card_bij (fun φ _ x => e (φ x)) ?_ ?_ ?_
    · intro φ hφ
      obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hφ
      exact mem_mulEmb.mpr ⟨e.injective.comp hinj, fun x y => by rw [hmul, map_mul]⟩
    · intro φ1 _ φ2 _ hEq
      funext x; exact e.injective (congrFun hEq x)
    · intro ψ hψ
      obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hψ
      refine ⟨fun x => e.symm (ψ x),
        mem_mulEmb.mpr ⟨e.symm.injective.comp hinj, fun x y => by rw [hmul, map_mul]⟩,
        funext (fun x => by simp)⟩
  have h1 := countVal_mul_card_abel hw hz habelW
  have h2 := countVal_mul_card_abel hv hz habelV
  rw [hcard, hEmb] at h1
  exact Nat.eq_of_mul_eq_mul_right (sym_card_pos v) (h1.trans h2.symm)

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

private def addTorsion (G : Type) [Fintype G] [AddCommGroup G] (p e : Nat) : Finset G :=
  Finset.univ.filter (fun x : G => (p ^ e) • x = 0)

private lemma mem_addTorsion {G : Type} [Fintype G] [AddCommGroup G] {p e : Nat} {x : G} :
    x ∈ addTorsion G p e ↔ (p ^ e) • x = 0 := by
  simp [addTorsion]

private lemma addTorsion_card_congr {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    (e : G1 ≃+ G2) (p k : Nat) :
    (addTorsion G1 p k).card = (addTorsion G2 p k).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx; rw [mem_addTorsion] at hx ⊢; rw [← map_nsmul, hx, map_zero]
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy; rw [mem_addTorsion] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_addTorsion, ← map_nsmul, hy, map_zero]

private lemma coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2) {x : G}
    (h1 : M1 • x = 0) (h2 : M2 • x = 0) : x = 0 := by
  have hbez : (1 : Int) = (M1 : Int) * Nat.gcdA M1 M2 + (M2 : Int) * Nat.gcdB M1 M2 := by
    have h := Nat.gcd_eq_gcd_ab M1 M2
    rw [hcop.gcd_eq_one] at h; exact_mod_cast h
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
    rw [hcop.gcd_eq_one] at h; exact_mod_cast h.symm
  have hkz : ∀ x : G, ((M1 : Int) * (M2 : Int)) • x = 0 := fun x => by
    have := hkill x; exact_mod_cast this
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
      dsimp only; rw [← add_zsmul]
      have h1 : v * (M2 : Int) + u * (M1 : Int) = 1 := by linarith
      rw [h1, one_zsmul]
    right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
      have haz : (M1 : Int) • a = 0 := by rw [natCast_zsmul]; exact ha
      have hbz : (M2 : Int) • b = 0 := by rw [natCast_zsmul]; exact hb
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only
        have hterm : (v * (M2 : Int)) • b = 0 := by rw [mul_zsmul, hbz, smul_zero]
        rw [smul_add, hterm, add_zero]
        have h1 : v * (M2 : Int) = 1 - u * (M1 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, haz, smul_zero]; simp
      · dsimp only
        have hterm : (u * (M1 : Int)) • a = 0 := by rw [mul_zsmul, haz, smul_zero]
        rw [smul_add, hterm, zero_add]
        have h1 : u * (M1 : Int) = 1 - v * (M2 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, hbz, smul_zero]; simp
    map_add' := fun x y => Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y)) }⟩

private lemma addTorsion_prod_coprime {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    {p e M2 : Nat} (hcop : Nat.Coprime (p ^ e) M2) (hG2 : ∀ y : G2, M2 • y = 0) :
    (addTorsion (G1 × G2) p e).card = (addTorsion G1 p e).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [mem_addTorsion, Prod.smul_mk, Prod.mk_eq_zero] at hxy ⊢; exact hxy.1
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
        Nat.pos_of_ne_zero (fun h0' => by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero (hkill y)
          rw [h0', zero_dvd_iff] at hd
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
  let disjX : Finset P → Prop := fun K => ∀ a ∈ K, ∀ r : Nat, a = r • x → a = 0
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
    have hy_not : ∀ k ∈ K, ∀ r : Nat, y ≠ k + r • x := fun k hk r heq =>
      Nat.find_min hpow_in (by omega : s - 1 < s) ⟨k, hk, r, heq⟩
    have hyp_in : ∃ k ∈ K, ∃ r : Nat, p • y = k + r • x := by
      have h1 : p • y = (p ^ s) • z0 := by
        dsimp only [y]; rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hs_pos]
      rw [h1]; exact hs_spec
    obtain ⟨k0, hk0, r0, hr0⟩ := hyp_in
    have hp_dvd_r0 : p ∣ r0 := by
      have h1 : (p ^ (e - 1)) • (p • y) = 0 := by
        rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel he1]; exact hkill_e y
      rw [hr0, smul_add, ← mul_nsmul'] at h1
      have hkx : (p ^ (e - 1) * r0) • x = -((p ^ (e - 1)) • k0) := eq_neg_of_add_eq_zero_right h1
      have hmem : (p ^ (e - 1) * r0) • x ∈ K := by rw [hkx]; exact hKneg _ (hKnsmul _ hk0)
      have hzero : (p ^ (e - 1) * r0) • x = 0 := hKdisj _ hmem _ rfl
      have hdv : p ^ e ∣ p ^ (e - 1) * r0 := by rw [← hxe]; exact addOrderOf_dvd_of_nsmul_eq_zero hzero
      have hpe_eq : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he1]
      rw [hpe_eq] at hdv
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (e - 1))).mp hdv
    obtain ⟨u, rfl⟩ := hp_dvd_r0
    let w : P := y - u • x
    have hpw : p • w = k0 := by
      change p • (y - u • x) = k0
      rw [smul_sub, hr0, ← mul_nsmul', add_sub_cancel_right]
    have hw_notK : w ∉ K := fun hwK => hy_not w hwK u (by dsimp only [w]; abel)
    let K' : Finset P := (K ×ˢ (Finset.univ : Finset (Fin p))).image (fun ka => ka.1 + ka.2.val • w)
    have hK_sub_K' : K ⊆ K' := fun a ha =>
      Finset.mem_image.mpr ⟨(a, ⟨0, hp.pos⟩), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, by simp⟩
    have hw_mem_K' : w ∈ K' :=
      Finset.mem_image.mpr ⟨(0, ⟨1, hp.one_lt⟩), Finset.mem_product.mpr ⟨hK0, Finset.mem_univ _⟩, by simp⟩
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
          dsimp only; rw [add_nsmul]; abel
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
        · rw [hc0, zero_nsmul, add_zero]; exact hK_sub_K' (hKneg _ ha1)
        · refine Finset.mem_image.mpr ⟨(-a1 - k0, ⟨p - c1.val, by omega⟩),
            Finset.mem_product.mpr ⟨by rw [sub_eq_add_neg]; exact hKadd _ (hKneg _ ha1) _ (hKneg _ hk0),
              Finset.mem_univ _⟩, ?_⟩
          dsimp only; rw [← hpw]
          have hsum : c1.val • w + (p - c1.val) • w = p • w := by
            rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt c1.isLt)]
          rw [eq_sub_of_add_eq' hsum]; abel
    have hK'_disj : disjX K' := by
      intro z hz b hzb
      obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hz
      have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
      by_cases hc0 : c1.val = 0
      · rw [hc0, zero_nsmul, add_zero] at hzb ⊢; exact hKdisj a1 ha1 b hzb
      · exfalso
        have hcop : Nat.Coprime c1.val p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) c1.isLt)).symm
        have hbez : (1 : Int) = (c1.val : Int) * Nat.gcdA c1.val p + (p : Int) * Nat.gcdB c1.val p := by
          have h := Nat.gcd_eq_gcd_ab c1.val p; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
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
          rw [hcinv_mod, mul_comm p t] at this; exact this.symm
        have hcw : c1.val • w = b • x - a1 := eq_sub_of_add_eq' hzb
        have hw_expr : w = (-(c_inv • a1) - t • k0) + (c_inv * b) • x := by
          have h1 : (c1.val * c_inv) • w = c_inv • (c1.val • w) := by rw [mul_comm, mul_nsmul']
          rw [hmul_eq, add_nsmul, one_nsmul, mul_nsmul', hpw, hcw, smul_sub, ← mul_nsmul'] at h1
          have h2 : w = (c_inv * b) • x - c_inv • a1 - t • k0 := eq_sub_of_add_eq' h1
          rw [h2]; abel
        have hk_mem : -(c_inv • a1) - t • k0 ∈ K := by
          rw [sub_eq_add_neg]; exact hKadd _ (hKneg _ (hKnsmul _ ha1)) _ (hKneg _ (hKnsmul _ hk0))
        have hy_eq : y = (-(c_inv • a1) - t • k0) + (c_inv * b + u) • x := by
          have : y = w + u • x := by dsimp only [w]; abel
          rw [this, hw_expr, add_nsmul]; abel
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
    rw [hsmul, add_nsmul]; abel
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
        rw [eq_sub_of_add_eq h2, h4]
      have hmemK : k2.1 - k1.1 ∈ K := by rw [sub_eq_add_neg]; exact hKadd _ k2.2 _ (hKneg _ k1.2)
      have hz0 : k2.1 - k1.1 = 0 := hKdisj _ hmemK _ hdiff.symm
      have hkEq : k1 = k2 := Subtype.ext (sub_eq_zero.mp hz0).symm
      have hr0 : (r1.val + (p ^ e - r2.val)) • x = 0 := hdiff.trans hz0
      have hdvd : p ^ e ∣ r1.val + (p ^ e - r2.val) := by
        have hdvd0 : addOrderOf x ∣ r1.val + (p ^ e - r2.val) := addOrderOf_dvd_of_nsmul_eq_zero hr0
        rwa [hxe] at hdvd0
      have hrEq : r1 = r2 := by
        apply ZMod.val_injective
        have h1 := r1.val_lt; have h2 := r2.val_lt
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : t = 1 := by
          rcases Nat.lt_trichotomy t 1 with hlt | heq | hgt
          · have : t = 0 := by omega
            rw [this, mul_zero] at ht; omega
          · exact heq
          · have : p ^ e * 2 ≤ p ^ e * t := Nat.mul_le_mul_left _ (by omega)
            omega
        rw [ht1, mul_one] at ht; omega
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
  let equiv : P ≃+ ZMod (p ^ e) × Ksub := (AddEquiv.ofBijective toPHom htoP_bij).symm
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
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p heE
        rw [ht, mul_comm, mul_nsmul', hKkill x, smul_zero]
      obtain ⟨M', L', hL'bnd, hL'dec, ⟨eqK⟩⟩ := ih K hKle hKkillE
      have hL'le_e : ∀ k : Fin M', L' k ≤ e := by
        intro k; by_contra hgt
        have hlt : e < L' k := by omega
        haveI : NeZero (p ^ L' k) := ⟨ne_of_gt (pow_pos hp.pos _)⟩
        let f : (j : Fin M') → ZMod (p ^ L' j) := fun j => if h : j = k then h ▸ (1 : ZMod (p ^ L' k)) else 0
        have h0 : (p ^ e) • f = 0 := by
          have := map_nsmul eqK (p ^ e) (eqK.symm f)
          rw [hKkill, map_zero, AddEquiv.apply_symm_apply] at this; exact this.symm
        have hk0 : (p ^ e) • f k = 0 := congrFun h0 k
        have hfk : f k = 1 := by simp [f]
        rw [hfk, nsmul_one] at hk0
        have hval : ((p ^ e : Nat) : ZMod (p ^ L' k)).val = 0 := by rw [hk0, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)] at hval
        have := pow_pos hp.pos e; omega
      let L : Fin (M' + 1) → Nat := Fin.cons e L'
      have hLbnd : ∀ k, 1 ≤ L k ∧ L k ≤ E := fun k => Fin.cases ⟨he1, heE⟩ (fun j => hL'bnd j) k
      have hLdec : ∀ i j : Fin (M' + 1), i ≤ j → L j ≤ L i := by
        intro i j hij; revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _; refine Fin.cases (le_refl e) (fun j' => hL'le_e j') j
        · refine Fin.cases (fun h => absurd h (by simp)) (fun j' h => hL'dec i' j' (Fin.succ_le_succ_iff.mp h)) j
      let eqCons : ZMod (p ^ e) × ((k : Fin M') → ZMod (p ^ L' k)) ≃+ ((k : Fin (M' + 1)) → ZMod (p ^ L k)) :=
        { toFun := fun q k => Fin.cases (motive := fun k => ZMod (p ^ L k)) q.1 q.2 k
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext (fun _ => rfl))
          right_inv := fun f => funext (fun k => Fin.cases rfl (fun _ => rfl) k)
          map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => funext (fun k => Fin.cases rfl (fun _ => rfl) k) }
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
      rw [hae, pow_zero]; simp only [one_dvd, iff_true]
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
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_left _ _
      · apply Fin.ext; dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  simpa using hbi

private lemma card_addTorsion_pi_zmod {p M : Nat} [NeZero p] (hp : p.Prime) (L : Fin M → Nat) (e : Nat) :
    (addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e).card = p ^ (∑ k : Fin M, min e (L k)) := by
  classical
  have h1 : addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e =
      Fintype.piFinset (fun k => addTorsion (ZMod (p ^ L k)) p e) := by
    ext f
    simp only [addTorsion, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h k => congrFun h k, fun h => funext h⟩
  rw [h1, Fintype.card_piFinset]
  calc ∏ k : Fin M, (addTorsion (ZMod (p ^ L k)) p e).card
      = ∏ k : Fin M, p ^ min e (L k) := Finset.prod_congr rfl (fun k _ => card_addTorsion_zmod hp)
    _ = p ^ ∑ k : Fin M, min e (L k) := Finset.prod_pow_eq_pow_sum _ _ _

private lemma prod_primeFactors_pow_eq_self {N : Nat} (hN : 0 < N) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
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
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hqne1
    have hpN : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpq ⟨M, by linarith⟩, ne_of_gt hN⟩
    have hpowM : p ^ N.factorization p ∣ M :=
      Finset.dvd_prod_of_mem (fun r => r ^ N.factorization r) hpN
    have hsucc : p ^ (N.factorization p + 1) ∣ N := by
      conv_rhs => rw [hq]
      rw [pow_succ]; exact mul_dvd_mul hpowM hpq
    have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
    omega
  rw [hq1, mul_one] at hq
  exact hq.symm

private lemma pgroup_iso_of_torsion_eq {p E : Nat} (hp : p.Prime)
    {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPk : ∀ x : P, (p ^ E) • x = 0) (hQk : ∀ x : Q, (p ^ E) • x = 0)
    (htor : ∀ e : Nat, (addTorsion P p e).card = (addTorsion Q p e).card) :
    Nonempty (P ≃+ Q) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨M1, L1, hL1b, hL1d, ⟨e1⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card P) P (le_refl _) hPk
  obtain ⟨M2, L2, hL2b, hL2d, ⟨e2⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card Q) Q (le_refl _) hQk
  have hsum : ∀ e : Nat, ∑ k : Fin M1, min e (L1 k) = ∑ k : Fin M2, min e (L2 k) := fun e => by
    have h1 : (addTorsion P p e).card = p ^ (∑ k : Fin M1, min e (L1 k)) :=
      (addTorsion_card_congr e1 p e).trans (card_addTorsion_pi_zmod hp L1 e)
    have h2 : (addTorsion Q p e).card = p ^ (∑ k : Fin M2, min e (L2 k)) :=
      (addTorsion_card_congr e2 p e).trans (card_addTorsion_pi_zmod hp L2 e)
    have hp_eq : p ^ (∑ k : Fin M1, min e (L1 k)) = p ^ (∑ k : Fin M2, min e (L2 k)) :=
      h1.symm.trans ((htor e).trans h2)
    exact Nat.pow_right_injective hp.two_le hp_eq
  have hcnt : ∀ (M : Nat) (L : Fin M → Nat) (e : Nat), 1 ≤ e →
      ∑ k : Fin M, min e (L k) =
        (∑ k : Fin M, min (e - 1) (L k)) + ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card := by
    intro M L e he
    have hpt : ∀ k : Fin M, min e (L k) = min (e - 1) (L k) + if e ≤ L k then 1 else 0 := fun k => by
      by_cases h : e ≤ L k <;> simp [h] <;> omega
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_boole]
    simp
  have hmu : ∀ e : Nat, 1 ≤ e →
      ((Finset.univ : Finset (Fin M1)).filter (fun k => e ≤ L1 k)).card =
      ((Finset.univ : Finset (Fin M2)).filter (fun k => e ≤ L2 k)).card := fun e he => by
    have h1 := hcnt M1 L1 e he
    have h2 := hcnt M2 L2 e he
    have hs1 := hsum e
    have hs0 := hsum (e - 1)
    omega
  have hM : M1 = M2 := by
    have h1 := hmu 1 (le_refl 1)
    have hf1 : (Finset.univ : Finset (Fin M1)).filter (fun k => 1 ≤ L1 k) = Finset.univ := by
      ext k; simp [(hL1b k).1]
    have hf2 : (Finset.univ : Finset (Fin M2)).filter (fun k => 1 ≤ L2 k) = Finset.univ := by
      ext k; simp [(hL2b k).1]
    rw [hf1, hf2, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  subst hM
  have hinit : ∀ (L : Fin M1 → Nat), (∀ i j : Fin M1, i ≤ j → L j ≤ L i) →
      ∀ (t : Nat) (k : Fin M1), t ≤ L k ↔ k.val < ((Finset.univ : Finset (Fin M1)).filter (fun j => t ≤ L j)).card := by
    intro L hLd t k
    set s := (Finset.univ : Finset (Fin M1)).filter (fun j => t ≤ L j)
    have hdown : ∀ a b : Fin M1, a ≤ b → b ∈ s → a ∈ s := fun a b hab hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hb).2 (hLd a b hab)⟩
    constructor
    · intro hk
      have hsub : (Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k) ⊆ s :=
        fun j hj => hdown j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hc := Finset.card_le_card hsub
      have hcard_le : ((Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k)).card = k.val + 1 := by
        have hbi : ((Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k)).card =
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
      have hsub : s ⊆ (Finset.univ : Finset (Fin M1)).filter (fun j => j < k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hnot (Finset.mem_filter.mp (hdown k j (not_lt.mp hge) hj)).2
      have hc := Finset.card_le_card hsub
      have hcard_lt : ((Finset.univ : Finset (Fin M1)).filter (fun j => j < k)).card = k.val := by
        have hbi : ((Finset.univ : Finset (Fin M1)).filter (fun j => j < k)).card =
            (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
          intro a _
          refine ⟨⟨a.val, lt_trans a.isLt k.isLt⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.isLt
        simpa using hbi
      omega
  have hLeq : L1 = L2 := by
    funext k
    have hiff : ∀ t : Nat, 1 ≤ t → (t ≤ L1 k ↔ t ≤ L2 k) := fun t ht => by
      rw [hinit L1 hL1d t k, hinit L2 hL2d t k, hmu t ht]
    have h1 : L1 k ≤ L2 k := (hiff (L1 k) (hL1b k).1).mp (le_refl _)
    have h2 : L2 k ≤ L1 k := (hiff (L2 k) (hL2b k).1).mpr (le_refl _)
    omega
  subst hLeq
  exact ⟨e1.trans e2.symm⟩

private lemma abelian_iso_of_torsion_eq {N : Nat} (hN : 0 < N)
    {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPdvd : Fintype.card P ∣ N) (hQdvd : Fintype.card Q ∣ N)
    (htor : ∀ p ∈ N.primeFactors, ∀ e : Nat, (addTorsion P p e).card = (addTorsion Q p e).card) :
    Nonempty (P ≃+ Q) := by
  have hPkN : ∀ x : P, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hPdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hQkN : ∀ x : Q, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hQdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hmain : ∀ S : Finset Nat, (∀ p ∈ S, p.Prime) →
      ∀ (P' Q' : Type) [Fintype P'] [Fintype Q'] [AddCommGroup P'] [AddCommGroup Q'],
      (∀ x : P', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ x : Q', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ p ∈ S, ∀ e : Nat, (addTorsion P' p e).card = (addTorsion Q' p e).card) →
      Nonempty (P' ≃+ Q') := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ P' Q' _ _ _ _ hP1 hQ1 _
      simp only [Finset.prod_empty, one_nsmul] at hP1 hQ1
      haveI : Subsingleton P' := ⟨fun a b => (hP1 a).trans (hP1 b).symm⟩
      haveI : Subsingleton Q' := ⟨fun a b => (hQ1 a).trans (hQ1 b).symm⟩
      exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_add' := fun _ _ => Subsingleton.elim _ _ }⟩
    | cons p S hpS ih =>
      intro hprimes P' Q' _ _ _ _ hPk hQk ht
      have hp : p.Prime := hprimes p (Finset.mem_cons_self p S)
      have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_cons_of_mem hq)
      set M1 := p ^ N.factorization p
      set M2 := ∏ q ∈ S, q ^ N.factorization q
      have hcop : Nat.Coprime M1 M2 := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
        exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
      rw [Finset.prod_cons] at hPk hQk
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
      have h1tor : ∀ e : Nat, (addTorsion P1 p e).card = (addTorsion Q1 p e).card := fun e => by
        have hcop_pe : Nat.Coprime (p ^ e) M2 := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
        have hL : (addTorsion P' p e).card = (addTorsion P1 p e).card :=
          (addTorsion_card_congr eP p e).trans (addTorsion_prod_coprime hcop_pe hP2k)
        have hR : (addTorsion Q' p e).card = (addTorsion Q1 p e).card :=
          (addTorsion_card_congr eQ p e).trans (addTorsion_prod_coprime hcop_pe hQ2k)
        exact hL.symm.trans ((ht p (Finset.mem_cons_self p S) e).trans hR)
      have h2tor : ∀ q ∈ S, ∀ e : Nat, (addTorsion P2 q e).card = (addTorsion Q2 q e).card := fun q hq e => by
        have hcop_qe : Nat.Coprime (q ^ e) M1 :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _
            ((Nat.coprime_primes (hS_primes q hq) hp).mpr (fun h => hpS (h ▸ hq))))
        have hL : (addTorsion P' q e).card = (addTorsion P2 q e).card :=
          ((addTorsion_card_congr eP q e).trans
            (addTorsion_card_congr (AddEquiv.prodComm (M := P1) (N := P2)) q e)).trans
            (addTorsion_prod_coprime hcop_qe hP1k)
        have hR : (addTorsion Q' q e).card = (addTorsion Q2 q e).card :=
          ((addTorsion_card_congr eQ q e).trans
            (addTorsion_card_congr (AddEquiv.prodComm (M := Q1) (N := Q2)) q e)).trans
            (addTorsion_prod_coprime hcop_qe hQ1k)
        exact hL.symm.trans ((ht q (Finset.mem_cons_of_mem hq) e).trans hR)
      obtain ⟨iso1⟩ := pgroup_iso_of_torsion_eq hp hP1k hQ1k h1tor
      obtain ⟨iso2⟩ := ih hS_primes P2 Q2 hP2k hQ2k h2tor
      exact ⟨eP.trans ((AddEquiv.prodCongr iso1 iso2).trans eQ.symm)⟩
  have hprodN := prod_primeFactors_pow_eq_self hN
  exact hmain N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) P Q
    (by rwa [hprodN]) (by rwa [hprodN]) htor

private lemma abelian_p_torsion_seq {N : Nat} (hN : 0 < N)
    {A : Type} [Fintype A] [AddCommGroup A] (hAdvd : Fintype.card A ∣ N)
    {p : Nat} (hpN : p ∈ N.primeFactors) :
    ∃ (s μ : Nat → Nat),
      (∀ e : Nat, (addTorsion A p e).card = p ^ (s e)) ∧
      s 0 = 0 ∧
      (∀ e : Nat, 1 ≤ e → s e = s (e - 1) + μ e) ∧
      (∀ e1 e2 : Nat, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1) ∧
      (∀ e : Nat, N.factorization p ≤ e → s e = s (N.factorization p)) ∧
      s (N.factorization p) = (Fintype.card A).factorization p ∧
      s (N.factorization p) ≤ N.factorization p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set m := N.factorization p
  set M1 := p ^ m
  set M2 := N / M1
  have hM1dvd : M1 ∣ N := Nat.ordProj_dvd N p
  have hNsplit : M1 * M2 = N := Nat.mul_div_cancel' hM1dvd
  have hcop : Nat.Coprime M1 M2 := by
    refine Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr ?_)
    intro hpdvd
    have hsucc : p ^ (m + 1) ∣ N := by
      rw [← hNsplit, pow_succ]
      exact mul_dvd_mul_left M1 hpdvd
    have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
    omega
  have hAkill : ∀ x : A, (M1 * M2) • x = 0 := fun x => by
    rw [hNsplit]
    obtain ⟨t, ht⟩ := hAdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  obtain ⟨eA⟩ := coprime_split_equiv hcop hAkill
  set A1 := nsmulKernel A M1
  set A2 := nsmulKernel A M2
  have hA1k : ∀ x : A1, (p ^ m) • x = 0 := fun x => Subtype.ext x.2
  have hA2k : ∀ x : A2, M2 • x = 0 := fun x => Subtype.ext x.2
  obtain ⟨M, L, hLb, hLd, ⟨e1⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card A1) A1 (le_refl _) hA1k
  let s : Nat → Nat := fun e => ∑ k : Fin M, min e (L k)
  let μ : Nat → Nat := fun e => ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card
  have htor : ∀ e : Nat, (addTorsion A p e).card = p ^ (s e) := fun e => by
    have hcop_pe : Nat.Coprime (p ^ e) M2 := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr (by
      intro hpdvd
      have hsucc : p ^ (m + 1) ∣ N := by rw [← hNsplit, pow_succ]; exact mul_dvd_mul_left M1 hpdvd
      have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
      omega))
    calc (addTorsion A p e).card
        = (addTorsion (A1 × A2) p e).card := addTorsion_card_congr eA p e
      _ = (addTorsion A1 p e).card := addTorsion_prod_coprime hcop_pe hA2k
      _ = (addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e).card := addTorsion_card_congr e1 p e
      _ = p ^ (s e) := card_addTorsion_pi_zmod hp L e
  have hs0 : s 0 = 0 := by simp [s]
  have hstep : ∀ e : Nat, 1 ≤ e → s e = s (e - 1) + μ e := fun e he => by
    dsimp only [s, μ]
    have hpt : ∀ k : Fin M, min e (L k) = min (e - 1) (L k) + if e ≤ L k then 1 else 0 := fun k => by
      by_cases h : e ≤ L k <;> simp [h] <;> omega
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_boole]
    simp
  have hanti : ∀ e1 e2 : Nat, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1 := fun e1 e2 _ hle =>
    Finset.card_le_card (fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp hk).2⟩)
  have hflat : ∀ e : Nat, m ≤ e → s e = s m := fun e he => by
    dsimp only [s]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk := (hLb k).2
    omega
  have hcardA1 : Fintype.card A1 = p ^ (s m) := by
    have h1 : Fintype.card A1 = (addTorsion A1 p m).card := by
      have hall : addTorsion A1 p m = Finset.univ := by
        ext x; simp [addTorsion, hA1k x]
      rw [hall, Finset.card_univ]
    rw [h1, addTorsion_card_congr e1 p m, card_addTorsion_pi_zmod hp L m]
  have hcopA2 : Nat.Coprime p (Fintype.card A2) := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hpnot : ¬ p ∣ Fintype.card A2 := by
      intro hpdvd
      obtain ⟨x, hxord⟩ := exists_prime_addOrderOf_dvd_card p hpdvd
      have hx_p : p • x = 0 := by rw [← hxord]; exact addOrderOf_nsmul_eq_zero x
      have hx_M2 : M2 • x = 0 := hA2k x
      have hcop_pM2 : Nat.Coprime p M2 := by
        refine hp.coprime_iff_not_dvd.mpr (fun hdv => ?_)
        have hsucc : p ^ (m + 1) ∣ N := by rw [← hNsplit, pow_succ]; exact mul_dvd_mul_left M1 hdv
        have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
        omega
      have hx0 : x = 0 := coprime_nsmul_eq_zero hcop_pM2 hx_p hx_M2
      rw [hx0, addOrderOf_zero] at hxord
      exact hp.ne_one hxord.symm
    exact hp.coprime_iff_not_dvd.mpr hpnot
  have hcardA : Fintype.card A = p ^ (s m) * Fintype.card A2 := by
    rw [Fintype.card_congr eA.toEquiv, Fintype.card_prod, hcardA1]
  have hfact : s m = (Fintype.card A).factorization p := by
    have hA2pos : 0 < Fintype.card A2 := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [hcardA, Nat.factorization_mul (ne_of_gt (pow_pos hp.pos _)) (ne_of_gt hA2pos),
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
    have h0 : (Fintype.card A2).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcopA2)
    omega
  have hle_m : s m ≤ m := by
    rw [hfact]
    exact (Nat.factorization_le_iff_dvd (ne_of_gt (Fintype.card_pos_iff.mpr ⟨0⟩)) (ne_of_gt hN)).mpr hAdvd p
  exact ⟨s, μ, htor, hs0, hstep, hanti, hflat, hfact, hle_m⟩

private lemma pow_sub_pow_eq {p x1 y1 x2 y2 : Nat} (hp : 2 ≤ p)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (heq : p ^ y1 - p ^ x1 = p ^ y2 - p ^ x2) :
    (x1 = y1 ∧ x2 = y2) ∨ (x1 = x2 ∧ y1 = y2) := by
  have hp1 : 1 < p := by omega
  by_cases h1eq : x1 = y1
  · left
    refine ⟨h1eq, ?_⟩
    rw [h1eq, Nat.sub_self] at heq
    have hle : p ^ y2 ≤ p ^ x2 := Nat.sub_eq_zero_iff_le.mp heq.symm
    have hyx : y2 ≤ x2 := (Nat.pow_le_pow_iff_right hp1).mp hle
    omega
  · right
    have h1lt : x1 < y1 := by omega
    have hpos : 0 < p ^ y1 - p ^ x1 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp1 h1lt)
    have h2lt : x2 < y2 := by
      by_contra hge
      have : x2 = y2 := by omega
      rw [this, Nat.sub_self] at heq; omega
    have hx_eq : x1 = x2 := by
      rcases lt_trichotomy x1 x2 with hlt | heqx | hgt
      · exfalso
        have hd1 : p ^ (x1 + 1) ∣ p ^ y1 := Nat.pow_dvd_pow p (by omega)
        have hd2 : p ^ (x1 + 1) ∣ p ^ y2 := Nat.pow_dvd_pow p (by omega)
        have hd3 : p ^ (x1 + 1) ∣ p ^ x2 := Nat.pow_dvd_pow p (by omega)
        have hddiff : p ^ (x1 + 1) ∣ p ^ y2 - p ^ x2 := Nat.dvd_sub hd2 hd3
        rw [← heq] at hddiff
        have hsum : p ^ x1 + (p ^ y1 - p ^ x1) = p ^ y1 :=
          Nat.add_sub_cancel' (Nat.pow_le_pow_right (by omega) h1)
        have hdx1 : p ^ (x1 + 1) ∣ p ^ x1 := (Nat.dvd_add_left hddiff).mp (by rwa [hsum])
        have hle := Nat.le_of_dvd (pow_pos (by omega) x1) hdx1
        have hltp := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self x1)
        exact absurd hle (not_le_of_gt hltp)
      · exact heqx
      · exfalso
        have hd1 : p ^ (x2 + 1) ∣ p ^ y2 := Nat.pow_dvd_pow p (by omega)
        have hd2 : p ^ (x2 + 1) ∣ p ^ y1 := Nat.pow_dvd_pow p (by omega)
        have hd3 : p ^ (x2 + 1) ∣ p ^ x1 := Nat.pow_dvd_pow p (by omega)
        have hddiff : p ^ (x2 + 1) ∣ p ^ y1 - p ^ x1 := Nat.dvd_sub hd2 hd3
        rw [heq] at hddiff
        have hsum : p ^ x2 + (p ^ y2 - p ^ x2) = p ^ y2 :=
          Nat.add_sub_cancel' (Nat.pow_le_pow_right (by omega) h2)
        have hdx2 : p ^ (x2 + 1) ∣ p ^ x2 := (Nat.dvd_add_left hddiff).mp (by rwa [hsum])
        have hle := Nat.le_of_dvd (pow_pos (by omega) x2) hdx2
        have hltp := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self x2)
        exact absurd hle (not_le_of_gt hltp)
    refine ⟨hx_eq, ?_⟩
    subst hx_eq
    have hpy : p ^ y1 = p ^ y2 := by
      have ha1 := Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) h1)
      have ha2 := Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) h2)
      omega
    exact Nat.pow_right_injective hp hpy

private lemma seq_eq_of_even_diff_eq {p m : Nat} (hp : 2 ≤ p)
    {s1 μ1 s2 μ2 : Nat → Nat}
    (hs10 : s1 0 = 0) (hs20 : s2 0 = 0)
    (hstep1 : ∀ e, 1 ≤ e → s1 e = s1 (e - 1) + μ1 e)
    (hstep2 : ∀ e, 1 ≤ e → s2 e = s2 (e - 1) + μ2 e)
    (hanti1 : ∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ1 e2 ≤ μ1 e1)
    (hanti2 : ∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ2 e2 ≤ μ2 e1)
    (hflat1 : ∀ e, m ≤ e → s1 e = s1 m)
    (hflat2 : ∀ e, m ≤ e → s2 e = s2 m)
    (hm_eq : s1 m = s2 m) (hm_le : s1 m ≤ m)
    (heven : ∀ j < (m + 2) / 4,
      p ^ s1 (2 * (j + 1)) - p ^ s1 (2 * (j + 1) - 1) =
      p ^ s2 (2 * (j + 1)) - p ^ s2 (2 * (j + 1) - 1)) :
    ∀ e : Nat, s1 e = s2 e := by
  set t := (m + 2) / 4
  have hmono : ∀ (s μ : Nat → Nat), (∀ e, 1 ≤ e → s e = s (e - 1) + μ e) →
      ∀ a b, a ≤ b → s a ≤ s b := fun s μ hst a b hab => by
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have h1 := hst (b + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have h2 := ih (by omega)
        omega
  have hconst_of_zero : ∀ (s μ : Nat → Nat),
      (∀ e, 1 ≤ e → s e = s (e - 1) + μ e) →
      (∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1) →
      ∀ e0 : Nat, 1 ≤ e0 → μ e0 = 0 → ∀ d : Nat, s (e0 - 1 + d) = s (e0 - 1) := by
    intro s μ hst hant e0 he0 h0 d
    induction d with
    | zero => simp
    | succ d ih =>
      have hmu_d : μ (e0 - 1 + (d + 1)) = 0 := by
        have := hant e0 (e0 - 1 + (d + 1)) he0 (by omega)
        omega
      have hst_d := hst (e0 - 1 + (d + 1)) (by omega)
      have hsub : e0 - 1 + (d + 1) - 1 = e0 - 1 + d := by omega
      rw [hsub, ih, hmu_d, add_zero] at hst_d
      exact hst_d
  have hle2t : ∀ r, r ≤ 2 * t → s1 r = s2 r := by
    intro r hr
    by_cases hr0 : r = 0
    · rw [hr0, hs10, hs20]
    · let j := (r - 1) / 2
      have hj : j < t := by omega
      let e := 2 * (j + 1)
      have he1 : 1 ≤ e := by omega
      have hem : e ≤ m := by
        have h1 : 4 * (j + 1) ≤ m + 2 := by omega
        omega
      have hd := heven j hj
      have h1le : s1 (e - 1) ≤ s1 e := hmono s1 μ1 hstep1 _ _ (by omega)
      have h2le : s2 (e - 1) ≤ s2 e := hmono s2 μ2 hstep2 _ _ (by omega)
      have hpair : s1 (e - 1) = s2 (e - 1) ∧ s1 e = s2 e := by
        rcases pow_sub_pow_eq hp h1le h2le hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hmu1 : μ1 e = 0 := by have := hstep1 e he1; omega
          have hmu2 : μ2 e = 0 := by have := hstep2 e he1; omega
          have h1m : s1 m = s1 (e - 1) := by
            have := hconst_of_zero s1 μ1 hstep1 hanti1 e he1 hmu1 (m - (e - 1))
            rwa [Nat.add_sub_cancel' (by omega)] at this
          have h2m : s2 m = s2 (e - 1) := by
            have := hconst_of_zero s2 μ2 hstep2 hanti2 e he1 hmu2 (m - (e - 1))
            rwa [Nat.add_sub_cancel' (by omega)] at this
          omega
        · exact ⟨ha, hb⟩
      have hrcase : r = e - 1 ∨ r = e := by omega
      rcases hrcase with hr1 | hr2
      · rw [hr1]; exact hpair.1
      · rw [hr2]; exact hpair.2
  have hm_ub : m ≤ 4 * t + 1 := by omega
  by_cases ht0 : t = 0
  · intro e
    by_cases he0 : e = 0
    · rw [he0, hs10, hs20]
    · have hm1 : m ≤ e := by omega
      rw [hflat1 e hm1, hflat2 e hm1, hm_eq]
  · have ht1 : 1 ≤ t := by omega
    have h2tm : 2 * t ≤ m := by omega
    have hs2t : s1 (2 * t) = s2 (2 * t) := hle2t (2 * t) (le_refl _)
    have hmu2t : μ1 (2 * t) = μ2 (2 * t) := by
      have h1 := hstep1 (2 * t) (by omega)
      have h2 := hstep2 (2 * t) (by omega)
      have hp1 := hle2t (2 * t - 1) (by omega)
      omega
    set R := s1 m - s1 (2 * t)
    have hR2 : s2 m - s2 (2 * t) = R := by omega
    have hs2t_le_m : s1 (2 * t) ≤ s1 m := hmono s1 μ1 hstep1 _ _ h2tm
    by_cases hge2 : 2 ≤ μ1 (2 * t)
    · have h4t : 4 * t ≤ s1 (2 * t) := by
        have hlin : ∀ k, k ≤ 2 * t → 2 * k ≤ s1 k := by
          intro k hk
          induction k with
          | zero => simp [hs10]
          | succ k ih =>
            have h1 := hstep1 (k + 1) (by omega)
            simp only [Nat.add_sub_cancel] at h1
            have h2 := hanti1 (k + 1) (2 * t) (by omega) (by omega)
            have h3 := ih (by omega)
            omega
        have := hlin (2 * t) (le_refl _)
        omega
      have hRle1 : R ≤ 1 := by omega
      intro e
      by_cases he : e ≤ 2 * t
      · exact hle2t e he
      · by_cases hR0 : R = 0
        · have h1eq : s1 e = s1 m := by
            have hlo : s1 m ≤ s1 e := by
              have := hmono s1 μ1 hstep1 (2 * t) e (by omega); omega
            have hhi : s1 e ≤ s1 m := by
              by_cases hem : e ≤ m
              · exact hmono s1 μ1 hstep1 e m hem
              · rw [hflat1 e (by omega)]
            omega
          have h2eq : s2 e = s2 m := by
            have hlo : s2 m ≤ s2 e := by
              have := hmono s2 μ2 hstep2 (2 * t) e (by omega); omega
            have hhi : s2 e ≤ s2 m := by
              by_cases hem : e ≤ m
              · exact hmono s2 μ2 hstep2 e m hem
              · rw [hflat2 e (by omega)]
            omega
          omega
        · have hR1 : R = 1 := by omega
          have hstep_one : ∀ (s μ : Nat → Nat),
              (∀ i, 1 ≤ i → s i = s (i - 1) + μ i) →
              (∀ i1 i2, 1 ≤ i1 → i1 ≤ i2 → μ i2 ≤ μ i1) →
              (∀ i, m ≤ i → s i = s m) →
              s m = s (2 * t) + 1 →
              ∀ i, 2 * t < i → s i = s m := by
            intro s μ hst hant hfl hsm i hi
            have hmu_pos : 0 < μ (2 * t + 1) := by
              by_contra h0
              have hm0 : μ (2 * t + 1) = 0 := by omega
              have := hconst_of_zero s μ hst hant (2 * t + 1) (by omega) hm0 (m - 2 * t)
              have hsub : 2 * t + 1 - 1 + (m - 2 * t) = m := by omega
              have hsub2 : 2 * t + 1 - 1 = 2 * t := by omega
              rw [hsub, hsub2] at this
              omega
            have hs_next : s (2 * t + 1) = s m := by
              have h1 := hst (2 * t + 1) (by omega)
              simp only [Nat.add_sub_cancel] at h1
              have hle : s (2 * t + 1) ≤ s m := by
                by_cases h2m : 2 * t + 1 ≤ m
                · exact hmono s μ hst _ _ h2m
                · rw [hfl (2 * t + 1) (by omega)]
              omega
            have hlo : s m ≤ s i := by
              rw [← hs_next]; exact hmono s μ hst (2 * t + 1) i (by omega)
            have hhi : s i ≤ s m := by
              by_cases him : i ≤ m
              · exact hmono s μ hst i m him
              · rw [hfl i (by omega)]
            omega
          rw [hstep_one s1 μ1 hstep1 hanti1 hflat1 (by omega) e (by omega),
              hstep_one s2 μ2 hstep2 hanti2 hflat2 (by omega) e (by omega), hm_eq]
    · have htail_eq : ∀ (s μ : Nat → Nat),
          (∀ i, 1 ≤ i → s i = s (i - 1) + μ i) →
          (∀ i1 i2, 1 ≤ i1 → i1 ≤ i2 → μ i2 ≤ μ i1) →
          (∀ i, m ≤ i → s i = s m) →
          μ (2 * t) ≤ 1 → s m = s (2 * t) + R →
          ∀ d : Nat, s (2 * t + d) = s (2 * t) + min d R := by
        intro s μ hst hant hfl hmu1 hsm d
        have hmu_char : ∀ j : Nat, 1 ≤ j → μ (2 * t + j) = if j ≤ R then 1 else 0 := by
          intro j hj
          have hle1 : μ (2 * t + j) ≤ 1 := le_trans (hant (2 * t) (2 * t + j) (by omega) (by omega)) hmu1
          by_cases hjR : j ≤ R
          · rw [if_pos hjR]
            by_contra hne1
            have hm0 : μ (2 * t + j) = 0 := by omega
            have hsum_ub : ∀ k : Nat, s (2 * t + k) ≤ s (2 * t) + k := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                have h1 := hst (2 * t + (k + 1)) (by omega)
                have h2 : μ (2 * t + (k + 1)) ≤ 1 :=
                  le_trans (hant (2 * t) (2 * t + (k + 1)) (by omega) (by omega)) hmu1
                have hsub : 2 * t + (k + 1) - 1 = 2 * t + k := by omega
                rw [hsub] at h1; omega
            have hflat_j : s (2 * t + j - 1 + (m + j)) = s (2 * t + j - 1) :=
              hconst_of_zero s μ hst hant (2 * t + j) (by omega) hm0 (m + j)
            have hbig : s (2 * t + j - 1 + (m + j)) = s m := hfl _ (by omega)
            have hub := hsum_ub (j - 1)
            have hsub : 2 * t + j - 1 = 2 * t + (j - 1) := by omega
            rw [hbig, hsub] at hflat_j
            omega
          · rw [if_neg hjR]
            by_contra hne0
            have hm1 : μ (2 * t + j) = 1 := by omega
            have hsum_lb : ∀ k : Nat, k ≤ j → s (2 * t) + k ≤ s (2 * t + k) := by
              intro k hk
              induction k with
              | zero => simp
              | succ k ih =>
                have h1 := hst (2 * t + (k + 1)) (by omega)
                have h2 : 1 ≤ μ (2 * t + (k + 1)) := by
                  have := hant (2 * t + (k + 1)) (2 * t + j) (by omega) (by omega); omega
                have hsub : 2 * t + (k + 1) - 1 = 2 * t + k := by omega
                rw [hsub] at h1; have := ih (by omega); omega
            have hlb := hsum_lb j (le_refl j)
            have hub : s (2 * t + j) ≤ s m := by
              by_cases hjm : 2 * t + j ≤ m
              · exact hmono s μ hst _ _ hjm
              · rw [hfl (2 * t + j) (by omega)]
            omega
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 := hst (2 * t + (d + 1)) (by omega)
          have hsub : 2 * t + (d + 1) - 1 = 2 * t + d := by omega
          rw [hsub, ih, hmu_char (d + 1) (by omega)] at h1
          by_cases hle : d + 1 ≤ R <;> simp [hle] at h1 ⊢ <;> omega
      intro e
      by_cases he : e ≤ 2 * t
      · exact hle2t e he
      · have h1 := htail_eq s1 μ1 hstep1 hanti1 hflat1 (by omega) (by omega) (e - 2 * t)
        have h2 := htail_eq s2 μ2 hstep2 hanti2 hflat2 (by omega) (by omega) (e - 2 * t)
        have hadd : 2 * t + (e - 2 * t) = e := by omega
        rw [hadd] at h1 h2
        omega

private lemma realize_trivial {n : Nat} (hn : 3 ≤ n) :
    ∃ z : Pair n, isPiece z ∧ (symSet z).card = 1 ∧ (∃ g ∈ symSet z, orderOf g = (symSet z).card) := by
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let w1 : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let w2 : Equiv.Perm (Fin n) :=
    { toFun := fun x => ⟨(x.val + 1) % n, Nat.mod_lt _ hn0⟩
      invFun := fun x => ⟨(x.val + n - 1) % n, Nat.mod_lt _ hn0⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp only
        have hx := x.isLt
        by_cases h : x.val + 1 < n
        · rw [Nat.mod_eq_of_lt h]
          have h1 : x.val + 1 + n - 1 = x.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have hx1 : x.val = n - 1 := by omega
          have h1 : x.val + 1 = n := by omega
          rw [h1, Nat.mod_self]
          have h2 : 0 + n - 1 = n - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega), hx1]
      right_inv := fun x => by
        apply Fin.ext; dsimp only
        have hx := x.isLt
        by_cases h0 : x.val = 0
        · rw [h0]
          have h1 : (0 + n - 1) % n = n - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : n - 1 + 1 = n := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (x.val + n - 1) % n = x.val - 1 := by
            rw [show x.val + n - 1 = (x.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx] }
  let z : Pair n := (w1, w2)
  have hw2_pow : ∀ k : Nat, (w2^[k]) i0 = ⟨k % n, Nat.mod_lt _ hn0⟩ := fun k => by
    induction k with
    | zero => apply Fin.ext; simp [i0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Fin.ext
      change (k % n + 1) % n = (k + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hpiece : isPiece z := by
    let R : Fin n → Fin n → Prop := fun v u => z.1 v = u ∨ z.1 u = v ∨ z.2 v = u ∨ z.2 u = v
    have hreach : ∀ k : Nat, Relation.ReflTransGen R i0 ((w2^[k]) i0) := fun k => by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (Or.inr (Or.inr (Or.inl rfl)))
    have hfrom0 : ∀ y : Fin n, Relation.ReflTransGen R i0 y := fun y => by
      have h1 := hreach y.val
      rw [hw2_pow, show (⟨y.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = y from Fin.ext (Nat.mod_eq_of_lt y.isLt)] at h1
      exact h1
    have hsym : ∀ x y : Fin n, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        have hstep' : R c b := by
          rcases hstep with h1 | h1 | h2 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr h2))
          · exact Or.inr (Or.inr (Or.inl h2))
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep') ih
    intro x y
    exact Relation.ReflTransGen.trans (hsym i0 x (hfrom0 x)) (hfrom0 y)
  have hsym_eq : symSet z = {1} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      have hcomm := (Finset.mem_filter.mp hg).2
      have hpow : ∀ k : Nat, g ((w2^[k]) i0) = (w2^[k]) (g i0) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hcomm _).2, ih]
      have hg_shift : ∀ x : Fin n, (g x).val = ((g i0).val + x.val) % n := by
        intro x
        have h1 := hpow x.val
        rw [hw2_pow, show (⟨x.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at h1
        have hw2_any : ∀ (k : Nat) (u : Fin n), ((w2^[k]) u).val = (u.val + k) % n := fun k u => by
          induction k with
          | zero => simp [Nat.mod_eq_of_lt u.isLt]
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            change (((w2^[k]) u).val + 1) % n = (u.val + (k + 1)) % n
            rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h1, hw2_any]
      set c := (g i0).val
      have hc_lt : c < n := (g i0).isLt
      have hc0 : c = 0 := by
        by_contra hc_ne
        have hsw0 : w1 (g i0) = g i1 := by
          have := (hcomm i0).1
          simpa [z, w1] using this.symm
        have hgi1 : (g i1).val = (c + 1) % n := by simpa [i1] using hg_shift i1
        have hgi0_ne_i0 : g i0 ≠ i0 := fun h => hc_ne (congrArg Fin.val h)
        by_cases hgi0_i1 : g i0 = i1
        · have hc1 : c = 1 := congrArg Fin.val hgi0_i1
          have hL : w1 (g i0) = i0 := by rw [hgi0_i1]; simp [w1]
          have hR : (g i1).val = 2 := by rw [hgi1, hc1, Nat.mod_eq_of_lt (by omega)]
          have h02 := congrArg Fin.val (hL.symm.trans hsw0)
          simp only [i0, hR] at h02
          omega
        · have hL : w1 (g i0) = g i0 := Equiv.swap_apply_of_ne_of_ne hgi0_ne_i0 hgi0_i1
          have hgi_eq : g i0 = g i1 := hL.symm.trans hsw0
          have hi01 : i0 = i1 := g.injective hgi_eq
          have := congrArg Fin.val hi01
          simp [i0, i1] at this
      have hfix0 : g i0 = i0 := Fin.ext hc0
      exact sym_free_of_piece hpiece hg hfix0
    · rintro rfl; exact one_mem_symSet z
  refine ⟨z, hpiece, by rw [hsym_eq, Finset.card_singleton], 1, one_mem_symSet z, ?_⟩
  rw [hsym_eq, Finset.card_singleton, orderOf_one]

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

private lemma torsionCard_of_realize_prod {n a b : Nat} {w : Pair n}
    [NeZero a] [NeZero b]
    (iso : symSubgroup w ≃* Multiplicative (ZMod a × ZMod b)) (p e : Nat) :
    torsionCard (symSet w) p e = (addTorsion (ZMod a) p e).card * (addTorsion (ZMod b) p e).card := by
  rw [← Finset.card_product]
  unfold torsionCard
  refine Finset.card_bij (fun g hg => Multiplicative.toAdd (iso ⟨g, (Finset.mem_filter.mp hg).1⟩)) ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
    have hsub : (⟨g, hgW⟩ : symSubgroup w) ^ (p ^ e) = 1 := Subtype.ext hgpow
    have him : (iso ⟨g, hgW⟩) ^ (p ^ e) = 1 := by rw [← map_pow, hsub, map_one]
    have hadd : (p ^ e) • Multiplicative.toAdd (iso ⟨g, hgW⟩) = 0 := by
      have := congrArg Multiplicative.toAdd him
      simpa using this
    exact Finset.mem_product.mpr ⟨mem_addTorsion.mpr (congrArg Prod.fst hadd),
                                  mem_addTorsion.mpr (congrArg Prod.snd hadd)⟩
  · intro g1 hg1 g2 hg2 hEq
    have h1 := iso.injective (Multiplicative.toAdd.injective hEq)
    exact congrArg Subtype.val h1
  · intro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx' : (p ^ e) • x = 0 := mem_addTorsion.mp hx
    have hy' : (p ^ e) • y = 0 := mem_addTorsion.mp hy
    let gsub : symSubgroup w := iso.symm (Multiplicative.ofAdd (x, y))
    refine ⟨gsub.1, Finset.mem_filter.mpr ⟨gsub.2, ?_⟩, ?_⟩
    · have h1 : (Multiplicative.ofAdd (x, y)) ^ (p ^ e) = 1 := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.smul_mk]
        exact Prod.ext hx' hy'
      have h2 : gsub ^ (p ^ e) = 1 := by
        dsimp only [gsub]; rw [← map_pow, h1, map_one]
      exact congrArg Subtype.val h2
    · change Multiplicative.toAdd (iso gsub) = (x, y)
      simp [gsub]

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


private def decodePair (p a_p diff : Nat) : Nat × Nat :=
  if diff = 0 then (a_p, a_p)
  else
    let x := diff.factorization p
    let y := x + Nat.log p (diff / p ^ x + 1)
    (x, y)

private lemma decodePair_spec {p a_p x y : Nat} (hp : p.Prime) (hxy : x ≤ y)
    (heq_ap : x = y → x = a_p) :
    decodePair p a_p (p ^ y - p ^ x) = (x, y) := by
  unfold decodePair
  by_cases h0 : x = y
  · have hdiff : p ^ y - p ^ x = 0 := by rw [h0, Nat.sub_self]
    rw [if_pos hdiff, ← h0, heq_ap h0]
  · have hlt : x < y := by omega
    have hdiff_pos : 0 < p ^ y - p ^ x := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)
    rw [if_neg (ne_of_gt hdiff_pos)]
    have hfac : p ^ y - p ^ x = p ^ x * (p ^ (y - x) - 1) := by
      have h1 : p ^ y = p ^ x * p ^ (y - x) := by rw [← pow_add, Nat.add_sub_cancel' hxy]
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
    have hsub_pos : 0 < p ^ (y - x) - 1 := by
      have hgt1 : 1 < p ^ (y - x) := Nat.one_lt_pow (by omega) hp.one_lt
      omega
    have hnotdvd : ¬ p ∣ (p ^ (y - x) - 1) := by
      intro hd
      have hdpow : p ∣ p ^ (y - x) := dvd_pow_self p (by omega)
      have hsum : (p ^ (y - x) - 1) + 1 = p ^ (y - x) := Nat.sub_add_cancel (by omega)
      have hd1 : p ∣ 1 := (Nat.dvd_add_right hd).mp (by rwa [hsum])
      exact hp.not_dvd_one hd1
    have hvalx : (p ^ y - p ^ x).factorization p = x := by
      rw [hfac, Nat.factorization_mul (ne_of_gt (pow_pos hp.pos x)) (ne_of_gt hsub_pos),
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
    dsimp only
    rw [hvalx, hfac, Nat.mul_div_cancel_left _ (pow_pos hp.pos x),
        Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), Nat.log_pow hp.one_lt,
        Nat.add_sub_cancel' hxy]

private structure Iv where
  L : Nat
  R : Nat
  sL : Nat
  sR : Nat
  hTop : Nat
  hBot : Nat

private def ivDelta (I : Iv) : Nat := (I.sR - I.sL) - (I.R - I.L) * I.hBot

private def ivPot (I : Iv) : Nat := I.hTop - I.hBot - 1

private def stackPot (st : List Iv) : Nat := (st.map ivPot).sum

private def isUnresolved (I : Iv) : Bool :=
  decide (I.L < I.R ∧ I.hBot + 2 ≤ I.hTop ∧ 0 < ivDelta I ∧ ivDelta I < (I.hTop - I.hBot) * (I.R - I.L - 1))

private def pushIv (I : Iv) (st : List Iv) : List Iv :=
  if isUnresolved I then I :: st else st

private lemma sum_mu_eq {s μ : Nat → Nat} (hstep : ∀ e, 1 ≤ e → s e = s (e - 1) + μ e)
    {a b : Nat} (hab : a ≤ b) :
    s b = s a + ∑ j ∈ Finset.Icc (a + 1) b, μ j := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have h1 := ih (by omega)
      have h2 := hstep (b + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : b + 1 ∉ Finset.Icc (a + 1) b := by simp
      rw [hIcc, Finset.sum_insert hnotmem, h2, h1]
      omega

private lemma ivDelta_eq_sum {s μ : Nat → Nat}
    (hstep : ∀ e, 1 ≤ e → s e = s (e - 1) + μ e)
    (hanti : ∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1)
    {I : Iv} (hL1 : 1 ≤ I.L) (hLR : I.L < I.R)
    (hsL : s I.L = I.sL) (hsR : s I.R = I.sR) (hBot : μ I.R = I.hBot) :
    ivDelta I = ∑ j ∈ Finset.Icc (I.L + 1) (I.R - 1), (μ j - I.hBot) := by
  have hsum : I.sR = I.sL + ∑ j ∈ Finset.Icc (I.L + 1) I.R, μ j := by
    rw [← hsL, ← hsR]; exact sum_mu_eq hstep (le_of_lt hLR)
  have hge : ∀ j ∈ Finset.Icc (I.L + 1) I.R, I.hBot ≤ μ j := fun j hj => by
    have := Finset.mem_Icc.mp hj
    rw [← hBot]; exact hanti j I.R (by omega) this.2
  have hsplit : ∑ j ∈ Finset.Icc (I.L + 1) I.R, μ j =
      (∑ j ∈ Finset.Icc (I.L + 1) I.R, (μ j - I.hBot)) + (I.R - I.L) * I.hBot := by
    have hpt : ∀ j ∈ Finset.Icc (I.L + 1) I.R, μ j = (μ j - I.hBot) + I.hBot :=
      fun j hj => (Nat.sub_add_cancel (hge j hj)).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hc : I.R + 1 - (I.L + 1) = I.R - I.L := by omega
    rw [hc]
  have hpeel : Finset.Icc (I.L + 1) I.R = insert I.R (Finset.Icc (I.L + 1) (I.R - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : I.R ∉ Finset.Icc (I.L + 1) (I.R - 1) := by simp; omega
  unfold ivDelta
  rw [hsum, Nat.add_sub_cancel_left, hsplit, Nat.add_sub_cancel, hpeel,
      Finset.sum_insert hnotmem, hBot, Nat.sub_self, zero_add]

private lemma resolved_interval_eq {s1 μ1 s2 μ2 : Nat → Nat}
    (hstep1 : ∀ e, 1 ≤ e → s1 e = s1 (e - 1) + μ1 e)
    (hstep2 : ∀ e, 1 ≤ e → s2 e = s2 (e - 1) + μ2 e)
    (hanti1 : ∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ1 e2 ≤ μ1 e1)
    (hanti2 : ∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ2 e2 ≤ μ2 e1)
    {I : Iv} (hL1 : 1 ≤ I.L) (hLR : I.L < I.R)
    (hsL1 : s1 I.L = I.sL) (hsR1 : s1 I.R = I.sR) (hTop1 : μ1 I.L = I.hTop) (hBot1 : μ1 I.R = I.hBot)
    (hsL2 : s2 I.L = I.sL) (hsR2 : s2 I.R = I.sR) (hTop2 : μ2 I.L = I.hTop) (hBot2 : μ2 I.R = I.hBot)
    (hres : isUnresolved I = false) :
    ∀ r, I.L ≤ r → r ≤ I.R → s1 r = s2 r := by
  have hd1 := ivDelta_eq_sum hstep1 hanti1 hL1 hLR hsL1 hsR1 hBot1
  have hd2 := ivDelta_eq_sum hstep2 hanti2 hL1 hLR hsL2 hsR2 hBot2
  have hbot_le_top : I.hBot ≤ I.hTop := by rw [← hTop1, ← hBot1]; exact hanti1 I.L I.R hL1 (le_of_lt hLR)
  have hμ_eq : ∀ j ∈ Finset.Icc (I.L + 1) I.R, μ1 j = μ2 j := by
    have hnot : ¬(I.L < I.R ∧ I.hBot + 2 ≤ I.hTop ∧ 0 < ivDelta I ∧ ivDelta I < (I.hTop - I.hBot) * (I.R - I.L - 1)) := by
      simpa [isUnresolved] using hres
    have hcase : I.hTop ≤ I.hBot + 1 ∨ ivDelta I = 0 ∨ (I.hTop - I.hBot) * (I.R - I.L - 1) ≤ ivDelta I := by
      by_contra h
      push Not at h
      exact hnot ⟨hLR, by omega, by omega, by omega⟩
    have hbound1 : ∀ j ∈ Finset.Icc (I.L + 1) I.R, I.hBot ≤ μ1 j ∧ μ1 j ≤ I.hTop := fun j hj => by
      have := Finset.mem_Icc.mp hj
      exact ⟨by rw [← hBot1]; exact hanti1 j I.R (by omega) this.2,
             by rw [← hTop1]; exact hanti1 I.L j hL1 (by omega)⟩
    have hbound2 : ∀ j ∈ Finset.Icc (I.L + 1) I.R, I.hBot ≤ μ2 j ∧ μ2 j ≤ I.hTop := fun j hj => by
      have := Finset.mem_Icc.mp hj
      exact ⟨by rw [← hBot2]; exact hanti2 j I.R (by omega) this.2,
             by rw [← hTop2]; exact hanti2 I.L j hL1 (by omega)⟩
    intro j hj
    by_cases hjR : j = I.R
    · rw [hjR, hBot1, hBot2]
    · have hj' : j ∈ Finset.Icc (I.L + 1) (I.R - 1) := by
        have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      rcases hcase with hgap | hd0 | hdmax
      · by_cases heq : I.hTop = I.hBot
        · have b1 := hbound1 j hj; have b2 := hbound2 j hj; omega
        · have htop1 : I.hTop = I.hBot + 1 := by omega
          have hchar : ∀ (μ : Nat → Nat),
              (∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1) →
              (∀ x ∈ Finset.Icc (I.L + 1) I.R, I.hBot ≤ μ x ∧ μ x ≤ I.hTop) →
              ivDelta I = ∑ x ∈ Finset.Icc (I.L + 1) (I.R - 1), (μ x - I.hBot) →
              μ j = I.hBot + if j - I.L ≤ ivDelta I then 1 else 0 := by
            intro μ hant hbd hds
            have hle1 : ∀ x ∈ Finset.Icc (I.L + 1) (I.R - 1), μ x - I.hBot ≤ 1 := fun x hx => by
              have := hbd x (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩)
              omega
            have hjbd := hbd j hj
            by_cases hjD : j - I.L ≤ ivDelta I
            · rw [if_pos hjD]
              by_contra hne
              have h0 : μ j - I.hBot = 0 := by omega
              have hzero : ∀ x ∈ Finset.Icc j (I.R - 1), μ x - I.hBot = 0 := fun x hx => by
                have hxI := Finset.mem_Icc.mp hx
                have hle := hant j x (by have := (Finset.mem_Icc.mp hj).1; omega) hxI.1
                have hxb := hbd x (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by omega⟩)
                omega
              have hsub : Finset.Icc (I.L + 1) (I.R - 1) =
                  Finset.Icc (I.L + 1) (j - 1) ∪ Finset.Icc j (I.R - 1) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union]
                have := Finset.mem_Icc.mp hj'; omega
              have hdisj : Disjoint (Finset.Icc (I.L + 1) (j - 1)) (Finset.Icc j (I.R - 1)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hx2; omega
              rw [hsub, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, add_zero] at hds
              have hub : ∑ x ∈ Finset.Icc (I.L + 1) (j - 1), (μ x - I.hBot) ≤
                  ∑ _x ∈ Finset.Icc (I.L + 1) (j - 1), 1 :=
                Finset.sum_le_sum (fun x hx => hle1 x (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; have := (Finset.mem_Icc.mp hj').2; omega⟩))
              simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hub
              have := Finset.mem_Icc.mp hj'
              omega
            · rw [if_neg hjD, add_zero]
              by_contra hne
              have h1 : 1 ≤ μ j - I.hBot := by omega
              have hone : ∀ x ∈ Finset.Icc (I.L + 1) j, 1 ≤ μ x - I.hBot := fun x hx => by
                have hxI := Finset.mem_Icc.mp hx
                have hle := hant x j (by omega) hxI.2
                omega
              have hsub : Finset.Icc (I.L + 1) j ⊆ Finset.Icc (I.L + 1) (I.R - 1) := fun x hx => by
                have hxj := Finset.mem_Icc.mp hx; have hjj := Finset.mem_Icc.mp hj'
                exact Finset.mem_Icc.mpr ⟨hxj.1, by omega⟩
              have hlb : ∑ x ∈ Finset.Icc (I.L + 1) j, 1 ≤ ivDelta I := by
                rw [hds]
                exact le_trans (Finset.sum_le_sum hone) (Finset.sum_le_sum_of_subset hsub)
              simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hlb
              have := Finset.mem_Icc.mp hj'
              omega
          rw [hchar μ1 hanti1 hbound1 hd1, hchar μ2 hanti2 hbound2 hd2]
      · have h1 : μ1 j - I.hBot = 0 := by
          rw [hd0] at hd1
          exact (Finset.sum_eq_zero_iff.mp hd1.symm) j hj'
        have h2 : μ2 j - I.hBot = 0 := by
          rw [hd0] at hd2
          exact (Finset.sum_eq_zero_iff.mp hd2.symm) j hj'
        have b1 := hbound1 j hj; have b2 := hbound2 j hj; omega
      · have hmax : ∀ (μ : Nat → Nat),
            (∀ x ∈ Finset.Icc (I.L + 1) I.R, I.hBot ≤ μ x ∧ μ x ≤ I.hTop) →
            ivDelta I = ∑ x ∈ Finset.Icc (I.L + 1) (I.R - 1), (μ x - I.hBot) →
            μ j = I.hTop := by
          intro μ hbd hds
          have hleD : ∀ x ∈ Finset.Icc (I.L + 1) (I.R - 1), μ x - I.hBot ≤ I.hTop - I.hBot := fun x hx => by
            have := hbd x (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩)
            omega
          have hsum_comp : (∑ x ∈ Finset.Icc (I.L + 1) (I.R - 1), ((I.hTop - I.hBot) - (μ x - I.hBot))) +
              ivDelta I = (I.hTop - I.hBot) * (I.R - I.L - 1) := by
            rw [hds, ← Finset.sum_add_distrib]
            have hpt : ∀ x ∈ Finset.Icc (I.L + 1) (I.R - 1),
                ((I.hTop - I.hBot) - (μ x - I.hBot)) + (μ x - I.hBot) = I.hTop - I.hBot :=
              fun x hx => Nat.sub_add_cancel (hleD x hx)
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
            congr 1; omega
          have hcomp0 : ∑ x ∈ Finset.Icc (I.L + 1) (I.R - 1), ((I.hTop - I.hBot) - (μ x - I.hBot)) = 0 := by
            omega
          have hj0 := (Finset.sum_eq_zero_iff.mp hcomp0) j hj'
          have b := hbd j hj; omega
        rw [hmax μ1 hbound1 hd1, hmax μ2 hbound2 hd2]
  intro r hrL hrR
  rw [sum_mu_eq hstep1 hrL, sum_mu_eq hstep2 hrL, hsL1, hsL2]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => hμ_eq j ?_)
  have := Finset.mem_Icc.mp hj
  exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hrR⟩

private structure PState where
  phase1 : Nat
  stack : List Iv

private def nextExp (B : Nat) (st : PState) : Nat :=
  if st.phase1 < B then 2 * (st.phase1 + 1)
  else match st.stack with
    | [] => 0
    | I :: _ => I.L + ivDelta I / (I.hTop - I.hBot) + 1

private def stepPState (m B a_p : Nat) (dec : Nat → Nat → Nat × Nat) (st : PState) (c : Nat) : PState :=
  if st.phase1 < B then
    let e := 2 * (st.phase1 + 1)
    if st.phase1 + 1 < B then ⟨st.phase1 + 1, []⟩
    else
      let pr := dec e c
      let I0 : Iv := ⟨2 * B, m + 1, pr.2, a_p, pr.2 - pr.1, 0⟩
      ⟨B, pushIv I0 []⟩
  else match st.stack with
    | [] => st
    | I :: rest =>
      let e := I.L + ivDelta I / (I.hTop - I.hBot) + 1
      let pr := dec e c
      let hMid := pr.2 - pr.1
      let IL : Iv := ⟨I.L, e, I.sL, pr.2, I.hTop, hMid⟩
      let IR : Iv := ⟨e, I.R, pr.2, I.sR, hMid, I.hBot⟩
      ⟨st.phase1, pushIv IL (pushIv IR rest)⟩

private lemma single_prime_learner {n p : Nat} (hn : 3 ≤ n) (hpN : p ∈ n.primeFactors) :
    let m := n.factorization p
    let B := Nat.sqrt ((m + 2) / 4)
    ∃ ask_p : Nat → List Nat → Pair n,
      (∀ a hist, isProbe (ask_p a hist)) ∧
      ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
        isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
        ((fun hist : List Nat => countVal w (ask_p (symSet w).card hist) :: hist)^[8 * B] []) =
        ((fun hist : List Nat => countVal v (ask_p (symSet v).card hist) :: hist)^[8 * B] []) →
        ∀ e : Nat, torsionCard (symSet w) p e = torsionCard (symSet v) p e := by
  classical
  have hn0 : 0 < n := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  set m := n.factorization p
  set B := Nat.sqrt ((m + 2) / 4)
  obtain ⟨zTriv, hzTrivP, hzTrivCard, hzTrivOrd⟩ := realize_trivial hn
  have hzTrivProbe : isProbe zTriv := ⟨hzTrivP, hzTrivOrd, Or.inl hzTrivCard⟩
  by_cases hB0 : B = 0
  · refine ⟨fun _ _ => zTriv, fun _ _ => hzTrivProbe, ?_⟩
    intro w v hw habelW hv habelV hcardWV _
    have hm1 : m ≤ 1 := by
      have hsq : (m + 2) / 4 = 0 := by
        by_contra hpos
        have h1 : 1 ≤ Nat.sqrt ((m + 2) / 4) := Nat.le_sqrt.mpr (by omega)
        omega
      omega
    letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (habelW a.1 a.2 b.1 b.2) }
    letI : CommGroup (symSubgroup v) := { mul_comm := fun a b => Subtype.ext (habelV a.1 a.2 b.1 b.2) }
    have hWdvd : Fintype.card (Additive (symSubgroup w)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup w) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup w).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1
    have hVdvd : Fintype.card (Additive (symSubgroup v)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup v) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup v).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hv a.2 hfix))).1
    have hTorW : ∀ e, (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
      intro e; unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
    have hTorV : ∀ e, (addTorsion (Additive (symSubgroup v)) p e).card = torsionCard (symSet v) p e := by
      intro e; unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgV, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgV⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
    obtain ⟨s1, _, ht1, hs10, _, _, hfl1, hf1, _⟩ := abelian_p_torsion_seq hn0 hWdvd hpN
    obtain ⟨s2, _, ht2, hs20, _, _, hfl2, hf2, _⟩ := abelian_p_torsion_seq hn0 hVdvd hpN
    have hcardAdd : Fintype.card (Additive (symSubgroup w)) = Fintype.card (Additive (symSubgroup v)) := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm,
          (Fintype.card_of_bijective Additive.ofMul.bijective).symm,
          card_symSubgroup, card_symSubgroup, hcardWV]
    intro e
    rw [← hTorW, ← hTorV, ht1, ht2]
    by_cases he0 : e = 0
    · rw [he0, hs10, hs20]
    · rw [hfl1 e (by omega), hfl2 e (by omega), hf1, hf2, hcardAdd]
  · have hB1 : 1 ≤ B := by omega
    have h2Bm : 2 * B ≤ m := by
      have hsq : B * B ≤ (m + 2) / 4 := Nat.sqrt_le _
      have h1 : B ≤ B * B := Nat.le_mul_self B
      have h2 : 4 * B ≤ m + 2 := by omega
      omega
    have hm_ub : m ≤ 4 * B * B + 8 * B + 1 := by
      have hlt : (m + 2) / 4 < (B + 1) * (B + 1) := Nat.lt_succ_sqrt _
      have hle : (m + 2) / 4 ≤ (B + 1) * (B + 1) - 1 := by omega
      have h1 : m + 2 ≤ 4 * ((B + 1) * (B + 1) - 1) + 3 := by omega
      have h2 : (B + 1) * (B + 1) - 1 = B * B + 2 * B := by
        have : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by ring
        omega
      have h3 : 4 * (B * B + 2 * B) = 4 * B * B + 8 * B := by ring
      rw [h2, h3] at h1; omega
    have hprobe_ex : ∀ e : Nat, 1 ≤ e ∧ e ≤ m →
        ∃ z : Pair n, isProbe z ∧ (symSet z).card = p ^ e ∧ (∃ g ∈ symSet z, orderOf g = p ^ e) := by
      intro e ⟨he1, hem⟩
      exact realize_prime_pow_probe hpN (by omega)
        (dvd_trans (Nat.pow_dvd_pow p hem) (Nat.ordProj_dvd n p)) hn0
    choose mkProbe hmkProbe using hprobe_ex
    let denom : Nat → Nat := fun e => (p ^ e) ^ (n / p ^ e) * (n / p ^ e).factorial
    let decCount : Nat → Nat → Nat → Nat × Nat := fun a_tot e c =>
      decodePair p (a_tot.factorization p) ((c * a_tot) / denom e)
    let replay : Nat → List Nat → PState := fun a_tot hist =>
      hist.reverse.foldl (stepPState m B (a_tot.factorization p) (decCount a_tot)) ⟨0, []⟩
    let ask_p : Nat → List Nat → Pair n := fun a_tot hist =>
      let e := nextExp B (replay a_tot hist)
      if h : 1 ≤ e ∧ e ≤ m then mkProbe e h else zTriv
    refine ⟨ask_p, ?_, ?_⟩
    · intro a_tot hist
      dsimp only [ask_p]
      split_ifs with h
      · exact (hmkProbe _ h).1
      · exact hzTrivProbe
    · intro w v hw habelW hv habelV hcardWV hrun
      letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (habelW a.1 a.2 b.1 b.2) }
      letI : CommGroup (symSubgroup v) := { mul_comm := fun a b => Subtype.ext (habelV a.1 a.2 b.1 b.2) }
      have hWdvd : Fintype.card (Additive (symSubgroup w)) ∣ n := by
        rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
        letI : DecidableEq (symSubgroup w) := Classical.decEq _
        exact (free_hom_orbit_decomp (symSubgroup w).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1
      have hVdvd : Fintype.card (Additive (symSubgroup v)) ∣ n := by
        rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
        letI : DecidableEq (symSubgroup v) := Classical.decEq _
        exact (free_hom_orbit_decomp (symSubgroup v).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hv a.2 hfix))).1
      have hTorW : ∀ e, (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
        intro e; unfold addTorsion torsionCard
        refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
        · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
        · intro g hg
          obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
          refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
      have hTorV : ∀ e, (addTorsion (Additive (symSubgroup v)) p e).card = torsionCard (symSet v) p e := by
        intro e; unfold addTorsion torsionCard
        refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
        · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
        · intro g hg
          obtain ⟨hgV, hgpow⟩ := Finset.mem_filter.mp hg
          refine ⟨Additive.ofMul ⟨g, hgV⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
      obtain ⟨s1, μ1, ht1, hs10, hst1, ha1, hfl1, hf1, hle1⟩ := abelian_p_torsion_seq hn0 hWdvd hpN
      obtain ⟨s2, μ2, ht2, hs20, hst2, ha2, hfl2, hf2, hle2⟩ := abelian_p_torsion_seq hn0 hVdvd hpN
      set a_tot := (symSet w).card
      set a_p := a_tot.factorization p
      have hcardAddW : Fintype.card (Additive (symSubgroup w)) = a_tot := by
        rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm, card_symSubgroup]
      have hcardAddV : Fintype.card (Additive (symSubgroup v)) = a_tot := by
        rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm, card_symSubgroup, ← hcardWV]
      have hs1m : s1 m = a_p := by rw [hf1, hcardAddW]
      have hs2m : s2 m = a_p := by rw [hf2, hcardAddV]
      have hs1m1 : s1 (m + 1) = a_p := by rw [hfl1 (m + 1) (by omega), hs1m]
      have hs2m1 : s2 (m + 1) = a_p := by rw [hfl2 (m + 1) (by omega), hs2m]
      have hμ1m1 : μ1 (m + 1) = 0 := by
        have h := hst1 (m + 1) (by omega); simp only [Nat.add_sub_cancel] at h; omega
      have hμ2m1 : μ2 (m + 1) = 0 := by
        have h := hst2 (m + 1) (by omega); simp only [Nat.add_sub_cancel] at h; omega
      have hdec_exact : ∀ (u : Pair n) (s μ : Nat → Nat),
          isPiece u → abelSet (symSet u) → (symSet u).card = a_tot →
          (∀ e, torsionCard (symSet u) p e = p ^ s e) →
          (∀ e, 1 ≤ e → s e = s (e - 1) + μ e) →
          (∀ e1 e2, 1 ≤ e1 → e1 ≤ e2 → μ e2 ≤ μ e1) →
          (∀ e, m ≤ e → s e = s m) → s m = a_p →
          ∀ (e : Nat) (he : 1 ≤ e ∧ e ≤ m),
            decCount a_tot e (countVal u (mkProbe e he)) = (s (e - 1), s e) := by
        intro u s μ hu habelU hcardU htorU hstU haU hflU hsmU e he
        obtain ⟨hpr, hpc, g0, hg0, hg0Ord⟩ := hmkProbe e he
        have hmul := countVal_mul_card_abel hu hpr.1 habelU
        rw [hcardU, hpc, mulEmb_card_cyclic_prime_pow hp (by omega) hpc hg0 hg0Ord,
            htorU e, htorU (e - 1), mul_assoc] at hmul
        have hdenom_pos : 0 < denom e :=
          Nat.mul_pos (pow_pos (pow_pos hp.pos e) _) (Nat.factorial_pos _)
        have hdiv : (countVal u (mkProbe e he) * a_tot) / denom e = p ^ s e - p ^ s (e - 1) := by
          rw [hmul, Nat.mul_div_cancel _ hdenom_pos]
        dsimp only [decCount]
        rw [hdiv]
        refine decodePair_spec hp (by have := hstU e he.1; omega) (fun heq => ?_)
        have hμ0 : μ e = 0 := by have := hstU e he.1; omega
        have hconst : ∀ d : Nat, s (e - 1 + d) = s (e - 1) := fun d => by
          induction d with
          | zero => simp
          | succ d ih =>
            have hmd : μ (e - 1 + (d + 1)) = 0 := by
              have := haU e (e - 1 + (d + 1)) he.1 (by omega); omega
            have hsd := hstU (e - 1 + (d + 1)) (by omega)
            have hsub : e - 1 + (d + 1) - 1 = e - 1 + d := by omega
            rw [hsub, ih, hmd, add_zero] at hsd; exact hsd
        have hm_eq := hconst (m - (e - 1))
        rw [Nat.add_sub_cancel' (by omega), hsmU] at hm_eq
        exact hm_eq.symm
      have htorW_pow : ∀ e, torsionCard (symSet w) p e = p ^ s1 e := fun e => by rw [← hTorW, ht1]
      have htorV_pow : ∀ e, torsionCard (symSet v) p e = p ^ s2 e := fun e => by rw [← hTorV, ht2]
      let runW : Nat → List Nat := fun k => (fun hist : List Nat => countVal w (ask_p a_tot hist) :: hist)^[k] []
      let runV : Nat → List Nat := fun k => (fun hist : List Nat => countVal v (ask_p a_tot hist) :: hist)^[k] []
      have hrun_eq_all : ∀ k ≤ 8 * B, runW k = runV k := by
        intro k hk
        have hlen : ∀ (f : List Nat → Nat) (t : Nat), ((fun h => f h :: h)^[t] []).length = t := fun f t => by
          induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', List.length_cons, ih]
        have hdrop : ∀ (f : List Nat → Nat) (a b : Nat),
            (((fun h => f h :: h)^[a + b] []).drop b) = ((fun h => f h :: h)^[a] []) := fun f a b => by
          induction b with
          | zero => simp
          | succ b ih =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply', List.drop_succ_cons, ih]
        have h8 : runW (8 * B) = runV (8 * B) := by simpa [runW, runV, a_tot, ← hcardWV] using hrun
        have h1 : (runW (k + (8 * B - k))).drop (8 * B - k) = (runV (k + (8 * B - k))).drop (8 * B - k) := by
          have hadd : k + (8 * B - k) = 8 * B := by omega
          rw [hadd, h8]
        dsimp only [runW, runV] at h1
        rwa [hdrop, hdrop] at h1
      have hrun_step : ∀ k : Nat, runW (k + 1) = countVal w (ask_p a_tot (runW k)) :: runW k :=
        fun k => Function.iterate_succ_apply' _ k []
      have hrunV_step : ∀ k : Nat, runV (k + 1) = countVal v (ask_p a_tot (runV k)) :: runV k :=
        fun k => Function.iterate_succ_apply' _ k []
      have hcnt_step : ∀ k < 8 * B,
          countVal w (ask_p a_tot (runW k)) = countVal v (ask_p a_tot (runW k)) := by
        intro k hk
        have h1 := hrun_eq_all (k + 1) (by omega)
        rw [hrun_step, hrunV_step, ← hrun_eq_all k (by omega)] at h1
        exact (List.cons.inj h1).1
      have hreplay_step : ∀ k : Nat,
          replay a_tot (runW (k + 1)) =
          stepPState m B a_p (decCount a_tot) (replay a_tot (runW k)) (countVal w (ask_p a_tot (runW k))) := by
        intro k
        dsimp only [replay]
        rw [hrun_step, List.reverse_cons, List.foldl_concat]
      have hphase1 : ∀ k ≤ B,
          (replay a_tot (runW k)).phase1 = k ∧
          (k < B → (replay a_tot (runW k)).stack = []) ∧
          (∀ j < k, s1 (2 * (j + 1) - 1) = s2 (2 * (j + 1) - 1) ∧ s1 (2 * (j + 1)) = s2 (2 * (j + 1))) := by
        intro k hk
        induction k with
        | zero => exact ⟨rfl, fun _ => rfl, fun j hj => by omega⟩
        | succ k ih =>
          obtain ⟨hph, hst, heq_prev⟩ := ih (by omega)
          have hklt : k < B := by omega
          have he_val : nextExp B (replay a_tot (runW k)) = 2 * (k + 1) := by
            unfold nextExp; rw [if_pos (by omega), hph]
          have he_bnd : 1 ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ m := ⟨by omega, by omega⟩
          have hask : ask_p a_tot (runW k) = mkProbe (2 * (k + 1)) he_bnd := by
            dsimp only [ask_p]; simp only [he_val, dif_pos he_bnd]
          have hc_eq := hcnt_step k (by omega)
          rw [hask] at hc_eq
          have hdw := hdec_exact w s1 μ1 hw habelW rfl htorW_pow hst1 ha1 hfl1 hs1m (2 * (k + 1)) he_bnd
          have hdv := hdec_exact v s2 μ2 hv habelV hcardWV.symm htorV_pow hst2 ha2 hfl2 hs2m (2 * (k + 1)) he_bnd
          have hpair_eq : (s1 (2 * (k + 1) - 1), s1 (2 * (k + 1))) = (s2 (2 * (k + 1) - 1), s2 (2 * (k + 1))) := by
            rw [← hdw, ← hdv, hc_eq]
          have hph_next : (replay a_tot (runW (k + 1))).phase1 = k + 1 := by
            rw [hreplay_step]; unfold stepPState
            rw [if_pos (by omega), hph]
            by_cases hlt : k + 1 < B
            · rw [if_pos hlt]
            · rw [if_neg hlt]; dsimp only; omega
          refine ⟨hph_next, ?_, ?_⟩
          · intro hlt
            rw [hreplay_step]; unfold stepPState
            rw [if_pos (by omega), hph, if_pos hlt]
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact heq_prev j hlt
            · exact ⟨congrArg Prod.fst hpair_eq, congrArg Prod.snd hpair_eq⟩
      have hle2B : ∀ r ≤ 2 * B, s1 r = s2 r := by
        intro r hr
        by_cases hr0 : r = 0
        · rw [hr0, hs10, hs20]
        · let j := (r - 1) / 2
          have hj : j < B := by omega
          have hp := (hphase1 B (le_refl B)).2.2 j hj
          have hrc : r = 2 * (j + 1) - 1 ∨ r = 2 * (j + 1) := by omega
          rcases hrc with hr1 | hr2
          · rw [hr1]; exact hp.1
          · rw [hr2]; exact hp.2
      have hμ2B_eq : μ1 (2 * B) = μ2 (2 * B) := by
        have h1 := hst1 (2 * B) (by omega); have h2 := hst2 (2 * B) (by omega)
        have ha := hle2B (2 * B) (le_refl _); have hb := hle2B (2 * B - 1) (by omega)
        omega
      have hμ2B_le : μ1 (2 * B) ≤ 7 * B := by
        have hlin : ∀ k ≤ 2 * B, k * μ1 (2 * B) ≤ s1 k := by
          intro k hk
          induction k with
          | zero => simp [hs10]
          | succ k ih =>
            have h1 := hst1 (k + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
            have h2 := ha1 (k + 1) (2 * B) (by omega) (by omega)
            have h3 := ih (by omega)
            have h4 : (k + 1) * μ1 (2 * B) = k * μ1 (2 * B) + μ1 (2 * B) := by ring
            omega
        have hmul_le : 2 * B * μ1 (2 * B) ≤ m := le_trans (hlin (2 * B) (le_refl _))
          (by have := sum_mu_eq hst1 h2Bm; have hsm_le : s1 m ≤ m := hle1; omega)
        by_cases hB1' : B = 1
        · rw [hB1'] at hmul_le hm_ub ⊢; omega
        · have hB2 : 2 ≤ B := by omega
          nlinarith
      let validIv : Iv → Prop := fun I =>
        2 * B ≤ I.L ∧ I.L < I.R ∧ I.R ≤ m + 1 ∧
        s1 I.L = I.sL ∧ s1 I.R = I.sR ∧ μ1 I.L = I.hTop ∧ μ1 I.R = I.hBot ∧
        s2 I.L = I.sL ∧ s2 I.R = I.sR ∧ μ2 I.L = I.hTop ∧ μ2 I.R = I.hBot ∧
        isUnresolved I = true
      have hphase2_inv : ∀ d ≤ 7 * B,
          let st := replay a_tot (runW (B + d))
          st.phase1 = B ∧
          (∀ I ∈ st.stack, validIv I) ∧
          (∀ r, 2 * B ≤ r → r ≤ m + 1 → (∃ I ∈ st.stack, I.L < r ∧ r < I.R) ∨ s1 r = s2 r) ∧
          (st.stack = [] ∨ stackPot st.stack + d ≤ μ1 (2 * B)) := by
        intro d hd
        induction d with
        | zero =>
          simp only [add_zero]
          have hB_eq : B = (B - 1) + 1 := by omega
          have hph0 := (hphase1 (B - 1) (by omega)).1
          have hst0 := (hphase1 (B - 1) (by omega)).2.1 (by omega)
          have he_val : nextExp B (replay a_tot (runW (B - 1))) = 2 * B := by
            unfold nextExp; rw [if_pos (by omega), hph0]; congr 1; omega
          have he_bnd : 1 ≤ 2 * B ∧ 2 * B ≤ m := ⟨by omega, h2Bm⟩
          have hask : ask_p a_tot (runW (B - 1)) = mkProbe (2 * B) he_bnd := by
            dsimp only [ask_p]; simp only [he_val, dif_pos he_bnd]
          have hdw := hdec_exact w s1 μ1 hw habelW rfl htorW_pow hst1 ha1 hfl1 hs1m (2 * B) he_bnd
          let I0 : Iv := ⟨2 * B, m + 1, s1 (2 * B), a_p, μ1 (2 * B), 0⟩
          have hstB : replay a_tot (runW B) = ⟨B, pushIv I0 []⟩ := by
            conv_lhs => rw [hB_eq]
            rw [hreplay_step]
            unfold stepPState
            rw [if_pos (by omega), hph0, if_neg (by omega), hask]
            have h2B_eq : 2 * (B - 1 + 1) = 2 * B := by omega
            simp only [h2B_eq, hdw]
            have hsub : s1 (2 * B) - s1 (2 * B - 1) = μ1 (2 * B) := by
              have := hst1 (2 * B) (by omega); omega
            rw [hsub]
          rw [hstB]
          refine ⟨rfl, ?_, ?_, ?_⟩
          · intro I hI
            unfold pushIv at hI
            by_cases hu : isUnresolved I0 = true
            · rw [if_pos hu] at hI
              have hEq : I = I0 := List.mem_singleton.mp hI
              subst hEq
              dsimp only [validIv, I0]
              exact ⟨le_refl _, by omega, le_refl _, rfl, hs1m1, rfl, hμ1m1,
                     (hle2B (2 * B) (le_refl _)).symm, hs2m1, hμ2B_eq.symm, hμ2m1, hu⟩
            · rw [if_neg hu] at hI; cases hI
          · intro r hrL hrR
            by_cases hu : isUnresolved I0 = true
            · by_cases hL : r = 2 * B
              · right; rw [hL]; exact hle2B (2 * B) (le_refl _)
              · by_cases hR : r = m + 1
                · right; rw [hR, hs1m1, hs2m1]
                · left; exact ⟨I0, by simp [pushIv, hu], by dsimp only [I0]; omega, by dsimp only [I0]; omega⟩
            · right
              have hfalse : isUnresolved I0 = false := Bool.eq_false_iff.mpr hu
              exact resolved_interval_eq (I := I0) hst1 hst2 ha1 ha2 (by dsimp only [I0]; omega) (by dsimp only [I0]; omega)
                rfl hs1m1 rfl hμ1m1 (hle2B (2 * B) (le_refl _)).symm hs2m1 hμ2B_eq.symm hμ2m1 hfalse r hrL hrR
          · unfold pushIv
            by_cases hu : isUnresolved I0 = true
            · rw [if_pos hu]; right; simp [stackPot, ivPot, I0]
            · rw [if_neg hu]; left; rfl
        | succ d ih =>
          obtain ⟨hph, hval, hcov, hpot⟩ := ih (by omega)
          have hstep_eq : replay a_tot (runW (B + (d + 1))) =
              stepPState m B a_p (decCount a_tot) (replay a_tot (runW (B + d)))
                (countVal w (ask_p a_tot (runW (B + d)))) := by
            rw [← Nat.add_assoc]; exact hreplay_step (B + d)
          rw [hstep_eq]
          cases hst_eq : (replay a_tot (runW (B + d))).stack with
          | nil =>
            have hstep_nil : stepPState m B a_p (decCount a_tot) (replay a_tot (runW (B + d)))
                (countVal w (ask_p a_tot (runW (B + d)))) = replay a_tot (runW (B + d)) := by
              unfold stepPState; rw [if_neg (by omega), hst_eq]
            rw [hstep_nil]
            refine ⟨hph, hval, hcov, Or.inl hst_eq⟩
          | cons I rest =>
            have hIval : validIv I := hval I (by rw [hst_eq]; exact List.mem_cons_self)
            obtain ⟨hIL, hILR, hIRm, hs1L, hs1R, hμ1L, hμ1R, hs2L, hs2R, hμ2L, hμ2R, hIunres⟩ := hIval
            have hIprop : I.L < I.R ∧ I.hBot + 2 ≤ I.hTop ∧ 0 < ivDelta I ∧
                ivDelta I < (I.hTop - I.hBot) * (I.R - I.L - 1) := by
              simpa [isUnresolved] using hIunres
            set D := I.hTop - I.hBot
            have hD2 : 2 ≤ D := by omega
            set eStar := I.L + ivDelta I / D + 1 with heStar_def
            have he_lt_R : eStar < I.R := by
              have hdiv_lt : ivDelta I / D < I.R - I.L - 1 :=
                (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr (by rw [mul_comm]; exact hIprop.2.2.2)
              rw [heStar_def]; omega
            have he_gt_L : I.L < eStar := by
              rw [heStar_def]; exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
            have he_bnd : 1 ≤ eStar ∧ eStar ≤ m := ⟨by omega, by omega⟩
            have hnext : nextExp B (replay a_tot (runW (B + d))) = eStar := by
              unfold nextExp; rw [if_neg (by omega), hst_eq]
            have hask : ask_p a_tot (runW (B + d)) = mkProbe eStar he_bnd := by
              dsimp only [ask_p]; simp only [hnext, dif_pos he_bnd]
            have hc_eq := hcnt_step (B + d) (by omega)
            rw [hask] at hc_eq
            have hdw := hdec_exact w s1 μ1 hw habelW rfl htorW_pow hst1 ha1 hfl1 hs1m eStar he_bnd
            have hdv := hdec_exact v s2 μ2 hv habelV hcardWV.symm htorV_pow hst2 ha2 hfl2 hs2m eStar he_bnd
            have hpair_eq : (s1 (eStar - 1), s1 eStar) = (s2 (eStar - 1), s2 eStar) := by
              rw [← hdw, ← hdv, hc_eq]
            have hs_mid : s1 eStar = s2 eStar := congrArg Prod.snd hpair_eq
            have hμ_mid : μ1 eStar = μ2 eStar := by
              have h1 := hst1 eStar he_bnd.1; have h2 := hst2 eStar he_bnd.1
              have hp1 := congrArg Prod.fst hpair_eq
              omega
            set hMid := μ1 eStar
            have hμ1_sub : s1 eStar - s1 (eStar - 1) = hMid := by
              have := hst1 eStar he_bnd.1; omega
            let IL : Iv := ⟨I.L, eStar, I.sL, s1 eStar, I.hTop, hMid⟩
            let IR : Iv := ⟨eStar, I.R, s1 eStar, I.sR, hMid, I.hBot⟩
            have hst_next : stepPState m B a_p (decCount a_tot) (replay a_tot (runW (B + d)))
                (countVal w (ask_p a_tot (runW (B + d)))) = ⟨B, pushIv IL (pushIv IR rest)⟩ := by
              unfold stepPState
              rw [if_neg (by omega), hst_eq, hask]
              dsimp only
              change PState.mk (replay a_tot (runW (B + d))).phase1
                (pushIv ⟨I.L, eStar, I.sL, (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).2, I.hTop,
                  (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).2 -
                    (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).1⟩
                  (pushIv ⟨eStar, I.R, (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).2, I.sR,
                    (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).2 -
                      (decCount a_tot eStar (countVal w (mkProbe eStar he_bnd))).1, I.hBot⟩ rest)) = _
              rw [hdw, hph]
              dsimp only
              rw [hμ1_sub]
            rw [hst_next]
            -- Prove hMid < I.hTop
            have hMid_le_top : hMid ≤ I.hTop := by
              rw [← hμ1L]; exact ha1 I.L eStar (by omega) (by omega)
            have hBot_le_Mid : I.hBot ≤ hMid := by
              rw [← hμ1R]; exact ha1 eStar I.R (by omega) (by omega)
            have hMid_lt_top : hMid < I.hTop := by
              by_contra hge
              have hMeq : hMid = I.hTop := by omega
              have hall_top : ∀ j ∈ Finset.Icc (I.L + 1) eStar, μ1 j - I.hBot = D := fun j hj => by
                have hjI := Finset.mem_Icc.mp hj
                have h1 := ha1 j eStar (by omega) hjI.2
                have h2 := ha1 I.L j (by omega) (by omega)
                omega
              have hsub : Finset.Icc (I.L + 1) eStar ⊆ Finset.Icc (I.L + 1) (I.R - 1) := fun j hj => by
                have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
              have hlb : (eStar - I.L) * D ≤ ivDelta I := by
                rw [ivDelta_eq_sum hst1 ha1 (by omega) hILR hs1L hs1R hμ1R]
                have hsum_eq : ∑ j ∈ Finset.Icc (I.L + 1) eStar, (μ1 j - I.hBot) = (eStar - I.L) * D := by
                  rw [Finset.sum_congr rfl hall_top, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
                  congr 1; omega
                rw [← hsum_eq]
                exact Finset.sum_le_sum_of_subset hsub
              have hdm := Nat.div_add_mod (ivDelta I) D
              have hmod_lt : ivDelta I % D < D := Nat.mod_lt _ (by omega)
              have hmul_eq : (eStar - I.L) * D = D * (ivDelta I / D) + D := by
                have : eStar - I.L = ivDelta I / D + 1 := by rw [heStar_def]; omega
                rw [this]; ring
              omega
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro J hJ
              have hmem : J = IL ∧ isUnresolved IL = true ∨
                  J = IR ∧ isUnresolved IR = true ∨ J ∈ rest := by
                unfold pushIv at hJ
                by_cases huL : isUnresolved IL = true
                · rw [if_pos huL] at hJ
                  rcases List.mem_cons.mp hJ with rfl | hJ2
                  · exact Or.inl ⟨rfl, huL⟩
                  · by_cases huR : isUnresolved IR = true
                    · rw [if_pos huR] at hJ2
                      rcases List.mem_cons.mp hJ2 with rfl | hJ3
                      · exact Or.inr (Or.inl ⟨rfl, huR⟩)
                      · exact Or.inr (Or.inr hJ3)
                    · rw [if_neg huR] at hJ2; exact Or.inr (Or.inr hJ2)
                · rw [if_neg huL] at hJ
                  by_cases huR : isUnresolved IR = true
                  · rw [if_pos huR] at hJ
                    rcases List.mem_cons.mp hJ with rfl | hJ3
                    · exact Or.inr (Or.inl ⟨rfl, huR⟩)
                    · exact Or.inr (Or.inr hJ3)
                  · rw [if_neg huR] at hJ; exact Or.inr (Or.inr hJ)
              rcases hmem with ⟨rfl, huL⟩ | ⟨rfl, huR⟩ | hJrest
              · dsimp only [validIv, IL]
                exact ⟨hIL, he_gt_L, by omega, hs1L, rfl, hμ1L, rfl, hs2L, hs_mid.symm, hμ2L, hμ_mid.symm, huL⟩
              · dsimp only [validIv, IR]
                exact ⟨by omega, he_lt_R, hIRm, rfl, hs1R, rfl, hμ1R, hs_mid.symm, hs2R, hμ_mid.symm, hμ2R, huR⟩
              · exact hval J (by rw [hst_eq]; exact List.mem_cons_of_mem _ hJrest)
            · intro r hrL hrR
              rcases hcov r hrL hrR with ⟨J, hJst, hJrL, hJrR⟩ | hreq
              · rw [hst_eq] at hJst
                rcases List.mem_cons.mp hJst with rfl | hJrest
                · by_cases hre : r = eStar
                  · right; rw [hre, hs_mid]
                  · by_cases hrlt : r < eStar
                    · by_cases huL : isUnresolved IL = true
                      · left; exact ⟨IL, by simp [pushIv, huL], hJrL, hrlt⟩
                      · right
                        exact resolved_interval_eq (I := IL) hst1 hst2 ha1 ha2 (by dsimp only [IL]; omega) he_gt_L
                          hs1L rfl hμ1L rfl hs2L hs_mid.symm hμ2L hμ_mid.symm
                          (Bool.eq_false_iff.mpr huL) r (le_of_lt hJrL) (le_of_lt hrlt)
                    · by_cases huR : isUnresolved IR = true
                      · left
                        refine ⟨IR, ?_, by dsimp only [IR]; omega, hJrR⟩
                        unfold pushIv
                        by_cases huL : isUnresolved IL = true
                        · rw [if_pos huL, if_pos huR]; exact List.mem_cons_of_mem _ (List.mem_cons_self)
                        · rw [if_neg huL, if_pos huR]; exact List.mem_cons_self
                      · right
                        exact resolved_interval_eq (I := IR) hst1 hst2 ha1 ha2 (by dsimp only [IR]; omega) he_lt_R
                          rfl hs1R rfl hμ1R hs_mid.symm hs2R hμ_mid.symm hμ2R
                          (Bool.eq_false_iff.mpr huR) r (by dsimp only [IR]; omega) (le_of_lt hJrR)
                · left
                  refine ⟨J, ?_, hJrL, hJrR⟩
                  unfold pushIv
                  by_cases huL : isUnresolved IL = true <;> by_cases huR : isUnresolved IR = true <;>
                    simp [huL, huR, hJrest]
              · right; exact hreq
            · right
              have hpot_old : stackPot (I :: rest) + d ≤ μ1 (2 * B) := by
                rcases hpot with hnil | hle
                · rw [hst_eq] at hnil; exact absurd hnil (List.cons_ne_nil _ _)
                · rwa [hst_eq] at hle
              have hpot_push : ∀ (J : Iv) (st : List Iv),
                  stackPot (pushIv J st) = (if isUnresolved J then ivPot J else 0) + stackPot st := fun J st => by
                unfold pushIv stackPot
                by_cases hu : isUnresolved J = true <;> simp [hu]
              rw [hpot_push IL, hpot_push IR]
              have hdrop : (if isUnresolved IL then ivPot IL else 0) +
                  (if isUnresolved IR then ivPot IR else 0) + 1 ≤ ivPot I := by
                by_cases hMeq : hMid = I.hBot
                · have huR_f : isUnresolved IR = false := by
                    simp [isUnresolved, IR, hMeq]
                  have huL_f : isUnresolved IL = false := by
                    have hΔL : ivDelta IL = ivDelta I := by
                      rw [ivDelta_eq_sum (I := IL) hst1 ha1 (by dsimp only [IL]; omega) he_gt_L hs1L rfl rfl,
                          ivDelta_eq_sum (I := I) hst1 ha1 (by omega) hILR hs1L hs1R hμ1R]
                      dsimp only [IL]; rw [hMeq]
                      have hsplit : Finset.Icc (I.L + 1) (I.R - 1) =
                          Finset.Icc (I.L + 1) (eStar - 1) ∪ Finset.Icc eStar (I.R - 1) := by
                        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
                      have hdisj : Disjoint (Finset.Icc (I.L + 1) (eStar - 1)) (Finset.Icc eStar (I.R - 1)) := by
                        rw [Finset.disjoint_left]; intro x hx1 hx2
                        have := Finset.mem_Icc.mp hx1; have := Finset.mem_Icc.mp hx2; omega
                      have htail0 : ∀ x ∈ Finset.Icc eStar (I.R - 1), μ1 x - I.hBot = 0 := fun x hx => by
                        have hxI := Finset.mem_Icc.mp hx
                        have h1 := ha1 eStar x (by omega) hxI.1
                        have h2 := ha1 x I.R (by omega) (by omega)
                        omega
                      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero htail0, add_zero]
                    have hΔL_le : ivDelta IL ≤ D * (eStar - I.L - 1) := by
                      rw [ivDelta_eq_sum (I := IL) hst1 ha1 (by dsimp only [IL]; omega) he_gt_L hs1L rfl rfl]
                      dsimp only [IL]; rw [hMeq]
                      have hleD : ∀ x ∈ Finset.Icc (I.L + 1) (eStar - 1), μ1 x - I.hBot ≤ D := fun x hx => by
                        have := Finset.mem_Icc.mp hx
                        have := ha1 I.L x (by omega) (by omega); omega
                      calc ∑ x ∈ Finset.Icc (I.L + 1) (eStar - 1), (μ1 x - I.hBot)
                          ≤ ∑ _x ∈ Finset.Icc (I.L + 1) (eStar - 1), D := Finset.sum_le_sum hleD
                        _ = D * (eStar - I.L - 1) := by
                            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
                    have hprod_le : D * (eStar - I.L - 1) ≤ ivDelta I := by
                      have : eStar - I.L - 1 = ivDelta I / D := by rw [heStar_def]; omega
                      rw [this]; exact Nat.mul_div_le (ivDelta I) D
                    have hnotlt : ¬(ivDelta IL < (IL.hTop - IL.hBot) * (IL.R - IL.L - 1)) := by
                      change ¬(ivDelta IL < (I.hTop - hMid) * (eStar - I.L - 1))
                      rw [hMeq]
                      change ¬(ivDelta IL < D * (eStar - I.L - 1))
                      omega
                    simp [isUnresolved, hnotlt]
                  rw [huL_f, huR_f]; simp [ivPot]; omega
                · have hBot_lt_Mid : I.hBot < hMid := by omega
                  have hL_le : (if isUnresolved IL then ivPot IL else 0) ≤ I.hTop - hMid - 1 := by
                    split_ifs <;> simp [ivPot, IL]
                  have hR_le : (if isUnresolved IR then ivPot IR else 0) ≤ hMid - I.hBot - 1 := by
                    split_ifs <;> simp [ivPot, IR]
                  simp only [ivPot] at hL_le hR_le ⊢
                  omega
              have hcons : stackPot (I :: rest) = ivPot I + stackPot rest := by simp [stackPot]
              rw [hcons] at hpot_old
              omega
      have h7 := hphase2_inv (7 * B) (le_refl _)
      have hadd : B + 7 * B = 8 * B := by ring
      rw [hadd] at h7
      obtain ⟨_, hval7, hcov7, hpot7⟩ := h7
      have hfinal_empty : (replay a_tot (runW (8 * B))).stack = [] := by
        rcases hpot7 with hnil | hpot
        · exact hnil
        · cases hst : (replay a_tot (runW (8 * B))).stack with
          | nil => rfl
          | cons I rest =>
            have hI := hval7 I (by rw [hst]; exact List.mem_cons_self)
            have hIprop : I.L < I.R ∧ I.hBot + 2 ≤ I.hTop ∧ 0 < ivDelta I ∧
                ivDelta I < (I.hTop - I.hBot) * (I.R - I.L - 1) := by
              simpa [isUnresolved] using hI.2.2.2.2.2.2.2.2.2.2.2
            have hpos : 1 ≤ stackPot (I :: rest) := by
              simp only [stackPot, List.map_cons, List.sum_cons, ivPot]; omega
            rw [hst] at hpot
            omega
      have hcov_final : ∀ r, 2 * B ≤ r → r ≤ m + 1 → s1 r = s2 r := by
        intro r hrL hrR
        rcases hcov7 r hrL hrR with ⟨I, hI, _, _⟩ | heq
        · rw [hfinal_empty] at hI; cases hI
        · exact heq
      intro e
      rw [← hTorW, ← hTorV, ht1, ht2]
      by_cases he1 : e ≤ 2 * B
      · rw [hle2B e he1]
      · by_cases he2 : e ≤ m + 1
        · rw [hcov_final e (by omega) he2]
        · rw [hfl1 e (by omega), hfl2 e (by omega), hs1m, hs2m]

private def dispatch {n : Nat} (zTriv : Pair n) :
    List (Nat × (Nat → List Nat → Pair n)) → Nat → Nat → List Nat → Pair n
  | [], _, _, _ => zTriv
  | (len, f) :: rest, off, a, hist =>
    if hist.length < off + len then f a (hist.take (hist.length - off))
    else dispatch zTriv rest (off + len) a hist

private lemma dispatch_probe {n : Nat} {zTriv : Pair n} (hzT : isProbe zTriv)
    (L : List (Nat × (Nat → List Nat → Pair n)))
    (hL : ∀ x ∈ L, ∀ a hist, isProbe (x.2 a hist)) :
    ∀ off a hist, isProbe (dispatch zTriv L off a hist) := by
  induction L with
  | nil => intro _ _ _; exact hzT
  | cons hd rest ih =>
    intro off a hist
    unfold dispatch
    split_ifs
    · exact hL hd (List.mem_cons_self) a _
    · exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (off + hd.1) a hist

private lemma step_iter_len {n : Nat} (f : Nat → List Nat → Pair n) (w : Pair n)
    (H : List Nat) (k : Nat) :
    ((fun hist : List Nat => countVal w (f (symSet w).card hist) :: hist)^[k] H).length = H.length + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', List.length_cons, ih]; omega

private lemma step_iter_drop {n : Nat} (f : Nat → List Nat → Pair n) (w : Pair n)
    (H : List Nat) (a b : Nat) :
    (((fun hist : List Nat => countVal w (f (symSet w).card hist) :: hist)^[a + b] H).drop b) =
    ((fun hist : List Nat => countVal w (f (symSet w).card hist) :: hist)^[a] H) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', List.drop_succ_cons, ih]

private lemma step_iter_congr {n : Nat} (f1 f2 : Nat → List Nat → Pair n) (w : Pair n)
    (H : List Nat) (k : Nat)
    (heq : ∀ t < k, ∀ hist : List Nat, hist.length = H.length + t → f1 (symSet w).card hist = f2 (symSet w).card hist) :
    ((fun hist : List Nat => countVal w (f1 (symSet w).card hist) :: hist)^[k] H) =
    ((fun hist : List Nat => countVal w (f2 (symSet w).card hist) :: hist)^[k] H) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := ih (fun t ht => heq t (by omega))
    rw [hprev]
    have hlen := step_iter_len f2 w H k
    rw [heq k (Nat.lt_succ_self k) _ hlen]

private lemma dispatch_head_take {n : Nat} (zTriv : Pair n)
    (len : Nat) (f : Nat → List Nat → Pair n) (rest : List (Nat × (Nat → List Nat → Pair n)))
    (off : Nat) (w : Pair n) (H : List Nat) (hH : H.length = off) :
    ∀ k ≤ len,
      (((fun hist : List Nat => countVal w (dispatch zTriv ((len, f) :: rest) off (symSet w).card hist) :: hist)^[k] H).take k) =
      ((fun hist : List Nat => countVal w (f (symSet w).card hist) :: hist)^[k] []) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', List.take_succ_cons]
    have hprev := ih (by omega)
    have hlen := step_iter_len (dispatch zTriv ((len, f) :: rest) off) w H k
    rw [hH] at hlen
    have hdsp : dispatch zTriv ((len, f) :: rest) off (symSet w).card
        ((fun hist : List Nat => countVal w (dispatch zTriv ((len, f) :: rest) off (symSet w).card hist) :: hist)^[k] H) =
        f (symSet w).card ((fun hist : List Nat => countVal w (f (symSet w).card hist) :: hist)^[k] []) := by
      unfold dispatch
      rw [if_pos (by omega), hlen, Nat.add_sub_cancel_left, hprev]
    rw [hdsp, hprev]

private lemma dispatch_eq_slices {n : Nat} (zTriv : Pair n)
    (L : List (Nat × (Nat → List Nat → Pair n))) :
    ∀ (off : Nat) (w v : Pair n) (H1 H2 : List Nat),
      H1.length = off → H2.length = off →
      (symSet w).card = (symSet v).card →
      ((fun hist : List Nat => countVal w (dispatch zTriv L off (symSet w).card hist) :: hist)^[(L.map Prod.fst).sum] H1) =
      ((fun hist : List Nat => countVal v (dispatch zTriv L off (symSet v).card hist) :: hist)^[(L.map Prod.fst).sum] H2) →
      ∀ x ∈ L,
        ((fun hist : List Nat => countVal w (x.2 (symSet w).card hist) :: hist)^[x.1] []) =
        ((fun hist : List Nat => countVal v (x.2 (symSet v).card hist) :: hist)^[x.1] []) := by
  induction L with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd rest ih =>
    rcases hd with ⟨len, f⟩
    intro off w v H1 H2 hH1 hH2 hcard hEq x hx
    simp only [List.map_cons, List.sum_cons] at hEq
    set totR := (rest.map Prod.fst).sum
    let H1' := (fun hist : List Nat => countVal w (dispatch zTriv ((len, f) :: rest) off (symSet w).card hist) :: hist)^[len] H1
    let H2' := (fun hist : List Nat => countVal v (dispatch zTriv ((len, f) :: rest) off (symSet v).card hist) :: hist)^[len] H2
    have hMidEq : H1' = H2' := by
      have h1 := congrArg (List.drop totR) hEq
      rwa [step_iter_drop, step_iter_drop] at h1
    rcases List.mem_cons.mp hx with rfl | hxR
    · have h1 := congrArg (List.take len) hMidEq
      rwa [dispatch_head_take zTriv len f rest off w H1 hH1 len (le_refl _),
           dispatch_head_take zTriv len f rest off v H2 hH2 len (le_refl _)] at h1
    · have hH1'len : H1'.length = off + len := by rw [step_iter_len, hH1]
      have hH2'len : H2'.length = off + len := by rw [step_iter_len, hH2]
      have htailW : ((fun hist : List Nat => countVal w (dispatch zTriv ((len, f) :: rest) off (symSet w).card hist) :: hist)^[len + totR] H1) =
          ((fun hist : List Nat => countVal w (dispatch zTriv rest (off + len) (symSet w).card hist) :: hist)^[totR] H1') := by
        rw [Nat.add_comm, Function.iterate_add_apply]
        exact step_iter_congr _ _ w H1' totR (fun t _ hist hlen => by
          rw [hH1'len] at hlen; conv_lhs => unfold dispatch
          rw [if_neg (by omega)])
      have htailV : ((fun hist : List Nat => countVal v (dispatch zTriv ((len, f) :: rest) off (symSet v).card hist) :: hist)^[len + totR] H2) =
          ((fun hist : List Nat => countVal v (dispatch zTriv rest (off + len) (symSet v).card hist) :: hist)^[totR] H2') := by
        rw [Nat.add_comm, Function.iterate_add_apply]
        exact step_iter_congr _ _ v H2' totR (fun t _ hist hlen => by
          rw [hH2'len] at hlen; conv_lhs => unfold dispatch
          rw [if_neg (by omega)])
      rw [htailW, htailV] at hEq
      exact ih (off + len) w v H1' H2' hH1'len hH2'len hcard hEq x hxR

private lemma main_2594 {n : Nat} (hn : 3 ≤ n) :
    let cost := ∑ p ∈ n.primeFactors, Nat.sqrt ((n.factorization p + 2) / 4)
    ∃ ask : Nat → List Nat → Pair n,
      (∀ a hist, isProbe (ask a hist)) ∧
      ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
        isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
        ((fun hist : List Nat => countVal w (ask (symSet w).card hist) :: hist)^[8 * cost] []) =
        ((fun hist : List Nat => countVal v (ask (symSet v).card hist) :: hist)^[8 * cost] []) →
        ∀ z : Pair n, isPiece z → countVal w z = countVal v z := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨zTriv, hzTrivP, hzTrivCard, hzTrivOrd⟩ := realize_trivial hn
  have hzTrivProbe : isProbe zTriv := ⟨hzTrivP, hzTrivOrd, Or.inl hzTrivCard⟩
  have hsingle : ∀ p : Nat, ∃ ask_p : Nat → List Nat → Pair n,
      (∀ a hist, isProbe (ask_p a hist)) ∧
      (p ∈ n.primeFactors →
        ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
          isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
          ((fun hist : List Nat => countVal w (ask_p (symSet w).card hist) :: hist)^[8 * Nat.sqrt ((n.factorization p + 2) / 4)] []) =
          ((fun hist : List Nat => countVal v (ask_p (symSet v).card hist) :: hist)^[8 * Nat.sqrt ((n.factorization p + 2) / 4)] []) →
          ∀ e : Nat, torsionCard (symSet w) p e = torsionCard (symSet v) p e) := by
    intro p
    by_cases hp : p ∈ n.primeFactors
    · obtain ⟨ask_p, hpr, hrec⟩ := single_prime_learner hn hp
      exact ⟨ask_p, hpr, fun _ => hrec⟩
    · exact ⟨fun _ _ => zTriv, fun _ _ => hzTrivProbe, fun h => absurd h hp⟩
  choose askP haskP using hsingle
  let ps : List Nat := n.primeFactors.toList
  let L : List (Nat × (Nat → List Nat → Pair n)) :=
    ps.map (fun p => (8 * Nat.sqrt ((n.factorization p + 2) / 4), askP p))
  have hsumL : (L.map Prod.fst).sum = 8 * ∑ p ∈ n.primeFactors, Nat.sqrt ((n.factorization p + 2) / 4) := by
    dsimp only [L]
    rw [List.map_map]
    have h1 : (ps.map (fun p => 8 * Nat.sqrt ((n.factorization p + 2) / 4))).sum =
        ∑ p ∈ n.primeFactors, (8 * Nat.sqrt ((n.factorization p + 2) / 4)) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (ps.map (fun p => 8 * Nat.sqrt ((n.factorization p + 2) / 4))).sum = _
    rw [h1, ← Finset.mul_sum]
  let ask : Nat → List Nat → Pair n := dispatch zTriv L 0
  refine ⟨ask, ?_, ?_⟩
  · intro a hist
    refine dispatch_probe hzTrivProbe L ?_ 0 a hist
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact (haskP p).1
  · intro w v hw habelW hv habelV hcardWV hrun z hz
    rw [← hsumL] at hrun
    have hslices := dispatch_eq_slices zTriv L 0 w v [] [] rfl rfl hcardWV hrun
    letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (habelW a.1 a.2 b.1 b.2) }
    letI : CommGroup (symSubgroup v) := { mul_comm := fun a b => Subtype.ext (habelV a.1 a.2 b.1 b.2) }
    have hWdvd : Fintype.card (Additive (symSubgroup w)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup w) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup w).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1
    have hVdvd : Fintype.card (Additive (symSubgroup v)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup v) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup v).subtype (fun a x hfix => Subtype.ext (sym_free_of_piece hv a.2 hfix))).1
    have hTorW : ∀ p e, (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
      intro p e; unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
    have hTorV : ∀ p e, (addTorsion (Additive (symSubgroup v)) p e).card = torsionCard (symSet v) p e := by
      intro p e; unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(Additive.toMul x).2, congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)⟩
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgV, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgV⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
    have htor_eq : ∀ p ∈ n.primeFactors, ∀ e : Nat,
        (addTorsion (Additive (symSubgroup w)) p e).card =
        (addTorsion (Additive (symSubgroup v)) p e).card := by
      intro p hpN e
      rw [hTorW, hTorV]
      have hpL : (8 * Nat.sqrt ((n.factorization p + 2) / 4), askP p) ∈ L :=
        List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpN, rfl⟩
      have hrunp := hslices _ hpL
      exact (haskP p).2 hpN w v hw habelW hv habelV hcardWV hrunp e
    obtain ⟨eAdd⟩ := abelian_iso_of_torsion_eq hn0 hWdvd hVdvd htor_eq
    let eMul : symSubgroup w ≃* symSubgroup v :=
      { toFun := fun a => Additive.toMul (eAdd (Additive.ofMul a))
        invFun := fun b => Additive.toMul (eAdd.symm (Additive.ofMul b))
        left_inv := fun a => by simp
        right_inv := fun b => by simp
        map_mul' := fun a1 a2 => by
          have := eAdd.map_add (Additive.ofMul a1) (Additive.ofMul a2)
          simpa [ofMul_mul, toMul_add] using congrArg Additive.toMul this }
    exact countVal_eq_of_mulEquiv hw hv hz habelW habelV eMul

end

end PEqualNP.Outside.L_lib_2594_aux

theorem PEqualNP.Outside.L_lib_2594 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ n : Nat, 3 ≤ n →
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
  learns (K * cost) := by
  refine ⟨8, ?_⟩
  intro n hn S P pieces sym abelianPieces probe count cost learns
  have hpiece_iff : ∀ w : P, w ∈ pieces ↔ PEqualNP.Outside.L_lib_2594_aux.isPiece w := by
    intro w; simp only [pieces, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hsym_eq : ∀ w : P, sym w = PEqualNP.Outside.L_lib_2594_aux.symSet w := by
    intro w; ext g; simp only [sym, PEqualNP.Outside.L_lib_2594_aux.symSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have habel_iff : ∀ w : P, w ∈ abelianPieces ↔
      PEqualNP.Outside.L_lib_2594_aux.isPiece w ∧
      PEqualNP.Outside.L_lib_2594_aux.abelSet (PEqualNP.Outside.L_lib_2594_aux.symSet w) := by
    intro w
    simp only [abelianPieces, Finset.mem_filter, hpiece_iff, hsym_eq]; rfl
  have hprobe_iff : ∀ z : P, probe z ↔ PEqualNP.Outside.L_lib_2594_aux.isProbe z := by
    intro z
    simp only [probe, PEqualNP.Outside.L_lib_2594_aux.isProbe, hpiece_iff, hsym_eq]; rfl
  have hcount_eq : ∀ w z : P, count w z = PEqualNP.Outside.L_lib_2594_aux.countVal w z := by
    intro w z
    dsimp only [count]
    unfold PEqualNP.Outside.L_lib_2594_aux.countVal
    apply congrArg Finset.card
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [PEqualNP.Outside.L_lib_2594_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2594_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
    · rintro ⟨f, hf, rfl⟩
      simp only [PEqualNP.Outside.L_lib_2594_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2594_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
  obtain ⟨ask, hpr, hrec⟩ := PEqualNP.Outside.L_lib_2594_aux.main_2594 hn
  refine ⟨ask, fun a hist => (hprobe_iff _).mpr (hpr a hist), ?_⟩
  intro run w hw v hv hcard hrun z hz
  obtain ⟨hwP, habelW⟩ := (habel_iff w).mp hw
  obtain ⟨hvP, habelV⟩ := (habel_iff v).mp hv
  have hzP := (hpiece_iff z).mp hz
  have hrun' : ((fun hist : List Nat => PEqualNP.Outside.L_lib_2594_aux.countVal w
      (ask (PEqualNP.Outside.L_lib_2594_aux.symSet w).card hist) :: hist)^[8 * cost] []) =
      ((fun hist : List Nat => PEqualNP.Outside.L_lib_2594_aux.countVal v
      (ask (PEqualNP.Outside.L_lib_2594_aux.symSet v).card hist) :: hist)^[8 * cost] []) := by
    have hfun : ∀ u : P, (fun hist : List Nat => count u (ask (sym u).card hist) :: hist) =
        (fun hist : List Nat => PEqualNP.Outside.L_lib_2594_aux.countVal u
          (ask (PEqualNP.Outside.L_lib_2594_aux.symSet u).card hist) :: hist) := fun u => by
      funext hist; rw [hcount_eq, hsym_eq]
    dsimp only [run] at hrun
    rwa [hfun w, hfun v] at hrun
  have h1 := hrec w v hwP habelW hvP habelV
    (by simpa only [hsym_eq] using hcard) hrun' z hzP
  simpa only [hcount_eq] using h1
