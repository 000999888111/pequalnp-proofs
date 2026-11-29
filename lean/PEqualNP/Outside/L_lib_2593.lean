import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2593_aux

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

private lemma upper_bound {n q : Nat} (hn : 3 ≤ n)
    (hq : (∑ p ∈ n.primeFactors, (n.factorization p + 2) / 4) ≤ q) :
    ∃ tests : Fin q → Pair n, (∀ j, isProbe (tests j)) ∧
      ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
        isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
        (∀ j, countVal w (tests j) = countVal v (tests j)) →
        ∀ z : Pair n, isPiece z → countVal w z = countVal v z := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨zTriv, hzTrivP, hzTrivCard, hzTrivOrd⟩ := realize_trivial hn
  have hzTrivProbe : isProbe zTriv := ⟨hzTrivP, hzTrivOrd, Or.inl hzTrivCard⟩
  let idxSet : Finset (Nat × Nat) :=
    n.primeFactors.biUnion (fun p => (Finset.range ((n.factorization p + 2) / 4)).image (fun j => (p, j)))
  have hidx_card : idxSet.card = ∑ p ∈ n.primeFactors, (n.factorization p + 2) / 4 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    · intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.mk.inj hEq).1.symm
  let enum : Fin idxSet.card ≃ {x // x ∈ idxSet} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
  have hprobe_for : ∀ x : {x // x ∈ idxSet},
      ∃ z : Pair n, isProbe z ∧ (symSet z).card = x.1.1 ^ (2 * (x.1.2 + 1)) ∧
        (∃ g ∈ symSet z, orderOf g = x.1.1 ^ (2 * (x.1.2 + 1))) := by
    intro ⟨⟨p, j⟩, hmem⟩
    obtain ⟨p', hp', hj⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨j', hj', hEq⟩ := Finset.mem_image.mp hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [Finset.mem_range] at hj'
    have hle : 2 * (j' + 1) ≤ n.factorization p' := by omega
    have hdvd : p' ^ (2 * (j' + 1)) ∣ n := dvd_trans (Nat.pow_dvd_pow p' hle) (Nat.ordProj_dvd n p')
    exact realize_prime_pow_probe hp' (by omega) hdvd hn0
  choose mkProbe hmkProbe using hprobe_for
  let tests : Fin q → Pair n := fun i =>
    if h : i.val < idxSet.card then mkProbe (enum ⟨i.val, h⟩) else zTriv
  refine ⟨tests, ?_, ?_⟩
  · intro i
    dsimp only [tests]
    split_ifs with h
    · exact (hmkProbe _).1
    · exact hzTrivProbe
  · intro w v hw habelW hv habelV hcardWV htests z hz
    letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (habelW a.1 a.2 b.1 b.2) }
    letI : CommGroup (symSubgroup v) := { mul_comm := fun a b => Subtype.ext (habelV a.1 a.2 b.1 b.2) }
    have hWdvd : Fintype.card (Additive (symSubgroup w)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup w) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup w).subtype
        (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1
    have hVdvd : Fintype.card (Additive (symSubgroup v)) ∣ n := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
      letI : DecidableEq (symSubgroup v) := Classical.decEq _
      exact (free_hom_orbit_decomp (symSubgroup v).subtype
        (fun a x hfix => Subtype.ext (sym_free_of_piece hv a.2 hfix))).1
    have hTorW : ∀ p e, (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
      intro p e; unfold addTorsion torsionCard
      refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨(Additive.toMul x).2, ?_⟩
        exact congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)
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
        refine ⟨(Additive.toMul x).2, ?_⟩
        exact congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)
      · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
      · intro g hg
        obtain ⟨hgV, hgpow⟩ := Finset.mem_filter.mp hg
        refine ⟨Additive.ofMul ⟨g, hgV⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
    have hcardAdd : Fintype.card (Additive (symSubgroup w)) = Fintype.card (Additive (symSubgroup v)) := by
      rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm,
          (Fintype.card_of_bijective Additive.ofMul.bijective).symm,
          card_symSubgroup, card_symSubgroup, hcardWV]
    have htor_eq : ∀ p ∈ n.primeFactors, ∀ e : Nat,
        (addTorsion (Additive (symSubgroup w)) p e).card =
        (addTorsion (Additive (symSubgroup v)) p e).card := by
      intro p hpN
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
      obtain ⟨s1, μ1, ht1, hs10, hst1, ha1, hfl1, hf1, hle1⟩ := abelian_p_torsion_seq hn0 hWdvd hpN
      obtain ⟨s2, μ2, ht2, hs20, hst2, ha2, hfl2, hf2, hle2⟩ := abelian_p_torsion_seq hn0 hVdvd hpN
      have hm_eq : s1 (n.factorization p) = s2 (n.factorization p) := by rw [hf1, hf2, hcardAdd]
      have heven : ∀ j < (n.factorization p + 2) / 4,
          p ^ s1 (2 * (j + 1)) - p ^ s1 (2 * (j + 1) - 1) =
          p ^ s2 (2 * (j + 1)) - p ^ s2 (2 * (j + 1) - 1) := by
        intro j hj
        have hmem : (p, j) ∈ idxSet :=
          Finset.mem_biUnion.mpr ⟨p, hpN, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩
        let idx : Fin idxSet.card := enum.symm ⟨(p, j), hmem⟩
        let i : Fin q := ⟨idx.val, by have := idx.isLt; omega⟩
        have hti : tests i = mkProbe ⟨(p, j), hmem⟩ := by
          dsimp only [tests, i]
          rw [dif_pos idx.isLt]
          congr 1; exact enum.apply_symm_apply _
        have hcnt := htests i
        rw [hti] at hcnt
        set zp := mkProbe ⟨(p, j), hmem⟩
        obtain ⟨hzpProbe, hzpCard, g0, hg0, hg0Ord⟩ := hmkProbe ⟨(p, j), hmem⟩
        have hw1 := countVal_mul_card_abel hw hzpProbe.1 habelW
        have hv1 := countVal_mul_card_abel hv hzpProbe.1 habelV
        rw [hcnt, hcardWV] at hw1
        have hprod_eq : (mulEmb w zp).card * (symSet zp).card ^ (n / (symSet zp).card) * (n / (symSet zp).card).factorial =
            (mulEmb v zp).card * (symSet zp).card ^ (n / (symSet zp).card) * (n / (symSet zp).card).factorial :=
          hw1.symm.trans hv1
        have hfac_pos : 0 < (symSet zp).card ^ (n / (symSet zp).card) * (n / (symSet zp).card).factorial :=
          Nat.mul_pos (pow_pos (sym_card_pos zp) _) (Nat.factorial_pos _)
        have hemb_eq : (mulEmb w zp).card = (mulEmb v zp).card := by
          rw [mul_assoc, mul_assoc] at hprod_eq
          exact Nat.eq_of_mul_eq_mul_right hfac_pos hprod_eq
        rw [mulEmb_card_cyclic_prime_pow hp (by omega) hzpCard hg0 hg0Ord,
            mulEmb_card_cyclic_prime_pow hp (by omega) hzpCard hg0 hg0Ord] at hemb_eq
        rw [← ht1, ← ht1, ← ht2, ← ht2, hTorW, hTorW, hTorV, hTorV]
        exact hemb_eq
      have hseq := seq_eq_of_even_diff_eq hp.two_le hs10 hs20 hst1 hst2 ha1 ha2 hfl1 hfl2 hm_eq hle1 heven
      intro e; rw [ht1 e, ht2 e, hseq e]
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

private lemma lower_bound {n q : Nat} (hn : 3 ≤ n)
    (tests : Fin q → Pair n) (hprobes : ∀ j, isProbe (tests j))
    (hdist : ∀ w v : Pair n, isPiece w → abelSet (symSet w) →
      isPiece v → abelSet (symSet v) → (symSet w).card = (symSet v).card →
      (∀ j, countVal w (tests j) = countVal v (tests j)) →
      ∀ z : Pair n, isPiece z → countVal w z = countVal v z) :
    (∑ p ∈ n.primeFactors, (n.factorization p + 2) / 4) ≤ q := by
  classical
  have hn0 : 0 < n := by omega
  by_contra hlt
  have hqlt : q < ∑ p ∈ n.primeFactors, (n.factorization p + 2) / 4 := by omega
  let Tp : Nat → Finset (Fin q) := fun p =>
    Finset.univ.filter (fun j => ∃ e : Nat, 0 < e ∧ (symSet (tests j)).card = p ^ e)
  have hpw : (n.primeFactors : Set Nat).PairwiseDisjoint Tp := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨e1, he1, hc1⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨e2, he2, hc2⟩ := (Finset.mem_filter.mp hj2).2
    have hprime1 := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp1)
    have hprime2 := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp2)
    have hd : p1 ∣ p2 ^ e2 := by
      have : p1 ∣ p1 ^ e1 := dvd_pow_self p1 (by omega)
      rwa [← hc1, hc2] at this
    exact hne ((Nat.prime_dvd_prime_iff_eq hprime1 hprime2).mp (hprime1.dvd_of_dvd_pow hd))
  have hsum_le : ∑ p ∈ n.primeFactors, (Tp p).card ≤ q := by
    calc ∑ p ∈ n.primeFactors, (Tp p).card
        = (n.primeFactors.biUnion Tp).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
      _ = q := by simp
  have hexp : ∃ p ∈ n.primeFactors, (Tp p).card < (n.factorization p + 2) / 4 := by
    by_contra hall
    push Not at hall
    have hle := Finset.sum_le_sum hall
    omega
  obtain ⟨p, hpN, htp_lt⟩ := hexp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set t := (Tp p).card
  have h4t2 : 4 * t + 2 ≤ n.factorization p := by omega
  let Bad : Finset Nat :=
    (Tp p).biUnion (fun j => {Nat.log p (symSet (tests j)).card - 1, Nat.log p (symSet (tests j)).card})
  have hBad_card : Bad.card ≤ 2 * t := by
    calc Bad.card
        ≤ ∑ j ∈ Tp p, ({Nat.log p (symSet (tests j)).card - 1, Nat.log p (symSet (tests j)).card} : Finset Nat).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Tp p, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = 2 * t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hIcc_card : (Finset.Icc 1 (2 * t + 1)).card = 2 * t + 1 := by simp
  have hex_k : ∃ k ∈ Finset.Icc 1 (2 * t + 1), k ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.Icc 1 (2 * t + 1) ⊆ Bad := fun k hk => hall k hk
    have := Finset.card_le_card hsub
    omega
  obtain ⟨k, hkIcc, hkNotBad⟩ := hex_k
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hk_ub : k ≤ 2 * t + 1 := (Finset.mem_Icc.mp hkIcc).2
  have h2k_le : 2 * k ≤ n.factorization p := by omega
  have h2k_dvd : p ^ (2 * k) ∣ n := dvd_trans (Nat.pow_dvd_pow p h2k_le) (Nat.ordProj_dvd n p)
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
  have hpk12 : 2 ≤ p ^ (k + 1) := le_trans hpk2 (Nat.pow_le_pow_right hp.pos (by omega))
  have hmul1 : p ^ k * p ^ k = p ^ (2 * k) := by rw [← pow_add]; congr 1; omega
  have hmul2 : p ^ (k + 1) * p ^ (k - 1) = p ^ (2 * k) := by rw [← pow_add]; congr 1; omega
  obtain ⟨w, hwP, habelW, ⟨isoW⟩⟩ := realize_prod_zmod hpk2 (pow_pos hp.pos k) (by rwa [hmul1]) hn0
  obtain ⟨v, hvP, habelV, ⟨isoV⟩⟩ := realize_prod_zmod hpk12 (pow_pos hp.pos (k - 1)) (by rwa [hmul2]) hn0
  have hcardW : (symSet w).card = p ^ (2 * k) := by
    rw [← card_symSubgroup w, Fintype.card_congr isoW.toEquiv,
        (Fintype.card_of_bijective Multiplicative.ofAdd.bijective).symm,
        Fintype.card_prod, ZMod.card, hmul1]
  have hcardV : (symSet v).card = p ^ (2 * k) := by
    rw [← card_symSubgroup v, Fintype.card_congr isoV.toEquiv,
        (Fintype.card_of_bijective Multiplicative.ofAdd.bijective).symm,
        Fintype.card_prod, ZMod.card, ZMod.card, hmul2]
  have hcardWV : (symSet w).card = (symSet v).card := hcardW.trans hcardV.symm
  have htorW_p : ∀ e : Nat, torsionCard (symSet w) p e = p ^ (min e k + min e k) := fun e => by
    rw [torsionCard_of_realize_prod isoW, card_addTorsion_zmod hp, ← pow_add]
  have htorV_p : ∀ e : Nat, torsionCard (symSet v) p e = p ^ (min e (k + 1) + min e (k - 1)) := fun e => by
    rw [torsionCard_of_realize_prod isoV, card_addTorsion_zmod hp, card_addTorsion_zmod hp, ← pow_add]
  have htor_other : ∀ (u : Pair n) (r e : Nat), r.Prime → r ≠ p → (symSet u).card = p ^ (2 * k) →
      torsionCard (symSet u) r e = 1 := by
    intro u r e hr hne hcu
    unfold torsionCard
    have hset : (symSet u).filter (fun g => g ^ (r ^ e) = 1) = {1} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hgU, hgr⟩
        have hgp : g ^ (p ^ (2 * k)) = 1 := by
          have h1 : (⟨g, hgU⟩ : symSubgroup u) ^ Fintype.card (symSubgroup u) = 1 := pow_card_eq_one
          rw [card_symSubgroup, hcu] at h1
          exact congrArg Subtype.val h1
        have hcop : Nat.Coprime (r ^ e) (p ^ (2 * k)) :=
          Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hne)
        have hdv : orderOf g ∣ Nat.gcd (r ^ e) (p ^ (2 * k)) :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgr) (orderOf_dvd_of_pow_eq_one hgp)
        rw [hcop.gcd_eq_one] at hdv
        have hord1 : orderOf g = 1 := Nat.dvd_one.mp hdv
        have hpow1 := pow_orderOf_eq_one g
        rwa [hord1, pow_one] at hpow1
      · rintro rfl; exact ⟨one_mem_symSet u, one_pow _⟩
    rw [hset, Finset.card_singleton]
  have htests_eq : ∀ j : Fin q, countVal w (tests j) = countVal v (tests j) := by
    intro j
    obtain ⟨hjP, ⟨g0, hg0, hg0Ord⟩, hj1 | ⟨r, hrN, e, he, hcardJ⟩⟩ := hprobes j
    · have hw1 := countVal_mul_card_abel hwP hjP habelW
      have hv1 := countVal_mul_card_abel hvP hjP habelV
      rw [mulEmb_card_of_card_one hj1] at hw1 hv1
      rw [hcardWV] at hw1
      exact Nat.eq_of_mul_eq_mul_right (sym_card_pos v) (hw1.trans hv1.symm)
    · have hr : r.Prime := Nat.prime_of_mem_primeFactors hrN
      have hg0Ord' : orderOf g0 = r ^ e := by rwa [hcardJ] at hg0Ord
      have hembW := mulEmb_card_cyclic_prime_pow (w := w) hr he hcardJ hg0 hg0Ord'
      have hembV := mulEmb_card_cyclic_prime_pow (w := v) hr he hcardJ hg0 hg0Ord'
      have hemb_eq : (mulEmb w (tests j)).card = (mulEmb v (tests j)).card := by
        rw [hembW, hembV]
        by_cases hrp : r = p
        · subst hrp
          have hjTp : j ∈ Tp r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hcardJ⟩
          have hlog : Nat.log r (symSet (tests j)).card = e := by rw [hcardJ, Nat.log_pow hr.one_lt]
          have hne_e : k ≠ e := fun h => hkNotBad (Finset.mem_biUnion.mpr ⟨j, hjTp, by simp [hlog, h]⟩)
          have hne_e1 : k ≠ e - 1 := fun h => hkNotBad (Finset.mem_biUnion.mpr ⟨j, hjTp, by simp [hlog, h]⟩)
          rw [htorW_p, htorW_p, htorV_p, htorV_p]
          have heq1 : min e k + min e k = min e (k + 1) + min e (k - 1) := by omega
          have heq2 : min (e - 1) k + min (e - 1) k = min (e - 1) (k + 1) + min (e - 1) (k - 1) := by omega
          rw [heq1, heq2]
        · rw [htor_other w r e hr hrp hcardW, htor_other w r (e - 1) hr hrp hcardW,
              htor_other v r e hr hrp hcardV, htor_other v r (e - 1) hr hrp hcardV]
      have hw1 := countVal_mul_card_abel hwP hjP habelW
      have hv1 := countVal_mul_card_abel hvP hjP habelV
      rw [hcardWV, hemb_eq] at hw1
      exact Nat.eq_of_mul_eq_mul_right (sym_card_pos v) (hw1.trans hv1.symm)
  obtain ⟨zStar, hzStarProbe, hzStarCard, gS, hgS, hgSOrd⟩ :=
    realize_prime_pow_probe hpN (by omega) (dvd_trans (Nat.pow_dvd_pow p (by omega : k ≤ 2 * k)) h2k_dvd) hn0
  have hsame := hdist w v hwP habelW hvP habelV hcardWV htests_eq zStar hzStarProbe.1
  have hw1 := countVal_mul_card_abel hwP hzStarProbe.1 habelW
  have hv1 := countVal_mul_card_abel hvP hzStarProbe.1 habelV
  rw [hsame, hcardWV] at hw1
  have hprod_eq := hw1.symm.trans hv1
  have hfac_pos : 0 < (symSet zStar).card ^ (n / (symSet zStar).card) * (n / (symSet zStar).card).factorial :=
    Nat.mul_pos (pow_pos (sym_card_pos zStar) _) (Nat.factorial_pos _)
  have hemb_eq : (mulEmb w zStar).card = (mulEmb v zStar).card := by
    rw [mul_assoc, mul_assoc] at hprod_eq
    exact Nat.eq_of_mul_eq_mul_right hfac_pos hprod_eq
  rw [mulEmb_card_cyclic_prime_pow hp (by omega) hzStarCard hgS hgSOrd,
      mulEmb_card_cyclic_prime_pow hp (by omega) hzStarCard hgS hgSOrd,
      htorW_p, htorW_p, htorV_p, htorV_p] at hemb_eq
  have h1 : min k k + min k k = 2 * k := by omega
  have h2 : min (k - 1) k + min (k - 1) k = 2 * k - 2 := by omega
  have h3 : min k (k + 1) + min k (k - 1) = 2 * k - 1 := by omega
  have h4 : min (k - 1) (k + 1) + min (k - 1) (k - 1) = 2 * k - 2 := by omega
  rw [h1, h2, h3, h4] at hemb_eq
  have hle1 : p ^ (2 * k - 2) ≤ p ^ (2 * k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hlt2 : p ^ (2 * k - 1) < p ^ (2 * k) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

end

end PEqualNP.Outside.L_lib_2593_aux

theorem PEqualNP.Outside.L_lib_2593 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ q : Nat, (∃ tests : Fin q → P, (∀ j, probe (tests j)) ∧
    ∀ w ∈ abelianPieces, ∀ v ∈ abelianPieces, (sym w).card = (sym v).card →
      (∀ j, count w (tests j) = count v (tests j)) →
      ∀ z ∈ pieces, count w z = count v z) ↔
    (∑ p ∈ n.primeFactors, (n.factorization p + 2) / 4) ≤ q := by
  intro n hn S P pieces sym abelianPieces probe count q
  have hpiece_iff : ∀ w : P, w ∈ pieces ↔ PEqualNP.Outside.L_lib_2593_aux.isPiece w := by
    intro w; simp only [pieces, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hsym_eq : ∀ w : P, sym w = PEqualNP.Outside.L_lib_2593_aux.symSet w := by
    intro w; ext g; simp only [sym, PEqualNP.Outside.L_lib_2593_aux.symSet, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have habel_iff : ∀ w : P, w ∈ abelianPieces ↔
      PEqualNP.Outside.L_lib_2593_aux.isPiece w ∧
      PEqualNP.Outside.L_lib_2593_aux.abelSet (PEqualNP.Outside.L_lib_2593_aux.symSet w) := by
    intro w
    simp only [abelianPieces, Finset.mem_filter, hpiece_iff, hsym_eq]; rfl
  have hprobe_iff : ∀ z : P, probe z ↔ PEqualNP.Outside.L_lib_2593_aux.isProbe z := by
    intro z
    simp only [probe, PEqualNP.Outside.L_lib_2593_aux.isProbe, hpiece_iff, hsym_eq]; rfl
  have hcount_eq : ∀ w z : P, count w z = PEqualNP.Outside.L_lib_2593_aux.countVal w z := by
    intro w z
    dsimp only [count]
    unfold PEqualNP.Outside.L_lib_2593_aux.countVal
    apply congrArg Finset.card
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [PEqualNP.Outside.L_lib_2593_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2593_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
    · rintro ⟨f, hf, rfl⟩
      simp only [PEqualNP.Outside.L_lib_2593_aux.goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨f, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact hf
      · ext v
        simp only [PEqualNP.Outside.L_lib_2593_aux.orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hsym_eq]
        exact Iff.rfl
  constructor
  · rintro ⟨tests, hp, hd⟩
    refine PEqualNP.Outside.L_lib_2593_aux.lower_bound hn tests (fun j => (hprobe_iff _).mp (hp j)) ?_
    intro w v hw habelW hv habelV hcard htests z hz
    have h1 := hd w ((habel_iff w).mpr ⟨hw, habelW⟩) v ((habel_iff v).mpr ⟨hv, habelV⟩)
      (by simpa only [hsym_eq] using hcard)
      (fun j => by simpa only [hcount_eq] using htests j)
      z ((hpiece_iff z).mpr hz)
    simpa only [hcount_eq] using h1
  · intro hq
    obtain ⟨tests, hp, hd⟩ := PEqualNP.Outside.L_lib_2593_aux.upper_bound hn hq
    refine ⟨tests, fun j => (hprobe_iff _).mpr (hp j), ?_⟩
    intro w hw v hv hcard htests z hz
    obtain ⟨hwP, habelW⟩ := (habel_iff w).mp hw
    obtain ⟨hvP, habelV⟩ := (habel_iff v).mp hv
    have hzP := (hpiece_iff z).mp hz
    have h1 := hd w v hwP habelW hvP habelV
      (by simpa only [hsym_eq] using hcard)
      (fun j => by simpa only [hcount_eq] using htests j)
      z hzP
    simpa only [hcount_eq] using h1
