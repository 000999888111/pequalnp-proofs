import Mathlib.Combinatorics.Hall.Finite
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1715

private def Good {n : Nat} (E : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, E i (π i)

private def Share {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ i π ρ, Good E π ∧ Good E ρ ∧ π i = x ∧ ρ i = y

private noncomputable def compOf {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  @Finset.filter _ (fun y => Relation.ReflTransGen (Share E) x y)
    (fun _ => Classical.propDecidable _) Finset.univ

private noncomputable def orbitOf {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  @Finset.filter _ (fun y => ∃ k : Nat, (σ^[k]) x = y)
    (fun _ => Classical.propDecidable _) Finset.univ

private def Occurs {n : Nat} (E : Fin n → Fin n → Prop) (D : Finset (Fin n)) : Prop :=
  ∃ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), Good E π ∧ Good E ρ ∧
    (U.image π \ U.image ρ) ∪ (U.image ρ \ U.image π) = D

section Orbits

private lemma mem_orbitOf {n : Nat} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ orbitOf σ x ↔ ∃ k : Nat, (σ^[k]) x = y := by
  unfold orbitOf
  simp

private lemma mem_orbitOf_self {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitOf σ x :=
  (mem_orbitOf σ x x).mpr ⟨0, rfl⟩

private lemma orbitOf_nonempty {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbitOf σ x).Nonempty :=
  ⟨x, mem_orbitOf_self σ x⟩

private lemma iterate_inj {n : Nat} (σ : Equiv.Perm (Fin n)) (k : Nat) :
    Function.Injective (σ^[k]) :=
  σ.injective.iterate k

private lemma exists_pos_iterate_eq_self {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ p : Nat, 0 < p ∧ (σ^[p]) x = x := by
  have hnotinj : ¬ Function.Injective (fun k : Nat => (σ^[k]) x) := by
    intro hinj
    have hfin := Finite.of_injective _ hinj
    exact not_finite Nat
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply iterate_inj σ i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact hij.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply iterate_inj σ j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact hij

private lemma iterate_mul_eq_self {n : Nat} (σ : Equiv.Perm (Fin n)) {x : Fin n} {p : Nat}
    (hp : (σ^[p]) x = x) : ∀ m : Nat, (σ^[m * p]) x = x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]

private lemma mem_orbitOf_symm {n : Nat} (σ : Equiv.Perm (Fin n)) {x y : Fin n}
    (h : y ∈ orbitOf σ x) : x ∈ orbitOf σ y := by
  rw [mem_orbitOf] at h ⊢
  rcases h with ⟨k, rfl⟩
  rcases exists_pos_iterate_eq_self σ x with ⟨p, hppos, hp⟩
  refine ⟨k * p - k, ?_⟩
  have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hppos
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  exact iterate_mul_eq_self σ hp k

private lemma mem_orbitOf_trans {n : Nat} (σ : Equiv.Perm (Fin n)) {x y z : Fin n}
    (h1 : y ∈ orbitOf σ x) (h2 : z ∈ orbitOf σ y) : z ∈ orbitOf σ x := by
  rw [mem_orbitOf] at h1 h2 ⊢
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k2 + k1, Function.iterate_add_apply σ k2 k1 x⟩

private lemma orbitOf_eq_of_mem {n : Nat} (σ : Equiv.Perm (Fin n)) {x y : Fin n}
    (h : y ∈ orbitOf σ x) : orbitOf σ y = orbitOf σ x := by
  ext z
  exact ⟨fun hz => mem_orbitOf_trans σ h hz, fun hz => mem_orbitOf_trans σ (mem_orbitOf_symm σ h) hz⟩

private lemma orbitOf_disjoint_or_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    orbitOf σ x = orbitOf σ y ∨ Disjoint (orbitOf σ x) (orbitOf σ y) := by
  by_cases h : Disjoint (orbitOf σ x) (orbitOf σ y)
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨z, hzx, hzy⟩
    exact (orbitOf_eq_of_mem σ hzx).symm.trans (orbitOf_eq_of_mem σ hzy)

private lemma orbitOf_step_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitOf σ (σ x) = orbitOf σ x :=
  orbitOf_eq_of_mem σ ((mem_orbitOf σ x (σ x)).mpr ⟨1, rfl⟩)

private lemma orbitOf_iterate_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : Nat) :
    orbitOf σ ((σ^[k]) x) = orbitOf σ x :=
  orbitOf_eq_of_mem σ ((mem_orbitOf σ x _).mpr ⟨k, rfl⟩)

private lemma orbitOf_period_props {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    let L := (orbitOf σ x).card
    0 < L ∧
    (σ^[L]) x = x ∧
    (∀ i < L, ∀ j < L, (σ^[i]) x = (σ^[j]) x → i = j) ∧
    (∀ y ∈ orbitOf σ x, ∃ k < L, (σ^[k]) x = y) ∧
    orbitOf σ x = (Finset.range L).image (fun k => (σ^[k]) x) := by
  classical
  have hex := exists_pos_iterate_eq_self σ x
  set p := Nat.find hex
  have hp_spec : 0 < p ∧ (σ^[p]) x = x := Nat.find_spec hex
  have hp_min : ∀ q, q < p → ¬ (0 < q ∧ (σ^[q]) x = x) := fun q hq => Nat.find_min hex hq
  have hinj : ∀ i < p, ∀ j < p, (σ^[i]) x = (σ^[j]) x → i = j := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (σ^[j - i]) x = x := by
        apply iterate_inj σ i
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
        exact hij.symm
      exact hp_min (j - i) (by omega) ⟨by omega, heq⟩
    · have heq : (σ^[i - j]) x = x := by
        apply iterate_inj σ j
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
        exact hij
      exact hp_min (i - j) (by omega) ⟨by omega, heq⟩
  have hmod : ∀ k : Nat, (σ^[k]) x = (σ^[k % p]) x := by
    intro k
    have hdiv : k = k % p + (k / p) * p := by
      have := Nat.div_add_mod k p
      rw [Nat.mul_comm] at this
      omega
    conv_lhs => rw [hdiv, Function.iterate_add_apply, iterate_mul_eq_self σ hp_spec.2]
  have himg : orbitOf σ x = (Finset.range p).image (fun k => (σ^[k]) x) := by
    ext y
    rw [mem_orbitOf, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k hp_spec.1), (hmod k).symm⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  have hcard : (orbitOf σ x).card = p := by
    rw [himg, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      exact hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
  dsimp only
  rw [hcard]
  refine ⟨hp_spec.1, hp_spec.2, hinj, ?_, himg⟩
  intro y hy
  rw [himg, Finset.mem_image] at hy
  rcases hy with ⟨k, hk, rfl⟩
  exact ⟨k, Finset.mem_range.mp hk, rfl⟩

end Orbits

section Part1

private lemma bool_flip_chain {n : Nat} (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n))
    (f : Fin n → Bool) (hf : ∀ z, (f (σ z) ≠ f z) ↔ σ z ∈ D) (x : Fin n) :
    ∀ m : Nat,
      f ((σ^[m]) x) =
        if ((Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D)).card % 2 = 0 then f x else !f x := by
  intro m
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    rfl
  | succ m ih =>
    have hstep : (σ^[m + 1]) x = σ ((σ^[m]) x) := Function.iterate_succ_apply' σ m x
    have hfilt : (Finset.range (m + 1)).filter (fun k => (σ^[k + 1]) x ∈ D) =
        if (σ^[m + 1]) x ∈ D then
          insert m ((Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D))
        else (Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : m ∉ (Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D) := by
      intro h
      have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      omega
    rw [hfilt]
    have hdiff := hf ((σ^[m]) x)
    rw [← hstep] at hdiff
    by_cases hmem : (σ^[m + 1]) x ∈ D
    · simp only [hmem, ite_true, Finset.card_insert_of_notMem hnotmem]
      have hne : f ((σ^[m + 1]) x) ≠ f ((σ^[m]) x) := hdiff.mpr hmem
      have hneg : f ((σ^[m + 1]) x) = !f ((σ^[m]) x) := by
        cases h1 : f ((σ^[m + 1]) x) <;> cases h2 : f ((σ^[m]) x) <;> simp_all
      rw [hneg, ih]
      by_cases hp : ((Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D)).card % 2 = 0
      · have hp1 : (((Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D)).card + 1) % 2 ≠ 0 := by omega
        simp only [hp, hp1, ite_true, ite_false]
      · have hp1 : (((Finset.range m).filter (fun k => (σ^[k + 1]) x ∈ D)).card + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ite_true, ite_false, Bool.not_not]
    · simp only [hmem, ite_false]
      have heq : f ((σ^[m + 1]) x) = f ((σ^[m]) x) := by
        by_contra hne
        exact hmem (hdiff.mp hne)
      rw [heq, ih]

private lemma exists_set_symmDiff_iff {n : Nat} (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    (∃ V : Finset (Fin n), (V \ V.image σ) ∪ (V.image σ \ V) = D) ↔
      ∀ x : Fin n, (orbitOf σ x ∩ D).card % 2 = 0 := by
  constructor
  · rintro ⟨V, hV⟩ x
    let f : Fin n → Bool := fun z => decide (z ∈ V)
    have hf : ∀ z, (f (σ z) ≠ f z) ↔ σ z ∈ D := by
      intro z
      rw [← hV]
      simp only [f, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
      have hmem : (∃ a ∈ V, σ a = σ z) ↔ z ∈ V :=
        ⟨fun ⟨a, ha, heq⟩ => (σ.injective heq) ▸ ha, fun hz => ⟨z, hz, rfl⟩⟩
      rw [hmem]
      by_cases h1 : σ z ∈ V <;> by_cases h2 : z ∈ V <;> simp [h1, h2]
    have hp := orbitOf_period_props σ x
    set L := (orbitOf σ x).card
    have hchain := bool_flip_chain σ D f hf x L
    rw [hp.2.1] at hchain
    have heven : ((Finset.range L).filter (fun k => (σ^[k + 1]) x ∈ D)).card % 2 = 0 := by
      by_contra hodd
      simp only [hodd, ite_false] at hchain
      cases hfx : f x <;> simp [hfx] at hchain
    have hcard_eq : ((Finset.range L).filter (fun k => (σ^[k + 1]) x ∈ D)).card =
        (orbitOf σ x ∩ D).card := by
      have himg : ((Finset.range L).filter (fun k => (σ^[k + 1]) x ∈ D)).image (fun k => (σ^[k + 1]) x) =
          orbitOf σ x ∩ D := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
        constructor
        · rintro ⟨k, ⟨_, hD⟩, rfl⟩
          exact ⟨(mem_orbitOf σ x _).mpr ⟨k + 1, rfl⟩, hD⟩
        · rintro ⟨hyO, hyD⟩
          rcases hp.2.2.2.1 y hyO with ⟨k, hk, rfl⟩
          cases k with
          | zero =>
            refine ⟨L - 1, ⟨by omega, ?_⟩, ?_⟩
            · have : L - 1 + 1 = L := by omega
              rw [this, hp.2.1]
              exact hyD
            · have : L - 1 + 1 = L := by omega
              rw [this, hp.2.1]
              rfl
          | succ k' =>
            exact ⟨k', ⟨by omega, hyD⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injOn]
      intro a ha b hb hab
      have haL : a < L := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL : b < L := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hab' : (σ^[a]) x = (σ^[b]) x := by
        apply σ.injective
        rw [← Function.iterate_succ_apply' σ a x, ← Function.iterate_succ_apply' σ b x]
        exact hab
      exact hp.2.2.1 a haL b hbL hab'
    rw [← hcard_eq]
    exact heven
  · intro heven
    let base : Fin n → Fin n := fun y => (orbitOf σ y).min' (orbitOf_nonempty σ y)
    have hbase_mem : ∀ y, base y ∈ orbitOf σ y := fun y => Finset.min'_mem _ _
    have hbase_step : ∀ y, base (σ y) = base y := by
      intro y
      simp only [base, orbitOf_step_eq]
    have hbase_orb : ∀ y, orbitOf σ (base y) = orbitOf σ y := fun y =>
      orbitOf_eq_of_mem σ (hbase_mem y)
    have hpos_ex : ∀ y : Fin n, ∃ k < (orbitOf σ (base y)).card, (σ^[k]) (base y) = y := by
      intro y
      have hy : y ∈ orbitOf σ (base y) := by rw [hbase_orb]; exact mem_orbitOf_self σ y
      exact (orbitOf_period_props σ (base y)).2.2.2.1 y hy
    let pos : Fin n → Nat := fun y => Classical.choose (hpos_ex y)
    have hpos_lt : ∀ y, pos y < (orbitOf σ (base y)).card := fun y => (Classical.choose_spec (hpos_ex y)).1
    have hpos_eq : ∀ y, (σ^[pos y]) (base y) = y := fun y => (Classical.choose_spec (hpos_ex y)).2
    let V : Finset (Fin n) := Finset.univ.filter (fun y =>
      ((Finset.Icc 1 (pos y)).filter (fun j => (σ^[j]) (base y) ∈ D)).card % 2 = 1)
    refine ⟨V, ?_⟩
    have hstep_iff : ∀ z : Fin n, (σ z ∈ V ↔ z ∉ V) ↔ σ z ∈ D := by
      intro z
      set b := base z
      have hb_sz : base (σ z) = b := hbase_step z
      set L := (orbitOf σ b).card
      have hp := orbitOf_period_props σ b
      set k := pos z
      have hkL : k < L := hpos_lt z
      have hkz : (σ^[k]) b = z := hpos_eq z
      have hsz_iter : (σ^[k + 1]) b = σ z := by
        rw [Function.iterate_succ_apply', hkz]
      by_cases hkl : k + 1 < L
      · have hpos_sz : pos (σ z) = k + 1 := by
          have h1 := hpos_eq (σ z)
          have h2 := hpos_lt (σ z)
          rw [hb_sz] at h1 h2
          exact hp.2.2.1 (pos (σ z)) h2 (k + 1) hkl (h1.trans hsz_iter.symm)
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter (fun j => (σ^[j]) b ∈ D) := by
          simp
        have hmem_sz : σ z ∈ V ↔
            ((Finset.Icc 1 (k + 1)).filter (fun j => (σ^[j]) b ∈ D)).card % 2 = 1 := by
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, hb_sz, hpos_sz]
        have hmem_z : z ∈ V ↔
            ((Finset.Icc 1 k).filter (fun j => (σ^[j]) b ∈ D)).card % 2 = 1 := by
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, b, k]
        rw [hmem_sz, hmem_z, hIcc, Finset.filter_insert, hsz_iter]
        by_cases hD : σ z ∈ D
        · simp only [hD, ite_true, Finset.card_insert_of_notMem hnotmem, iff_true]
          omega
        · simp only [hD, ite_false, iff_false]
          omega
      · have hk1L : k + 1 = L := by omega
        have hsz_b : σ z = b := by rw [← hsz_iter, hk1L, hp.2.1]
        have hpos_sz : pos (σ z) = 0 := by
          have h1 := hpos_eq (σ z)
          have h2 := hpos_lt (σ z)
          rw [hb_sz] at h1 h2
          exact hp.2.2.1 (pos (σ z)) h2 0 hp.1 (h1.trans hsz_b)
        have hsz_notV : σ z ∉ V := by
          simp [V, hb_sz, hpos_sz]
        have hmem_z : z ∈ V ↔
            ((Finset.Icc 1 (L - 1)).filter (fun j => (σ^[j]) b ∈ D)).card % 2 = 1 := by
          have hk_eq : k = L - 1 := by omega
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, ← hk_eq, b, k]
        have hrange_eq : Finset.range L = insert 0 (Finset.Icc 1 (L - 1)) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have hnot0 : 0 ∉ (Finset.Icc 1 (L - 1)).filter (fun j => (σ^[j]) b ∈ D) := by simp
        have htot_eq : ((Finset.range L).filter (fun j => (σ^[j]) b ∈ D)).card =
            (orbitOf σ b ∩ D).card := by
          have himg : ((Finset.range L).filter (fun j => (σ^[j]) b ∈ D)).image (fun j => (σ^[j]) b) =
              orbitOf σ b ∩ D := by
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
            constructor
            · rintro ⟨j, ⟨_, hjD⟩, rfl⟩
              exact ⟨(mem_orbitOf σ b _).mpr ⟨j, rfl⟩, hjD⟩
            · rintro ⟨hyO, hyD⟩
              rcases hp.2.2.2.1 y hyO with ⟨j, hjL, rfl⟩
              exact ⟨j, ⟨hjL, hyD⟩, rfl⟩
          rw [← himg, Finset.card_image_of_injOn]
          intro a ha b' hb' hab
          exact hp.2.2.1 a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
            b' (Finset.mem_range.mp (Finset.mem_filter.mp hb').1) hab
        have htot_even : ((Finset.range L).filter (fun j => (σ^[j]) b ∈ D)).card % 2 = 0 := by
          rw [htot_eq]
          exact heven b
        rw [hrange_eq, Finset.filter_insert] at htot_even
        simp only [Function.iterate_zero_apply] at htot_even
        simp only [hsz_notV, false_iff, not_not, hmem_z]
        rw [hsz_b]
        by_cases hD : b ∈ D
        · simp only [hD, ite_true, Finset.card_insert_of_notMem hnot0] at htot_even
          simp only [hD, iff_true]
          omega
        · simp only [hD, ite_false] at htot_even
          simp only [hD, iff_false]
          omega
    ext y
    obtain ⟨z, rfl⟩ := σ.surjective y
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
    have hmem : (∃ a ∈ V, σ a = σ z) ↔ z ∈ V :=
      ⟨fun ⟨a, ha, heq⟩ => (σ.injective heq) ▸ ha, fun hz => ⟨z, hz, rfl⟩⟩
    rw [hmem, ← hstep_iff z]
    tauto

private lemma part1 {n : Nat} (E : Fin n → Fin n → Prop) (D : Finset (Fin n)) :
    Occurs E D ↔
      ∃ π ρ, Good E π ∧ Good E ρ ∧ ∀ x : Fin n, (orbitOf (π.symm.trans ρ) x ∩ D).card % 2 = 0 := by
  constructor
  · rintro ⟨U, π, ρ, hπ, hρ, hD⟩
    refine ⟨π, ρ, hπ, hρ, ?_⟩
    rw [← exists_set_symmDiff_iff (π.symm.trans ρ) D]
    refine ⟨U.image π, ?_⟩
    have himg : (U.image π).image (π.symm.trans ρ) = U.image ρ := by
      ext y
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨π i, ⟨i, hi, rfl⟩, by simp⟩
    rw [himg]
    exact hD
  · rintro ⟨π, ρ, hπ, hρ, heven⟩
    rcases (exists_set_symmDiff_iff (π.symm.trans ρ) D).mpr heven with ⟨V, hV⟩
    refine ⟨V.image π.symm, π, ρ, hπ, hρ, ?_⟩
    have h1 : (V.image π.symm).image π = V := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hy; exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have h2 : (V.image π.symm).image ρ = V.image (π.symm.trans ρ) := by
      ext y
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨π.symm z, ⟨z, hz, rfl⟩, rfl⟩
    rw [h1, h2]
    exact hV

end Part1

section Components

private lemma mem_compOf {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) :
    y ∈ compOf E x ↔ Relation.ReflTransGen (Share E) x y := by
  unfold compOf
  simp

private lemma mem_compOf_self {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) :
    x ∈ compOf E x :=
  (mem_compOf E x x).mpr Relation.ReflTransGen.refl

private lemma compOf_nonempty {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) :
    (compOf E x).Nonempty :=
  ⟨x, mem_compOf_self E x⟩

private lemma share_symm {n : Nat} (E : Fin n → Fin n → Prop) {x y : Fin n}
    (h : Share E x y) : Share E y x := by
  rcases h with ⟨i, π, ρ, hπ, hρ, hx, hy⟩
  exact ⟨i, ρ, π, hρ, hπ, hy, hx⟩

private lemma rtg_share_symm {n : Nat} (E : Fin n → Fin n → Prop) {x y : Fin n}
    (h : Relation.ReflTransGen (Share E) x y) : Relation.ReflTransGen (Share E) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (share_symm E hstep) ih

private lemma compOf_eq_of_mem {n : Nat} (E : Fin n → Fin n → Prop) {x y : Fin n}
    (h : y ∈ compOf E x) : compOf E y = compOf E x := by
  rw [mem_compOf] at h
  ext z
  rw [mem_compOf, mem_compOf]
  exact ⟨fun hz => h.trans hz, fun hz => (rtg_share_symm E h).trans hz⟩

private lemma good_mem_comp {n : Nat} {E : Fin n → Fin n → Prop} {π₀ π : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (hπ : Good E π) (i : Fin n) :
    π i ∈ compOf E (π₀ i) :=
  (mem_compOf E _ _).mpr (Relation.ReflTransGen.single ⟨i, π₀, π, h0, hπ, rfl, rfl⟩)

private lemma good_mem_comp_iff {n : Nat} {E : Fin n → Fin n → Prop} {π₀ π : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (hπ : Good E π) (x i : Fin n) :
    π i ∈ compOf E x ↔ π₀ i ∈ compOf E x := by
  have h1 := good_mem_comp h0 hπ i
  constructor
  · intro h
    rw [← compOf_eq_of_mem E h]
    rw [mem_compOf] at h1 ⊢
    exact rtg_share_symm E h1
  · intro h
    rw [← compOf_eq_of_mem E h]
    exact h1

private lemma card_even_of_orbit_even {n : Nat} (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    ∀ (c : Nat) (S : Finset (Fin n)), S.card = c →
      (∀ y ∈ S, σ y ∈ S) →
      (∀ y ∈ S, (orbitOf σ y ∩ D).card % 2 = 0) →
      (S ∩ D).card % 2 = 0 := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro S hcard hinv heven
    by_cases hemp : S = ∅
    · subst hemp; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨y, hy⟩
      set O := orbitOf σ y
      have hOsub : O ⊆ S := by
        intro z hz
        rcases (mem_orbitOf σ y z).mp hz with ⟨k, rfl⟩
        clear hz
        induction k with
        | zero => exact hy
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact hinv _ ihk
      have hOne : O.Nonempty := orbitOf_nonempty σ y
      have hcard_lt : (S \ O).card < c := by
        rw [Finset.card_sdiff_of_subset hOsub]
        have := Finset.card_pos.mpr hOne
        have := Finset.card_le_card hOsub
        omega
      have hinv' : ∀ z ∈ S \ O, σ z ∈ S \ O := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzO⟩
        refine Finset.mem_sdiff.mpr ⟨hinv z hzS, ?_⟩
        intro hszO
        apply hzO
        have h1 : z ∈ orbitOf σ (σ z) := mem_orbitOf_symm σ ((mem_orbitOf σ z (σ z)).mpr ⟨1, rfl⟩)
        exact mem_orbitOf_trans σ hszO h1
      have heven' := ih (S \ O).card hcard_lt (S \ O) rfl hinv'
        (fun z hz => heven z (Finset.mem_sdiff.mp hz).1)
      have hsplit : S ∩ D = (O ∩ D) ∪ ((S \ O) ∩ D) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzS, hzD⟩
          by_cases hzO : z ∈ O
          · exact Or.inl ⟨hzO, hzD⟩
          · exact Or.inr ⟨⟨hzS, hzO⟩, hzD⟩
        · rintro (⟨hzO, hzD⟩ | ⟨⟨hzS, _⟩, hzD⟩)
          · exact ⟨hOsub hzO, hzD⟩
          · exact ⟨hzS, hzD⟩
      have hdisj : Disjoint (O ∩ D) ((S \ O) ∩ D) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hOy : (O ∩ D).card % 2 = 0 := heven y hy
      omega

private lemma part2_forward {n : Nat} (E : Fin n → Fin n → Prop) (D : Finset (Fin n))
    (hOcc : Occurs E D) : ∀ x : Fin n, (compOf E x ∩ D).card % 2 = 0 := by
  rcases (part1 E D).mp hOcc with ⟨π, ρ, hπ, hρ, heven⟩
  set σ := π.symm.trans ρ
  intro x
  apply card_even_of_orbit_even σ D (compOf E x).card (compOf E x) rfl
  · intro y hy
    have hstep : Share E y (σ y) := ⟨π.symm y, π, ρ, hπ, hρ, by simp, rfl⟩
    rw [mem_compOf] at hy ⊢
    exact hy.tail hstep
  · intro y _
    exact heven y

private def Viable {n : Nat} (E : Fin n → Fin n → Prop) (i y : Fin n) : Prop :=
  ∃ π, Good E π ∧ π i = y

private noncomputable def neighV {n : Nat} (E : Fin n → Fin n → Prop) (C A : Finset (Fin n)) :
    Finset (Fin n) :=
  @Finset.filter _ (fun y => ∃ i ∈ A, Viable E i y)
    (fun _ => Classical.propDecidable _) C

private lemma mem_neighV {n : Nat} (E : Fin n → Fin n → Prop) (C A : Finset (Fin n)) (y : Fin n) :
    y ∈ neighV E C A ↔ y ∈ C ∧ ∃ i ∈ A, Viable E i y := by
  unfold neighV
  simp

private lemma strict_hall {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (x₀ : Fin n) :
    let C := compOf E x₀
    let R := Finset.univ.filter (fun i : Fin n => π₀ i ∈ C)
    ∀ A ⊆ R, A.Nonempty → A ≠ R → A.card < (neighV E C A).card := by
  intro C R A hAR hAne hAneR
  have himg_sub : A.image π₀ ⊆ neighV E C A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiA, rfl⟩
    have hiR : i ∈ R := hAR hiA
    have hiC : π₀ i ∈ C := (Finset.mem_filter.mp hiR).2
    exact (mem_neighV E C A (π₀ i)).mpr ⟨hiC, i, hiA, π₀, h0, rfl⟩
  have hle : A.card ≤ (neighV E C A).card := by
    rw [← Finset.card_image_of_injective A π₀.injective]
    exact Finset.card_le_card himg_sub
  by_contra hnotlt
  have heq_card : (neighV E C A).card = A.card := by omega
  have heq_set : A.image π₀ = neighV E C A :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective A π₀.injective]; omega)
  have hno_cross : ∀ x ∈ neighV E C A, ∀ y ∈ C, Share E x y → y ∈ neighV E C A := by
    intro x hx y hyC hsh
    rcases hsh with ⟨i, π, ρ, hπ, hρ, rfl, rfl⟩
    have hAimg : A.image π ⊆ neighV E C A := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, hjA, rfl⟩
      have hjR : j ∈ R := hAR hjA
      have hjC : π₀ j ∈ C := (Finset.mem_filter.mp hjR).2
      have hπjC : π j ∈ C := (good_mem_comp_iff h0 hπ x₀ j).mpr hjC
      exact (mem_neighV E C A (π j)).mpr ⟨hπjC, j, hjA, π, hπ, rfl⟩
    have hAeq : A.image π = neighV E C A :=
      Finset.eq_of_subset_of_card_le hAimg (by rw [Finset.card_image_of_injective A π.injective]; omega)
    rw [← hAeq, Finset.mem_image] at hx
    rcases hx with ⟨j, hjA, hπeq⟩
    have hij : j = i := π.injective hπeq
    subst hij
    exact (mem_neighV E C A (ρ j)).mpr ⟨hyC, j, hjA, ρ, hρ, rfl⟩
  have hrtg_closed : ∀ x y, Relation.ReflTransGen (Share E) x y →
      x ∈ neighV E C A → y ∈ C → y ∈ neighV E C A := by
    intro x y hrtg
    induction hrtg with
    | refl => intro hx _; exact hx
    | @tail b c hab hbc ih =>
      intro hx hcC
      have hbC : b ∈ C := by
        rw [mem_compOf] at hcC ⊢
        exact hcC.trans (Relation.ReflTransGen.single (share_symm E hbc))
      exact hno_cross b (ih hx hbC) c hcC hbc
  rcases hAne with ⟨i₀, hi₀A⟩
  have hi₀N : π₀ i₀ ∈ neighV E C A := himg_sub (Finset.mem_image.mpr ⟨i₀, hi₀A, rfl⟩)
  have hR_sub_A : R ⊆ A := by
    intro j hjR
    have hjC : π₀ j ∈ C := (Finset.mem_filter.mp hjR).2
    have hi₀C : π₀ i₀ ∈ C := (Finset.mem_filter.mp (hAR hi₀A)).2
    have hpath : Relation.ReflTransGen (Share E) (π₀ i₀) (π₀ j) := by
      rw [mem_compOf] at hi₀C hjC
      exact (rtg_share_symm E hi₀C).trans hjC
    have hjN : π₀ j ∈ neighV E C A := hrtg_closed _ _ hpath hi₀N hjC
    rw [← heq_set, Finset.mem_image] at hjN
    rcases hjN with ⟨k, hkA, hkeq⟩
    exact (π₀.injective hkeq) ▸ hkA
  exact hAneR (Finset.Subset.antisymm hAR hR_sub_A)

private lemma delete_pair_perm {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (x₀ : Fin n) {r c : Fin n}
    (hr : π₀ r ∈ compOf E x₀) (hc : c ∈ compOf E x₀) :
    ∃ N : Equiv.Perm (Fin n),
      N r = c ∧
      (∀ i, i ≠ r → E i (N i)) ∧
      (∀ i, N i ∈ compOf E x₀ ↔ π₀ i ∈ compOf E x₀) := by
  set C := compOf E x₀
  set R := Finset.univ.filter (fun i : Fin n => π₀ i ∈ C)
  have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  let ι := {i : Fin n // i ∈ R.erase r}
  let t : ι → Finset (Fin n) := fun i => (neighV E C {i.1}).erase c
  have hHall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    set A : Finset (Fin n) := s.image Subtype.val
    have hcardA : A.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hAR : A ⊆ R := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
      exact Finset.mem_of_mem_erase x.2
    have hrnotA : r ∉ A := by
      intro hrA
      rcases Finset.mem_image.mp hrA with ⟨x, _, hxr⟩
      exact (Finset.mem_erase.mp x.2).1 hxr
    have hbiUnion_eq : s.biUnion t = (neighV E C A).erase c := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_erase, mem_neighV, t]
      constructor
      · rintro ⟨x, hxs, hne, hyC, i, hi, hvi⟩
        have hix : i = x.1 := Finset.mem_singleton.mp hi
        subst hix
        exact ⟨hne, hyC, x.1, Finset.mem_image.mpr ⟨x, hxs, rfl⟩, hvi⟩
      · rintro ⟨hne, hyC, i, hiA, hvi⟩
        rcases Finset.mem_image.mp hiA with ⟨x, hxs, rfl⟩
        exact ⟨x, hxs, hne, hyC, x.1, Finset.mem_singleton_self _, hvi⟩
    rw [hbiUnion_eq, ← hcardA]
    by_cases hAne : A.Nonempty
    · have hAneR : A ≠ R := fun h => hrnotA (h ▸ hrR)
      have hlt : A.card < (neighV E C A).card := strict_hall h0 x₀ A hAR hAne hAneR
      have hcard_erase : (neighV E C A).card - 1 ≤ ((neighV E C A).erase c).card := by
        by_cases hcN : c ∈ neighV E C A
        · rw [Finset.card_erase_of_mem hcN]
        · rw [Finset.erase_eq_of_notMem hcN]; omega
      omega
    · have hAemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      rw [hAemp]; simp
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall with ⟨f, hfInj, hfMem⟩
  let fn : Fin n → Fin n := fun i =>
    if i = r then c
    else if hi : i ∈ R.erase r then f ⟨i, hi⟩
    else π₀ i
  have hfn_C : ∀ i, fn i ∈ C ↔ i ∈ R := by
    intro i
    unfold fn
    by_cases h1 : i = r
    · subst h1
      simp only [ite_true]
      exact ⟨fun _ => hrR, fun _ => hc⟩
    · simp only [h1, ite_false]
      by_cases h2 : i ∈ R.erase r
      · simp only [h2, dite_true]
        have hm := hfMem ⟨i, h2⟩
        have hC' := (mem_neighV E C {i} _).mp (Finset.mem_erase.mp hm).2
        exact ⟨fun _ => Finset.mem_of_mem_erase h2, fun _ => hC'.1⟩
      · simp only [h2, dite_false]
        have hi_notR : i ∉ R := fun hiR => h2 (Finset.mem_erase.mpr ⟨h1, hiR⟩)
        have hπ_notC : π₀ i ∉ C := fun hC' => hi_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hC'⟩)
        exact ⟨fun h => absurd h hπ_notC, fun h => absurd h hi_notR⟩
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    by_cases h1 : i = r
    · subst i
      have hfn_i : fn r = c := by simp [fn]
      rw [hfn_i] at hij
      by_contra hne
      have hne' : j ≠ r := Ne.symm hne
      by_cases h2 : j ∈ R.erase r
      · have hfn_j : fn j = f ⟨j, h2⟩ := by dsimp only [fn]; simp only [hne', ite_false, dite_eq_left_of_eq_true (eq_true h2)]
        rw [hfn_j] at hij
        exact (Finset.mem_erase.mp (hfMem ⟨j, h2⟩)).1 hij.symm
      · have hj_notR : j ∉ R := fun hjR => h2 (Finset.mem_erase.mpr ⟨hne', hjR⟩)
        have hfn_j : fn j = π₀ j := by dsimp only [fn]; simp only [hne', ite_false, dite_eq_right_of_eq_false (eq_false h2)]
        rw [hfn_j] at hij
        exact hj_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij ▸ hc⟩)
    · by_cases h2 : j = r
      · subst j
        have hfn_j : fn r = c := by simp [fn]
        rw [hfn_j] at hij
        by_cases hi2 : i ∈ R.erase r
        · have hfn_i : fn i = f ⟨i, hi2⟩ := by dsimp only [fn]; simp only [h1, ite_false, dite_eq_left_of_eq_true (eq_true hi2)]
          rw [hfn_i] at hij
          exact absurd hij (Finset.mem_erase.mp (hfMem ⟨i, hi2⟩)).1
        · have hi_notR : i ∉ R := fun hiR => hi2 (Finset.mem_erase.mpr ⟨h1, hiR⟩)
          have hfn_i : fn i = π₀ i := by dsimp only [fn]; simp only [h1, ite_false, dite_eq_right_of_eq_false (eq_false hi2)]
          rw [hfn_i] at hij
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij ▸ hc⟩) hi_notR
      · by_cases hi2 : i ∈ R.erase r
        · have hjR : j ∈ R := (hfn_C j).mp (hij ▸ (hfn_C i).mpr (Finset.mem_of_mem_erase hi2))
          have hj2 : j ∈ R.erase r := Finset.mem_erase.mpr ⟨h2, hjR⟩
          have hfi : fn i = f ⟨i, hi2⟩ := by dsimp only [fn]; simp only [h1, ite_false, dite_eq_left_of_eq_true (eq_true hi2)]
          have hfj : fn j = f ⟨j, hj2⟩ := by dsimp only [fn]; simp only [h2, ite_false, dite_eq_left_of_eq_true (eq_true hj2)]
          rw [hfi, hfj] at hij
          exact congrArg Subtype.val (hfInj hij)
        · have hj2 : j ∉ R.erase r := by
            intro hj2
            have hiR : i ∈ R := (hfn_C i).mp (hij.symm ▸ (hfn_C j).mpr (Finset.mem_of_mem_erase hj2))
            exact hi2 (Finset.mem_erase.mpr ⟨h1, hiR⟩)
          have hfi : fn i = π₀ i := by dsimp only [fn]; simp only [h1, ite_false, dite_eq_right_of_eq_false (eq_false hi2)]
          have hfj : fn j = π₀ j := by dsimp only [fn]; simp only [h2, ite_false, dite_eq_right_of_eq_false (eq_false hj2)]
          rw [hfi, hfj] at hij
          exact π₀.injective hij
  let N : Equiv.Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
  refine ⟨N, ?_, ?_, ?_⟩
  · change fn r = c; simp [fn]
  · intro i hir
    change E i (fn i)
    by_cases hi2 : i ∈ R.erase r
    · have hfi : fn i = f ⟨i, hi2⟩ := by dsimp only [fn]; simp only [hir, ite_false, dite_eq_left_of_eq_true (eq_true hi2)]
      rw [hfi]
      have hm := (mem_neighV E C {i} _).mp (Finset.mem_erase.mp (hfMem ⟨i, hi2⟩)).2
      rcases hm.2 with ⟨j, hj, π, hπ, hπj⟩
      have hji : j = i := Finset.mem_singleton.mp hj
      subst hji
      rw [← hπj]
      exact hπ j
    · have hfi : fn i = π₀ i := by dsimp only [fn]; simp only [hir, ite_false, dite_eq_right_of_eq_false (eq_false hi2)]
      rw [hfi]
      exact h0 i
  · intro i
    change fn i ∈ C ↔ π₀ i ∈ C
    rw [hfn_C i]
    simp [R]

end Components

section TwoCols

private lemma two_col_same_orbit {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (x₀ : Fin n) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ compOf E x₀) (hc₂ : c₂ ∈ compOf E x₀) (hne : c₁ ≠ c₂) :
    ∃ π ρ, Good E π ∧ Good E ρ ∧ c₂ ∈ orbitOf (π.symm.trans ρ) c₁ := by
  set r₁ := π₀.symm c₁
  set r₂ := π₀.symm c₂
  have hr₁_eq : π₀ r₁ = c₁ := π₀.apply_symm_apply c₁
  have hr₂_eq : π₀ r₂ = c₂ := π₀.apply_symm_apply c₂
  have hr_ne : r₁ ≠ r₂ := fun h => hne (by rw [← hr₁_eq, ← hr₂_eq, h])
  have hE1 : E r₁ c₁ := hr₁_eq ▸ h0 r₁
  have hE2 : E r₂ c₂ := hr₂_eq ▸ h0 r₂
  rcases delete_pair_perm h0 x₀ (hr₁_eq ▸ hc₁) hc₂ with ⟨N₁, hN₁_r1, hN₁_E, _⟩
  rcases delete_pair_perm h0 x₀ (hr₂_eq ▸ hc₂) hc₁ with ⟨N₂, hN₂_r2, hN₂_E, _⟩
  set α : Equiv.Perm (Fin n) := N₂.trans N₁.symm
  have hα_apply : ∀ i, N₁ (α i) = N₂ i := fun i => by simp [α]
  by_cases hsame : r₂ ∈ orbitOf α r₁
  · set S := orbitOf α r₁
    have hp := orbitOf_period_props α r₁
    set L := S.card
    rcases hp.2.2.2.1 r₂ hsame with ⟨t, htL, ht_eq⟩
    have ht_pos : 0 < t := by
      by_contra h0t
      have ht0 : t = 0 := by omega
      subst ht0
      exact hr_ne ht_eq
    have ht_lt : t + 1 < L := by
      by_contra hge
      have ht1L : t.succ = L := by omega
      have hstep : N₂ r₂ = N₁ r₁ := by
        rw [← hα_apply r₂, ← ht_eq, ← Function.iterate_succ_apply' α t r₁, ht1L, hp.2.1]
      rw [hN₂_r2, hN₁_r1] at hstep
      exact hne hstep
    set Arc₁ : Finset (Fin n) := (Finset.range t).image (fun k => (α^[k]) r₁)
    set Arc₂' : Finset (Fin n) := (Finset.Ico (t + 1) L).image (fun k => (α^[k]) r₁)
    have hr1_Arc1 : r₁ ∈ Arc₁ := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ht_pos, rfl⟩
    have hr2_notArc1 : r₂ ∉ Arc₁ := by
      intro h
      rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
      have hkL : k < L := by have := Finset.mem_range.mp hk; omega
      have := hp.2.2.1 k hkL t htL (hkeq.trans ht_eq.symm)
      have := Finset.mem_range.mp hk
      omega
    have hr1_notArc2' : r₁ ∉ Arc₂' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
      have hk_b := Finset.mem_Ico.mp hk
      have := hp.2.2.1 k hk_b.2 0 hp.1 hkeq
      omega
    have hr2_notArc2' : r₂ ∉ Arc₂' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
      have hk_b := Finset.mem_Ico.mp hk
      have := hp.2.2.1 k hk_b.2 t htL (hkeq.trans ht_eq.symm)
      omega
    have hN2_r2_eq : N₁ ((α^[t + 1]) r₁) = c₁ := by
      rw [Function.iterate_succ_apply', ht_eq, hα_apply, hN₂_r2]
    let piFn : Fin n → Fin n := fun i =>
      if i = r₁ then c₁
      else if i ∈ Arc₂' then N₂ i
      else N₁ i
    let rhoFn : Fin n → Fin n := fun i =>
      if i = r₂ then c₂
      else if i ∈ Arc₁ then N₂ i
      else N₁ i
    have hpi_img_in_S : ∀ i, piFn i ∈ S.image N₁ ↔ i ∈ S := by
      intro i
      unfold piFn
      by_cases h1 : i = r₁
      · subst h1
        simp only [ite_true]
        refine ⟨fun _ => mem_orbitOf_self α r₁, fun _ => ?_⟩
        rw [← hN2_r2_eq]
        exact Finset.mem_image.mpr ⟨(α^[t + 1]) r₁, (mem_orbitOf α r₁ _).mpr ⟨t + 1, rfl⟩, rfl⟩
      · simp only [h1, ite_false]
        by_cases h2 : i ∈ Arc₂'
        · simp only [h2, ite_true]
          rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
          have hk_b := Finset.mem_Ico.mp hk
          have hiS : (α^[k]) r₁ ∈ S := (mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩
          refine ⟨fun _ => hiS, fun _ => ?_⟩
          rw [← hα_apply, ← Function.iterate_succ_apply' α k r₁]
          exact Finset.mem_image.mpr ⟨(α^[k + 1]) r₁, (mem_orbitOf α r₁ _).mpr ⟨k + 1, rfl⟩, rfl⟩
        · simp only [h2, ite_false]
          exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩; exact (N₁.injective hjeq) ▸ hj,
            fun h => Finset.mem_image.mpr ⟨i, h, rfl⟩⟩
    have hpi_inj : Function.Injective piFn := by
      intro i j hij
      by_cases hiS : i ∈ S
      · have hjS : j ∈ S := (hpi_img_in_S j).mp (hij ▸ (hpi_img_in_S i).mpr hiS)
        rcases hp.2.2.2.1 i hiS with ⟨ki, hkiL, rfl⟩
        rcases hp.2.2.2.1 j hjS with ⟨kj, hkjL, rfl⟩
        have hpi_k : ∀ k < L, piFn ((α^[k]) r₁) =
            N₁ ((α^[if k = 0 then t + 1 else if t + 1 ≤ k then (k + 1) % L else k]) r₁) := by
          intro k hkL
          unfold piFn
          by_cases hk0 : k = 0
          · subst hk0; simp only [Function.iterate_zero_apply, ite_true, hN2_r2_eq]
          · have hne1 : (α^[k]) r₁ ≠ r₁ := fun h => hk0 (hp.2.2.1 k hkL 0 hp.1 h)
            simp only [hk0, hne1, ite_false]
            by_cases hkt : t + 1 ≤ k
            · have hmem : (α^[k]) r₁ ∈ Arc₂' := Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hkt, hkL⟩, rfl⟩
              simp only [hkt, hmem, ite_true]
              rw [← hα_apply, ← Function.iterate_succ_apply' α k r₁]
              by_cases hkl : k + 1 < L
              · rw [Nat.mod_eq_of_lt hkl]
              · have hk1L : k + 1 = L := by omega
                have hk1L' : k.succ = L := hk1L
                rw [hk1L, Nat.mod_self, hk1L', hp.2.1]
                rfl
            · have hnot : (α^[k]) r₁ ∉ Arc₂' := by
                intro h
                rcases Finset.mem_image.mp h with ⟨m, hm, hmeq⟩
                have hm_b := Finset.mem_Ico.mp hm
                have := hp.2.2.1 k hkL m hm_b.2 hmeq.symm
                omega
              simp only [hkt, hnot, ite_false]
        rw [hpi_k ki hkiL, hpi_k kj hkjL] at hij
        have heq_idx := hp.2.2.1 _ (by split_ifs <;> first | exact ht_lt | exact Nat.mod_lt _ hp.1 | exact hkiL)
          _ (by split_ifs <;> first | exact ht_lt | exact Nat.mod_lt _ hp.1 | exact hkjL)
          (N₁.injective hij)
        have hki_eq_kj : ki = kj := by
          by_cases a0 : ki = 0 <;> by_cases b0 : kj = 0
          · omega
          · simp only [a0, b0, ite_true, ite_false] at heq_idx
            split_ifs at heq_idx with hbt
            · by_cases hbl : kj + 1 < L
              · rw [Nat.mod_eq_of_lt hbl] at heq_idx; omega
              · have : kj + 1 = L := by omega
                rw [this, Nat.mod_self] at heq_idx; omega
            · omega
          · simp only [a0, b0, ite_true, ite_false] at heq_idx
            split_ifs at heq_idx with hat
            · by_cases hal : ki + 1 < L
              · rw [Nat.mod_eq_of_lt hal] at heq_idx; omega
              · have : ki + 1 = L := by omega
                rw [this, Nat.mod_self] at heq_idx; omega
            · omega
          · simp only [a0, b0, ite_false] at heq_idx
            split_ifs at heq_idx with hat hbt hbt
            · by_cases hal : ki + 1 < L <;> by_cases hbl : kj + 1 < L
              · rw [Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hbl] at heq_idx; omega
              · have : kj + 1 = L := by omega
                rw [Nat.mod_eq_of_lt hal, this, Nat.mod_self] at heq_idx; omega
              · have : ki + 1 = L := by omega
                rw [this, Nat.mod_self, Nat.mod_eq_of_lt hbl] at heq_idx; omega
              · omega
            · by_cases hal : ki + 1 < L
              · rw [Nat.mod_eq_of_lt hal] at heq_idx; omega
              · have : ki + 1 = L := by omega
                rw [this, Nat.mod_self] at heq_idx; omega
            · by_cases hbl : kj + 1 < L
              · rw [Nat.mod_eq_of_lt hbl] at heq_idx; omega
              · have : kj + 1 = L := by omega
                rw [this, Nat.mod_self] at heq_idx; omega
            · exact heq_idx
        rw [hki_eq_kj]
      · have hjnotS : j ∉ S := fun hjS => hiS ((hpi_img_in_S i).mp (hij.symm ▸ (hpi_img_in_S j).mpr hjS))
        have hi1 : i ≠ r₁ := fun h => hiS (h ▸ mem_orbitOf_self α r₁)
        have hj1 : j ≠ r₁ := fun h => hjnotS (h ▸ mem_orbitOf_self α r₁)
        have hi2 : i ∉ Arc₂' := fun h => by
          rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hiS ((mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩)
        have hj2 : j ∉ Arc₂' := fun h => by
          rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hjnotS ((mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩)
        have hpi_i : piFn i = N₁ i := by simp [piFn, hi1, hi2]
        have hpi_j : piFn j = N₁ j := by simp [piFn, hj1, hj2]
        rw [hpi_i, hpi_j] at hij
        exact N₁.injective hij
    have hrho_img_in_S : ∀ i, rhoFn i ∈ S.image N₁ ↔ i ∈ S := by
      intro i
      unfold rhoFn
      by_cases h1 : i = r₂
      · subst h1
        simp only [ite_true]
        refine ⟨fun _ => hsame, fun _ => ?_⟩
        rw [← hN₁_r1]
        exact Finset.mem_image.mpr ⟨r₁, mem_orbitOf_self α r₁, rfl⟩
      · simp only [h1, ite_false]
        by_cases h2 : i ∈ Arc₁
        · simp only [h2, ite_true]
          rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
          have hiS : (α^[k]) r₁ ∈ S := (mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩
          refine ⟨fun _ => hiS, fun _ => ?_⟩
          rw [← hα_apply, ← Function.iterate_succ_apply' α k r₁]
          exact Finset.mem_image.mpr ⟨(α^[k + 1]) r₁, (mem_orbitOf α r₁ _).mpr ⟨k + 1, rfl⟩, rfl⟩
        · simp only [h2, ite_false]
          exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩; exact (N₁.injective hjeq) ▸ hj,
            fun h => Finset.mem_image.mpr ⟨i, h, rfl⟩⟩
    have hrho_inj : Function.Injective rhoFn := by
      intro i j hij
      by_cases hiS : i ∈ S
      · have hjS : j ∈ S := (hrho_img_in_S j).mp (hij ▸ (hrho_img_in_S i).mpr hiS)
        rcases hp.2.2.2.1 i hiS with ⟨ki, hkiL, rfl⟩
        rcases hp.2.2.2.1 j hjS with ⟨kj, hkjL, rfl⟩
        have hrho_k : ∀ k < L, rhoFn ((α^[k]) r₁) =
            N₁ ((α^[if k = t then 0 else if k < t then k + 1 else k]) r₁) := by
          intro k hkL
          unfold rhoFn
          by_cases hkt : k = t
          · subst hkt; simp [ht_eq, hN₁_r1]
          · have hne2 : (α^[k]) r₁ ≠ r₂ := fun h => hkt (hp.2.2.1 k hkL t htL (h.trans ht_eq.symm))
            simp only [hkt, hne2, ite_false]
            by_cases hklt : k < t
            · have hmem : (α^[k]) r₁ ∈ Arc₁ := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hklt, rfl⟩
              simp only [hklt, hmem, ite_true]
              rw [← hα_apply, ← Function.iterate_succ_apply' α k r₁]
            · have hnot : (α^[k]) r₁ ∉ Arc₁ := by
                intro h
                rcases Finset.mem_image.mp h with ⟨m, hm, hmeq⟩
                have hmL : m < L := by have := Finset.mem_range.mp hm; omega
                have := hp.2.2.1 k hkL m hmL hmeq.symm
                have := Finset.mem_range.mp hm
                omega
              simp only [hklt, hnot, ite_false]
        rw [hrho_k ki hkiL, hrho_k kj hkjL] at hij
        have heq_idx := hp.2.2.1 _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) (N₁.injective hij)
        have hki_eq_kj : ki = kj := by
          split_ifs at heq_idx <;> omega
        rw [hki_eq_kj]
      · have hjnotS : j ∉ S := fun hjS => hiS ((hrho_img_in_S i).mp (hij.symm ▸ (hrho_img_in_S j).mpr hjS))
        have hi1 : i ≠ r₂ := fun h => hiS (h ▸ hsame)
        have hj1 : j ≠ r₂ := fun h => hjnotS (h ▸ hsame)
        have hi2 : i ∉ Arc₁ := fun h => by
          rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hiS ((mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩)
        have hj2 : j ∉ Arc₁ := fun h => by
          rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hjnotS ((mem_orbitOf α r₁ _).mpr ⟨k, rfl⟩)
        have hri : rhoFn i = N₁ i := by simp [rhoFn, hi1, hi2]
        have hrj : rhoFn j = N₁ j := by simp [rhoFn, hj1, hj2]
        rw [hri, hrj] at hij
        exact N₁.injective hij
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective piFn (Finite.injective_iff_bijective.mp hpi_inj)
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective rhoFn (Finite.injective_iff_bijective.mp hrho_inj)
    have hπ_good : Good E π := by
      intro i
      change E i (piFn i)
      unfold piFn
      by_cases h1 : i = r₁
      · subst h1; simp [hE1]
      · simp only [h1, ite_false]
        by_cases h2 : i ∈ Arc₂'
        · simp only [h2, ite_true]
          exact hN₂_E i (fun h => hr2_notArc2' (h ▸ h2))
        · simp only [h2, ite_false]
          exact hN₁_E i h1
    have hρ_good : Good E ρ := by
      intro i
      change E i (rhoFn i)
      unfold rhoFn
      by_cases h1 : i = r₂
      · subst h1; simp [hE2]
      · simp only [h1, ite_false]
        by_cases h2 : i ∈ Arc₁
        · simp only [h2, ite_true]
          exact hN₂_E i h1
        · simp only [h2, ite_false]
          exact hN₁_E i (fun h => h2 (h ▸ hr1_Arc1))
    refine ⟨π, ρ, hπ_good, hρ_good, ?_⟩
    set σ := π.symm.trans ρ
    have hwalk : ∀ k ≤ t, 1 ≤ k → (σ^[k]) c₁ = N₁ ((α^[k]) r₁) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk _
        cases k with
        | zero =>
          have hpi_r1 : π r₁ = c₁ := by change piFn r₁ = c₁; simp [piFn]
          have hsym : π.symm c₁ = r₁ := by rw [← hpi_r1, Equiv.symm_apply_apply]
          have hrho_r1 : ρ r₁ = N₂ r₁ := by change rhoFn r₁ = N₂ r₁; simp [rhoFn, hr_ne, hr1_Arc1]
          simp only [Nat.zero_add, Function.iterate_one, σ, Equiv.trans_apply, hsym, hrho_r1]
          exact (hα_apply r₁).symm
        | succ k' =>
          have hprev := ih (by omega) (by omega)
          rw [Function.iterate_succ_apply', hprev]
          set u := (α^[k' + 1]) r₁
          have hu_ne1 : u ≠ r₁ := fun h => by
            have := hp.2.2.1 (k' + 1) (by omega) 0 hp.1 h; omega
          have hu_ne2 : u ≠ r₂ := fun h => by
            have := hp.2.2.1 (k' + 1) (by omega) t htL (h.trans ht_eq.symm); omega
          have hu_notA2 : u ∉ Arc₂' := by
            intro h
            rcases Finset.mem_image.mp h with ⟨m, hm, hmeq⟩
            have hm_b := Finset.mem_Ico.mp hm
            have := hp.2.2.1 (k' + 1) (by omega) m hm_b.2 hmeq.symm
            omega
          have hu_A1 : u ∈ Arc₁ := Finset.mem_image.mpr ⟨k' + 1, Finset.mem_range.mpr (by omega), rfl⟩
          have hpi_u : π u = N₁ u := by change piFn u = N₁ u; simp [piFn, hu_ne1, hu_notA2]
          have hsym : π.symm (N₁ u) = u := by rw [← hpi_u, Equiv.symm_apply_apply]
          have hrho_u : ρ u = N₂ u := by change rhoFn u = N₂ u; simp [rhoFn, hu_ne2, hu_A1]
          simp only [σ, Equiv.trans_apply, hsym, hrho_u, ← hα_apply, u]
          rw [← Function.iterate_succ_apply' α (k' + 1) r₁]
    have hstep_last : (σ^[t + 1]) c₁ = c₂ := by
      rw [Function.iterate_succ_apply', hwalk t le_rfl ht_pos, ht_eq]
      have hpi_r2 : π r₂ = N₁ r₂ := by change piFn r₂ = N₁ r₂; simp [piFn, hr_ne.symm, hr2_notArc2']
      have hsym : π.symm (N₁ r₂) = r₂ := by rw [← hpi_r2, Equiv.symm_apply_apply]
      have hrho_r2 : ρ r₂ = c₂ := by change rhoFn r₂ = c₂; simp [rhoFn]
      simp only [σ, Equiv.trans_apply, hsym, hrho_r2]
    exact (mem_orbitOf σ c₁ c₂).mpr ⟨t + 1, hstep_last⟩
  · set S₁ := orbitOf α r₁
    set S₂ := orbitOf α r₂
    have hdisj : Disjoint S₁ S₂ := by
      rcases orbitOf_disjoint_or_eq α r₁ r₂ with heq | hd
      · exfalso
        apply hsame
        change r₂ ∈ orbitOf α r₁
        rw [heq]
        exact mem_orbitOf_self α r₂
      · exact hd
    have hS_inv : ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ α i ∈ S) →
        ∀ i, N₂ i ∈ S.image N₁ ↔ i ∈ S := by
      intro S hinv i
      rw [← hα_apply i]
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩
        exact (hinv i).mpr ((N₁.injective hjeq) ▸ hj)
      · intro hi
        exact Finset.mem_image.mpr ⟨α i, (hinv i).mp hi, rfl⟩
    have hS1_inv : ∀ i, i ∈ S₁ ↔ α i ∈ S₁ := fun i =>
      ⟨fun hi => mem_orbitOf_trans α hi ((mem_orbitOf α i (α i)).mpr ⟨1, rfl⟩),
       fun hi => mem_orbitOf_trans α hi (mem_orbitOf_symm α ((mem_orbitOf α i (α i)).mpr ⟨1, rfl⟩))⟩
    have hS2_inv : ∀ i, i ∈ S₂ ↔ α i ∈ S₂ := fun i =>
      ⟨fun hi => mem_orbitOf_trans α hi ((mem_orbitOf α i (α i)).mpr ⟨1, rfl⟩),
       fun hi => mem_orbitOf_trans α hi (mem_orbitOf_symm α ((mem_orbitOf α i (α i)).mpr ⟨1, rfl⟩))⟩
    let piFn : Fin n → Fin n := fun i => if i ∈ S₁ then N₂ i else N₁ i
    let rhoFn : Fin n → Fin n := fun i =>
      if i = r₁ then c₁
      else if i = r₂ then c₂
      else if i ∈ S₂ then N₂ i
      else N₁ i
    have hpi_inj : Function.Injective piFn := by
      intro i j hij
      unfold piFn at hij
      by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₁
      · simp only [hi, hj, ite_true] at hij; exact N₂.injective hij
      · simp only [hi, hj, ite_true, ite_false] at hij
        have hmem : N₁ j ∈ S₁.image N₁ := hij ▸ (hS_inv S₁ hS1_inv i).mpr hi
        rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
        exact absurd ((N₁.injective hkeq) ▸ hk) hj
      · simp only [hi, hj, ite_true, ite_false] at hij
        have hmem : N₁ i ∈ S₁.image N₁ := hij.symm ▸ (hS_inv S₁ hS1_inv j).mpr hj
        rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
        exact absurd ((N₁.injective hkeq) ▸ hk) hi
      · simp only [hi, hj, ite_false] at hij; exact N₁.injective hij
    have hc1_in_S2 : c₁ ∈ S₂.image N₁ := by
      rw [← hN₂_r2]
      exact (hS_inv S₂ hS2_inv r₂).mpr (mem_orbitOf_self α r₂)
    have hc2_not_S2 : c₂ ∉ S₂.image N₁ := by
      intro h
      rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
      rw [← hN₁_r1] at hkeq
      have hkr1 : k = r₁ := N₁.injective hkeq
      exact Finset.disjoint_left.mp hdisj (mem_orbitOf_self α r₁) (hkr1 ▸ hk)
    have hrho_S2 : ∀ i, rhoFn i ∈ S₂.image N₁ ↔ (i = r₁ ∨ (i ≠ r₂ ∧ i ∈ S₂)) := by
      intro i
      unfold rhoFn
      by_cases h1 : i = r₁
      · subst h1; simp [hc1_in_S2]
      · simp only [h1, ite_false, false_or]
        by_cases h2 : i = r₂
        · subst h2; simp [hc2_not_S2]
        · simp only [h2, ite_false, ne_eq, not_false_eq_true, true_and]
          by_cases h3 : i ∈ S₂
          · simp only [h3, ite_true, iff_true]
            exact (hS_inv S₂ hS2_inv i).mpr h3
          · simp only [h3, ite_false, iff_false]
            intro hm
            rcases Finset.mem_image.mp hm with ⟨k, hk, hkeq⟩
            exact h3 ((N₁.injective hkeq) ▸ hk)
    have hrho_inj : Function.Injective rhoFn := by
      intro i j hij
      by_cases hi1 : i = r₁
      · subst i
        have hri : rhoFn r₁ = c₁ := by simp [rhoFn]
        rw [hri] at hij
        by_contra hne
        have hj1 : j ≠ r₁ := Ne.symm hne
        have hj_in := (hrho_S2 j).mp (hij ▸ hc1_in_S2)
        rcases hj_in with hj1' | ⟨hj2, hjS2⟩
        · exact hj1 hj1'
        · have hrj : rhoFn j = N₂ j := by simp [rhoFn, hj1, hj2, hjS2]
          rw [hrj, ← hN₂_r2] at hij
          exact hj2 (N₂.injective hij.symm)
      · by_cases hj1 : j = r₁
        · subst j
          have hrj : rhoFn r₁ = c₁ := by simp [rhoFn]
          rw [hrj] at hij
          have hi_in := (hrho_S2 i).mp (hij ▸ hc1_in_S2)
          rcases hi_in with hi1' | ⟨hi2, hiS2⟩
          · exact False.elim (hi1 hi1')
          · have hri : rhoFn i = N₂ i := by simp [rhoFn, hi1, hi2, hiS2]
            rw [hri, ← hN₂_r2] at hij
            exact False.elim (hi2 (N₂.injective hij))
        · by_cases hi2 : i = r₂
          · subst i
            have hri : rhoFn r₂ = c₂ := by simp [rhoFn, hi1]
            rw [hri] at hij
            by_contra hne
            have hj2 : j ≠ r₂ := Ne.symm hne
            have hjnotS2 : j ∉ S₂ := fun hjS2 =>
              hc2_not_S2 (hij ▸ (hrho_S2 j).mpr (Or.inr ⟨hj2, hjS2⟩))
            have hrj : rhoFn j = N₁ j := by simp [rhoFn, hj1, hj2, hjnotS2]
            rw [hrj, ← hN₁_r1] at hij
            exact hj1 (N₁.injective hij.symm)
          · by_cases hj2 : j = r₂
            · subst j
              have hrj : rhoFn r₂ = c₂ := by simp [rhoFn, hj1]
              rw [hrj] at hij
              have hinotS2 : i ∉ S₂ := fun hiS2 =>
                hc2_not_S2 (hij ▸ (hrho_S2 i).mpr (Or.inr ⟨hi2, hiS2⟩))
              have hri : rhoFn i = N₁ i := by simp [rhoFn, hi1, hi2, hinotS2]
              rw [hri, ← hN₁_r1] at hij
              exact False.elim (hi1 (N₁.injective hij))
            · by_cases hiS2 : i ∈ S₂
              · have hjS2 : j ∈ S₂ := by
                  rcases (hrho_S2 j).mp (hij ▸ (hrho_S2 i).mpr (Or.inr ⟨hi2, hiS2⟩)) with h | h
                  · exact absurd h hj1
                  · exact h.2
                have hri : rhoFn i = N₂ i := by simp [rhoFn, hi1, hi2, hiS2]
                have hrj : rhoFn j = N₂ j := by simp [rhoFn, hj1, hj2, hjS2]
                rw [hri, hrj] at hij
                exact N₂.injective hij
              · have hjnotS2 : j ∉ S₂ := fun hjS2 =>
                  hiS2 (by
                    rcases (hrho_S2 i).mp (hij.symm ▸ (hrho_S2 j).mpr (Or.inr ⟨hj2, hjS2⟩)) with h | h
                    · exact absurd h hi1
                    · exact h.2)
                have hri : rhoFn i = N₁ i := by simp [rhoFn, hi1, hi2, hiS2]
                have hrj : rhoFn j = N₁ j := by simp [rhoFn, hj1, hj2, hjnotS2]
                rw [hri, hrj] at hij
                exact N₁.injective hij
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective piFn (Finite.injective_iff_bijective.mp hpi_inj)
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective rhoFn (Finite.injective_iff_bijective.mp hrho_inj)
    have hπ_good : Good E π := by
      intro i
      change E i (piFn i)
      unfold piFn
      by_cases hi : i ∈ S₁
      · simp only [hi, ite_true]
        exact hN₂_E i (fun h => hsame (h ▸ hi))
      · simp only [hi, ite_false]
        exact hN₁_E i (fun h => hi (h ▸ mem_orbitOf_self α r₁))
    have hρ_good : Good E ρ := by
      intro i
      change E i (rhoFn i)
      unfold rhoFn
      by_cases h1 : i = r₁
      · subst h1; simp [hE1]
      · simp only [h1, ite_false]
        by_cases h2 : i = r₂
        · subst h2; simp [hE2]
        · simp only [h2, ite_false]
          by_cases h3 : i ∈ S₂
          · simp only [h3, ite_true]; exact hN₂_E i h2
          · simp only [h3, ite_false]; exact hN₁_E i h1
    refine ⟨π, ρ, hπ_good, hρ_good, ?_⟩
    set σ := π.symm.trans ρ
    apply mem_orbitOf_symm σ
    have hp := orbitOf_period_props α r₁
    set L₁ := S₁.card
    have hwalk : ∀ k < L₁, (σ^[k]) c₂ = N₂ ((α^[L₁ - 1 - k]) r₁) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Function.iterate_zero_apply, Nat.sub_zero]
        rw [← hN₁_r1, ← hα_apply, ← Function.iterate_succ_apply' α (L₁ - 1) r₁,
          show (L₁ - 1).succ = L₁ by have := hp.1; omega, hp.2.1]
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega)]
        set idx := L₁ - 1 - k
        have hidx_pos : 0 < idx := by omega
        set u := (α^[idx]) r₁
        have huS1 : u ∈ S₁ := (mem_orbitOf α r₁ _).mpr ⟨idx, rfl⟩
        have hu_ne1 : u ≠ r₁ := fun h => by
          have := hp.2.2.1 idx (by omega) 0 hp.1 h; omega
        have hu_ne2 : u ≠ r₂ := fun h => hsame (h ▸ huS1)
        have hu_notS2 : u ∉ S₂ := Finset.disjoint_left.mp hdisj huS1
        have hpi_u : π u = N₂ u := by change piFn u = N₂ u; simp [piFn, huS1]
        have hsym : π.symm (N₂ u) = u := by rw [← hpi_u, Equiv.symm_apply_apply]
        have hrho_u : ρ u = N₁ u := by change rhoFn u = N₁ u; simp [rhoFn, hu_ne1, hu_ne2, hu_notS2]
        simp only [σ, Equiv.trans_apply, hsym, hrho_u, u]
        have hstep_idx : idx = (L₁ - 1 - (k + 1)) + 1 := by omega
        rw [hstep_idx, Function.iterate_succ_apply', hα_apply]
    have hlast : (σ^[L₁]) c₂ = c₁ := by
      have hLpos := hp.1
      rw [show L₁ = (L₁ - 1) + 1 by omega, Function.iterate_succ_apply', hwalk (L₁ - 1) (by omega)]
      have hzero : L₁ - 1 - (L₁ - 1) = 0 := Nat.sub_self _
      rw [hzero, Function.iterate_zero_apply]
      have hr1S1 : r₁ ∈ S₁ := mem_orbitOf_self α r₁
      have hpi_r1 : π r₁ = N₂ r₁ := by change piFn r₁ = N₂ r₁; simp [piFn, hr1S1]
      have hsym : π.symm (N₂ r₁) = r₁ := by rw [← hpi_r1, Equiv.symm_apply_apply]
      have hrho_r1 : ρ r₁ = c₁ := by change rhoFn r₁ = c₁; simp [rhoFn]
      simp only [σ, Equiv.trans_apply, hsym, hrho_r1]
    exact (mem_orbitOf σ c₂ c₁).mpr ⟨L₁, hlast⟩

end TwoCols

section Part2

private lemma part2_backward {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (h0 : Good E π₀) (D : Finset (Fin n))
    (hle3 : ∀ x, (compOf E x ∩ D).card ≤ 3)
    (heven : ∀ x, (compOf E x ∩ D).card % 2 = 0) :
    Occurs E D := by
  have hpair_ex : ∀ b : Fin n, ∃ π ρ : Equiv.Perm (Fin n),
      Good E π ∧ Good E ρ ∧
      ∀ x ∈ compOf E b, (orbitOf (π.symm.trans ρ) x ∩ D).card % 2 = 0 := by
    intro b
    have hcard_cases : (compOf E b ∩ D).card = 0 ∨ (compOf E b ∩ D).card = 2 := by
      have h1 := hle3 b
      have h2 := heven b
      omega
    rcases hcard_cases with hzero | htwo
    · refine ⟨π₀, π₀, h0, h0, ?_⟩
      intro x hx
      have hOsub : orbitOf (π₀.symm.trans π₀) x ⊆ compOf E b := by
        intro y hy
        rcases (mem_orbitOf _ x y).mp hy with ⟨k, rfl⟩
        have htriv : ∀ m : Nat, ((π₀.symm.trans π₀)^[m]) x = x := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; simp
        rw [htriv k]
        exact hx
      have hemp : orbitOf (π₀.symm.trans π₀) x ∩ D = ∅ := by
        have h0' : compOf E b ∩ D = ∅ := Finset.card_eq_zero.mp hzero
        exact Finset.subset_empty.mp (by rw [← h0']; exact Finset.inter_subset_inter_right hOsub)
      rw [hemp]
      simp
    · rcases Finset.card_eq_two.mp htwo with ⟨c₁, c₂, hne, hpair⟩
      have hc₁ : c₁ ∈ compOf E b := (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_self c₁ {c₂})).1
      have hc₂ : c₂ ∈ compOf E b := (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).1
      rcases two_col_same_orbit h0 b hc₁ hc₂ hne with ⟨π, ρ, hπ, hρ, hc₂_in⟩
      refine ⟨π, ρ, hπ, hρ, ?_⟩
      set σ := π.symm.trans ρ
      have hOsub : ∀ x ∈ compOf E b, orbitOf σ x ⊆ compOf E b := by
        intro x hx y hy
        rcases (mem_orbitOf σ x y).mp hy with ⟨k, rfl⟩
        clear hy
        induction k with
        | zero => exact hx
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          have hstep : Share E ((σ^[k]) x) (σ ((σ^[k]) x)) :=
            ⟨π.symm ((σ^[k]) x), π, ρ, hπ, hρ, by simp, rfl⟩
          rw [mem_compOf] at ihk ⊢
          exact ihk.tail hstep
      intro x hx
      by_cases hxc : x ∈ orbitOf σ c₁
      · have hOeq : orbitOf σ x = orbitOf σ c₁ := orbitOf_eq_of_mem σ hxc
        have hinter : orbitOf σ x ∩ D = {c₁, c₂} := by
          apply Finset.Subset.antisymm
          · rw [← hpair]
            exact Finset.inter_subset_inter_right (hOsub x hx)
          · rw [hOeq]
            intro y hy
            rcases Finset.mem_insert.mp hy with hy1 | hy2
            · subst y
              exact Finset.mem_inter.mpr ⟨mem_orbitOf_self σ c₁, (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_self c₁ {c₂})).2⟩
            · have hyc2 : y = c₂ := Finset.mem_singleton.mp hy2
              subst y
              exact Finset.mem_inter.mpr ⟨hc₂_in, (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2⟩
        rw [hinter, Finset.card_pair hne]
      · have hdisj : Disjoint (orbitOf σ x) (orbitOf σ c₁) := by
          rcases orbitOf_disjoint_or_eq σ x c₁ with heq | hd
          · exfalso
            apply hxc
            rw [← heq]
            exact mem_orbitOf_self σ x
          · exact hd
        have hemp : orbitOf σ x ∩ D = ∅ := by
          ext y
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hyO hyD
          have hyCD : y ∈ compOf E b ∩ D := Finset.mem_inter.mpr ⟨hOsub x hx hyO, hyD⟩
          rw [hpair] at hyCD
          rcases Finset.mem_insert.mp hyCD with rfl | hy2
          · exact Finset.disjoint_left.mp hdisj hyO (mem_orbitOf_self σ y)
          · have hyc2 : y = c₂ := Finset.mem_singleton.mp hy2
            subst hyc2
            exact Finset.disjoint_left.mp hdisj hyO hc₂_in
        simp [hemp]
  let base : Fin n → Fin n := fun x => (compOf E x).min' (compOf_nonempty E x)
  have hbase_mem : ∀ x, base x ∈ compOf E x := fun x => Finset.min'_mem _ _
  have hbase_comp : ∀ x, compOf E (base x) = compOf E x := fun x => compOf_eq_of_mem E (hbase_mem x)
  have hbase_eq_of_mem : ∀ x y, y ∈ compOf E x → base y = base x := by
    intro x y hy
    simp only [base, compOf_eq_of_mem E hy]
  let πC (b : Fin n) : Equiv.Perm (Fin n) := Classical.choose (hpair_ex b)
  let ρC (b : Fin n) : Equiv.Perm (Fin n) := Classical.choose (Classical.choose_spec (hpair_ex b))
  have hC_spec : ∀ b, Good E (πC b) ∧ Good E (ρC b) ∧
      ∀ x ∈ compOf E b, (orbitOf ((πC b).symm.trans (ρC b)) x ∩ D).card % 2 = 0 :=
    fun b => Classical.choose_spec (Classical.choose_spec (hpair_ex b))
  let piFn : Fin n → Fin n := fun i => πC (base (π₀ i)) i
  let rhoFn : Fin n → Fin n := fun i => ρC (base (π₀ i)) i
  have hpi_inj : Function.Injective piFn := by
    intro i j hij
    have hiC : piFn i ∈ compOf E (π₀ i) := good_mem_comp h0 (hC_spec _).1 i
    have hjC : piFn j ∈ compOf E (π₀ j) := good_mem_comp h0 (hC_spec _).1 j
    have hbi : base (piFn i) = base (π₀ i) := hbase_eq_of_mem _ _ hiC
    have hbj : base (piFn j) = base (π₀ j) := hbase_eq_of_mem _ _ hjC
    have hb : base (π₀ i) = base (π₀ j) := by rw [← hbi, hij, hbj]
    unfold piFn at hij
    rw [hb] at hij
    exact (πC (base (π₀ j))).injective hij
  have hrho_inj : Function.Injective rhoFn := by
    intro i j hij
    have hiC : rhoFn i ∈ compOf E (π₀ i) := good_mem_comp h0 (hC_spec _).2.1 i
    have hjC : rhoFn j ∈ compOf E (π₀ j) := good_mem_comp h0 (hC_spec _).2.1 j
    have hbi : base (rhoFn i) = base (π₀ i) := hbase_eq_of_mem _ _ hiC
    have hbj : base (rhoFn j) = base (π₀ j) := hbase_eq_of_mem _ _ hjC
    have hb : base (π₀ i) = base (π₀ j) := by rw [← hbi, hij, hbj]
    unfold rhoFn at hij
    rw [hb] at hij
    exact (ρC (base (π₀ j))).injective hij
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective piFn (Finite.injective_iff_bijective.mp hpi_inj)
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective rhoFn (Finite.injective_iff_bijective.mp hrho_inj)
  have hπ_good : Good E π := fun i => (hC_spec (base (π₀ i))).1 i
  have hρ_good : Good E ρ := fun i => (hC_spec (base (π₀ i))).2.1 i
  rw [part1 E D]
  refine ⟨π, ρ, hπ_good, hρ_good, ?_⟩
  intro x
  set b := base x
  have hstep_eq : ∀ y ∈ compOf E b, (π.symm.trans ρ) y = ((πC b).symm.trans (ρC b)) y := by
    intro y hy
    set i := (πC b).symm y
    have hi_eq : πC b i = y := (πC b).apply_symm_apply y
    have hπ0i : π₀ i ∈ compOf E b := (good_mem_comp_iff h0 (hC_spec b).1 b i).mp (hi_eq ▸ hy)
    have hbi : base (π₀ i) = b := by
      have h1 := hbase_eq_of_mem b (π₀ i) hπ0i
      have h2 : base b = b := hbase_eq_of_mem x b (hbase_mem x)
      exact h1.trans h2
    have hπi : π i = y := by change πC (base (π₀ i)) i = y; rw [hbi, hi_eq]
    have hρi : ρ i = ρC b i := by change ρC (base (π₀ i)) i = ρC b i; rw [hbi]
    have hsym : π.symm y = i := by rw [← hπi, Equiv.symm_apply_apply]
    simp only [Equiv.trans_apply, hsym, hρi, i]
  have hiter_eq : ∀ k : Nat, ((π.symm.trans ρ)^[k]) x = (((πC b).symm.trans (ρC b))^[k]) x ∧
      ((π.symm.trans ρ)^[k]) x ∈ compOf E b := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [hbase_comp]
      exact mem_compOf_self E x
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep_eq _ ih.2, ih.1]
      refine ⟨rfl, ?_⟩
      have hstep : Share E (((πC b).symm.trans (ρC b))^[k] x) (((πC b).symm.trans (ρC b)) (((πC b).symm.trans (ρC b))^[k] x)) :=
        ⟨(πC b).symm _, πC b, ρC b, (hC_spec b).1, (hC_spec b).2.1, by simp, rfl⟩
      have hmem : ((πC b).symm.trans (ρC b))^[k] x ∈ compOf E b := ih.1 ▸ ih.2
      rw [mem_compOf] at hmem ⊢
      exact hmem.tail hstep
  have horb_eq : orbitOf (π.symm.trans ρ) x = orbitOf ((πC b).symm.trans (ρC b)) x := by
    ext y
    rw [mem_orbitOf, mem_orbitOf]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hiter_eq k).1.symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, (hiter_eq k).1⟩
  rw [horb_eq]
  exact (hC_spec b).2.2 x (by rw [hbase_comp]; exact mem_compOf_self E x)

private lemma main_thm (n : Nat) (E : Fin n → Fin n → Prop) (hGood : ∃ π, Good E π)
    (D : Finset (Fin n)) :
    (Occurs E D ↔ ∃ π ρ, Good E π ∧ Good E ρ ∧
      ∀ x : Fin n, (orbitOf (π.symm.trans ρ) x ∩ D).card % 2 = 0) ∧
    ((∀ x, (compOf E x ∩ D).card ≤ 3) →
      (Occurs E D ↔ ∀ x, (compOf E x ∩ D).card % 2 = 0)) := by
  refine ⟨part1 E D, ?_⟩
  intro hle3
  refine ⟨part2_forward E D, ?_⟩
  intro heven
  rcases hGood with ⟨π₀, h0⟩
  exact part2_backward h0 D hle3 heven

end Part2

end PEqualNP.Outside.L_lib_1715

theorem PEqualNP.Outside.L_lib_1715 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (E : Fin n → Fin n → Prop),
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i)
  (∃ π, good π) →
  let share := fun x y : Fin n => ∃ i π ρ, good π ∧ good ρ ∧ π i = x ∧ ρ i = y
  let comp := fun x => Finset.univ.filter (fun y => Relation.ReflTransGen share x y)
  let RowSet := Finset (Fin n)
  let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
  let occurs := fun D : RowSet => ∃ U π ρ, good π ∧ good ρ ∧
    (image U π \ image U ρ) ∪ (image U ρ \ image U π) = D
  ∀ D : RowSet,
    (occurs D ↔ ∃ π ρ, good π ∧ good ρ ∧ ∀ x : Fin n,
      let step := fun y => ρ (π.symm y)
      let orbit := Finset.univ.filter (fun y => ∃ k : Nat, (step^[k]) x = y)
      (orbit ∩ D).card % 2 = 0) ∧
    ((∀ x, (comp x ∩ D).card ≤ 3) →
      (occurs D ↔ ∀ x, (comp x ∩ D).card % 2 = 0))) := by
  intro n E good hGood share comp RowSet image occurs D
  have hMain := PEqualNP.Outside.L_lib_1715.main_thm n E hGood D
  have hOccEq : occurs D ↔ PEqualNP.Outside.L_lib_1715.Occurs E D := by
    unfold PEqualNP.Outside.L_lib_1715.Occurs PEqualNP.Outside.L_lib_1715.Good
    dsimp only [occurs, good, image]
    constructor <;> rintro ⟨U, π, ρ, hπ, hρ, hD⟩ <;> refine ⟨U, π, ρ, hπ, hρ, ?_⟩
    · rw [← hD]; ext y; simp
    · rw [← hD]; ext y; simp
  constructor
  · rw [hOccEq, hMain.1]
    constructor <;> rintro ⟨π, ρ, hπ, hρ, h⟩ <;> refine ⟨π, ρ, hπ, hρ, fun x => ?_⟩
    · convert h x using 3
      ext y
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        PEqualNP.Outside.L_lib_1715.orbitOf]
      rfl
    · convert h x using 3
      ext y
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        PEqualNP.Outside.L_lib_1715.orbitOf]
      rfl
  · intro hle3
    have hle3' : ∀ x, (PEqualNP.Outside.L_lib_1715.compOf E x ∩ D).card ≤ 3 := fun x => by
      convert hle3 x using 2
      ext y
      dsimp only [comp, share, good]
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        PEqualNP.Outside.L_lib_1715.compOf]
      rfl
    rw [hOccEq, hMain.2 hle3']
    constructor <;> intro h x
    · convert h x using 3
      ext y
      dsimp only [comp, share, good]
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        PEqualNP.Outside.L_lib_1715.compOf]
      rfl
    · convert h x using 3
      ext y
      dsimp only [comp, share, good]
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        PEqualNP.Outside.L_lib_1715.compOf]
      rfl
