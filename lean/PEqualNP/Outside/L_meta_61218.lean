import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61218

lemma fin3_tri (x y z w : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w = x ∨ w = y ∨ w = z := by
  revert hxy hxz hyz
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide

lemma fin2_tri (x y z : Fin 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  revert hxy hxz hyz
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma fin3_third (a x y : Fin 3) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) :
    (x = ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) ≠
    (y = ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
  revert hxa hya hxy
  fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

def edgeD {d : Nat} (x y : Fin (d + 3)) : Prop :=
  x ≠ y ∧ ((x.val < 3 ∧ y.val < 3) ∨ x.val = 0 ∨ y.val = 0)

def extD {t d : Nat} (G : SimpleGraph (Fin t × Fin (d + 3))) : Prop :=
  ∀ i u v, edgeD u v → G.Adj (i, u) (i, v)

def colorD {t d : Nat} (G : SimpleGraph (Fin t × Fin (d + 3))) : Prop :=
  ∃ c : Fin t × Fin (d + 3) → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y

def hitD {t d : Nat} (G : SimpleGraph (Fin t × Fin (d + 3)))
    (F : Finset (Finset (Fin t × Fin (d + 3)))) : Prop :=
  ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
    ∃ b : Fin t × Fin (d + 3) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y

def mkClass {d : Nat} (w : Fin (d + 1) → Bool) : Finset (Fin (d + 3)) :=
  Finset.univ.filter (fun u =>
    if u.val = 0 then false
    else if u.val = 1 then w ⟨0, by omega⟩
    else if u.val = 2 then !(w ⟨0, by omega⟩)
    else w ⟨u.val - 2, by omega⟩)

lemma zero_not_mem_mkClass {d : Nat} (w : Fin (d + 1) → Bool) :
    (⟨0, by omega⟩ : Fin (d + 3)) ∉ mkClass w := by
  simp [mkClass]

lemma one_mem_mkClass {d : Nat} (w : Fin (d + 1) → Bool) :
    (⟨1, by omega⟩ : Fin (d + 3)) ∈ mkClass w ↔ w ⟨0, by omega⟩ = true := by
  simp [mkClass]

lemma two_mem_mkClass {d : Nat} (w : Fin (d + 1) → Bool) :
    (⟨2, by omega⟩ : Fin (d + 3)) ∈ mkClass w ↔ w ⟨0, by omega⟩ = false := by
  simp [mkClass]

lemma leaf_mem_mkClass {d : Nat} (w : Fin (d + 1) → Bool) (k : Fin (d + 1)) (hk : 1 ≤ k.val) :
    (⟨k.val + 2, by omega⟩ : Fin (d + 3)) ∈ mkClass w ↔ w k = true := by
  have h0 : k.val + 2 ≠ 0 := by omega
  have h1 : k.val + 2 ≠ 1 := by omega
  have h2 : k.val + 2 ≠ 2 := by omega
  simp only [mkClass, Finset.mem_filter, Finset.mem_univ, true_and, h0, h1, h2, ↓reduceIte]
  have hsub : (⟨k.val + 2 - 2, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by dsimp; omega)
  rw [hsub]

lemma mkClass_injective {d : Nat} : Function.Injective (@mkClass d) := by
  intro w1 w2 h
  funext k
  by_cases hk : k.val = 0
  · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [hk0]
    have h1 : (⟨1, by omega⟩ : Fin (d + 3)) ∈ mkClass w1 ↔ (⟨1, by omega⟩ : Fin (d + 3)) ∈ mkClass w2 := by
      rw [h]
    rw [one_mem_mkClass, one_mem_mkClass] at h1
    cases hw1 : w1 ⟨0, by omega⟩ <;> cases hw2 : w2 ⟨0, by omega⟩ <;> simp_all
  · have hk1 : 1 ≤ k.val := by omega
    have h1 : (⟨k.val + 2, by omega⟩ : Fin (d + 3)) ∈ mkClass w1 ↔
        (⟨k.val + 2, by omega⟩ : Fin (d + 3)) ∈ mkClass w2 := by rw [h]
    rw [leaf_mem_mkClass _ k hk1, leaf_mem_mkClass _ k hk1] at h1
    cases hw1 : w1 k <;> cases hw2 : w2 k <;> simp_all

lemma exists_mkClass_of_slice {d : Nat} (S : Finset (Fin (d + 3)))
    (h0 : (⟨0, by omega⟩ : Fin (d + 3)) ∉ S)
    (h12 : ((⟨1, by omega⟩ : Fin (d + 3)) ∈ S) ↔ ((⟨2, by omega⟩ : Fin (d + 3)) ∉ S)) :
    ∃ w : Fin (d + 1) → Bool, mkClass w = S := by
  classical
  let w : Fin (d + 1) → Bool := fun k =>
    if k.val = 0 then decide ((⟨1, by omega⟩ : Fin (d + 3)) ∈ S)
    else decide ((⟨k.val + 2, by omega⟩ : Fin (d + 3)) ∈ S)
  refine ⟨w, ?_⟩
  ext u
  by_cases hu0 : u.val = 0
  · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
    rw [hu]
    exact iff_of_false (zero_not_mem_mkClass w) h0
  · by_cases hu1 : u.val = 1
    · have hu : u = ⟨1, by omega⟩ := Fin.ext hu1
      rw [hu, one_mem_mkClass]
      change decide ((⟨1, by omega⟩ : Fin (d + 3)) ∈ S) = true ↔ (⟨1, by omega⟩ : Fin (d + 3)) ∈ S
      exact @decide_eq_true_iff ((⟨1, by omega⟩ : Fin (d + 3)) ∈ S) _
    · by_cases hu2 : u.val = 2
      · have hu : u = ⟨2, by omega⟩ := Fin.ext hu2
        rw [hu, two_mem_mkClass]
        change decide ((⟨1, by omega⟩ : Fin (d + 3)) ∈ S) = false ↔ (⟨2, by omega⟩ : Fin (d + 3)) ∈ S
        rw [decide_eq_false_iff_not]
        exact ⟨fun hn => by by_contra h2; exact hn (h12.mpr h2), fun h2 h1 => h12.mp h1 h2⟩
      · have hu3 : 3 ≤ u.val := by omega
        let k : Fin (d + 1) := ⟨u.val - 2, by omega⟩
        have hk1 : 1 ≤ k.val := by dsimp [k]; omega
        have hu : u = ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [hu, leaf_mem_mkClass _ k hk1]
        have hk0 : k.val ≠ 0 := by omega
        dsimp [w]
        rw [if_neg hk0, decide_eq_true_eq]

def decode {t d : Nat} (I : Finset (Fin t))
    (g : {i : Fin t // i ∉ I} → Fin (d + 1) → Bool) : Finset (Fin t × Fin (d + 3)) :=
  Finset.univ.filter (fun p =>
    if h : p.1 ∈ I then p.2.val = 0 else p.2 ∈ mkClass (g ⟨p.1, h⟩))

lemma mem_decode_zero {t d : Nat} (I : Finset (Fin t))
    (g : {i : Fin t // i ∉ I} → Fin (d + 1) → Bool) (i : Fin t) :
    (i, (⟨0, by omega⟩ : Fin (d + 3))) ∈ decode I g ↔ i ∈ I := by
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i ∈ I
  · rw [dif_pos h]; exact iff_of_true trivial h
  · rw [dif_neg h]; exact iff_of_false (zero_not_mem_mkClass _) h

lemma mem_decode_of_not_mem {t d : Nat} (I : Finset (Fin t))
    (g : {i : Fin t // i ∉ I} → Fin (d + 1) → Bool) (i : Fin t) (hi : i ∉ I) (u : Fin (d + 3)) :
    (i, u) ∈ decode I g ↔ u ∈ mkClass (g ⟨i, hi⟩) := by
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, dif_neg hi]

abbrev LayerIdx (t d k : Nat) : Type :=
  Sigma (fun I : {I : Finset (Fin t) // I.card = k} => {i : Fin t // i ∉ I.1} → Fin (d + 1) → Bool)

noncomputable def layer (t d k : Nat) : Finset (Finset (Fin t × Fin (d + 3))) := by
  classical
  exact Finset.univ.image (fun x : LayerIdx t d k => decode x.1.1 x.2)

lemma decode_sigma_inj {t d k : Nat} :
    Function.Injective (fun x : LayerIdx t d k => decode x.1.1 x.2) := by
  rintro ⟨⟨I1, hI1⟩, g1⟩ ⟨⟨I2, hI2⟩, g2⟩ h
  dsimp only at h
  have hI : I1 = I2 := by
    ext i
    rw [← mem_decode_zero I1 g1 i, ← mem_decode_zero I2 g2 i, h]
  subst hI
  have hg : g1 = g2 := by
    funext ⟨i, hi⟩
    apply mkClass_injective
    ext u
    rw [← mem_decode_of_not_mem I1 g1 i hi u, ← mem_decode_of_not_mem I1 g2 i hi u, h]
  subst hg
  rfl

lemma card_layer (t d k : Nat) :
    (layer t d k).card = Nat.choose t k * (2 ^ (d + 1)) ^ (t - k) := by
  classical
  unfold layer
  rw [Finset.card_image_of_injective _ decode_sigma_inj, Finset.card_univ]
  rw [Fintype.card_sigma]
  have hinner : ∀ I : {I : Finset (Fin t) // I.card = k},
      Fintype.card ({i : Fin t // i ∉ I.1} → Fin (d + 1) → Bool) = (2 ^ (d + 1)) ^ (t - k) := by
    intro I
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hc : Fintype.card {i : Fin t // i ∉ I.1} = t - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hs : Fintype.card {i : Fin t // i ∈ I.1} = I.1.card := Fintype.card_coe I.1
      rw [hs, I.2]
    rw [hc]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hsub : Fintype.card {I : Finset (Fin t) // I.card = k} =
      ((Finset.univ : Finset (Fin t)).powersetCard k).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext I
    simp [Finset.mem_powersetCard]
  rw [hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def sz (t d k : Nat) : Nat :=
  Nat.choose t k * (2 ^ (d + 1)) ^ (t - k)

lemma ratio_sz {t d k : Nat} (hd : 0 < d) (hkt : k < t) (hcond : t - k ≤ 2 * (k + 1)) :
    2 * sz t d (k + 1) ≤ sz t d k := by
  unfold sz
  have hpow4 : 4 ≤ 2 ^ (d + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hsub : t - k = (t - (k + 1)) + 1 := by omega
  have hpow_step : (2 ^ (d + 1)) ^ (t - k) = (2 ^ (d + 1)) ^ (t - (k + 1)) * 2 ^ (d + 1) := by
    rw [hsub, Nat.pow_succ]
  have hch : Nat.choose t (k + 1) * (k + 1) = Nat.choose t k * (t - k) :=
    Nat.choose_succ_right_eq t k
  have hmul : (2 * (Nat.choose t (k + 1) * (2 ^ (d + 1)) ^ (t - (k + 1)))) * (k + 1) ≤
      (Nat.choose t k * (2 ^ (d + 1)) ^ (t - k)) * (k + 1) := by
    rw [hpow_step]
    have hL : (2 * (Nat.choose t (k + 1) * (2 ^ (d + 1)) ^ (t - (k + 1)))) * (k + 1) =
        (Nat.choose t k * (2 ^ (d + 1)) ^ (t - (k + 1))) * (2 * (t - k)) := by
      calc (2 * (Nat.choose t (k + 1) * (2 ^ (d + 1)) ^ (t - (k + 1)))) * (k + 1)
          = (Nat.choose t (k + 1) * (k + 1)) * (2 * (2 ^ (d + 1)) ^ (t - (k + 1))) := by ring
        _ = (Nat.choose t k * (t - k)) * (2 * (2 ^ (d + 1)) ^ (t - (k + 1))) := by rw [hch]
        _ = (Nat.choose t k * (2 ^ (d + 1)) ^ (t - (k + 1))) * (2 * (t - k)) := by ring
    have hR : (Nat.choose t k * ((2 ^ (d + 1)) ^ (t - (k + 1)) * 2 ^ (d + 1))) * (k + 1) =
        (Nat.choose t k * (2 ^ (d + 1)) ^ (t - (k + 1))) * (2 ^ (d + 1) * (k + 1)) := by ring
    rw [hL, hR]
    apply Nat.mul_le_mul_left
    calc 2 * (t - k) ≤ 2 * (2 * (k + 1)) := Nat.mul_le_mul_left 2 hcond
      _ = 4 * (k + 1) := by ring
      _ ≤ 2 ^ (d + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hpow4
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

lemma sum_sz_le_two_mul {t d : Nat} (ht : 0 < t) (hd : 0 < d) :
    let j := (t + 2) / 3
    ∑ k ∈ Finset.Icc j t, sz t d k ≤ 2 * sz t d j := by
  intro j
  have hj_le : j ≤ t := by omega
  have haux : ∀ m : Nat, j + m ≤ t →
      (∑ i ∈ Finset.range (m + 1), sz t d (j + i)) + sz t d (j + m) ≤ 2 * sz t d j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
      omega
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have hratio : 2 * sz t d (j + m + 1) ≤ sz t d (j + m) :=
        ratio_sz hd (by omega) (by omega)
      have hih := ih (by omega)
      rw [show j + (m + 1) = j + m + 1 by omega]
      omega
  have hsum_eq : ∑ k ∈ Finset.Icc j t, sz t d k =
      ∑ i ∈ Finset.range (t - j + 1), sz t d (j + i) := by
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 h
      rcases Finset.mem_Icc.mp hk1 with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hk2 with ⟨h2, _⟩
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ⟨j + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩
      congr 1; omega
  rw [hsum_eq]
  have := haux (t - j) (by omega)
  omega

lemma edge01 {d : Nat} : edgeD (⟨0, by omega⟩ : Fin (d + 3)) ⟨1, by omega⟩ :=
  ⟨fun h => by have := congrArg Fin.val h; change 0 = 1 at this; omega,
    Or.inl ⟨by change 0 < 3; omega, by change 1 < 3; omega⟩⟩

lemma edge02 {d : Nat} : edgeD (⟨0, by omega⟩ : Fin (d + 3)) ⟨2, by omega⟩ :=
  ⟨fun h => by have := congrArg Fin.val h; change 0 = 2 at this; omega,
    Or.inl ⟨by change 0 < 3; omega, by change 2 < 3; omega⟩⟩

lemma edge12 {d : Nat} : edgeD (⟨1, by omega⟩ : Fin (d + 3)) ⟨2, by omega⟩ :=
  ⟨fun h => by have := congrArg Fin.val h; change 1 = 2 at this; omega,
    Or.inl ⟨by change 1 < 3; omega, by change 2 < 3; omega⟩⟩

lemma color_class_in_layer {t d : Nat} (c : Fin t × Fin (d + 3) → Fin 3)
    (hc : ∀ i u v, edgeD u v → c (i, u) ≠ c (i, v)) (a : Fin 3) :
    let I := Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = a)
    Finset.univ.filter (fun p => c p = a) ∈ layer t d I.card := by
  classical
  intro I
  have hslice : ∀ i : Fin t, i ∉ I →
      ∃ w : Fin (d + 1) → Bool,
        mkClass w = Finset.univ.filter (fun u : Fin (d + 3) => c (i, u) = a) := by
    intro i hi
    have h0 : c (i, ⟨0, by omega⟩) ≠ a := by
      intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    apply exists_mkClass_of_slice
    · intro hm; exact h0 (Finset.mem_filter.mp hm).2
    · have h01 : c (i, ⟨0, by omega⟩) ≠ c (i, ⟨1, by omega⟩) := hc i _ _ edge01
      have h02 : c (i, ⟨0, by omega⟩) ≠ c (i, ⟨2, by omega⟩) := hc i _ _ edge02
      have h12 : c (i, ⟨1, by omega⟩) ≠ c (i, ⟨2, by omega⟩) := hc i _ _ edge12
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2; exact h12 (h1.trans h2.symm)
      · intro h2
        rcases fin3_tri _ _ _ a h01 h02 h12 with ha0 | ha1 | ha2
        · exact absurd ha0.symm h0
        · exact ha1.symm
        · exact absurd ha2.symm h2
  choose wf hwf using hslice
  let g : {i : Fin t // i ∉ I} → Fin (d + 1) → Bool := fun x => wf x.1 x.2
  unfold layer
  refine Finset.mem_image.mpr ⟨⟨⟨I, rfl⟩, g⟩, Finset.mem_univ _, ?_⟩
  ext ⟨i, u⟩
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ I
  · rw [dif_pos hi]
    have hci0 : c (i, ⟨0, by omega⟩) = a := (Finset.mem_filter.mp hi).2
    constructor
    · intro hu0
      have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hu, hci0]
    · intro hcu
      by_contra hu0
      have hne : (⟨0, by omega⟩ : Fin (d + 3)) ≠ u := fun h => hu0 (congrArg Fin.val h).symm
      have hedge : edgeD (⟨0, by omega⟩ : Fin (d + 3)) u := ⟨hne, Or.inr (Or.inl rfl)⟩
      exact hc i ⟨0, by omega⟩ u hedge (hci0.trans hcu.symm)
  · rw [dif_neg hi]
    have h := hwf i hi
    change u ∈ mkClass (wf i hi) ↔ c (i, u) = a
    rw [h]
    simp

lemma part1_upper (t d : Nat) (ht : 0 < t) (hd : 0 < d) :
    let j := (t + 2) / 3
    let B := sz t d j
    ∃ F : Finset (Finset (Fin t × Fin (d + 3))),
      F.card ≤ 2 * B ∧ ∀ G, extD G → (colorD G ↔ hitD G F) := by
  classical
  intro j B
  let F : Finset (Finset (Fin t × Fin (d + 3))) := (Finset.Icc j t).biUnion (layer t d)
  refine ⟨F, ?_, ?_⟩
  · calc F.card ≤ ∑ k ∈ Finset.Icc j t, (layer t d k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc j t, sz t d k := by
          refine Finset.sum_congr rfl (fun k _ => card_layer t d k)
      _ ≤ 2 * B := sum_sz_le_two_mul ht hd
  · intro G hG
    constructor
    · rintro ⟨c, hc⟩
      have hc_edge : ∀ i u v, edgeD u v → c (i, u) ≠ c (i, v) :=
        fun i u v huv => hc (i, u) (i, v) (hG i u v huv)
      let I0 := Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = 0)
      let I1 := Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = 1)
      let I2 := Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = 2)
      have hsumI : I0.card + I1.card + I2.card = t := by
        have hpart : (Finset.univ : Finset (Fin t)) = I0 ∪ I1 ∪ I2 := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, I0, I1, I2]
          have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> decide
          rcases hfin3 (c (i, ⟨0, by omega⟩)) with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        have hd01 : Disjoint I0 I1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd02 : Disjoint I0 I2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd12 : Disjoint I1 I2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd012 : Disjoint (I0 ∪ I1) I2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
        have hc_univ : (Finset.univ : Finset (Fin t)).card = t := by rw [Finset.card_univ, Fintype.card_fin]
        calc I0.card + I1.card + I2.card
            = (I0 ∪ I1 ∪ I2).card := by
                rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
          _ = (Finset.univ : Finset (Fin t)).card := by rw [hpart]
          _ = t := hc_univ
      have hex_a : ∃ a : Fin 3, j ≤ (Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = a)).card := by
        by_cases h0 : j ≤ I0.card
        · exact ⟨0, h0⟩
        · by_cases h1 : j ≤ I1.card
          · exact ⟨1, h1⟩
          · exact ⟨2, by change j ≤ I2.card; omega⟩
      obtain ⟨a, ha_ge⟩ := hex_a
      let Ia := Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = a)
      let A := Finset.univ.filter (fun p : Fin t × Fin (d + 3) => c p = a)
      have hA_mem : A ∈ F := by
        refine Finset.mem_biUnion.mpr ⟨Ia.card, Finset.mem_Icc.mpr ⟨ha_ge, ?_⟩, color_class_in_layer c hc_edge a⟩
        exact (Finset.card_le_univ Ia).trans (by rw [Fintype.card_fin])
      refine ⟨A, hA_mem, ?_, ?_⟩
      · intro x hx y hy hxy
        exact hc x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      · let b : Fin t × Fin (d + 3) → Fin 2 := fun p =>
          if c p = ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ then 0 else 1
        refine ⟨b, ?_⟩
        intro x hx y hy hxy
        have hcx : c x ≠ a := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcy : c y ≠ a := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hcxy : c x ≠ c y := hc x y hxy
        have hne_prop := fin3_third a (c x) (c y) hcx hcy hcxy
        dsimp [b]
        by_cases h1 : c x = ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ <;>
          by_cases h2 : c y = ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        · exact absurd (iff_of_true h1 h2) (fun h => hne_prop (propext h))
        · rw [if_pos h1, if_neg h2]; decide
        · rw [if_neg h1, if_pos h2]; decide
        · exact absurd (iff_of_false h1 h2) (fun h => hne_prop (propext h))
    · rintro ⟨A, _, hind, b, hb⟩
      let c : Fin t × Fin (d + 3) → Fin 3 := fun p =>
        if p ∈ A then 2 else ⟨(b p).val, by omega⟩
      refine ⟨c, ?_⟩
      intro x y hxy
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact absurd hxy (hind x hx y hy)
      · dsimp [c]; rw [if_pos hx, if_neg hy]
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · dsimp [c]; rw [if_neg hx, if_pos hy]
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · dsimp [c]; rw [if_neg hx, if_neg hy]
        intro h; exact hb x hx y hy hxy (Fin.ext (congrArg (fun z : Fin 3 => z.val) h))

def balCount (t : Nat) (a : Fin 3) : Nat :=
  let j := (t + 2) / 3
  if a = 0 then j
  else if a = 1 then (if t % 3 = 1 then j - 1 else j)
  else (if t % 3 = 0 then j else j - 1)

lemma balCount_sum (t : Nat) : balCount t 0 + balCount t 1 + balCount t 2 = t := by
  simp only [balCount, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> omega

lemma balCount_ge_B {t d : Nat} (ht : 0 < t) (hd : 0 < d) (a : Fin 3) :
    sz t d ((t + 2) / 3) ≤ sz t d (balCount t a) := by
  fin_cases a
  · simp [balCount]
  · change sz t d ((t + 2) / 3) ≤ sz t d (balCount t 1)
    simp only [balCount, Fin.reduceEq, ↓reduceIte]
    split_ifs with h1
    · have hlt : (t + 2) / 3 - 1 < t := by omega
      have hcond : t - ((t + 2) / 3 - 1) ≤ 2 * ((t + 2) / 3 - 1 + 1) := by omega
      have hrat := ratio_sz hd hlt hcond
      have heq : (t + 2) / 3 - 1 + 1 = (t + 2) / 3 := by omega
      rw [heq] at hrat
      omega
    · exact le_rfl
  · change sz t d ((t + 2) / 3) ≤ sz t d (balCount t 2)
    simp only [balCount, Fin.reduceEq, ↓reduceIte]
    split_ifs with h0
    · exact le_rfl
    · have hlt : (t + 2) / 3 - 1 < t := by omega
      have hcond : t - ((t + 2) / 3 - 1) ≤ 2 * ((t + 2) / 3 - 1 + 1) := by omega
      have hrat := ratio_sz hd hlt hcond
      have heq : (t + 2) / 3 - 1 + 1 = (t + 2) / 3 := by omega
      rw [heq] at hrat
      omega

lemma fin3_shift_ne (x : Fin 3) :
    x ≠ ⟨(x.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
    x ≠ ⟨(x.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ ∧
    (⟨(x.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠ ⟨(x.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases x <;> decide

noncomputable def Omega (t d : Nat) : Finset (Fin t × Fin (d + 3) → Fin 3) := by
  classical
  exact Finset.univ.filter (fun c =>
    (∀ i u v, edgeD u v → c (i, u) ≠ c (i, v)) ∧
    (∀ a : Fin 3, (Finset.univ.filter (fun i : Fin t => c (i, ⟨0, by omega⟩) = a)).card = balCount t a))

lemma omega_nonempty (t d : Nat) : (Omega t d).Nonempty := by
  classical
  let m0 := balCount t 0
  let m1 := balCount t 1
  have hsum := balCount_sum t
  let c0 : Fin t → Fin 3 := fun i =>
    if i.val < m0 then 0 else if i.val < m0 + m1 then 1 else 2
  let c : Fin t × Fin (d + 3) → Fin 3 := fun p =>
    if p.2.val = 0 then c0 p.1
    else if p.2.val = 2 then ⟨((c0 p.1).val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    else ⟨((c0 p.1).val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i u v ⟨hne, hcond⟩
    obtain ⟨h01, h02, h12⟩ := fin3_shift_ne (c0 i)
    dsimp [c]
    rcases hcond with ⟨hu, hv⟩ | hu0 | hv0
    · by_cases hu0' : u.val = 0 <;> by_cases hv0' : v.val = 0
      · exact absurd (Fin.ext (hu0'.trans hv0'.symm)) hne
      · by_cases hv2' : v.val = 2
        · simp only [hu0', hv0', hv2', ↓reduceIte]; exact h02
        · simp only [hu0', hv0', hv2', ↓reduceIte]; exact h01
      · by_cases hu2' : u.val = 2
        · simp only [hu0', hv0', hu2', ↓reduceIte]; exact h02.symm
        · simp only [hu0', hv0', hu2', ↓reduceIte]; exact h01.symm
      · by_cases hu2' : u.val = 2 <;> by_cases hv2' : v.val = 2
        · exact absurd (Fin.ext (hu2'.trans hv2'.symm)) hne
        · simp only [hu0', hv0', hu2', hv2', ↓reduceIte]; exact h12.symm
        · simp only [hu0', hv0', hu2', hv2', ↓reduceIte]; exact h12
        · have : u.val = 1 ∧ v.val = 1 := by omega
          exact absurd (Fin.ext (this.1.trans this.2.symm)) hne
    · have hv0' : v.val ≠ 0 := fun h => hne (Fin.ext (hu0.trans h.symm))
      by_cases hv2' : v.val = 2
      · simp only [hu0, hv0', hv2', ↓reduceIte]; exact h02
      · simp only [hu0, hv0', hv2', ↓reduceIte]; exact h01
    · have hu0' : u.val ≠ 0 := fun h => hne (Fin.ext (h.trans hv0.symm))
      by_cases hu2' : u.val = 2
      · simp only [hu0', hv0, hu2', ↓reduceIte]; exact h02.symm
      · simp only [hu0', hv0, hu2', ↓reduceIte]; exact h01.symm
  · have hcount : ∀ lo hi : Nat, lo ≤ hi → hi ≤ t →
        (Finset.univ.filter (fun i : Fin t => lo ≤ i.val ∧ i.val < hi)).card = hi - lo := by
      intro lo hi h1 h2
      have hfin : (Finset.univ : Finset (Fin (hi - lo))).card = hi - lo := by
        rw [Finset.card_univ, Fintype.card_fin]
      rw [← hfin]; symm
      apply Finset.card_bij (fun (k : Fin (hi - lo)) _ => (⟨lo + k.val, by omega⟩ : Fin t))
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro k1 _ k2 _ h; exact Fin.ext (by have := congrArg (fun x : Fin t => x.val) h; dsimp at this; omega)
      · intro i hi_mem
        have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hi_mem).2
        exact ⟨⟨i.val - lo, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    intro a
    have hsimp : ∀ i : Fin t, c (i, ⟨0, by omega⟩) = c0 i := fun i => by simp [c]
    simp_rw [hsimp]
    fin_cases a
    · change (Finset.univ.filter (fun i : Fin t => c0 i = 0)).card = balCount t 0
      have heq : Finset.univ.filter (fun i : Fin t => c0 i = 0) =
          Finset.univ.filter (fun i : Fin t => 0 ≤ i.val ∧ i.val < m0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0]
        split_ifs <;> simp <;> omega
      rw [heq, hcount 0 m0 (by omega) (by omega)]; omega
    · change (Finset.univ.filter (fun i : Fin t => c0 i = 1)).card = balCount t 1
      have heq : Finset.univ.filter (fun i : Fin t => c0 i = 1) =
          Finset.univ.filter (fun i : Fin t => m0 ≤ i.val ∧ i.val < m0 + m1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0]
        split_ifs <;> simp <;> omega
      rw [heq, hcount m0 (m0 + m1) (by omega) (by omega)]; omega
    · change (Finset.univ.filter (fun i : Fin t => c0 i = 2)).card = balCount t 2
      have heq : Finset.univ.filter (fun i : Fin t => c0 i = 2) =
          Finset.univ.filter (fun i : Fin t => m0 + m1 ≤ i.val ∧ i.val < t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c0]
        split_ifs <;> simp <;> omega
      rw [heq, hcount (m0 + m1) t (by omega) le_rfl]; omega

def otherColor (a b : Fin 3) : Fin 3 :=
  ⟨(3 - (a.val + b.val) % 3) % 3, Nat.mod_lt _ (by omega)⟩

lemma otherColor_props (a b : Fin 3) (hab : a ≠ b) :
    otherColor a b ≠ a ∧ otherColor a b ≠ b ∧
    ∀ x : Fin 3, x = a ∨ x = b ∨ x = otherColor a b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | (refine ⟨by decide, by decide, fun x => ?_⟩; fin_cases x <;> decide)

lemma fiber_card_le {t d : Nat} (a : Fin 3)
    {A1 A2 : Finset (Fin t × Fin (d + 3))}
    (h1 : A1 ∈ layer t d (balCount t a)) (h2 : A2 ∈ layer t d (balCount t a)) :
    ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A1)).card ≤
    ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A2)).card := by
  classical
  unfold layer at h1 h2
  obtain ⟨⟨⟨I1, hI1⟩, g1⟩, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨⟨I2, hI2⟩, g2⟩, _, rfl⟩ := Finset.mem_image.mp h2
  have hcard_in : Fintype.card {i : Fin t // i ∈ I1} = Fintype.card {i : Fin t // i ∈ I2} := by
    rw [Fintype.card_coe, Fintype.card_coe, hI1, hI2]
  have hcard_out : Fintype.card {i : Fin t // i ∉ I1} = Fintype.card {i : Fin t // i ∉ I2} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hI1, hI2]
  let eIn := Fintype.equivOfCardEq hcard_in
  let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm (Fin t) :=
    { toFun := fun i => if h : i ∈ I1 then (eIn ⟨i, h⟩).1 else (eOut ⟨i, h⟩).1
      invFun := fun j => if h : j ∈ I2 then (eIn.symm ⟨j, h⟩).1 else (eOut.symm ⟨j, h⟩).1
      left_inv := by
        intro i
        dsimp only
        by_cases h : i ∈ I1
        · rw [dif_pos h, dif_pos (eIn ⟨i, h⟩).2]; simp
        · rw [dif_neg h, dif_neg (eOut ⟨i, h⟩).2]; simp
      right_inv := by
        intro j
        dsimp only
        by_cases h : j ∈ I2
        · rw [dif_pos h, dif_pos (eIn.symm ⟨j, h⟩).2]; simp
        · rw [dif_neg h, dif_neg (eOut.symm ⟨j, h⟩).2]; simp }
  have hσ_mem : ∀ i : Fin t, σ i ∈ I2 ↔ i ∈ I1 := by
    intro i
    by_cases h : i ∈ I1
    · simp only [σ, Equiv.coe_fn_mk, dif_pos h, h, iff_true]; exact (eIn ⟨i, h⟩).2
    · simp only [σ, Equiv.coe_fn_mk, dif_neg h, h, iff_false]; exact (eOut ⟨i, h⟩).2
  have hσ_symm_mem : ∀ j : Fin t, σ.symm j ∈ I1 ↔ j ∈ I2 := by
    intro j; rw [← hσ_mem (σ.symm j), σ.apply_symm_apply]
  let transform : (Fin t × Fin (d + 3) → Fin 3) → (Fin t × Fin (d + 3) → Fin 3) :=
    fun c p =>
      let j := p.1
      let u := p.2
      let i := σ.symm j
      if hj : j ∈ I2 then c (i, u)
      else
        if u.val = 0 then c (i, u)
        else
          let b := otherColor a (c (i, ⟨0, by omega⟩))
          if u ∈ mkClass (g2 ⟨j, hj⟩) then a else b
  have htrans_mem : ∀ c, c ∈ (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = decode I1 g1) →
      transform c ∈ (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = decode I2 g2) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcOm, hcA1⟩
    rcases Finset.mem_filter.mp hcOm with ⟨_, hcEdge, hcBal⟩
    have hc0_iff : ∀ i : Fin t, c (i, ⟨0, by omega⟩) = a ↔ i ∈ I1 := by
      intro i
      rw [← mem_decode_zero I1 g1 i, ← hcA1]
      simp
    have htrans0 : ∀ j : Fin t, transform c (j, ⟨0, by omega⟩) = c (σ.symm j, ⟨0, by omega⟩) := by
      intro j
      dsimp [transform]
      split_ifs <;> rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro j u v ⟨hne, hcond⟩
      by_cases hj : j ∈ I2
      · simp only [transform, dif_pos hj]
        exact hcEdge (σ.symm j) u v ⟨hne, hcond⟩
      · have hc0_ne : c (σ.symm j, ⟨0, by omega⟩) ≠ a := by
          intro h; exact hj ((hσ_symm_mem j).mp ((hc0_iff (σ.symm j)).mp h))
        obtain ⟨hb_ne_a, hb_ne_c0, _⟩ := otherColor_props a (c (σ.symm j, ⟨0, by omega⟩)) hc0_ne.symm
        dsimp [transform]
        rw [dif_neg hj, dif_neg hj]
        rcases hcond with ⟨hu3, hv3⟩ | hu0 | hv0
        · by_cases hu0' : u.val = 0 <;> by_cases hv0' : v.val = 0
          · exact absurd (Fin.ext (hu0'.trans hv0'.symm)) hne
          · rw [if_pos hu0', if_neg hv0']
            have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0'
            rw [hu_eq]
            split_ifs
            · exact hc0_ne
            · exact hb_ne_c0.symm
          · rw [if_neg hu0', if_pos hv0']
            have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0'
            rw [hv_eq]
            split_ifs
            · exact hc0_ne.symm
            · exact hb_ne_c0
          · rw [if_neg hu0', if_neg hv0']
            have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
            have h12 : (u = ⟨1, by omega⟩ ∧ v = ⟨2, by omega⟩) ∨ (u = ⟨2, by omega⟩ ∧ v = ⟨1, by omega⟩) := by
              by_cases hu1 : u.val = 1
              · exact Or.inl ⟨Fin.ext hu1, Fin.ext (show v.val = 2 by omega)⟩
              · exact Or.inr ⟨Fin.ext (show u.val = 2 by omega), Fin.ext (show v.val = 1 by omega)⟩
            rcases h12 with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
            · have hum : u ∈ mkClass (g2 ⟨j, hj⟩) ↔ g2 ⟨j, hj⟩ ⟨0, by omega⟩ = true := by
                rw [hu_eq, one_mem_mkClass]
              have hvm : v ∈ mkClass (g2 ⟨j, hj⟩) ↔ g2 ⟨j, hj⟩ ⟨0, by omega⟩ = false := by
                rw [hv_eq, two_mem_mkClass]
              cases hw : g2 ⟨j, hj⟩ ⟨0, by omega⟩
              · have hu_f : u ∉ mkClass (g2 ⟨j, hj⟩) := by rw [hum, hw]; decide
                have hv_t : v ∈ mkClass (g2 ⟨j, hj⟩) := hvm.mpr hw
                rw [if_neg hu_f, if_pos hv_t]; exact hb_ne_a
              · have hu_t : u ∈ mkClass (g2 ⟨j, hj⟩) := hum.mpr hw
                have hv_f : v ∉ mkClass (g2 ⟨j, hj⟩) := by rw [hvm, hw]; decide
                rw [if_pos hu_t, if_neg hv_f]; exact hb_ne_a.symm
            · have hum : u ∈ mkClass (g2 ⟨j, hj⟩) ↔ g2 ⟨j, hj⟩ ⟨0, by omega⟩ = false := by
                rw [hu_eq, two_mem_mkClass]
              have hvm : v ∈ mkClass (g2 ⟨j, hj⟩) ↔ g2 ⟨j, hj⟩ ⟨0, by omega⟩ = true := by
                rw [hv_eq, one_mem_mkClass]
              cases hw : g2 ⟨j, hj⟩ ⟨0, by omega⟩
              · have hu_t : u ∈ mkClass (g2 ⟨j, hj⟩) := hum.mpr hw
                have hv_f : v ∉ mkClass (g2 ⟨j, hj⟩) := by rw [hvm, hw]; decide
                rw [if_pos hu_t, if_neg hv_f]; exact hb_ne_a.symm
              · have hu_f : u ∉ mkClass (g2 ⟨j, hj⟩) := by rw [hum, hw]; decide
                have hv_t : v ∈ mkClass (g2 ⟨j, hj⟩) := hvm.mpr hw
                rw [if_neg hu_f, if_pos hv_t]; exact hb_ne_a
        · have hv0' : v.val ≠ 0 := fun h => hne (Fin.ext (hu0.trans h.symm))
          rw [if_pos hu0, if_neg hv0']
          have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [hu_eq]
          split_ifs
          · exact hc0_ne
          · exact hb_ne_c0.symm
        · have hu0' : u.val ≠ 0 := fun h => hne (Fin.ext (h.trans hv0.symm))
          rw [if_neg hu0', if_pos hv0]
          have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
          rw [hv_eq]
          split_ifs
          · exact hc0_ne.symm
          · exact hb_ne_c0
    · intro col
      simp_rw [htrans0]
      rw [← hcBal col]
      apply Finset.card_bij (fun j _ => σ.symm j)
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact σ.symm.injective h
      · intro i hi
        refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply i⟩
        rw [σ.symm_apply_apply]; exact (Finset.mem_filter.mp hi).2
    · ext ⟨j, u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decode]
      by_cases hj : j ∈ I2
      · rw [dif_pos hj]
        simp only [transform, dif_pos hj]
        have hi : σ.symm j ∈ I1 := (hσ_symm_mem j).mpr hj
        have hmem : (σ.symm j, u) ∈ decode I1 g1 ↔ c (σ.symm j, u) = a := by
          rw [← hcA1]; simp
        rw [← hmem]
        simp [decode, hi]
      · rw [dif_neg hj]
        dsimp [transform]
        rw [dif_neg hj]
        have hc0_ne : c (σ.symm j, ⟨0, by omega⟩) ≠ a := by
          intro h; exact hj ((hσ_symm_mem j).mp ((hc0_iff (σ.symm j)).mp h))
        obtain ⟨hb_ne_a, _, _⟩ := otherColor_props a (c (σ.symm j, ⟨0, by omega⟩)) hc0_ne.symm
        by_cases hu0 : u.val = 0
        · rw [if_pos hu0]
          have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [hu]
          exact iff_of_false hc0_ne (zero_not_mem_mkClass _)
        · rw [if_neg hu0]
          by_cases hum : u ∈ mkClass (g2 ⟨j, hj⟩)
          · rw [if_pos hum]; exact iff_of_true rfl hum
          · rw [if_neg hum]; exact iff_of_false hb_ne_a hum
  have htrans_inj : ∀ c1 c2,
      c1 ∈ (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = decode I1 g1) →
      c2 ∈ (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = decode I1 g1) →
      transform c1 = transform c2 → c1 = c2 := by
    intro c1 c2 hc1 hc2 heq
    have hc1A1 := (Finset.mem_filter.mp hc1).2
    have hc2A1 := (Finset.mem_filter.mp hc2).2
    have hc1Edge := (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).2.1
    have hc2Edge := (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).1).2.1
    funext ⟨i, u⟩
    let j := σ i
    have hj_symm : σ.symm j = i := σ.symm_apply_apply i
    have hpt := congrFun heq (j, u)
    by_cases hi : i ∈ I1
    · have hj : j ∈ I2 := (hσ_mem i).mpr hi
      dsimp [transform] at hpt
      rw [dif_pos hj, dif_pos hj, hj_symm] at hpt
      exact hpt
    · have hj : j ∉ I2 := fun h => hi ((hσ_mem i).mp h)
      have h0eq : c1 (i, ⟨0, by omega⟩) = c2 (i, ⟨0, by omega⟩) := by
        have h0pt := congrFun heq (j, ⟨0, by omega⟩)
        simp only [transform, dif_neg hj, hj_symm, ↓reduceIte] at h0pt
        exact h0pt
      by_cases hu0 : u.val = 0
      · have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
        rw [hu, h0eq]
      · have hne0 : (⟨0, by omega⟩ : Fin (d + 3)) ≠ u := fun h => hu0 (congrArg Fin.val h).symm
        have hedge : edgeD (⟨0, by omega⟩ : Fin (d + 3)) u := ⟨hne0, Or.inr (Or.inl rfl)⟩
        have h1ne0 : c1 (i, u) ≠ c1 (i, ⟨0, by omega⟩) := (hc1Edge i ⟨0, by omega⟩ u hedge).symm
        have h2ne0 : c2 (i, u) ≠ c2 (i, ⟨0, by omega⟩) := (hc2Edge i ⟨0, by omega⟩ u hedge).symm
        have h1_a : c1 (i, u) = a ↔ u ∈ mkClass (g1 ⟨i, hi⟩) := by
          rw [← mem_decode_of_not_mem I1 g1 i hi u, ← hc1A1]; simp
        have h2_a : c2 (i, u) = a ↔ u ∈ mkClass (g1 ⟨i, hi⟩) := by
          rw [← mem_decode_of_not_mem I1 g1 i hi u, ← hc2A1]; simp
        have hc1_0ne : c1 (i, ⟨0, by omega⟩) ≠ a := by
          intro h
          have hmem : (i, ⟨0, by omega⟩) ∈ decode I1 g1 := by
            rw [← hc1A1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          exact hi ((mem_decode_zero I1 g1 i).mp hmem)
        obtain ⟨_, _, htot⟩ := otherColor_props a (c1 (i, ⟨0, by omega⟩)) hc1_0ne.symm
        by_cases hum : u ∈ mkClass (g1 ⟨i, hi⟩)
        · rw [h1_a.mpr hum, h2_a.mpr hum]
        · have h1nea : c1 (i, u) ≠ a := fun h => hum (h1_a.mp h)
          have h2nea : c2 (i, u) ≠ a := fun h => hum (h2_a.mp h)
          rcases htot (c1 (i, u)) with h1 | h1 | h1
          · exact absurd h1 h1nea
          · exact absurd h1 h1ne0
          · rcases htot (c2 (i, u)) with h2 | h2 | h2
            · exact absurd h2 h2nea
            · exact absurd (h2.trans h0eq) h2ne0
            · exact h1.trans h2.symm
  exact Finset.card_le_card_of_injOn transform
    (fun c hc => htrans_mem c hc) (fun c1 hc1 c2 hc2 h => htrans_inj c1 c2 hc1 hc2 h)

lemma fiber_card_eq {t d : Nat} (a : Fin 3)
    {A1 A2 : Finset (Fin t × Fin (d + 3))}
    (h1 : A1 ∈ layer t d (balCount t a)) (h2 : A2 ∈ layer t d (balCount t a)) :
    ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A1)).card =
    ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A2)).card :=
  le_antisymm (fiber_card_le a h1 h2) (fiber_card_le a h2 h1)

lemma fiber_mul_B_le_omega {t d : Nat} (ht : 0 < t) (hd : 0 < d) (a : Fin 3)
    (A : Finset (Fin t × Fin (d + 3))) :
    ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card *
      sz t d ((t + 2) / 3) ≤ (Omega t d).card := by
  classical
  by_cases hA : A ∈ layer t d (balCount t a)
  · have hpart : (Omega t d).card =
        ∑ X ∈ layer t d (balCount t a),
          ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = X)).card := by
      have hsub : ∀ c ∈ Omega t d,
          Finset.univ.filter (fun p => c p = a) ∈ layer t d (balCount t a) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨_, hcEdge, hcBal⟩
        have hmem := color_class_in_layer c hcEdge a
        dsimp only at hmem
        rw [hcBal a] at hmem
        exact hmem
      have hbi : Omega t d = (layer t d (balCount t a)).biUnion (fun X =>
          (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = X)) := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hc; exact ⟨_, hsub c hc, hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      have hdisj : Set.PairwiseDisjoint (↑(layer t d (balCount t a)))
          (fun X => (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = X)) := by
        intro X1 _ X2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    have hconst : ∑ X ∈ layer t d (balCount t a),
          ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = X)).card =
        (layer t d (balCount t a)).card *
          ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun X hX => fiber_card_eq a hX hA)
    rw [hpart, hconst, card_layer, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (balCount_ge_B ht hd a)
  · have hemp : (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcOm, hcEq⟩
      rcases Finset.mem_filter.mp hcOm with ⟨_, hcEdge, hcBal⟩
      have hmem := color_class_in_layer c hcEdge a
      dsimp only at hmem
      rw [hcBal a, hcEq] at hmem
      exact hA hmem
    rw [hemp, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

def completeGraph {t d : Nat} (c : Fin t × Fin (d + 3) → Fin 3) : SimpleGraph (Fin t × Fin (d + 3)) where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma completeGraph_ext {t d : Nat} {c : Fin t × Fin (d + 3) → Fin 3} (hc : c ∈ Omega t d) :
    extD (completeGraph c) := by
  classical
  intro i u v huv
  exact (Finset.mem_filter.mp hc).2.1 i u v huv

lemma completeGraph_color {t d : Nat} (c : Fin t × Fin (d + 3) → Fin 3) :
    colorD (completeGraph c) :=
  ⟨c, fun _ _ h => h⟩

lemma hit_completeGraph_imp {t d : Nat} (ht : 0 < t) {c : Fin t × Fin (d + 3) → Fin 3}
    (hc : c ∈ Omega t d) {F : Finset (Finset (Fin t × Fin (d + 3)))}
    (hhit : hitD (completeGraph c) F) :
    ∃ a : Fin 3, Finset.univ.filter (fun p => c p = a) ∈ F := by
  classical
  obtain ⟨A, hAF, hind, b, hb⟩ := hhit
  have hcEdge := (Finset.mem_filter.mp hc).2.1
  let i0 : Fin t := ⟨0, ht⟩
  have h01 : c (i0, ⟨0, by omega⟩) ≠ c (i0, ⟨1, by omega⟩) := hcEdge i0 _ _ edge01
  have h02 : c (i0, ⟨0, by omega⟩) ≠ c (i0, ⟨2, by omega⟩) := hcEdge i0 _ _ edge02
  have h12 : c (i0, ⟨1, by omega⟩) ≠ c (i0, ⟨2, by omega⟩) := hcEdge i0 _ _ edge12
  have hsurj : ∀ col : Fin 3, ∃ p : Fin t × Fin (d + 3), c p = col := by
    intro col
    rcases fin3_tri _ _ _ col h01 h02 h12 with h | h | h
    · exact ⟨(i0, ⟨0, by omega⟩), h.symm⟩
    · exact ⟨(i0, ⟨1, by omega⟩), h.symm⟩
    · exact ⟨(i0, ⟨2, by omega⟩), h.symm⟩
  have hno_tri_out : ∀ x y z : Fin t × Fin (d + 3),
      x ∉ A → y ∉ A → z ∉ A → c x ≠ c y → c x ≠ c z → c y ≠ c z → False := by
    intro x y z hx hy hz hxy hxz hyz
    exact fin2_tri (b x) (b y) (b z) (hb x hx y hy hxy) (hb x hx z hz hxz) (hb y hy z hz hyz)
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hno_tri_out (i0, ⟨0, by omega⟩) (i0, ⟨1, by omega⟩) (i0, ⟨2, by omega⟩)
      (by simp) (by simp) (by simp) h01 h02 h12
  obtain ⟨x0, hx0⟩ := hAne
  refine ⟨c x0, ?_⟩
  have hAeq : A = Finset.univ.filter (fun p => c p = c x0) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      by_contra hne
      exact hind p hp x0 hx0 hne
    · intro hcp
      by_contra hpA
      let c1 : Fin 3 := ⟨((c x0).val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      let c2 : Fin 3 := ⟨((c x0).val + 2) % 3, Nat.mod_lt _ (by omega)⟩
      obtain ⟨hc01, hc02, hc12⟩ := fin3_shift_ne (c x0)
      obtain ⟨y, hy⟩ := hsurj c1
      obtain ⟨z, hz⟩ := hsurj c2
      have hyA : y ∉ A := fun hyA => hind y hyA x0 hx0 (show c y ≠ c x0 by rw [hy]; exact hc01.symm)
      have hzA : z ∉ A := fun hzA => hind z hzA x0 hx0 (show c z ≠ c x0 by rw [hz]; exact hc02.symm)
      exact hno_tri_out p y z hpA hyA hzA (by rw [hcp, hy]; exact hc01)
        (by rw [hcp, hz]; exact hc02) (by rw [hy, hz]; exact hc12)
  rwa [← hAeq]

lemma omega_hit_bound {t d : Nat} (ht : 0 < t) (hd : 0 < d)
    (F : Finset (Finset (Fin t × Fin (d + 3)))) :
    (by classical exact ((Omega t d).filter (fun c => hitD (completeGraph c) F)).card) *
      sz t d ((t + 2) / 3) ≤ 3 * F.card * (Omega t d).card := by
  classical
  let H := (Omega t d).filter (fun c => hitD (completeGraph c) F)
  have hsub : H ⊆ Finset.univ.biUnion (fun a : Fin 3 =>
      F.biUnion (fun A => (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A))) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcOm, hhit⟩
    obtain ⟨a, ha⟩ := hit_completeGraph_imp ht hcOm hhit
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_filter.mpr ⟨hcOm, rfl⟩⟩⟩
  have h1 : H.card ≤ ∑ a : Fin 3, ∑ A ∈ F,
      ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card := by
    calc H.card ≤ (Finset.univ.biUnion (fun a : Fin 3 =>
            F.biUnion (fun A => (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a : Fin 3, (F.biUnion (fun A =>
            (Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a : Fin 3, ∑ A ∈ F,
            ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
  calc H.card * sz t d ((t + 2) / 3)
      ≤ (∑ a : Fin 3, ∑ A ∈ F,
          ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card) *
          sz t d ((t + 2) / 3) := Nat.mul_le_mul_right _ h1
    _ = ∑ a : Fin 3, ∑ A ∈ F,
          ((Omega t d).filter (fun c => Finset.univ.filter (fun p => c p = a) = A)).card *
          sz t d ((t + 2) / 3) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => Finset.sum_mul _ _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _A ∈ F, (Omega t d).card :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun A _ => fiber_mul_B_le_omega ht hd a A))
    _ = 3 * F.card * (Omega t d).card := by
        simp [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

lemma part2_lower {t d : Nat} (ht : 0 < t) (hd : 0 < d)
    (F : Finset (Finset (Fin t × Fin (d + 3))))
    (hF : ∀ G, extD G → colorD G → hitD G F) :
    sz t d ((t + 2) / 3) ≤ 3 * F.card := by
  classical
  have hEq : (Omega t d).filter (fun c => hitD (completeGraph c) F) = Omega t d := by
    ext c
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hc
    exact hF (completeGraph c) (completeGraph_ext hc) (completeGraph_color c)
  have hbd := omega_hit_bound ht hd F
  have hbd' : ((Omega t d).filter (fun c => hitD (completeGraph c) F)).card * sz t d ((t + 2) / 3) ≤
      3 * F.card * (Omega t d).card := by
    convert hbd using 3
  rw [hEq] at hbd'
  have hpos : 0 < (Omega t d).card := Finset.Nonempty.card_pos (omega_nonempty t d)
  rw [Nat.mul_comm] at hbd'
  exact Nat.le_of_mul_le_mul_right hbd' hpos

lemma part3_rand {t d N K : Nat} (ht : 0 < t) (hd : 0 < d) (hN : 0 < N)
    (f : Fin N → Finset (Finset (Fin t × Fin (d + 3))))
    (hfK : ∀ s, (f s).card ≤ K)
    (hcov : ∀ G, extD G → colorD G →
      N ≤ 2 * (by classical exact ((Finset.univ : Finset (Fin N)).filter (fun s => hitD G (f s))).card)) :
    sz t d ((t + 2) / 3) ≤ 6 * K := by
  classical
  have hsum_ge : (Omega t d).card * N ≤
      2 * ∑ c ∈ Omega t d, ((Finset.univ : Finset (Fin N)).filter (fun s => hitD (completeGraph c) (f s))).card := by
    calc (Omega t d).card * N = ∑ _c ∈ Omega t d, N := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ Omega t d, 2 * ((Finset.univ : Finset (Fin N)).filter (fun s => hitD (completeGraph c) (f s))).card :=
          Finset.sum_le_sum (fun c hc => by
            have hc' := hcov (completeGraph c) (completeGraph_ext hc) (completeGraph_color c)
            convert hc' using 3)
      _ = 2 * ∑ c ∈ Omega t d, ((Finset.univ : Finset (Fin N)).filter (fun s => hitD (completeGraph c) (f s))).card :=
          (Finset.mul_sum _ _ _).symm
  have hswap : ∑ c ∈ Omega t d,
        ((Finset.univ : Finset (Fin N)).filter (fun s => hitD (completeGraph c) (f s))).card =
      ∑ s : Fin N, ((Omega t d).filter (fun c => hitD (completeGraph c) (f s))).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap] at hsum_ge
  have hmulB : (Omega t d).card * N * sz t d ((t + 2) / 3) ≤ 6 * K * ((Omega t d).card * N) := by
    calc (Omega t d).card * N * sz t d ((t + 2) / 3)
        ≤ (2 * ∑ s : Fin N, ((Omega t d).filter (fun c => hitD (completeGraph c) (f s))).card) *
            sz t d ((t + 2) / 3) := Nat.mul_le_mul_right _ hsum_ge
      _ = 2 * ∑ s : Fin N,
            ((Omega t d).filter (fun c => hitD (completeGraph c) (f s))).card * sz t d ((t + 2) / 3) := by
          rw [Nat.mul_assoc, Finset.sum_mul]
      _ ≤ 2 * ∑ s : Fin N, 3 * (f s).card * (Omega t d).card :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun s _ => by
            have hb := omega_hit_bound ht hd (f s)
            convert hb using 3))
      _ ≤ 2 * ∑ _s : Fin N, 3 * K * (Omega t d).card :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun s _ =>
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (hfK s))))
      _ = 6 * K * ((Omega t d).card * N) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hpos : 0 < (Omega t d).card * N := Nat.mul_pos (Finset.Nonempty.card_pos (omega_nonempty t d)) hN
  rw [Nat.mul_comm ((Omega t d).card * N) (sz t d ((t + 2) / 3))] at hmulB
  exact Nat.le_of_mul_le_mul_right hmulB hpos

end PEqualNP.Outside.L_meta_61218

theorem PEqualNP.Outside.L_meta_61218 : (
letI : ∀ s : Prop, Decidable s := Classical.propDecidable
∀ (t d : Nat), 0 < t → 0 < d →
  let V := Fin t × Fin (d+3)
  let edge := fun (x y : Fin (d+3)) =>
    x ≠ y ∧ ((x.val < 3 ∧ y.val < 3) ∨ x.val = 0 ∨ y.val = 0)
  let ext := fun (G : SimpleGraph V) =>
    ∀ i u v, edge u v → G.Adj (i,u) (i,v)
  let color := fun (G : SimpleGraph V) =>
    ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y
  let hit := fun (G : SimpleGraph V) (F : Finset (Finset V)) =>
    ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
      ∃ b : V → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y
  let j := (t+2)/3
  let B := Nat.choose t j * (2^(d+1))^(t-j)
  (∃ F : Finset (Finset V), F.card ≤ 2*B ∧ ∀ G, ext G → (color G ↔ hit G F)) ∧
  (∀ F : Finset (Finset V), (∀ G, ext G → color G → hit G F) → B ≤ 3*F.card) ∧
  (∀ (N K : Nat) (f : Fin N → Finset (Finset V)), 0 < N →
    (∀ s, (f s).card ≤ K) →
    (∀ G, ext G → color G →
      N ≤ 2*((Finset.univ : Finset (Fin N)).filter (fun s => hit G (f s))).card) →
    B ≤ 6*K)
) := by
  letI : ∀ s : Prop, Decidable s := Classical.propDecidable
  intro t d ht hd
  refine ⟨PEqualNP.Outside.L_meta_61218.part1_upper t d ht hd,
    fun F hF => PEqualNP.Outside.L_meta_61218.part2_lower ht hd F hF,
    fun N K f hN hfK hcov => PEqualNP.Outside.L_meta_61218.part3_rand ht hd hN f hfK (fun G hG hcol => by
      have h := hcov G hG hcol
      have hfilt : (by classical exact ((Finset.univ : Finset (Fin N)).filter
          (fun s => PEqualNP.Outside.L_meta_61218.hitD G (f s))).card) =
          ((Finset.univ : Finset (Fin N)).filter
            (fun s => ∃ A ∈ f s, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
              ∃ b : Fin t × Fin (d+3) → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)).card := by
        congr 1
      rw [hfilt]
      exact h)⟩

