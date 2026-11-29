import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1545_aux

section Helpers

def sdiffU {α : Type*} [DecidableEq α] (a b : Finset α) : Finset α :=
  (a \ b) ∪ (b \ a)

def indep {k : ℕ} [DecidableEq (Fin k)] (u v w : Finset (Fin k)) : Prop :=
  u ≠ ∅ ∧ v ≠ ∅ ∧ u ≠ v ∧ w ≠ ∅ ∧ w ≠ u ∧ w ≠ v ∧ w ≠ sdiffU u v

def Cov {β : Type*} [DecidableEq β] (Y : Finset (Finset β)) (r : ℕ)
    (F : Fin r → Finset (Finset β)) : Prop :=
  (∀ y, y ∈ Y ↔ ∃ j, y ∈ F j) ∧
  (∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) ∧
  (∀ a b, a ≠ b → Disjoint (F a) (F b))

lemma bit_sdiffU {k : ℕ} [DecidableEq (Fin k)] (x y m : Finset (Fin k)) :
    decide ((sdiffU x y ∩ m).card % 2 = 1) =
      xor (decide ((x ∩ m).card % 2 = 1)) (decide ((y ∩ m).card % 2 = 1)) := by
  have hinter : sdiffU x y ∩ m = sdiffU (x ∩ m) (y ∩ m) := by
    ext a
    simp only [sdiffU, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hinter]
  set A := x ∩ m
  set B := y ∩ m
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  have hcard1 : (sdiffU A B).card = (A \ B).card + (B \ A).card := by
    simpa [sdiffU] using Finset.card_union_of_disjoint hdisj
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  have hsum : (sdiffU A B).card + 2 * (A ∩ B).card = A.card + B.card := by omega
  have hmod : (sdiffU A B).card % 2 = (A.card + B.card) % 2 := by omega
  rw [hmod]
  by_cases hA1 : A.card % 2 = 1 <;> by_cases hB1 : B.card % 2 = 1 <;> simp [hA1, hB1] <;> omega

lemma sdiffU_self {α : Type*} [DecidableEq α] (a : Finset α) : sdiffU a a = ∅ := by
  ext x
  simp [sdiffU]

lemma sdiffU_eq_empty_iff {α : Type*} [DecidableEq α] (a b : Finset α) :
    sdiffU a b = ∅ ↔ a = b := by
  constructor
  · intro h
    ext x
    have hx := Finset.ext_iff.mp h x
    simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, iff_false] at hx
    tauto
  · rintro rfl
    exact sdiffU_self a

lemma sdiffU_assoc_cancel1 {α : Type*} [DecidableEq α] (a b c : Finset α) :
    sdiffU a c = sdiffU a b → c = b := by
  intro h
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at hx
  tauto

lemma sdiffU_assoc_cancel2 {α : Type*} [DecidableEq α] (a c d : Finset α) :
    sdiffU a c = sdiffU c d → a = d := by
  intro h
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at hx
  tauto

lemma sdiffU_assoc_cancel3 {α : Type*} [DecidableEq α] (a b c d : Finset α) :
    sdiffU a c = sdiffU (sdiffU a b) (sdiffU c d) → b = d := by
  intro h
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at hx
  tauto

lemma sdiffU_invol {α : Type*} [DecidableEq α] (x z : Finset α) :
    sdiffU (sdiffU x z) z = x := by
  ext a
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma sdiffU_eq_iff {α : Type*} [DecidableEq α] (a b c : Finset α) :
    sdiffU a b = c ↔ a = sdiffU c b := by
  constructor <;> intro h <;> ext x <;> have hx := Finset.ext_iff.mp h x <;>
    simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at hx ⊢ <;> tauto

lemma sdiffU_ne_self {α : Type*} [DecidableEq α] {a b : Finset α} (hb : b ≠ ∅) :
    a ≠ sdiffU a b := by
  intro h
  apply hb
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, iff_false] at hx ⊢
  tauto

lemma sdiffU_three_ne {α : Type*} [DecidableEq α] {a b c : Finset α} (h : c ≠ b) :
    a ≠ sdiffU c (sdiffU a b) := by
  intro h'
  apply h
  ext t
  have ht := Finset.ext_iff.mp h' t
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at ht
  tauto

lemma sdiffU_three_ne' {α : Type*} [DecidableEq α] {a b c : Finset α} (h : c ≠ a) :
    b ≠ sdiffU c (sdiffU a b) := by
  intro h'
  apply h
  ext t
  have ht := Finset.ext_iff.mp h' t
  simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff] at ht
  tauto

lemma xor_iff_cancel {a b c : Bool} (h : (xor a c = true) ↔ (xor b c = true)) : a = b := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

lemma port_lemma {n : ℕ} {erased : Finset (Fin n)}
    {valA valB : Fin n → Bool} {a b : Finset (Fin n)}
    (ha : ∀ j, j ∈ a ↔ j ∉ erased ∧ valA j = true)
    (hb : ∀ j, j ∈ b ↔ j ∉ erased ∧ valB j = true)
    (hsub : a ⊆ b) {j : Fin n} (hj : j ∉ erased)
    (hdiff : xor (valA j) (valB j) = true) :
    valA j = false ∧ valB j = true := by
  cases hA : valA j
  · simp [hA] at hdiff
    exact ⟨rfl, hdiff⟩
  · have hja : j ∈ a := (ha j).mpr ⟨hj, hA⟩
    have hjb : j ∈ b := hsub hja
    have hB : valB j = true := ((hb j).mp hjb).2
    simp [hA, hB] at hdiff

lemma survive_common {n e : ℕ} {erased S : Finset (Fin n)}
    (he : erased.card ≤ e) (hS : e < S.card) :
    ∃ j ∈ S, j ∉ erased :=
  Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt he hS)

lemma avoid_four {k : ℕ} [DecidableEq (Fin k)] (hk : 3 ≤ k)
    (s1 s2 s3 s4 : Finset (Fin k)) :
    ∃ w : Finset (Fin k), w ≠ s1 ∧ w ≠ s2 ∧ w ≠ s3 ∧ w ≠ s4 := by
  have hcard : ({s1, s2, s3, s4} : Finset (Finset (Fin k))).card ≤ 4 := by
    calc ({s1, s2, s3, s4} : Finset (Finset (Fin k))).card
        ≤ ({s2, s3, s4} : Finset (Finset (Fin k))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({s3, s4} : Finset (Finset (Fin k))).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({s4} : Finset (Finset (Fin k))).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hpow : 4 < (Finset.univ : Finset (Finset (Fin k))).card := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hcard hpow)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

lemma extend_pair {k : ℕ} [DecidableEq (Fin k)] (hk : 3 ≤ k)
    {u v : Finset (Fin k)} (hu : u ≠ ∅) (hv : v ≠ ∅) (huv : u ≠ v) :
    ∃ w : Finset (Fin k), indep u v w := by
  obtain ⟨w, h1, h2, h3, h4⟩ := avoid_four hk ∅ u v (sdiffU u v)
  exact ⟨w, hu, hv, huv, h1, h2, h3, h4⟩

lemma extend_single {k : ℕ} [DecidableEq (Fin k)] (hk : 3 ≤ k)
    {u : Finset (Fin k)} (hu : u ≠ ∅) :
    ∃ v w : Finset (Fin k), indep u v w := by
  obtain ⟨v, h1, h2, _, _⟩ := avoid_four hk ∅ u ∅ u
  obtain ⟨w, hw⟩ := extend_pair hk hu h1 (Ne.symm h2)
  exact ⟨v, w, hw⟩

section Structural
variable {k n e : ℕ} [DecidableEq (Fin k)] [DecidableEq (Fin n)]
  (hk : 3 ≤ k)
  (erased : Finset (Fin n))
  (bit : Finset (Fin k) → Fin n → Bool)
  (val : Finset (Fin k) → Fin n → Bool)
  (img : Finset (Fin k) → Finset (Fin n))
  (hlin : ∀ x y j, bit (sdiffU x y) j = xor (bit x j) (bit y j))
  (hval : ∀ x y j, xor (val x j) (val y j) = bit (sdiffU x y) j)
  (himg : ∀ x j, j ∈ img x ↔ j ∉ erased ∧ val x j = true)
  (he : erased.card ≤ e)
  (hrhs : ∀ u v w : Finset (Fin k), indep u v w →
    e < (Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)).card)

include hk erased bit val img hlin hval himg he hrhs

lemma img_inj {a b : Finset (Fin k)} (hab : img a = img b) : a = b := by
  by_contra hne
  have hz : sdiffU a b ≠ ∅ := fun h => hne ((sdiffU_eq_empty_iff a b).mp h)
  obtain ⟨v, w, hind⟩ := extend_single hk hz
  have hS := hrhs (sdiffU a b) v w hind
  have hS' : e < (Finset.univ.filter (fun j : Fin n => bit (sdiffU a b) j = true)).card := by
    refine lt_of_lt_of_le hS (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
    exact hj.1.1
  obtain ⟨j, hjS, hjE⟩ := survive_common he hS'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjS
  have hxor : xor (val a j) (val b j) = true := by rw [hval a b j, hjS]
  have ha := port_lemma (himg a) (himg b) (le_of_eq hab) hjE hxor
  have hb := port_lemma (himg b) (himg a) (le_of_eq hab.symm) hjE (by rw [Bool.xor_comm, hxor])
  rw [ha.1] at hb
  exact absurd hb.2 (by decide)

lemma no_three_chain {a b c : Finset (Fin k)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : img a ⊆ img b) (h2 : img b ⊆ img c) : False := by
  set d1 := sdiffU a b
  set d2 := sdiffU b c
  have hd1 : d1 ≠ ∅ := fun h => hab ((sdiffU_eq_empty_iff a b).mp h)
  have hd2 : d2 ≠ ∅ := fun h => hbc ((sdiffU_eq_empty_iff b c).mp h)
  have hd12 : d1 ≠ d2 := by
    intro h
    apply hac
    ext x
    have hx := Finset.ext_iff.mp h x
    simp only [d1, d2, sdiffU, Finset.mem_union, Finset.mem_sdiff] at hx
    tauto
  obtain ⟨w, hind⟩ := extend_pair hk hd1 hd2 hd12
  have hS := hrhs d1 d2 w hind
  have hS' : e < (Finset.univ.filter (fun j : Fin n => bit d1 j = true ∧ bit d2 j = true)).card := by
    refine lt_of_lt_of_le hS (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
    exact hj.1
  obtain ⟨j, hjS, hjE⟩ := survive_common he hS'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjS
  have hxor1 : xor (val a j) (val b j) = true := by rw [hval a b j, hjS.1]
  have hxor2 : xor (val b j) (val c j) = true := by rw [hval b c j, hjS.2]
  have p1 := port_lemma (himg a) (himg b) h1 hjE hxor1
  have p2 := port_lemma (himg b) (himg c) h2 hjE hxor2
  rw [p1.2] at p2
  exact absurd p2.1 (by decide)

lemma no_disjoint_pairs {a b c d : Finset (Fin k)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : img a ⊆ img b) (h2 : img c ⊆ img d) : False := by
  set u := sdiffU a b
  set v := sdiffU c d
  set z := sdiffU a c
  have hu : u ≠ ∅ := fun h => hab ((sdiffU_eq_empty_iff a b).mp h)
  have hv : v ≠ ∅ := fun h => hcd ((sdiffU_eq_empty_iff c d).mp h)
  have hz : z ≠ ∅ := fun h => hac ((sdiffU_eq_empty_iff a c).mp h)
  have hzu : z ≠ u := fun h => hbc.symm (sdiffU_assoc_cancel1 a b c h)
  have hzv : z ≠ v := fun h => had (sdiffU_assoc_cancel2 a c d h)
  have hzuv : z ≠ sdiffU u v := fun h => hbd (sdiffU_assoc_cancel3 a b c d h)
  have hex : ∃ j : Fin n, bit u j = true ∧ bit v j = true ∧ bit z j = true ∧ j ∉ erased := by
    by_cases huv : u = v
    · obtain ⟨w, hind⟩ := extend_pair hk hu hz hzu.symm
      have hS := hrhs u z w hind
      have hS' : e < (Finset.univ.filter (fun j : Fin n => bit u j = true ∧ bit z j = true)).card := by
        refine lt_of_lt_of_le hS (Finset.card_le_card ?_)
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hj ⊢
        exact hj.1
      obtain ⟨j, hjS, hjE⟩ := survive_common he hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      exact ⟨j, hjS.1, huv ▸ hjS.1, hjS.2, hjE⟩
    · have hind : indep u v z := ⟨hu, hv, huv, hz, hzu, hzv, hzuv⟩
      have hS := hrhs u v z hind
      obtain ⟨j, hjS, hjE⟩ := survive_common he hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hjS
      exact ⟨j, hjS.1.1, hjS.1.2, hjS.2, hjE⟩
  obtain ⟨j, hbu, hbv, hbz, hjE⟩ := hex
  have p1 := port_lemma (himg a) (himg b) h1 hjE (by rw [hval a b j, hbu])
  have p2 := port_lemma (himg c) (himg d) h2 hjE (by rw [hval c d j, hbv])
  have h3 : xor (val a j) (val c j) = true := by rw [hval a c j, hbz]
  rw [p1.1, p2.1] at h3
  exact absurd h3 (by decide)

lemma counting_lemma {r : ℕ} {F : Fin r → Finset (Finset (Fin n))}
    (hcov : ∀ y, (∃ x, img x = y) ↔ ∃ j, y ∈ F j)
    (hclosed : ∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) :
    2 ^ k - 1 ≤ r := by
  let Y : Finset (Finset (Fin n)) := Finset.univ.image img
  have hinj : Function.Injective img :=
    fun a b h => img_inj hk erased bit val img hlin hval himg he hrhs h
  have hYcard : Y.card = 2 ^ k := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hcomp : ∀ j y z, y ∈ F j → y ∈ Y → z ∈ F j → z ∈ Y → y ⊆ z ∨ z ⊆ y := by
    intro j y z hyF hyY hzF hzY
    by_contra hnc
    push_neg at hnc
    have hinterF : y ∩ z ∈ F j := (hclosed j y hyF z hzF).1
    have hunionF : y ∪ z ∈ F j := (hclosed j y hyF z hzF).2
    obtain ⟨a, ha⟩ := (hcov (y ∩ z)).mpr ⟨j, hinterF⟩
    obtain ⟨b, hb⟩ := Finset.mem_image.mp hyY
    obtain ⟨c, hc⟩ := (hcov (y ∪ z)).mpr ⟨j, hunionF⟩
    have hab_img : img a ≠ img b := by
      rw [ha, hb.2]
      intro h
      apply hnc.1
      rw [← h]
      exact Finset.inter_subset_right
    have hbc_img : img b ≠ img c := by
      rw [hb.2, hc]
      intro h
      apply hnc.2
      rw [h]
      exact Finset.subset_union_right
    have hac_img : img a ≠ img c := by
      rw [ha, hc]
      intro h
      apply hnc.1
      have h1 : y ⊆ y ∪ z := Finset.subset_union_left
      rw [← h] at h1
      exact h1.trans Finset.inter_subset_right
    exact no_three_chain hk erased bit val img hlin hval himg he hrhs
      (fun h => hab_img (congrArg img h))
      (fun h => hbc_img (congrArg img h))
      (fun h => hac_img (congrArg img h))
      (by rw [ha, hb.2]; exact Finset.inter_subset_left)
      (by rw [hb.2, hc]; exact Finset.subset_union_left)
  have hle2 : ∀ j, (F j ∩ Y).card ≤ 2 := by
    intro j
    by_contra hgt
    have h3 : 3 ≤ (F j ∩ Y).card := by omega
    obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (F j ∩ Y).card)
    have hcard1 : 2 ≤ ((F j ∩ Y).erase y1).card := by
      rw [Finset.card_erase_of_mem hy1]; omega
    obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < ((F j ∩ Y).erase y1).card)
    have hcard2 : 1 ≤ (((F j ∩ Y).erase y1).erase y2).card := by
      rw [Finset.card_erase_of_mem hy2]; omega
    obtain ⟨y3, hy3⟩ := Finset.card_pos.mp (by omega : 0 < (((F j ∩ Y).erase y1).erase y2).card)
    have hy2' : y2 ∈ F j ∩ Y := (Finset.mem_erase.mp hy2).2
    have h12 : y1 ≠ y2 := (Finset.mem_erase.mp hy2).1.symm
    have hy3' : y3 ∈ F j ∩ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).2
    have h23 : y2 ≠ y3 := (Finset.mem_erase.mp hy3).1.symm
    have h13 : y1 ≠ y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).1.symm
    simp only [Finset.mem_inter] at hy1 hy2' hy3'
    have hchain : ∀ p q s, p ∈ F j → p ∈ Y → q ∈ F j → q ∈ Y → s ∈ F j → s ∈ Y →
        p ≠ q → q ≠ s → p ≠ s → p ⊆ q → q ⊆ s → False := by
      intro p q s _ hpY _ hqY _ hsY hpq hqs hps hsub1 hsub2
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hpY
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hqY
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hsY
      exact no_three_chain hk erased bit val img hlin hval himg he hrhs
        (fun h => hpq (ha ▸ hb ▸ congrArg img h))
        (fun h => hqs (hb ▸ hc ▸ congrArg img h))
        (fun h => hps (ha ▸ hc ▸ congrArg img h))
        (by rw [ha, hb]; exact hsub1) (by rw [hb, hc]; exact hsub2)
    rcases hcomp j y1 y2 hy1.1 hy1.2 hy2'.1 hy2'.2 with h12s | h21s
    · rcases hcomp j y2 y3 hy2'.1 hy2'.2 hy3'.1 hy3'.2 with h23s | h32s
      · exact hchain y1 y2 y3 hy1.1 hy1.2 hy2'.1 hy2'.2 hy3'.1 hy3'.2 h12 h23 h13 h12s h23s
      · rcases hcomp j y1 y3 hy1.1 hy1.2 hy3'.1 hy3'.2 with h13s | h31s
        · exact hchain y1 y3 y2 hy1.1 hy1.2 hy3'.1 hy3'.2 hy2'.1 hy2'.2 h13 h23.symm h12 h13s h32s
        · exact hchain y3 y1 y2 hy3'.1 hy3'.2 hy1.1 hy1.2 hy2'.1 hy2'.2 h13.symm h12 h23.symm h31s h12s
    · rcases hcomp j y1 y3 hy1.1 hy1.2 hy3'.1 hy3'.2 with h13s | h31s
      · exact hchain y2 y1 y3 hy2'.1 hy2'.2 hy1.1 hy1.2 hy3'.1 hy3'.2 h12.symm h13 h23 h21s h13s
      · rcases hcomp j y2 y3 hy2'.1 hy2'.2 hy3'.1 hy3'.2 with h23s | h32s
        · exact hchain y2 y3 y1 hy2'.1 hy2'.2 hy3'.1 hy3'.2 hy1.1 hy1.2 h23 h13.symm h12.symm h23s h31s
        · exact hchain y3 y2 y1 hy3'.1 hy3'.2 hy2'.1 hy2'.2 hy1.1 hy1.2 h23.symm h12.symm h13.symm h32s h21s
  classical
  have hchoose : ∀ y ∈ Y, ∃ j : Fin r, y ∈ F j := fun y hy => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hy
    exact (hcov y).mp ⟨x, hx⟩
  let g : Finset (Fin n) → Fin r := fun y =>
    if hy : y ∈ Y then Classical.choose (hchoose y hy) else ⟨0, by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by rw [hYcard]; positivity)
      obtain ⟨j0, _⟩ := hchoose y0 hy0
      exact Fin.elim0 j0⟩
  have hg_mem : ∀ y ∈ Y, y ∈ F (g y) := fun y hy => by
    simp only [g, dif_pos hy]
    exact Classical.choose_spec (hchoose y hy)
  let G : Fin r → Finset (Finset (Fin n)) := fun j => Y.filter (fun y => g y = j)
  have hGsub : ∀ j, G j ⊆ F j ∩ Y := fun j y hy => by
    simp only [G, Finset.mem_filter, Finset.mem_inter] at hy ⊢
    exact ⟨hy.2 ▸ hg_mem y hy.1, hy.1⟩
  have hGle2 : ∀ j, (G j).card ≤ 2 := fun j =>
    (Finset.card_le_card (hGsub j)).trans (hle2 j)
  have hGdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (G j1) (G j2) := fun j1 j2 hj => by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [G, Finset.mem_filter] at hy1 hy2
    exact hj (hy1.2.symm.trans hy2.2)
  have hYpart : Y.card = ∑ j : Fin r, (G j).card := by
    have hEq : Y = Finset.univ.biUnion G := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, G, Finset.mem_filter]
      constructor
      · intro hy; exact ⟨g y, hy, rfl⟩
      · rintro ⟨_, hy, _⟩; exact hy
    rw [hEq, Finset.card_biUnion (fun j1 _ j2 _ h => hGdisj j1 j2 h)]
  have hAtMostOne : ∀ j1 j2 : Fin r, j1 ≠ j2 → (G j1).card = 2 → (G j2).card ≤ 1 := by
    intro j1 j2 hj12 hc1
    by_contra hc2
    have hc2' : 2 ≤ (G j2).card := by omega
    obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (G j1).card)
    obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1]; omega : 0 < ((G j1).erase y1).card)
    have h12 : y1 ≠ y2 := (Finset.mem_erase.mp hy2).1.symm
    have hy2' : y2 ∈ G j1 := (Finset.mem_erase.mp hy2).2
    obtain ⟨y3, hy3⟩ := Finset.card_pos.mp (by omega : 0 < (G j2).card)
    obtain ⟨y4, hy4⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy3]; omega : 0 < ((G j2).erase y3).card)
    have h34 : y3 ≠ y4 := (Finset.mem_erase.mp hy4).1.symm
    have hy4' : y4 ∈ G j2 := (Finset.mem_erase.mp hy4).2
    have hdisj := hGdisj j1 j2 hj12
    rw [Finset.disjoint_left] at hdisj
    have h13 : y1 ≠ y3 := fun h => hdisj hy1 (h ▸ hy3)
    have h14 : y1 ≠ y4 := fun h => hdisj hy1 (h ▸ hy4')
    have h23 : y2 ≠ y3 := fun h => hdisj hy2' (h ▸ hy3)
    have h24 : y2 ≠ y4 := fun h => hdisj hy2' (h ▸ hy4')
    have hm1 := Finset.mem_inter.mp (hGsub j1 hy1)
    have hm2 := Finset.mem_inter.mp (hGsub j1 hy2')
    have hm3 := Finset.mem_inter.mp (hGsub j2 hy3)
    have hm4 := Finset.mem_inter.mp (hGsub j2 hy4')
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm1.2
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm2.2
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hm3.2
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hm4.2
    have hnd : ∀ p q : Finset (Fin k), img p ≠ img q → p ≠ q := fun p q h hpq => h (congrArg img hpq)
    have hp1 : img a ⊆ img b ∨ img b ⊆ img a := by
      rw [ha, hb]; exact hcomp j1 y1 y2 hm1.1 hm1.2 hm2.1 hm2.2
    have hp2 : img c ⊆ img d ∨ img d ⊆ img c := by
      rw [hc, hd]; exact hcomp j2 y3 y4 hm3.1 hm3.2 hm4.1 hm4.2
    rcases hp1 with h12s | h21s <;> rcases hp2 with h34s | h43s
    · exact no_disjoint_pairs hk erased bit val img hlin hval himg he hrhs
        (hnd _ _ (by rw [ha, hb]; exact h12)) (hnd _ _ (by rw [ha, hc]; exact h13))
        (hnd _ _ (by rw [ha, hd]; exact h14)) (hnd _ _ (by rw [hb, hc]; exact h23))
        (hnd _ _ (by rw [hb, hd]; exact h24)) (hnd _ _ (by rw [hc, hd]; exact h34)) h12s h34s
    · exact no_disjoint_pairs hk erased bit val img hlin hval himg he hrhs
        (hnd _ _ (by rw [ha, hb]; exact h12)) (hnd _ _ (by rw [ha, hd]; exact h14))
        (hnd _ _ (by rw [ha, hc]; exact h13)) (hnd _ _ (by rw [hb, hd]; exact h24))
        (hnd _ _ (by rw [hb, hc]; exact h23)) (hnd _ _ (by rw [hd, hc]; exact h34.symm)) h12s h43s
    · exact no_disjoint_pairs hk erased bit val img hlin hval himg he hrhs
        (hnd _ _ (by rw [hb, ha]; exact h12.symm)) (hnd _ _ (by rw [hb, hc]; exact h23))
        (hnd _ _ (by rw [hb, hd]; exact h24)) (hnd _ _ (by rw [ha, hc]; exact h13))
        (hnd _ _ (by rw [ha, hd]; exact h14)) (hnd _ _ (by rw [hc, hd]; exact h34)) h21s h34s
    · exact no_disjoint_pairs hk erased bit val img hlin hval himg he hrhs
        (hnd _ _ (by rw [hb, ha]; exact h12.symm)) (hnd _ _ (by rw [hb, hd]; exact h24))
        (hnd _ _ (by rw [hb, hc]; exact h23)) (hnd _ _ (by rw [ha, hd]; exact h14))
        (hnd _ _ (by rw [ha, hc]; exact h13)) (hnd _ _ (by rw [hd, hc]; exact h34.symm)) h21s h43s
  have hsum_le : ∑ j : Fin r, (G j).card ≤ r + 1 := by
    by_cases hex2 : ∃ j0 : Fin r, (G j0).card = 2
    · obtain ⟨j0, hj0⟩ := hex2
      have hother : ∀ j ∈ Finset.univ.erase j0, (G j).card ≤ 1 := fun j hj =>
        hAtMostOne j0 j (Finset.mem_erase.mp hj).1.symm hj0
      have hsum1 : ∑ j ∈ Finset.univ.erase j0, (G j).card ≤ (Finset.univ.erase j0).card :=
        Finset.sum_le_card_nsmul _ _ 1 hother |>.trans (by simp)
      rw [← Finset.add_sum_erase Finset.univ (fun j => (G j).card) (Finset.mem_univ j0), hj0]
      have hcard_erase : (Finset.univ.erase j0 : Finset (Fin r)).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]
      have hrpos : 1 ≤ r := Fin.pos j0
      omega
    · push_neg at hex2
      have hle1 : ∀ j ∈ (Finset.univ : Finset (Fin r)), (G j).card ≤ 1 := fun j _ => by
        have := hGle2 j; have := hex2 j; omega
      have hsum1 : ∑ j : Fin r, (G j).card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.sum_le_card_nsmul _ _ 1 hle1 |>.trans (by simp)
      rw [Finset.card_fin] at hsum1
      omega
  omega

end Structural

section CoverConstructions
variable {β : Type*} [DecidableEq β]

lemma singletons {Y : Finset (Finset β)} {r : ℕ} (hYr : Y.card ≤ r) :
    ∃ F : Fin r → Finset (Finset β), Cov Y r F ∧ ∀ y ∈ Y, ∃ j, F j = {y} := by
  let F : Fin r → Finset (Finset β) := fun j =>
    if hj : (j : ℕ) < Y.card then {(Y.equivFin.symm ⟨j.1, hj⟩).1} else ∅
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y
    constructor
    · intro hy
      let i := Y.equivFin ⟨y, hy⟩
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hYr⟩, ?_⟩
      simp only [F, dif_pos i.2, Finset.mem_singleton]
      have hsymm : Y.equivFin.symm i = ⟨y, hy⟩ := Y.equivFin.symm_apply_apply ⟨y, hy⟩
      exact congrArg Subtype.val hsymm.symm
    · rintro ⟨j, hj⟩
      by_cases hlt : (j : ℕ) < Y.card
      · simp only [F, dif_pos hlt, Finset.mem_singleton] at hj
        rw [hj]
        exact (Y.equivFin.symm ⟨j.1, hlt⟩).2
      · simp [F, dif_neg hlt] at hj
  · intro j y hy z hz
    by_cases hlt : (j : ℕ) < Y.card
    · simp only [F, dif_pos hlt, Finset.mem_singleton] at hy hz ⊢
      rw [hy, hz, Finset.inter_self, Finset.union_self]
      exact ⟨rfl, rfl⟩
    · simp [F, dif_neg hlt] at hy
  · intro a b hab
    rw [Finset.disjoint_left]
    intro y hya hyb
    by_cases ha : (a : ℕ) < Y.card <;> by_cases hb : (b : ℕ) < Y.card
    · simp only [F, dif_pos ha, dif_pos hb, Finset.mem_singleton] at hya hyb
      have hsub : (⟨a.1, ha⟩ : Fin Y.card) = ⟨b.1, hb⟩ :=
        Y.equivFin.symm.injective (Subtype.ext (hya.symm.trans hyb))
      exact hab (Fin.ext (congrArg (Fin.val : Fin Y.card → ℕ) hsub))
    · simp [F, dif_neg hb] at hyb
    · simp [F, dif_neg ha] at hya
    · simp [F, dif_neg ha] at hya
  · intro y hy
    let i := Y.equivFin ⟨y, hy⟩
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hYr⟩, ?_⟩
    simp only [F, dif_pos i.2]
    have hsymm : Y.equivFin.symm i = ⟨y, hy⟩ := Y.equivFin.symm_apply_apply ⟨y, hy⟩
    rw [hsymm]

lemma merge_cov {Y : Finset (Finset β)} {r : ℕ} {F : Fin r → Finset (Finset β)}
    (hcov : Cov Y r F) {j0 : Fin r} {p q : Finset β}
    (hF : F j0 = {p}) (hq : q ∉ Y) (hpq : p ⊆ q) :
    Cov (insert q Y) r (Function.update F j0 {p, q}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      rcases Finset.mem_insert.mp hy with rfl | hyY
      · exact ⟨j0, by simp⟩
      · obtain ⟨j, hj⟩ := (hcov.1 y).mp hyY
        by_cases hj0 : j = j0
        · subst hj0
          rw [hF, Finset.mem_singleton] at hj
          exact ⟨j, by simp [hj]⟩
        · exact ⟨j, by simpa [Function.update_of_ne hj0] using hj⟩
    · rintro ⟨j, hj⟩
      by_cases hj0 : j = j0
      · subst hj0
        simp only [Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_insert_of_mem ((hcov.1 y).mpr ⟨j, by rw [hF]; simp⟩)
        · exact Finset.mem_insert_self y Y
      · simp only [Function.update_of_ne hj0] at hj
        exact Finset.mem_insert_of_mem ((hcov.1 y).mpr ⟨j, hj⟩)
  · intro j y hy z hz
    by_cases hj0 : j = j0
    · subst hj0
      simp only [Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hy hz ⊢
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp
      · simp [Finset.inter_eq_left.mpr hpq, Finset.union_eq_right.mpr hpq]
      · simp [Finset.inter_eq_right.mpr hpq, Finset.union_eq_left.mpr hpq]
      · simp
    · simp only [Function.update_of_ne hj0] at hy hz ⊢
      exact hcov.2.1 j y hy z hz
  · intro a b hab
    by_cases ha : a = j0 <;> by_cases hb : b = j0
    · exact absurd (ha.trans hb.symm) hab
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb, Finset.disjoint_left]
      intro y hya hyb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hya
      rcases hya with rfl | rfl
      · have hdisj := hcov.2.2 a b hab
        rw [Finset.disjoint_left] at hdisj
        exact hdisj (by rw [hF]; simp) hyb
      · exact hq ((hcov.1 y).mpr ⟨b, hyb⟩)
    · subst hb
      rw [Function.update_of_ne ha, Function.update_self, Finset.disjoint_left]
      intro y hya hyb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyb
      rcases hyb with rfl | rfl
      · have hdisj := hcov.2.2 a b hab
        rw [Finset.disjoint_left] at hdisj
        exact hdisj hya (by rw [hF]; simp)
      · exact hq ((hcov.1 y).mpr ⟨a, hya⟩)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hcov.2.2 a b hab

lemma cov_two_chains {α : Type*} [Fintype α] [DecidableEq α] (img : α → Finset β)
    (hinj : Function.Injective img) {a0 a1 a2 a3 : α}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3)
    (h23 : a2 ≠ a3) (hs1 : img a0 ⊆ img a1) (hs2 : img a2 ⊆ img a3) :
    ∃ F : Fin (Fintype.card α - 2) → Finset (Finset β),
      Cov (Finset.univ.image img) (Fintype.card α - 2) F := by
  have hne : ∀ {x y : α}, x ≠ y → img x ≠ img y := fun hxy h => hxy (hinj h)
  set Y := Finset.univ.image img with hY
  have hYcard : Y.card = Fintype.card α := by
    rw [hY, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hm1 : img a1 ∈ Y := Finset.mem_image_of_mem img (Finset.mem_univ a1)
  have hm3 : img a3 ∈ Y.erase (img a1) :=
    Finset.mem_erase.mpr ⟨hne h13.symm, Finset.mem_image_of_mem img (Finset.mem_univ a3)⟩
  set Y' := (Y.erase (img a1)).erase (img a3) with hY'
  have hY'card : Y'.card ≤ Fintype.card α - 2 := by
    rw [hY', Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm1, hYcard]; omega
  obtain ⟨F, hcov, hsing⟩ := singletons hY'card
  have h0 : img a0 ∈ Y' := Finset.mem_erase.mpr ⟨hne h03,
    Finset.mem_erase.mpr ⟨hne h01, Finset.mem_image_of_mem img (Finset.mem_univ a0)⟩⟩
  have h2 : img a2 ∈ Y' := Finset.mem_erase.mpr ⟨hne h23,
    Finset.mem_erase.mpr ⟨hne h12.symm, Finset.mem_image_of_mem img (Finset.mem_univ a2)⟩⟩
  obtain ⟨j1, hj1⟩ := hsing _ h0
  obtain ⟨j2, hj2⟩ := hsing _ h2
  have hj12 : j1 ≠ j2 := by
    rintro rfl
    rw [hj1] at hj2
    exact hne h02 (Finset.singleton_injective hj2)
  have hq1 : img a1 ∉ Y' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hcov1 := merge_cov hcov hj1 hq1 hs1
  have hF2 : Function.update F j1 {img a0, img a1} j2 = {img a2} := by
    rw [Function.update_of_ne hj12.symm, hj2]
  have hq2 : img a3 ∉ insert (img a1) Y' := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hne h13.symm, Finset.notMem_erase _ _⟩
  have hcov2 := merge_cov hcov1 hF2 hq2 hs2
  have hYeq : insert (img a3) (insert (img a1) Y') = Y := by
    rw [Finset.insert_comm, hY', Finset.insert_erase hm3, Finset.insert_erase hm1]
  rw [hYeq] at hcov2
  exact ⟨_, hcov2⟩

lemma cov_two_collisions {α : Type*} [Fintype α] [DecidableEq α] (img : α → Finset β)
    {a b c d : α} (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) (hbd : b ≠ d)
    (h1 : img a = img b) (h2 : img c = img d) :
    ∃ F : Fin (Fintype.card α - 2) → Finset (Finset β),
      Cov (Finset.univ.image img) (Fintype.card α - 2) F := by
  have hd : d ∈ (Finset.univ : Finset α).erase b :=
    Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_univ d⟩
  have hScard : (((Finset.univ : Finset α).erase b).erase d).card = Fintype.card α - 2 := by
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ]; omega
  have hYeq : (((Finset.univ : Finset α).erase b).erase d).image img = Finset.univ.image img := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _))
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxb : x = b
    · subst hxb
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨had,
        Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩, h1⟩
    · by_cases hxd : x = d
      · subst hxd
        exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hcd,
          Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩⟩, h2⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxd,
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩⟩, rfl⟩
  have hle : (Finset.univ.image img).card ≤ Fintype.card α - 2 := by
    rw [← hYeq]; exact Finset.card_image_le.trans hScard.le
  obtain ⟨F, hcov, _⟩ := singletons hle
  exact ⟨F, hcov⟩

end CoverConstructions

set_option maxHeartbeats 1000000 in
theorem main_aux :
∀ (k n e : Nat) (mask : Fin n → Finset (Fin k)) (separate : Bool), 3 ≤ k →
let L := Finset (Fin k)
let W := Finset (Fin n)
let independent := fun (u v w : L) =>
  u ≠ ∅ ∧ v ≠ ∅ ∧ u ≠ v ∧ w ≠ ∅ ∧ w ≠ u ∧ w ≠ v ∧ w ≠ (u \ v) ∪ (v \ u)
let bit := fun (x : L) (j : Fin n) => decide ((x ∩ mask j).card % 2 = 1)
let image := fun (erased flips : W) (x : L) => Finset.univ.filter
  (fun j : Fin n => j ∉ erased ∧ xor (bit x j) (decide (j ∈ flips)) = true)
let coverable := fun (erased : W) (r : Nat) => ∃ (flips : W) (F : Fin r → Finset W),
  (∀ y, (∃ x, image erased flips x = y) ↔ ∃ j, y ∈ F j) ∧
  (∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) ∧
  (separate = true → ∀ a b, a ≠ b → Disjoint (F a) (F b))
(∀ erased : W, erased.card ≤ e → ∀ r : Nat, coverable erased r ↔ 2^k-1 ≤ r) ↔
∀ u v w : L, independent u v w →
  e < (Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)).card := by
  intro k n e mask separate hk
  dsimp only
  have hLcard : (Finset.univ : Finset (Finset (Fin k))).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hpow8 : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  let bit : Finset (Fin k) → Fin n → Bool := fun x j => decide ((x ∩ mask j).card % 2 = 1)
  let image : Finset (Fin n) → Finset (Fin n) → Finset (Fin k) → Finset (Fin n) :=
    fun erased flips x => Finset.univ.filter
      (fun j : Fin n => j ∉ erased ∧ xor (bit x j) (decide (j ∈ flips)) = true)
  have hlin : ∀ x y j, bit (sdiffU x y) j = xor (bit x j) (bit y j) :=
    fun x y j => bit_sdiffU x y (mask j)
  have hbit0 : ∀ j, bit ∅ j = false := fun j => by
    simp only [bit, Finset.empty_inter, Finset.card_empty]
    rfl
  have hsdiff_eq : ∀ a b : Finset (Fin k), (a \ b) ∪ (b \ a) = sdiffU a b := fun a b => by
    ext x
    simp only [sdiffU, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro hlhs u v w hind
    by_contra hle
    have he : (Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)).card ≤ e :=
      Nat.le_of_not_lt hle
    set erased : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)
    set flips : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => bit v j && bit w j)
    let img : Finset (Fin k) → Finset (Fin n) := image erased flips
    let Y : Finset (Finset (Fin n)) := Finset.univ.image img
    have hsub1 : img ∅ ⊆ img u := by
      intro j hj
      simp only [img, image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hbit0 j, Bool.false_xor] at hj
      have hjf : j ∈ flips := of_decide_eq_true hj.2
      have hjf' := (Finset.mem_filter.mp hjf).2
      simp only [Bool.and_eq_true] at hjf'
      have hbu : bit u j = false := by
        by_contra hbt
        have hbt' : bit u j = true := Bool.eq_true_of_not_eq_false hbt
        apply hj.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hbt', hjf'.1, hjf'.2]⟩
      exact ⟨hj.1, by simp [hbu, hj.2]⟩
    have hsub2 : img w ⊆ img (sdiffU w v) := by
      intro j hj
      simp only [img, image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hbv : bit v j = false := by
        by_contra hbt
        have hbt' : bit v j = true := Bool.eq_true_of_not_eq_false hbt
        cases hbw : bit w j
        · have hnf : j ∉ flips := fun h => by
            have := (Finset.mem_filter.mp h).2
            simp [hbw] at this
          simp [hbw, hnf] at hj
        · have hf : j ∈ flips := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hbt', hbw]⟩
          simp [hbw, hf] at hj
      refine ⟨hj.1, ?_⟩
      rw [hlin w v j, hbv, Bool.xor_false]
      exact hj.2
    have hcard : Fintype.card (Finset (Fin k)) = 2 ^ k := by
      rw [Fintype.card_finset, Fintype.card_fin]
    have hcovF : ∃ F : Fin (2 ^ k - 2) → Finset (Finset (Fin n)),
        Cov (Finset.univ.image img) (2 ^ k - 2) F := by
      clear hlhs hle
      rw [← hcard]
      by_cases hinj : Function.Injective img
      · have h03 : (∅ : Finset (Fin k)) ≠ sdiffU w v :=
          fun h => hind.2.2.2.2.2.1 ((sdiffU_eq_empty_iff w v).mp h.symm)
        have h13 : u ≠ sdiffU w v := fun h => hind.2.2.2.2.2.2
          (by rw [hsdiff_eq u v]; exact (sdiffU_eq_iff w v u).mp h.symm)
        exact cov_two_chains img hinj hind.1.symm hind.2.2.2.1.symm h03
          hind.2.2.2.2.1.symm h13 (sdiffU_ne_self hind.2.1) hsub1 hsub2
      · simp only [Function.Injective, not_forall, exists_prop] at hinj
        obtain ⟨a, b, hab_img, hab⟩ := hinj
        have habj : ∀ j, j ∉ erased → bit a j = bit b j := by
          intro j hjE
          have ha := Finset.ext_iff.mp hab_img j
          simp only [img, image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact xor_iff_cancel ⟨fun h => (ha.mp ⟨hjE, h⟩).2, fun h => (ha.mpr ⟨hjE, h⟩).2⟩
        have himg_z : ∀ x, img (sdiffU x (sdiffU a b)) = img x := by
          intro x
          ext j
          simp only [img, image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hjE, hbx⟩
            refine ⟨hjE, ?_⟩
            rwa [hlin x (sdiffU a b) j, hlin a b j, habj j hjE, Bool.xor_self,
              Bool.xor_false] at hbx
          · rintro ⟨hjE, hbx⟩
            refine ⟨hjE, ?_⟩
            rwa [hlin x (sdiffU a b) j, hlin a b j, habj j hjE, Bool.xor_self, Bool.xor_false]
        obtain ⟨c, hca, hcb, _, _⟩ := avoid_four hk a b a b
        have hz : sdiffU a b ≠ ∅ := fun h => hab ((sdiffU_eq_empty_iff a b).mp h)
        exact cov_two_collisions img hab (sdiffU_three_ne hcb) hcb (sdiffU_ne_self hz)
          (sdiffU_three_ne' hca) hab_img (himg_z c).symm
    obtain ⟨F, hcov⟩ := hcovF
    have hcov2 : ∃ (flips' : Finset (Fin n)) (F : Fin (2 ^ k - 2) → Finset (Finset (Fin n))),
        (∀ y, (∃ x, image erased flips' x = y) ↔ ∃ j : Fin (2 ^ k - 2), y ∈ F j) ∧
        (∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) ∧
        (separate = true → ∀ a b, a ≠ b → Disjoint (F a) (F b)) := by
      refine ⟨flips, F, fun y => ?_, hcov.2.1, fun _ => hcov.2.2⟩
      rw [← hcov.1 y, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      exact Iff.rfl
    have hcontra : 2 ^ k - 1 ≤ 2 ^ k - 2 := (hlhs erased he (2 ^ k - 2)).mp hcov2
    omega
  · intro hrhs erased he r
    constructor
    · rintro ⟨flips, F, hcov, hclosed, _⟩
      exact counting_lemma hk erased bit (fun x j => xor (bit x j) (decide (j ∈ flips)))
        (image erased flips) hlin
        (fun x y j => by rw [hlin]; cases bit x j <;> cases bit y j <;> cases decide (j ∈ flips) <;> rfl)
        (fun x j => by simp [image]) he
        (fun u v w hind => hrhs u v w ⟨hind.1, hind.2.1, hind.2.2.1, hind.2.2.2.1,
          hind.2.2.2.2.1, hind.2.2.2.2.2.1, by rw [hsdiff_eq u v]; exact hind.2.2.2.2.2.2⟩)
        hcov hclosed
    · intro hr
      let img : Finset (Fin k) → Finset (Fin n) := image erased ∅
      let Y : Finset (Finset (Fin n)) := Finset.univ.image img
      have himg0 : img ∅ = ∅ := by
        ext j
        simp [img, image, hbit0 j]
      let x1 : Finset (Fin k) := {⟨0, by omega⟩}
      have hx1 : x1 ≠ ∅ := Finset.singleton_ne_empty _
      by_cases hx10 : img x1 = img ∅
      · have hYsub : Y = (Finset.univ.erase x1).image img := by
          apply Finset.Subset.antisymm
          · intro y hy
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
            by_cases hxx1 : x = x1
            · subst hxx1
              exact Finset.mem_image.mpr ⟨∅, Finset.mem_erase.mpr ⟨hx1.symm, Finset.mem_univ ∅⟩, hx10.symm⟩
            · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxx1, Finset.mem_univ x⟩, rfl⟩
          · exact Finset.image_subset_image (Finset.subset_univ _)
        have hYcard : Y.card ≤ r := by
          rw [hYsub]
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ x1), hLcard]
          exact hr
        obtain ⟨F, hcov, _⟩ := singletons hYcard
        refine ⟨∅, F, ?_, hcov.2.1, fun _ => hcov.2.2⟩
        intro y
        rw [← hcov.1 y]
        simp [Y, img, image, bit]
      · let Y' : Finset (Finset (Fin n)) := Y.erase (img x1)
        have hx1_mem : img x1 ∈ Y := Finset.mem_image_of_mem img (Finset.mem_univ x1)
        have hY'card : Y'.card ≤ r := by
          rw [Finset.card_erase_of_mem hx1_mem]
          have hYle : Y.card ≤ 2 ^ k := by
            refine Finset.card_image_le.trans ?_
            rw [hLcard]
          omega
        obtain ⟨F, hcov, hsing⟩ := singletons hY'card
        have h0_mem : img ∅ ∈ Y' :=
          Finset.mem_erase.mpr ⟨fun h => hx10 h.symm, Finset.mem_image_of_mem img (Finset.mem_univ ∅)⟩
        obtain ⟨j0, hj0⟩ := hsing (img ∅) h0_mem
        have hcov' := merge_cov hcov hj0 (Finset.notMem_erase _ _) (by rw [himg0]; exact Finset.empty_subset _)
        rw [Finset.insert_erase hx1_mem] at hcov'
        refine ⟨∅, _, ?_, hcov'.2.1, fun _ => hcov'.2.2⟩
        intro y
        rw [← hcov'.1 y]
        simp [Y, img, image, bit]

theorem main : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k n e : Nat) (mask : Fin n → Finset (Fin k)) (separate : Bool), 3 ≤ k →
let L := Finset (Fin k)
let W := Finset (Fin n)
let independent := fun (u v w : L) =>
  u ≠ ∅ ∧ v ≠ ∅ ∧ u ≠ v ∧ w ≠ ∅ ∧ w ≠ u ∧ w ≠ v ∧ w ≠ (u \ v) ∪ (v \ u)
let bit := fun (x : L) (j : Fin n) => decide ((x ∩ mask j).card % 2 = 1)
let image := fun (erased flips : W) (x : L) => Finset.univ.filter
  (fun j : Fin n => j ∉ erased ∧ xor (bit x j) (decide (j ∈ flips)) = true)
let coverable := fun (erased : W) (r : Nat) => ∃ (flips : W) (F : Fin r → Finset W),
  (∀ y, (∃ x, image erased flips x = y) ↔ ∃ j, y ∈ F j) ∧
  (∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) ∧
  (separate = true → ∀ a b, a ≠ b → Disjoint (F a) (F b))
(∀ erased : W, erased.card ≤ e → ∀ r : Nat, coverable erased r ↔ 2^k-1 ≤ r) ↔
∀ u v w : L, independent u v w →
  e < (Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)).card) := by
  intro k n e mask separate hk
  dsimp only
  have h := main_aux k n e mask separate hk
  dsimp only at h
  convert h

end Helpers

end PEqualNP.Outside.L_lib_1545_aux

theorem PEqualNP.Outside.L_lib_1545 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k n e : Nat) (mask : Fin n → Finset (Fin k)) (separate : Bool), 3 ≤ k →
let L := Finset (Fin k)
let W := Finset (Fin n)
let independent := fun (u v w : L) =>
  u ≠ ∅ ∧ v ≠ ∅ ∧ u ≠ v ∧ w ≠ ∅ ∧ w ≠ u ∧ w ≠ v ∧ w ≠ (u \ v) ∪ (v \ u)
let bit := fun (x : L) (j : Fin n) => decide ((x ∩ mask j).card % 2 = 1)
let image := fun (erased flips : W) (x : L) => Finset.univ.filter
  (fun j : Fin n => j ∉ erased ∧ xor (bit x j) (decide (j ∈ flips)) = true)
let coverable := fun (erased : W) (r : Nat) => ∃ (flips : W) (F : Fin r → Finset W),
  (∀ y, (∃ x, image erased flips x = y) ↔ ∃ j, y ∈ F j) ∧
  (∀ j, ∀ y ∈ F j, ∀ z ∈ F j, y ∩ z ∈ F j ∧ y ∪ z ∈ F j) ∧
  (separate = true → ∀ a b, a ≠ b → Disjoint (F a) (F b))
(∀ erased : W, erased.card ≤ e → ∀ r : Nat, coverable erased r ↔ 2^k-1 ≤ r) ↔
∀ u v w : L, independent u v w →
  e < (Finset.univ.filter (fun j : Fin n => bit u j && bit v j && bit w j)).card) :=
  PEqualNP.Outside.L_lib_1545_aux.main
