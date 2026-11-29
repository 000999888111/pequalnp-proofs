import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1769
open Finset

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma zmod2_add_eq_zero {a b : ZMod 2} : a + b = 0 ↔ a = b := by revert a b; decide

lemma vec_add_self {h : ℕ} (x : Fin h → ZMod 2) : x + x = 0 := by
  funext j; exact zmod2_add_self (x j)

lemma vsum_apply {ι : Type*} {h : ℕ} (s : Finset ι) (g : ι → Fin h → ZMod 2) (j : Fin h) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [sum_insert ha, sum_insert ha, Pi.add_apply, ih]

section Orbit
variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def orb (x0 : Fin n) (j : ℕ) : Fin n := (σ ^ j) x0

lemma orb_succ (x0 : Fin n) (j : ℕ) : orb σ x0 (j+1) = σ (orb σ x0 j) := by
  simp [orb, pow_succ', Equiv.Perm.mul_apply]

lemma orb_add (x0 : Fin n) (i j : ℕ) : orb σ x0 (i + j) = (σ ^ i) (orb σ x0 j) := by
  simp [orb, pow_add, Equiv.Perm.mul_apply]

theorem orbit_facts (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y) (x0 : Fin n) :
    orb σ x0 n = x0 ∧ (∀ i i', i < n → i' < n → orb σ x0 i = orb σ x0 i' → i = i') ∧
    (∀ y, ∃ j < n, orb σ x0 j = y) := by
  classical
  have hex : ∃ m, 0 < m ∧ orb σ x0 m = x0 := by
    obtain ⟨j, hj⟩ := htr x0 (σ.symm x0)
    exact ⟨j+1, Nat.succ_pos _, by rw [orb_succ, orb, hj]; simp⟩
  obtain ⟨hm0, hmx⟩ : 0 < Nat.find hex ∧ orb σ x0 (Nat.find hex) = x0 := Nat.find_spec hex
  have hmin : ∀ m', 0 < m' → m' < Nat.find hex → orb σ x0 m' ≠ x0 :=
    fun m' h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = m at hm0 hmx hmin
  have hper1 : ∀ t, orb σ x0 (t + m) = orb σ x0 t := by
    intro t; rw [orb_add, hmx]; rfl
  have hper : ∀ q t, orb σ x0 (t + m * q) = orb σ x0 t := by
    intro q; induction q with
    | zero => intro t; simp
    | succ q ih => intro t; rw [Nat.mul_succ, ← add_assoc, hper1, ih]
  have hinj : ∀ i i', i < m → i' < m → orb σ x0 i = orb σ x0 i' → i = i' := by
    have key : ∀ i i', i < i' → i' < m → orb σ x0 i ≠ orb σ x0 i' := by
      intro i i' hii hi' heq
      have h2 : orb σ x0 i' = (σ ^ i) (orb σ x0 (i' - i)) := by
        rw [← orb_add]; congr 1; omega
      rw [h2] at heq
      have : orb σ x0 (i' - i) = x0 := ((σ ^ i).injective (by rw [← heq]; rfl)).symm
      exact hmin (i' - i) (by omega) (by omega) this
    intro i i' hi hi' heq
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd heq (key i i' h hi')
    · exact h
    · exact absurd heq.symm (key i' i h hi)
  have hsurj : ∀ y, ∃ j < m, orb σ x0 j = y := by
    intro y
    obtain ⟨j, hj⟩ := htr x0 y
    refine ⟨j % m, Nat.mod_lt _ hm0, ?_⟩
    rw [← hper (j / m) (j % m), Nat.mod_add_div]; exact hj
  have hmn : m = n := by
    apply le_antisymm
    · have : ((range m).image (orb σ x0)).card = m := by
        rw [card_image_of_injOn, card_range]
        intro a ha b hb hab
        exact hinj a b (mem_range.mp ha) (mem_range.mp hb) hab
      calc m = _ := this.symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := by simp
    · calc n = (univ : Finset (Fin n)).card := by simp
        _ ≤ ((range m).image (orb σ x0)).card := by
            apply card_le_card
            intro y _
            obtain ⟨j, hj, rfl⟩ := hsurj y
            exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
        _ ≤ (range m).card := card_image_le
        _ = m := card_range m
  subst hmn
  exact ⟨hmx, hinj, hsurj⟩

lemma good_cases (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) : π = 1 ∨ π = σ := by
  by_cases h : ∀ i, π i = i
  · left; ext i; simp [h i]
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hP0 : π i = σ i ∧ σ i ≠ i := by
      have := (hπ i).resolve_left hi
      exact ⟨this, fun h' => hi (this.trans h')⟩
    have step : ∀ y, π y = σ y ∧ σ y ≠ y → π (σ y) = σ (σ y) ∧ σ (σ y) ≠ σ y := by
      intro y ⟨hy1, hy2⟩
      rcases hπ (σ y) with h1 | h1
      · exact absurd (π.injective (h1.trans hy1.symm)) hy2
      · exact ⟨h1, fun h' => hy2 (σ.injective h')⟩
    have hall : ∀ j, π ((σ ^ j) i) = σ ((σ ^ j) i) ∧ σ ((σ ^ j) i) ≠ (σ ^ j) i := by
      intro j; induction j with
      | zero => simpa using hP0
      | succ j ih =>
        have := step _ ih
        simpa [pow_succ', Equiv.Perm.mul_apply] using this
    ext y
    obtain ⟨j, rfl⟩ := htr i y
    simp [(hall j).1]

end Orbit

section Works
variable {n h : ℕ} (σ : Equiv.Perm (Fin n))

def ind (P : Finset (Fin n)) (y : Fin n) : ZMod 2 := if y ∈ P then 1 else 0

def D (P : Fin h → Finset (Fin n)) (y : Fin n) : Fin h → ZMod 2 :=
  fun j => ind (P j) y + ind (P j) (σ y)

def NoZ (k : ℕ) (P : Fin h → Finset (Fin n)) : Prop :=
  ∀ U : Finset (Fin n), U.card % 2 = 1 → U.card ≤ k → ∑ y ∈ U, D σ P y ≠ 0

lemma card_inter_cast [DecidableEq (Fin n)] (S P : Finset (Fin n)) :
    (((S ∩ P).card : ℕ) : ZMod 2) = ∑ y ∈ S, ind P y := by
  classical
  have : S ∩ P = S.filter (· ∈ P) := by ext y; simp
  rw [this, card_filter]; push_cast
  refine sum_congr rfl fun y _ => ?_
  unfold ind; split_ifs <;> simp_all

lemma par_iff [DecidableEq (Fin n)] (P : Fin h → Finset (Fin n)) (U : Finset (Fin n)) (j : Fin h) :
    ((U.image fun i => (1 : Equiv.Perm (Fin n)) i) ∩ P j).card % 2 =
      ((U.image fun i => σ i) ∩ P j).card % 2 ↔ (∑ y ∈ U, D σ P y) j = 0 := by
  have e1 : (U.image fun i => (1 : Equiv.Perm (Fin n)) i) = U := by ext y; simp
  have e2 : ∑ y ∈ U.image (fun i => σ i), ind (P j) y = ∑ y ∈ U, ind (P j) (σ y) :=
    sum_image (fun a _ b _ hab => σ.injective hab)
  rw [e1, ← ZMod.natCast_eq_natCast_iff', card_inter_cast, card_inter_cast, e2]
  rw [vsum_apply]
  simp only [D, sum_add_distrib]
  exact zmod2_add_eq_zero.symm

lemma noZ_of_works [DecidableEq (Fin n)] (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y) {k : ℕ}
    (hkn : k < n) (P : Fin h → Finset (Fin n))
    (hw : ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card % 2 = 1 → U.card ≤ k →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      (∀ j, ((U.image fun i => π i) ∩ P j).card % 2 = ((U.image fun i => ρ i) ∩ P j).card % 2) →
      U.image (fun i => π i) = U.image (fun i => ρ i)) : NoZ σ k P := by
  intro U hodd hk hsum
  have hST := hw U 1 σ hodd hk (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
    (fun j => (par_iff σ P U j).mpr (by rw [hsum]; rfl))
  have hUeq : (U.image fun i => σ i) = U := by
    rw [← hST]; ext y; simp
  obtain ⟨x, hx⟩ : U.Nonempty := by rw [← card_pos]; omega
  have hcl : ∀ j, (σ ^ j) x ∈ U := by
    intro j; induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← hUeq]
      exact mem_image.mpr ⟨_, ih, rfl⟩
  have hU : U = univ := by
    ext y; simp only [mem_univ, iff_true]
    obtain ⟨j, rfl⟩ := htr x y; exact hcl j
  rw [hU, card_univ, Fintype.card_fin] at hk; omega

lemma works_of_noZ [DecidableEq (Fin n)] (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y) {k : ℕ}
    (P : Fin h → Finset (Fin n)) (hz : NoZ σ k P) :
    ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card % 2 = 1 → U.card ≤ k →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      (∀ j, ((U.image fun i => π i) ∩ P j).card % 2 = ((U.image fun i => ρ i) ∩ P j).card % 2) →
      U.image (fun i => π i) = U.image (fun i => ρ i) := by
  intro U π ρ hodd hk hπ hρ hpar
  have hbad : ¬ ∀ j, (∑ y ∈ U, D σ P y) j = 0 := fun hall => hz U hodd hk (funext hall)
  rcases good_cases σ htr π hπ with h1 | h1 <;> rcases good_cases σ htr ρ hρ with h2 | h2 <;>
    rw [h1, h2] at hpar ⊢
  · exact absurd (fun j => (par_iff σ P U j).mp (hpar j)) hbad
  · exact absurd (fun j => (par_iff σ P U j).mp (hpar j).symm) hbad

lemma h_pos {k : ℕ} (P : Fin h → Finset (Fin n)) (hz : NoZ σ k P) (hk : k % 2 = 1) (hn : 0 < n) :
    1 ≤ h := by
  by_contra h0
  have h0' : h = 0 := by omega
  subst h0'
  exact hz {⟨0, hn⟩} (by simp) (by rw [card_singleton]; omega) (Subsingleton.elim _ _)

lemma sum_univ_D (P : Fin h → Finset (Fin n)) : ∑ y, D σ P y = 0 := by
  funext j
  rw [vsum_apply]
  simp only [D, sum_add_distrib, Pi.zero_apply]
  rw [Equiv.sum_comp σ (ind (P j))]
  exact zmod2_add_self _

lemma h_odd {k : ℕ} (P : Fin h → Finset (Fin n)) (hz : NoZ σ k P) (hk : k % 2 = 1)
    (hn : n % 2 = 1) : k + 1 ≤ h := by
  classical
  have hex : ∃ m, ∃ W : Finset (Fin n), W.card = m ∧ W.card % 2 = 1 ∧ ∑ y ∈ W, D σ P y = 0 :=
    ⟨n, univ, by simp, by simpa using hn, sum_univ_D σ P⟩
  obtain ⟨W, hWc, hWodd, hWsum⟩ := Nat.find_spec hex
  have hmin : ∀ V : Finset (Fin n), V.card < W.card → V.card % 2 = 1 → ∑ y ∈ V, D σ P y ≠ 0 := by
    intro V hV hVo hVs
    exact Nat.find_min hex (hWc ▸ hV) ⟨V, rfl, hVo, hVs⟩
  have hWk : k < W.card := by
    by_contra hc; exact hz W hWodd (by omega) hWsum
  obtain ⟨x, hx⟩ : W.Nonempty := by rw [← card_pos]; omega
  have hW' : (W.erase x).card ≤ h := by
    by_contra hc
    have hlt : (univ : Finset (Fin h → ZMod 2)).card < ((W.erase x).powerset).card := by
      rw [card_powerset, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨A, hA, B, hB, hAB, hsum⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun A => ∑ y ∈ A, D σ P y) (fun _ _ => mem_univ _)
    rw [mem_powerset] at hA hB
    have e1 : ∑ y ∈ A \ B, D σ P y = ∑ y ∈ B \ A, D σ P y := by
      have hA' := sum_sdiff (f := fun y => D σ P y) (inter_subset_left : A ∩ B ⊆ A)
      have hB' := sum_sdiff (f := fun y => D σ P y) (inter_subset_right : A ∩ B ⊆ B)
      rw [sdiff_inter_self_left] at hA'
      rw [sdiff_inter_self_right] at hB'
      have : ∑ y ∈ A, D σ P y = ∑ y ∈ B, D σ P y := hsum
      rw [← hA', ← hB'] at this
      exact add_right_cancel this
    have hVsum : ∑ y ∈ (A \ B) ∪ (B \ A), D σ P y = 0 := by
      rw [sum_union disjoint_sdiff_sdiff, e1, vec_add_self]
    have hVne : ((A \ B) ∪ (B \ A)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hc
      rw [union_eq_empty, sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hc
      exact hAB (Subset.antisymm hc.1 hc.2)
    have hVsub : (A \ B) ∪ (B \ A) ⊆ W.erase x :=
      union_subset (sdiff_subset.trans hA) (sdiff_subset.trans hB)
    have hVW : (A \ B) ∪ (B \ A) ⊆ W := hVsub.trans (erase_subset _ _)
    have hxV : x ∉ (A \ B) ∪ (B \ A) := fun h => by simpa using hVsub h
    have hcomp : ∑ y ∈ W \ ((A \ B) ∪ (B \ A)), D σ P y = 0 := by
      have := sum_sdiff (f := fun y => D σ P y) hVW
      rw [hVsum, add_zero, hWsum] at this; exact this
    have hcard := card_sdiff_add_card_eq_card hVW
    have hVlt : ((A \ B) ∪ (B \ A)).card < W.card := card_lt_card ⟨hVW, fun h => hxV (h hx)⟩
    have hpos := hVne.card_pos
    rcases Nat.even_or_odd ((A \ B) ∪ (B \ A)).card with ⟨r, hr⟩ | ho
    · exact hmin _ (by omega) (by omega) hcomp
    · exact hmin _ hVlt (Nat.odd_iff.mp ho) hVsum
  have := card_erase_of_mem hx
  omega

lemma budget_ge (P : Fin h → Finset (Fin n)) :
    (univ.filter fun y => ∃ c, y ∈ P c).card ≤ ∑ c, (P c).card := by
  classical
  calc _ = (univ.biUnion P).card := by congr 1; ext y; simp
    _ ≤ _ := card_biUnion_le

lemma budget_even {k : ℕ} (P : Fin h → Finset (Fin n)) (hz : NoZ σ k P) (hk : k % 2 = 1) :
    n ≤ 2 * (univ.filter fun y => ∃ c, y ∈ P c).card := by
  classical
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun y => ∃ c, y ∈ P c)
  simp only [card_univ, Fintype.card_fin] at hsum
  have hmap : (univ.filter fun y => ¬∃ c, y ∈ P c).card ≤
      (univ.filter fun y => ∃ c, y ∈ P c).card := by
    apply card_le_card_of_injOn σ
    · intro y hy
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hy ⊢
      by_contra hc
      apply hz {y} (by simp) (by rw [card_singleton]; omega)
      funext j
      simp only [sum_singleton, D, Pi.zero_apply, ind]
      rw [ite_eq_right (fun h' => hy ⟨j, h'⟩), ite_eq_right (fun h' => hc ⟨j, h'⟩), add_zero]
    · intro a _ b _ hab; exact σ.injective hab
  omega

lemma path_lemma (k : ℕ) (hk : k % 2 = 1) {V : Type*} [Zero V] [DecidableEq V] :
    ∀ (L : ℕ) (b : ℕ → V), b 0 = 0 → b L = 0 → (∀ i < L, b i ≠ b (i+1)) →
    (∀ p q, p < q → q ≤ L → b p = 0 → b q = 0 → (q - p) % 2 = 1 → k < q - p) →
    2 * ((range L).filter (fun i => b i = 0)).card ≤ L ∧
    (L % 2 = 1 → 2 * ((range L).filter (fun i => b i = 0)).card + k ≤ L) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro b h0 hL hne hodd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp
  have hex : ∃ i, 0 < i ∧ b i = 0 := ⟨L, hLpos, hL⟩
  obtain ⟨hp0, hbp⟩ := Nat.find_spec hex
  have hpL : Nat.find hex ≤ L := Nat.find_min' hex ⟨hLpos, hL⟩
  have hmin : ∀ i, 0 < i → i < Nat.find hex → b i ≠ 0 :=
    fun i h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = p at hp0 hbp hpL hmin
  have hp2 : 2 ≤ p := by
    by_contra hc
    have h1 : p = 1 := by omega
    subst h1
    exact hne 0 hLpos (by rw [h0, hbp])
  obtain ⟨ih1, ih2⟩ := ih (L - p) (by omega) (fun i => b (p + i)) (by simpa using hbp)
    (by simp only [Nat.add_sub_cancel' hpL]; exact hL)
    (fun i hi => by have := hne (p + i) (by omega); simpa [add_assoc] using this)
    (fun p' q' h1 h2 h3 h4 h5 => by
      have := hodd (p + p') (p + q') (by omega) (by omega) h3 h4 (by omega)
      omega)
  have hcount : ((range L).filter (fun i => b i = 0)).card =
      1 + ((range (L - p)).filter (fun i => b (p + i) = 0)).card := by
    rw [card_filter, card_filter]
    conv_lhs => rw [show L = p + (L - p) by omega]
    rw [sum_range_add]
    congr 1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ', ite_eq_left h0, sum_eq_zero]
    intro i hi
    rw [ite_eq_right]
    exact hmin (i+1) (by omega) (by rw [mem_range] at hi; omega)
  rw [hcount]
  refine ⟨by omega, fun hLodd => ?_⟩
  rcases Nat.even_or_odd p with ⟨r, hr⟩ | hpo
  · have := ih2 (by omega); omega
  · have hpodd : p % 2 = 1 := Nat.odd_iff.mp hpo
    have := hodd 0 p hp0 hpL h0 hbp (by omega)
    omega

lemma tele {h : ℕ} (b : ℕ → Fin h → ZMod 2) (p q : ℕ) (hpq : p ≤ q) :
    ∑ i ∈ Ico p q, (b i + b (i+1)) = b p + b q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [vec_add_self]
  | succ q hpq ih =>
    rw [sum_Ico_succ_top hpq, ih, add_assoc, ← add_assoc (b q), vec_add_self, zero_add]

lemma budget_odd (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y) {k : ℕ}
    (P : Fin h → Finset (Fin n)) (hz : NoZ σ k P) (hk : k % 2 = 1) (hkn : k < n)
    (hn : n % 2 = 1) : n + k ≤ 2 * (univ.filter fun y => ∃ c, y ∈ P c).card := by
  classical
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun y => ∃ c, y ∈ P c)
  simp only [card_univ, Fintype.card_fin] at hsum
  rcases (univ.filter fun y => ¬∃ c, y ∈ P c).eq_empty_or_nonempty with hZ | ⟨v, hv⟩
  · rw [hZ, card_empty] at hsum; omega
  have hvZ : ¬∃ c, v ∈ P c := by simpa using hv
  obtain ⟨hn0, hinj, hsurj⟩ := orbit_facts σ htr v
  let b : ℕ → Fin h → ZMod 2 := fun j c => ind (P c) (orb σ v j)
  have hD : ∀ j, D σ P (orb σ v j) = b j + b (j+1) := by
    intro j; funext c; simp only [D, b, Pi.add_apply, orb_succ]
  have hb0 : ∀ j, b j = 0 ↔ ¬∃ c, orb σ v j ∈ P c := by
    intro j; constructor
    · rintro hb ⟨c, hc⟩
      have := congrFun hb c
      simp only [b, ind, ite_eq_left hc, Pi.zero_apply] at this
      exact absurd this (by decide)
    · intro hn'; funext c; simp only [b, ind, Pi.zero_apply]
      rw [ite_eq_right]; intro hc; exact hn' ⟨c, hc⟩
  have hint : ∀ p q, p ≤ q → q ≤ n →
      ∑ y ∈ (Ico p q).image (orb σ v), D σ P y = b p + b q ∧
        ((Ico p q).image (orb σ v)).card = q - p := by
    intro p q hpq hqn
    have hio : Set.InjOn (orb σ v) (Ico p q) := by
      intro a ha b' hb' hab
      simp only [coe_Ico, Set.mem_Ico] at ha hb'
      exact hinj a b' (by omega) (by omega) hab
    refine ⟨?_, by rw [card_image_of_injOn hio, Nat.card_Ico]⟩
    rw [sum_image hio]
    simp_rw [hD]
    exact tele b p q hpq
  obtain ⟨_, h2⟩ := path_lemma k hk n b ((hb0 0).mpr (by simpa [orb] using hvZ))
    ((hb0 n).mpr (by rw [hn0]; exact hvZ))
    (fun i _ heq => by
      apply hz {orb σ v i} (by simp) (by rw [card_singleton]; omega)
      rw [sum_singleton, hD, heq, vec_add_self])
    (fun p q hpq hqn hp hq hpo => by
      by_contra hc
      obtain ⟨hs, hc'⟩ := hint p q hpq.le hqn
      exact hz ((Ico p q).image (orb σ v)) (by rw [hc']; exact hpo) (by rw [hc']; omega)
        (by rw [hs, hp, hq, add_zero]))
  have hZc : ((range n).filter (fun i => b i = 0)).card =
      (univ.filter fun y => ¬∃ c, y ∈ P c).card := by
    apply card_bij (fun i _ => orb σ v i)
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      simp only [mem_filter, mem_univ, true_and]; exact (hb0 i).mp hi.2
    · intro i hi j hj hij
      simp only [mem_filter, mem_range] at hi hj
      exact hinj i j hi.1 hj.1 hij
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := hsurj y
      refine ⟨j, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [mem_filter, mem_range]; exact ⟨hj, (hb0 j).mpr hy⟩
  have := h2 hn
  omega

end Works

section Cons
variable {n h : ℕ} (σ : Equiv.Perm (Fin n)) (htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y)
  (x0 : Fin n)

def pos (y : Fin n) : ℕ := Nat.find ((orbit_facts σ htr x0).2.2 y)

lemma pos_spec (y : Fin n) : pos σ htr x0 y < n ∧ orb σ x0 (pos σ htr x0 y) = y :=
  Nat.find_spec ((orbit_facts σ htr x0).2.2 y)

lemma pos_orb {j : ℕ} (hj : j < n) : pos σ htr x0 (orb σ x0 j) = j :=
  (orbit_facts σ htr x0).2.1 _ _ (pos_spec σ htr x0 _).1 hj (pos_spec σ htr x0 _).2

lemma pos_inj {a b : Fin n} (hab : pos σ htr x0 a = pos σ htr x0 b) : a = b := by
  rw [← (pos_spec σ htr x0 a).2, ← (pos_spec σ htr x0 b).2, hab]

lemma pos_sigma (y : Fin n) : pos σ htr x0 (σ y) = pos σ htr x0 y + 1 ∨
    (pos σ htr x0 y + 1 = n ∧ pos σ htr x0 (σ y) = 0) := by
  have hy := pos_spec σ htr x0 y
  have e : σ y = orb σ x0 (pos σ htr x0 y + 1) := by rw [orb_succ, hy.2]
  rcases Nat.lt_or_ge (pos σ htr x0 y + 1) n with hlt | hge
  · left; rw [e, pos_orb σ htr x0 hlt]
  · right
    have hn : pos σ htr x0 y + 1 = n := by omega
    refine ⟨hn, ?_⟩
    rw [e, hn, (orbit_facts σ htr x0).1]
    have := pos_orb σ htr x0 (j := 0) (Fin.pos y)
    simpa [orb] using this

def cols (Q : Fin h → ℕ → Prop) [∀ c j, Decidable (Q c j)] : Fin h → Finset (Fin n) :=
  fun c => univ.filter (fun y => Q c (pos σ htr x0 y))

lemma ind_cols (Q : Fin h → ℕ → Prop) [∀ c j, Decidable (Q c j)] (c : Fin h) (z : Fin n) :
    ind (cols σ htr x0 Q c) z = if Q c (pos σ htr x0 z) then 1 else 0 := by
  unfold ind cols; by_cases hq : Q c (pos σ htr x0 z) <;> simp [hq]

def δ (Q : Fin h → ℕ → Prop) [∀ c j, Decidable (Q c j)] (j : ℕ) : Fin h → ZMod 2 :=
  fun c => (if Q c j then 1 else 0) + (if Q c (j+1) then 1 else 0)

lemma sum_cols (Q : Fin h → ℕ → Prop) [∀ c j, Decidable (Q c j)] (hQ : ∀ c, (Q c n ↔ Q c 0))
    (U : Finset (Fin n)) :
    ∑ y ∈ U, D σ (cols σ htr x0 Q) y = ∑ j ∈ U.image (pos σ htr x0), δ Q j := by
  rw [sum_image (fun a _ b _ hab => pos_inj σ htr x0 hab)]
  refine sum_congr rfl fun y _ => ?_
  funext c
  simp only [D, δ, ind_cols]
  rcases pos_sigma σ htr x0 y with h1 | ⟨h1, h2⟩
  · rw [h1]
  · rw [h2, h1]
    by_cases hq : Q c 0 <;> simp [hq, hQ c]

lemma image_pos_lt (U : Finset (Fin n)) : ∀ j ∈ U.image (pos σ htr x0), j < n := by
  intro j hj; rw [mem_image] at hj; obtain ⟨y, _, rfl⟩ := hj; exact (pos_spec σ htr x0 y).1

lemma card_image_pos (U : Finset (Fin n)) : (U.image (pos σ htr x0)).card = U.card :=
  card_image_of_injective _ (fun _ _ hab => pos_inj σ htr x0 hab)

lemma odd_cast_ne {m : ℕ} (hm : m % 2 = 1) : ((m : ℕ) : ZMod 2) ≠ 0 := by
  intro h0
  have := (ZMod.natCast_eq_natCast_iff' m 0 2).mp (by rw [Nat.cast_zero]; exact h0)
  omega

abbrev Qodd (k : ℕ) (c : Fin h) (j : ℕ) : Prop :=
  (c.val = 0 ∧ (j = 1 ∨ (k + 3 ≤ j ∧ (j - k) % 2 = 1))) ∨ (1 ≤ c.val ∧ c.val ≤ k ∧ j = c.val + 1)

abbrev Qeven (c : Fin h) (j : ℕ) : Prop := c.val = 0 ∧ j % 2 = 1

include htr in
lemma construct_even {k : ℕ} (hn : n % 2 = 0) (hn0 : 0 < n) (hh : 1 ≤ h) :
    ∃ P : Fin h → Finset (Fin n), NoZ σ k P ∧ ∑ c, (P c).card ≤ n / 2 ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
  classical
  let x0 : Fin n := ⟨0, hn0⟩
  have hQ : ∀ c : Fin h, (Qeven c n ↔ Qeven c 0) := by
    intro c; unfold Qeven; constructor <;> intro hq <;> omega
  have hdisj : ∀ i j : Fin h, i ≠ j → Disjoint (cols σ htr x0 Qeven i) (cols σ htr x0 Qeven j) := by
    intro i j hij
    simp only [cols]
    rw [disjoint_filter]
    intro y _ hi hj'
    apply hij; apply Fin.ext
    simp only [Qeven] at hi hj'; omega
  refine ⟨cols σ htr x0 Qeven, ?_, ?_, hdisj⟩
  · intro U hodd _ hsum
    rw [sum_cols σ htr x0 _ hQ] at hsum
    obtain ⟨c0, hc0v⟩ : ∃ c0 : Fin h, c0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have hc0 := congrFun hsum c0
    rw [vsum_apply, Pi.zero_apply] at hc0
    have : ∀ j ∈ U.image (pos σ htr x0), δ Qeven j c0 = 1 := by
      intro j _
      simp only [δ, Qeven]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, card_image_pos] at hc0
    exact odd_cast_ne hodd hc0
  · rw [← card_biUnion (by intro i _ j _ hij; exact hdisj i j hij)]
    calc _ ≤ (((range (n / 2)).image (fun t => 2 * t + 1)).image (orb σ x0)).card := by
          apply card_le_card
          intro y hy
          rw [mem_biUnion] at hy
          obtain ⟨c, _, hc⟩ := hy
          simp only [cols, mem_filter, mem_univ, true_and] at hc
          unfold Qeven at hc
          have hp := pos_spec σ htr x0 y
          have hpl := hp.1
          obtain ⟨_, hodd'⟩ := hc
          rw [mem_image]
          refine ⟨pos σ htr x0 y, ?_, hp.2⟩
          rw [mem_image]
          exact ⟨pos σ htr x0 y / 2, by rw [mem_range]; omega, by omega⟩
      _ ≤ ((range (n / 2)).image (fun t => 2 * t + 1)).card := card_image_le
      _ ≤ (range (n / 2)).card := card_image_le
      _ = n / 2 := card_range _

include htr in
lemma construct_odd {k : ℕ} (hk : k % 2 = 1) (hkn : k < n) (hn : n % 2 = 1) (hh : k + 1 ≤ h) :
    ∃ P : Fin h → Finset (Fin n), NoZ σ k P ∧ ∑ c, (P c).card ≤ (n + k) / 2 ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
  classical
  have hn0 : 0 < n := by omega
  let x0 : Fin n := ⟨0, hn0⟩
  have hQ : ∀ c : Fin h, (Qodd k c n ↔ Qodd k c 0) := by
    intro c; unfold Qodd; constructor <;> intro hq <;> omega
  have hdisj : ∀ i j : Fin h, i ≠ j →
      Disjoint (cols σ htr x0 (Qodd k) i) (cols σ htr x0 (Qodd k) j) := by
    intro i j hij
    simp only [cols]
    rw [disjoint_filter]
    intro y _ hi hj'
    apply hij; apply Fin.ext
    simp only [Qodd] at hi hj'; omega
  refine ⟨cols σ htr x0 (Qodd k), ?_, ?_, hdisj⟩
  · intro U hodd hUk hsum
    rw [sum_cols σ htr x0 _ hQ] at hsum
    have hlt := image_pos_lt σ htr x0 U
    have hcard := card_image_pos σ htr x0 U
    generalize U.image (pos σ htr x0) = U' at hsum hlt hcard

    have hcoord : ∀ m, 1 ≤ m → m ≤ k → (m ∈ U' ↔ m + 1 ∈ U') := by
      intro m hm1 hmk
      obtain ⟨cm, hcmv⟩ : ∃ cm : Fin h, cm.val = m := ⟨⟨m, by omega⟩, rfl⟩
      have hc := congrFun hsum cm
      rw [vsum_apply, Pi.zero_apply] at hc
      have : ∀ j ∈ U', δ (Qodd k) j cm =
          (if j = m + 1 then 1 else 0) + (if j = m then 1 else 0) := by
        intro j _
        simp only [δ, Qodd]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at hc
      by_cases h1 : m ∈ U' <;> by_cases h2 : m + 1 ∈ U' <;>
        simp only [h1, h2, ite_true, ite_false, iff_true, iff_false, not_true_eq_false] at hc ⊢ <;>
        revert hc <;> decide
    have hchain : ∀ i, 1 ≤ i → i ≤ k + 1 → (1 ∈ U' ↔ i ∈ U') := by
      intro i hi1 hik
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rfl
        · exact (ih hi (by omega)).trans (hcoord i hi (by omega))
    by_cases h1 : 1 ∈ U'
    · have hsub : Icc 1 (k+1) ⊆ U' := fun i hi => by
        rw [mem_Icc] at hi; exact (hchain i hi.1 hi.2).mp h1
      have := card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    · have hall : ∀ j ∈ U', j = 0 ∨ k + 2 ≤ j := by
        intro j hj
        by_contra hc
        exact h1 ((hchain j (by omega) (by omega)).mpr hj)
      obtain ⟨c0, hc0v⟩ : ∃ c0 : Fin h, c0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
      have hc0 := congrFun hsum c0
      rw [vsum_apply, Pi.zero_apply] at hc0
      have : ∀ j ∈ U', δ (Qodd k) j c0 = 1 := by
        intro j hj
        have hjn := hlt j hj
        have hj' := hall j hj
        simp only [δ, Qodd]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, hcard] at hc0
      exact odd_cast_ne hodd hc0
  · rw [← card_biUnion (by intro i _ j _ hij; exact hdisj i j hij)]
    calc _ ≤ ((Icc 1 (k+1) ∪ (range ((n - k - 2) / 2)).image (fun t => k + 3 + 2 * t)).image
              (orb σ x0)).card := by
          apply card_le_card
          intro y hy
          rw [mem_biUnion] at hy
          obtain ⟨c, _, hc⟩ := hy
          simp only [cols, mem_filter, mem_univ, true_and] at hc
          unfold Qodd at hc
          have hp := pos_spec σ htr x0 y
          have hpl := hp.1
          rw [mem_image]
          refine ⟨pos σ htr x0 y, ?_, hp.2⟩
          rw [mem_union, mem_Icc, mem_image]
          rcases hc with ⟨_, h1 | ⟨h2, h3⟩⟩ | ⟨h1, h2, h3⟩
          · left; omega
          · right; exact ⟨(pos σ htr x0 y - k - 3) / 2, by rw [mem_range]; omega, by omega⟩
          · left; omega
      _ ≤ (Icc 1 (k+1) ∪ (range ((n - k - 2) / 2)).image (fun t => k + 3 + 2 * t)).card :=
          card_image_le
      _ ≤ (Icc 1 (k+1)).card + ((range ((n - k - 2) / 2)).image (fun t => k + 3 + 2 * t)).card :=
          card_union_le _ _
      _ ≤ (k + 1) + (n - k - 2) / 2 := by
          apply add_le_add
          · simp
          · exact card_image_le.trans (by simp)
      _ ≤ (n + k) / 2 := by omega

end Cons

end PEqualNP.Outside.L_lib_1769

theorem PEqualNP.Outside.L_lib_1769 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n k h budget : Nat) (σ : Equiv.Perm (Fin n)), k % 2 = 1 → k < n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → Col) =>
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), U.card % 2 = 1 → U.card ≤ k →
      good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let w := if n % 2 = 0 then 1 else k + 1
  let c := if n % 2 = 0 then n / 2 else (n + k) / 2
  let within := fun (P : Fin h → Col) => works P ∧ (∑ j, (P j).card) ≤ budget
  ((∃ P, within P) ↔ w ≤ h ∧ c ≤ budget) ∧
  ((∃ P, within P ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)) ↔ w ≤ h ∧ c ≤ budget)) := by
  intro n k h budget σ hk hkn htr0

  let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have htr : ∀ x y : Fin n, ∃ j, (σ ^ j) x = y := fun x y => by
    obtain ⟨j, hj⟩ := htr0 x y
    exact ⟨j, by rw [← Equiv.Perm.iterate_eq_pow]; exact hj⟩
  dsimp only
  have hn0 : 0 < n := by omega
  by_cases hn : n % 2 = 0
  · simp only [ite_eq_left hn]
    have lb : ∀ P : Fin h → Finset (Fin n), PEqualNP.Outside.L_lib_1769.NoZ σ k P →
        1 ≤ h ∧ n / 2 ≤ ∑ j, (P j).card := fun P hz =>
      ⟨PEqualNP.Outside.L_lib_1769.h_pos σ P hz hk hn0, by
        have := PEqualNP.Outside.L_lib_1769.budget_even σ P hz hk
        have := PEqualNP.Outside.L_lib_1769.budget_ge P
        omega⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨P, hw, hb⟩
      obtain ⟨h1, h2⟩ := lb P (PEqualNP.Outside.L_lib_1769.noZ_of_works σ htr hkn P hw)
      exact ⟨h1, h2.trans hb⟩
    · rintro ⟨hh, hc⟩
      obtain ⟨P, hz, hs, -⟩ :=
        PEqualNP.Outside.L_lib_1769.construct_even σ htr (k := k) hn hn0 hh
      exact ⟨P, PEqualNP.Outside.L_lib_1769.works_of_noZ σ htr P hz, hs.trans hc⟩
    · rintro ⟨P, ⟨hw, hb⟩, -⟩
      obtain ⟨h1, h2⟩ := lb P (PEqualNP.Outside.L_lib_1769.noZ_of_works σ htr hkn P hw)
      exact ⟨h1, h2.trans hb⟩
    · rintro ⟨hh, hc⟩
      obtain ⟨P, hz, hs, hd⟩ :=
        PEqualNP.Outside.L_lib_1769.construct_even σ htr (k := k) hn hn0 hh
      exact ⟨P, ⟨PEqualNP.Outside.L_lib_1769.works_of_noZ σ htr P hz, hs.trans hc⟩, hd⟩
  · have hn1 : n % 2 = 1 := by omega
    simp only [ite_eq_right hn]
    have lb : ∀ P : Fin h → Finset (Fin n), PEqualNP.Outside.L_lib_1769.NoZ σ k P →
        k + 1 ≤ h ∧ (n + k) / 2 ≤ ∑ j, (P j).card := fun P hz =>
      ⟨PEqualNP.Outside.L_lib_1769.h_odd σ P hz hk hn1, by
        have := PEqualNP.Outside.L_lib_1769.budget_odd σ htr P hz hk hkn hn1
        have := PEqualNP.Outside.L_lib_1769.budget_ge P
        omega⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨P, hw, hb⟩
      obtain ⟨h1, h2⟩ := lb P (PEqualNP.Outside.L_lib_1769.noZ_of_works σ htr hkn P hw)
      exact ⟨h1, h2.trans hb⟩
    · rintro ⟨hh, hc⟩
      obtain ⟨P, hz, hs, -⟩ :=
        PEqualNP.Outside.L_lib_1769.construct_odd σ htr hk hkn hn1 hh
      exact ⟨P, PEqualNP.Outside.L_lib_1769.works_of_noZ σ htr P hz, hs.trans hc⟩
    · rintro ⟨P, ⟨hw, hb⟩, -⟩
      obtain ⟨h1, h2⟩ := lb P (PEqualNP.Outside.L_lib_1769.noZ_of_works σ htr hkn P hw)
      exact ⟨h1, h2.trans hb⟩
    · rintro ⟨hh, hc⟩
      obtain ⟨P, hz, hs, hd⟩ :=
        PEqualNP.Outside.L_lib_1769.construct_odd σ htr hk hkn hn1 hh
      exact ⟨P, ⟨PEqualNP.Outside.L_lib_1769.works_of_noZ σ htr P hz, hs.trans hc⟩, hd⟩
