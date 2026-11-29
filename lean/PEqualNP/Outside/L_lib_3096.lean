import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic

namespace PEqualNP.Outside.L_lib_3096

def bitFn {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) (π : Equiv.Perm (Fin k)) : Bool :=
  decide ((z.1.image π ∩ z.2).card % 2 = 1)

def normFn {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) (π : Equiv.Perm (Fin k)) : Bool :=
  xor (bitFn z π) (bitFn z 1)

def isTriv {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) : Prop :=
  z.1 = ∅ ∨ z.1 = Finset.univ ∨ z.2 = ∅ ∨ z.2 = Finset.univ

def isSame {k : ℕ} (x y : Finset (Fin k)) : Prop :=
  y = x ∨ y = xᶜ

lemma card_image_inter_eq_filter {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    (X.image π ∩ Y).card = (X.filter (fun x => π x ∈ Y)).card := by
  symm
  apply Finset.card_bij (fun x _ => π x)
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩
  · intro x1 _ x2 _ h; exact π.injective h
  · intro y hy
    rw [Finset.mem_inter] at hy
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy.1
    exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hy.2⟩, rfl⟩

lemma swap_parity_iff {k : ℕ} (z : Finset (Fin k) × Finset (Fin k))
    (π : Equiv.Perm (Fin k)) {a b : Fin k} (hab : a ≠ b) :
    bitFn z (π * Equiv.swap a b) ≠ bitFn z π ↔
      ((a ∈ z.1) ≠ (b ∈ z.1)) ∧ ((π a ∈ z.2) ≠ (π b ∈ z.2)) := by
  let S1 := z.1.filter (fun x => π x ∈ z.2)
  let S2 := z.1.filter (fun x => (π * Equiv.swap a b) x ∈ z.2)
  have h1 : (z.1.image π ∩ z.2).card = S1.card := card_image_inter_eq_filter z.1 z.2 π
  have h2 : (z.1.image (π * Equiv.swap a b) ∩ z.2).card = S2.card :=
    card_image_inter_eq_filter z.1 z.2 (π * Equiv.swap a b)
  let Rest1 := S1.filter (fun x => x ≠ a ∧ x ≠ b)
  let Rest2 := S2.filter (fun x => x ≠ a ∧ x ≠ b)
  have hRest_eq : Rest1 = Rest2 := by
    ext x
    dsimp only [Rest1, Rest2, S1, S2]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxa, hxb⟩
      refine ⟨⟨hx1, ?_⟩, hxa, hxb⟩
      change π (Equiv.swap a b x) ∈ z.2
      rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · rintro ⟨⟨hx1, hx2⟩, hxa, hxb⟩
      refine ⟨⟨hx1, ?_⟩, hxa, hxb⟩
      change π (Equiv.swap a b x) ∈ z.2 at hx2
      rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hx2
  have hsplit : ∀ S : Finset (Fin k),
      S.card = (S.filter (fun x => x ≠ a ∧ x ≠ b)).card +
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
    intro S
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≠ a ∧ x ≠ b)
    have hrem : (S.filter (fun x => ¬(x ≠ a ∧ x ≠ b))).card =
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
      have heq : S.filter (fun x => ¬(x ≠ a ∧ x ≠ b)) =
          (if a ∈ S then {a} else ∅) ∪ (if b ∈ S then {b} else ∅) := by
        ext x
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
          by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
      rw [heq]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab]
    omega
  have hs1 := hsplit S1
  have hs2 := hsplit S2
  have ha1 : a ∈ S1 ↔ a ∈ z.1 ∧ π a ∈ z.2 := by simp [S1]
  have hb1 : b ∈ S1 ↔ b ∈ z.1 ∧ π b ∈ z.2 := by simp [S1]
  have ha2 : a ∈ S2 ↔ a ∈ z.1 ∧ π b ∈ z.2 := by
    dsimp only [S2]; rw [Finset.mem_filter]; simp [Equiv.Perm.coe_mul, Equiv.swap_apply_left]
  have hb2 : b ∈ S2 ↔ b ∈ z.1 ∧ π a ∈ z.2 := by
    dsimp only [S2]; rw [Finset.mem_filter]; simp [Equiv.Perm.coe_mul, Equiv.swap_apply_right]
  have hdiff : bitFn z (π * Equiv.swap a b) ≠ bitFn z π ↔ S2.card % 2 ≠ S1.card % 2 := by
    simp only [bitFn, h1, h2, ne_eq, decide_eq_decide]
    omega
  rw [hdiff, hs1, hs2]
  change (Rest2.card + (if a ∈ S2 then 1 else 0) + (if b ∈ S2 then 1 else 0)) % 2 ≠
      (Rest1.card + (if a ∈ S1 then 1 else 0) + (if b ∈ S1 then 1 else 0)) % 2 ↔ _
  rw [hRest_eq]
  simp only [ha1, hb1, ha2, hb2]
  by_cases hax : a ∈ z.1 <;> by_cases hbx : b ∈ z.1 <;>
    by_cases hay : π a ∈ z.2 <;> by_cases hby : π b ∈ z.2 <;>
    simp [hax, hbx, hay, hby] <;> omega

lemma exists_perm_map_two {k : ℕ} {a b u v : Fin k} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ π : Equiv.Perm (Fin k), π a = u ∧ π b = v := by
  let s1 := Equiv.swap a u
  let b' := s1 b
  have hb'u : b' ≠ u := by
    intro h
    have : s1 b = s1 a := by simp [s1, b', h]
    exact hab (s1.injective this).symm
  let s2 := Equiv.swap b' v
  refine ⟨s2 * s1, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, s1, Equiv.swap_apply_left, s2]
    exact Equiv.swap_apply_of_ne_of_ne hb'u.symm huv
  · simp [s2, b']

lemma bit_compl_left {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    bitFn (Xᶜ, Y) π = xor (bitFn (X, Y) π) (decide (Y.card % 2 = 1)) := by
  have hdisj : Disjoint (Xᶜ.image π ∩ Y) (X.image π ∩ Y) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h1).1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h2).1
    have := π.injective heq
    subst this
    exact (Finset.mem_compl.mp hx1) hx2
  have hunion : (Xᶜ.image π ∩ Y) ∪ (X.image π ∩ Y) = Y := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · intro hy
      by_cases hx : π.symm y ∈ X
      · exact Or.inr ⟨⟨π.symm y, hx, π.apply_symm_apply y⟩, hy⟩
      · exact Or.inl ⟨⟨π.symm y, hx, π.apply_symm_apply y⟩, hy⟩
  have hsum : (Xᶜ.image π ∩ Y).card + (X.image π ∩ Y).card = Y.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp only [bitFn]
  by_cases h1 : (X.image π ∩ Y).card % 2 = 1 <;> by_cases h2 : Y.card % 2 = 1
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Xᶜ.image π ∩ Y).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]

lemma bit_compl_right {k : ℕ} (X Y : Finset (Fin k)) (π : Equiv.Perm (Fin k)) :
    bitFn (X, Yᶜ) π = xor (bitFn (X, Y) π) (decide (X.card % 2 = 1)) := by
  have hdisj : Disjoint (X.image π ∩ Yᶜ) (X.image π ∩ Y) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
  have hunion : (X.image π ∩ Yᶜ) ∪ (X.image π ∩ Y) = X.image π := by
    ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hsum : (X.image π ∩ Yᶜ).card + (X.image π ∩ Y).card = X.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_image_of_injective _ π.injective]
  simp only [bitFn]
  by_cases h1 : (X.image π ∩ Y).card % 2 = 1 <;> by_cases h2 : X.card % 2 = 1
  · have h3 : (X.image π ∩ Yᶜ).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (X.image π ∩ Yᶜ).card % 2 ≠ 1 := by omega
    simp [h1, h2, h3]

lemma compl_eq_empty_imp {k : ℕ} {A : Finset (Fin k)} (h : Aᶜ = ∅) : A = Finset.univ := by
  ext x; simp only [Finset.mem_univ, iff_true]
  by_contra hnx
  have : x ∈ Aᶜ := Finset.mem_compl.mpr hnx
  rw [h] at this; exact Finset.notMem_empty x this

lemma compl_eq_univ_imp {k : ℕ} {A : Finset (Fin k)} (h : Aᶜ = Finset.univ) : A = ∅ := by
  ext x; simp only [Finset.notMem_empty, iff_false]
  intro hx
  have : x ∈ Aᶜ := by rw [h]; exact Finset.mem_univ x
  exact (Finset.mem_compl.mp this) hx

lemma xor_ne_iff (a b c d e f : Bool) (h1 : xor a c = xor d f) (h2 : xor b c = xor e f) :
    (a ≠ b ↔ d ≠ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

lemma norm_compl_left {k : ℕ} (X Y : Finset (Fin k)) :
    normFn (Xᶜ, Y) = normFn (X, Y) := by
  funext π
  simp only [normFn, bit_compl_left]
  cases bitFn (X, Y) π <;> cases bitFn (X, Y) 1 <;> cases decide (Y.card % 2 = 1) <;> rfl

lemma norm_compl_right {k : ℕ} (X Y : Finset (Fin k)) :
    normFn (X, Yᶜ) = normFn (X, Y) := by
  funext π
  simp only [normFn, bit_compl_right]
  cases bitFn (X, Y) π <;> cases bitFn (X, Y) 1 <;> cases decide (X.card % 2 = 1) <;> rfl

lemma norm_eq_false_iff {k : ℕ} (z : Finset (Fin k) × Finset (Fin k)) :
    (normFn z = fun _ => false) ↔ isTriv z := by
  constructor
  · intro h
    by_contra hnt
    simp only [isTriv, not_or] at hnt
    obtain ⟨h1e, h1u, h2e, h2u⟩ := hnt
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
    have h1c : z.1ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hc; exact h1u (compl_eq_empty_imp hc)
    obtain ⟨b, hb⟩ := h1c
    have hbn : b ∉ z.1 := Finset.mem_compl.mp hb
    have hab : a ≠ b := fun heq => hbn (heq ▸ ha)
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
    have h2c : z.2ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hc; exact h2u (compl_eq_empty_imp hc)
    obtain ⟨v, hv⟩ := h2c
    have hvn : v ∉ z.2 := Finset.mem_compl.mp hv
    have huv : u ≠ v := fun heq => hvn (heq ▸ hu)
    obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab huv
    have hne : bitFn z (π * Equiv.swap a b) ≠ bitFn z π := by
      rw [swap_parity_iff z π hab, hpa, hpb]
      simp [ha, hbn, hu, hvn]
    have h1 := congrFun h (π * Equiv.swap a b)
    have h2 := congrFun h π
    dsimp [normFn] at h1 h2
    apply hne
    cases hb1 : bitFn z (π * Equiv.swap a b) <;> cases hb2 : bitFn z π <;> cases hb3 : bitFn z 1 <;>
      simp_all
  · intro ht
    funext π
    dsimp [normFn]
    have hconst : bitFn z π = bitFn z 1 := by
      rcases ht with h1 | h1 | h2 | h2
      · simp [bitFn, h1]
      · simp only [bitFn, h1]
        have himg : ∀ σ : Equiv.Perm (Fin k), (Finset.univ : Finset (Fin k)).image σ = Finset.univ := by
          intro σ; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨σ.symm y, σ.apply_symm_apply y⟩
        rw [himg π, himg 1]
      · simp [bitFn, h2]
      · simp only [bitFn, h2, Finset.inter_univ, Finset.card_image_of_injective _ π.injective,
          Finset.card_image_of_injective _ (1 : Equiv.Perm (Fin k)).injective]
    rw [hconst]; cases bitFn z 1 <;> rfl

lemma norm_eq_iff {k : ℕ} (z w : Finset (Fin k) × Finset (Fin k)) :
    normFn z = normFn w ↔ (isTriv z ∧ isTriv w) ∨ (isSame z.1 w.1 ∧ isSame z.2 w.2) := by
  constructor
  · intro heq
    by_cases htz : isTriv z
    · left
      refine ⟨htz, ?_⟩
      rw [← norm_eq_false_iff, ← heq, norm_eq_false_iff]
      exact htz
    · have htw : ¬ isTriv w := by
        intro h; apply htz; rw [← norm_eq_false_iff, heq, norm_eq_false_iff]; exact h
      right
      simp only [isTriv, not_or] at htz
      obtain ⟨h1e, h1u, h2e, h2u⟩ := htz
      obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
      obtain ⟨b0, hb0c⟩ := Finset.nonempty_iff_ne_empty.mpr (show z.1ᶜ ≠ ∅ from fun hc => h1u (compl_eq_empty_imp hc))
      have hb0 : b0 ∉ z.1 := Finset.mem_compl.mp hb0c
      have hab0 : a0 ≠ b0 := fun h => hb0 (h ▸ ha0)
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
      obtain ⟨v0, hv0c⟩ := Finset.nonempty_iff_ne_empty.mpr (show z.2ᶜ ≠ ∅ from fun hc => h2u (compl_eq_empty_imp hc))
      have hv0 : v0 ∉ z.2 := Finset.mem_compl.mp hv0c
      have huv0 : u0 ≠ v0 := fun h => hv0 (h ▸ hu0)
      have hswap_eq : ∀ (π : Equiv.Perm (Fin k)) {a b : Fin k}, a ≠ b →
          (((a ∈ z.1) ≠ (b ∈ z.1)) ∧ ((π a ∈ z.2) ≠ (π b ∈ z.2)) ↔
           ((a ∈ w.1) ≠ (b ∈ w.1)) ∧ ((π a ∈ w.2) ≠ (π b ∈ w.2))) := by
        intro π a b hab
        rw [← swap_parity_iff z π hab, ← swap_parity_iff w π hab]
        exact xor_ne_iff _ _ _ _ _ _ (congrFun heq (π * Equiv.swap a b)) (congrFun heq π)
      obtain ⟨π0, hpa0, hpb0⟩ := exists_perm_map_two hab0 huv0
      have hw0 := (hswap_eq π0 hab0).mp (by rw [hpa0, hpb0]; simp [ha0, hb0, hu0, hv0])
      rw [hpa0, hpb0] at hw0
      have h1_diff : ∀ a b : Fin k, a ≠ b → ((a ∈ z.1) ≠ (b ∈ z.1) ↔ (a ∈ w.1) ≠ (b ∈ w.1)) := by
        intro a b hab
        obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab huv0
        have hs := hswap_eq π hab
        rw [hpa, hpb] at hs
        have hzy : (u0 ∈ z.2) ≠ (v0 ∈ z.2) := by simp [hu0, hv0]
        have hwy : (u0 ∈ w.2) ≠ (v0 ∈ w.2) := hw0.2
        exact ⟨fun h => (hs.mp ⟨h, hzy⟩).1, fun h => (hs.mpr ⟨h, hwy⟩).1⟩
      have h2_diff : ∀ u v : Fin k, u ≠ v → ((u ∈ z.2) ≠ (v ∈ z.2) ↔ (u ∈ w.2) ≠ (v ∈ w.2)) := by
        intro u v huv
        obtain ⟨π, hpa, hpb⟩ := exists_perm_map_two hab0 huv
        have hs := hswap_eq π hab0
        rw [hpa, hpb] at hs
        have hzx : (a0 ∈ z.1) ≠ (b0 ∈ z.1) := by simp [ha0, hb0]
        have hwx : (a0 ∈ w.1) ≠ (b0 ∈ w.1) := hw0.1
        exact ⟨fun h => (hs.mp ⟨hzx, h⟩).2, fun h => (hs.mpr ⟨hwx, h⟩).2⟩
      constructor
      · by_cases hsame0 : a0 ∈ w.1
        · left; ext x
          by_cases hxa : x = a0
          · subst hxa; simp [ha0, hsame0]
          · have hd := h1_diff x a0 hxa
            by_cases hxz : x ∈ z.1 <;> by_cases hxw : x ∈ w.1 <;> simp_all
        · right; ext x
          rw [Finset.mem_compl]
          by_cases hxa : x = a0
          · subst hxa; simp [ha0, hsame0]
          · have hd := h1_diff x a0 hxa
            by_cases hxz : x ∈ z.1 <;> by_cases hxw : x ∈ w.1 <;> simp_all
      · by_cases hsame0 : u0 ∈ w.2
        · left; ext y
          by_cases hyu : y = u0
          · subst hyu; simp [hu0, hsame0]
          · have hd := h2_diff y u0 hyu
            by_cases hyz : y ∈ z.2 <;> by_cases hyw : y ∈ w.2 <;> simp_all
        · right; ext y
          rw [Finset.mem_compl]
          by_cases hyu : y = u0
          · subst hyu; simp [hu0, hsame0]
          · have hd := h2_diff y u0 hyu
            by_cases hyz : y ∈ z.2 <;> by_cases hyw : y ∈ w.2 <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [(norm_eq_false_iff z).mpr h1, (norm_eq_false_iff w).mpr h2]
    · rcases z with ⟨X1, Y1⟩; rcases w with ⟨X2, Y2⟩
      dsimp [isSame] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact (norm_compl_right _ _).symm
      · exact (norm_compl_left _ _).symm
      · rw [norm_compl_right, norm_compl_left]

lemma card_good_subsets (k : ℕ) (hk : 2 ≤ k) :
    (Finset.univ.filter (fun A : Finset (Fin k) => (⟨0, by omega⟩ : Fin k) ∈ A ∧ A ≠ Finset.univ)).card =
      2 ^ (k - 1) - 1 := by
  let z0 : Fin k := ⟨0, by omega⟩
  let S_with : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => z0 ∈ A)
  have hS_with : S_with.card = 2 ^ (k - 1) := by
    let Rest : Finset (Fin k) := Finset.univ.erase z0
    have hRest : Rest.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : S_with.card = Rest.powerset.card := by
      apply Finset.card_bij (fun A _ => A.erase z0)
      · intro A _
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro A1 hA1 A2 hA2 heq
        have h1 : z0 ∈ A1 := (Finset.mem_filter.mp hA1).2
        have h2 : z0 ∈ A2 := (Finset.mem_filter.mp hA2).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro B hB
        have hsub : B ⊆ Rest := Finset.mem_powerset.mp hB
        have hnot : z0 ∉ B := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        refine ⟨insert z0 B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        exact Finset.erase_insert hnot
    rw [hbij, Finset.card_powerset, hRest]
  have heq : Finset.univ.filter (fun A : Finset (Fin k) => z0 ∈ A ∧ A ≠ Finset.univ) =
      S_with.erase Finset.univ := by
    ext A; simp [S_with]; tauto
  have huniv_in : (Finset.univ : Finset (Fin k)) ∈ S_with :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem huniv_in, hS_with]

lemma card_even_good_subsets (k : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) :
    (Finset.univ.filter (fun A : Finset (Fin k) =>
      (⟨0, by omega⟩ : Fin k) ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0)).card =
      2 ^ (k - 2) - 1 := by
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  let S_with : Finset (Finset (Fin k)) := Finset.univ.filter (fun A => z0 ∈ A)
  let S_even : Finset (Finset (Fin k)) := S_with.filter (fun A => A.card % 2 = 0)
  let S_odd : Finset (Finset (Fin k)) := S_with.filter (fun A => A.card % 2 ≠ 0)
  have hS_with : S_with.card = 2 ^ (k - 1) := by
    let Rest : Finset (Fin k) := Finset.univ.erase z0
    have hRest : Rest.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : S_with.card = Rest.powerset.card := by
      apply Finset.card_bij (fun A _ => A.erase z0)
      · intro A _; rw [Finset.mem_powerset]; intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · intro A1 hA1 A2 hA2 heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA1).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hA2).2, heq]
      · intro B hB
        have hnot : z0 ∉ B := fun h => (Finset.mem_erase.mp ((Finset.mem_powerset.mp hB) h)).1 rfl
        exact ⟨insert z0 B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hnot⟩
    rw [hbij, Finset.card_powerset, hRest]
  let toggle (A : Finset (Fin k)) : Finset (Fin k) :=
    if z1 ∈ A then A.erase z1 else insert z1 A
  have htoggle_invol : ∀ A, toggle (toggle A) = A := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h, ite_eq_right (Finset.notMem_erase z1 A), Finset.insert_erase h]
    · rw [ite_eq_right h, ite_eq_left (Finset.mem_insert_self z1 A), Finset.erase_insert h]
  have htoggle_z0 : ∀ A, z0 ∈ toggle A ↔ z0 ∈ A := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h]; simp [hz01]
    · rw [ite_eq_right h]; simp [hz01]
  have htoggle_card : ∀ A, (toggle A).card % 2 ≠ A.card % 2 := by
    intro A; dsimp [toggle]
    by_cases h : z1 ∈ A
    · rw [ite_eq_left h]; have := Finset.card_erase_add_one h; omega
    · rw [ite_eq_right h, Finset.card_insert_of_notMem h]; omega
  have heq_eo : S_even.card = S_odd.card := by
    apply Finset.card_bij (fun A _ => toggle A)
    · intro A hA
      have h1 : z0 ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have h2 : A.card % 2 = 0 := (Finset.mem_filter.mp hA).2
      have h3 := htoggle_card A
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoggle_z0 A).mpr h1⟩, by omega⟩
    · intro A1 _ A2 _ h
      have := congrArg toggle h
      rwa [htoggle_invol, htoggle_invol] at this
    · intro B hB
      have h1 : z0 ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have h2 : B.card % 2 ≠ 0 := (Finset.mem_filter.mp hB).2
      have h3 := htoggle_card B
      refine ⟨toggle B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htoggle_z0 B).mpr h1⟩, by omega⟩, htoggle_invol B⟩
  have hsum_eo : S_even.card + S_odd.card = S_with.card :=
    Finset.card_filter_add_card_filter_not (s := S_with) (fun A => A.card % 2 = 0)
  have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  have hS_even : S_even.card = 2 ^ (k - 2) := by omega
  have heq : Finset.univ.filter (fun A : Finset (Fin k) => z0 ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0) =
      S_even.erase Finset.univ := by
    ext A; simp [S_even, S_with]; tauto
  have huniv_in : (Finset.univ : Finset (Fin k)) ∈ S_even := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    rw [Finset.card_univ, Fintype.card_fin]; exact heven
  rw [heq, Finset.card_erase_of_mem huniv_in, hS_even]

theorem main_proof (k : ℕ) (hk : 2 ≤ k) :
    let I := Fin k
    let Z := Finset I × Finset I
    let classes := Finset.univ.image (normFn (k := k))
    (∀ z : Z, (normFn z = fun _ => false) ↔ isTriv z) ∧
    (∀ z w : Z, normFn z = normFn w ↔
      (isTriv z ∧ isTriv w) ∨ (isSame z.1 w.1 ∧ isSame z.2 w.2)) ∧
    classes.card = 1 + (2 ^ (k - 1) - 1) ^ 2 ∧
    (classes.filter (fun f => ∀ z w : Z, normFn z = f → normFn w = f →
      bitFn z 1 = bitFn w 1)).card = (if k % 2 = 1 then 0 else (2 ^ (k - 2) - 1) ^ 2) := by
  classical
  intro I Z classes
  refine ⟨norm_eq_false_iff, norm_eq_iff, ?_, ?_⟩
  · let z0 : I := ⟨0, by omega⟩
    let Good : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ)
    have hGood_card : Good.card = 2 ^ (k - 1) - 1 := card_good_subsets k hk
    have hGood_nt : ∀ A ∈ Good, A ≠ ∅ ∧ A ≠ Finset.univ := by
      intro A hA
      have h0 : z0 ∈ A := (Finset.mem_filter.mp hA).2.1
      have hu : A ≠ Finset.univ := (Finset.mem_filter.mp hA).2.2
      exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, h0⟩, hu⟩
    have hclasses_eq : classes = insert (fun _ => false) ((Good ×ˢ Good).image normFn) := by
      ext f
      simp only [classes, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_product]
      constructor
      · rintro ⟨z, rfl⟩
        by_cases htz : isTriv z
        · exact Or.inl ((norm_eq_false_iff z).mpr htz)
        · right
          simp only [isTriv, not_or] at htz
          let A' := if z0 ∈ z.1 then z.1 else z.1ᶜ
          let B' := if z0 ∈ z.2 then z.2 else z.2ᶜ
          have hA' : A' ∈ Good := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp [A']; by_cases h : z0 ∈ z.1 <;> simp [h]
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact htz.2.1
              · rw [ite_eq_right h]; intro hc; exact htz.1 (compl_eq_univ_imp hc)
          have hB' : B' ∈ Good := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · dsimp [B']; by_cases h : z0 ∈ z.2 <;> simp [h]
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact htz.2.2.2
              · rw [ite_eq_right h]; intro hc; exact htz.2.2.1 (compl_eq_univ_imp hc)
          refine ⟨(A', B'), ⟨hA', hB'⟩, ?_⟩
          rw [norm_eq_iff]; right
          constructor
          · dsimp [A', isSame]; by_cases h : z0 ∈ z.1
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
          · dsimp [B', isSame]; by_cases h : z0 ∈ z.2
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
      · rintro (rfl | ⟨z, _, rfl⟩)
        · exact ⟨(∅, ∅), (norm_eq_false_iff (∅, ∅)).mpr (Or.inl rfl)⟩
        · exact ⟨z, rfl⟩
    have hfalse_not : (fun _ => false) ∉ (Good ×ˢ Good).image normFn := by
      intro hmem
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hmem
      have htz := (norm_eq_false_iff z).mp heq
      have h1 := hGood_nt z.1 (Finset.mem_product.mp hz).1
      have h2 := hGood_nt z.2 (Finset.mem_product.mp hz).2
      rcases htz with h | h | h | h
      · exact h1.1 h
      · exact h1.2 h
      · exact h2.1 h
      · exact h2.2 h
    have hinj : Set.InjOn normFn ((Good ×ˢ Good : Finset Z) : Set Z) := by
      intro z1 hz1 z2 hz2 heq
      have h1a := hGood_nt z1.1 (Finset.mem_product.mp hz1).1
      have h1b := hGood_nt z1.2 (Finset.mem_product.mp hz1).2
      have hnt1 : ¬ isTriv z1 := by simp [isTriv, h1a.1, h1a.2, h1b.1, h1b.2]
      have hiff := (norm_eq_iff z1 z2).mp heq
      rcases hiff with ⟨ht1, _⟩ | ⟨hs1, hs2⟩
      · exact absurd ht1 hnt1
      · have h01a : z0 ∈ z1.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2.1
        have h02a : z0 ∈ z2.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2.1
        have h01b : z0 ∈ z1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).2).2.1
        have h02b : z0 ∈ z2.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).2.1
        have heq1 : z1.1 = z2.1 := by
          rcases hs1 with h | h
          · exact h.symm
          · rw [h] at h02a; exact absurd h01a (Finset.mem_compl.mp h02a)
        have heq2 : z1.2 = z2.2 := by
          rcases hs2 with h | h
          · exact h.symm
          · rw [h] at h02b; exact absurd h01b (Finset.mem_compl.mp h02b)
        exact Prod.ext heq1 heq2
    rw [hclasses_eq, Finset.card_insert_of_notMem hfalse_not,
      Finset.card_image_of_injOn hinj, Finset.card_product, hGood_card, sq]
    omega
  · let z0 : I := ⟨0, by omega⟩
    let Good : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ)
    let EvenGood : Finset (Finset I) := Finset.univ.filter (fun A => z0 ∈ A ∧ A ≠ Finset.univ ∧ A.card % 2 = 0)
    have hGood_nt : ∀ A ∈ Good, A ≠ ∅ ∧ A ≠ Finset.univ := by
      intro A hA
      exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, (Finset.mem_filter.mp hA).2.1⟩, (Finset.mem_filter.mp hA).2.2⟩
    let constProp (f : Equiv.Perm I → Bool) : Prop :=
      ∀ z w : Z, normFn z = f → normFn w = f → bitFn z 1 = bitFn w 1
    have hfalse_not_const : ¬ constProp (fun _ => false) := by
      intro hc
      have h1 : normFn ((∅ : Finset I), (∅ : Finset I)) = fun _ => false :=
        (norm_eq_false_iff _).mpr (Or.inl rfl)
      have h2 : normFn (Finset.univ, ({z0} : Finset I)) = fun _ => false :=
        (norm_eq_false_iff _).mpr (Or.inr (Or.inl rfl))
      have heq := hc ((∅ : Finset I), (∅ : Finset I)) (Finset.univ, {z0}) h1 h2
      have hb1 : bitFn ((∅ : Finset I), (∅ : Finset I)) 1 = false := by simp [bitFn]
      have hb2 : bitFn (Finset.univ, ({z0} : Finset I)) 1 = true := by
        simp [bitFn]
      rw [hb1, hb2] at heq; cases heq
    have hnt_const_iff : ∀ z : Z, ¬ isTriv z →
        (constProp (normFn z) ↔ z.1.card % 2 = 0 ∧ z.2.card % 2 = 0 ∧ k % 2 = 0) := by
      intro z hnt
      constructor
      · intro hc
        have h1 := hc z (z.1ᶜ, z.2) rfl (norm_compl_left z.1 z.2)
        have h2 := hc z (z.1, z.2ᶜ) rfl (norm_compl_right z.1 z.2)
        have h3 := hc z (z.1ᶜ, z.2ᶜ) rfl (by rw [norm_compl_right, norm_compl_left])
        rw [bit_compl_left] at h1
        rw [bit_compl_right] at h2
        rw [bit_compl_right, bit_compl_left] at h3
        have hy0 : z.2.card % 2 = 0 := by
          by_contra hy1
          have hyt : decide (z.2.card % 2 = 1) = true := by simp; omega
          rw [hyt] at h1; cases bitFn z 1 <;> simp at h1
        have hx0 : z.1.card % 2 = 0 := by
          by_contra hx1
          have hxt : decide (z.1.card % 2 = 1) = true := by simp; omega
          rw [hxt] at h2; cases bitFn z 1 <;> simp at h2
        have hk0 : k % 2 = 0 := by
          have hxc : z.1ᶜ.card = k - z.1.card := by
            rw [Finset.card_compl, Fintype.card_fin]
          have hle : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
          have hyf : decide (z.2.card % 2 = 1) = false := by simp; omega
          rw [hyf] at h3
          by_contra hk1
          have hxt : decide (z.1ᶜ.card % 2 = 1) = true := by simp; omega
          rw [hxt] at h3; cases bitFn z 1 <;> simp at h3
        exact ⟨hx0, hy0, hk0⟩
      · rintro ⟨hx0, hy0, hk0⟩ u v hu hv
        have hzu := (norm_eq_iff z u).mp hu.symm
        have hzv := (norm_eq_iff z v).mp hv.symm
        have hbit_eq : ∀ w : Z, isSame z.1 w.1 ∧ isSame z.2 w.2 → bitFn w 1 = bitFn z 1 := by
          intro w ⟨hs1, hs2⟩
          have hxc : z.1ᶜ.card % 2 = 0 := by
            rw [Finset.card_compl, Fintype.card_fin]
            have hle : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
            omega
          rcases w with ⟨wx, wy⟩
          dsimp [isSame] at hs1 hs2
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · rfl
          · rw [bit_compl_right]; have : decide (z.1.card % 2 = 1) = false := by simp; omega
            rw [this]; cases bitFn z 1 <;> rfl
          · rw [bit_compl_left]; have : decide (z.2.card % 2 = 1) = false := by simp; omega
            rw [this]; cases bitFn z 1 <;> rfl
          · rw [bit_compl_right, bit_compl_left]
            have h1 : decide (z.2.card % 2 = 1) = false := by simp; omega
            have h2 : decide (z.1ᶜ.card % 2 = 1) = false := by simp; omega
            rw [h1, h2]; cases bitFn z 1 <;> rfl
        rcases hzu with ⟨htz, _⟩ | hsu
        · exact absurd htz hnt
        · rcases hzv with ⟨htz, _⟩ | hsv
          · exact absurd htz hnt
          · rw [hbit_eq u hsu, hbit_eq v hsv]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hc
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
      by_cases htz : isTriv z
      · rw [(norm_eq_false_iff z).mpr htz] at hc
        exact hfalse_not_const hc
      · have h3 := (hnt_const_iff z htz).mp hc
        omega
    · rw [ite_eq_right hodd]
      have heven : k % 2 = 0 := by omega
      have hfilt_eq : classes.filter constProp = (EvenGood ×ˢ EvenGood).image normFn := by
        ext f
        simp only [classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product]
        constructor
        · rintro ⟨⟨z, rfl⟩, hc⟩
          have hnt : ¬ isTriv z := by
            intro htz; rw [(norm_eq_false_iff z).mpr htz] at hc; exact hfalse_not_const hc
          obtain ⟨hx0, hy0, _⟩ := (hnt_const_iff z hnt).mp hc
          simp only [isTriv, not_or] at hnt
          let A' := if z0 ∈ z.1 then z.1 else z.1ᶜ
          let B' := if z0 ∈ z.2 then z.2 else z.2ᶜ
          have hle1 : z.1.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.1
          have hle2 : z.2.card ≤ k := by simpa [I, Fintype.card_fin] using Finset.card_le_univ z.2
          have hA' : A' ∈ EvenGood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · dsimp [A']; by_cases h : z0 ∈ z.1 <;> simp [h]
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact hnt.2.1
              · rw [ite_eq_right h]; intro hc'; exact hnt.1 (compl_eq_univ_imp hc')
            · dsimp [A']; by_cases h : z0 ∈ z.1
              · rw [ite_eq_left h]; exact hx0
              · rw [ite_eq_right h, Finset.card_compl, Fintype.card_fin]; omega
          have hB' : B' ∈ EvenGood := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · dsimp [B']; by_cases h : z0 ∈ z.2 <;> simp [h]
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact hnt.2.2.2
              · rw [ite_eq_right h]; intro hc'; exact hnt.2.2.1 (compl_eq_univ_imp hc')
            · dsimp [B']; by_cases h : z0 ∈ z.2
              · rw [ite_eq_left h]; exact hy0
              · rw [ite_eq_right h, Finset.card_compl, Fintype.card_fin]; omega
          refine ⟨(A', B'), ⟨hA', hB'⟩, ?_⟩
          rw [norm_eq_iff]; right
          constructor
          · dsimp [A', isSame]; by_cases h : z0 ∈ z.1
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
          · dsimp [B', isSame]; by_cases h : z0 ∈ z.2
            · rw [ite_eq_left h]; exact Or.inl rfl
            · rw [ite_eq_right h]; exact Or.inr (by simp)
        · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
          refine ⟨⟨z, rfl⟩, ?_⟩
          have hz1m := (Finset.mem_filter.mp hz1).2
          have hz2m := (Finset.mem_filter.mp hz2).2
          have hnt : ¬ isTriv z := by
            simp only [isTriv, not_or]
            exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1m.1⟩, hz1m.2.1,
              Finset.nonempty_iff_ne_empty.mp ⟨z0, hz2m.1⟩, hz2m.2.1⟩
          exact (hnt_const_iff z hnt).mpr ⟨hz1m.2.2, hz2m.2.2, heven⟩
      have hinj : Set.InjOn normFn ((EvenGood ×ˢ EvenGood : Finset Z) : Set Z) := by
        intro z1 hz1 z2 hz2 heq
        have hz1a := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).1).2
        have hz1b := (Finset.mem_filter.mp (Finset.mem_product.mp hz1).2).2
        have hz2a := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).1).2
        have hz2b := (Finset.mem_filter.mp (Finset.mem_product.mp hz2).2).2
        have hnt1 : ¬ isTriv z1 := by
          simp only [isTriv, not_or]
          exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1a.1⟩, hz1a.2.1,
            Finset.nonempty_iff_ne_empty.mp ⟨z0, hz1b.1⟩, hz1b.2.1⟩
        rcases (norm_eq_iff z1 z2).mp heq with ⟨ht1, _⟩ | ⟨hs1, hs2⟩
        · exact absurd ht1 hnt1
        · have heq1 : z1.1 = z2.1 := by
            rcases hs1 with h | h
            · exact h.symm
            · have h02 := hz2a.1; rw [h] at h02; exact absurd hz1a.1 (Finset.mem_compl.mp h02)
          have heq2 : z1.2 = z2.2 := by
            rcases hs2 with h | h
            · exact h.symm
            · have h02 := hz2b.1; rw [h] at h02; exact absurd hz1b.1 (Finset.mem_compl.mp h02)
          exact Prod.ext heq1 heq2
      rw [hfilt_eq, Finset.card_image_of_injOn hinj, Finset.card_product,
        card_even_good_subsets k hk heven, sq]

end PEqualNP.Outside.L_lib_3096

theorem PEqualNP.Outside.L_lib_3096 :
(
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ k : ℕ, 2 ≤ k →
  let I := Fin k
  let Z := Finset I × Finset I
  let bit := fun (z : Z) (π : Equiv.Perm I) =>
    decide ((z.1.image π ∩ z.2).card % 2 = 1)
  let normal := fun (z : Z) (π : Equiv.Perm I) => xor (bit z π) (bit z 1)
  let trivial := fun (z : Z) => z.1 = ∅ ∨ z.1 = Finset.univ ∨ z.2 = ∅ ∨ z.2 = Finset.univ
  let same := fun (x y : Finset I) => y = x ∨ y = xᶜ
  let classes := Finset.univ.image normal
  (∀ z : Z, (normal z = fun _ => false) ↔ trivial z) ∧
  (∀ z w : Z, normal z = normal w ↔
    (trivial z ∧ trivial w) ∨ (same z.1 w.1 ∧ same z.2 w.2)) ∧
  classes.card = 1+(2^(k-1)-1)^2 ∧
  (classes.filter (fun f => ∀ z w : Z, normal z = f → normal w = f →
    bit z 1 = bit w 1)).card = (if k % 2 = 1 then 0 else (2^(k-2)-1)^2)
) := by
  intro k hk I Z bit normal trivial same classes
  obtain ⟨h1, h2, h3, h4⟩ := PEqualNP.Outside.L_lib_3096.main_proof k hk
  have hbit : bit = PEqualNP.Outside.L_lib_3096.bitFn := by
    funext z π
    rw [Bool.eq_iff_iff]
    dsimp [bit, PEqualNP.Outside.L_lib_3096.bitFn]
    simp only [decide_eq_true_eq]
    exact iff_of_eq (by congr 3; ext x; simp; intro _; rfl)
  have hnorm : normal = PEqualNP.Outside.L_lib_3096.normFn := by
    funext z π; dsimp [normal, PEqualNP.Outside.L_lib_3096.normFn]; rw [hbit]
  have hsame : same = PEqualNP.Outside.L_lib_3096.isSame := by
    funext x y; dsimp [same, PEqualNP.Outside.L_lib_3096.isSame]
    congr 1; congr 1; ext a; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z; rw [hnorm]; exact h1 z
  · intro z w; rw [hnorm, hsame]; exact h2 z w
  · convert h3 using 2
    ext f; simp only [classes, Finset.mem_image, Finset.mem_univ, true_and, hnorm]; rfl
  · convert h4 using 2
    ext f; simp only [classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hnorm, hbit]; rfl
