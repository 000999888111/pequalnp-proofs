import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3157

def xorW {r : ℕ} (u v : Fin r → Bool) : Fin r → Bool :=
  fun i => Bool.xor (u i) (v i)

lemma xorW_self {r : ℕ} (u : Fin r → Bool) : xorW u u = fun _ => false := by
  funext i; simp [xorW]

lemma xorW_invol {r : ℕ} (u v : Fin r → Bool) : xorW u (xorW u v) = v := by
  funext i; simp [xorW]

lemma xorW_inj {r : ℕ} (u : Fin r → Bool) : Function.Injective (xorW u) := by
  intro v1 v2 h
  have := congrArg (xorW u) h
  rwa [xorW_invol, xorW_invol] at this

lemma xorW_eq_zero_iff {r : ℕ} (u v : Fin r → Bool) :
    xorW u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    dsimp [xorW] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl; exact xorW_self u

def dotW {r : ℕ} (u v : Fin r → Bool) : Bool :=
  decide (((Finset.univ.filter (fun i : Fin r => u i = true ∧ v i = true)).card % 2) = 1)

lemma dotW_comm {r : ℕ} (u v : Fin r → Bool) : dotW u v = dotW v u := by
  have h : Finset.univ.filter (fun i : Fin r => u i = true ∧ v i = true) =
      Finset.univ.filter (fun i : Fin r => v i = true ∧ u i = true) := by
    ext i; simp [and_comm]
  unfold dotW
  rw [h]

lemma dotW_zero_left {r : ℕ} (v : Fin r → Bool) : dotW (fun _ => false) v = false := by
  unfold dotW
  simp

lemma dotW_zero_right {r : ℕ} (u : Fin r → Bool) : dotW u (fun _ => false) = false := by
  rw [dotW_comm, dotW_zero_left]

lemma dotW_xor_left {r : ℕ} (u1 u2 v : Fin r → Bool) :
    dotW (xorW u1 u2) v = Bool.xor (dotW u1 v) (dotW u2 v) := by
  have hgen : ∀ s : Finset (Fin r),
      (s.filter (fun i => Bool.xor (u1 i) (u2 i) = true ∧ v i = true)).card % 2 =
      ((s.filter (fun i => u1 i = true ∧ v i = true)).card +
       (s.filter (fun i => u2 i = true ∧ v i = true)).card) % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      have ha1 : a ∉ s.filter (fun i => Bool.xor (u1 i) (u2 i) = true ∧ v i = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      have ha2 : a ∉ s.filter (fun i => u1 i = true ∧ v i = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      have ha3 : a ∉ s.filter (fun i => u2 i = true ∧ v i = true) :=
        fun h => ha (Finset.mem_filter.mp h).1
      have hih := ih
      cases h1 : u1 a <;> cases h2 : u2 a <;> cases hv : v a <;>
        simp only [h1, h2, hv, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, false_and, true_and, and_false, and_true, ↓reduceIte,
          Finset.card_insert_of_notMem ha1, Finset.card_insert_of_notMem ha2,
          Finset.card_insert_of_notMem ha3] <;> omega
  have hmod := hgen Finset.univ
  unfold dotW xorW
  have hL : (Finset.univ.filter (fun i : Fin r => u1 i = true ∧ v i = true)).card % 2 < 2 :=
    Nat.mod_lt _ (by omega)
  have hR : (Finset.univ.filter (fun i : Fin r => u2 i = true ∧ v i = true)).card % 2 < 2 :=
    Nat.mod_lt _ (by omega)
  by_cases c1 : (Finset.univ.filter (fun i : Fin r => u1 i = true ∧ v i = true)).card % 2 = 1 <;>
    by_cases c2 : (Finset.univ.filter (fun i : Fin r => u2 i = true ∧ v i = true)).card % 2 = 1
  · have h0 : (Finset.univ.filter (fun i : Fin r => Bool.xor (u1 i) (u2 i) = true ∧ v i = true)).card % 2 = 0 := by omega
    rw [h0, c1, c2]; rfl
  · have h1 : (Finset.univ.filter (fun i : Fin r => Bool.xor (u1 i) (u2 i) = true ∧ v i = true)).card % 2 = 1 := by omega
    have c2' : (Finset.univ.filter (fun i : Fin r => u2 i = true ∧ v i = true)).card % 2 = 0 := by omega
    rw [h1, c1, c2']; rfl
  · have h1 : (Finset.univ.filter (fun i : Fin r => Bool.xor (u1 i) (u2 i) = true ∧ v i = true)).card % 2 = 1 := by omega
    have c1' : (Finset.univ.filter (fun i : Fin r => u1 i = true ∧ v i = true)).card % 2 = 0 := by omega
    rw [h1, c1', c2]; rfl
  · have h0 : (Finset.univ.filter (fun i : Fin r => Bool.xor (u1 i) (u2 i) = true ∧ v i = true)).card % 2 = 0 := by omega
    have c1' : (Finset.univ.filter (fun i : Fin r => u1 i = true ∧ v i = true)).card % 2 = 0 := by omega
    have c2' : (Finset.univ.filter (fun i : Fin r => u2 i = true ∧ v i = true)).card % 2 = 0 := by omega
    rw [h0, c1', c2']; rfl

lemma dotW_xor_right {r : ℕ} (u v1 v2 : Fin r → Bool) :
    dotW u (xorW v1 v2) = Bool.xor (dotW u v1) (dotW u v2) := by
  rw [dotW_comm, dotW_xor_left, dotW_comm v1 u, dotW_comm v2 u]

def chi {r : ℕ} (u v : Fin r → Bool) : ℤ :=
  if dotW u v = true then -1 else 1

lemma chi_xor_left {r : ℕ} (u1 u2 v : Fin r → Bool) :
    chi (xorW u1 u2) v = chi u1 v * chi u2 v := by
  unfold chi
  rw [dotW_xor_left]
  cases dotW u1 v <;> cases dotW u2 v <;> rfl

lemma sum_chi {r : ℕ} (u : Fin r → Bool) :
    ∑ w : Fin r → Bool, chi u w = if u = (fun _ => false) then (2 ^ r : ℤ) else 0 := by
  by_cases hu : u = fun _ => false
  · subst hu
    rw [if_pos rfl]
    have h1 : ∀ w : Fin r → Bool, chi (fun _ => false) w = 1 := fun w => by
      simp [chi, dotW_zero_left]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
    simp
  · rw [if_neg hu]
    have hex : ∃ i0 : Fin r, u i0 = true := by
      by_contra hall
      apply hu
      funext i
      cases h : u i
      · rfl
      · exfalso; exact hall ⟨i, h⟩
    obtain ⟨i0, hi0⟩ := hex
    let e0 : Fin r → Bool := fun i => decide (i = i0)
    have hdot_e0 : dotW u e0 = true := by
      unfold dotW e0
      have hfilt : Finset.univ.filter (fun i : Fin r => u i = true ∧ decide (i = i0) = true) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hi0, h⟩⟩
      rw [hfilt, Finset.card_singleton]
      decide
    have hneg : ∀ w : Fin r → Bool, chi u (xorW w e0) = - chi u w := by
      intro w
      unfold chi
      rw [dotW_xor_right, hdot_e0]
      cases dotW u w <;> decide
    have hbij : (∑ w : Fin r → Bool, chi u (xorW w e0)) = ∑ w : Fin r → Bool, chi u w := by
      refine Finset.sum_bij (fun w _ => xorW w e0) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro w1 _ w2 _ h
        have h' : xorW e0 w1 = xorW e0 w2 := by
          funext i; have := congrFun h i; dsimp [xorW] at this ⊢; rwa [Bool.xor_comm, Bool.xor_comm (e0 i)]
        exact xorW_inj e0 h'
      · intro w _
        refine ⟨xorW w e0, Finset.mem_univ _, ?_⟩
        funext i; dsimp [xorW]; cases w i <;> cases e0 i <;> rfl
    have hS : (∑ w : Fin r → Bool, chi u w) = - ∑ w : Fin r → Bool, chi u w := by
      conv_lhs => rw [← hbij]
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

lemma rect_card_bound {r : ℕ} (A B : Finset (Fin r → Bool))
    (horth : ∀ u1 ∈ A, ∀ u2 ∈ A, ∀ v1 ∈ B, ∀ v2 ∈ B,
      dotW (xorW u1 u2) (xorW v1 v2) = false) :
    A.card * B.card ≤ 2 ^ r := by
  by_cases hA : A = ∅
  · subst hA; simp
  by_cases hB : B = ∅
  · subst hB; simp
  obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hB
  let A' := A.image (xorW u0)
  let B' := B.image (xorW v0)
  have hA'card : A'.card = A.card := Finset.card_image_of_injective A (xorW_inj u0)
  have hB'card : B'.card = B.card := Finset.card_image_of_injective B (xorW_inj v0)
  have hA'pos : 0 < A'.card := by rw [hA'card]; exact Finset.card_pos.mpr ⟨u0, hu0⟩
  have hchi1 : ∀ u ∈ A', ∀ v ∈ B', chi u v = 1 := by
    intro u hu v hv
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hv
    unfold chi
    rw [horth u0 hu0 u1 hu1 v0 hv0 v1 hv1]
    rfl
  have hsum_exact : (∑ w : Fin r → Bool, (∑ u ∈ A', chi u w) ^ 2) = (A'.card : ℤ) * (2 ^ r : ℤ) := by
    have hexp : ∀ w : Fin r → Bool,
        (∑ u ∈ A', chi u w) ^ 2 = ∑ u1 ∈ A', ∑ u2 ∈ A', chi (xorW u1 u2) w := by
      intro w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u2 _ => (chi_xor_left u1 u2 w).symm)
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ u1 ∈ A',
        (∑ w : Fin r → Bool, ∑ u2 ∈ A', chi (xorW u1 u2) w) = (2 ^ r : ℤ) := by
      intro u1 hu1
      rw [Finset.sum_comm]
      have hterm : ∀ u2 ∈ A', (∑ w : Fin r → Bool, chi (xorW u1 u2) w) =
          if u1 = u2 then (2 ^ r : ℤ) else 0 := by
        intro u2 _
        rw [sum_chi]
        by_cases heq : u1 = u2
        · rw [if_pos ((xorW_eq_zero_iff u1 u2).mpr heq), if_pos heq]
        · rw [if_neg (fun h => heq ((xorW_eq_zero_iff u1 u2).mp h)), if_neg heq]
      rw [Finset.sum_congr rfl hterm]
      simp [hu1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hsum_lower : (B'.card : ℤ) * (A'.card : ℤ) ^ 2 ≤
      ∑ w : Fin r → Bool, (∑ u ∈ A', chi u w) ^ 2 := by
    have hsub : (∑ w ∈ B', (∑ u ∈ A', chi u w) ^ 2) ≤ ∑ w : Fin r → Bool, (∑ u ∈ A', chi u w) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun w => sq_nonneg _)
    have hB'eq : (∑ w ∈ B', (∑ u ∈ A', chi u w) ^ 2) = (B'.card : ℤ) * (A'.card : ℤ) ^ 2 := by
      have hterm : ∀ w ∈ B', (∑ u ∈ A', chi u w) ^ 2 = (A'.card : ℤ) ^ 2 := by
        intro w hw
        have h1 : ∑ u ∈ A', chi u w = ∑ _u ∈ A', (1 : ℤ) :=
          Finset.sum_congr rfl (fun u hu => hchi1 u hu w hw)
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hZ : (A'.card : ℤ) * (B'.card : ℤ) ≤ (2 ^ r : ℤ) := by
    have hA'posZ : (0 : ℤ) < (A'.card : ℤ) := by exact_mod_cast hA'pos
    nlinarith
  have hN : A'.card * B'.card ≤ 2 ^ r := by exact_mod_cast hZ
  rwa [hA'card, hB'card] at hN

def permitsD {r L R : ℕ} (f : (Fin r → Bool) × Fin L → Bool) (g : (Fin r → Bool) × Fin R → Bool) : Prop :=
  ∃ (a : (Fin r → Bool) × Fin L → Bool) (b : (Fin r → Bool) × Fin R → Bool),
    ∀ x y, f x = g y → Bool.xor (a x) (b y) = dotW x.1 y.1

def countD {r L R : ℕ} (f : (Fin r → Bool) × Fin L → Bool) (g : (Fin r → Bool) × Fin R → Bool) : ℕ :=
  (Finset.univ.filter (fun xy : ((Fin r → Bool) × Fin L) × ((Fin r → Bool) × Fin R) => f xy.1 = g xy.2)).card

lemma permits_rect_bound {r L R : ℕ}
    (f : (Fin r → Bool) × Fin L → Bool) (g : (Fin r → Bool) × Fin R → Bool)
    (hp : permitsD f g) (t : Bool) :
    ((Finset.univ.filter (fun x => f x = t)).image Prod.fst).card *
    ((Finset.univ.filter (fun y => g y = t)).image Prod.fst).card ≤ 2 ^ r := by
  obtain ⟨a, b, hab⟩ := hp
  apply rect_card_bound
  intro u1 hu1 u2 hu2 v1 hv1 v2 hv2
  obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hu1
  obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hu2
  obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hv1
  obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp hv2
  have fx1 := (Finset.mem_filter.mp hx1).2
  have fx2 := (Finset.mem_filter.mp hx2).2
  have gy1 := (Finset.mem_filter.mp hy1).2
  have gy2 := (Finset.mem_filter.mp hy2).2
  rw [dotW_xor_left, dotW_xor_right, dotW_xor_right]
  rw [← hab x1 y1 (fx1.trans gy1.symm), ← hab x1 y2 (fx1.trans gy2.symm),
      ← hab x2 y1 (fx2.trans gy1.symm), ← hab x2 y2 (fx2.trans gy2.symm)]
  cases a x1 <;> cases a x2 <;> cases b y1 <;> cases b y2 <;> rfl

lemma permits_of_small_proj {r L R : ℕ}
    (f : (Fin r → Bool) × Fin L → Bool) (g : (Fin r → Bool) × Fin R → Bool)
    (tag : Bool)
    (hA : ((Finset.univ.filter (fun x => f x = tag)).image Prod.fst).card ≤ 1)
    (hB : ((Finset.univ.filter (fun y => g y = !tag)).image Prod.fst).card ≤ 1) :
    permitsD f g := by
  classical
  let At := (Finset.univ.filter (fun x => f x = tag)).image Prod.fst
  let Bnt := (Finset.univ.filter (fun y => g y = !tag)).image Prod.fst
  let u0 : Fin r → Bool := if h : At.Nonempty then h.choose else fun _ => false
  let v0 : Fin r → Bool := if h : Bnt.Nonempty then h.choose else fun _ => false
  have hu0 : ∀ x, f x = tag → x.1 = u0 := by
    intro x hfx
    have hxA : x.1 ∈ At := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩
    have hne : At.Nonempty := ⟨x.1, hxA⟩
    dsimp [u0]; rw [dif_pos hne]
    exact Finset.card_le_one.mp hA x.1 hxA hne.choose hne.choose_spec
  have hv0 : ∀ y, g y = !tag → y.1 = v0 := by
    intro y hgy
    have hyB : y.1 ∈ Bnt := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgy⟩, rfl⟩
    have hne : Bnt.Nonempty := ⟨y.1, hyB⟩
    dsimp [v0]; rw [dif_pos hne]
    exact Finset.card_le_one.mp hB y.1 hyB hne.choose hne.choose_spec
  refine ⟨fun x => if f x = tag then false else dotW x.1 v0,
          fun y => if g y = tag then dotW u0 y.1 else false, ?_⟩
  intro x y hfg
  dsimp only
  by_cases hfx : f x = tag
  · have hgy : g y = tag := hfg.symm.trans hfx
    rw [if_pos hfx, if_pos hgy, Bool.false_xor, hu0 x hfx]
  · have hgy_ne : g y ≠ tag := fun h => hfx (hfg.trans h)
    have hgy_nt : g y = !tag := by cases tag <;> cases h : g y <;> simp_all
    rw [if_neg hfx, if_neg hgy_ne, Bool.xor_false, hv0 y hgy_nt]

lemma count_eq_sum_classes {r L R : ℕ}
    (f : (Fin r → Bool) × Fin L → Bool) (g : (Fin r → Bool) × Fin R → Bool) :
    countD f g =
      (Finset.univ.filter (fun x => f x = false)).card * (Finset.univ.filter (fun y => g y = false)).card +
      (Finset.univ.filter (fun x => f x = true)).card * (Finset.univ.filter (fun y => g y = true)).card := by
  let X0 := Finset.univ.filter (fun x : (Fin r → Bool) × Fin L => f x = false)
  let X1 := Finset.univ.filter (fun x : (Fin r → Bool) × Fin L => f x = true)
  let Y0 := Finset.univ.filter (fun y : (Fin r → Bool) × Fin R => g y = false)
  let Y1 := Finset.univ.filter (fun y : (Fin r → Bool) × Fin R => g y = true)
  have heq : Finset.univ.filter (fun xy : ((Fin r → Bool) × Fin L) × ((Fin r → Bool) × Fin R) => f xy.1 = g xy.2) =
      (X0 ×ˢ Y0) ∪ (X1 ×ˢ Y1) := by
    ext ⟨x, y⟩
    simp only [X0, X1, Y0, Y1, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product]
    cases f x <;> cases g y <;> simp
  have hdisj : Disjoint (X0 ×ˢ Y0) (X1 ×ˢ Y1) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h0 h1
    have hf0 := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2
    have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    rw [hf0] at hf1; exact Bool.false_ne_true hf1
  unfold countD
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

lemma class_card_le_proj {r K : ℕ} (f : (Fin r → Bool) × Fin K → Bool) (t : Bool) :
    (Finset.univ.filter (fun x => f x = t)).card ≤
      ((Finset.univ.filter (fun x => f x = t)).image Prod.fst).card * K := by
  let S := Finset.univ.filter (fun x : (Fin r → Bool) × Fin K => f x = t)
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin K)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
  calc S.card ≤ ((S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin K))).card := Finset.card_le_card hsub
    _ = (S.image Prod.fst).card * K := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

lemma proj_cover_sum {r K : ℕ} (hK : 0 < K) (f : (Fin r → Bool) × Fin K → Bool) :
    2 ^ r ≤
      ((Finset.univ.filter (fun x => f x = false)).image Prod.fst).card +
      ((Finset.univ.filter (fun x => f x = true)).image Prod.fst).card := by
  let A0 := (Finset.univ.filter (fun x : (Fin r → Bool) × Fin K => f x = false)).image Prod.fst
  let A1 := (Finset.univ.filter (fun x : (Fin r → Bool) × Fin K => f x = true)).image Prod.fst
  have hcov : (Finset.univ : Finset (Fin r → Bool)) ⊆ A0 ∪ A1 := by
    intro u _
    let x : (Fin r → Bool) × Fin K := (u, ⟨0, hK⟩)
    cases hfx : f x
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩)
  have hcard : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact (Finset.card_le_card hcov).trans (Finset.card_union_le A0 A1)

lemma class_sum_eq {r K : ℕ} (f : (Fin r → Bool) × Fin K → Bool) :
    (Finset.univ.filter (fun x => f x = false)).card +
    (Finset.univ.filter (fun x => f x = true)).card = 2 ^ r * K := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ((Fin r → Bool) × Fin K))) (fun x => f x = false)
  have h1 : Finset.univ.filter (fun x : (Fin r → Bool) × Fin K => ¬ f x = false) =
      Finset.univ.filter (fun x => f x = true) := by
    ext x; simp
  rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] at h
  simp_rw [Fintype.card_fin] at h
  exact h

lemma arith_rank1 {x0 x1 y0 y1 L R : ℕ}
    (hx : x0 + x1 = 2 * L) (hy : y0 + y1 = 2 * R)
    (h0 : x0 ≤ L ∨ y0 ≤ R) (h1 : x1 ≤ L ∨ y1 ≤ R) :
    x0 * y0 + x1 * y1 ≤ 2 * L * R := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> nlinarith only [hx, hy, h0, h1]

lemma arith_rank3 {x0 x1 y0 y1 S L R : ℕ}
    (hS : 8 ≤ S) (hx : x0 + x1 = S * L) (hy : y0 + y1 = S * R)
    (hx0 : x0 ≤ L) (hy1 : y1 ≤ R) :
    x0 * y0 + x1 * y1 ≤ 2 * (S - 1) * L * R := by
  have hsub : S - 1 + 1 = S := by omega
  have hZ : ((x0 : ℤ) * y0 + x1 * y1) ≤ 2 * ((S - 1 : ℕ) : ℤ) * L * R := by
    have hxZ : (x0 : ℤ) + x1 = S * L := by exact_mod_cast hx
    have hyZ : (y0 : ℤ) + y1 = S * R := by exact_mod_cast hy
    have hsubZ : ((S - 1 : ℕ) : ℤ) + 1 = S := by exact_mod_cast hsub
    have hSZ : (8 : ℤ) ≤ S := by exact_mod_cast hS
    have hx0Z : (x0 : ℤ) ≤ L := by exact_mod_cast hx0
    have hy1Z : (y1 : ℤ) ≤ R := by exact_mod_cast hy1
    have hprod1 : 0 ≤ ((L : ℤ) - x0) * ((R : ℤ) - y1) := mul_nonneg (by linarith) (by linarith)
    have hprod2 : 0 ≤ ((S : ℤ) - 2) * ((L : ℤ) - x0) * R :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hprod3 : 0 ≤ ((S : ℤ) - 2) * L * ((R : ℤ) - y1) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    have hid : 2 * ((S - 1 : ℕ) : ℤ) * L * R - ((x0 : ℤ) * y0 + x1 * y1) =
        ((S : ℤ) - 2) * ((L : ℤ) - x0) * R + ((S : ℤ) - 2) * L * ((R : ℤ) - y1) +
        2 * ((L : ℤ) - x0) * ((R : ℤ) - y1) := by
      have hx1Z : (x1 : ℤ) = S * L - x0 := by linarith
      have hy0Z : (y0 : ℤ) = S * R - y1 := by linarith
      have hSm1 : ((S - 1 : ℕ) : ℤ) = S - 1 := by linarith
      rw [hx1Z, hy0Z, hSm1]
      ring
    linarith
  exact_mod_cast hZ

lemma permits_iff_rank3 {rank L R : ℕ} (hL : 0 < L) (hR : 0 < R) (hr3 : 3 ≤ rank)
    (f : (Fin rank → Bool) × Fin L → Bool) (g : (Fin rank → Bool) × Fin R → Bool) :
    permitsD f g ↔ ∃ tag : Bool,
      ((Finset.univ.filter (fun x => f x = tag)).image Prod.fst).card ≤ 1 ∧
      ((Finset.univ.filter (fun y => g y = !tag)).image Prod.fst).card ≤ 1 := by
  let size := 2 ^ rank
  constructor
  · intro hp
    let a0 := ((Finset.univ.filter (fun x => f x = false)).image Prod.fst).card
    let a1 := ((Finset.univ.filter (fun x => f x = true)).image Prod.fst).card
    let b0 := ((Finset.univ.filter (fun y => g y = false)).image Prod.fst).card
    let b1 := ((Finset.univ.filter (fun y => g y = true)).image Prod.fst).card
    have hab0 : a0 * b0 ≤ size := permits_rect_bound f g hp false
    have hab1 : a1 * b1 ≤ size := permits_rect_bound f g hp true
    have ha_cov : size ≤ a0 + a1 := proj_cover_sum hL f
    have hb_cov : size ≤ b0 + b1 := proj_cover_sum hR g
    have hsize8 : 8 ≤ size := by
      have : 2 ^ 3 ≤ 2 ^ rank := Nat.pow_le_pow_right (by omega) hr3
      simpa [size] using this
    have hsmall : a0 ≤ 1 ∨ a1 ≤ 1 := by
      by_contra hboth
      have ha0 : 2 ≤ a0 := by omega
      have ha1 : 2 ≤ a1 := by omega
      by_cases hgt0 : size < 2 * a0
      · have hb0_le1 : b0 ≤ 1 := by nlinarith only [hab0, hgt0]
        have hb1_le : 2 * b1 ≤ size := by nlinarith only [hab1, ha1]
        omega
      · by_cases hgt1 : size < 2 * a1
        · have hb1_le1 : b1 ≤ 1 := by nlinarith only [hab1, hgt1]
          have hb0_le : 2 * b0 ≤ size := by nlinarith only [hab0, ha0]
          omega
        · have ha0_eq : 2 * a0 = size := by omega
          have ha1_eq : 2 * a1 = size := by omega
          have hb0_le2 : b0 ≤ 2 := by nlinarith only [hab0, ha0_eq, hsize8]
          have hb1_le2 : b1 ≤ 2 := by nlinarith only [hab1, ha1_eq, hsize8]
          omega
    rcases hsmall with ha0 | ha1
    · have ha1_big : size < 2 * a1 := by omega
      have hb1_le1 : b1 ≤ 1 := by nlinarith only [hab1, ha1_big]
      exact ⟨false, ha0, hb1_le1⟩
    · have ha0_big : size < 2 * a0 := by omega
      have hb0_le1 : b0 ≤ 1 := by nlinarith only [hab0, ha0_big]
      exact ⟨true, ha1, hb0_le1⟩
  · rintro ⟨tag, hA, hB⟩
    exact permits_of_small_proj f g tag hA hB

lemma count_le_best {rank L R : ℕ} (hL : 0 < L) (hR : 0 < R)
    (f : (Fin rank → Bool) × Fin L → Bool) (g : (Fin rank → Bool) × Fin R → Bool)
    (hp : permitsD f g) :
    let size := 2 ^ rank
    let total := size * size * L * R
    countD f g ≤ if rank = 0 then total else if rank ≤ 2 then total / 2 else 2 * (size - 1) * L * R := by
  intro size total
  let x0 := (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = false)).card
  let x1 := (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = true)).card
  let y0 := (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = false)).card
  let y1 := (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = true)).card
  have hcnt : countD f g = x0 * y0 + x1 * y1 := count_eq_sum_classes f g
  have hxsum : x0 + x1 = size * L := class_sum_eq f
  have hysum : y0 + y1 = size * R := class_sum_eq g
  let a0 := ((Finset.univ.filter (fun x => f x = false)).image Prod.fst).card
  let a1 := ((Finset.univ.filter (fun x => f x = true)).image Prod.fst).card
  let b0 := ((Finset.univ.filter (fun y => g y = false)).image Prod.fst).card
  let b1 := ((Finset.univ.filter (fun y => g y = true)).image Prod.fst).card
  have hx0_le : x0 ≤ a0 * L := class_card_le_proj f false
  have hx1_le : x1 ≤ a1 * L := class_card_le_proj f true
  have hy0_le : y0 ≤ b0 * R := class_card_le_proj g false
  have hy1_le : y1 ≤ b1 * R := class_card_le_proj g true
  have hab0 : a0 * b0 ≤ size := permits_rect_bound f g hp false
  have hab1 : a1 * b1 ≤ size := permits_rect_bound f g hp true
  by_cases hr0 : rank = 0
  · rw [if_pos hr0]
    have htot : total = (size * L) * (size * R) := by dsimp [total]; ring
    rw [hcnt, htot]
    nlinarith only [hxsum, hysum]
  · by_cases hr2 : rank ≤ 2
    · rw [if_neg hr0, if_pos hr2]
      by_cases hr1 : rank = 1
      · have hsize2 : size = 2 := by dsimp [size]; rw [hr1]; rfl
        have htot : total / 2 = 2 * L * R := by
          dsimp [total]; rw [hsize2]
          have : 2 * 2 * L * R = 2 * (2 * L * R) := by ring
          rw [this]; omega
        rw [hcnt, htot]
        have hx2 : x0 + x1 = 2 * L := by rw [hxsum, hsize2]
        have hy2 : y0 + y1 = 2 * R := by rw [hysum, hsize2]
        have h0 : x0 ≤ L ∨ y0 ≤ R := by
          by_cases ha : a0 ≤ 1
          · left; nlinarith only [hx0_le, ha]
          · right
            have hb : b0 ≤ 1 := by nlinarith only [hab0, ha, hsize2]
            nlinarith only [hy0_le, hb]
        have h1 : x1 ≤ L ∨ y1 ≤ R := by
          by_cases ha : a1 ≤ 1
          · left; nlinarith only [hx1_le, ha]
          · right
            have hb : b1 ≤ 1 := by nlinarith only [hab1, ha, hsize2]
            nlinarith only [hy1_le, hb]
        exact arith_rank1 hx2 hy2 h0 h1
      · have hr2eq : rank = 2 := by omega
        have hsize4 : size = 4 := by dsimp [size]; rw [hr2eq]; rfl
        have htot : total / 2 = 8 * L * R := by
          dsimp [total]; rw [hsize4]
          have : 4 * 4 * L * R = 2 * (8 * L * R) := by ring
          rw [this]; omega
        rw [hcnt, htot]
        have hmul0 : x0 * y0 ≤ (a0 * b0) * (L * R) := by
          have := Nat.mul_le_mul hx0_le hy0_le
          linarith [show (a0 * L) * (b0 * R) = (a0 * b0) * (L * R) by ring]
        have hmul1 : x1 * y1 ≤ (a1 * b1) * (L * R) := by
          have := Nat.mul_le_mul hx1_le hy1_le
          linarith [show (a1 * L) * (b1 * R) = (a1 * b1) * (L * R) by ring]
        have hsum_ab : a0 * b0 + a1 * b1 ≤ 8 := by omega
        calc x0 * y0 + x1 * y1
            ≤ (a0 * b0) * (L * R) + (a1 * b1) * (L * R) := Nat.add_le_add hmul0 hmul1
          _ = (a0 * b0 + a1 * b1) * (L * R) := (Nat.add_mul _ _ _).symm
          _ ≤ 8 * (L * R) := Nat.mul_le_mul_right _ hsum_ab
          _ = 8 * L * R := by ring
    · have hr3 : 3 ≤ rank := by omega
      rw [if_neg hr0, if_neg hr2]
      have hsize8 : 8 ≤ size := by
        have : 2 ^ 3 ≤ 2 ^ rank := Nat.pow_le_pow_right (by omega) hr3
        simpa [size] using this
      obtain ⟨tag, hAt, hBnt⟩ := (permits_iff_rank3 hL hR hr3 f g).mp hp
      rw [hcnt]
      cases tag
      · have ha0 : a0 ≤ 1 := hAt
        have hb1 : b1 ≤ 1 := hBnt
        have hx0L : x0 ≤ L := by nlinarith only [hx0_le, ha0]
        have hy1R : y1 ≤ R := by nlinarith only [hy1_le, hb1]
        exact arith_rank3 hsize8 hxsum hysum hx0L hy1R
      · have ha1 : a1 ≤ 1 := hAt
        have hb0 : b0 ≤ 1 := hBnt
        have hx1L : x1 ≤ L := by nlinarith only [hx1_le, ha1]
        have hy0R : y0 ≤ R := by nlinarith only [hy0_le, hb0]
        have hswap := arith_rank3 hsize8 (by omega : x1 + x0 = size * L) (by omega : y1 + y0 = size * R) hx1L hy0R
        omega

lemma exists_best (rank L R : ℕ) :
    let size := 2 ^ rank
    let total := size * size * L * R
    let best := if rank = 0 then total else if rank ≤ 2 then total / 2 else 2 * (size - 1) * L * R
    ∃ (f : (Fin rank → Bool) × Fin L → Bool) (g : (Fin rank → Bool) × Fin R → Bool),
      permitsD f g ∧ countD f g = best := by
  intro size total best
  by_cases hr0 : rank = 0
  · dsimp [best]; rw [if_pos hr0]
    refine ⟨fun _ => false, fun _ => false, ⟨fun _ => false, fun _ => false, ?_⟩, ?_⟩
    · intro x y _
      have hx0 : x.1 = fun _ => false := by funext i; exact Fin.elim0 (hr0 ▸ i)
      rw [hx0, dotW_zero_left]; rfl
    · rw [count_eq_sum_classes]
      have hf0 : (Finset.univ.filter (fun _ : (Fin rank → Bool) × Fin L => false = false)).card = size * L := by
        simp [size, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hg0 : (Finset.univ.filter (fun _ : (Fin rank → Bool) × Fin R => false = false)).card = size * R := by
        simp [size, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hf0, hg0]
      simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
      dsimp [total]; ring
  · by_cases hr2 : rank ≤ 2
    · dsimp [best]; rw [if_neg hr0, if_pos hr2]
      by_cases hr1 : rank = 1
      · have hsize2 : size = 2 := by dsimp [size]; rw [hr1]; rfl
        have htot : total / 2 = 2 * L * R := by
          dsimp [total]; rw [hsize2]
          have : 2 * 2 * L * R = 2 * (2 * L * R) := by ring
          rw [this]; omega
        let i0 : Fin rank := ⟨0, by omega⟩
        let f : (Fin rank → Bool) × Fin L → Bool := fun x => x.1 i0
        let g : (Fin rank → Bool) × Fin R → Bool := fun y => y.1 i0
        refine ⟨f, g, ⟨fun _ => false, fun y => y.1 i0, ?_⟩, ?_⟩
        · intro x y hfg
          dsimp [f, g] at hfg
          rw [Bool.false_xor]
          unfold dotW
          have huniq : ∀ i : Fin rank, i = i0 := fun i => Fin.ext (by have := i.isLt; dsimp [i0]; omega)
          cases hy : y.1 i0
          · have hemp : Finset.univ.filter (fun i : Fin rank => x.1 i = true ∧ y.1 i = true) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro i _; rw [huniq i, hy]; simp
            rw [hemp]; change y.1 i0 = false; exact hy
          · have hall : Finset.univ.filter (fun i : Fin rank => x.1 i = true ∧ y.1 i = true) = {i0} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              rw [huniq i, hfg, hy]; simp
            rw [hall, Finset.card_singleton]; change y.1 i0 = true; exact hy
        · rw [count_eq_sum_classes, htot]
          have hcard_half : ∀ {K : ℕ} (b : Bool),
              (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin K => x.1 i0 = b)).card = K := by
            intro K b
            have hfin : (Finset.univ : Finset (Fin K)).card = K := by rw [Finset.card_univ, Fintype.card_fin]
            conv_rhs => rw [← hfin]
            symm
            apply Finset.card_bij (fun (k : Fin K) _ => ((fun _ => b), k))
            · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
            · intro ⟨u, k⟩ hmem
              have hu : u i0 = b := (Finset.mem_filter.mp hmem).2
              refine ⟨k, Finset.mem_univ _, Prod.ext (funext (fun i => ?_)) rfl⟩
              have hi : i = i0 := Fin.ext (by have := i.isLt; dsimp [i0]; omega)
              rw [hi]; exact hu.symm
          change (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => x.1 i0 = false)).card *
              (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => y.1 i0 = false)).card +
              (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => x.1 i0 = true)).card *
              (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => y.1 i0 = true)).card = 2 * L * R
          rw [hcard_half false, hcard_half false, hcard_half true, hcard_half true]
          ring
      · have hr2eq : rank = 2 := by omega
        have hsize4 : size = 4 := by dsimp [size]; rw [hr2eq]; rfl
        have htot : total / 2 = 8 * L * R := by
          dsimp [total]; rw [hsize4]
          have : 4 * 4 * L * R = 2 * (8 * L * R) := by ring
          rw [this]; omega
        let i0 : Fin rank := ⟨0, by omega⟩
        let i1 : Fin rank := ⟨1, by omega⟩
        have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        have hall2 : ∀ i : Fin rank, i = i0 ∨ i = i1 := fun i => by
          have := i.isLt
          by_cases h0 : i.val = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
        let f : (Fin rank → Bool) × Fin L → Bool := fun x => x.1 i0
        let g : (Fin rank → Bool) × Fin R → Bool := fun y => !(y.1 i1)
        refine ⟨f, g, ⟨fun x => if x.1 i0 then false else x.1 i1,
                       fun y => if y.1 i1 then false else y.1 i0, ?_⟩, ?_⟩
        · intro x y hfg
          dsimp [f, g] at hfg
          have hdot_eq : dotW x.1 y.1 = Bool.xor (x.1 i0 && y.1 i0) (x.1 i1 && y.1 i1) := by
            unfold dotW
            have huniv : (Finset.univ : Finset (Fin rank)) = {i0, i1} := by
              ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              exact hall2 i
            rw [huniv, Finset.filter_insert, Finset.filter_singleton]
            cases h0x : x.1 i0 <;> cases h0y : y.1 i0 <;> cases h1x : x.1 i1 <;> cases h1y : y.1 i1 <;>
              simp [hi01, Finset.card_insert_of_notMem]
          rw [hdot_eq]
          cases h0x : x.1 i0 <;> cases h1y : y.1 i1 <;> simp_all
        · rw [count_eq_sum_classes, htot]
          have hcard_f : ∀ b : Bool,
              (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => x.1 i0 = b)).card = 2 * L := by
            intro b
            have hfin : (Finset.univ : Finset (Bool × Fin L)).card = 2 * L := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
            conv_rhs => rw [← hfin]
            symm
            apply Finset.card_bij (fun (p : Bool × Fin L) _ => ((fun i => if i = i0 then b else p.1), p.2))
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            · intro p1 _ p2 _ h
              have hfn := (Prod.mk.inj h).1
              have hk := (Prod.mk.inj h).2
              have hp1 := congrFun hfn i1
              simp [hi01.symm] at hp1
              exact Prod.ext hp1 hk
            · intro ⟨u, k⟩ hmem
              have hu0 : u i0 = b := (Finset.mem_filter.mp hmem).2
              refine ⟨(u i1, k), Finset.mem_univ _, Prod.ext (funext (fun i => ?_)) rfl⟩
              rcases hall2 i with rfl | rfl
              · simp [hu0]
              · simp [hi01.symm]
          have hcard_g : ∀ b : Bool,
              (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => !(y.1 i1) = b)).card = 2 * R := by
            intro b
            have hfin : (Finset.univ : Finset (Bool × Fin R)).card = 2 * R := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
            conv_rhs => rw [← hfin]
            symm
            apply Finset.card_bij (fun (p : Bool × Fin R) _ => ((fun i => if i = i1 then !b else p.1), p.2))
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            · intro p1 _ p2 _ h
              have hfn := (Prod.mk.inj h).1
              have hk := (Prod.mk.inj h).2
              have hp1 := congrFun hfn i0
              simp [hi01] at hp1
              exact Prod.ext hp1 hk
            · intro ⟨v, k⟩ hmem
              have hv1 : !(v i1) = b := (Finset.mem_filter.mp hmem).2
              have hv1' : v i1 = !b := by cases hvi : v i1 <;> cases b <;> simp_all
              refine ⟨(v i0, k), Finset.mem_univ _, Prod.ext (funext (fun i => ?_)) rfl⟩
              rcases hall2 i with rfl | rfl
              · simp [hi01]
              · simp [hv1']
          change (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => x.1 i0 = false)).card *
              (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => !(y.1 i1) = false)).card +
              (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => x.1 i0 = true)).card *
              (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => !(y.1 i1) = true)).card = 8 * L * R
          rw [hcard_f false, hcard_f true, hcard_g false, hcard_g true]
          ring
    · dsimp [best]; rw [if_neg hr0, if_neg hr2]
      let z : Fin rank → Bool := fun _ => false
      let f : (Fin rank → Bool) × Fin L → Bool := fun x => decide (x.1 ≠ z)
      let g : (Fin rank → Bool) × Fin R → Bool := fun y => decide (y.1 = z)
      have hfx0 : ∀ x, f x = false ↔ x.1 = z := by intro x; simp [f]
      have hgy1 : ∀ y, g y = true ↔ y.1 = z := by intro y; simp [g]
      have hp : permitsD f g := by
        apply permits_of_small_proj f g false
        · have hsub : (Finset.univ.filter (fun x => f x = false)).image Prod.fst ⊆ {z} := by
            intro u hu
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_singleton.mpr ((hfx0 x).mp (Finset.mem_filter.mp hx).2)
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : (Finset.univ.filter (fun y => g y = true)).image Prod.fst ⊆ {z} := by
            intro v hv
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_singleton.mpr ((hgy1 y).mp (Finset.mem_filter.mp hy).2)
          exact (Finset.card_le_card hsub).trans (by simp)
      refine ⟨f, g, hp, ?_⟩
      rw [count_eq_sum_classes]
      have hx0 : (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = false)).card = L := by
        have hfin : (Finset.univ : Finset (Fin L)).card = L := by rw [Finset.card_univ, Fintype.card_fin]
        conv_rhs => rw [← hfin]
        symm
        apply Finset.card_bij (fun (k : Fin L) _ => (z, k))
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfx0 (z, k)).mpr rfl⟩
        · intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
        · intro ⟨u, k⟩ hm
          have hu : u = z := (hfx0 (u, k)).mp (Finset.mem_filter.mp hm).2
          exact ⟨k, Finset.mem_univ _, Prod.ext hu.symm rfl⟩
      have hy1 : (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = true)).card = R := by
        have hfin : (Finset.univ : Finset (Fin R)).card = R := by rw [Finset.card_univ, Fintype.card_fin]
        conv_rhs => rw [← hfin]
        symm
        apply Finset.card_bij (fun (k : Fin R) _ => (z, k))
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgy1 (z, k)).mpr rfl⟩
        · intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
        · intro ⟨v, k⟩ hm
          have hv : v = z := (hgy1 (v, k)).mp (Finset.mem_filter.mp hm).2
          exact ⟨k, Finset.mem_univ _, Prod.ext hv.symm rfl⟩
      have hxsum : (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = false)).card +
          (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = true)).card = size * L := class_sum_eq f
      have hysum : (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = false)).card +
          (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = true)).card = size * R := class_sum_eq g
      have hsize_pos : 1 ≤ size := Nat.one_le_pow rank 2 (by omega)
      have hx1 : (Finset.univ.filter (fun x : (Fin rank → Bool) × Fin L => f x = true)).card = (size - 1) * L := by
        have hmul : (size - 1) * L + L = size * L := by
          calc (size - 1) * L + L = (size - 1 + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
            _ = size * L := by rw [Nat.sub_add_cancel hsize_pos]
        omega
      have hy0 : (Finset.univ.filter (fun y : (Fin rank → Bool) × Fin R => g y = false)).card = (size - 1) * R := by
        have hmul : (size - 1) * R + R = size * R := by
          calc (size - 1) * R + R = (size - 1 + 1) * R := by rw [Nat.add_mul, Nat.one_mul]
            _ = size * R := by rw [Nat.sub_add_cancel hsize_pos]
        omega
      rw [hx0, hx1, hy0, hy1]
      ring

lemma card_filter_univ_eq {α : Type} (f1 f2 : Fintype α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 (@Finset.univ α f1)).card =
    (@Finset.filter α p d2 (@Finset.univ α f2)).card := by
  congr 1; ext a; simp

lemma card_image_filter_univ_eq {α β : Type} (f1 f2 : Fintype α) (fn : α → β) (p : α → Prop)
    (de1 de2 : DecidableEq β) (dp1 dp2 : DecidablePred p) :
    (@Finset.image α β de1 fn (@Finset.filter α p dp1 (@Finset.univ α f1))).card =
    (@Finset.image α β de2 fn (@Finset.filter α p dp2 (@Finset.univ α f2))).card := by
  congr 1; ext b; simp

lemma decide_filter_eq_of_dec {r : ℕ} (u v : Fin r → Bool)
    (d1 : DecidablePred (fun i : Fin r => u i = true ∧ v i = true))
    (d2 : Decidable (((@Finset.filter (Fin r) (fun i => u i = true ∧ v i = true) d1 Finset.univ).card % 2) = 1)) :
    @decide (((@Finset.filter (Fin r) (fun i => u i = true ∧ v i = true) d1 Finset.univ).card % 2) = 1) d2 =
    dotW u v := by
  unfold dotW
  rw [Bool.eq_iff_iff, @decide_eq_true_iff _ d2, decide_eq_true_iff]
  rw [card_filter_univ_eq _ _ (fun i : Fin r => u i = true ∧ v i = true) d1 _]

lemma ite_eq_of_dec {α : Type} {p : Prop} (d1 d2 : Decidable p) (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  rw [Subsingleton.elim d1 d2]

end PEqualNP.Outside.L_lib_3157

theorem PEqualNP.Outside.L_lib_3157 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ rank leftCopies rightCopies : ℕ, 0 < leftCopies → 0 < rightCopies →
  let W := Fin rank → Bool
  let X := W × Fin leftCopies
  let Y := W × Fin rightCopies
  let size := 2^rank
  let total := size*size*leftCopies*rightCopies
  let dot := fun (x : X) (y : Y) => decide
    (((Finset.univ.filter (fun i : Fin rank => x.1 i = true ∧ y.1 i = true)).card % 2) = 1)
  let permits := fun (f : X → Bool) (g : Y → Bool) =>
    ∃ (a : X → Bool) (b : Y → Bool), ∀ x y, f x = g y → Bool.xor (a x) (b y) = dot x y
  let count := fun (f : X → Bool) (g : Y → Bool) =>
    (Finset.univ.filter (fun xy : X × Y => f xy.1 = g xy.2)).card
  let best := if rank=0 then total else if rank≤2 then total/2 else
    2*(size-1)*leftCopies*rightCopies
  (∀ (f : X → Bool) (g : Y → Bool),
    (3 ≤ rank → (permits f g ↔ ∃ tag : Bool,
      ((Finset.univ.filter (fun x : X => f x = tag)).image Prod.fst).card ≤ 1 ∧
      ((Finset.univ.filter (fun y : Y => g y = !tag)).image Prod.fst).card ≤ 1)) ∧
    (permits f g → count f g ≤ best)) ∧
  ∃ (f : X → Bool) (g : Y → Bool), permits f g ∧ count f g = best
) := by
  intro rank leftCopies rightCopies hL hR
  dsimp only
  have hperm : ∀ (f : (Fin rank → Bool) × Fin leftCopies → Bool)
      (g : (Fin rank → Bool) × Fin rightCopies → Bool),
      (∃ (a : (Fin rank → Bool) × Fin leftCopies → Bool) (b : (Fin rank → Bool) × Fin rightCopies → Bool),
        ∀ x y, f x = g y → Bool.xor (a x) (b y) =
          @decide (((@Finset.filter (Fin rank) (fun i => x.1 i = true ∧ y.1 i = true)
            (fun i => Classical.propDecidable _) Finset.univ).card % 2) = 1) (Classical.propDecidable _)) ↔
      PEqualNP.Outside.L_lib_3157.permitsD f g := by
    intro f g
    simp_rw [PEqualNP.Outside.L_lib_3157.decide_filter_eq_of_dec]
    rfl
  have hbest : (@ite ℕ (rank = 0) (Classical.propDecidable _)
      (2 ^ rank * 2 ^ rank * leftCopies * rightCopies)
      (@ite ℕ (rank ≤ 2) (Classical.propDecidable _)
        (2 ^ rank * 2 ^ rank * leftCopies * rightCopies / 2)
        (2 * (2 ^ rank - 1) * leftCopies * rightCopies))) =
      (if rank = 0 then 2 ^ rank * 2 ^ rank * leftCopies * rightCopies
       else if rank ≤ 2 then 2 ^ rank * 2 ^ rank * leftCopies * rightCopies / 2
       else 2 * (2 ^ rank - 1) * leftCopies * rightCopies) := by
    rw [PEqualNP.Outside.L_lib_3157.ite_eq_of_dec (Classical.propDecidable _) (inferInstance : Decidable (rank = 0))]
    rw [PEqualNP.Outside.L_lib_3157.ite_eq_of_dec (Classical.propDecidable _) (inferInstance : Decidable (rank ≤ 2))]
  refine ⟨fun f g => ⟨fun hr3 => ?_, fun hp => ?_⟩, ?_⟩
  · rw [hperm f g, PEqualNP.Outside.L_lib_3157.permits_iff_rank3 hL hR hr3 f g]
    have hX : ∀ tag : Bool,
        (@Finset.image ((Fin rank → Bool) × Fin leftCopies) (Fin rank → Bool)
          (fun _ _ => Classical.propDecidable _) Prod.fst
          (@Finset.filter ((Fin rank → Bool) × Fin leftCopies) (fun x => f x = tag)
            (fun _ => Classical.propDecidable _)
            (@Finset.univ ((Fin rank → Bool) × Fin leftCopies)
              (@instFintypeProd (Fin rank → Bool) (Fin leftCopies)
                (@Pi.instFintype (Fin rank) (fun _ => Bool) (fun _ _ => Classical.propDecidable _) _ _) _)))).card =
        ((Finset.univ.filter (fun x : (Fin rank → Bool) × Fin leftCopies => f x = tag)).image Prod.fst).card :=
      fun tag => PEqualNP.Outside.L_lib_3157.card_image_filter_univ_eq _ _ Prod.fst (fun x => f x = tag) _ _ _ _
    have hY : ∀ tag : Bool,
        (@Finset.image ((Fin rank → Bool) × Fin rightCopies) (Fin rank → Bool)
          (fun _ _ => Classical.propDecidable _) Prod.fst
          (@Finset.filter ((Fin rank → Bool) × Fin rightCopies) (fun y => g y = !tag)
            (fun _ => Classical.propDecidable _)
            (@Finset.univ ((Fin rank → Bool) × Fin rightCopies)
              (@instFintypeProd (Fin rank → Bool) (Fin rightCopies)
                (@Pi.instFintype (Fin rank) (fun _ => Bool) (fun _ _ => Classical.propDecidable _) _ _) _)))).card =
        ((Finset.univ.filter (fun y : (Fin rank → Bool) × Fin rightCopies => g y = !tag)).image Prod.fst).card :=
      fun tag => PEqualNP.Outside.L_lib_3157.card_image_filter_univ_eq _ _ Prod.fst (fun y => g y = !tag) _ _ _ _
    constructor
    · rintro ⟨tag, h1, h2⟩; exact ⟨tag, by rw [hX tag]; exact h1, by rw [hY tag]; exact h2⟩
    · rintro ⟨tag, h1, h2⟩; exact ⟨tag, by rw [← hX tag]; exact h1, by rw [← hY tag]; exact h2⟩
  · rw [hperm f g] at hp
    rw [hbest]
    rw [PEqualNP.Outside.L_lib_3157.card_filter_univ_eq _ _ (fun xy : ((Fin rank → Bool) × Fin leftCopies) × ((Fin rank → Bool) × Fin rightCopies) => f xy.1 = g xy.2) _ (fun _ => inferInstance)]
    exact PEqualNP.Outside.L_lib_3157.count_le_best hL hR f g hp
  · obtain ⟨f, g, hp, hc⟩ := PEqualNP.Outside.L_lib_3157.exists_best rank leftCopies rightCopies
    refine ⟨f, g, (hperm f g).mpr hp, ?_⟩
    rw [hbest]
    rw [PEqualNP.Outside.L_lib_3157.card_filter_univ_eq _ _ (fun xy : ((Fin rank → Bool) × Fin leftCopies) × ((Fin rank → Bool) × Fin rightCopies) => f xy.1 = g xy.2) _ (fun _ => inferInstance)]
    exact hc
