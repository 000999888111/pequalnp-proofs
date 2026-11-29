import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Powerset

namespace PEqualNP.Outside.L_lib_2255

def color (z : ℤ) : Fin 3 := Fin.ofNat 3 (z % 3).toNat

lemma color_val (z : ℤ) : ((color z).val : ℤ) = z % 3 := by
  have h₀ : 0 ≤ z % 3 := Int.emod_nonneg _ (by decide)
  have h₃ : z % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have ht : ((z % 3).toNat : ℤ) = z % 3 := Int.toNat_of_nonneg h₀
  have hn : (z % 3).toNat < 3 := by omega
  change (((z % 3).toNat % 3 : ℕ) : ℤ) = _
  rw [Nat.mod_eq_of_lt hn, ht]

lemma color_ne {a b : ℤ} (h : (b - a) % 3 ≠ 0) : color a ≠ color b := by
  intro he
  have hv := congrArg (fun i : Fin 3 => (i.val : ℤ)) he
  rw [color_val, color_val] at hv
  omega

def step (a b : Fin 3) : ℤ :=
  if ((b.val : ℤ) - a.val) % 3 = 1 then 1 else -1

lemma step_cases (a b : Fin 3) : step a b = 1 ∨ step a b = -1 := by
  unfold step
  split <;> simp

lemma step_residue (a b : Fin 3) (h : a ≠ b) :
    (step a b - ((b.val : ℤ) - a.val)) % 3 = 0 := by
  revert a b
  decide +kernel

lemma square (a b c d : Fin 3) (hab : a ≠ b) (hbc : b ≠ c)
    (had : a ≠ d) (hdc : d ≠ c) :
    step a b + step b c = step a d + step d c := by
  revert a b c d
  decide +kernel

lemma step_color {a b : ℤ} (h : b - a = 1 ∨ b - a = -1) :
    step (color a) (color b) = b - a := by
  unfold step
  rw [color_val, color_val]
  rcases h with h|h
  · rw [if_pos (by omega), h]
  · rw [if_neg (by omega), h]

def walk (f : ℕ → Fin 3) : ℕ → ℤ
  | 0 => 0
  | n + 1 => walk f n + step (f n) (f (n + 1))

lemma walk_le (f : ℕ → Fin 3) (n : ℕ) : walk f n ≤ n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    rcases step_cases (f n) (f (n + 1)) with h|h <;> omega

lemma walk_height (f : ℕ → Fin 3) (g : ℕ → ℤ) (n : ℕ)
    (hf : ∀ i ≤ n, f i = color (g i))
    (hg : ∀ i < n, g (i + 1) - g i = 1 ∨ g (i + 1) - g i = -1) :
    walk f n = g n - g 0 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)),
      hf n (by omega), hf (n + 1) (by omega), step_color (hg n (by omega))]
    omega

lemma walk_even (f : ℕ → Fin 3) (n : ℕ)
    (hf : ∀ i ≤ n, f (2 * i) = color (2 * (i : ℤ)))
    (he : ∀ i < 2 * n, f i ≠ f (i + 1)) :
    walk f (2 * n) = 2 * (n : ℤ) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hh := ih (fun i hi => hf i (by omega)) (fun i hi => he i (by omega))
    have h₁ := step_residue _ _ (he (2 * n) (by omega))
    have h₂ := step_residue _ _ (he (2 * n + 1) (by omega))
    have h₃ := hf n (by omega)
    have h₄ := hf (n + 1) (by omega)
    have hn : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [hn] at h₄ ⊢
    have hv₃ : ((f (2 * n)).val : ℤ) = (2 * (n : ℤ)) % 3 := by rw [h₃, color_val]
    have hv₄ : ((f (2 * n + 1 + 1)).val : ℤ) = (2 * ((n + 1 : ℕ) : ℤ)) % 3 := by
      rw [h₄, color_val]
    rw [hv₃] at h₁
    rw [hv₄] at h₂
    simp only [walk, hh]
    rcases step_cases (f (2 * n)) (f (2 * n + 1)) with hs|hs <;>
      rcases step_cases (f (2 * n + 1)) (f (2 * n + 1 + 1)) with ht|ht <;> omega

lemma strip (f : ℕ → ℕ → Fin 3) (m y : ℕ)
    (hx : ∀ x < m, f x y ≠ f (x + 1) y ∧ f x (y + 1) ≠ f (x + 1) (y + 1))
    (hy : ∀ x ≤ m, f x y ≠ f x (y + 1)) :
    walk (fun x => f x y) m + step (f m y) (f m (y + 1)) =
      step (f 0 y) (f 0 (y + 1)) + walk (fun x => f x (y + 1)) m := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    have hi := ih (fun x h => hx x (by omega)) (fun x h => hy x (by omega))
    have hs := square _ _ _ _ (hx m (by omega)).1 (hy (m + 1) (by omega))
      (hy m (by omega)) (hx m (by omega)).2
    simp only [walk]
    omega

lemma rectangle (f : ℕ → ℕ → Fin 3) (m n : ℕ)
    (hx : ∀ x < m, ∀ y ≤ n, f x y ≠ f (x + 1) y)
    (hy : ∀ x ≤ m, ∀ y < n, f x y ≠ f x (y + 1)) :
    walk (fun x => f x 0) m + walk (f m) n =
      walk (f 0) n + walk (fun x => f x n) m := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have hi := ih (fun x h y h' => hx x h y (by omega))
      (fun x h y h' => hy x h y (by omega))
    have hs := strip f m n (fun x h => ⟨hx x h n (by omega), hx x h (n + 1) (by omega)⟩)
      (fun x h => hy x h n (by omega))
    simp only [walk]
    omega

def bump {k : ℕ} (A : Finset (Fin k)) (x : ℕ) : ℤ :=
  if x % 2 = 0 then 0 else if ∃ i ∈ A, i.val = x / 2 then 1 else -1

lemma bump_even {k : ℕ} (A : Finset (Fin k)) {x : ℕ} (h : x % 2 = 0) :
    bump A x = 0 := by simp [bump, h]

lemma bump_odd {k : ℕ} (A : Finset (Fin k)) (i : Fin k) :
    bump A (2 * i.val + 1) = if i ∈ A then 1 else -1 := by
  have hm : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hd : (2 * i.val + 1) / 2 = i.val := by omega
  have he : (∃ j ∈ A, j.val = i.val) ↔ i ∈ A := by
    constructor
    · rintro ⟨j, hj, he⟩
      rwa [show j = i from Fin.ext he] at hj
    · exact fun hi => ⟨i, hi, rfl⟩
  simp [bump, hm, hd, he]

lemma bump_step {k : ℕ} (A : Finset (Fin k)) (x : ℕ) :
    bump A (x + 1) - bump A x = 1 ∨ bump A (x + 1) - bump A x = -1 := by
  unfold bump
  by_cases h : x % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
    split <;> decide
  · rw [if_neg h, if_pos (by omega)]
    split <;> decide

lemma bump_drop {k : ℕ} {A B : Finset (Fin k)} (h : B ⊆ A) (x : ℕ) :
    bump B x - bump A x = 0 ∨ bump B x - bump A x = -2 := by
  unfold bump
  by_cases he : x % 2 = 0
  · simp [he]
  rw [if_neg he, if_neg he]
  by_cases hb : ∃ i ∈ B, i.val = x / 2
  · have ha : ∃ i ∈ A, i.val = x / 2 := by
      obtain ⟨i, hi, hx⟩ := hb
      exact ⟨i, h hi, hx⟩
    simp [hb, ha]
  · rw [if_neg hb]
    split <;> decide

def profile {k : ℕ} (top : Bool) (A : Finset (Fin k)) (x : ℕ) : ℤ :=
  if x ≤ 2 * k then bump A x
  else if top && decide (x ≤ 2 * k + 3) then (x : ℤ) - 2 * (k : ℤ)
  else (if top then 6 else 0) - ((x : ℤ) - 2 * (k : ℤ))

lemma profile_left {k : ℕ} (top : Bool) (A : Finset (Fin k)) {x : ℕ}
    (h : x ≤ 2 * k) : profile top A x = bump A x := by simp [profile, h]

lemma profile_right {k : ℕ} (top : Bool) (A : Finset (Fin k)) {x : ℕ}
    (h : 2 * k ≤ x) :
    profile top A x =
      if top && decide (x ≤ 2 * k + 3) then (x : ℤ) - 2 * (k : ℤ)
      else (if top then 6 else 0) - ((x : ℤ) - 2 * (k : ℤ)) := by
  by_cases hx : x = 2 * k
  · subst x
    cases top <;> simp [profile, bump, show (2 * k) % 2 = 0 by omega]
  · simp [profile, show ¬ x ≤ 2 * k by omega]

lemma profile_zero {k : ℕ} (top : Bool) (A : Finset (Fin k)) : profile top A 0 = 0 := by
  simp [profile, bump]

lemma profile_step {k : ℕ} (top : Bool) (A : Finset (Fin k)) (x : ℕ) :
    profile top A (x + 1) - profile top A x = 1 ∨
      profile top A (x + 1) - profile top A x = -1 := by
  by_cases h : x < 2 * k
  · rw [profile_left _ _ (show x + 1 ≤ 2 * k by omega), profile_left _ _ (Nat.le_of_lt h)]
    exact bump_step A x
  rw [profile_right _ _ (show 2 * k ≤ x + 1 by omega),
    profile_right _ _ (show 2 * k ≤ x by omega)]
  cases top
  · simp
  · simp only [Bool.true_and, decide_eq_true_eq, Bool.true_eq, if_true]
    by_cases h₁ : x ≤ 2 * k + 3 <;> by_cases h₂ : x + 1 ≤ 2 * k + 3 <;>
      simp only [h₁, h₂, if_true, if_false] <;> omega

lemma profile_drop {k : ℕ} {A B : Finset (Fin k)} (h : B ⊆ A) (x : ℕ)
    (hx : x ≠ 2 * k + 1) :
    (1 + profile true B x - profile false A x) % 3 ≠ 0 := by
  by_cases hl : x ≤ 2 * k
  · rw [profile_left _ _ hl, profile_left _ _ hl]
    rcases bump_drop h x with hb|hb <;> omega
  rw [profile_right _ _ (show 2 * k ≤ x by omega),
    profile_right _ _ (show 2 * k ≤ x by omega)]
  simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, Bool.true_eq, if_true,
    if_false, decide_eq_true_eq]
  split <;> omega

abbrev Side (k : ℕ) := Fin (4 * k + 2 + 1)
abbrev Word (k : ℕ) := Side k → Fin 3
abbrev Vertex (k : ℕ) := Side k × Side k

def keep {k : ℕ} (hole : Bool) (p : Vertex k) : Prop :=
  hole = false ∨ p.1.val ≠ 2 * k + 1 ∨ p.2.val ≠ 2 * k + 1

def adjacent {k : ℕ} (p q : Vertex k) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

def fits {k : ℕ} (hole : Bool) (a b : Word k) : Prop :=
  ∃ f : Vertex k → Fin 3,
    ((∀ x : Side k, f (x, 0) = a x ∧ f (x, Fin.last (4 * k + 2)) = b x) ∧
      (∀ y : Side k, y.val % 2 = 0 → f (0, y) = color (y.val : ℤ))) ∧
    ∀ p q : Vertex k, (keep hole p ∧ keep hole q ∧ adjacent p q) → f p ≠ f q

def bottom {k : ℕ} (A : Finset (Fin k)) : Word k := fun x => color (profile false A x)

def top {k : ℕ} (A : Finset (Fin k)) : Word k :=
  fun x => color ((4 * k + 2 : ℕ) + profile true A x)

def height {k : ℕ} (A B : Finset (Fin k)) (x y : ℕ) : ℤ :=
  (y : ℤ) + if y ≤ 2 * k + 1 then profile false A x else profile true B x

lemma height_h {k : ℕ} (A B : Finset (Fin k)) (x y : ℕ) :
    color (height A B x y) ≠ color (height A B (x + 1) y) := by
  apply color_ne
  unfold height
  by_cases hy : y ≤ 2 * k + 1
  · simp only [if_pos hy]
    rcases profile_step false A x with h|h <;> omega
  · simp only [if_neg hy]
    rcases profile_step true B x with h|h <;> omega

lemma height_v {k : ℕ} {A B : Finset (Fin k)} (h : B ⊆ A) (x y : ℕ)
    (hk : x ≠ 2 * k + 1 ∨ y ≠ 2 * k + 1)
    (hk' : x ≠ 2 * k + 1 ∨ y + 1 ≠ 2 * k + 1) :
    color (height A B x y) ≠ color (height A B x (y + 1)) := by
  apply color_ne
  unfold height
  by_cases hy : y < 2 * k + 1
  · simp only [if_pos (show y ≤ 2 * k + 1 by omega),
      if_pos (show y + 1 ≤ 2 * k + 1 by omega)]
    omega
  by_cases hy' : y = 2 * k + 1
  · simp only [if_pos (show y ≤ 2 * k + 1 by omega),
      if_neg (show ¬ y + 1 ≤ 2 * k + 1 by omega)]
    have hp := profile_drop h x (hk.resolve_right (by omega))
    omega
  · simp only [if_neg (show ¬ y ≤ 2 * k + 1 by omega),
      if_neg (show ¬ y + 1 ≤ 2 * k + 1 by omega)]
    omega

lemma fits_of_subset {k : ℕ} {A B : Finset (Fin k)} (h : B ⊆ A) :
    fits true (bottom A) (top B) := by
  refine ⟨fun p => color (height A B p.1.val p.2.val), ⟨?_, ?_⟩, ?_⟩
  · intro x
    constructor
    · simp [height, bottom]
    · simp [height, top, show ¬ 4 * k + 2 ≤ 2 * k + 1 by omega]
  · intro y _
    by_cases hy : y.val ≤ 2 * k + 1 <;> simp [height, hy, profile_zero]
  · intro p q ⟨hp, hq, ha⟩
    have hp' : p.1.val ≠ 2 * k + 1 ∨ p.2.val ≠ 2 * k + 1 := hp.resolve_left (by decide)
    have hq' : q.1.val ≠ 2 * k + 1 ∨ q.2.val ≠ 2 * k + 1 := hq.resolve_left (by decide)
    change color (height A B p.1.val p.2.val) ≠ color (height A B q.1.val q.2.val)
    rcases ha with ⟨hx, hy|hy⟩ | ⟨hy, hx|hx⟩
    · rw [← hx, ← hy] at hq' ⊢
      exact height_v h _ _ hp' hq'
    · rw [hx, ← hy] at hp' ⊢
      exact (height_v h _ _ hq' hp').symm
    · rw [← hy, ← hx]
      exact height_h _ _ _ _
    · rw [hy, ← hx]
      exact (height_h _ _ _ _).symm

def atSide (k i : ℕ) : Side k := Fin.ofNat (4 * k + 2 + 1) i

lemma atSide_val (k i : ℕ) (h : i ≤ 4 * k + 2) : (atSide k i).val = i :=
  Nat.mod_eq_of_lt (by omega)

lemma atSide_zero (k : ℕ) : atSide k 0 = 0 := by
  apply Fin.ext
  exact atSide_val k 0 (by omega)

lemma atSide_last (k : ℕ) : atSide k (4 * k + 2) = Fin.last (4 * k + 2) :=
  Fin.ext (atSide_val k _ le_rfl)

lemma boundary_bound {k : ℕ} {hole : Bool} {A B : Finset (Fin k)}
    (hfit : fits hole (bottom A) (top B)) (m : ℕ) (hm : m ≤ 4 * k + 2)
    (hs : hole = false ∨ m < 2 * k + 1) :
    profile true B m ≤ profile false A m := by
  obtain ⟨f, ⟨hp, hl⟩, he⟩ := hfit
  let D := 4 * k + 2
  let g (x y : ℕ) := f (atSide k x, atSide k y)
  have hk (x y : ℕ) (hx : x ≤ m) : keep hole (atSide k x, atSide k y) := by
    rcases hs with hs|hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl (by
        change (atSide k x).val ≠ 2 * k + 1
        rw [atSide_val k x (by omega)]
        omega))
  have hh (x : ℕ) (hx : x < m) (y : ℕ) (_ : y ≤ D) :
      g x y ≠ g (x + 1) y := by
    apply he _ _ ⟨hk x y (by omega), hk (x + 1) y (by omega), Or.inr ⟨rfl, Or.inl ?_⟩⟩
    change (atSide k x).val + 1 = (atSide k (x + 1)).val
    rw [atSide_val k x (by omega), atSide_val k (x + 1) (by omega)]
  have hv (x : ℕ) (hx : x ≤ m) (y : ℕ) (hy : y < D) :
      g x y ≠ g x (y + 1) := by
    apply he _ _ ⟨hk x y hx, hk x (y + 1) hx, Or.inl ⟨rfl, Or.inl ?_⟩⟩
    change (atSide k y).val + 1 = (atSide k (y + 1)).val
    rw [atSide_val k y (by omega), atSide_val k (y + 1) (by omega)]
  have hr := rectangle g m D hh hv
  have hb : walk (fun x => g x 0) m = profile false A m := by
    rw [← sub_zero (profile false A m), ← profile_zero false A]
    apply walk_height _ _ m _ (fun i _ => profile_step false A i)
    intro i hi
    simpa only [g, atSide_zero, bottom, atSide_val k i (by omega)] using (hp (atSide k i)).1
  have ht : walk (fun x => g x D) m = profile true B m := by
    have h := walk_height (fun x => g x D) (fun x => (D : ℤ) + profile true B x) m
      (fun i hi => by
        simpa only [g, D, atSide_last, top, atSide_val k i (by omega)] using (hp (atSide k i)).2)
      (fun i _ => by rcases profile_step true B i with hs|hs <;> omega)
    rw [profile_zero] at h
    omega
  have hD : D = 2 * (2 * k + 1) := by dsimp [D]; omega
  have hleft : walk (g 0) D = (D : ℤ) := by
    rw [hD]
    apply walk_even
    · intro i hi
      have hle : 2 * i ≤ 4 * k + 2 := by omega
      have hp' := hl (atSide k (2 * i)) (by rw [atSide_val k (2 * i) hle]; omega)
      simpa only [g, atSide_zero, atSide_val k (2 * i) hle, Nat.cast_mul, Nat.cast_ofNat] using hp'
    · intro i hi
      exact hv 0 (Nat.zero_le _) i (by omega)
  have hright := walk_le (g m) D
  omega

lemma subset_of_fits {k : ℕ} {A B : Finset (Fin k)}
    (hfit : fits true (bottom A) (top B)) : B ⊆ A := by
  intro i hi
  have hi' := i.isLt
  have hm : 2 * i.val + 1 ≤ 2 * k := by omega
  have h := boundary_bound hfit (2 * i.val + 1) (by omega) (Or.inr (by omega))
  rw [profile_left _ _ hm, profile_left _ _ hm, bump_odd, bump_odd, if_pos hi] at h
  by_contra hn
  rw [if_neg hn] at h
  omega

lemma solid_impossible {k : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin k)) :
    ¬ fits false (bottom A) (top B) := by
  intro h
  have hb := boundary_bound h (4 * k + 2) le_rfl (Or.inl rfl)
  rw [profile_right _ _ (show 2 * k ≤ 4 * k + 2 by omega),
    profile_right _ _ (show 2 * k ≤ 4 * k + 2 by omega)] at hb
  simp [show ¬ 4 * k + 2 ≤ 2 * k + 3 by omega] at hb

def rawFits {k : ℕ} (hole : Bool) (a b : Word k) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ f : Vertex k → Fin 3,
    ((∀ x : Side k, f (x, 0) = a x ∧ f (x, Fin.last (4 * k + 2)) = b x) ∧
      (∀ y ∈ (Finset.univ : Finset (Side k)).filter (fun y => y.val % 2 = 0),
        f (0, y) = color (y.val : ℤ))) ∧
    ∀ p q : Vertex k, (keep hole p ∧ keep hole q ∧ adjacent p q) → f p ≠ f q

lemma rawFits_iff {k : ℕ} (hole : Bool) (a b : Word k) :
    rawFits hole a b ↔ fits hole a b := by
  simp only [rawFits, fits, Finset.mem_filter, Finset.mem_univ, true_and]

lemma accepts {k : ℕ} (A B : Finset (Fin k)) :
    rawFits true (bottom A) (top B) ↔ B ⊆ A :=
  (rawFits_iff _ _ _).trans ⟨subset_of_fits, fits_of_subset⟩

lemma rejects {k : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin k)) :
    ¬ rawFits false (bottom A) (top B) :=
  fun he => solid_impossible hk A B ((rawFits_iff _ _ _).mp he)


lemma rectangle_bound {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (L R : Fin t → Word k → Prop)
    (h : ∀ a b, rawFits true a b ↔ rawFits false a b ∨ ∃ j, L j a ∧ R j b) :
    2 ^ k ≤ t := by
  classical
  have hd (A : Finset (Fin k)) : ∃ j, L j (bottom A) ∧ R j (top A) :=
    ((h _ _).mp ((accepts A A).mpr (fun _ hi => hi))).resolve_left (rejects hk A A)
  choose index hindex using hd
  have hinj : Function.Injective index := by
    intro A B he
    have hBA : B ⊆ A := (accepts A B).mp ((h _ _).mpr
      (Or.inr ⟨index A, (hindex A).1, he.symm ▸ (hindex B).2⟩))
    have hAB : A ⊆ B := (accepts B A).mp ((h _ _).mpr
      (Or.inr ⟨index B, (hindex B).1, he ▸ (hindex A).2⟩))
    exact Finset.Subset.antisymm hAB hBA
  simpa only [Fintype.card_finset, Fintype.card_fin] using
    Fintype.card_le_of_injective index hinj

lemma field_bound {k : ℕ} {F : Type} [Field F] (t : ℕ) (L R : Fin t → Word k → F)
    (h : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      ∀ A B : Finset (Fin k), (if B ⊆ A then (1 : F) else 0) =
        ∑ j : Fin t, L j (bottom A) * R j (top B)) :
    2 ^ k ≤ t := by
  classical
  have hind : LinearIndependent F (fun B : Finset (Fin k) => fun j : Fin t => R j (top B)) := by
    rw [linearIndependent_iff']
    intro s g hg
    have hcoord (j : Fin t) : (∑ B ∈ s, g B * R j (top B)) = 0 := by
      have hj := congrFun hg j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj
    have hsum (A : Finset (Fin k)) : (∑ B ∈ s, g B * (if B ⊆ A then (1 : F) else 0)) = 0 := by
      calc
        _ = ∑ B ∈ s, ∑ j : Fin t, L j (bottom A) * (g B * R j (top B)) := by
          apply Finset.sum_congr rfl
          intro B _
          have hab : (if B ⊆ A then (1 : F) else 0) = ∑ j : Fin t, L j (bottom A) * R j (top B) := by
            by_cases hb : B ⊆ A <;> simpa only [hb, if_true, if_false] using h A B
          rw [hab, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_left_comm]
        _ = ∑ j : Fin t, L j (bottom A) * (∑ B ∈ s, g B * R j (top B)) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 0 := by simp [hcoord]
    have hz (n : ℕ) : ∀ A : Finset (Fin k), A.card = n → A ∈ s → g A = 0 := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro A hn hm
        have hsingle : (∑ B ∈ s, g B * (if B ⊆ A then (1 : F) else 0)) = g A := by
          rw [Finset.sum_eq_single A]
          · simp
          · intro B hB hnBA
            by_cases hb : B ⊆ A
            · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hb, hnBA⟩)
              rw [hn] at hlt
              simp [ih B.card hlt B rfl hB]
            · simp [hb]
          · exact fun ha => (ha hm).elim
        exact hsingle.symm.trans (hsum A)
    exact fun A ha => hz A.card A rfl ha
  have hc := hind.fintype_card_le_finrank
  simpa only [Module.finrank_pi, Fintype.card_finset, Fintype.card_fin] using hc

end PEqualNP.Outside.L_lib_2255

theorem PEqualNP.Outside.L_lib_2255 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat, 1 ≤ k →
  let D := 4*k+2
  let c := 2*k+1
  let J := Fin (D+1)
  let W := J → Fin 3
  let V := J × J
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  let adj := fun (p q : V) =>
    (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
  let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
  let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
  let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
    (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
    ∀ y ∈ S, f (0,y) = ink (y.val : Int)
  let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
  let S := (Finset.univ : Finset J).filter (fun y => y.val % 2 = 0)
  let gain := fun (a b : W) => fits true S a b ∧ ¬ fits false S a b
  (∀ (t : Nat) (L R : Fin t → W → Prop),
    (∀ a b : W, fits true S a b ↔ fits false S a b ∨ ∃ j, L j a ∧ R j b) → 2^k ≤ t) ∧
  (∀ (F : Type) [Field F] (t : Nat) (L R : Fin t → W → F),
    (∀ a b : W, (if gain a b then (1 : F) else 0) =
      ∑ j : Fin t, L j a * R j b) → 2^k ≤ t) := by
  classical
  intro k hk
  constructor
  · exact PEqualNP.Outside.L_lib_2255.rectangle_bound hk
  · intro F _ t L R h
    apply PEqualNP.Outside.L_lib_2255.field_bound t L R
    intro A B
    let a := PEqualNP.Outside.L_lib_2255.bottom A
    let b := PEqualNP.Outside.L_lib_2255.top B
    have hs := h a b
    change @ite F (PEqualNP.Outside.L_lib_2255.rawFits true a b ∧
      ¬ PEqualNP.Outside.L_lib_2255.rawFits false a b) (Classical.propDecidable _) 1 0 = _ at hs
    have hr := PEqualNP.Outside.L_lib_2255.rejects hk A B
    have he := PEqualNP.Outside.L_lib_2255.accepts A B
    change (PEqualNP.Outside.L_lib_2255.rawFits true a b ↔ B ⊆ A) at he
    change (¬ PEqualNP.Outside.L_lib_2255.rawFits false a b) at hr
    by_cases hb : B ⊆ A
    · have hg : PEqualNP.Outside.L_lib_2255.rawFits true a b ∧
          ¬ PEqualNP.Outside.L_lib_2255.rawFits false a b := ⟨he.mpr hb, hr⟩
      rw [if_pos hg] at hs
      simpa only [if_pos hb] using hs
    · have hg : ¬ (PEqualNP.Outside.L_lib_2255.rawFits true a b ∧
          ¬ PEqualNP.Outside.L_lib_2255.rawFits false a b) := fun hh => hb (he.mp hh.1)
      rw [if_neg hg] at hs
      simpa only [if_neg hb] using hs
