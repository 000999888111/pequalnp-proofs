import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1783

open scoped BigOperators

def Adj {n m : Nat} (src dst : Fin m → Fin (n + 1)) (u v : Fin (n + 1)) : Prop :=
  ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

def Proper {n m : Nat} (src dst : Fin m → Fin (n + 1)) (f : Fin (n + 1) → Fin 3) : Prop :=
  ∀ e, f (src e) ≠ f (dst e)

def Circ {n m : Nat} (src dst : Fin m → Fin (n + 1)) (d : Fin m → Int) : Prop :=
  ∀ v : Fin (n + 1),
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)

def Step {n m : Nat} (src dst : Fin m → Fin (n + 1)) (f : Fin (n + 1) → Fin 3) (e : Fin m) : Int :=
  if ((f (src e)).val + 1) % 3 = (f (dst e)).val then 1 else -1

def shiftColor (c : Fin 3) (r : Nat) : Fin 3 :=
  ⟨(c.val + 2 * r) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩

lemma step_spec_of_proper (a b : Fin 3) (hne : a ≠ b) :
    let s : Int := if (a.val + 1) % 3 = b.val then 1 else -1
    (s = 1 ∨ s = -1) ∧ ((b.val : Int) - (a.val : Int)) % 3 = s % 3 := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma step_eq_one_iff (a b : Fin 3) :
    (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = 1 ↔ b = a + 1 := by
  fin_cases a <;> fin_cases b <;> decide

lemma step_eq_neg_one_iff (a b : Fin 3) (hne : a ≠ b) :
    (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = -1 ↔ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma shiftColor_eq_of_mod3 (c b : Fin 3) (r : Nat)
    (h : ((b.val : Int) - (c.val : Int)) % 3 = (2 * (r : Int)) % 3) :
    b = shiftColor c r := by
  apply Fin.ext
  dsimp [shiftColor]
  have hb : b.val < 3 := b.isLt
  have hc : c.val < 3 := c.isLt
  omega

def IsWalk {n m : Nat} (src dst : Fin m → Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → List (Fin m × Bool) → Prop
  | x, y, [] => x = y
  | x, y, (e, true) :: w => src e = x ∧ IsWalk src dst (dst e) y w
  | x, y, (e, false) :: w => dst e = x ∧ IsWalk src dst (src e) y w

def walkVec {m : Nat} : List (Fin m × Bool) → Fin m → Int
  | [], _ => 0
  | (e', true) :: w, e => (if e' = e then 1 else 0) + walkVec w e
  | (e', false) :: w, e => (if e' = e then -1 else 0) + walkVec w e

def walkVal {m : Nat} (δ : Fin m → Int) : List (Fin m × Bool) → Int
  | [] => 0
  | (e, true) :: w => δ e + walkVal δ w
  | (e, false) :: w => -δ e + walkVal δ w

def revWalk {m : Nat} : List (Fin m × Bool) → List (Fin m × Bool)
  | [] => []
  | (e, b) :: w => revWalk w ++ [(e, !b)]

lemma walkVal_eq_sum {m : Nat} (δ : Fin m → Int) (w : List (Fin m × Bool)) :
    walkVal δ w = ∑ e : Fin m, walkVec w e * δ e := by
  induction w with
  | nil => simp [walkVal, walkVec]
  | cons p w ih =>
    rcases p with ⟨e', b⟩
    cases b
    · simp only [walkVal, walkVec, ih]
      have h1 : ∑ e : Fin m, ((if e' = e then (-1 : Int) else 0) + walkVec w e) * δ e =
          (∑ e : Fin m, (if e' = e then (-1 : Int) else 0) * δ e) + ∑ e : Fin m, walkVec w e * δ e := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
      rw [h1]
      have h2 : ∑ e : Fin m, (if e' = e then (-1 : Int) else 0) * δ e = -δ e' := by
        simp [ite_mul]
      rw [h2]
    · simp only [walkVal, walkVec, ih]
      have h1 : ∑ e : Fin m, ((if e' = e then (1 : Int) else 0) + walkVec w e) * δ e =
          (∑ e : Fin m, (if e' = e then (1 : Int) else 0) * δ e) + ∑ e : Fin m, walkVec w e * δ e := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
      rw [h1]
      have h2 : ∑ e : Fin m, (if e' = e then (1 : Int) else 0) * δ e = δ e' := by
        simp [ite_mul]
      rw [h2]

lemma walk_balance {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    ∀ z : Fin (n + 1),
      (∑ e : Fin m, if src e = z then walkVec w e else 0) -
      (∑ e : Fin m, if dst e = z then walkVec w e else 0) =
      (if x = z then (1 : Int) else 0) - (if y = z then 1 else 0) := by
  induction w generalizing x with
  | nil =>
    intro z
    dsimp [IsWalk] at hw
    subst hw
    simp [walkVec]
  | cons p w ih =>
    intro z
    rcases p with ⟨e', b⟩
    cases b
    · rcases hw with ⟨hdst, hw'⟩
      have hih := ih hw' z
      have hsrc : ∑ e : Fin m, (if src e = z then walkVec ((e', false) :: w) e else 0) =
          (if src e' = z then (-1 : Int) else 0) + ∑ e : Fin m, if src e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if src e = z then walkVec ((e', false) :: w) e else 0) =
            (if e' = e then (if src e = z then (-1 : Int) else 0) else 0) +
            (if src e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : src e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1; simp
      have hdst_s : ∑ e : Fin m, (if dst e = z then walkVec ((e', false) :: w) e else 0) =
          (if dst e' = z then (-1 : Int) else 0) + ∑ e : Fin m, if dst e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if dst e = z then walkVec ((e', false) :: w) e else 0) =
            (if e' = e then (if dst e = z then (-1 : Int) else 0) else 0) +
            (if dst e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : dst e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1; simp
      rw [hsrc, hdst_s, hdst]
      by_cases h1 : src e' = z <;> by_cases h2 : x = z <;> simp [h1, h2] at hih ⊢ <;> linarith
    · rcases hw with ⟨hsrc_e, hw'⟩
      have hih := ih hw' z
      have hsrc : ∑ e : Fin m, (if src e = z then walkVec ((e', true) :: w) e else 0) =
          (if src e' = z then (1 : Int) else 0) + ∑ e : Fin m, if src e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if src e = z then walkVec ((e', true) :: w) e else 0) =
            (if e' = e then (if src e = z then (1 : Int) else 0) else 0) +
            (if src e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : src e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1; simp
      have hdst_s : ∑ e : Fin m, (if dst e = z then walkVec ((e', true) :: w) e else 0) =
          (if dst e' = z then (1 : Int) else 0) + ∑ e : Fin m, if dst e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if dst e = z then walkVec ((e', true) :: w) e else 0) =
            (if e' = e then (if dst e = z then (1 : Int) else 0) else 0) +
            (if dst e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : dst e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1; simp
      rw [hsrc, hdst_s, hsrc_e]
      by_cases h1 : dst e' = z <;> by_cases h2 : x = z <;> simp [h1, h2] at hih ⊢ <;> linarith

lemma closed_walk_circ {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x x w) :
    Circ src dst (walkVec w) := by
  intro z
  have hbal := walk_balance src dst hw z
  linarith

lemma walk_append {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y z : Fin (n + 1)} {w1 w2 : List (Fin m × Bool)}
    (h1 : IsWalk src dst x y w1) (h2 : IsWalk src dst y z w2) :
    IsWalk src dst x z (w1 ++ w2) := by
  induction w1 generalizing x with
  | nil => dsimp [IsWalk] at h1; subst h1; exact h2
  | cons p w1 ih =>
    rcases p with ⟨e, b⟩
    cases b
    · exact ⟨h1.1, ih h1.2⟩
    · exact ⟨h1.1, ih h1.2⟩

lemma walkVal_append {m : Nat} (δ : Fin m → Int) (w1 w2 : List (Fin m × Bool)) :
    walkVal δ (w1 ++ w2) = walkVal δ w1 + walkVal δ w2 := by
  induction w1 with
  | nil => simp [walkVal]
  | cons p w1 ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp [walkVal, ih] <;> ring

lemma walk_rev {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    IsWalk src dst y x (revWalk w) := by
  induction w generalizing x with
  | nil => dsimp [IsWalk] at hw; subst hw; rfl
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    cases b
    · exact walk_append src dst (ih hw.2) ⟨rfl, hw.1⟩
    · exact walk_append src dst (ih hw.2) ⟨rfl, hw.1⟩

lemma walkVal_rev {m : Nat} (δ : Fin m → Int) (w : List (Fin m × Bool)) :
    walkVal δ (revWalk w) = -walkVal δ w := by
  induction w with
  | nil => simp [revWalk, walkVal]
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp [revWalk, walkVal_append, walkVal, ih]

lemma exists_walk_of_rtg {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y : Fin (n + 1)} (hr : Relation.ReflTransGen (Adj src dst) x y) :
    ∃ w, IsWalk src dst x y w := by
  induction hr with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨w ++ [(e, true)], walk_append src dst hw ⟨h1, h2⟩⟩
    · exact ⟨w ++ [(e, false)], walk_append src dst hw ⟨h2, h1⟩⟩

lemma exists_potential {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (hconn : ∀ x : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 x)
    (δ : Fin m → Int)
    (hcirc : ∀ z, Circ src dst z → (∑ e : Fin m, z e * δ e) = 0) :
    ∃ φ : Fin (n + 1) → Int, ∀ e : Fin m, φ (dst e) - φ (src e) = δ e := by
  classical
  let W : Fin (n + 1) → List (Fin m × Bool) :=
    fun x => Classical.choose (exists_walk_of_rtg src dst (hconn x))
  have hW : ∀ x, IsWalk src dst 0 x (W x) :=
    fun x => Classical.choose_spec (exists_walk_of_rtg src dst (hconn x))
  refine ⟨fun x => walkVal δ (W x), fun e => ?_⟩
  let cw := W (src e) ++ [(e, true)] ++ revWalk (W (dst e))
  have hcw : IsWalk src dst 0 0 cw :=
    walk_append src dst (walk_append src dst (hW (src e)) ⟨rfl, rfl⟩) (walk_rev src dst (hW (dst e)))
  have hzero : walkVal δ cw = 0 := by
    rw [walkVal_eq_sum]
    exact hcirc (walkVec cw) (closed_walk_circ src dst hcw)
  simp only [cw, walkVal_append, walkVal, walkVal_rev] at hzero
  linarith

lemma sum_circ_coboundary {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (L : Fin (n + 1) → Int) (z : Fin m → Int) (hz : Circ src dst z) :
    (∑ e : Fin m, z e * (L (dst e) - L (src e))) = 0 := by
  have h1 : (∑ e : Fin m, z e * (L (dst e) - L (src e))) =
      (∑ e : Fin m, z e * L (dst e)) - (∑ e : Fin m, z e * L (src e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; ring
  rw [h1]
  have hdst : (∑ e : Fin m, z e * L (dst e)) =
      ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0) := by
    calc (∑ e : Fin m, z e * L (dst e))
        = ∑ e : Fin m, ∑ x : Fin (n + 1), if dst e = x then L x * z e else 0 := by
            apply Finset.sum_congr rfl; intro e _; simp [mul_comm]
      _ = ∑ x : Fin (n + 1), ∑ e : Fin m, if dst e = x then L x * z e else 0 := Finset.sum_comm
      _ = ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            by_cases he : dst e = x <;> simp [he]
  have hsrc : (∑ e : Fin m, z e * L (src e)) =
      ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    calc (∑ e : Fin m, z e * L (src e))
        = ∑ e : Fin m, ∑ x : Fin (n + 1), if src e = x then L x * z e else 0 := by
            apply Finset.sum_congr rfl; intro e _; simp [mul_comm]
      _ = ∑ x : Fin (n + 1), ∑ e : Fin m, if src e = x then L x * z e else 0 := Finset.sum_comm
      _ = ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            by_cases he : src e = x <;> simp [he]
  rw [hdst, hsrc]
  have heq : (∑ x : Fin (n + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0)) =
      ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    apply Finset.sum_congr rfl; intro x _; rw [hz x]
  linarith

lemma adj_symm {n m : Nat} {src dst : Fin m → Fin (n + 1)} {u v : Fin (n + 1)}
    (h : Adj src dst u v) : Adj src dst v u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

lemma rtg_symm {n m : Nat} {src dst : Fin m → Fin (n + 1)} {u v : Fin (n + 1)}
    (h : Relation.ReflTransGen (Adj src dst) u v) :
    Relation.ReflTransGen (Adj src dst) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adj_symm hstep) ih

lemma lipschitz_diameter {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (y : Fin (n + 1) → Int)
    (hlip : ∀ e : Fin m, y (dst e) ≤ y (src e) + 1 ∧ y (src e) ≤ y (dst e) + 1)
    (u v : Fin (n + 1)) : y v ≤ y u + (n : Int) := by
  classical
  let T : Nat → Finset (Fin (n + 1)) :=
    fun r => Finset.univ.filter (fun w => y w ≤ y u + (r : Int))
  have hstep_card : ∀ r : Nat, T r = Finset.univ ∨ (T r).card < (T (r + 1)).card := by
    intro r
    by_cases hall : T r = Finset.univ
    · exact Or.inl hall
    · right
      have hex : ∃ z : Fin (n + 1), z ∉ T r := by
        by_contra hno
        push Not at hno
        apply hall
        ext w; simp [hno w]
      obtain ⟨z, hz⟩ := hex
      have huv : Relation.ReflTransGen (Adj src dst) u z :=
        Relation.ReflTransGen.trans (rtg_symm (hconn u)) (hconn z)
      have hcut : ∀ {a b : Fin (n + 1)}, Relation.ReflTransGen (Adj src dst) a b →
          a ∈ T r → b ∉ T r → ∃ x w : Fin (n + 1), Adj src dst x w ∧ x ∈ T r ∧ w ∉ T r := by
        intro a b hab
        induction hab with
        | refl => intro ha hb; exact (hb ha).elim
        | @tail c d _ hcd ih =>
          intro ha hd
          by_cases hc : c ∈ T r
          · exact ⟨c, d, hcd, hc, hd⟩
          · exact ih ha hc
      have hu_mem : u ∈ T r := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
      obtain ⟨x, w, hxw, hxT, hwT⟩ := hcut huv hu_mem hz
      have hx_le : y x ≤ y u + (r : Int) := (Finset.mem_filter.mp hxT).2
      have hw_le : y w ≤ y x + 1 := by
        rcases hxw with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rw [← h1, ← h2]; exact (hlip e).1
        · rw [← h1, ← h2]; exact (hlip e).2
      have hw_next : w ∈ T (r + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      have hsub : T r ⊆ T (r + 1) := by
        intro t ht
        have := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hwT (heq ▸ hw_next)⟩)
  have hind : ∀ r : Nat, T r = Finset.univ ∨ r + 1 ≤ (T r).card := by
    intro r
    induction r with
    | zero =>
      right
      have hu0 : u ∈ T 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
      exact Finset.card_pos.mpr ⟨u, hu0⟩
    | succ r ih =>
      rcases ih with hall | hcard
      · left
        ext w; simp only [Finset.mem_univ, iff_true]
        have hw : w ∈ T r := by rw [hall]; exact Finset.mem_univ w
        have := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      · rcases hstep_card r with hall | hlt
        · left
          ext w; simp only [Finset.mem_univ, iff_true]
          have hw : w ∈ T r := by rw [hall]; exact Finset.mem_univ w
          have := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
        · right; omega
  have hTn : T n = Finset.univ := by
    rcases hind n with hall | hcard
    · exact hall
    · exact Finset.eq_univ_of_card (T n) (by
        have hle : (T n).card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ _
        rw [Finset.card_univ] at hle
        rw [Fintype.card_fin] at hle ⊢
        omega)
  have hv : v ∈ T n := by rw [hTn]; exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

def ValidPot {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (g : Fin (n + 1) → Fin 3) (A : Fin (n + 1) → Fin 3 → Bool)
    (y : Fin (n + 1) → Fin (n + 3)) : Prop :=
  (∀ v, A v (shiftColor (g v) (y v).val) = true) ∧
  ∀ e : Fin m,
    (Step src dst g e = 1 → (y (dst e)).val ≤ (y (src e)).val ∧ (y (src e)).val ≤ (y (dst e)).val + 1) ∧
    (Step src dst g e = -1 → (y (src e)).val ≤ (y (dst e)).val ∧ (y (dst e)).val ≤ (y (src e)).val + 1)

lemma validPot_min {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    {y1 y2 : Fin (n + 1) → Fin (n + 3)}
    (h1 : ValidPot src dst g A y1) (h2 : ValidPot src dst g A y2) :
    ValidPot src dst g A (fun v => min (y1 v) (y2 v)) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only
    rcases min_choice (y1 v) (y2 v) with hm | hm <;> rw [hm]
    · exact h1.1 v
    · exact h2.1 v
  · dsimp only
    have a1 := (h1.2 e).1 hs
    have a2 := (h2.2 e).1 hs
    have hm1 : (min (y1 (dst e)) (y2 (dst e))).val = min (y1 (dst e)).val (y2 (dst e)).val :=
      Fin.val_min _ _
    have hm2 : (min (y1 (src e)) (y2 (src e))).val = min (y1 (src e)).val (y2 (src e)).val :=
      Fin.val_min _ _
    rw [hm1, hm2]; omega
  · dsimp only
    have a1 := (h1.2 e).2 hs
    have a2 := (h2.2 e).2 hs
    have hm1 : (min (y1 (dst e)) (y2 (dst e))).val = min (y1 (dst e)).val (y2 (dst e)).val :=
      Fin.val_min _ _
    have hm2 : (min (y1 (src e)) (y2 (src e))).val = min (y1 (src e)).val (y2 (src e)).val :=
      Fin.val_min _ _
    rw [hm1, hm2]; omega

lemma validPot_max {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    {y1 y2 : Fin (n + 1) → Fin (n + 3)}
    (h1 : ValidPot src dst g A y1) (h2 : ValidPot src dst g A y2) :
    ValidPot src dst g A (fun v => max (y1 v) (y2 v)) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only
    rcases max_choice (y1 v) (y2 v) with hm | hm <;> rw [hm]
    · exact h1.1 v
    · exact h2.1 v
  · dsimp only
    have a1 := (h1.2 e).1 hs
    have a2 := (h2.2 e).1 hs
    have hm1 : (max (y1 (dst e)) (y2 (dst e))).val = max (y1 (dst e)).val (y2 (dst e)).val :=
      Fin.val_max _ _
    have hm2 : (max (y1 (src e)) (y2 (src e))).val = max (y1 (src e)).val (y2 (src e)).val :=
      Fin.val_max _ _
    rw [hm1, hm2]; omega
  · dsimp only
    have a1 := (h1.2 e).2 hs
    have a2 := (h2.2 e).2 hs
    have hm1 : (max (y1 (dst e)) (y2 (dst e))).val = max (y1 (dst e)).val (y2 (dst e)).val :=
      Fin.val_max _ _
    have hm2 : (max (y1 (src e)) (y2 (src e))).val = max (y1 (src e)).val (y2 (src e)).val :=
      Fin.val_max _ _
    rw [hm1, hm2]; omega

lemma shiftColor_step_aux (c : Fin 3) (r : Nat) :
    shiftColor (c + 1) r = shiftColor c r + 1 ∧
    shiftColor (c + 1) r = shiftColor c (r + 1) + 2 ∧
    shiftColor (c + 2) r = shiftColor c r + 2 ∧
    shiftColor (c + 2) (r + 1) = shiftColor c r + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply Fin.ext
    dsimp [shiftColor]
    fin_cases c <;> simp only [Fin.val_add] <;> omega)

lemma validPot_to_coloring {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (hg_prop : Proper src dst g)
    {y : Fin (n + 1) → Fin (n + 3)} (hy : ValidPot src dst g A y) :
    let f := fun v => shiftColor (g v) (y v).val
    Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
      ∀ d, Circ src dst d → (∑ e : Fin m, d e * Step src dst f e) = ∑ e : Fin m, d e * Step src dst g e := by
  intro f
  have hedge : ∀ e : Fin m, f (src e) ≠ f (dst e) ∧
      Step src dst f e - Step src dst g e = 2 * ((y (dst e)).val : Int) - 2 * ((y (src e)).val : Int) := by
    intro e
    have hsp := step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)
    rcases hsp.1 with hs1 | hs2
    · have hs1' : Step src dst g e = 1 := hs1
      have hbd := (hy.2 e).1 hs1'
      have hdst0 : g (dst e) = g (src e) + 1 := (step_eq_one_iff _ _).mp hs1
      have hdiff : (y (dst e)).val = (y (src e)).val ∨ (y (src e)).val = (y (dst e)).val + 1 := by omega
      rcases hdiff with hd | hd
      · have hfeq : f (dst e) = f (src e) + 1 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColor_step_aux (g (src e)) (y (src e)).val).1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = 1 := (step_eq_one_iff _ _).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs1', hd]; omega⟩
      · have hfeq : f (dst e) = f (src e) + 2 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColor_step_aux (g (src e)) (y (dst e)).val).2.1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = -1 := (step_eq_neg_one_iff _ _ hne).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs1', hd]; omega⟩
    · have hs2' : Step src dst g e = -1 := hs2
      have hbd := (hy.2 e).2 hs2'
      have hdst0 : g (dst e) = g (src e) + 2 := (step_eq_neg_one_iff _ _ (hg_prop e)).mp hs2
      have hdiff : (y (dst e)).val = (y (src e)).val ∨ (y (dst e)).val = (y (src e)).val + 1 := by omega
      rcases hdiff with hd | hd
      · have hfeq : f (dst e) = f (src e) + 2 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColor_step_aux (g (src e)) (y (src e)).val).2.2.1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = -1 := (step_eq_neg_one_iff _ _ hne).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs2', hd]; omega⟩
      · have hfeq : f (dst e) = f (src e) + 1 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColor_step_aux (g (src e)) (y (src e)).val).2.2.2
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = 1 := (step_eq_one_iff _ _).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs2', hd]; omega⟩
  refine ⟨fun e => (hedge e).1, hy.1, fun d hd => ?_⟩
  have hsub : (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e) = 0 := by
    calc (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e)
        = ∑ e : Fin m, d e * (Step src dst f e - Step src dst g e) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ e : Fin m, d e * ((2 * ((y (dst e)).val : Int)) - (2 * ((y (src e)).val : Int))) := by
            apply Finset.sum_congr rfl; intro e _; rw [(hedge e).2]
      _ = 0 := sum_circ_coboundary src dst (fun v => 2 * ((y v).val : Int)) d hd
  linarith

lemma coloring_to_validPot {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g f : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (hg_prop : Proper src dst g)
    (hf_prop : Proper src dst f)
    (hf_A : ∀ v, A v (f v) = true)
    (hf_wind : ∀ d, Circ src dst d → (∑ e : Fin m, d e * Step src dst f e) = ∑ e : Fin m, d e * Step src dst g e) :
    ∃ y : Fin (n + 1) → Fin (n + 3), ValidPot src dst g A y ∧
      ∀ v, f v = shiftColor (g v) (y v).val := by
  have hcirc : ∀ d, Circ src dst d → (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) = 0 := by
    intro d hd
    have h1 : (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) =
        (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [h1, hf_wind d hd, sub_self]
  obtain ⟨φ, hφ⟩ := exists_potential src dst hconn (fun e => Step src dst f e - Step src dst g e) hcirc
  let K : Int := ((f 0).val : Int) - ((g 0).val : Int) - φ 0
  have hmod3 : ∀ v : Fin (n + 1), ((f v).val - (g v).val : Int) % 3 = (φ v + K) % 3 := by
    intro v
    have hr := hconn v
    induction hr with
    | refl => dsimp [K]; ring_nf
    | @tail w z _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).2
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)).2
        have he := hφ e; dsimp [Step] at he
        rw [h1, h2] at hsf hsg he; omega
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).2
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)).2
        have he := hφ e; dsimp [Step] at he
        rw [h1, h2] at hsf hsg he; omega
  have hpar : ∀ v : Fin (n + 1), (φ v + K) % 2 = (φ 0 + K) % 2 := by
    intro v
    have hr := hconn v
    induction hr with
    | refl => rfl
    | @tail w z _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).1
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)).1
        have he := hφ e; dsimp [Step] at he
        rw [h1, h2] at he
        rcases hsf with hsf | hsf <;> rcases hsg with hsg | hsg <;> omega
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).1
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)).1
        have he := hφ e; dsimp [Step] at he
        rw [h1, h2] at he
        rcases hsf with hsf | hsf <;> rcases hsg with hsg | hsg <;> omega
  let shift : Int := if (φ 0 + K) % 2 = 0 then 0 else 3
  let L : Fin (n + 1) → Int := fun v => φ v + K + shift
  have hL_even : ∀ v, L v % 2 = 0 := by
    intro v; have hp := hpar v; dsimp [L, shift]; split_ifs <;> omega
  let z : Fin (n + 1) → Int := fun v => L v / 2
  have hz_eq : ∀ v, 2 * z v = L v := by
    intro v; have he := hL_even v; dsimp [z]; omega
  have hz_diff : ∀ e : Fin m, 2 * (z (dst e) - z (src e)) = Step src dst f e - Step src dst g e := by
    intro e
    have h1 := hz_eq (dst e)
    have h2 := hz_eq (src e)
    have he := hφ e
    dsimp [L] at h1 h2
    linarith
  have hz_lip : ∀ e : Fin m, z (dst e) ≤ z (src e) + 1 ∧ z (src e) ≤ z (dst e) + 1 := by
    intro e
    have hd := hz_diff e
    dsimp [Step] at hd
    have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).1
    have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg_prop e)).1
    rcases hsf with hsf | hsf <;> rcases hsg with hsg | hsg <;> omega
  obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) z ⟨0, Finset.mem_univ 0⟩
  have hu_all : ∀ v, z u ≤ z v ∧ z v ≤ z u + (n : Int) :=
    fun v => ⟨hu_min v (Finset.mem_univ v), lipschitz_diameter hconn z hz_lip u v⟩
  let q : Int := z u / 3
  let y : Fin (n + 1) → Fin (n + 3) := fun v =>
    ⟨(z v - 3 * q).toNat, by have := hu_all v; dsimp [q]; omega⟩
  have hy_val : ∀ v, ((y v).val : Int) = z v - 3 * q := by
    intro v; have := hu_all v; dsimp [y, q]; omega
  have hy_col : ∀ v, f v = shiftColor (g v) (y v).val := by
    intro v
    apply shiftColor_eq_of_mod3
    have hm := hmod3 v
    have h2 := hz_eq v
    have hv := hy_val v
    dsimp [L, shift] at h2
    split_ifs at h2 <;> omega
  refine ⟨y, ⟨fun v => by rw [← hy_col v]; exact hf_A v, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩, hy_col⟩
  · have hd := hz_diff e
    have h1 := hy_val (dst e)
    have h2 := hy_val (src e)
    dsimp [Step] at hd hs
    have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).1
    rcases hsf with hsf | hsf <;> omega
  · have hd := hz_diff e
    have h1 := hy_val (dst e)
    have h2 := hy_val (src e)
    dsimp [Step] at hd hs
    have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf_prop e)).1
    rcases hsf with hsf | hsf <;> omega

lemma closed_finMin {V : Type*} {R : Nat} {P : (V → Fin R) → Prop}
    (hmin : ∀ y1 y2, P y1 → P y2 → P (fun v => min (y1 v) (y2 v)))
    {k : Nat} (hk : 0 < k) (ys : Fin k → V → Fin R) (hP : ∀ j, P (ys j)) :
    ∃ u : V → Fin R, P u ∧ (∀ j v, u v ≤ ys j v) ∧
      ∀ v (c : Fin R), (∀ j, c ≤ ys j v) → c ≤ u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ys 0, hP 0, fun j v => by rw [Fin.eq_zero j], fun v c hc => hc 0⟩
    | succ k' =>
      obtain ⟨u_tail, huP, hu_le, hu_ge⟩ :=
        ih (Nat.succ_pos k') (fun j => ys j.succ) (fun j => hP j.succ)
      refine ⟨fun v => min (ys 0 v) (u_tail v), hmin _ _ (hP 0) huP, ?_, ?_⟩
      · intro j v
        refine Fin.cases ?_ ?_ j
        · exact min_le_left _ _
        · intro j'; exact (min_le_right _ _).trans (hu_le j' v)
      · intro v c hc
        exact le_min (hc 0) (hu_ge v c (fun j' => hc j'.succ))

lemma closed_finMax {V : Type*} {R : Nat} {P : (V → Fin R) → Prop}
    (hmax : ∀ y1 y2, P y1 → P y2 → P (fun v => max (y1 v) (y2 v)))
    {k : Nat} (hk : 0 < k) (ys : Fin k → V → Fin R) (hP : ∀ j, P (ys j)) :
    ∃ u : V → Fin R, P u ∧ (∀ j v, ys j v ≤ u v) ∧
      ∀ v (c : Fin R), (∀ j, ys j v ≤ c) → u v ≤ c := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ys 0, hP 0, fun j v => by rw [Fin.eq_zero j], fun v c hc => hc 0⟩
    | succ k' =>
      obtain ⟨u_tail, huP, hu_ge, hu_le⟩ :=
        ih (Nat.succ_pos k') (fun j => ys j.succ) (fun j => hP j.succ)
      refine ⟨fun v => max (ys 0 v) (u_tail v), hmax _ _ (hP 0) huP, ?_, ?_⟩
      · intro j v
        refine Fin.cases ?_ ?_ j
        · exact le_max_left _ _
        · intro j'; exact (hu_ge j' v).trans (le_max_right _ _)
      · intro v c hc
        exact max_le (hc 0) (hu_le v c (fun j' => hc j'.succ))

lemma birkhoff_proj {n m k : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (port : Fin k → Fin (n + 1))
    (hne : ∃ y : Fin (n + 1) → Fin (n + 3), ValidPot src dst g A y)
    (x : Fin k → Fin (n + 3)) :
    (∃ y : Fin (n + 1) → Fin (n + 3), ValidPot src dst g A y ∧ ∀ i : Fin k, y (port i) = x i) ↔
    ∀ i j : Fin k, ∃ y : Fin (n + 1) → Fin (n + 3), ValidPot src dst g A y ∧
      x i ≤ y (port i) ∧ y (port j) ≤ x j := by
  classical
  constructor
  · rintro ⟨y, hy, hxy⟩ i j
    exact ⟨y, hy, le_of_eq (hxy i).symm, le_of_eq (hxy j)⟩
  · intro hpair
    by_cases hk : k = 0
    · subst hk
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, fun i => i.elim0⟩
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      let yij : Fin k → Fin k → Fin (n + 1) → Fin (n + 3) :=
        fun i j => Classical.choose (hpair i j)
      have hyij_spec : ∀ i j, ValidPot src dst g A (yij i j) ∧
          x i ≤ yij i j (port i) ∧ yij i j (port j) ≤ x j :=
        fun i j => Classical.choose_spec (hpair i j)
      have hex_ui : ∀ i : Fin k, ∃ u : Fin (n + 1) → Fin (n + 3),
          ValidPot src dst g A u ∧ x i ≤ u (port i) ∧ ∀ j : Fin k, u (port j) ≤ x j := by
        intro i
        obtain ⟨u, huP, hu_le, hu_ge⟩ :=
          closed_finMin (fun _ _ => validPot_min) hk_pos (fun j => yij i j) (fun j => (hyij_spec i j).1)
        refine ⟨u, huP, ?_, fun j => (hu_le j (port j)).trans (hyij_spec i j).2.2⟩
        exact hu_ge (port i) (x i) (fun j => (hyij_spec i j).2.1)
      let ui : Fin k → Fin (n + 1) → Fin (n + 3) := fun i => Classical.choose (hex_ui i)
      have hui_spec : ∀ i, ValidPot src dst g A (ui i) ∧ x i ≤ ui i (port i) ∧ ∀ j, ui i (port j) ≤ x j :=
        fun i => Classical.choose_spec (hex_ui i)
      obtain ⟨y, hyP, hy_ge, hy_le⟩ :=
        closed_finMax (fun _ _ => validPot_max) hk_pos ui (fun i => (hui_spec i).1)
      refine ⟨y, hyP, fun j => le_antisymm ?_ ?_⟩
      · exact hy_le (port j) (x j) (fun i => (hui_spec i).2.2 j)
      · exact (hui_spec j).2.1.trans (hy_ge j (port j))

lemma staircase_bits {R : Nat} (φ : Fin R → Nat)
    (hmono : ∀ a b : Fin R, a.val ≤ b.val → φ a ≤ φ b)
    (hleR : ∀ a : Fin R, φ a ≤ R) :
    let bits : Fin (2 * R) → Bool := fun h => decide (∃ a : Fin R, a.val + φ a = h.val)
    (Finset.univ.filter (fun h => bits h = true)).card = R ∧
    ∀ a b : Fin R,
      (φ a ≤ b.val ↔
        ∃ t : Fin (2 * R + 1),
          a.val < (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true)).card ∧
          (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false)).card ≤ b.val) := by
  classical
  intro bits
  let pos : Fin R → Fin (2 * R) := fun a => ⟨a.val + φ a, by have := hleR a; omega⟩
  have hpos_strict : ∀ a b : Fin R, a.val < b.val → (pos a).val < (pos b).val := by
    intro a b hab
    have hm := hmono a b (le_of_lt hab)
    dsimp [pos]; omega
  have hpos_inj : Function.Injective pos := by
    intro a b h
    have hv : (pos a).val = (pos b).val := congrArg Fin.val h
    by_contra hne
    rcases lt_or_gt_of_ne (fun hval => hne (Fin.ext hval)) with hlt | hgt
    · have := hpos_strict a b hlt; omega
    · have := hpos_strict b a hgt; omega
  have hbits_iff : ∀ h : Fin (2 * R), bits h = true ↔ ∃ a : Fin R, pos a = h := by
    intro h
    simp only [bits, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, Fin.ext ha⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  have hcard_true : (Finset.univ.filter (fun h : Fin (2 * R) => bits h = true)).card = R := by
    have hbij : (Finset.univ.filter (fun h : Fin (2 * R) => bits h = true)).card =
        (Finset.univ : Finset (Fin R)).card := by
      symm
      refine Finset.card_bij (fun a _ => pos a) ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbits_iff _).mpr ⟨a, rfl⟩⟩
      · intro a1 _ a2 _ h; exact hpos_inj h
      · intro h hh
        obtain ⟨a, ha⟩ := (hbits_iff h).mp (Finset.mem_filter.mp hh).2
        exact ⟨a, Finset.mem_univ a, ha⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hT_eq : ∀ t : Fin (2 * R + 1),
      (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true)).card =
      (Finset.univ.filter (fun a : Fin R => (pos a).val < t.val)).card := by
    intro t
    symm
    refine Finset.card_bij (fun a _ => pos a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2, (hbits_iff _).mpr ⟨a, rfl⟩⟩
    · intro a1 _ a2 _ h; exact hpos_inj h
    · intro h hh
      have hh' := (Finset.mem_filter.mp hh).2
      obtain ⟨a, rfl⟩ := (hbits_iff h).mp hh'.2
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'.1⟩, rfl⟩
  have hTF_sum : ∀ t : Fin (2 * R + 1),
      (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true)).card +
      (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false)).card = t.val := by
    intro t
    have hdisj : Disjoint
        (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true))
        (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false)) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      have b1 := (Finset.mem_filter.mp h1).2.2
      have b2 := (Finset.mem_filter.mp h2).2.2
      rw [b1] at b2; exact Bool.noConfusion b2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true) ∪
        Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false) =
        Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val) := by
      ext h
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases bits h <;> simp
    rw [hunion]
    have hbij : (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val)).card =
        (Finset.univ : Finset (Fin t.val)).card := by
      refine Finset.card_bij (fun (h : Fin (2 * R)) hh => (⟨h.val, (Finset.mem_filter.mp hh).2⟩ : Fin t.val)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro h1 _ h2 _ heq; exact Fin.ext (congrArg (fun x : Fin t.val => x.val) heq)
      · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hprefix_card : ∀ (t : Fin (2 * R + 1)) (a : Fin R),
      (pos a).val < t.val → a.val + 1 ≤ (Finset.univ.filter (fun x : Fin R => (pos x).val < t.val)).card := by
    intro t a ha
    have hsub : Finset.univ.filter (fun x : Fin R => x.val ≤ a.val) ⊆
        Finset.univ.filter (fun x : Fin R => (pos x).val < t.val) := by
      intro x hx
      have hxa : x.val ≤ a.val := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases heq : x.val = a.val
      · have : x = a := Fin.ext heq; rw [this]; exact ha
      · exact (hpos_strict x a (by omega)).trans ha
    have hcard_le : (Finset.univ.filter (fun x : Fin R => x.val ≤ a.val)).card = a.val + 1 := by
      have hbij : (Finset.univ.filter (fun x : Fin R => x.val ≤ a.val)).card =
          (Finset.univ : Finset (Fin (a.val + 1))).card := by
        refine Finset.card_bij (fun (x : Fin R) hx => (⟨x.val, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin (a.val + 1))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (fun x : Fin (a.val + 1) => x.val) heq)
        · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    exact hcard_le ▸ Finset.card_le_card hsub
  have hprefix_mem : ∀ (t : Fin (2 * R + 1)) (k : Nat) (hk : k < R),
      k < (Finset.univ.filter (fun x : Fin R => (pos x).val < t.val)).card → (pos ⟨k, hk⟩).val < t.val := by
    intro t k hk hlt
    by_contra hge
    have hsub : Finset.univ.filter (fun x : Fin R => (pos x).val < t.val) ⊆
        Finset.univ.filter (fun x : Fin R => x.val < k) := by
      intro x hx
      have hxt := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hxge
      by_cases heq : x.val = k
      · have : x = ⟨k, hk⟩ := Fin.ext heq; rw [this] at hxt; exact hge hxt
      · have := hpos_strict ⟨k, hk⟩ x (by dsimp; omega); omega
    have hcard_k : (Finset.univ.filter (fun x : Fin R => x.val < k)).card = k := by
      have hbij : (Finset.univ.filter (fun x : Fin R => x.val < k)).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun (x : Fin R) hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 _ x2 _ heq; exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
        · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub
    omega
  refine ⟨hcard_true, fun a b => ⟨?_, ?_⟩⟩
  · intro hφ
    let t : Fin (2 * R + 1) := ⟨(pos a).val + 1, by omega⟩
    have ht_val : t.val = a.val + φ a + 1 := rfl
    refine ⟨t, ?_, ?_⟩
    · rw [hT_eq t]
      have hge := hprefix_card t a (by dsimp [t]; omega)
      omega
    · have hsum : (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = true)).card +
          (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false)).card =
          a.val + φ a + 1 := (hTF_sum t).trans ht_val
      have hge := hprefix_card t a (by dsimp [t]; omega)
      rw [← hT_eq t] at hge
      omega
  · rintro ⟨t, hlt, hfle⟩
    rw [hT_eq t] at hlt
    set T := (Finset.univ.filter (fun x : Fin R => (pos x).val < t.val)).card
    have hT_le : T ≤ R := by
      have := Finset.card_le_univ (Finset.univ.filter (fun x : Fin R => (pos x).val < t.val))
      simpa using this
    have hT_pos : 0 < T := by omega
    let astar : Fin R := ⟨T - 1, by omega⟩
    have hastar_lt : astar.val + φ astar < t.val := hprefix_mem t (T - 1) (by omega) (by omega)
    have hastar_val : astar.val = T - 1 := rfl
    have hsum := hTF_sum t
    rw [hT_eq t] at hsum
    change T + (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits h = false)).card = t.val at hsum
    have hmono_a : φ a ≤ φ astar := hmono a astar (by rw [hastar_val]; omega)
    omega

lemma main_helper (n m k : Nat) (src dst : Fin m → Fin (n + 1)) (port : Fin k → Fin (n + 1))
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (g : Fin (n + 1) → Fin 3) (hg : Proper src dst g) (A : Fin (n + 1) → Fin 3 → Bool) :
    let R := n + 3
    ∃ (base : Bool) (bits : Fin k → Fin k → Fin (2 * R) → Bool),
      (∀ i j, (Finset.univ.filter (fun t => bits i j t = true)).card = R) ∧
      ∀ Q : Fin k → Fin 3 → Bool,
        (∃ f : Fin (n + 1) → Fin 3, Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          (∀ d, Circ src dst d → (∑ e : Fin m, d e * Step src dst f e) = ∑ e : Fin m, d e * Step src dst g e) ∧
          ∀ i, Q i (f (port i)) = true) ↔
        base = true ∧ ∃ x : Fin k → Fin R,
          (∀ i, Q i (shiftColor (g (port i)) (x i).val) = true) ∧
          ∀ i j, ∃ t : Fin (2 * R + 1),
            (x i).val < (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits i j h = true)).card ∧
            (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits i j h = false)).card ≤ (x j).val := by
  classical
  intro R
  by_cases hne : ∃ y : Fin (n + 1) → Fin R, ValidPot src dst g A y
  · let Sset (i j : Fin k) (a : Fin R) : Finset Nat :=
      (Finset.univ.filter (fun y : Fin (n + 1) → Fin R => ValidPot src dst g A y ∧ a ≤ y (port i))).image
        (fun y => (y (port j)).val)
    let φ (i j : Fin k) (a : Fin R) : Nat :=
      if h : (Sset i j a).Nonempty then (Sset i j a).min' h else R
    have hφ_leR : ∀ i j a, φ i j a ≤ R := by
      intro i j a
      dsimp [φ]
      split_ifs with h
      · have hmem := Finset.min'_mem (Sset i j a) h
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        rw [← hy]; exact le_of_lt (y (port j)).isLt
      · exact le_refl R
    have hφ_mono : ∀ i j (a b : Fin R), a.val ≤ b.val → φ i j a ≤ φ i j b := by
      intro i j a b hab
      by_cases ha : (Sset i j a).Nonempty <;> by_cases hb : (Sset i j b).Nonempty
      · simp only [φ, ha, hb, ↓reduceDIte]
        apply Finset.min'_le
        have hmem := Finset.min'_mem (Sset i j b) hb
        obtain ⟨y, hyf, hy⟩ := Finset.mem_image.mp hmem
        have hy' := (Finset.mem_filter.mp hyf).2
        rw [← hy]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, le_trans (Fin.mk_le_mk.mpr hab) hy'.2⟩)
      · simp only [φ, ha, hb, ↓reduceDIte]
        have hmem := Finset.min'_mem (Sset i j a) ha
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        rw [← hy]; exact le_of_lt (y (port j)).isLt
      · exfalso; apply ha
        obtain ⟨r, hr⟩ := hb
        obtain ⟨y, hyf, _⟩ := Finset.mem_image.mp hr
        have hy' := (Finset.mem_filter.mp hyf).2
        exact ⟨(y (port j)).val, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, le_trans (Fin.mk_le_mk.mpr hab) hy'.2⟩)⟩
      · simp only [φ, ha, hb, ↓reduceDIte, le_refl]
    have hφ_iff : ∀ i j (a b : Fin R),
        (φ i j a ≤ b.val ↔ ∃ y : Fin (n + 1) → Fin R, ValidPot src dst g A y ∧ a ≤ y (port i) ∧ y (port j) ≤ b) := by
      intro i j a b
      constructor
      · intro hle
        dsimp [φ] at hle
        split_ifs at hle with h
        · have hmem := Finset.min'_mem (Sset i j a) h
          obtain ⟨y, hyf, hy⟩ := Finset.mem_image.mp hmem
          have hy' := (Finset.mem_filter.mp hyf).2
          exact ⟨y, hy'.1, hy'.2, Fin.le_def.mpr (by omega)⟩
        · omega
      · rintro ⟨y, hyP, hya, hyb⟩
        have hmem : (y (port j)).val ∈ Sset i j a :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP, hya⟩)
        have hneS : (Sset i j a).Nonempty := ⟨_, hmem⟩
        simp only [φ, hneS, ↓reduceDIte]
        exact (Finset.min'_le _ _ hmem).trans (Fin.le_def.mp hyb)
    let bits : Fin k → Fin k → Fin (2 * R) → Bool :=
      fun i j h => decide (∃ a : Fin R, a.val + φ i j a = h.val)
    have hst : ∀ i j,
        (Finset.univ.filter (fun t => bits i j t = true)).card = R ∧
        ∀ a b : Fin R, (φ i j a ≤ b.val ↔
          ∃ t : Fin (2 * R + 1),
            a.val < (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits i j h = true)).card ∧
            (Finset.univ.filter (fun h : Fin (2 * R) => h.val < t.val ∧ bits i j h = false)).card ≤ b.val) :=
      fun i j => staircase_bits (φ i j) (hφ_mono i j) (hφ_leR i j)
    refine ⟨true, bits, fun i j => (hst i j).1, fun Q => ?_⟩
    constructor
    · rintro ⟨f, hf_prop, hf_A, hf_wind, hf_Q⟩
      obtain ⟨y, hyP, hy_col⟩ := coloring_to_validPot hconn hg hf_prop hf_A hf_wind
      refine ⟨rfl, fun i => y (port i), fun i => ?_, fun i j => ?_⟩
      · rw [← hy_col (port i)]; exact hf_Q i
      · apply ((hst i j).2 (y (port i)) (y (port j))).mp
        exact (hφ_iff i j (y (port i)) (y (port j))).mpr ⟨y, hyP, le_refl _, le_refl _⟩
    · rintro ⟨_, x, hxQ, hxbits⟩
      have hpair : ∀ i j : Fin k, ∃ y : Fin (n + 1) → Fin R, ValidPot src dst g A y ∧
          x i ≤ y (port i) ∧ y (port j) ≤ x j :=
        fun i j => (hφ_iff i j (x i) (x j)).mp (((hst i j).2 (x i) (x j)).mpr (hxbits i j))
      obtain ⟨y, hyP, hxy⟩ := (birkhoff_proj port hne x).mpr hpair
      have hcol := validPot_to_coloring hg hyP
      refine ⟨fun v => shiftColor (g v) (y v).val, hcol.1, hcol.2.1, hcol.2.2, fun i => ?_⟩
      dsimp only
      rw [hxy i]; exact hxQ i
  · let bits : Fin k → Fin k → Fin (2 * R) → Bool := fun _ _ h => decide (h.val < R)
    refine ⟨false, bits, fun _ _ => ?_, fun Q => ?_⟩
    · have hbij : (Finset.univ.filter (fun h : Fin (2 * R) => decide (h.val < R) = true)).card =
          (Finset.univ : Finset (Fin R)).card := by
        refine Finset.card_bij (fun (h : Fin (2 * R)) hh =>
            (⟨h.val, of_decide_eq_true (Finset.mem_filter.mp hh).2⟩ : Fin R)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro h1 _ h2 _ heq; exact Fin.ext (congrArg (fun x : Fin R => x.val) heq)
        · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true r.isLt⟩, Fin.ext rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    · constructor
      · rintro ⟨f, hf_prop, hf_A, hf_wind, _⟩
        obtain ⟨y, hyP, _⟩ := coloring_to_validPot hconn hg hf_prop hf_A hf_wind
        exact (hne ⟨y, hyP⟩).elim
      · rintro ⟨hf, _⟩; exact (Bool.false_ne_true hf).elim

lemma ite_eq_dec {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  by_cases h : P <;> simp [h]

lemma filter_card_eq_dec {α : Type*} [Fintype α] {p : α → Prop} (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 Finset.univ).card =
    (@Finset.filter α p d2 Finset.univ).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end PEqualNP.Outside.L_lib_1783

theorem PEqualNP.Outside.L_lib_1783 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m k : Nat) (src dst : Fin m → Fin (n+1)) (port : Fin k → Fin (n+1)),
  let V := Fin (n+1)
  let R := n+3
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  ∃ (base : Bool) (bits : Fin k → Fin k → Fin (2*R) → Bool),
    (∀ i j, (Finset.univ.filter (fun t => bits i j t = true)).card = R) ∧
    ∀ Q : Fin k → Fin 3 → Bool,
      (∃ f : V → Fin 3, proper f ∧ (∀ v, A v (f v) = true) ∧
        (∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e) ∧
        ∀ i, Q i (f (port i)) = true) ↔
      base = true ∧ ∃ x : Fin k → Fin R,
        (∀ i, Q i ⟨((g (port i)).val + 2*(x i).val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩ = true) ∧
        ∀ i j, ∃ t : Fin (2*R+1),
          (x i).val < (Finset.univ.filter (fun h : Fin (2*R) => h.val < t.val ∧ bits i j h = true)).card ∧
          (Finset.univ.filter (fun h : Fin (2*R) => h.val < t.val ∧ bits i j h = false)).card ≤ (x j).val) := by
  intro n m k src dst port
  dsimp only
  intro hconn g hg A
  obtain ⟨base, bits, hcard, hiff⟩ :=
    PEqualNP.Outside.L_lib_1783.main_helper n m k src dst port hconn g hg A
  refine ⟨base, bits, fun i j => ?_, fun Q => ?_⟩
  · exact (PEqualNP.Outside.L_lib_1783.filter_card_eq_dec _ _).trans (hcard i j)
  · have hQ := hiff Q
    have hL : (∃ f : Fin (n + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
        (∀ d : Fin m → Int,
          (∀ v : Fin (n + 1),
            (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
            ∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0) →
          (∑ e : Fin m, d e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) =
          ∑ e : Fin m, d e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) ∧
        ∀ i, Q i (f (port i)) = true) ↔
        (∃ f : Fin (n + 1) → Fin 3, PEqualNP.Outside.L_lib_1783.Proper src dst f ∧
          (∀ v, A v (f v) = true) ∧
          (∀ d, PEqualNP.Outside.L_lib_1783.Circ src dst d →
            (∑ e : Fin m, d e * PEqualNP.Outside.L_lib_1783.Step src dst f e) =
            ∑ e : Fin m, d e * PEqualNP.Outside.L_lib_1783.Step src dst g e) ∧
          ∀ i, Q i (f (port i)) = true) := by
      unfold PEqualNP.Outside.L_lib_1783.Proper PEqualNP.Outside.L_lib_1783.Circ
        PEqualNP.Outside.L_lib_1783.Step
      constructor
      · rintro ⟨f, hf1, hf2, hf3, hf4⟩
        refine ⟨f, hf1, hf2, fun d hd => ?_, hf4⟩
        have hd' : ∀ v, (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
            ∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0 := by
          intro v; have hdv := hd v
          simpa only [PEqualNP.Outside.L_lib_1783.ite_eq_dec (Classical.propDecidable _) _] using hdv
        have hw := hf3 d hd'
        simpa only [PEqualNP.Outside.L_lib_1783.ite_eq_dec (Classical.propDecidable _) _] using hw
      · rintro ⟨f, hf1, hf2, hf3, hf4⟩
        refine ⟨f, hf1, hf2, fun d hd => ?_, hf4⟩
        have hd' : ∀ v, (∑ e : Fin m, if src e = v then d e else 0) =
            ∑ e : Fin m, if dst e = v then d e else 0 := by
          intro v; have hdv := hd v
          simpa only [PEqualNP.Outside.L_lib_1783.ite_eq_dec (Classical.propDecidable _) _] using hdv
        have hw := hf3 d hd'
        simpa only [PEqualNP.Outside.L_lib_1783.ite_eq_dec (Classical.propDecidable _) _] using hw
    have hR : (base = true ∧ ∃ x : Fin k → Fin (n + 3),
        (∀ i, Q i (PEqualNP.Outside.L_lib_1783.shiftColor (g (port i)) (x i).val) = true) ∧
        ∀ i j, ∃ t : Fin (2 * (n + 3) + 1),
          (x i).val < (Finset.univ.filter (fun h : Fin (2 * (n + 3)) => h.val < t.val ∧ bits i j h = true)).card ∧
          (Finset.univ.filter (fun h : Fin (2 * (n + 3)) => h.val < t.val ∧ bits i j h = false)).card ≤ (x j).val) ↔
        (base = true ∧ ∃ x : Fin k → Fin (n + 3),
          (∀ i, Q i ⟨((g (port i)).val + 2 * (x i).val) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩ = true) ∧
          ∀ i j, ∃ t : Fin (2 * (n + 3) + 1),
            (x i).val < (@Finset.filter (Fin (2 * (n + 3))) (fun h => h.val < t.val ∧ bits i j h = true)
              (fun _ => Classical.propDecidable _) Finset.univ).card ∧
            (@Finset.filter (Fin (2 * (n + 3))) (fun h => h.val < t.val ∧ bits i j h = false)
              (fun _ => Classical.propDecidable _) Finset.univ).card ≤ (x j).val) := by
      unfold PEqualNP.Outside.L_lib_1783.shiftColor
      constructor
      · rintro ⟨hb, x, hxQ, hxb⟩
        refine ⟨hb, x, hxQ, fun i j => ?_⟩
        obtain ⟨t, h1, h2⟩ := hxb i j
        refine ⟨t, ?_, ?_⟩
        · exact lt_of_lt_of_eq h1 (PEqualNP.Outside.L_lib_1783.filter_card_eq_dec _ _)
        · exact le_of_eq_of_le (PEqualNP.Outside.L_lib_1783.filter_card_eq_dec _ _) h2
      · rintro ⟨hb, x, hxQ, hxb⟩
        refine ⟨hb, x, hxQ, fun i j => ?_⟩
        obtain ⟨t, h1, h2⟩ := hxb i j
        refine ⟨t, ?_, ?_⟩
        · exact lt_of_lt_of_eq h1 (PEqualNP.Outside.L_lib_1783.filter_card_eq_dec _ _)
        · exact le_of_eq_of_le (PEqualNP.Outside.L_lib_1783.filter_card_eq_dec _ _) h2
    exact (hL.trans hQ).trans hR
