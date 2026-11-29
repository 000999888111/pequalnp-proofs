import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1781

open scoped BigOperators
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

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

def Good {n m : Nat} (src dst : Fin m → Fin (n + 1)) (g : Fin (n + 1) → Fin 3)
    (A : Fin (n + 1) → Fin 3 → Bool) (f : Fin (n + 1) → Fin 3) : Prop :=
  Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, Circ src dst d → (∑ e : Fin m, d e * Step src dst f e) = ∑ e : Fin m, d e * Step src dst g e

def shiftColorZ (c : Fin 3) (y : Int) : Fin 3 :=
  ⟨(((c.val : Int) + 2 * y) % 3).toNat, by omega⟩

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

lemma shiftColorZ_eq_of_mod3 (c b : Fin 3) (y : Int)
    (h : ((b.val : Int) - (c.val : Int)) % 3 = (2 * y) % 3) :
    b = shiftColorZ c y := by
  apply Fin.ext
  dsimp [shiftColorZ]
  have hb : b.val < 3 := b.isLt
  have hc : c.val < 3 := c.isLt
  omega

lemma shiftColorZ_step_aux (c : Fin 3) (y : Int) :
    shiftColorZ (c + 1) y = shiftColorZ c y + 1 ∧
    shiftColorZ (c + 1) y = shiftColorZ c (y + 1) + 2 ∧
    shiftColorZ (c + 2) y = shiftColorZ c y + 2 ∧
    shiftColorZ (c + 2) (y + 1) = shiftColorZ c y + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply Fin.ext
    dsimp [shiftColorZ]
    fin_cases c <;> simp only [Fin.val_add] <;> omega)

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
      have h2 : ∑ e : Fin m, (if e' = e then (-1 : Int) else 0) * δ e = -δ e' := by simp [ite_mul]
      rw [h2]
    · simp only [walkVal, walkVec, ih]
      have h1 : ∑ e : Fin m, ((if e' = e then (1 : Int) else 0) + walkVec w e) * δ e =
          (∑ e : Fin m, (if e' = e then (1 : Int) else 0) * δ e) + ∑ e : Fin m, walkVec w e * δ e := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
      rw [h1]
      have h2 : ∑ e : Fin m, (if e' = e then (1 : Int) else 0) * δ e = δ e' := by simp [ite_mul]
      rw [h2]

lemma walk_balance {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    ∀ z : Fin (n + 1),
      (∑ e : Fin m, if src e = z then walkVec w e else 0) -
      (∑ e : Fin m, if dst e = z then walkVec w e else 0) =
      (if x = z then (1 : Int) else 0) - (if y = z then 1 else 0) := by
  induction w generalizing x with
  | nil =>
    intro z; dsimp [IsWalk] at hw; subst hw; simp [walkVec]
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
        simp_rw [hstep, Finset.sum_add_distrib]; congr 1; simp
      have hdst_s : ∑ e : Fin m, (if dst e = z then walkVec ((e', false) :: w) e else 0) =
          (if dst e' = z then (-1 : Int) else 0) + ∑ e : Fin m, if dst e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if dst e = z then walkVec ((e', false) :: w) e else 0) =
            (if e' = e then (if dst e = z then (-1 : Int) else 0) else 0) +
            (if dst e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : dst e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]; congr 1; simp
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
        simp_rw [hstep, Finset.sum_add_distrib]; congr 1; simp
      have hdst_s : ∑ e : Fin m, (if dst e = z then walkVec ((e', true) :: w) e else 0) =
          (if dst e' = z then (1 : Int) else 0) + ∑ e : Fin m, if dst e = z then walkVec w e else 0 := by
        have hstep : ∀ e : Fin m,
            (if dst e = z then walkVec ((e', true) :: w) e else 0) =
            (if e' = e then (if dst e = z then (1 : Int) else 0) else 0) +
            (if dst e = z then walkVec w e else 0) := by
          intro e; dsimp [walkVec]; by_cases h1 : dst e = z <;> by_cases h2 : e' = e <;> simp [h1, h2]
        simp_rw [hstep, Finset.sum_add_distrib]; congr 1; simp
      rw [hsrc, hdst_s, hsrc_e]
      by_cases h1 : dst e' = z <;> by_cases h2 : x = z <;> simp [h1, h2] at hih ⊢ <;> linarith

lemma closed_walk_circ {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x x w) :
    Circ src dst (walkVec w) := by
  intro z; have hbal := walk_balance src dst hw z; linarith

lemma walk_append {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y z : Fin (n + 1)} {w1 w2 : List (Fin m × Bool)}
    (h1 : IsWalk src dst x y w1) (h2 : IsWalk src dst y z w2) :
    IsWalk src dst x z (w1 ++ w2) := by
  induction w1 generalizing x with
  | nil => dsimp [IsWalk] at h1; subst h1; exact h2
  | cons p w1 ih =>
    rcases p with ⟨e, b⟩; cases b <;> exact ⟨h1.1, ih h1.2⟩

lemma walkVal_append {m : Nat} (δ : Fin m → Int) (w1 w2 : List (Fin m × Bool)) :
    walkVal δ (w1 ++ w2) = walkVal δ w1 + walkVal δ w2 := by
  induction w1 with
  | nil => simp [walkVal]
  | cons p w1 ih => rcases p with ⟨e, b⟩; cases b <;> simp [walkVal, ih] <;> ring

lemma walk_rev {n m : Nat} (src dst : Fin m → Fin (n + 1))
    {x y : Fin (n + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    IsWalk src dst y x (revWalk w) := by
  induction w generalizing x with
  | nil => dsimp [IsWalk] at hw; subst hw; rfl
  | cons p w ih => rcases p with ⟨e, b⟩; cases b <;> exact walk_append src dst (ih hw.2) ⟨rfl, hw.1⟩

lemma walkVal_rev {m : Nat} (δ : Fin m → Int) (w : List (Fin m × Bool)) :
    walkVal δ (revWalk w) = -walkVal δ w := by
  induction w with
  | nil => simp [revWalk, walkVal]
  | cons p w ih => rcases p with ⟨e, b⟩; cases b <;> simp [revWalk, walkVal_append, walkVal, ih]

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
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            by_cases he : dst e = x <;> simp [he]
  have hsrc : (∑ e : Fin m, z e * L (src e)) =
      ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    calc (∑ e : Fin m, z e * L (src e))
        = ∑ e : Fin m, ∑ x : Fin (n + 1), if src e = x then L x * z e else 0 := by
            apply Finset.sum_congr rfl; intro e _; simp [mul_comm]
      _ = ∑ x : Fin (n + 1), ∑ e : Fin m, if src e = x then L x * z e else 0 := Finset.sum_comm
      _ = ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            by_cases he : src e = x <;> simp [he]
  rw [hdst, hsrc]
  have heq : (∑ x : Fin (n + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0)) =
      ∑ x : Fin (n + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    apply Finset.sum_congr rfl; intro x _; rw [hz x]
  linarith

lemma adj_symm {n m : Nat} {src dst : Fin m → Fin (n + 1)} {u v : Fin (n + 1)}
    (h1 : Adj src dst u v) : Adj src dst v u := by
  rcases h1 with ⟨e, a | b⟩
  · exact ⟨e, Or.inr a⟩
  · exact ⟨e, Or.inl b⟩

lemma rtg_symm {n m : Nat} {src dst : Fin m → Fin (n + 1)} {u v : Fin (n + 1)}
    (h1 : Relation.ReflTransGen (Adj src dst) u v) :
    Relation.ReflTransGen (Adj src dst) v u := by
  induction h1 with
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
        by_contra hno; push Not at hno; apply hall; ext w; simp [hno w]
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
      have hw_next : w ∈ T (r + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      have hsub : T r ⊆ T (r + 1) := by
        intro t ht; have := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hwT (heq ▸ hw_next)⟩)
  have hind : ∀ r : Nat, T r = Finset.univ ∨ r + 1 ≤ (T r).card := by
    intro r
    induction r with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩⟩
    | succ r ih =>
      rcases ih with hall | hcard
      · left; ext w; simp only [Finset.mem_univ, iff_true]
        have hw : w ∈ T r := by rw [hall]; exact Finset.mem_univ w
        have := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
      · rcases hstep_card r with hall | hlt
        · left; ext w; simp only [Finset.mem_univ, iff_true]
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

def ValidPotZ {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (g : Fin (n + 1) → Fin 3) (A : Fin (n + 1) → Fin 3 → Bool)
    (y : Fin (n + 1) → Int) : Prop :=
  (∀ v, A v (shiftColorZ (g v) (y v)) = true) ∧
  ∀ e : Fin m,
    (Step src dst g e = 1 → y (dst e) ≤ y (src e) ∧ y (src e) ≤ y (dst e) + 1) ∧
    (Step src dst g e = -1 → y (src e) ≤ y (dst e) ∧ y (dst e) ≤ y (src e) + 1)

lemma validPotZ_shift {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    {y : Fin (n + 1) → Int} (hy : ValidPotZ src dst g A y) (c : Int) :
    ValidPotZ src dst g A (fun v => y v + 3 * c) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only
    have hcol : shiftColorZ (g v) (y v + 3 * c) = shiftColorZ (g v) (y v) := by
      apply Fin.ext; dsimp [shiftColorZ]; omega
    rw [hcol]; exact hy.1 v
  · dsimp only; have a := (hy.2 e).1 hs; omega
  · dsimp only; have a := (hy.2 e).2 hs; omega

lemma validPotZ_lipschitz {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) {y : Fin (n + 1) → Int} (hy : ValidPotZ src dst g A y) :
    ∀ e : Fin m, y (dst e) ≤ y (src e) + 1 ∧ y (src e) ≤ y (dst e) + 1 := by
  intro e
  have hsp := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).1
  rcases hsp with hs1 | hs2
  · have := (hy.2 e).1 hs1; omega
  · have := (hy.2 e).2 hs2; omega

lemma validPotZ_to_good {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) {y : Fin (n + 1) → Int} (hy : ValidPotZ src dst g A y) :
    Good src dst g A (fun v => shiftColorZ (g v) (y v)) := by
  let f := fun v => shiftColorZ (g v) (y v)
  have hedge : ∀ e : Fin m, f (src e) ≠ f (dst e) ∧
      Step src dst f e - Step src dst g e = 2 * y (dst e) - 2 * y (src e) := by
    intro e
    have hsp := step_spec_of_proper (g (src e)) (g (dst e)) (hg e)
    rcases hsp.1 with hs1 | hs2
    · have hs1' : Step src dst g e = 1 := hs1
      have hbd := (hy.2 e).1 hs1'
      have hdst0 : g (dst e) = g (src e) + 1 := (step_eq_one_iff _ _).mp hs1
      have hdiff : y (dst e) = y (src e) ∨ y (src e) = y (dst e) + 1 := by omega
      rcases hdiff with hd | hd
      · have hfeq : f (dst e) = f (src e) + 1 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColorZ_step_aux (g (src e)) (y (src e))).1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = 1 := (step_eq_one_iff _ _).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs1', hd]; omega⟩
      · have hfeq : f (dst e) = f (src e) + 2 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColorZ_step_aux (g (src e)) (y (dst e))).2.1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = -1 := (step_eq_neg_one_iff _ _ hne).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs1', hd]; omega⟩
    · have hs2' : Step src dst g e = -1 := hs2
      have hbd := (hy.2 e).2 hs2'
      have hdst0 : g (dst e) = g (src e) + 2 := (step_eq_neg_one_iff _ _ (hg e)).mp hs2
      have hdiff : y (dst e) = y (src e) ∨ y (dst e) = y (src e) + 1 := by omega
      rcases hdiff with hd | hd
      · have hfeq : f (dst e) = f (src e) + 2 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColorZ_step_aux (g (src e)) (y (src e))).2.2.1
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = -1 := (step_eq_neg_one_iff _ _ hne).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs2', hd]; omega⟩
      · have hfeq : f (dst e) = f (src e) + 1 := by
          dsimp [f]; rw [hdst0, hd]; exact (shiftColorZ_step_aux (g (src e)) (y (src e))).2.2.2
        have hne : f (src e) ≠ f (dst e) := by
          rw [hfeq]; generalize f (src e) = t; fin_cases t <;> decide
        have hstepf : Step src dst f e = 1 := (step_eq_one_iff _ _).mpr hfeq
        exact ⟨hne, by rw [hstepf, hs2', hd]; omega⟩
  refine ⟨fun e => (hedge e).1, hy.1, fun d hd => ?_⟩
  have hsub : (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e) = 0 := by
    calc (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e)
        = ∑ e : Fin m, d e * (Step src dst f e - Step src dst g e) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ e : Fin m, d e * (2 * y (dst e) - 2 * y (src e)) := by
            apply Finset.sum_congr rfl; intro e _; rw [(hedge e).2]
      _ = 0 := sum_circ_coboundary src dst (fun v => 2 * y v) d hd
  linarith

lemma good_to_validPotZ {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g f : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) (hf : Good src dst g A f) :
    ∃ y : Fin (n + 1) → Int, ValidPotZ src dst g A y ∧
      0 ≤ y 0 ∧ y 0 ≤ 2 ∧ ∀ v, f v = shiftColorZ (g v) (y v) := by
  have hcirc : ∀ d, Circ src dst d → (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) = 0 := by
    intro d hd
    have h1 : (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) =
        (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; ring
    rw [h1, hf.2.2 d hd, sub_self]
  obtain ⟨φ, hφ⟩ := exists_potential src dst hconn (fun e => Step src dst f e - Step src dst g e) hcirc
  let K : Int := ((f 0).val : Int) - ((g 0).val : Int) - φ 0
  have hmod3 : ∀ v : Fin (n + 1), ((f v).val - (g v).val : Int) % 3 = (φ v + K) % 3 := by
    intro v
    have hr := hconn v
    induction hr with
    | refl => dsimp [K]; ring_nf
    | @tail w z _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).2
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).2
        have he := hφ e; dsimp [Step] at he; rw [h1, h2] at hsf hsg he; omega
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).2
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).2
        have he := hφ e; dsimp [Step] at he; rw [h1, h2] at hsf hsg he; omega
  have hpar : ∀ v : Fin (n + 1), (φ v + K) % 2 = (φ 0 + K) % 2 := by
    intro v
    have hr := hconn v
    induction hr with
    | refl => rfl
    | @tail w z _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).1
        have he := hφ e; dsimp [Step] at he; rw [h1, h2] at he
        rcases hsf with hsf | hsf <;> rcases hsg with hsg | hsg <;> omega
      · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
        have hsg := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).1
        have he := hφ e; dsimp [Step] at he; rw [h1, h2] at he
        rcases hsf with hsf | hsf <;> rcases hsg with hsg | hsg <;> omega
  let shift : Int := if (φ 0 + K) % 2 = 0 then 0 else 3
  let L : Fin (n + 1) → Int := fun v => φ v + K + shift
  have hL_even : ∀ v, L v % 2 = 0 := by
    intro v; have hp := hpar v; dsimp [L, shift]; split_ifs <;> omega
  let y0 : Fin (n + 1) → Int := fun v => L v / 2
  have hy0_eq : ∀ v, 2 * y0 v = L v := by
    intro v; have he := hL_even v; dsimp [y0]; omega
  have hy0_diff : ∀ e : Fin m, 2 * (y0 (dst e) - y0 (src e)) = Step src dst f e - Step src dst g e := by
    intro e
    have h1 := hy0_eq (dst e); have h2 := hy0_eq (src e); have he := hφ e
    dsimp [L] at h1 h2; linarith
  have hy0_col : ∀ v, f v = shiftColorZ (g v) (y0 v) := by
    intro v
    apply shiftColorZ_eq_of_mod3
    rw [hy0_eq v]
    have hm := hmod3 v
    dsimp [L, shift] at hm ⊢
    split_ifs <;> omega
  have hy0_val : ValidPotZ src dst g A y0 := by
    refine ⟨fun v => by rw [← hy0_col v]; exact hf.2.1 v, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
      have hd := hy0_diff e; dsimp [Step] at hd hs; rw [hs] at hd
      rcases hsf with hsf | hsf <;> omega
    · have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
      have hd := hy0_diff e; dsimp [Step] at hd hs; rw [hs] at hd
      rcases hsf with hsf | hsf <;> omega
  let q : Int := y0 0 / 3
  let y : Fin (n + 1) → Int := fun v => y0 v + 3 * (-q)
  refine ⟨y, validPotZ_shift hy0_val (-q), by dsimp [y, q]; omega, by dsimp [y, q]; omega, fun v => ?_⟩
  have hcol : shiftColorZ (g v) (y v) = shiftColorZ (g v) (y0 v) := by
    apply Fin.ext; dsimp [y, shiftColorZ]; omega
  rw [hcol, ← hy0_col v]

lemma windSum_bounds_mod {n m : Nat} (src dst : Fin m → Fin (n + 1))
    (z : Fin m → Int) (hz : Circ src dst z)
    (f : Fin (n + 1) → Fin 3) (hf : Proper src dst f) :
    let L := ∑ e : Fin m, (z e).natAbs
    let w := ∑ e : Fin m, z e * Step src dst f e
    0 ≤ (L : Int) + w ∧ (L : Int) + w < (2 * L + 1 : Int) ∧
    ((L : Int) + w) % 2 = 0 ∧ ((L : Int) + w) % 3 = (L : Int) % 3 := by
  intro L w
  have hterm : ∀ e : Fin m, -((z e).natAbs : Int) ≤ z e * Step src dst f e ∧
      z e * Step src dst f e ≤ ((z e).natAbs : Int) := by
    intro e
    have hsp := (step_spec_of_proper (f (src e)) (f (dst e)) (hf e)).1
    dsimp [Step]
    rcases hsp with h1 | h2
    · rw [h1]; omega
    · rw [h2]; omega
  have hlo : -((L : Int)) ≤ w := by
    have h1 : (∑ e : Fin m, -((z e).natAbs : Int)) ≤ ∑ e : Fin m, z e * Step src dst f e :=
      Finset.sum_le_sum (fun e _ => (hterm e).1)
    have h2 : (∑ e : Fin m, -((z e).natAbs : Int)) = -((L : Int)) := by
      rw [Finset.sum_neg_distrib]; dsimp [L]; push_cast; rfl
    linarith
  have hhi : w ≤ (L : Int) := by
    have h1 : (∑ e : Fin m, z e * Step src dst f e) ≤ ∑ e : Fin m, ((z e).natAbs : Int) :=
      Finset.sum_le_sum (fun e _ => (hterm e).2)
    have h2 : (∑ e : Fin m, ((z e).natAbs : Int)) = (L : Int) := by dsimp [L]; push_cast; rfl
    linarith
  have hmod2 : ((L : Int) + w) % 2 = 0 := by
    have hsum : (L : Int) + w = ∑ e : Fin m, (((z e).natAbs : Int) + z e * Step src dst f e) := by
      dsimp [L, w]; rw [Finset.sum_add_distrib]; push_cast; rfl
    rw [hsum]
    have heven : ∀ s : Finset (Fin m), (∑ e ∈ s, (((z e).natAbs : Int) + z e * Step src dst f e)) % 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hsp := (step_spec_of_proper (f (src a)) (f (dst a)) (hf a)).1
        have hpar : ((z a).natAbs : Int) % 2 = z a % 2 := by omega
        rcases hsp with h1 | h2
        · have h1' : Step src dst f a = 1 := h1
          rw [h1']; omega
        · have h2' : Step src dst f a = -1 := h2
          rw [h2']; omega
    exact heven Finset.univ
  have hmod3 : w % 3 = 0 := by
    have hcob := sum_circ_coboundary src dst (fun v => ((f v).val : Int)) z hz
    have hdiff : w - ∑ e : Fin m, z e * (((f (dst e)).val : Int) - ((f (src e)).val : Int)) =
        ∑ e : Fin m, z e * (Step src dst f e - (((f (dst e)).val : Int) - ((f (src e)).val : Int))) := by
      dsimp [w]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hcob, sub_zero] at hdiff
    rw [hdiff]
    have hdiv3 : ∀ s : Finset (Fin m),
        (∑ e ∈ s, z e * (Step src dst f e - (((f (dst e)).val : Int) - ((f (src e)).val : Int)))) % 3 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hsp := (step_spec_of_proper (f (src a)) (f (dst a)) (hf a)).2
        have h3 : 3 ∣ (Step src dst f a - (((f (dst a)).val : Int) - ((f (src a)).val : Int))) := by
          dsimp [Step]; omega
        rcases h3 with ⟨q, hq⟩
        have hmul : z a * (Step src dst f a - (((f (dst a)).val : Int) - ((f (src a)).val : Int))) = 3 * (z a * q) := by
          rw [hq]; ring
        rw [hmul]; omega
    exact hdiv3 Finset.univ
  refine ⟨by omega, by omega, hmod2, by omega⟩

def H_dim (n : Nat) : Nat := 2 * (n + 1) + 7
def S_dim (n : Nat) : Nat := (n + 1) * H_dim n + 2

def hVal (n : Nat) (t : Fin (H_dim n)) : Int := (t.val : Int) - ((n + 3 : Nat) : Int)

def srcNode (n : Nat) : Fin (S_dim n) := ⟨0, by dsimp [S_dim]; omega⟩
def botNode (n : Nat) : Fin (S_dim n) := ⟨1, by dsimp [S_dim]; omega⟩

def varNode (n : Nat) (v : Fin (n + 1)) (t : Fin (H_dim n)) : Fin (S_dim n) :=
  ⟨2 + v.val * H_dim n + t.val, by
    have h1 : (v.val + 1) * H_dim n ≤ (n + 1) * H_dim n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.isLt)
    have h2 : (v.val + 1) * H_dim n = v.val * H_dim n + H_dim n := by ring
    have h3 := t.isLt
    dsimp [S_dim]; omega⟩

lemma varNode_ne_src (n : Nat) (v : Fin (n + 1)) (t : Fin (H_dim n)) :
    varNode n v t ≠ srcNode n := by
  intro h; have := congrArg Fin.val h; dsimp [varNode, srcNode] at this; omega

lemma varNode_ne_bot (n : Nat) (v : Fin (n + 1)) (t : Fin (H_dim n)) :
    varNode n v t ≠ botNode n := by
  intro h; have := congrArg Fin.val h; dsimp [varNode, botNode] at this; omega

lemma varNode_inj (n : Nat) {v1 v2 : Fin (n + 1)} {t1 t2 : Fin (H_dim n)}
    (h : varNode n v1 t1 = varNode n v2 t2) : v1 = v2 ∧ t1 = t2 := by
  have hv := congrArg Fin.val h
  dsimp [varNode] at hv
  have hH : 0 < H_dim n := by dsimp [H_dim]; omega
  have heq : v1.val * H_dim n + t1.val = v2.val * H_dim n + t2.val := by omega
  have hdiv1 : (v1.val * H_dim n + t1.val) / H_dim n = v1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt t1.isLt, add_zero]
  have hdiv2 : (v2.val * H_dim n + t2.val) / H_dim n = v2.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt t2.isLt, add_zero]
  have hv12 : v1.val = v2.val := by rw [← hdiv1, ← hdiv2, heq]
  have ht12 : t1.val = t2.val := by rw [hv12] at heq; omega
  exact ⟨Fin.ext hv12, Fin.ext ht12⟩

def MandEdge {n m : Nat} (src dst : Fin m → Fin (n + 1)) (g : Fin (n + 1) → Fin 3)
    (p q : Fin (S_dim n)) : Prop :=
  (∃ v : Fin (n + 1), ∃ t : Fin (H_dim n), ∃ ht : t.val + 1 < H_dim n,
    p = varNode n v ⟨t.val + 1, ht⟩ ∧ q = varNode n v t) ∨
  (∃ v : Fin (n + 1), p = srcNode n ∧ q = varNode n v ⟨3, by dsimp [H_dim]; omega⟩) ∨
  (∃ v : Fin (n + 1), p = varNode n v ⟨2 * n + 6, by dsimp [H_dim]; omega⟩ ∧ q = botNode n) ∨
  (p = srcNode n ∧ q = varNode n 0 ⟨n + 3, by dsimp [H_dim]; omega⟩) ∨
  (p = varNode n 0 ⟨n + 6, by dsimp [H_dim]; omega⟩ ∧ q = botNode n) ∨
  (∃ e : Fin m, Step src dst g e = 1 ∧ ∃ t : Fin (H_dim n), p = varNode n (dst e) t ∧ q = varNode n (src e) t) ∨
  (∃ e : Fin m, Step src dst g e = 1 ∧ ∃ t : Fin (H_dim n), ∃ ht : 0 < t.val,
    p = varNode n (src e) t ∧ q = varNode n (dst e) ⟨t.val - 1, by omega⟩) ∨
  (∃ e : Fin m, Step src dst g e = -1 ∧ ∃ t : Fin (H_dim n), p = varNode n (src e) t ∧ q = varNode n (dst e) t) ∨
  (∃ e : Fin m, Step src dst g e = -1 ∧ ∃ t : Fin (H_dim n), ∃ ht : 0 < t.val,
    p = varNode n (dst e) t ∧ q = varNode n (src e) ⟨t.val - 1, by omega⟩)

def ClimbEdge {n : Nat} (g : Fin (n + 1) → Fin 3) (A : Fin (n + 1) → Fin 3 → Bool)
    (p q : Fin (S_dim n)) : Prop :=
  ∃ v : Fin (n + 1), ∃ t : Fin (H_dim n), ∃ ht : t.val + 1 < H_dim n,
    p = varNode n v t ∧ q = varNode n v ⟨t.val + 1, ht⟩ ∧
    A v (shiftColorZ (g v) (hVal n t)) = false

def ImpEdge {n m : Nat} (src dst : Fin m → Fin (n + 1)) (g : Fin (n + 1) → Fin 3)
    (A : Fin (n + 1) → Fin 3 → Bool) (p q : Fin (S_dim n)) : Prop :=
  MandEdge src dst g p q ∨ ClimbEdge g A p q

def ReachUpTo {S : Nat} (E : Fin S → Fin S → Prop) : Nat → Fin S → Fin S → Prop
  | 0, p, q => p = q ∨ E p q
  | k + 1, p, q => ReachUpTo E k p q ∨ (∃ hk : k < S, ReachUpTo E k p ⟨k, hk⟩ ∧ ReachUpTo E k ⟨k, hk⟩ q)

lemma reachUpTo_mono {S : Nat} {E : Fin S → Fin S → Prop} {k1 k2 : Nat} (hle : k1 ≤ k2)
    {p q : Fin S} (h : ReachUpTo E k1 p q) : ReachUpTo E k2 p q := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma reachUpTo_sound {S : Nat} {E : Fin S → Fin S → Prop} :
    ∀ k p q, ReachUpTo E k p q → Relation.ReflTransGen E p q := by
  intro k
  induction k with
  | zero =>
    intro p q h
    rcases h with rfl | he
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single he
  | succ k ih =>
    intro p q h
    rcases h with h1 | ⟨hk, h1, h2⟩
    · exact ih p q h1
    · exact Relation.ReflTransGen.trans (ih p ⟨k, hk⟩ h1) (ih ⟨k, hk⟩ q h2)

lemma reachUpTo_trans_lt {S : Nat} (E : Fin S → Fin S → Prop) :
    ∀ k (p r q : Fin S), r.val < k → ReachUpTo E k p r → ReachUpTo E k r q → ReachUpTo E k p q := by
  intro k
  induction k with
  | zero => intro _ r _ hr; omega
  | succ k ih =>
    intro p r q hr h1 h2
    by_cases hrk : r.val = k
    · have hk : k < S := hrk ▸ r.isLt
      have hreq : r = ⟨k, hk⟩ := Fin.ext hrk
      subst hreq
      have h1' : ReachUpTo E k p ⟨k, hk⟩ := by
        rcases h1 with h1 | ⟨_, h1a, _⟩
        · exact h1
        · exact h1a
      have h2' : ReachUpTo E k ⟨k, hk⟩ q := by
        rcases h2 with h2 | ⟨_, _, h2b⟩
        · exact h2
        · exact h2b
      exact Or.inr ⟨hk, h1', h2'⟩
    · have hrlt : r.val < k := by omega
      rcases h1 with h1a | ⟨hk, h1a, h1b⟩ <;> rcases h2 with h2a | ⟨hk2, h2a, h2b⟩
      · exact Or.inl (ih p r q hrlt h1a h2a)
      · exact Or.inr ⟨hk2, ih p r ⟨k, hk2⟩ hrlt h1a h2a, h2b⟩
      · exact Or.inr ⟨hk, h1a, ih ⟨k, hk⟩ r q hrlt h1b h2a⟩
      · exact Or.inr ⟨hk, h1a, h2b⟩

lemma reachUpTo_complete {S : Nat} {E : Fin S → Fin S → Prop} {p q : Fin S}
    (h : Relation.ReflTransGen E p q) : ReachUpTo E S p q := by
  induction h with
  | refl => exact reachUpTo_mono (Nat.zero_le S) (Or.inl rfl)
  | @tail r s _ hrs ih =>
    exact reachUpTo_trans_lt E S p r s r.isLt ih (reachUpTo_mono (Nat.zero_le S) (Or.inr hrs))

def nrIter {S : Nat} (init : Fin S → Fin S → Bool) : Nat → Fin S → Fin S → Bool
  | 0 => init
  | k + 1 =>
    if hk : k < S then
      fun p q => nrIter init k p q && (nrIter init k p ⟨k, hk⟩ || nrIter init k ⟨k, hk⟩ q)
    else nrIter init k

lemma nrIter_iff_not_reach {S : Nat} (E : Fin S → Fin S → Prop) (init : Fin S → Fin S → Bool)
    (hinit : ∀ p q, init p q = true ↔ ¬ (p = q ∨ E p q)) :
    ∀ k p q, nrIter init k p q = true ↔ ¬ ReachUpTo E k p q := by
  intro k
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro p q
    dsimp [nrIter]
    by_cases hk : k < S
    · simp only [hk, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, ih]
      dsimp [ReachUpTo]
      constructor
      · rintro ⟨h1, h2 | h3⟩ hbad
        · rcases hbad with hbad | ⟨_, ha, _⟩
          · exact h1 hbad
          · exact h2 ha
        · rcases hbad with hbad | ⟨_, _, hb⟩
          · exact h1 hbad
          · exact h3 hb
      · intro hno
        refine ⟨fun h1 => hno (Or.inl h1), ?_⟩
        by_cases ha : ReachUpTo E k p ⟨k, hk⟩
        · right; intro hb; exact hno (Or.inr ⟨hk, ha, hb⟩)
        · left; exact ha
    · simp only [hk, ↓reduceDIte, ih]
      dsimp [ReachUpTo]
      constructor
      · intro h1 hbad
        rcases hbad with hbad | ⟨hk', _, _⟩
        · exact h1 hbad
        · exact hk hk'
      · intro hno h1; exact hno (Or.inl h1)

lemma nrIter_full_iff {S : Nat} (E : Fin S → Fin S → Prop) (init : Fin S → Fin S → Bool)
    (hinit : ∀ p q, init p q = true ↔ ¬ (p = q ∨ E p q)) (p q : Fin S) :
    nrIter init S p q = true ↔ ¬ Relation.ReflTransGen E p q := by
  rw [nrIter_iff_not_reach E init hinit S p q]
  exact ⟨fun h hr => h (reachUpTo_complete hr), fun h hr => h (reachUpTo_sound S p q hr)⟩

def potAssign (n : Nat) (y : Fin (n + 1) → Int) (p : Fin (S_dim n)) : Bool :=
  if p = srcNode n then true
  else if p = botNode n then false
  else
    let idx := p.val - 2
    let v : Fin (n + 1) := ⟨idx / H_dim n, by
      have hp := p.isLt; dsimp [S_dim] at hp
      have hH : 0 < H_dim n := by dsimp [H_dim]; omega
      have hpos : 0 < (n + 1) * H_dim n := Nat.mul_pos (Nat.succ_pos n) hH
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let t : Fin (H_dim n) := ⟨idx % H_dim n, Nat.mod_lt _ (by dsimp [H_dim]; omega)⟩
    decide (hVal n t ≤ y v)

lemma closed_of_validPotZ {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g : Fin (n + 1) → Fin 3} (hg : Proper src dst g) {A : Fin (n + 1) → Fin 3 → Bool}
    {y : Fin (n + 1) → Int} (hy : ValidPotZ src dst g A y) (hy0_lo : 0 ≤ y 0) (hy0_hi : y 0 ≤ 2) :
    potAssign n y (srcNode n) = true ∧ potAssign n y (botNode n) = false ∧
    (∀ v t, potAssign n y (varNode n v t) = decide (hVal n t ≤ y v)) ∧
    ∀ p q, ImpEdge src dst g A p q → potAssign n y p = true → potAssign n y q = true := by
  have hX_src : potAssign n y (srcNode n) = true := by simp [potAssign]
  have hX_bot : potAssign n y (botNode n) = false := by
    have hne : botNode n ≠ srcNode n := by
      intro h; have := congrArg Fin.val h; dsimp [botNode, srcNode] at this; omega
    simp [potAssign, hne]
  have hX_var : ∀ v t, potAssign n y (varNode n v t) = decide (hVal n t ≤ y v) := by
    intro v t
    have h1 := varNode_ne_src n v t
    have h2 := varNode_ne_bot n v t
    dsimp [potAssign]
    simp only [h1, h2, ↓reduceIte]
    have hH : 0 < H_dim n := by dsimp [H_dim]; omega
    have hsub : (varNode n v t).val - 2 = v.val * H_dim n + t.val := by dsimp [varNode]; omega
    have hdiv : ((varNode n v t).val - 2) / H_dim n = v.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt t.isLt, add_zero]
    have hmod : ((varNode n v t).val - 2) % H_dim n = t.val := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hv_eq : (⟨((varNode n v t).val - 2) / H_dim n, by
        have hp := (varNode n v t).isLt; dsimp [S_dim] at hp
        have hpos : 0 < (n + 1) * H_dim n := Nat.mul_pos (Nat.succ_pos n) hH
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩ : Fin (n + 1)) = v :=
      Fin.ext hdiv
    have ht_eq : (⟨((varNode n v t).val - 2) % H_dim n, Nat.mod_lt _ hH⟩ : Fin (H_dim n)) = t :=
      Fin.ext hmod
    rw [hv_eq, ht_eq]
  have hlip := validPotZ_lipschitz hg hy
  have hy_bd : ∀ v : Fin (n + 1), -(n : Int) ≤ y v ∧ y v ≤ (n : Int) + 2 := by
    intro v
    have h1 := lipschitz_diameter hconn y hlip 0 v
    have h2 := lipschitz_diameter hconn y hlip v 0
    omega
  refine ⟨hX_src, hX_bot, hX_var, fun p q he hp => ?_⟩
  rcases he with hmand | hclimb
  · rcases hmand with
      ⟨v, t, ht, rfl, rfl⟩ |
      ⟨v, rfl, rfl⟩ |
      ⟨v, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ |
      ⟨e, hs, t, rfl, rfl⟩ |
      ⟨e, hs, t, ht, rfl, rfl⟩ |
      ⟨e, hs, t, rfl, rfl⟩ |
      ⟨e, hs, t, ht, rfl, rfl⟩
    · rw [hX_var] at hp ⊢; simp [hVal] at hp ⊢; omega
    · rw [hX_var]; simp [hVal]; have := (hy_bd v).1; omega
    · exfalso; rw [hX_var] at hp; simp [hVal] at hp; have := (hy_bd v).2; omega
    · rw [hX_var]; simp [hVal]; omega
    · exfalso; rw [hX_var] at hp; simp [hVal] at hp; omega
    · rw [hX_var] at hp ⊢; simp [hVal] at hp ⊢
      have := (hy.2 e).1 hs; omega
    · rw [hX_var] at hp ⊢; simp [hVal] at hp ⊢
      have := (hy.2 e).1 hs; omega
    · rw [hX_var] at hp ⊢; simp [hVal] at hp ⊢
      have := (hy.2 e).2 hs; omega
    · rw [hX_var] at hp ⊢; simp [hVal] at hp ⊢
      have := (hy.2 e).2 hs; omega
  · rcases hclimb with ⟨v, t, ht, rfl, rfl, hforb⟩
    rw [hX_var] at hp ⊢; simp only [decide_eq_true_eq] at hp ⊢
    have hne : y v ≠ hVal n t := by
      intro heq
      have hok := hy.1 v
      rw [heq, hforb] at hok
      exact Bool.false_ne_true hok
    dsimp [hVal] at hp hne ⊢
    omega

lemma closed_to_validPotZ {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    {g : Fin (n + 1) → Fin 3} {A : Fin (n + 1) → Fin 3 → Bool}
    {X : Fin (S_dim n) → Bool}
    (hsrc : X (srcNode n) = true) (hbot : X (botNode n) = false)
    (hstep : ∀ p q, ImpEdge src dst g A p q → X p = true → X q = true) :
    ∃ y : Fin (n + 1) → Int, ValidPotZ src dst g A y ∧
      0 ≤ y 0 ∧ y 0 ≤ 2 ∧
      ∀ v : Fin (n + 1), ∀ t : Fin (H_dim n), X (varNode n v t) = true ↔ hVal n t ≤ y v := by
  classical
  have hmono : ∀ v : Fin (n + 1), ∀ t1 t2 : Fin (H_dim n), t1.val ≤ t2.val →
      X (varNode n v t2) = true → X (varNode n v t1) = true := by
    intro v t1 t2 hle ht2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    induction d generalizing t2 with
    | zero =>
      have : t1 = t2 := Fin.ext (by omega)
      rwa [this]
    | succ d ih =>
      have hlt : t1.val + d < H_dim n := by have := t2.isLt; omega
      have hlt1 : (t1.val + d) + 1 < H_dim n := by have := t2.isLt; omega
      have ht2eq : t2 = ⟨(t1.val + d) + 1, hlt1⟩ := Fin.ext (by omega)
      rw [ht2eq] at ht2
      have hprev : X (varNode n v ⟨t1.val + d, hlt⟩) = true :=
        hstep _ _ (Or.inl (Or.inl ⟨v, ⟨t1.val + d, hlt⟩, hlt1, rfl, rfl⟩)) ht2
      exact ih ⟨t1.val + d, hlt⟩ (Nat.le_add_right _ _) hprev rfl
  have hlo3 : ∀ v : Fin (n + 1), X (varNode n v ⟨3, by dsimp [H_dim]; omega⟩) = true :=
    fun v => hstep _ _ (Or.inl (Or.inr (Or.inl ⟨v, rfl, rfl⟩))) hsrc
  have hhi_top : ∀ v : Fin (n + 1), X (varNode n v ⟨2 * n + 6, by dsimp [H_dim]; omega⟩) = false := by
    intro v
    cases hx : X (varNode n v ⟨2 * n + 6, by dsimp [H_dim]; omega⟩)
    · rfl
    · exfalso
      have := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩)))) hx
      rw [hbot] at this; exact Bool.false_ne_true this
  have hex_false : ∀ v : Fin (n + 1), ∃ k : Nat, ∃ hk : k < H_dim n, X (varNode n v ⟨k, hk⟩) = false :=
    fun v => ⟨2 * n + 6, by dsimp [H_dim]; omega, hhi_top v⟩
  let fIdx : Fin (n + 1) → Nat := fun v => Nat.find (hex_false v)
  have hfIdx_lt : ∀ v, fIdx v < H_dim n := fun v => (Nat.find_spec (hex_false v)).1
  have hfIdx_false : ∀ v, X (varNode n v ⟨fIdx v, hfIdx_lt v⟩) = false :=
    fun v => (Nat.find_spec (hex_false v)).2
  have hfIdx_le : ∀ v, fIdx v ≤ 2 * n + 6 :=
    fun v => Nat.find_min' (hex_false v) ⟨by dsimp [H_dim]; omega, hhi_top v⟩
  have hfIdx_ge : ∀ v, 4 ≤ fIdx v := by
    intro v
    by_contra hlt
    have hle : fIdx v ≤ 3 := by omega
    have ht := hmono v ⟨fIdx v, hfIdx_lt v⟩ ⟨3, by dsimp [H_dim]; omega⟩ hle (hlo3 v)
    rw [hfIdx_false v] at ht; exact Bool.false_ne_true ht
  let idx : Fin (n + 1) → Fin (H_dim n) := fun v => ⟨fIdx v - 1, by have := hfIdx_lt v; omega⟩
  have hidx_true : ∀ v, X (varNode n v (idx v)) = true := by
    intro v
    have hlt : fIdx v - 1 < fIdx v := by have := hfIdx_ge v; omega
    have hnot := Nat.find_min (hex_false v) hlt
    cases hx : X (varNode n v (idx v))
    · exfalso; exact hnot ⟨(idx v).isLt, hx⟩
    · rfl
  have hidx_iff : ∀ v (t : Fin (H_dim n)), X (varNode n v t) = true ↔ t.val ≤ (idx v).val := by
    intro v t
    constructor
    · intro ht
      by_contra hgt
      have hge : fIdx v ≤ t.val := by dsimp [idx] at hgt; omega
      have htr := hmono v ⟨fIdx v, hfIdx_lt v⟩ t hge ht
      rw [hfIdx_false v] at htr; exact Bool.false_ne_true htr
    · intro hle
      exact hmono v t (idx v) hle (hidx_true v)
  let y : Fin (n + 1) → Int := fun v => hVal n (idx v)
  have hy_iff : ∀ v (t : Fin (H_dim n)), X (varNode n v t) = true ↔ hVal n t ≤ y v := by
    intro v t
    rw [hidx_iff v t]
    dsimp [y, hVal]; omega
  refine ⟨y, ?_, ?_, ?_, hy_iff⟩
  · refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · cases hA : A v (shiftColorZ (g v) (y v))
      · exfalso
        have hlt1 : (idx v).val + 1 < H_dim n := by dsimp [idx]; have := hfIdx_le v; dsimp [H_dim]; omega
        have heq_f : (⟨(idx v).val + 1, hlt1⟩ : Fin (H_dim n)) = ⟨fIdx v, hfIdx_lt v⟩ := by
          apply Fin.ext; dsimp [idx]; have := hfIdx_ge v; omega
        have hclimb : ImpEdge src dst g A (varNode n v (idx v)) (varNode n v ⟨(idx v).val + 1, hlt1⟩) :=
          Or.inr ⟨v, idx v, hlt1, rfl, rfl, hA⟩
        have htr := hstep _ _ hclimb (hidx_true v)
        rw [heq_f, hfIdx_false v] at htr
        exact Bool.false_ne_true htr
      · rfl
    · have h1 := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs, idx (dst e), rfl, rfl⟩))))))) (hidx_true (dst e))
      have h1' := (hidx_iff (src e) (idx (dst e))).mp h1
      have hpos : 0 < (idx (src e)).val := by dsimp [idx]; have := hfIdx_ge (src e); omega
      have h2 := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs, idx (src e), hpos, rfl, rfl⟩)))))))) (hidx_true (src e))
      have h2' := (hidx_iff (dst e) ⟨(idx (src e)).val - 1, by omega⟩).mp h2
      dsimp [y, hVal] at h1' h2' ⊢; omega
    · have h1 := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, hs, idx (src e), rfl, rfl⟩))))))))) (hidx_true (src e))
      have h1' := (hidx_iff (dst e) (idx (src e))).mp h1
      have hpos : 0 < (idx (dst e)).val := by dsimp [idx]; have := hfIdx_ge (dst e); omega
      have h2 := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hs, idx (dst e), hpos, rfl, rfl⟩))))))))) (hidx_true (dst e))
      have h2' := (hidx_iff (src e) ⟨(idx (dst e)).val - 1, by omega⟩).mp h2
      dsimp [y, hVal] at h1' h2' ⊢; omega
  · have h0 := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hsrc
    have h0' := (hy_iff 0 ⟨n + 3, by dsimp [H_dim]; omega⟩).mp h0
    dsimp [hVal] at h0'; omega
  · have h0 : X (varNode n 0 ⟨n + 6, by dsimp [H_dim]; omega⟩) = false := by
      cases hx : X (varNode n 0 ⟨n + 6, by dsimp [H_dim]; omega⟩)
      · rfl
      · exfalso
        have := hstep _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) hx
        rw [hbot] at this; exact Bool.false_ne_true this
    have hnot : ¬ (hVal n ⟨n + 6, by dsimp [H_dim]; omega⟩ ≤ y 0) := by
      intro hle
      have := (hy_iff 0 ⟨n + 6, by dsimp [H_dim]; omega⟩).mpr hle
      rw [h0] at this; exact Bool.false_ne_true this
    dsimp [hVal] at hnot; omega

lemma reach_closed_preserve {S : Nat} {E : Fin S → Fin S → Prop} {X : Fin S → Bool}
    (hstep : ∀ p q, E p q → X p = true → X q = true) {p q : Fin S}
    (hr : Relation.ReflTransGen E p q) (hp : X p = true) : X q = true := by
  induction hr with
  | refl => exact hp
  | tail _ he ih => exact hstep _ _ he ih

lemma exists_validPotZ_iff_not_reach {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g : Fin (n + 1) → Fin 3} (hg : Proper src dst g) {A : Fin (n + 1) → Fin 3 → Bool} :
    (∃ y : Fin (n + 1) → Int, ValidPotZ src dst g A y ∧ 0 ≤ y 0 ∧ y 0 ≤ 2) ↔
    ¬ Relation.ReflTransGen (ImpEdge src dst g A) (srcNode n) (botNode n) := by
  classical
  constructor
  · rintro ⟨y, hy, h0, h2⟩ hr
    obtain ⟨hsrc, hbot, _, hstep⟩ := closed_of_validPotZ hconn hg hy h0 h2
    have := reach_closed_preserve hstep hr hsrc
    rw [hbot] at this; exact Bool.false_ne_true this
  · intro hnr
    let X : Fin (S_dim n) → Bool := fun p => decide (Relation.ReflTransGen (ImpEdge src dst g A) (srcNode n) p)
    have hsrc : X (srcNode n) = true := decide_eq_true Relation.ReflTransGen.refl
    have hbot : X (botNode n) = false := decide_eq_false hnr
    have hstep : ∀ p q, ImpEdge src dst g A p q → X p = true → X q = true := by
      intro p q he hp
      exact decide_eq_true (Relation.ReflTransGen.tail (of_decide_eq_true hp) he)
    obtain ⟨y, hy, h0, h2, _⟩ := closed_to_validPotZ hsrc hbot hstep
    exact ⟨y, hy, h0, h2⟩

lemma exists_validPotZ_pin_iff_nine {n m : Nat} {src dst : Fin m → Fin (n + 1)}
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g : Fin (n + 1) → Fin 3} (hg : Proper src dst g) {A : Fin (n + 1) → Fin 3 → Bool}
    (u v : Fin (n + 1)) (tu tv : Fin (H_dim n))
    (htu : tu.val + 1 < H_dim n) (htv : tv.val + 1 < H_dim n) :
    let E := ImpEdge src dst g A
    let s0 := srcNode n
    let t0 := botNode n
    let a1 := varNode n u tu
    let b1 := varNode n u ⟨tu.val + 1, htu⟩
    let a2 := varNode n v tv
    let b2 := varNode n v ⟨tv.val + 1, htv⟩
    (∃ y : Fin (n + 1) → Int, ValidPotZ src dst g A y ∧ 0 ≤ y 0 ∧ y 0 ≤ 2 ∧
      y u = hVal n tu ∧ y v = hVal n tv) ↔
    (¬ Relation.ReflTransGen E s0 t0 ∧ ¬ Relation.ReflTransGen E s0 b1 ∧ ¬ Relation.ReflTransGen E s0 b2 ∧
     ¬ Relation.ReflTransGen E a1 t0 ∧ ¬ Relation.ReflTransGen E a1 b1 ∧ ¬ Relation.ReflTransGen E a1 b2 ∧
     ¬ Relation.ReflTransGen E a2 t0 ∧ ¬ Relation.ReflTransGen E a2 b1 ∧ ¬ Relation.ReflTransGen E a2 b2) := by
  classical
  intro E s0 t0 a1 b1 a2 b2
  constructor
  · rintro ⟨y, hy, h0, h2, hyu, hyv⟩
    obtain ⟨hsrc, hbot, hvar, hstep⟩ := closed_of_validPotZ hconn hg hy h0 h2
    have hXs0 : potAssign n y s0 = true := hsrc
    have hXt0 : potAssign n y t0 = false := hbot
    have hXa1 : potAssign n y a1 = true := by dsimp [a1]; rw [hvar u tu, hyu]; exact decide_eq_true (le_refl _)
    have hXb1 : potAssign n y b1 = false := by
      dsimp [b1]; rw [hvar u ⟨tu.val + 1, htu⟩, hyu]
      exact decide_eq_false (by dsimp [hVal]; omega)
    have hXa2 : potAssign n y a2 = true := by dsimp [a2]; rw [hvar v tv, hyv]; exact decide_eq_true (le_refl _)
    have hXb2 : potAssign n y b2 = false := by
      dsimp [b2]; rw [hvar v ⟨tv.val + 1, htv⟩, hyv]
      exact decide_eq_false (by dsimp [hVal]; omega)
    have hno : ∀ p q, potAssign n y p = true → potAssign n y q = false → ¬ Relation.ReflTransGen E p q := by
      intro p q hp hq hr
      have h := reach_closed_preserve hstep hr hp
      rw [hq] at h; exact Bool.false_ne_true h
    exact ⟨hno s0 t0 hXs0 hXt0, hno s0 b1 hXs0 hXb1, hno s0 b2 hXs0 hXb2,
           hno a1 t0 hXa1 hXt0, hno a1 b1 hXa1 hXb1, hno a1 b2 hXa1 hXb2,
           hno a2 t0 hXa2 hXt0, hno a2 b1 hXa2 hXb1, hno a2 b2 hXa2 hXb2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    let X : Fin (S_dim n) → Bool := fun p =>
      decide (Relation.ReflTransGen E s0 p ∨ Relation.ReflTransGen E a1 p ∨ Relation.ReflTransGen E a2 p)
    have hsrc : X s0 = true := decide_eq_true (Or.inl Relation.ReflTransGen.refl)
    have hbot : X t0 = false := decide_eq_false (by rintro (hr | hr | hr); exact h1 hr; exact h4 hr; exact h7 hr)
    have hstep : ∀ p q, E p q → X p = true → X q = true := by
      intro p q he hp
      rcases of_decide_eq_true hp with hr | hr | hr
      · exact decide_eq_true (Or.inl (Relation.ReflTransGen.tail hr he))
      · exact decide_eq_true (Or.inr (Or.inl (Relation.ReflTransGen.tail hr he)))
      · exact decide_eq_true (Or.inr (Or.inr (Relation.ReflTransGen.tail hr he)))
    obtain ⟨y, hy, hy0, hy2, hy_iff⟩ := closed_to_validPotZ hsrc hbot hstep
    have hu_ge : hVal n tu ≤ y u :=
      (hy_iff u tu).mp (decide_eq_true (Or.inr (Or.inl Relation.ReflTransGen.refl)))
    have hu_lt : ¬ (hVal n ⟨tu.val + 1, htu⟩ ≤ y u) := by
      intro hle
      have htr := (hy_iff u ⟨tu.val + 1, htu⟩).mpr hle
      rcases of_decide_eq_true htr with hr | hr | hr
      · exact h2 hr
      · exact h5 hr
      · exact h8 hr
    have hv_ge : hVal n tv ≤ y v :=
      (hy_iff v tv).mp (decide_eq_true (Or.inr (Or.inr Relation.ReflTransGen.refl)))
    have hv_lt : ¬ (hVal n ⟨tv.val + 1, htv⟩ ≤ y v) := by
      intro hle
      have htr := (hy_iff v ⟨tv.val + 1, htv⟩).mpr hle
      rcases of_decide_eq_true htr with hr | hr | hr
      · exact h3 hr
      · exact h6 hr
      · exact h9 hr
    refine ⟨y, hy, hy0, hy2, ?_, ?_⟩
    · dsimp [hVal] at hu_ge hu_lt ⊢; omega
    · dsimp [hVal] at hv_ge hv_lt ⊢; omega

lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

lemma evalGates_prefix (gs : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD i false =
    x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (x ++ [g.op.eval (g.inputs.map fun j => x.getD j false)]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    ((gs1 ++ gs2).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x) =
    gs2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x) :=
  List.foldl_append

def WfGates (N : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < N + j

lemma wfGates_nil (N : Nat) : WfGates N [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

lemma wfGates_append {N : Nat} {gs1 gs2 : List Gate}
    (h1 : WfGates N gs1) (h2 : WfGates (N + gs1.length) gs2) :
    WfGates N (gs1 ++ gs2) := by
  refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
  · rcases List.mem_append.mp hg with hg1 | hg2
    · exact h1.1 g hg1
    · exact h2.1 g hg2
  · by_cases hlt : j < gs1.length
    · rw [List.getElem_append_left hlt] at hi
      exact h1.2 j hlt i hi
    · rw [List.getElem_append_right (by omega)] at hi
      have hlen : j - gs1.length < gs2.length := by simp at hj; omega
      have := h2.2 (j - gs1.length) hlen i hi
      omega

lemma wfGates_singleton_bin {N a b : Nat} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ha : a < N) (hb : b < N) :
    WfGates N [⟨op, [a, b]⟩] := by
  refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
  · rw [List.mem_singleton.mp hg]; exact ⟨hop, by simp⟩
  · have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp at hi
    rcases hi with rfl | rfl <;> omega

lemma eval_bin_gate (op : GateOp) (a b : Nat) (x : List Bool) :
    (([⟨op, [a, b]⟩] : List Gate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD x.length false =
    op.eval [x.getD a false, x.getD b false] := by
  simp [List.getD_eq_getElem?_getD]

def foldBinAux (op : GateOp) (base : Nat) (acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let rest := foldBinAux op (base + 1) base ws
    (⟨op, [acc, w]⟩ :: rest.1, rest.2)

lemma foldBinAux_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (base acc : Nat) (ws : List Nat) (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    let res := foldBinAux op base acc ws
    res.1.length = ws.length ∧
    res.2 < base + ws.length ∧
    WfGates base res.1 ∧
    ∀ x : List Bool, x.length = base →
      (res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD res.2 false =
      ws.foldl (fun b w => op.eval [b, x.getD w false]) (x.getD acc false) := by
  induction ws generalizing base acc with
  | nil =>
    refine ⟨rfl, hacc, wfGates_nil base, fun x _ => rfl⟩
  | cons w ws ih =>
    have hw : w < base := hws w (by simp)
    have hws' : ∀ u ∈ ws, u < base + 1 := fun u hu => lt_trans (hws u (by simp [hu])) (Nat.lt_succ_self base)
    have hih := ih (base + 1) base (Nat.lt_succ_self base) hws'
    dsimp only [foldBinAux]
    refine ⟨by simp [hih.1], by simp only [List.length_cons]; have := hih.2.1; omega, ?_, ?_⟩
    · have hcons : (⟨op, [acc, w]⟩ :: (foldBinAux op (base + 1) base ws).1) =
          [⟨op, [acc, w]⟩] ++ (foldBinAux op (base + 1) base ws).1 := rfl
      rw [hcons]
      exact wfGates_append (wfGates_singleton_bin op hop hacc hw) hih.2.2.1
    · intro x hx
      let x1 := x ++ [op.eval [x.getD acc false, x.getD w false]]
      have hx1_len : x1.length = base + 1 := by simp [x1, hx]
      have hfold := hih.2.2.2 x1 hx1_len
      simp only [List.foldl_cons]
      have hx1_eq : x ++ [op.eval (List.map (fun j => x.getD j false) [acc, w])] = x1 := rfl
      rw [hx1_eq, hfold]
      have hacc1 : x1.getD base false = op.eval [x.getD acc false, x.getD w false] := by
        simp [x1, hx, List.getD_eq_getElem?_getD]
      rw [hacc1]
      have hpref : ∀ u ∈ ws, x1.getD u false = x.getD u false := by
        intro u hu
        have hu_lt : u < x.length := hx ▸ hws u (by simp [hu])
        simp only [x1, List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
      have hgen : ∀ (l : List Nat) (init : Bool), (∀ u ∈ l, x1.getD u false = x.getD u false) →
          l.foldl (fun b u => op.eval [b, x1.getD u false]) init =
          l.foldl (fun b u => op.eval [b, x.getD u false]) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons u l ihl =>
          intro init hl
          simp only [List.foldl_cons, hl u (by simp)]
          exact ihl _ (fun u' hu' => hl u' (by simp [hu']))
      exact hgen ws _ hpref

def andList (base trueW : Nat) : List Nat → List Gate × Nat
  | [] => ([], trueW)
  | w :: ws => foldBinAux GateOp.and base w ws

def orList (base falseW : Nat) : List Nat → List Gate × Nat
  | [] => ([], falseW)
  | w :: ws => foldBinAux GateOp.or base w ws

lemma foldl_and_eq_all (ws : List Nat) (f : Nat → Bool) (init : Bool) :
    ws.foldl (fun b w => GateOp.and.eval [b, f w]) init = (init && ws.all f) := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.all_cons, ih]
    cases init <;> cases f w <;> simp [GateOp.eval]

lemma foldl_or_eq_any (ws : List Nat) (f : Nat → Bool) (init : Bool) :
    ws.foldl (fun b w => GateOp.or.eval [b, f w]) init = (init || ws.any f) := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    cases init <;> cases f w <;> simp [GateOp.eval]

lemma andList_spec (base trueW : Nat) (ws : List Nat)
    (htrue : trueW < base) (hws : ∀ w ∈ ws, w < base) :
    let res := andList base trueW ws
    res.1.length ≤ ws.length ∧
    res.2 < base + res.1.length ∧
    WfGates base res.1 ∧
    ∀ x : List Bool, x.length = base → x.getD trueW false = true →
      (res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD res.2 false =
      ws.all (fun w => x.getD w false) := by
  cases ws with
  | nil =>
    refine ⟨by simp [andList], by simpa [andList] using htrue, wfGates_nil base, fun x _ hx => by simpa [andList] using hx⟩
  | cons w ws =>
    have hsp := foldBinAux_spec GateOp.and (Or.inl rfl) base w ws (hws w (by simp)) (fun u hu => hws u (by simp [hu]))
    dsimp only [andList]
    refine ⟨by rw [hsp.1]; simp, by rw [hsp.1]; exact hsp.2.1, hsp.2.2.1, fun x hx _ => ?_⟩
    rw [hsp.2.2.2 x hx, foldl_and_eq_all]; simp

lemma orList_spec (base falseW : Nat) (ws : List Nat)
    (hfalse : falseW < base) (hws : ∀ w ∈ ws, w < base) :
    let res := orList base falseW ws
    res.1.length ≤ ws.length ∧
    res.2 < base + res.1.length ∧
    WfGates base res.1 ∧
    ∀ x : List Bool, x.length = base → x.getD falseW false = false →
      (res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD res.2 false =
      ws.any (fun w => x.getD w false) := by
  cases ws with
  | nil =>
    refine ⟨by simp [orList], by simpa [orList] using hfalse, wfGates_nil base, fun x _ hx => by simpa [orList] using hx⟩
  | cons w ws =>
    have hsp := foldBinAux_spec GateOp.or (Or.inr rfl) base w ws (hws w (by simp)) (fun u hu => hws u (by simp [hu]))
    dsimp only [orList]
    refine ⟨by rw [hsp.1]; simp, by rw [hsp.1]; exact hsp.2.1, hsp.2.2.1, fun x hx _ => ?_⟩
    rw [hsp.2.2.2 x hx, foldl_or_eq_any]; simp

lemma wfGates_to_monotone_readsback {N : Nat} (C : Circuit) (hwf : WfGates N C.gates) :
    Monotone2 C ∧ ReadsBack N C := by
  refine ⟨fun g hg => ?_, fun j hj i hi => ?_⟩
  · have h := hwf.1 g hg
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  · have h := hwf.2 j hj i
    have hga : gateAt C j = C.gates[j] := by
      unfold gateAt; simp [hj]
    rw [hga] at hi
    exact h hi

def allPairs (k D : Nat) : List (Fin k × Fin D) :=
  (List.finRange k).flatMap (fun j => (List.finRange D).map (fun d => (j, d)))

lemma allPairs_length (k D : Nat) : (allPairs k D).length = k * D := by
  simp [allPairs, List.length_flatMap]

lemma allPairs_mem {k D : Nat} (p : Fin k × Fin D) : p ∈ allPairs k D := by
  simp [allPairs]

lemma allPairs_nodup (k D : Nat) : (allPairs k D).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => (List.nodup_finRange D).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange k).imp (fun {j1 j2} hne p hp1 hp2 => by
    obtain ⟨a1, _, ha1⟩ := List.mem_map.mp hp1
    obtain ⟨a2, _, ha2⟩ := List.mem_map.mp hp2
    exact hne (congrArg Prod.fst (ha1.trans ha2.symm)))

def buildFWRound {S : Nat} (r : Fin S) (tab : Fin S → Fin S → Nat) (base : Nat) :
    List (Fin S × Fin S) → List Gate × (Fin S → Fin S → Nat)
  | [] => ([], tab)
  | (p, q) :: rest =>
    let g1 : Gate := ⟨GateOp.or, [tab p r, tab r q]⟩
    let g2 : Gate := ⟨GateOp.and, [tab p q, base]⟩
    let res := buildFWRound r tab (base + 2) rest
    (g1 :: g2 :: res.1, fun p' q' => if p' = p ∧ q' = q then base + 1 else res.2 p' q')

lemma buildFWRound_spec {S : Nat} (r : Fin S) (tab : Fin S → Fin S → Nat) (base : Nat)
    (htab : ∀ p q, tab p q < base) (pairs : List (Fin S × Fin S)) (hnd : pairs.Nodup) :
    let res := buildFWRound r tab base pairs
    res.1.length = 2 * pairs.length ∧
    WfGates base res.1 ∧
    (∀ p q, res.2 p q < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base →
      ∀ pq ∈ pairs,
        (res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
          (res.2 pq.1 pq.2) false =
        (x.getD (tab pq.1 pq.2) false && (x.getD (tab pq.1 r) false || x.getD (tab r pq.2) false)) := by
  induction pairs generalizing base with
  | nil =>
    refine ⟨by simp [buildFWRound], wfGates_nil base, fun p q => by simpa [buildFWRound] using htab p q,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    rw [List.nodup_cons] at hnd
    let g1 : Gate := ⟨GateOp.or, [tab p r, tab r q]⟩
    let g2 : Gate := ⟨GateOp.and, [tab p q, base]⟩
    let res := buildFWRound r tab (base + 2) rest
    have hih := ih (base + 2) (fun a b => lt_trans (htab a b) (by omega)) hnd.2
    change (g1 :: g2 :: res.1).length = 2 * ((p, q) :: rest).length ∧
      WfGates base (g1 :: g2 :: res.1) ∧
      (∀ p' q', (if p' = p ∧ q' = q then base + 1 else res.2 p' q') < base + (g1 :: g2 :: res.1).length) ∧
      ∀ x : List Bool, x.length = base →
        ∀ pq ∈ (p, q) :: rest,
          ((g1 :: g2 :: res.1).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
            (if pq.1 = p ∧ pq.2 = q then base + 1 else res.2 pq.1 pq.2) false =
          (x.getD (tab pq.1 pq.2) false && (x.getD (tab pq.1 r) false || x.getD (tab r pq.2) false))
    have hlen_res : res.1.length = 2 * rest.length := hih.1
    refine ⟨by simp only [List.length_cons, hlen_res]; omega, ?_, ?_, ?_⟩
    · have hcons : g1 :: g2 :: res.1 = ([g1] ++ [g2]) ++ res.1 := rfl
      rw [hcons]
      have hwf1 : WfGates base [g1] := wfGates_singleton_bin GateOp.or (Or.inr rfl) (htab p r) (htab r q)
      have hwf2 : WfGates (base + 1) [g2] := wfGates_singleton_bin GateOp.and (Or.inl rfl) (lt_trans (htab p q) (Nat.lt_succ_self _)) (Nat.lt_succ_self _)
      have hwf12 : WfGates base ([g1] ++ [g2]) := wfGates_append hwf1 hwf2
      have hlen12 : base + ([g1] ++ [g2]).length = base + 2 := by simp
      exact wfGates_append hwf12 (hlen12 ▸ hih.2.1)
    · intro p' q'
      split_ifs
      · simp only [List.length_cons]; omega
      · have h3 : res.2 p' q' < base + 2 + res.1.length := hih.2.2.1 p' q'
        simp only [List.length_cons]; omega
    · intro x hx pq hpq
      let x1 := ([g1] : List Gate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      let x2 := ([g2] : List Gate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
      have hx1_len : x1.length = base + 1 := by dsimp only [x1]; rw [evalGates_length, hx]; rfl
      have hx2_len : x2.length = base + 2 := by dsimp only [x2]; rw [evalGates_length, hx1_len]; rfl
      have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
        fun u hu => evalGates_prefix [g1] x u (hx ▸ hu)
      have hx2_pref : ∀ u < base + 1, x2.getD u false = x1.getD u false :=
        fun u hu => evalGates_prefix [g2] x1 u (hx1_len ▸ hu)
      have hcons : g1 :: g2 :: res.1 = ([g1] ++ [g2]) ++ res.1 := rfl
      rw [hcons, evalGates_append, evalGates_append]
      rcases List.mem_cons.mp hpq with rfl | hrest
      · simp only [true_and, ↓reduceIte]
        rw [evalGates_prefix res.1 x2 (base + 1) (by rw [hx2_len]; omega)]
        have hg2 : x2.getD (base + 1) false = GateOp.and.eval [x1.getD (tab p q) false, x1.getD base false] := by
          dsimp only [x2, g2]; rw [← hx1_len, eval_bin_gate]
        have hg1 : x1.getD base false = GateOp.or.eval [x.getD (tab p r) false, x.getD (tab r q) false] := by
          dsimp only [x1, g1]; rw [← hx, eval_bin_gate]
        rw [hg2, hx1_pref (tab p q) (htab p q), hg1]
        simp [GateOp.eval]
      · have hne : ¬ (pq.1 = p ∧ pq.2 = q) := by
          rintro ⟨h1, h2⟩
          have hpeq : pq = (p, q) := Prod.ext h1 h2
          rw [hpeq] at hrest
          exact hnd.1 hrest
        simp only [hne, ↓reduceIte]
        have hev := hih.2.2.2 x2 hx2_len pq hrest
        rw [hev]
        have hpr : ∀ a b, x2.getD (tab a b) false = x.getD (tab a b) false := by
          intro a b
          rw [hx2_pref (tab a b) (lt_trans (htab a b) (Nat.lt_succ_self _)), hx1_pref (tab a b) (htab a b)]
        rw [hpr, hpr, hpr]

def buildFW {S : Nat} (init : Fin S → Fin S → Nat) (base : Nat) :
    Nat → List Gate × (Fin S → Fin S → Nat)
  | 0 => ([], init)
  | k + 1 =>
    let prev := buildFW init base k
    if hk : k < S then
      let round := buildFWRound ⟨k, hk⟩ prev.2 (base + prev.1.length) (allPairs S S)
      (prev.1 ++ round.1, round.2)
    else prev

lemma buildFW_spec {S : Nat} (init : Fin S → Fin S → Nat) (base : Nat)
    (hinit : ∀ p q, init p q < base) (k : Nat) :
    let res := buildFW init base k
    res.1.length ≤ 2 * k * S * S ∧
    WfGates base res.1 ∧
    (∀ p q, res.2 p q < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base →
      ∀ p q : Fin S,
        (res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD (res.2 p q) false =
        nrIter (fun a b => x.getD (init a b) false) k p q := by
  induction k with
  | zero =>
    refine ⟨by simp [buildFW], wfGates_nil base, fun p q => by simpa [buildFW] using hinit p q,
      fun _ _ _ _ => rfl⟩
  | succ k ih =>
    let prev := buildFW init base k
    have hprev_len : prev.1.length ≤ 2 * k * S * S := ih.1
    by_cases hk : k < S
    · let round := buildFWRound ⟨k, hk⟩ prev.2 (base + prev.1.length) (allPairs S S)
      have hround := buildFWRound_spec ⟨k, hk⟩ prev.2 (base + prev.1.length) ih.2.2.1 (allPairs S S) (allPairs_nodup S S)
      have hround_len : round.1.length = 2 * (S * S) := by rw [← allPairs_length S S]; exact hround.1
      have hdef : buildFW init base (k + 1) = (prev.1 ++ round.1, round.2) := by
        simp only [buildFW, hk, ↓reduceDIte, prev, round]
      dsimp only
      rw [hdef]
      refine ⟨?_, wfGates_append ih.2.1 hround.2.1, ?_, ?_⟩
      · simp only [List.length_append, hround_len]
        have heq : 2 * (k + 1) * S * S = 2 * k * S * S + 2 * (S * S) := by ring
        omega
      · intro p q
        have h : round.2 p q < base + prev.1.length + round.1.length := hround.2.2.1 p q
        simp only [List.length_append]; omega
      · intro x hx p q
        let x1 := prev.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        have hx1_len : x1.length = base + prev.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
        rw [evalGates_append]
        have hev := hround.2.2.2 x1 hx1_len (p, q) (allPairs_mem (p, q))
        rw [hev]
        dsimp [nrIter]
        simp only [hk, ↓reduceDIte]
        rw [ih.2.2.2 x hx p q, ih.2.2.2 x hx p ⟨k, hk⟩, ih.2.2.2 x hx ⟨k, hk⟩ q]
    · have hdef : buildFW init base (k + 1) = prev := by
        simp only [buildFW, hk, ↓reduceDIte, prev]
      dsimp only
      rw [hdef]
      refine ⟨?_, ih.2.1, ih.2.2.1, ?_⟩
      · have : 2 * k * S * S ≤ 2 * (k + 1) * S * S := by
          have : 2 * (k + 1) * S * S = 2 * k * S * S + 2 * S * S := by ring
          omega
        omega
      · intro x hx p q
        dsimp [nrIter]
        simp only [hk, ↓reduceDIte]
        exact ih.2.2.2 x hx p q

def validHeights {n : Nat} (g : Fin (n + 1) → Fin 3) (u : Fin (n + 1)) (a : Fin 3) : List (Fin (H_dim n)) :=
  (List.finRange (H_dim n)).filter (fun t => decide (3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a))

lemma validHeights_mem {n : Nat} (g : Fin (n + 1) → Fin 3) (u : Fin (n + 1)) (a : Fin 3)
    (t : Fin (H_dim n)) :
    t ∈ validHeights g u a ↔ 3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a := by
  simp [validHeights]

lemma validHeights_sum_colors {n : Nat} (g : Fin (n + 1) → Fin 3) (u : Fin (n + 1)) :
    ∑ a : Fin 3, (validHeights g u a).length ≤ H_dim n := by
  have hgen : ∀ (l : List (Fin (H_dim n))),
      ∑ a : Fin 3, (l.filter (fun t => decide (3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a))).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.filter_cons, List.length_cons]
      have h1 : ∑ a : Fin 3,
          (if decide (3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a) = true
           then t :: l.filter (fun t' => decide (3 ≤ t'.val ∧ t'.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t') = a))
           else l.filter (fun t' => decide (3 ≤ t'.val ∧ t'.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t') = a))).length =
          (∑ a : Fin 3, if decide (3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a) = true then 1 else 0) +
          ∑ a : Fin 3, (l.filter (fun t' => decide (3 ≤ t'.val ∧ t'.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t') = a))).length := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        split_ifs <;> simp [Nat.add_comm]
      rw [h1]
      have hle1 : (∑ a : Fin 3, if decide (3 ≤ t.val ∧ t.val ≤ 2 * n + 5 ∧ shiftColorZ (g u) (hVal n t) = a) = true then 1 else 0) ≤ 1 := by
        rw [Fin.sum_univ_three]
        generalize shiftColorZ (g u) (hVal n t) = c
        fin_cases c <;> by_cases hbd : 3 ≤ t.val ∧ t.val ≤ 2 * n + 5 <;> simp [hbd]
      omega
  have := hgen (List.finRange (H_dim n))
  simpa [validHeights] using this

def buildNinePairs {n : Nat} (trueW : Nat) (wSel : Nat)
    (nrTab : Fin (S_dim n) → Fin (S_dim n) → Nat) (u v : Fin (n + 1)) (base : Nat) :
    List (Fin (H_dim n) × Fin (H_dim n)) → List Gate × List Nat
  | [] => ([], [])
  | (tu, tv) :: rest =>
    let r1 : List Gate × Nat :=
      if htu : tu.val + 1 < H_dim n then
        if htv : tv.val + 1 < H_dim n then
          let s0 := srcNode n
          let t0 := botNode n
          let a1 := varNode n u tu
          let b1 := varNode n u ⟨tu.val + 1, htu⟩
          let a2 := varNode n v tv
          let b2 := varNode n v ⟨tv.val + 1, htv⟩
          andList base trueW [wSel, nrTab s0 t0, nrTab s0 b1, nrTab s0 b2,
            nrTab a1 t0, nrTab a1 b1, nrTab a1 b2, nrTab a2 t0, nrTab a2 b1, nrTab a2 b2]
        else ([], trueW)
      else ([], trueW)
    let r2 := buildNinePairs trueW wSel nrTab u v (base + r1.1.length) rest
    (r1.1 ++ r2.1, r1.2 :: r2.2)

lemma buildNinePairs_spec {n : Nat} (trueW wSel : Nat)
    (nrTab : Fin (S_dim n) → Fin (S_dim n) → Nat) (u v : Fin (n + 1)) (base : Nat)
    (htrue : trueW < base) (hwSel : wSel < base) (hnr : ∀ p q, nrTab p q < base)
    (pairs : List (Fin (H_dim n) × Fin (H_dim n)))
    (hpairs : ∀ p ∈ pairs, p.1.val + 1 < H_dim n ∧ p.2.val + 1 < H_dim n) :
    let res := buildNinePairs trueW wSel nrTab u v base pairs
    res.1.length ≤ 10 * pairs.length ∧
    res.2.length = pairs.length ∧
    WfGates base res.1 ∧
    (∀ w ∈ res.2, w < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base → x.getD trueW false = true →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      res.2.any (fun w => wfin.getD w false) = true ↔
        ∃ p ∈ pairs, ∃ htu : p.1.val + 1 < H_dim n, ∃ htv : p.2.val + 1 < H_dim n,
          let s0 := srcNode n; let t0 := botNode n
          let a1 := varNode n u p.1; let b1 := varNode n u ⟨p.1.val + 1, htu⟩
          let a2 := varNode n v p.2; let b2 := varNode n v ⟨p.2.val + 1, htv⟩
          x.getD wSel false = true ∧
          x.getD (nrTab s0 t0) false = true ∧ x.getD (nrTab s0 b1) false = true ∧ x.getD (nrTab s0 b2) false = true ∧
          x.getD (nrTab a1 t0) false = true ∧ x.getD (nrTab a1 b1) false = true ∧ x.getD (nrTab a1 b2) false = true ∧
          x.getD (nrTab a2 t0) false = true ∧ x.getD (nrTab a2 b1) false = true ∧ x.getD (nrTab a2 b2) false = true := by
  induction pairs generalizing base with
  | nil =>
    refine ⟨by simp [buildNinePairs], rfl, wfGates_nil base, fun _ h => (List.not_mem_nil h).elim,
      fun _ _ _ => by simp [buildNinePairs]⟩
  | cons pq rest ih =>
    rcases pq with ⟨tu, tv⟩
    have hbd := hpairs (tu, tv) (by simp)
    have htu : tu.val + 1 < H_dim n := hbd.1
    have htv : tv.val + 1 < H_dim n := hbd.2
    let s0 := srcNode n
    let t0 := botNode n
    let a1 := varNode n u tu
    let b1 := varNode n u ⟨tu.val + 1, htu⟩
    let a2 := varNode n v tv
    let b2 := varNode n v ⟨tv.val + 1, htv⟩
    let ws10 : List Nat := [wSel, nrTab s0 t0, nrTab s0 b1, nrTab s0 b2,
      nrTab a1 t0, nrTab a1 b1, nrTab a1 b2, nrTab a2 t0, nrTab a2 b1, nrTab a2 b2]
    have hws10_lt : ∀ w ∈ ws10, w < base := by
      intro w hw
      simp only [ws10, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hwSel
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
      · exact hnr _ _
    let r1 := andList base trueW ws10
    have hr1 := andList_spec base trueW ws10 htrue hws10_lt
    have hr1_len : r1.1.length ≤ 10 := hr1.1
    let r2 := buildNinePairs trueW wSel nrTab u v (base + r1.1.length) rest
    have hih := ih (base + r1.1.length)
      (lt_of_lt_of_le htrue (Nat.le_add_right _ _))
      (lt_of_lt_of_le hwSel (Nat.le_add_right _ _))
      (fun p q => lt_of_lt_of_le (hnr p q) (Nat.le_add_right _ _))
      (fun p hp => hpairs p (by simp [hp]))
    have hdef : buildNinePairs trueW wSel nrTab u v base ((tu, tv) :: rest) = (r1.1 ++ r2.1, r1.2 :: r2.2) := by
      simp only [buildNinePairs, htu, htv, ↓reduceDIte, r1, r2, ws10, s0, t0, a1, b1, a2, b2]
    dsimp only
    rw [hdef]
    have hr2_len : r2.1.length ≤ 10 * rest.length := hih.1
    have hr2_ol : r2.2.length = rest.length := hih.2.1
    refine ⟨?_, by simp [hr2_ol], wfGates_append hr1.2.2.1 hih.2.2.1, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw2
      · have h : r1.2 < base + r1.1.length := hr1.2.1
        simp only [List.length_append]; omega
      · have h : w < base + r1.1.length + r2.1.length := hih.2.2.2.1 w hw2
        simp only [List.length_append]; omega
    · intro x hx hxtrue
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      have hx1_len : x1.length = base + r1.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
      have hx1_pref : ∀ i < base, x1.getD i false = x.getD i false :=
        fun i hi => evalGates_prefix r1.1 x i (hx ▸ hi)
      dsimp only
      rw [evalGates_append]
      simp only [List.any_cons, Bool.or_eq_true]
      rw [evalGates_prefix r2.1 x1 r1.2 (hx1_len ▸ hr1.2.1)]
      have h1ev := hr1.2.2.2 x hx hxtrue
      rw [h1ev]
      have h2ev := hih.2.2.2.2 x1 hx1_len (by rw [hx1_pref trueW htrue]; exact hxtrue)
      dsimp only at h2ev
      rw [h2ev]
      have hsame : ∀ w < base, x1.getD w false = x.getD w false := hx1_pref
      simp only [ws10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro (⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨p, hp, htu', htv', h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
        · exact ⟨(tu, tv), Or.inl rfl, htu, htv, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · refine ⟨p, Or.inr hp, htu', htv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rwa [hsame _ hwSel] at h0
          · rwa [hsame _ (hnr _ _)] at h1
          · rwa [hsame _ (hnr _ _)] at h2
          · rwa [hsame _ (hnr _ _)] at h3
          · rwa [hsame _ (hnr _ _)] at h4
          · rwa [hsame _ (hnr _ _)] at h5
          · rwa [hsame _ (hnr _ _)] at h6
          · rwa [hsame _ (hnr _ _)] at h7
          · rwa [hsame _ (hnr _ _)] at h8
          · rwa [hsame _ (hnr _ _)] at h9
      · rintro ⟨p, rfl | hp, htu', htv', h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · exact Or.inl ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · refine Or.inr ⟨p, hp, htu', htv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rwa [hsame _ hwSel]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]
          · rwa [hsame _ (hnr _ _)]

def allTapKeys (n : Nat) : List (Fin (n + 1) × Fin 3 × Fin (n + 1) × Fin 3) :=
  (List.finRange (n + 1)).flatMap fun u =>
    (List.finRange 3).flatMap fun a =>
      (List.finRange (n + 1)).flatMap fun v =>
        (List.finRange 3).map fun c => (u, a, v, c)

lemma allTapKeys_mem {n : Nat} (u : Fin (n + 1)) (a : Fin 3) (v : Fin (n + 1)) (c : Fin 3) :
    (u, a, v, c) ∈ allTapKeys n := by
  simp [allTapKeys]

lemma allTapKeys_length (n : Nat) : (allTapKeys n).length = 9 * (n + 1) * (n + 1) := by
  simp [allTapKeys, List.length_flatMap]; ring

lemma allTapKeys_nodup (n : Nat) : (allTapKeys n).Nodup := by
  unfold allTapKeys
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => (List.nodup_finRange 3).map (fun _ _ h => by cases h; rfl), ?_⟩
      exact (List.nodup_finRange (n + 1)).imp (fun {v1 v2} hne p hp1 hp2 => by
        obtain ⟨c1, _, hc1⟩ := List.mem_map.mp hp1
        obtain ⟨c2, _, hc2⟩ := List.mem_map.mp hp2
        have := hc1.trans hc2.symm; cases this; exact hne rfl)
    · exact (List.nodup_finRange 3).imp (fun {a1 a2} hne p hp1 hp2 => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp1 hp2
        obtain ⟨v1, c1, hc1⟩ := hp1; obtain ⟨v2, c2, hc2⟩ := hp2
        have := hc1.trans hc2.symm; cases this; exact hne rfl)
  · exact (List.nodup_finRange (n + 1)).imp (fun {u1 u2} hne p hp1 hp2 => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp1 hp2
      obtain ⟨a1, v1, c1, hc1⟩ := hp1; obtain ⟨a2, v2, c2, hc2⟩ := hp2
      have := hc1.trans hc2.symm; cases this; exact hne rfl)

def buildClassTaps {n : Nat} (falseW trueW wSel : Nat) (g : Fin (n + 1) → Fin 3)
    (nrTab : Fin (S_dim n) → Fin (S_dim n) → Nat) (base : Nat) :
    List (Fin (n + 1) × Fin 3 × Fin (n + 1) × Fin 3) →
    List Gate × (Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat)
  | [] => ([], fun _ _ _ _ => falseW)
  | (u, a, v, c) :: rest =>
    let pairs := (validHeights g u a).flatMap fun tu => (validHeights g v c).map fun tv => (tu, tv)
    let r1 := buildNinePairs trueW wSel nrTab u v base pairs
    let r2 := orList (base + r1.1.length) falseW r1.2
    let base2 := base + r1.1.length + r2.1.length
    let r3 := buildClassTaps falseW trueW wSel g nrTab base2 rest
    (r1.1 ++ r2.1 ++ r3.1,
     fun u' a' v' c' => if u' = u ∧ a' = a ∧ v' = v ∧ c' = c then r2.2 else r3.2 u' a' v' c')

lemma buildClassTaps_spec {n : Nat} (falseW trueW wSel : Nat) (g : Fin (n + 1) → Fin 3)
    (nrTab : Fin (S_dim n) → Fin (S_dim n) → Nat) (base : Nat)
    (hfalse : falseW < base) (htrue : trueW < base) (hwSel : wSel < base)
    (hnr : ∀ p q, nrTab p q < base)
    (keys : List (Fin (n + 1) × Fin 3 × Fin (n + 1) × Fin 3)) (hnd : keys.Nodup) :
    let res := buildClassTaps falseW trueW wSel g nrTab base keys
    res.1.length ≤ (keys.map fun k => 11 * (validHeights g k.1 k.2.1).length * (validHeights g k.2.2.1 k.2.2.2).length).sum ∧
    WfGates base res.1 ∧
    (∀ u a v c, res.2 u a v c < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base → x.getD falseW false = false → x.getD trueW false = true →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      ∀ k ∈ keys, wfin.getD (res.2 k.1 k.2.1 k.2.2.1 k.2.2.2) false = true ↔
        ∃ tu ∈ validHeights g k.1 k.2.1, ∃ tv ∈ validHeights g k.2.2.1 k.2.2.2,
          ∃ htu : tu.val + 1 < H_dim n, ∃ htv : tv.val + 1 < H_dim n,
            let s0 := srcNode n; let t0 := botNode n
            let a1 := varNode n k.1 tu; let b1 := varNode n k.1 ⟨tu.val + 1, htu⟩
            let a2 := varNode n k.2.2.1 tv; let b2 := varNode n k.2.2.1 ⟨tv.val + 1, htv⟩
            x.getD wSel false = true ∧
            x.getD (nrTab s0 t0) false = true ∧ x.getD (nrTab s0 b1) false = true ∧ x.getD (nrTab s0 b2) false = true ∧
            x.getD (nrTab a1 t0) false = true ∧ x.getD (nrTab a1 b1) false = true ∧ x.getD (nrTab a1 b2) false = true ∧
            x.getD (nrTab a2 t0) false = true ∧ x.getD (nrTab a2 b1) false = true ∧ x.getD (nrTab a2 b2) false = true := by
  induction keys generalizing base with
  | nil =>
    refine ⟨by simp [buildClassTaps], wfGates_nil base, fun _ _ _ _ => by simpa [buildClassTaps] using hfalse,
      fun _ _ _ _ _ hk => (List.not_mem_nil hk).elim⟩
  | cons key rest ih =>
    rcases key with ⟨u, a, v, c⟩
    rw [List.nodup_cons] at hnd
    let pairs := (validHeights g u a).flatMap fun tu => (validHeights g v c).map fun tv => (tu, tv)
    have hpairs_len : pairs.length = (validHeights g u a).length * (validHeights g v c).length := by
      simp [pairs, List.length_flatMap]
    have hpairs_bd : ∀ p ∈ pairs, p.1.val + 1 < H_dim n ∧ p.2.val + 1 < H_dim n := by
      intro p hp
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨tu, htu, tv, htv, rfl⟩ := hp
      have h1 := (validHeights_mem g u a tu).mp htu
      have h2 := (validHeights_mem g v c tv).mp htv
      dsimp [H_dim]; omega
    let r1 := buildNinePairs trueW wSel nrTab u v base pairs
    have hr1 := buildNinePairs_spec trueW wSel nrTab u v base htrue hwSel hnr pairs hpairs_bd
    let r2 := orList (base + r1.1.length) falseW r1.2
    have hr2 := orList_spec (base + r1.1.length) falseW r1.2 (lt_of_lt_of_le hfalse (Nat.le_add_right _ _)) hr1.2.2.2.1
    let base2 := base + r1.1.length + r2.1.length
    let r3 := buildClassTaps falseW trueW wSel g nrTab base2 rest
    have hih := ih base2
      (by dsimp only [base2]; omega)
      (by dsimp only [base2]; omega)
      (by dsimp only [base2]; omega)
      (fun p q => by have := hnr p q; dsimp only [base2]; omega) hnd.2
    have hdef : buildClassTaps falseW trueW wSel g nrTab base ((u, a, v, c) :: rest) =
        (r1.1 ++ r2.1 ++ r3.1, fun u' a' v' c' => if u' = u ∧ a' = a ∧ v' = v ∧ c' = c then r2.2 else r3.2 u' a' v' c') := rfl
    dsimp only
    rw [hdef]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      have h1 : r1.1.length ≤ 10 * pairs.length := hr1.1
      have h2 : r2.1.length ≤ r1.2.length := hr2.1
      have h2' : r1.2.length = pairs.length := hr1.2.1
      have h3 : r3.1.length ≤ (rest.map fun k => 11 * (validHeights g k.1 k.2.1).length * (validHeights g k.2.2.1 k.2.2.2).length).sum := hih.1
      have hmul : 11 * (validHeights g u a).length * (validHeights g v c).length = 11 * pairs.length := by
        rw [hpairs_len]; ring
      omega
    · have hlen12 : base + (r1.1 ++ r2.1).length = base2 := by simp only [base2, List.length_append, Nat.add_assoc]
      exact wfGates_append (wfGates_append hr1.2.2.1 hr2.2.2.1) (hlen12 ▸ hih.2.1)
    · intro u' a' v' c'
      dsimp only
      split_ifs
      · have h : r2.2 < base + r1.1.length + r2.1.length := hr2.2.1
        simp only [List.length_append]; omega
      · have h : r3.2 u' a' v' c' < base2 + r3.1.length := hih.2.2.1 u' a' v' c'
        dsimp only [base2] at h; simp only [List.length_append]; omega
    · intro x hx hxfalse hxtrue k hk
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      let x2 := r2.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
      have hx1_len : x1.length = base + r1.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
      have hx2_len : x2.length = base2 := by dsimp only [x2, base2]; rw [evalGates_length, hx1_len]
      have hx1_pref : ∀ i < base, x1.getD i false = x.getD i false :=
        fun i hi => evalGates_prefix r1.1 x i (hx ▸ hi)
      have hx2_pref : ∀ i < base + r1.1.length, x2.getD i false = x1.getD i false :=
        fun i hi => evalGates_prefix r2.1 x1 i (hx1_len ▸ hi)
      dsimp only
      rw [evalGates_append, evalGates_append]
      rcases List.mem_cons.mp hk with rfl | hkrest
      · simp only [true_and, ↓reduceIte]
        rw [evalGates_prefix r3.1 x2 r2.2 (hx2_len ▸ hr2.2.1)]
        rw [hr2.2.2.2 x1 hx1_len (by rw [hx1_pref falseW hfalse]; exact hxfalse)]
        have h1ev := hr1.2.2.2.2 x hx hxtrue
        dsimp only at h1ev
        rw [h1ev]
        constructor
        · rintro ⟨p, hp, htu, htv, hrest⟩
          simp only [pairs, List.mem_flatMap, List.mem_map] at hp
          obtain ⟨tu, htu_m, tv, htv_m, rfl⟩ := hp
          exact ⟨tu, htu_m, tv, htv_m, htu, htv, hrest⟩
        · rintro ⟨tu, htu_m, tv, htv_m, htu, htv, hrest⟩
          refine ⟨(tu, tv), ?_, htu, htv, hrest⟩
          simp only [pairs, List.mem_flatMap, List.mem_map]
          exact ⟨tu, htu_m, tv, htv_m, rfl⟩
      · have hne : ¬ (k.1 = u ∧ k.2.1 = a ∧ k.2.2.1 = v ∧ k.2.2.2 = c) := by
          rintro ⟨h1, h2, h3, h4⟩
          have hkeq : k = (u, a, v, c) := by rcases k with ⟨u', a', v', c'⟩; dsimp at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
          rw [hkeq] at hkrest; exact hnd.1 hkrest
        simp only [hne, ↓reduceIte]
        have h3ev := hih.2.2.2 x2 hx2_len
          (by rw [hx2_pref falseW (lt_of_lt_of_le hfalse (Nat.le_add_right _ _)), hx1_pref falseW hfalse]; exact hxfalse)
          (by rw [hx2_pref trueW (lt_of_lt_of_le htrue (Nat.le_add_right _ _)), hx1_pref trueW htrue]; exact hxtrue)
          k hkrest
        dsimp only at h3ev
        rw [h3ev]
        have hsame : ∀ i < base, x2.getD i false = x.getD i false :=
          fun i hi => (hx2_pref i (lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans (hx1_pref i hi)
        simp_rw [hsame _ hwSel, hsame _ (hnr _ _)]

lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma buildClassTaps_all_bound {n : Nat} (g : Fin (n + 1) → Fin 3) :
    ((allTapKeys n).map fun k => 11 * (validHeights g k.1 k.2.1).length * (validHeights g k.2.2.1 k.2.2.2).length).sum ≤
    11 * (S_dim n) ^ 2 := by
  have hsum_u : ∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length ≤ (n + 1) * H_dim n := by
    calc ∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length
        ≤ ∑ _u : Fin (n + 1), H_dim n := Finset.sum_le_sum (fun u _ => validHeights_sum_colors g u)
      _ = (n + 1) * H_dim n := by simp
  have hmap : ((allTapKeys n).map fun k => 11 * (validHeights g k.1 k.2.1).length * (validHeights g k.2.2.1 k.2.2.2).length).sum =
      11 * (∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length) *
           (∑ v : Fin (n + 1), ∑ c : Fin 3, (validHeights g v c).length) := by
    calc ((allTapKeys n).map fun k => 11 * (validHeights g k.1 k.2.1).length * (validHeights g k.2.2.1 k.2.2.2).length).sum
        = ∑ u : Fin (n + 1), ∑ a : Fin 3, ∑ v : Fin (n + 1), ∑ c : Fin 3,
            11 * (validHeights g u a).length * (validHeights g v c).length := by
            simp only [allTapKeys, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, ← Fin.sum_univ_def]
      _ = 11 * (∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length) *
               (∑ v : Fin (n + 1), ∑ c : Fin 3, (validHeights g v c).length) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro v _
            apply Finset.sum_congr rfl; intro c _
            ring
  rw [hmap]
  have hleS : (n + 1) * H_dim n ≤ S_dim n := by dsimp [S_dim]; omega
  have h1 : ∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length ≤ S_dim n := le_trans hsum_u hleS
  have hsq : (∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length) *
      (∑ v : Fin (n + 1), ∑ c : Fin 3, (validHeights g v c).length) ≤ (S_dim n) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul h1 h1
  calc 11 * (∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length) *
          (∑ v : Fin (n + 1), ∑ c : Fin 3, (validHeights g v c).length)
      = 11 * ((∑ u : Fin (n + 1), ∑ a : Fin 3, (validHeights g u a).length) *
              (∑ v : Fin (n + 1), ∑ c : Fin 3, (validHeights g v c).length)) := by ring
    _ ≤ 11 * (S_dim n) ^ 2 := Nat.mul_le_mul_left 11 hsq

def inA (v : Fin (n + 1)) (c : Fin 3) : Nat := v.val * 3 + c.val

def inW {b : Nat} (L : Fin b → Nat) (n : Nat) (i : Fin b) (j : Fin (2 * L i + 1)) : Nat :=
  3 * (n + 1) + (((List.finRange b).take i.val).map (fun k => 2 * L k + 1)).sum + j.val

lemma inBits_spec {n b : Nat} (L : Fin b → Nat) (A : Fin (n + 1) → Fin 3 → Bool)
    (W : (i : Fin b) → Fin (2 * L i + 1) → Bool) :
    let xs := ((List.finRange (n + 1)).flatMap (fun v => List.ofFn (A v))) ++
      ((List.finRange b).flatMap (fun i => List.ofFn (W i))) ++ [false, true]
    let falseW := 3 * (n + 1) + ∑ i : Fin b, (2 * L i + 1)
    xs.length = falseW + 2 ∧
    (∀ v c, inA v c < 3 * (n + 1) ∧ xs.getD (inA v c) false = A v c) ∧
    (∀ i j, inW L n i j < falseW ∧ xs.getD (inW L n i j) false = W i j) ∧
    xs.getD falseW false = false ∧
    xs.getD (falseW + 1) false = true := by
  intro xs falseW
  let pA := (List.finRange (n + 1)).flatMap (fun v => List.ofFn (A v))
  let pW := (List.finRange b).flatMap (fun i => List.ofFn (W i))
  have hpA_len : pA.length = 3 * (n + 1) := by
    simp [pA, List.length_flatMap]; ring
  have hpW_len : pW.length = ∑ i : Fin b, (2 * L i + 1) := by
    simp only [pW, List.length_flatMap, List.length_ofFn, Fin.sum_univ_def]
  have hxs_len : xs.length = falseW + 2 := by
    have : xs = pA ++ pW ++ [false, true] := rfl
    rw [this, List.length_append, List.length_append, hpA_len, hpW_len]; rfl
  have hpA_get : ∀ v c, inA v c < 3 * (n + 1) ∧ pA.getD (inA v c) false = A v c := by
    intro v c
    have hlt : inA v c < 3 * (n + 1) := by
      dsimp [inA]; have := v.isLt; have := c.isLt; omega
    refine ⟨hlt, ?_⟩
    have hgen : ∀ (l : List (Fin (n + 1))) (idx : Nat) (hidx : idx < l.length) (c : Fin 3),
        (l.flatMap (fun r => List.ofFn (A r))).getD (idx * 3 + c.val) false = A l[idx] c := by
      intro l
      induction l with
      | nil => intro idx hidx; cases hidx
      | cons r l ih =>
        intro idx hidx c
        cases idx with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
          have hc : c.val < (List.ofFn (A r)).length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc, List.getElem?_ofFn]; simp
        | succ idx =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hlen_r : (List.ofFn (A r)).length = 3 := by simp
          have hge : (List.ofFn (A r)).length ≤ (idx + 1) * 3 + c.val := by rw [hlen_r]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen_r]
          have hsub : (idx + 1) * 3 + c.val - 3 = idx * 3 + c.val := by omega
          rw [hsub, ← List.getD_eq_getElem?_getD]
          exact ih idx (by simp at hidx; omega) c
    have h1 := hgen (List.finRange (n + 1)) v.val (by rw [List.length_finRange]; exact v.isLt) c
    simpa [pA, inA] using h1
  have hpW_get : ∀ i j, (((List.finRange b).take i.val).map (fun k => 2 * L k + 1)).sum + j.val < pW.length ∧
      pW.getD ((((List.finRange b).take i.val).map (fun k => 2 * L k + 1)).sum + j.val) false = W i j := by
    intro i j
    have hgen : ∀ (l : List (Fin b)) (idx : Nat) (hidx : idx < l.length) (jv : Nat) (hj : jv < 2 * L l[idx] + 1),
        (((l.take idx).map (fun k => 2 * L k + 1)).sum + jv < (l.flatMap (fun k => List.ofFn (W k))).length) ∧
        (l.flatMap (fun k => List.ofFn (W k))).getD (((l.take idx).map (fun k => 2 * L k + 1)).sum + jv) false = W l[idx] ⟨jv, hj⟩ := by
      intro l
      induction l with
      | nil => intro idx hidx; cases hidx
      | cons r l ih =>
        intro idx hidx jv hj
        cases idx with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons, List.getElem_cons_zero]
          have hj' : jv < (List.ofFn (W r)).length := by rw [List.length_ofFn]; exact hj
          refine ⟨by rw [List.length_append]; omega, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj', List.getElem?_ofFn]
          have hjlt : jv < 2 * L r + 1 := hj
          simp only [hjlt, ↓reduceDIte, Option.getD_some]
        | succ idx =>
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.getElem_cons_succ]
          have hlen_r : (List.ofFn (W r)).length = 2 * L r + 1 := by simp
          have hih := ih idx (by simp at hidx; omega) jv hj
          refine ⟨by rw [List.length_append, hlen_r]; omega, ?_⟩
          have hge : (List.ofFn (W r)).length ≤ (2 * L r + 1) + (((l.take idx).map (fun k => 2 * L k + 1)).sum + jv) := by
            rw [hlen_r]; omega
          have hassoc : 2 * L r + 1 + ((l.take idx).map (fun k => 2 * L k + 1)).sum + jv =
              (2 * L r + 1) + (((l.take idx).map (fun k => 2 * L k + 1)).sum + jv) := by omega
          rw [hassoc, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen_r, Nat.add_sub_cancel_left,
            ← List.getD_eq_getElem?_getD]
          exact hih.2
    have h1 := hgen (List.finRange b) i.val (by rw [List.length_finRange]; exact i.isLt) j.val (by simpa using j.isLt)
    have hfin : (List.finRange b)[i.val]'(by rw [List.length_finRange]; exact i.isLt) = i := by simp
    refine ⟨h1.1, ?_⟩
    rw [h1.2]
    generalize_proofs hpf1 hpf2
    revert hpf2
    rw [hfin]
    intro _; rfl
  refine ⟨hxs_len, fun v c => ?_, fun i j => ?_, ?_, ?_⟩
  · have ⟨hlt, hget⟩ := hpA_get v c
    refine ⟨hlt, ?_⟩
    have hxs_eq : xs = pA ++ (pW ++ [false, true]) := by dsimp [xs, pA, pW]; simp [List.append_assoc]
    rw [hxs_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpA_len]; exact hlt),
      ← List.getD_eq_getElem?_getD]
    exact hget
  · have ⟨hltW, hgetW⟩ := hpW_get i j
    have hlt : inW L n i j < falseW := by
      dsimp [inW, falseW]; rw [← hpW_len]; omega
    refine ⟨hlt, ?_⟩
    have hxs_eq : xs = (pA ++ pW) ++ [false, true] := rfl
    rw [hxs_eq, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_append, hpA_len, hpW_len]; exact hlt),
      List.getElem?_append_right (by rw [hpA_len]; dsimp [inW]; omega), hpA_len]
    have hsub : inW L n i j - 3 * (n + 1) = (((List.finRange b).take i.val).map (fun k => 2 * L k + 1)).sum + j.val := by
      dsimp [inW]; omega
    rw [hsub, ← List.getD_eq_getElem?_getD]
    exact hgetW
  · have hxs_eq : xs = (pA ++ pW) ++ [false, true] := rfl
    have hlen12 : (pA ++ pW).length = falseW := by rw [List.length_append, hpA_len, hpW_len]
    rw [hxs_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen12]), hlen12, Nat.sub_self]; rfl
  · have hxs_eq : xs = (pA ++ pW) ++ [false, true] := rfl
    have hlen12 : (pA ++ pW).length = falseW := by rw [List.length_append, hpA_len, hpW_len]
    rw [hxs_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen12]; omega), hlen12]
    have hsub : falseW + 1 - falseW = 1 := by omega
    rw [hsub]; rfl

lemma build_one_class {n m b : Nat} (src dst : Fin m → Fin (n + 1)) (z : Fin b → Fin m → Int)
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (hz_circ : ∀ i, Circ src dst (z i))
    (hz_span : ∀ d, Circ src dst d → ∃ t : Fin b → Int, ∀ e, d e = ∑ i : Fin b, t i * z i e)
    (L : Fin b → Nat) (_hL : ∀ i, L i = ∑ e : Fin m, (z i e).natAbs)
    (jvec : (i : Fin b) → Fin (2 * L i + 1))
    (base : Nat) (hbase : 3 * (n + 1) + (∑ i : Fin b, (2 * L i + 1)) + 2 ≤ base) :
    let falseW := 3 * (n + 1) + ∑ i : Fin b, (2 * L i + 1)
    let trueW := falseW + 1
    ∃ (gs : List Gate) (okW : Nat) (tapW : Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat),
      gs.length ≤ 2 * (S_dim n) ^ 3 + 11 * (S_dim n) ^ 2 + b + 1 ∧
      okW < base + gs.length ∧
      (∀ u a v c, tapW u a v c < base + gs.length) ∧
      WfGates base gs ∧
      ∀ (A : Fin (n + 1) → Fin 3 → Bool) (W : (i : Fin b) → Fin (2 * L i + 1) → Bool) (x : List Bool),
        x.length = base →
        (∀ v c, x.getD (inA v c) false = A v c) →
        (∀ i j, x.getD (inW L n i j) false = W i j) →
        x.getD falseW false = false → x.getD trueW false = true →
        let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        let matchesJ := fun (f : Fin (n + 1) → Fin 3) =>
          Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          (∀ i : Fin b, W i (jvec i) = true ∧ ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e)
        (wfin.getD okW false = true ↔ ∃ f, matchesJ f) ∧
        ∀ u a v c, (wfin.getD (tapW u a v c) false = true ↔ ∃ f, matchesJ f ∧ f u = a ∧ f v = c) := by
  classical
  intro falseW trueW
  by_cases hex_g : ∃ g : Fin (n + 1) → Fin 3, Proper src dst g ∧
      ∀ i : Fin b, ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst g e
  · obtain ⟨g, hg, hgj⟩ := hex_g
    have hsame_good : ∀ (A : Fin (n + 1) → Fin 3 → Bool) (f : Fin (n + 1) → Fin 3),
        (Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          ∀ i : Fin b, ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e) ↔
        Good src dst g A f := by
      intro A f
      constructor
      · rintro ⟨hfP, hfA, hfj⟩
        refine ⟨hfP, hfA, fun d hd => ?_⟩
        obtain ⟨t, ht⟩ := hz_span d hd
        have hstep_i : ∀ i : Fin b, (∑ e : Fin m, z i e * Step src dst f e) = ∑ e : Fin m, z i e * Step src dst g e := by
          intro i; have h1 := hfj i; have h2 := hgj i; omega
        calc (∑ e : Fin m, d e * Step src dst f e)
            = ∑ e : Fin m, (∑ i : Fin b, t i * z i e) * Step src dst f e := by
                apply Finset.sum_congr rfl; intro e _; rw [ht e]
          _ = ∑ i : Fin b, t i * (∑ e : Fin m, z i e * Step src dst f e) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro e _; ring
          _ = ∑ i : Fin b, t i * (∑ e : Fin m, z i e * Step src dst g e) := by
                apply Finset.sum_congr rfl; intro i _; rw [hstep_i i]
          _ = ∑ e : Fin m, (∑ i : Fin b, t i * z i e) * Step src dst g e := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro i _; ring
          _ = ∑ e : Fin m, d e * Step src dst g e := by
                apply Finset.sum_congr rfl; intro e _; rw [ht e]
      · rintro ⟨hfP, hfA, hfc⟩
        refine ⟨hfP, hfA, fun i => ?_⟩
        rw [hgj i, hfc (z i) (hz_circ i)]
    let wList : List Nat := (List.finRange b).map (fun i => inW L n i (jvec i))
    have hwList_lt : ∀ w ∈ wList, w < base := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      have hbd := (inBits_spec (n := n) L (fun (_ : Fin (n + 1)) (_ : Fin 3) => false) (fun _ _ => false)).2.2.1 i (jvec i)
      have := hbd.1; omega
    let rW := andList base trueW wList
    have hrW := andList_spec base trueW wList (by dsimp [trueW, falseW]; omega) hwList_lt
    have hrW_len : rW.1.length ≤ b := by simpa [wList] using hrW.1
    let b1 := base + rW.1.length
    let initTab : Fin (S_dim n) → Fin (S_dim n) → Nat := fun p q =>
      if p = q ∨ MandEdge src dst g p q then falseW
      else if hcl : ∃ v : Fin (n + 1), ∃ t : Fin (H_dim n), ∃ ht : t.val + 1 < H_dim n,
          p = varNode n v t ∧ q = varNode n v ⟨t.val + 1, ht⟩ then
        let v := Classical.choose hcl
        let t := Classical.choose (Classical.choose_spec hcl)
        inA v (shiftColorZ (g v) (hVal n t))
      else trueW
    have hinit_lt : ∀ p q, initTab p q < b1 := by
      intro p q
      dsimp [initTab]
      split_ifs with h1 h2
      · dsimp [b1, falseW]; omega
      · have hlt : inA (Classical.choose h2) (shiftColorZ (g (Classical.choose h2)) (hVal n (Classical.choose (Classical.choose_spec h2)))) < 3 * (n + 1) := by
          dsimp [inA]; have := (Classical.choose h2).isLt; have := (shiftColorZ (g (Classical.choose h2)) (hVal n (Classical.choose (Classical.choose_spec h2)))).isLt; omega
        dsimp [b1]; omega
      · dsimp [b1, trueW, falseW]; omega
    let rFW := buildFW initTab b1 (S_dim n)
    have hrFW := buildFW_spec initTab b1 hinit_lt (S_dim n)
    have hrFW_len : rFW.1.length ≤ 2 * (S_dim n) ^ 3 := by
      have h := hrFW.1
      have heq : 2 * S_dim n * S_dim n * S_dim n = 2 * (S_dim n) ^ 3 := by ring
      rwa [heq] at h
    let b2 := b1 + rFW.1.length
    let okGate : Gate := ⟨GateOp.and, [rW.2, rFW.2 (srcNode n) (botNode n)]⟩
    have hok_wf : WfGates b2 [okGate] :=
      wfGates_singleton_bin GateOp.and (Or.inl rfl)
        (lt_of_lt_of_le hrW.2.1 (Nat.le_add_right _ _)) (hrFW.2.2.1 (srcNode n) (botNode n))
    let b3 := b2 + 1
    let rTaps := buildClassTaps falseW trueW rW.2 g rFW.2 b3 (allTapKeys n)
    have hrTaps := buildClassTaps_spec falseW trueW rW.2 g rFW.2 b3
      (by dsimp [b3, b2, b1, falseW]; omega)
      (by dsimp [b3, b2, b1, trueW, falseW]; omega)
      (by have : rW.2 < b1 := hrW.2.1; dsimp [b3, b2]; omega)
      (fun p q => by have : rFW.2 p q < b2 := hrFW.2.2.1 p q; dsimp [b3]; omega)
      (allTapKeys n) (allTapKeys_nodup n)
    have hrTaps_len : rTaps.1.length ≤ 11 * (S_dim n) ^ 2 := le_trans hrTaps.1 (buildClassTaps_all_bound g)
    refine ⟨rW.1 ++ rFW.1 ++ [okGate] ++ rTaps.1, b2, rTaps.2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; dsimp [b2, b1]; omega
    · intro u a v c
      have h : rTaps.2 u a v c < b3 + rTaps.1.length := hrTaps.2.2.1 u a v c
      dsimp [b3, b2, b1] at h; simp only [List.length_append, List.length_singleton]; omega
    · have hlen2 : base + (rW.1 ++ rFW.1).length = b2 := by simp [b2, b1, Nat.add_assoc]
      have hlen3 : base + (rW.1 ++ rFW.1 ++ [okGate]).length = b3 := by simp [b3, b2, b1, Nat.add_assoc]
      exact wfGates_append (wfGates_append (wfGates_append hrW.2.2.1 hrFW.2.1) (hlen2 ▸ hok_wf)) (hlen3 ▸ hrTaps.2.1)
    · intro A W x hx hA hW hxF hxT
      let x1 := rW.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      let x2 := rFW.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
      let x3 := ([okGate] : List Gate).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x2
      have hx1_len : x1.length = b1 := by dsimp only [x1, b1]; rw [evalGates_length, hx]
      have hx2_len : x2.length = b2 := by dsimp only [x2, b2]; rw [evalGates_length, hx1_len]
      have hx3_len : x3.length = b3 := by dsimp only [x3, b3]; rw [evalGates_length, hx2_len]; rfl
      have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
        fun u hu => evalGates_prefix rW.1 x u (hx ▸ hu)
      have hx2_pref : ∀ u < b1, x2.getD u false = x1.getD u false :=
        fun u hu => evalGates_prefix rFW.1 x1 u (hx1_len ▸ hu)
      have hx3_pref : ∀ u < b2, x3.getD u false = x2.getD u false :=
        fun u hu => evalGates_prefix [okGate] x2 u (hx2_len ▸ hu)
      have hwSel_ev : x1.getD rW.2 false = true ↔ ∀ i : Fin b, W i (jvec i) = true := by
        rw [hrW.2.2.2 x hx hxT]
        simp only [wList, List.all_map, List.all_eq_true, List.mem_finRange, true_implies, Function.comp_def]
        constructor
        · intro h i; have := h i; rwa [hW i (jvec i)] at this
        · intro h i; rw [hW i (jvec i)]; exact h i
      have hinit_ev : ∀ p q, x1.getD (initTab p q) false = true ↔ ¬ (p = q ∨ ImpEdge src dst g A p q) := by
        intro p q
        dsimp [initTab]
        split_ifs with h1 h2
        · rw [hx1_pref falseW (by dsimp [falseW]; omega), hxF]
          simp only [Bool.false_eq_true, false_iff, not_not]
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · have hv_lt : inA (Classical.choose h2) (shiftColorZ (g (Classical.choose h2)) (hVal n (Classical.choose (Classical.choose_spec h2)))) < base := by
            dsimp [inA]
            have := (Classical.choose h2).isLt
            have := (shiftColorZ (g (Classical.choose h2)) (hVal n (Classical.choose (Classical.choose_spec h2)))).isLt
            omega
          rw [hx1_pref _ hv_lt, hA]
          obtain ⟨ht_ex, hp_eq, hq_eq⟩ := Classical.choose_spec (Classical.choose_spec h2)
          constructor
          · intro htrue_a hbad
            rcases hbad with heq | (hmand | hclimb)
            · exact h1 (Or.inl heq)
            · exact h1 (Or.inr hmand)
            · obtain ⟨v', t', ht', hp', hq', hforb⟩ := hclimb
              have ⟨hv', ht'e⟩ := varNode_inj n (hp_eq.symm.trans hp')
              subst hv'; subst ht'e
              rw [hforb] at htrue_a; exact Bool.false_ne_true htrue_a
          · intro hno
            cases hcol : A (Classical.choose h2) (shiftColorZ (g (Classical.choose h2)) (hVal n (Classical.choose (Classical.choose_spec h2))))
            · exfalso
              exact hno (Or.inr (Or.inr ⟨Classical.choose h2, Classical.choose (Classical.choose_spec h2), ht_ex, hp_eq, hq_eq, hcol⟩))
            · rfl
        · rw [hx1_pref trueW (by dsimp [trueW, falseW]; omega), hxT]
          simp only [true_iff]
          intro hbad
          rcases hbad with heq | (hmand | hclimb)
          · exact h1 (Or.inl heq)
          · exact h1 (Or.inr hmand)
          · obtain ⟨v', t', ht', hp', hq', _⟩ := hclimb
            exact h2 ⟨v', t', ht', hp', hq'⟩
      have hfw_ev : ∀ p q, x2.getD (rFW.2 p q) false = true ↔ ¬ Relation.ReflTransGen (ImpEdge src dst g A) p q := by
        intro p q
        rw [hrFW.2.2.2 x1 hx1_len p q]
        exact nrIter_full_iff (ImpEdge src dst g A) (fun a b => x1.getD (initTab a b) false) hinit_ev p q
      dsimp only
      constructor
      · rw [evalGates_append, evalGates_append, evalGates_append]
        rw [evalGates_prefix rTaps.1 x3 b2 (by rw [hx3_len]; dsimp [b3]; omega)]
        have hok_ev : x3.getD b2 false = (x2.getD rW.2 false && x2.getD (rFW.2 (srcNode n) (botNode n)) false) := by
          dsimp only [x3, okGate]; rw [← hx2_len, eval_bin_gate]; simp [GateOp.eval]
        rw [hok_ev, Bool.and_eq_true, hx2_pref rW.2 hrW.2.1, hwSel_ev, hfw_ev,
          ← exists_validPotZ_iff_not_reach hconn hg]
        constructor
        · rintro ⟨hWall, y, hy, _, _⟩
          have hG := validPotZ_to_good hg hy
          have hM := (hsame_good A _).mpr hG
          exact ⟨fun v => shiftColorZ (g v) (y v), hM.1, hM.2.1, fun i => ⟨hWall i, hM.2.2 i⟩⟩
        · rintro ⟨f, hfP, hfA, hfW⟩
          have hG := (hsame_good A f).mp ⟨hfP, hfA, fun i => (hfW i).2⟩
          obtain ⟨y, hy, h0, h2, _⟩ := good_to_validPotZ hconn hg hG
          exact ⟨fun i => (hfW i).1, y, hy, h0, h2⟩
      · intro u a v c
        rw [evalGates_append, evalGates_append, evalGates_append]
        have ht_ev := hrTaps.2.2.2 x3 hx3_len
          (by rw [hx3_pref falseW (by dsimp [b2, b1, falseW]; omega), hx2_pref falseW (by dsimp [b1, falseW]; omega), hx1_pref falseW (by dsimp [falseW]; omega)]; exact hxF)
          (by rw [hx3_pref trueW (by dsimp [b2, b1, trueW, falseW]; omega), hx2_pref trueW (by dsimp [b1, trueW, falseW]; omega), hx1_pref trueW (by dsimp [trueW, falseW]; omega)]; exact hxT)
          (u, a, v, c) (allTapKeys_mem u a v c)
        dsimp only at ht_ev
        rw [ht_ev]
        have hx3_wSel : x3.getD rW.2 false = true ↔ ∀ i : Fin b, W i (jvec i) = true := by
          rw [hx3_pref rW.2 (lt_of_lt_of_le hrW.2.1 (Nat.le_add_right _ _)), hx2_pref rW.2 hrW.2.1, hwSel_ev]
        have hx3_nr : ∀ p q, x3.getD (rFW.2 p q) false = true ↔ ¬ Relation.ReflTransGen (ImpEdge src dst g A) p q :=
          fun p q => by rw [hx3_pref _ (hrFW.2.2.1 p q), hfw_ev]
        simp_rw [hx3_wSel, hx3_nr]
        constructor
        · rintro ⟨tu, htu_m, tv, htv_m, htu, htv, hWall, h9⟩
          obtain ⟨y, hy, _, _, hyu, hyv⟩ := (exists_validPotZ_pin_iff_nine hconn hg u v tu tv htu htv).mpr h9
          have hG := validPotZ_to_good hg hy
          have hM := (hsame_good A _).mpr hG
          refine ⟨fun w => shiftColorZ (g w) (y w), ⟨hM.1, hM.2.1, fun i => ⟨hWall i, hM.2.2 i⟩⟩, ?_, ?_⟩
          · dsimp only; rw [hyu]; exact ((validHeights_mem g u a tu).mp htu_m).2.2
          · dsimp only; rw [hyv]; exact ((validHeights_mem g v c tv).mp htv_m).2.2
        · rintro ⟨f, ⟨hfP, hfA, hfW⟩, hfu, hfv⟩
          have hG := (hsame_good A f).mp ⟨hfP, hfA, fun i => (hfW i).2⟩
          obtain ⟨y, hy, h0, h2, hycol⟩ := good_to_validPotZ hconn hg hG
          have hlip := validPotZ_lipschitz hg hy
          have hyu_bd : -(n : Int) ≤ y u ∧ y u ≤ (n : Int) + 2 :=
            ⟨by have := lipschitz_diameter hconn y hlip u 0; omega,
             by have := lipschitz_diameter hconn y hlip 0 u; omega⟩
          have hyv_bd : -(n : Int) ≤ y v ∧ y v ≤ (n : Int) + 2 :=
            ⟨by have := lipschitz_diameter hconn y hlip v 0; omega,
             by have := lipschitz_diameter hconn y hlip 0 v; omega⟩
          let tu : Fin (H_dim n) := ⟨(y u + ((n + 3 : Nat) : Int)).toNat, by dsimp [H_dim]; omega⟩
          let tv : Fin (H_dim n) := ⟨(y v + ((n + 3 : Nat) : Int)).toNat, by dsimp [H_dim]; omega⟩
          have htu_val : hVal n tu = y u := by dsimp [tu, hVal]; omega
          have htv_val : hVal n tv = y v := by dsimp [tv, hVal]; omega
          have htu_m : tu ∈ validHeights g u a := by
            rw [validHeights_mem, htu_val, ← hycol u, hfu]
            refine ⟨by dsimp [tu]; omega, by dsimp [tu]; omega, rfl⟩
          have htv_m : tv ∈ validHeights g v c := by
            rw [validHeights_mem, htv_val, ← hycol v, hfv]
            refine ⟨by dsimp [tv]; omega, by dsimp [tv]; omega, rfl⟩
          have htu1 : tu.val + 1 < H_dim n := by dsimp [tu, H_dim]; omega
          have htv1 : tv.val + 1 < H_dim n := by dsimp [tv, H_dim]; omega
          have h9 := (exists_validPotZ_pin_iff_nine hconn hg u v tu tv htu1 htv1).mp ⟨y, hy, h0, h2, htu_val.symm, htv_val.symm⟩
          exact ⟨tu, htu_m, tv, htv_m, htu1, htv1, fun i => (hfW i).1, h9⟩
  · refine ⟨[], falseW, fun _ _ _ _ => falseW, by simp, by dsimp [falseW]; omega,
      fun _ _ _ _ => by dsimp [falseW]; omega, wfGates_nil base, ?_⟩
    intro A W x _ _ _ hxF _
    simp only [List.foldl_nil, hxF, Bool.false_eq_true, false_iff]
    refine ⟨?_, fun u a v c => ?_⟩
    · rintro ⟨f, hfP, _, hfW⟩
      exact hex_g ⟨f, hfP, fun i => (hfW i).2⟩
    · rintro ⟨f, ⟨hfP, _, hfW⟩, _, _⟩
      exact hex_g ⟨f, hfP, fun i => (hfW i).2⟩

def buildCombineTaps {n : Nat} (falseW : Nat) (tapList : List (Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat))
    (base : Nat) : List (Fin (n + 1) × Fin 3 × Fin (n + 1) × Fin 3) →
    List Gate × (Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat)
  | [] => ([], fun _ _ _ _ => falseW)
  | (u, a, v, c) :: rest =>
    let ws := tapList.map (fun t => t u a v c)
    let r1 := orList base falseW ws
    let r2 := buildCombineTaps falseW tapList (base + r1.1.length) rest
    (r1.1 ++ r2.1, fun u' a' v' c' => if u' = u ∧ a' = a ∧ v' = v ∧ c' = c then r1.2 else r2.2 u' a' v' c')

lemma buildCombineTaps_spec {n : Nat} (falseW : Nat)
    (tapList : List (Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat)) (base : Nat)
    (hfalse : falseW < base) (htap : ∀ t ∈ tapList, ∀ u a v c, t u a v c < base)
    (keys : List (Fin (n + 1) × Fin 3 × Fin (n + 1) × Fin 3)) (hnd : keys.Nodup) :
    let res := buildCombineTaps falseW tapList base keys
    res.1.length ≤ keys.length * tapList.length ∧
    WfGates base res.1 ∧
    (∀ u a v c, res.2 u a v c < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base → x.getD falseW false = false →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      ∀ k ∈ keys, wfin.getD (res.2 k.1 k.2.1 k.2.2.1 k.2.2.2) false = true ↔
        ∃ t ∈ tapList, x.getD (t k.1 k.2.1 k.2.2.1 k.2.2.2) false = true := by
  induction keys generalizing base with
  | nil =>
    refine ⟨by simp [buildCombineTaps], wfGates_nil base, fun _ _ _ _ => by simpa [buildCombineTaps] using hfalse,
      fun _ _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons key rest ih =>
    rcases key with ⟨u, a, v, c⟩
    rw [List.nodup_cons] at hnd
    let ws := tapList.map (fun t => t u a v c)
    let r1 := orList base falseW ws
    have hr1 := orList_spec base falseW ws hfalse (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; exact htap t ht u a v c)
    have hr1_len : r1.1.length ≤ tapList.length := by simpa [ws] using hr1.1
    let r2 := buildCombineTaps falseW tapList (base + r1.1.length) rest
    have hih := ih (base + r1.1.length)
      (lt_of_lt_of_le hfalse (Nat.le_add_right _ _))
      (fun t ht u' a' v' c' => lt_of_lt_of_le (htap t ht u' a' v' c') (Nat.le_add_right _ _)) hnd.2
    have hdef : buildCombineTaps falseW tapList base ((u, a, v, c) :: rest) =
        (r1.1 ++ r2.1, fun u' a' v' c' => if u' = u ∧ a' = a ∧ v' = v ∧ c' = c then r1.2 else r2.2 u' a' v' c') := rfl
    dsimp only
    rw [hdef]
    refine ⟨?_, wfGates_append hr1.2.2.1 hih.2.1, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have h2 : r2.1.length ≤ rest.length * tapList.length := hih.1
      have hmul : (rest.length + 1) * tapList.length = rest.length * tapList.length + tapList.length := by ring
      omega
    · intro u' a' v' c'
      dsimp only
      split_ifs
      · have h : r1.2 < base + r1.1.length := hr1.2.1
        simp only [List.length_append]; omega
      · have h : r2.2 u' a' v' c' < base + r1.1.length + r2.1.length := hih.2.2.1 u' a' v' c'
        simp only [List.length_append]; omega
    · intro x hx hxfalse k hk
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      have hx1_len : x1.length = base + r1.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
      have hx1_pref : ∀ i < base, x1.getD i false = x.getD i false :=
        fun i hi => evalGates_prefix r1.1 x i (hx ▸ hi)
      dsimp only
      rw [evalGates_append]
      rcases List.mem_cons.mp hk with rfl | hkrest
      · simp only [true_and, ↓reduceIte]
        rw [evalGates_prefix r2.1 x1 r1.2 (hx1_len ▸ hr1.2.1)]
        rw [hr1.2.2.2 x hx hxfalse]
        simp [ws]
      · have hne : ¬ (k.1 = u ∧ k.2.1 = a ∧ k.2.2.1 = v ∧ k.2.2.2 = c) := by
          rintro ⟨h1, h2, h3, h4⟩
          have hkeq : k = (u, a, v, c) := by rcases k with ⟨u', a', v', c'⟩; dsimp at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
          rw [hkeq] at hkrest; exact hnd.1 hkrest
        simp only [hne, ↓reduceIte]
        have h2ev := hih.2.2.2 x1 hx1_len (by rw [hx1_pref falseW hfalse]; exact hxfalse) k hkrest
        rw [h2ev]
        constructor
        · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by rwa [hx1_pref _ (htap t ht _ _ _ _)] at htx⟩
        · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by rwa [hx1_pref _ (htap t ht _ _ _ _)]⟩

lemma main_helper (n m b : Nat) (src dst : Fin m → Fin (n + 1)) (z : Fin b → Fin m → Int)
    (hconn : ∀ v : Fin (n + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (hz_circ : ∀ i, Circ src dst (z i))
    (hz_span : ∀ d, Circ src dst d → ∃ t : Fin b → Int, ∀ e, d e = ∑ i : Fin b, t i * z i e) :
    let L := fun i : Fin b => ∑ e : Fin m, (z i e).natAbs
    let P := ∏ i : Fin b, ((Finset.range (2 * L i + 1)).filter
        (fun a => a % 2 = 0 ∧ a % 3 = L i % 3)).card
    let S := (n + 1) * (2 * (n + 1) + 7) + 2
    let inputs := 3 * (n + 1) + (∑ i : Fin b, (2 * L i + 1)) + 2
    ∃ (C : Circuit) (tap : Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat),
      Monotone2 C ∧ ReadsBack inputs C ∧
      C.size ≤ P * (16 * S ^ 3 + b + 2) ∧ C.output < inputs + C.size ∧
      (∀ u a v c, tap u a v c < inputs + C.size) ∧
      ∀ (A : Fin (n + 1) → Fin 3 → Bool) (W : (i : Fin b) → Fin (2 * L i + 1) → Bool),
        let ws := C.wires (((List.finRange (n + 1)).flatMap (fun v => List.ofFn (A v))) ++
          ((List.finRange b).flatMap (fun i => List.ofFn (W i))) ++ [false, true])
        let fits := fun (f : Fin (n + 1) → Fin 3) =>
          Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          ∀ i : Fin b, ∃ j : Fin (2 * L i + 1), W i j = true ∧
            (j.val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e
        (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
        ∀ u a v c, (ws.getD (tap u a v c) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = c) := by
  classical
  intro L P S inputs
  let allowedSet : Finset ((i : Fin b) → Fin (2 * L i + 1)) :=
    Fintype.piFinset (fun i : Fin b =>
      (Finset.univ : Finset (Fin (2 * L i + 1))).filter (fun j => j.val % 2 = 0 ∧ j.val % 3 = L i % 3))
  let jList : List ((i : Fin b) → Fin (2 * L i + 1)) := allowedSet.toList
  have hjList_len : jList.length = P := by
    rw [Finset.length_toList]
    dsimp [allowedSet, P]
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    refine Finset.card_bij (fun (j : Fin (2 * L i + 1)) _ => j.val) ?_ ?_ ?_
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, h⟩
    · intro j1 _ j2 _ heq; exact Fin.ext heq
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact ⟨⟨a, Finset.mem_range.mp ha'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2⟩, rfl⟩
  let falseW := 3 * (n + 1) + ∑ i : Fin b, (2 * L i + 1)
  let trueW := falseW + 1
  have hbuild_list : ∀ (js : List ((i : Fin b) → Fin (2 * L i + 1))) (base : Nat), inputs ≤ base →
      ∃ (gs : List Gate) (okWs : List Nat) (tapWs : List (Fin (n + 1) → Fin 3 → Fin (n + 1) → Fin 3 → Nat)),
        gs.length ≤ js.length * (2 * S ^ 3 + 11 * S ^ 2 + b + 1) ∧
        okWs.length = js.length ∧
        tapWs.length = js.length ∧
        WfGates base gs ∧
        (∀ w ∈ okWs, w < base + gs.length) ∧
        (∀ t ∈ tapWs, ∀ u a v c, t u a v c < base + gs.length) ∧
        ∀ (A : Fin (n + 1) → Fin 3 → Bool) (W : (i : Fin b) → Fin (2 * L i + 1) → Bool) (x : List Bool),
          x.length = base →
          (∀ v c, x.getD (inA v c) false = A v c) →
          (∀ i j, x.getD (inW L n i j) false = W i j) →
          x.getD falseW false = false → x.getD trueW false = true →
          let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
          (okWs.any (fun w => wfin.getD w false) = true ↔
            ∃ jvec ∈ js, ∃ f : Fin (n + 1) → Fin 3, Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
              ∀ i : Fin b, W i (jvec i) = true ∧ ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e) ∧
          ∀ u a v c, ((∃ t ∈ tapWs, wfin.getD (t u a v c) false = true) ↔
            ∃ jvec ∈ js, ∃ f : Fin (n + 1) → Fin 3, (Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
              ∀ i : Fin b, W i (jvec i) = true ∧ ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e) ∧
              f u = a ∧ f v = c) := by
    intro js
    induction js with
    | nil =>
      intro base _
      refine ⟨[], [], [], by simp, rfl, rfl, wfGates_nil base,
        fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
        fun _ _ _ _ _ _ _ _ => ⟨by simp, fun _ _ _ _ => by simp⟩⟩
    | cons jvec rest ih =>
      intro base hbase
      obtain ⟨g1, ok1, tap1, hl1, hok1, htap1, hwf1, hev1⟩ :=
        build_one_class src dst z hconn hz_circ hz_span L (fun _ => rfl) jvec base hbase
      obtain ⟨g2, oks2, taps2, hl2, hokl2, htapl2, hwf2, hok2, htap2, hev2⟩ :=
        ih (base + g1.length) (le_trans hbase (Nat.le_add_right _ _))
      refine ⟨g1 ++ g2, ok1 :: oks2, tap1 :: taps2, ?_, by simp [hokl2], by simp [htapl2],
        wfGates_append hwf1 hwf2, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        have hS : S_dim n = S := rfl
        rw [hS] at hl1
        calc g1.length + g2.length
            ≤ (2 * S ^ 3 + 11 * S ^ 2 + b + 1) + rest.length * (2 * S ^ 3 + 11 * S ^ 2 + b + 1) := Nat.add_le_add hl1 hl2
          _ = (rest.length + 1) * (2 * S ^ 3 + 11 * S ^ 2 + b + 1) := by ring
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw2
        · simp only [List.length_append]; omega
        · have := hok2 w hw2; simp only [List.length_append]; omega
      · intro t ht u a v c
        rcases List.mem_cons.mp ht with rfl | ht2
        · have := htap1 u a v c; simp only [List.length_append]; omega
        · have := htap2 t ht2 u a v c; simp only [List.length_append]; omega
      · intro A W x hx hA hW hxF hxT
        let x1 := g1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        have hx1_len : x1.length = base + g1.length := by dsimp only [x1]; rw [evalGates_length, hx]
        have hx1_pref : ∀ i < base, x1.getD i false = x.getD i false :=
          fun i hi => evalGates_prefix g1 x i (hx ▸ hi)
        have hA1 : ∀ v c, x1.getD (inA v c) false = A v c := fun v c => by
          have hlt := (inBits_spec L A W).2.1 v c
          rw [hx1_pref _ (by have := hlt.1; dsimp [inputs] at hbase; omega), hA]
        have hW1 : ∀ i j, x1.getD (inW L n i j) false = W i j := fun i j => by
          have hlt := (inBits_spec L A W).2.2.1 i j
          rw [hx1_pref _ (by have := hlt.1; dsimp [inputs] at hbase; omega), hW]
        have hF1 : x1.getD falseW false = false := by rw [hx1_pref falseW (by dsimp [falseW, inputs] at hbase ⊢; omega), hxF]
        have hT1 : x1.getD trueW false = true := by rw [hx1_pref trueW (by dsimp [trueW, falseW, inputs] at hbase ⊢; omega), hxT]
        have he1 := hev1 A W x hx hA hW hxF hxT; dsimp only at he1
        have he2 := hev2 A W x1 hx1_len hA1 hW1 hF1 hT1; dsimp only at he2
        dsimp only
        rw [evalGates_append]
        constructor
        · simp only [List.any_cons, Bool.or_eq_true, List.mem_cons]
          rw [evalGates_prefix g2 x1 ok1 (hx1_len ▸ hok1), he1.1, he2.1]
          constructor
          · rintro (h | ⟨jv, hjv, hf⟩)
            · exact ⟨jvec, Or.inl rfl, h⟩
            · exact ⟨jv, Or.inr hjv, hf⟩
          · rintro ⟨jv, rfl | hjv, hf⟩
            · exact Or.inl hf
            · exact Or.inr ⟨jv, hjv, hf⟩
        · intro u a v c
          constructor
          · rintro ⟨t, ht, htx⟩
            rcases List.mem_cons.mp ht with rfl | ht2
            · rw [evalGates_prefix g2 x1 (t u a v c) (hx1_len ▸ htap1 u a v c)] at htx
              exact ⟨jvec, List.mem_cons_self .., (he1.2 u a v c).mp htx⟩
            · obtain ⟨jv, hjv, hf⟩ := (he2.2 u a v c).mp ⟨t, ht2, htx⟩
              exact ⟨jv, List.mem_cons_of_mem _ hjv, hf⟩
          · rintro ⟨jv, hjv, hf⟩
            rcases List.mem_cons.mp hjv with rfl | hjv2
            · refine ⟨tap1, List.mem_cons_self .., ?_⟩
              rw [evalGates_prefix g2 x1 (tap1 u a v c) (hx1_len ▸ htap1 u a v c)]
              exact (he1.2 u a v c).mpr hf
            · obtain ⟨t, ht, htx⟩ := (he2.2 u a v c).mpr ⟨jv, hjv2, hf⟩
              exact ⟨t, List.mem_cons_of_mem _ ht, htx⟩
  obtain ⟨gs1, okWs, tapWs, hl1, hokl, htapl, hwf1, hok_lt, htap_lt, hev1⟩ :=
    hbuild_list jList inputs (le_refl _)
  let base1 := inputs + gs1.length
  let rOk := orList base1 falseW okWs
  have hrOk := orList_spec base1 falseW okWs (by dsimp [base1, inputs, falseW]; omega) hok_lt
  have hrOk_len : rOk.1.length ≤ P := by rw [← hjList_len, ← hokl]; exact hrOk.1
  let base2 := base1 + rOk.1.length
  let rComb := buildCombineTaps falseW tapWs base2 (allTapKeys n)
  have hrComb := buildCombineTaps_spec falseW tapWs base2
    (by dsimp [base2, base1, inputs, falseW]; omega)
    (fun t ht u a v c => lt_of_lt_of_le (htap_lt t ht u a v c) (by dsimp [base2, base1]; omega))
    (allTapKeys n) (allTapKeys_nodup n)
  let C : Circuit := ⟨gs1 ++ rOk.1 ++ rComb.1, rOk.2⟩
  have hlen12 : inputs + (gs1 ++ rOk.1).length = base2 := by simp [base2, base1, Nat.add_assoc]
  have hwfC : WfGates inputs C.gates :=
    wfGates_append (wfGates_append hwf1 hrOk.2.2.1) (hlen12 ▸ hrComb.2.1)
  have hMR := wfGates_to_monotone_readsback C hwfC
  have hCsize : C.size ≤ P * (16 * S ^ 3 + b + 2) := by
    dsimp [C, Circuit.size]
    simp only [List.length_append]
    rw [hjList_len] at hl1
    have hS_exp : S = 2 * n * n + 11 * n + 11 := by dsimp [S]; ring
    have hcomb_le : rComb.1.length ≤ P * S ^ 2 := by
      have h1 : rComb.1.length ≤ (allTapKeys n).length * tapWs.length := hrComb.1
      rw [allTapKeys_length, htapl, hjList_len] at h1
      have h9 : 9 * (n + 1) * (n + 1) ≤ S ^ 2 := by
        have hSge : 9 * (n + 1) ≤ S := by omega
        have hnS : n + 1 ≤ S := by omega
        calc 9 * (n + 1) * (n + 1) ≤ S * S := Nat.mul_le_mul hSge hnS
          _ = S ^ 2 := by ring
      calc rComb.1.length ≤ (9 * (n + 1) * (n + 1)) * P := h1
        _ ≤ S ^ 2 * P := Nat.mul_le_mul_right P h9
        _ = P * S ^ 2 := by ring
    have hS11 : 11 ≤ S := by omega
    have h12 : 12 * S ^ 2 ≤ 14 * S ^ 3 := by
      have hpos : 0 < S ^ 2 := by positivity
      calc 12 * S ^ 2 ≤ 12 * (S ^ 2 * S) := Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right _ (by omega))
        _ = 12 * S ^ 3 := by ring
        _ ≤ 14 * S ^ 3 := by omega
    calc gs1.length + rOk.1.length + rComb.1.length
        ≤ P * (2 * S ^ 3 + 11 * S ^ 2 + b + 1) + P + P * S ^ 2 := by omega
      _ = P * (2 * S ^ 3 + 12 * S ^ 2 + b + 2) := by ring
      _ ≤ P * (16 * S ^ 3 + b + 2) := Nat.mul_le_mul_left P (by omega)
  refine ⟨C, rComb.2, hMR.1, hMR.2, hCsize, ?_, ?_, ?_⟩
  · dsimp [C, Circuit.size]; simp only [List.length_append]
    have h : rOk.2 < base1 + rOk.1.length := hrOk.2.1
    dsimp [base1] at h; omega
  · intro u a v c
    dsimp [C, Circuit.size]; simp only [List.length_append]
    have h : rComb.2 u a v c < base2 + rComb.1.length := hrComb.2.2.1 u a v c
    dsimp [base2, base1] at h; omega
  · intro A W
    have hxs := inBits_spec L A W
    let xs := ((List.finRange (n + 1)).flatMap (fun v => List.ofFn (A v))) ++
      ((List.finRange b).flatMap (fun i => List.ofFn (W i))) ++ [false, true]
    let x1 := gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs
    let x2 := rOk.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
    have hx1_len : x1.length = base1 := by dsimp only [x1, base1]; rw [evalGates_length, hxs.1]
    have hx2_len : x2.length = base2 := by dsimp only [x2, base2]; rw [evalGates_length, hx1_len]
    have hx1_pref : ∀ i < inputs, x1.getD i false = xs.getD i false :=
      fun i hi => evalGates_prefix gs1 xs i (hxs.1 ▸ hi)
    have hx2_pref : ∀ i < base1, x2.getD i false = x1.getD i false :=
      fun i hi => evalGates_prefix rOk.1 x1 i (hx1_len ▸ hi)
    have hF1 : x1.getD falseW false = false := by rw [hx1_pref falseW (by dsimp [inputs, falseW]; omega), hxs.2.2.2.1]
    have hF2 : x2.getD falseW false = false := by rw [hx2_pref falseW (by dsimp [base1, inputs, falseW]; omega), hF1]
    have he1 := hev1 A W xs hxs.1 (fun v c => (hxs.2.1 v c).2) (fun i j => (hxs.2.2.1 i j).2) hxs.2.2.2.1 hxs.2.2.2.2
    dsimp only at he1
    have hfits_iff : ∀ f : Fin (n + 1) → Fin 3,
        (∃ jvec ∈ jList, Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          ∀ i : Fin b, W i (jvec i) = true ∧ ((jvec i).val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e) ↔
        (Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
          ∀ i : Fin b, ∃ j : Fin (2 * L i + 1), W i j = true ∧
            (j.val : Int) = (L i : Int) + ∑ e : Fin m, z i e * Step src dst f e) := by
      intro f
      constructor
      · rintro ⟨jvec, _, hfP, hfA, hfW⟩
        exact ⟨hfP, hfA, fun i => ⟨jvec i, hfW i⟩⟩
      · rintro ⟨hfP, hfA, hfW⟩
        have hbd : ∀ i : Fin b,
            let w := ∑ e : Fin m, z i e * Step src dst f e
            0 ≤ (L i : Int) + w ∧ (L i : Int) + w < (2 * L i + 1 : Int) ∧
            ((L i : Int) + w) % 2 = 0 ∧ ((L i : Int) + w) % 3 = (L i : Int) % 3 :=
          fun i => windSum_bounds_mod src dst (z i) (hz_circ i) f hfP
        let jvec : (i : Fin b) → Fin (2 * L i + 1) :=
          fun i => ⟨((L i : Int) + ∑ e : Fin m, z i e * Step src dst f e).toNat, by have := hbd i; omega⟩
        have hjmem : jvec ∈ jList := by
          rw [Finset.mem_toList]
          dsimp [allowedSet]
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_filter]
          have := hbd i
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp [jvec]; omega
          · dsimp [jvec]; omega
        refine ⟨jvec, hjmem, hfP, hfA, fun i => ?_⟩
        obtain ⟨j, hjW, hjeq⟩ := hfW i
        have hjeq' : j = jvec i := by
          apply Fin.ext; dsimp [jvec]; omega
        rw [← hjeq']
        exact ⟨hjW, hjeq⟩
    dsimp only [C, Circuit.wires]
    constructor
    · rw [evalGates_append, evalGates_append]
      rw [evalGates_prefix rComb.1 x2 rOk.2 (hx2_len ▸ hrOk.2.1)]
      rw [hrOk.2.2.2 x1 hx1_len hF1, he1.1]
      constructor
      · rintro ⟨jvec, hjv, f, hf⟩; exact ⟨f, (hfits_iff f).mp ⟨jvec, hjv, hf⟩⟩
      · rintro ⟨f, hf⟩; obtain ⟨jvec, hjv, hf'⟩ := (hfits_iff f).mpr hf; exact ⟨jvec, hjv, f, hf'⟩
    · intro u a v c
      rw [evalGates_append, evalGates_append]
      have hcomb := hrComb.2.2.2 x2 hx2_len hF2 (u, a, v, c) (allTapKeys_mem u a v c)
      dsimp only at hcomb
      rw [hcomb]
      have hpref2 : (∃ t ∈ tapWs, x2.getD (t u a v c) false = true) ↔
          (∃ t ∈ tapWs, x1.getD (t u a v c) false = true) := by
        constructor
        · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by rwa [hx2_pref _ (htap_lt t ht u a v c)] at htx⟩
        · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by rwa [hx2_pref _ (htap_lt t ht u a v c)]⟩
      rw [hpref2, he1.2 u a v c]
      constructor
      · rintro ⟨jvec, hjv, f, hf, hfu, hfv⟩; exact ⟨f, (hfits_iff f).mp ⟨jvec, hjv, hf⟩, hfu, hfv⟩
      · rintro ⟨f, hf, hfu, hfv⟩; obtain ⟨jvec, hjv, hf'⟩ := (hfits_iff f).mpr hf; exact ⟨jvec, hjv, f, hf', hfu, hfv⟩

lemma ite_eq_dec {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  by_cases h : P <;> simp [h]

lemma prod_card_eq_dec {b : Nat} (L : Fin b → Nat)
    (d1 d2 : ∀ i : Fin b, DecidablePred (fun a : Nat => a % 2 = 0 ∧ a % 3 = L i % 3)) :
    (∏ i : Fin b, (@Finset.filter Nat (fun a => a % 2 = 0 ∧ a % 3 = L i % 3) (d1 i) (Finset.range (2 * L i + 1))).card) =
    (∏ i : Fin b, (@Finset.filter Nat (fun a => a % 2 = 0 ∧ a % 3 = L i % 3) (d2 i) (Finset.range (2 * L i + 1))).card) := by
  apply Finset.prod_congr rfl; intro i _
  congr 1; ext a; simp only [Finset.mem_filter]

end PEqualNP.Outside.L_lib_1781

theorem PEqualNP.Outside.L_lib_1781 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m b : Nat) (src dst : Fin m → Fin (n+1)) (z : Fin b → Fin m → Int),
  let V := Fin (n+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  (∀ i, circ (z i)) →
  (∀ d, circ d → ∃ t : Fin b → Int, ∀ e, d e = ∑ i : Fin b, t i * z i e) →
  let L := fun i : Fin b => ∑ e : Fin m, (z i e).natAbs
  let P := ∏ i : Fin b, ((Finset.range (2*L i+1)).filter
      (fun a => a % 2 = 0 ∧ a % 3 = L i % 3)).card
  let S := (n+1)*(2*(n+1)+7)+2
  let inputs := 3*(n+1) + (∑ i : Fin b, (2*L i+1)) + 2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : V → Fin 3 → V → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ P*(16*S^3+b+2) ∧ C.output < inputs+C.size ∧
    (∀ u a v c, tap u a v c < inputs+C.size) ∧
    ∀ (A : V → Fin 3 → Bool) (W : (i : Fin b) → Fin (2*L i+1) → Bool),
      let ws := C.wires (((List.finRange (n+1)).flatMap (fun v => List.ofFn (A v))) ++
        ((List.finRange b).flatMap (fun i => List.ofFn (W i))) ++ [false,true])
      let fits := fun (f : V → Fin 3) =>
        (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
        ∀ i : Fin b, ∃ j : Fin (2*L i+1), W i j = true ∧
          (j.val : Int) = (L i : Int) + ∑ e : Fin m, z i e *
            (if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1)
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ u a v c, (ws.getD (tap u a v c) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = c)) := by
  intro n m b src dst z
  dsimp only
  intro hconn hz_circ hz_span
  have hz_circ' : ∀ i, PEqualNP.Outside.L_lib_1781.Circ src dst (z i) := by
    intro i v
    have h := hz_circ i v
    simpa only [PEqualNP.Outside.L_lib_1781.ite_eq_dec (Classical.propDecidable _) _] using h
  have hz_span' : ∀ d, PEqualNP.Outside.L_lib_1781.Circ src dst d → ∃ t : Fin b → Int, ∀ e, d e = ∑ i : Fin b, t i * z i e := by
    intro d hd
    apply hz_span d
    intro v
    have h := hd v
    simpa only [PEqualNP.Outside.L_lib_1781.ite_eq_dec (Classical.propDecidable _) _] using h
  obtain ⟨C, tap, hM, hR, hsz, hout, htap, hev⟩ :=
    PEqualNP.Outside.L_lib_1781.main_helper n m b src dst z hconn hz_circ' hz_span'
  refine ⟨C, tap, hM, hR, ?_, hout, htap, fun A W => ?_⟩
  · rw [PEqualNP.Outside.L_lib_1781.prod_card_eq_dec (fun i => ∑ e : Fin m, (z i e).natAbs) (fun _ _ => Classical.propDecidable _) _]
    exact hsz
  · have h := hev A W
    dsimp only at h ⊢
    have hstep_eq : ∀ (f : Fin (n + 1) → Fin 3) (e : Fin m),
        @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val) (Classical.propDecidable _) 1 (-1) =
        PEqualNP.Outside.L_lib_1781.Step src dst f e := by
      intro f e
      unfold PEqualNP.Outside.L_lib_1781.Step
      exact PEqualNP.Outside.L_lib_1781.ite_eq_dec (Classical.propDecidable _) _ 1 (-1)
    simp_rw [hstep_eq]
    exact h
