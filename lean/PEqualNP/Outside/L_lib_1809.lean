import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1809

open scoped BigOperators
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def Adj {h m : Nat} (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1)) : Prop :=
  ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

def Proper {h m : Nat} (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) : Prop :=
  ∀ e, f (src e) ≠ f (dst e)

def Circ {h m : Nat} (src dst : Fin m → Fin (h + 1)) (d : Fin m → Int) : Prop :=
  ∀ v : Fin (h + 1),
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)

def Step {h m : Nat} (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) (e : Fin m) : Int :=
  if ((f (src e)).val + 1) % 3 = (f (dst e)).val then 1 else -1

def Good {h m : Nat} (src dst : Fin m → Fin (h + 1)) (g : Fin (h + 1) → Fin 3)
    (A : Fin (h + 1) → Fin 3 → Bool) (f : Fin (h + 1) → Fin 3) : Prop :=
  Proper src dst f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, Circ src dst d → (∑ e : Fin m, d e * Step src dst f e) = ∑ e : Fin m, d e * Step src dst g e

def shiftColorZ (c : Fin 3) (y : Int) : Fin 3 :=
  ⟨(((c.val : Int) + 2 * y) % 3).toNat, by omega⟩

lemma shiftColorZ_add_three (c : Fin 3) (y : Int) :
    shiftColorZ c (y + 3) = shiftColorZ c y := by
  apply Fin.ext; dsimp [shiftColorZ]; omega

lemma shiftColorZ_sub_three (c : Fin 3) (y : Int) :
    shiftColorZ c (y - 3) = shiftColorZ c y := by
  apply Fin.ext; dsimp [shiftColorZ]; omega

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

def IsWalk {h m : Nat} (src dst : Fin m → Fin (h + 1)) :
    Fin (h + 1) → Fin (h + 1) → List (Fin m × Bool) → Prop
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

lemma walk_balance {h m : Nat} (src dst : Fin m → Fin (h + 1))
    {x y : Fin (h + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    ∀ z : Fin (h + 1),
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

lemma closed_walk_circ {h m : Nat} (src dst : Fin m → Fin (h + 1))
    {x : Fin (h + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x x w) :
    Circ src dst (walkVec w) := by
  intro z; have hbal := walk_balance src dst hw z; linarith

lemma walk_append {h m : Nat} (src dst : Fin m → Fin (h + 1))
    {x y z : Fin (h + 1)} {w1 w2 : List (Fin m × Bool)}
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

lemma walk_rev {h m : Nat} (src dst : Fin m → Fin (h + 1))
    {x y : Fin (h + 1)} {w : List (Fin m × Bool)} (hw : IsWalk src dst x y w) :
    IsWalk src dst y x (revWalk w) := by
  induction w generalizing x with
  | nil => dsimp [IsWalk] at hw; subst hw; rfl
  | cons p w ih => rcases p with ⟨e, b⟩; cases b <;> exact walk_append src dst (ih hw.2) ⟨rfl, hw.1⟩

lemma walkVal_rev {m : Nat} (δ : Fin m → Int) (w : List (Fin m × Bool)) :
    walkVal δ (revWalk w) = -walkVal δ w := by
  induction w with
  | nil => simp [revWalk, walkVal]
  | cons p w ih => rcases p with ⟨e, b⟩; cases b <;> simp [revWalk, walkVal_append, walkVal, ih]

lemma exists_walk_of_rtg {h m : Nat} (src dst : Fin m → Fin (h + 1))
    {x y : Fin (h + 1)} (hr : Relation.ReflTransGen (Adj src dst) x y) :
    ∃ w, IsWalk src dst x y w := by
  induction hr with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨w ++ [(e, true)], walk_append src dst hw ⟨h1, h2⟩⟩
    · exact ⟨w ++ [(e, false)], walk_append src dst hw ⟨h2, h1⟩⟩

lemma exists_potential {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 x)
    (δ : Fin m → Int)
    (hcirc : ∀ z, Circ src dst z → (∑ e : Fin m, z e * δ e) = 0) :
    ∃ φ : Fin (h + 1) → Int, ∀ e : Fin m, φ (dst e) - φ (src e) = δ e := by
  classical
  let W : Fin (h + 1) → List (Fin m × Bool) :=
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

lemma sum_circ_coboundary {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (L : Fin (h + 1) → Int) (z : Fin m → Int) (hz : Circ src dst z) :
    (∑ e : Fin m, z e * (L (dst e) - L (src e))) = 0 := by
  have h1 : (∑ e : Fin m, z e * (L (dst e) - L (src e))) =
      (∑ e : Fin m, z e * L (dst e)) - (∑ e : Fin m, z e * L (src e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _; ring
  rw [h1]
  have hdst : (∑ e : Fin m, z e * L (dst e)) =
      ∑ x : Fin (h + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0) := by
    calc (∑ e : Fin m, z e * L (dst e))
        = ∑ e : Fin m, ∑ x : Fin (h + 1), if dst e = x then L x * z e else 0 := by
            apply Finset.sum_congr rfl; intro e _; simp [mul_comm]
      _ = ∑ x : Fin (h + 1), ∑ e : Fin m, if dst e = x then L x * z e else 0 := Finset.sum_comm
      _ = ∑ x : Fin (h + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            by_cases he : dst e = x <;> simp [he]
  have hsrc : (∑ e : Fin m, z e * L (src e)) =
      ∑ x : Fin (h + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    calc (∑ e : Fin m, z e * L (src e))
        = ∑ e : Fin m, ∑ x : Fin (h + 1), if src e = x then L x * z e else 0 := by
            apply Finset.sum_congr rfl; intro e _; simp [mul_comm]
      _ = ∑ x : Fin (h + 1), ∑ e : Fin m, if src e = x then L x * z e else 0 := Finset.sum_comm
      _ = ∑ x : Fin (h + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            by_cases he : src e = x <;> simp [he]
  rw [hdst, hsrc]
  have heq : (∑ x : Fin (h + 1), L x * (∑ e : Fin m, if dst e = x then z e else 0)) =
      ∑ x : Fin (h + 1), L x * (∑ e : Fin m, if src e = x then z e else 0) := by
    apply Finset.sum_congr rfl; intro x _; rw [hz x]
  linarith

lemma adj_symm {h m : Nat} {src dst : Fin m → Fin (h + 1)} {u v : Fin (h + 1)}
    (h1 : Adj src dst u v) : Adj src dst v u := by
  rcases h1 with ⟨e, a | b⟩
  · exact ⟨e, Or.inr a⟩
  · exact ⟨e, Or.inl b⟩

lemma rtg_symm {h m : Nat} {src dst : Fin m → Fin (h + 1)} {u v : Fin (h + 1)}
    (h1 : Relation.ReflTransGen (Adj src dst) u v) :
    Relation.ReflTransGen (Adj src dst) v u := by
  induction h1 with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adj_symm hstep) ih

lemma lipschitz_diameter {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    (hconn : ∀ v : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (y : Fin (h + 1) → Int)
    (hlip : ∀ e : Fin m, y (dst e) ≤ y (src e) + 1 ∧ y (src e) ≤ y (dst e) + 1)
    (u v : Fin (h + 1)) : y v ≤ y u + (h : Int) := by
  classical
  let T : Nat → Finset (Fin (h + 1)) :=
    fun r => Finset.univ.filter (fun w => y w ≤ y u + (r : Int))
  have hstep_card : ∀ r : Nat, T r = Finset.univ ∨ (T r).card < (T (r + 1)).card := by
    intro r
    by_cases hall : T r = Finset.univ
    · exact Or.inl hall
    · right
      have hex : ∃ z : Fin (h + 1), z ∉ T r := by
        by_contra hno; push Not at hno; apply hall; ext w; simp [hno w]
      obtain ⟨z, hz⟩ := hex
      have huv : Relation.ReflTransGen (Adj src dst) u z :=
        Relation.ReflTransGen.trans (rtg_symm (hconn u)) (hconn z)
      have hcut : ∀ {a b : Fin (h + 1)}, Relation.ReflTransGen (Adj src dst) a b →
          a ∈ T r → b ∉ T r → ∃ x w : Fin (h + 1), Adj src dst x w ∧ x ∈ T r ∧ w ∉ T r := by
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
  have hTh : T h = Finset.univ := by
    rcases hind h with hall | hcard
    · exact hall
    · exact Finset.eq_univ_of_card (T h) (by
        have hle : (T h).card ≤ (Finset.univ : Finset (Fin (h + 1))).card := Finset.card_le_univ _
        rw [Finset.card_univ] at hle
        rw [Fintype.card_fin] at hle ⊢
        omega)
  have hv : v ∈ T h := by rw [hTh]; exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

def ValidPotZ {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (y : Fin (h + 1) → Int) : Prop :=
  (∀ v, A v (shiftColorZ (g v) (y v)) = true) ∧
  ∀ e : Fin m,
    (Step src dst g e = 1 → y (dst e) ≤ y (src e) ∧ y (src e) ≤ y (dst e) + 1) ∧
    (Step src dst g e = -1 → y (src e) ≤ y (dst e) ∧ y (dst e) ≤ y (src e) + 1)

lemma validPotZ_min {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    {y1 y2 : Fin (h + 1) → Int}
    (h1 : ValidPotZ src dst g A y1) (h2 : ValidPotZ src dst g A y2) :
    ValidPotZ src dst g A (fun v => min (y1 v) (y2 v)) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only; rcases min_choice (y1 v) (y2 v) with hm | hm <;> rw [hm]
    · exact h1.1 v
    · exact h2.1 v
  · dsimp only; have a1 := (h1.2 e).1 hs; have a2 := (h2.2 e).1 hs; omega
  · dsimp only; have a1 := (h1.2 e).2 hs; have a2 := (h2.2 e).2 hs; omega

lemma validPotZ_max {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    {y1 y2 : Fin (h + 1) → Int}
    (h1 : ValidPotZ src dst g A y1) (h2 : ValidPotZ src dst g A y2) :
    ValidPotZ src dst g A (fun v => max (y1 v) (y2 v)) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only; rcases max_choice (y1 v) (y2 v) with hm | hm <;> rw [hm]
    · exact h1.1 v
    · exact h2.1 v
  · dsimp only; have a1 := (h1.2 e).1 hs; have a2 := (h2.2 e).1 hs; omega
  · dsimp only; have a1 := (h1.2 e).2 hs; have a2 := (h2.2 e).2 hs; omega

lemma validPotZ_shift {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    {y : Fin (h + 1) → Int} (hy : ValidPotZ src dst g A y) (c : Int) :
    ValidPotZ src dst g A (fun v => y v + 3 * c) := by
  refine ⟨fun v => ?_, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · dsimp only
    have hcol : shiftColorZ (g v) (y v + 3 * c) = shiftColorZ (g v) (y v) := by
      apply Fin.ext; dsimp [shiftColorZ]; omega
    rw [hcol]; exact hy.1 v
  · dsimp only; have a := (hy.2 e).1 hs; omega
  · dsimp only; have a := (hy.2 e).2 hs; omega

lemma validPotZ_lipschitz {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) {y : Fin (h + 1) → Int} (hy : ValidPotZ src dst g A y) :
    ∀ e : Fin m, y (dst e) ≤ y (src e) + 1 ∧ y (src e) ≤ y (dst e) + 1 := by
  intro e
  have hsp := (step_spec_of_proper (g (src e)) (g (dst e)) (hg e)).1
  rcases hsp with hs1 | hs2
  · have := (hy.2 e).1 hs1; omega
  · have := (hy.2 e).2 hs2; omega

lemma validPotZ_to_good {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) {y : Fin (h + 1) → Int} (hy : ValidPotZ src dst g A y) :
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

lemma good_to_validPotZ {h m : Nat} {src dst : Fin m → Fin (h + 1)}
    (hconn : ∀ v : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g f : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) (hf : Good src dst g A f) :
    ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ ∀ v, f v = shiftColorZ (g v) (y v) := by
  have hcirc : ∀ d, Circ src dst d → (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) = 0 := by
    intro d hd
    have h1 : (∑ e : Fin m, d e * (Step src dst f e - Step src dst g e)) =
        (∑ e : Fin m, d e * Step src dst f e) - (∑ e : Fin m, d e * Step src dst g e) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro e _; ring
    rw [h1, hf.2.2 d hd, sub_self]
  obtain ⟨φ, hφ⟩ := exists_potential src dst hconn (fun e => Step src dst f e - Step src dst g e) hcirc
  let K : Int := ((f 0).val : Int) - ((g 0).val : Int) - φ 0
  have hmod3 : ∀ v : Fin (h + 1), ((f v).val - (g v).val : Int) % 3 = (φ v + K) % 3 := by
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
  have hpar : ∀ v : Fin (h + 1), (φ v + K) % 2 = (φ 0 + K) % 2 := by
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
  let L : Fin (h + 1) → Int := fun v => φ v + K + shift
  have hL_even : ∀ v, L v % 2 = 0 := by
    intro v; have hp := hpar v; dsimp [L, shift]; split_ifs <;> omega
  let y : Fin (h + 1) → Int := fun v => L v / 2
  have hy_eq : ∀ v, 2 * y v = L v := by
    intro v; have he := hL_even v; dsimp [y]; omega
  have hy_diff : ∀ e : Fin m, 2 * (y (dst e) - y (src e)) = Step src dst f e - Step src dst g e := by
    intro e
    have h1 := hy_eq (dst e); have h2 := hy_eq (src e); have he := hφ e
    dsimp [L] at h1 h2; linarith
  have hy_col : ∀ v, f v = shiftColorZ (g v) (y v) := by
    intro v
    apply shiftColorZ_eq_of_mod3
    have hm := hmod3 v; have h2 := hy_eq v
    dsimp [L, shift] at h2; split_ifs at h2 <;> omega
  refine ⟨y, ⟨fun v => by rw [← hy_col v]; exact hf.2.1 v, fun e => ⟨fun hs => ?_, fun hs => ?_⟩⟩, hy_col⟩
  · have hd := hy_diff e; dsimp [Step] at hd hs
    have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
    rcases hsf with hsf | hsf <;> omega
  · have hd := hy_diff e; dsimp [Step] at hd hs
    have hsf := (step_spec_of_proper (f (src e)) (f (dst e)) (hf.1 e)).1
    rcases hsf with hsf | hsf <;> omega

lemma closed_finMinZ {V : Type*} {P : (V → Int) → Prop}
    (hmin : ∀ y1 y2, P y1 → P y2 → P (fun v => min (y1 v) (y2 v)))
    {k : Nat} (hk : 0 < k) (ys : Fin k → V → Int) (hP : ∀ j, P (ys j)) :
    ∃ u : V → Int, P u ∧ (∀ j v, u v ≤ ys j v) ∧
      ∀ v (c : Int), (∀ j, c ≤ ys j v) → c ≤ u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => refine ⟨ys 0, hP 0, fun j v => by rw [Fin.eq_zero j], fun v c hc => hc 0⟩
    | succ k' =>
      obtain ⟨u_tail, huP, hu_le, hu_ge⟩ :=
        ih (Nat.succ_pos k') (fun j => ys j.succ) (fun j => hP j.succ)
      refine ⟨fun v => min (ys 0 v) (u_tail v), hmin _ _ (hP 0) huP, ?_, ?_⟩
      · intro j v; refine Fin.cases ?_ ?_ j
        · exact min_le_left _ _
        · intro j'; exact (min_le_right _ _).trans (hu_le j' v)
      · intro v c hc; exact le_min (hc 0) (hu_ge v c (fun j' => hc j'.succ))

lemma closed_finMaxZ {V : Type*} {P : (V → Int) → Prop}
    (hmax : ∀ y1 y2, P y1 → P y2 → P (fun v => max (y1 v) (y2 v)))
    {k : Nat} (hk : 0 < k) (ys : Fin k → V → Int) (hP : ∀ j, P (ys j)) :
    ∃ u : V → Int, P u ∧ (∀ j v, ys j v ≤ u v) ∧
      ∀ v (c : Int), (∀ j, ys j v ≤ c) → u v ≤ c := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => refine ⟨ys 0, hP 0, fun j v => by rw [Fin.eq_zero j], fun v c hc => hc 0⟩
    | succ k' =>
      obtain ⟨u_tail, huP, hu_ge, hu_le⟩ :=
        ih (Nat.succ_pos k') (fun j => ys j.succ) (fun j => hP j.succ)
      refine ⟨fun v => max (ys 0 v) (u_tail v), hmax _ _ (hP 0) huP, ?_, ?_⟩
      · intro j v; refine Fin.cases ?_ ?_ j
        · exact le_max_left _ _
        · intro j'; exact (hu_ge j' v).trans (le_max_right _ _)
      · intro v c hc; exact max_le (hc 0) (hu_le v c (fun j' => hc j'.succ))

lemma birkhoff_projZ {h m k : Nat} {src dst : Fin m → Fin (h + 1)}
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    (hk : 0 < k) (port : Fin k → Fin (h + 1)) (x : Fin k → Int) :
    (∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ ∀ i : Fin k, y (port i) = x i) ↔
    ∀ i j : Fin k, ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧
      x i ≤ y (port i) ∧ y (port j) ≤ x j := by
  classical
  constructor
  · rintro ⟨y, hy, hxy⟩ i j; exact ⟨y, hy, le_of_eq (hxy i).symm, le_of_eq (hxy j)⟩
  · intro hpair
    let yij : Fin k → Fin k → Fin (h + 1) → Int := fun i j => Classical.choose (hpair i j)
    have hyij_spec : ∀ i j, ValidPotZ src dst g A (yij i j) ∧
        x i ≤ yij i j (port i) ∧ yij i j (port j) ≤ x j :=
      fun i j => Classical.choose_spec (hpair i j)
    have hex_ui : ∀ i : Fin k, ∃ u : Fin (h + 1) → Int,
        ValidPotZ src dst g A u ∧ x i ≤ u (port i) ∧ ∀ j : Fin k, u (port j) ≤ x j := by
      intro i
      obtain ⟨u, huP, hu_le, hu_ge⟩ :=
        closed_finMinZ (fun _ _ => validPotZ_min) hk (fun j => yij i j) (fun j => (hyij_spec i j).1)
      refine ⟨u, huP, ?_, fun j => (hu_le j (port j)).trans (hyij_spec i j).2.2⟩
      exact hu_ge (port i) (x i) (fun j => (hyij_spec i j).2.1)
    let ui : Fin k → Fin (h + 1) → Int := fun i => Classical.choose (hex_ui i)
    have hui_spec : ∀ i, ValidPotZ src dst g A (ui i) ∧ x i ≤ ui i (port i) ∧ ∀ j, ui i (port j) ≤ x j :=
      fun i => Classical.choose_spec (hex_ui i)
    obtain ⟨y, hyP, hy_ge, hy_le⟩ :=
      closed_finMaxZ (fun _ _ => validPotZ_max) hk ui (fun i => (hui_spec i).1)
    refine ⟨y, hyP, fun j => le_antisymm ?_ ?_⟩
    · exact hy_le (port j) (x j) (fun i => (hui_spec i).2.2 j)
    · exact (hui_spec j).2.1.trans (hy_ge j (port j))

lemma exists_phiZ {h m k : Nat} {src dst : Fin m → Fin (h + 1)}
    (hconn : ∀ v : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    {g : Fin (h + 1) → Fin 3} {A : Fin (h + 1) → Fin 3 → Bool}
    (hg : Proper src dst g) (port : Fin k → Fin (h + 1))
    (hne : ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y) :
    ∃ φ : Fin k → Fin k → Int → Int,
      (∀ i j a b, a ≤ b → φ i j a ≤ φ i j b) ∧
      (∀ i j a, φ i j (a + 3) = φ i j a + 3) ∧
      (∀ i j a b, φ i j a ≤ b ↔ ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ a ≤ y (port i) ∧ y (port j) ≤ b) := by
  classical
  have hex_k : ∀ (i j : Fin k) (a : Int),
      ∃ t : Nat, ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ a ≤ y (port i) ∧ y (port j) = a - (h : Int) + (t : Int) := by
    intro i j a
    obtain ⟨y0, hy0⟩ := hne
    let c : Int := ((a - y0 (port i)) / 3) + 1
    let y1 : Fin (h + 1) → Int := fun v => y0 v + 3 * c
    have hy1 : ValidPotZ src dst g A y1 := validPotZ_shift hy0 c
    have hya : a ≤ y1 (port i) := by dsimp [y1, c]; omega
    have hdiam : y1 (port i) ≤ y1 (port j) + (h : Int) :=
      lipschitz_diameter hconn y1 (validPotZ_lipschitz hg hy1) (port j) (port i)
    refine ⟨(y1 (port j) - (a - (h : Int))).toNat, y1, hy1, hya, ?_⟩
    omega
  let φ : Fin k → Fin k → Int → Int := fun i j a =>
    a - (h : Int) + ((Nat.find (hex_k i j a) : Nat) : Int)
  have hφ_att : ∀ i j a, ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ a ≤ y (port i) ∧ y (port j) = φ i j a :=
    fun i j a => Nat.find_spec (hex_k i j a)
  have hφ_le : ∀ i j a (y : Fin (h + 1) → Int), ValidPotZ src dst g A y → a ≤ y (port i) → φ i j a ≤ y (port j) := by
    intro i j a y hy hya
    have hdiam : y (port i) ≤ y (port j) + (h : Int) :=
      lipschitz_diameter hconn y (validPotZ_lipschitz hg hy) (port j) (port i)
    have hmin := Nat.find_min' (hex_k i j a) (m := (y (port j) - (a - (h : Int))).toNat) ⟨y, hy, hya, by omega⟩
    dsimp [φ]; omega
  have hφ_iff : ∀ i j a b, φ i j a ≤ b ↔ ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ a ≤ y (port i) ∧ y (port j) ≤ b := by
    intro i j a b
    constructor
    · intro hle; obtain ⟨y, hy, ha, hj⟩ := hφ_att i j a; exact ⟨y, hy, ha, hj ▸ hle⟩
    · rintro ⟨y, hy, ha, hb⟩; exact (hφ_le i j a y hy ha).trans hb
  have hφ_mono : ∀ i j a b, a ≤ b → φ i j a ≤ φ i j b := by
    intro i j a b hab
    obtain ⟨y, hy, hb, hj⟩ := hφ_att i j b
    exact (hφ_le i j a y hy (hab.trans hb)).trans (le_of_eq hj)
  have hφ_per : ∀ i j a, φ i j (a + 3) = φ i j a + 3 := by
    intro i j a
    apply le_antisymm
    · obtain ⟨y, hy, ha, hj⟩ := hφ_att i j a
      have hy' := validPotZ_shift hy 1
      have h1 := hφ_le i j (a + 3) (fun v => y v + 3 * 1) hy' (by dsimp; omega)
      dsimp at h1; omega
    · obtain ⟨y, hy, ha, hj⟩ := hφ_att i j (a + 3)
      have hy' := validPotZ_shift hy (-1)
      have h1 := hφ_le i j a (fun v => y v + 3 * (-1)) hy' (by dsimp; omega)
      dsimp at h1; omega
  exact ⟨φ, hφ_mono, hφ_per, hφ_iff⟩

lemma phi_shift_nat {k : Nat} (φ : Fin k → Fin k → Int → Int)
    (hper : ∀ i j a, φ i j (a + 3) = φ i j a + 3) (i j : Fin k) (a : Int) (m : Nat) :
    φ i j (a + 3 * (m : Int)) = φ i j a + 3 * (m : Int) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : a + 3 * ((m + 1 : Nat) : Int) = (a + 3 * (m : Int)) + 3 := by push_cast; ring
    rw [heq, hper, ih]; push_cast; ring

lemma minimal_offset_bounded {k : Nat} (hk : 0 < k)
    (φ : Fin k → Fin k → Int → Int)
    (hmono : ∀ i j a b, a ≤ b → φ i j a ≤ φ i j b)
    (hper : ∀ i j a, φ i j (a + 3) = φ i j a + 3)
    (y0 : Fin k → Int) (hy0 : ∀ i j, φ i j (y0 i) ≤ y0 j)
    (P : Fin k → Int → Prop) (hP3 : ∀ j a, P j (a - 3) ↔ P j a)
    (hex : ∃ z : Fin k → Nat, z ⟨0, hk⟩ = 0 ∧ (∀ j, P j (y0 j + (z j : Int))) ∧
      ∀ i j, φ i j (y0 i + (z i : Int)) ≤ y0 j + (z j : Int)) :
    ∃ z : Fin k → Nat, z ⟨0, hk⟩ = 0 ∧ (∀ j, z j < 3 * k) ∧
      (∀ j, P j (y0 j + (z j : Int))) ∧
      ∀ i j, φ i j (y0 i + (z i : Int)) ≤ y0 j + (z j : Int) := by
  classical
  let GoodZ (z : Fin k → Nat) : Prop :=
    z ⟨0, hk⟩ = 0 ∧ (∀ j, P j (y0 j + (z j : Int))) ∧
      ∀ i j, φ i j (y0 i + (z i : Int)) ≤ y0 j + (z j : Int)
  have hexS : ∃ s : Nat, ∃ z : Fin k → Nat, GoodZ z ∧ (∑ j : Fin k, z j) = s := by
    obtain ⟨z, hz⟩ := hex; exact ⟨∑ j : Fin k, z j, z, hz, rfl⟩
  let sMin := Nat.find hexS
  obtain ⟨z, hz, hsum⟩ := Nat.find_spec hexS
  refine ⟨z, hz.1, ?_, hz.2.1, hz.2.2⟩
  intro j0
  by_contra hge
  have hj0_ge : 3 * k ≤ z j0 := by omega
  let img : Finset Nat := Finset.univ.image (fun j : Fin k => z j / 3)
  have hex_gap : ∃ m : Nat, 1 ≤ m ∧ m < k ∧ ∀ j : Fin k, z j / 3 ≠ m := by
    by_contra hno
    push Not at hno
    have hsub : insert 0 (insert (z j0 / 3) (Finset.Ico 1 k)) ⊆ img := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, by rw [hz.1]⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩
        · have hxI := Finset.mem_Ico.mp hx2
          obtain ⟨j, hj⟩ := hno x hxI.1 hxI.2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hnot1 : (z j0 / 3) ∉ Finset.Ico 1 k := by
      intro hm; have := (Finset.mem_Ico.mp hm).2; omega
    have hnot0 : (0 : Nat) ∉ insert (z j0 / 3) (Finset.Ico 1 k) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h0 | h1
      · omega
      · have := (Finset.mem_Ico.mp h1).1; omega
    have hcard_lhs : (insert 0 (insert (z j0 / 3) (Finset.Ico 1 k))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1, Nat.card_Ico]
      omega
    have hcard_img : img.card ≤ k := by
      calc img.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨m, hm1, hmk, hgap⟩ := hex_gap
  let z' : Fin k → Nat := fun j => if 3 * m + 3 ≤ z j then z j - 3 else z j
  have hpart : ∀ j : Fin k, z j < 3 * m ∨ 3 * m + 3 ≤ z j := by
    intro j; have := hgap j; omega
  have hz'0 : z' ⟨0, hk⟩ = 0 := by
    dsimp [z']; rw [hz.1]; split_ifs <;> omega
  have hz'P : ∀ j, P j (y0 j + (z' j : Int)) := by
    intro j; dsimp [z']
    split_ifs with hhi
    · have heq : y0 j + ((z j - 3 : Nat) : Int) = (y0 j + (z j : Int)) - 3 := by omega
      rw [heq, hP3]; exact hz.2.1 j
    · exact hz.2.1 j
  have hz'phi : ∀ i j, φ i j (y0 i + (z' i : Int)) ≤ y0 j + (z' j : Int) := by
    intro i j
    rcases hpart i with hiLo | hiHi <;> rcases hpart j with hjLo | hjHi
    · have h1 : z' i = z i := by dsimp [z']; split_ifs <;> omega
      have h2 : z' j = z j := by dsimp [z']; split_ifs <;> omega
      rw [h1, h2]; exact hz.2.2 i j
    · have h1 : z' i = z i := by dsimp [z']; split_ifs <;> omega
      have h2 : (z' j : Int) = (z j : Int) - 3 := by dsimp [z']; split_ifs; omega
      rw [h1, h2]
      have hstep1 : φ i j (y0 i + (z i : Int)) ≤ φ i j (y0 i + 3 * (m : Int)) :=
        hmono i j _ _ (by omega)
      have hstep2 : φ i j (y0 i + 3 * (m : Int)) = φ i j (y0 i) + 3 * (m : Int) :=
        phi_shift_nat φ hper i j (y0 i) m
      have hstep3 := hy0 i j
      omega
    · have h1 : (z' i : Int) = (z i : Int) - 3 := by dsimp [z']; split_ifs; omega
      have h2 : z' j = z j := by dsimp [z']; split_ifs <;> omega
      rw [h1, h2]
      exact (hmono i j _ _ (by omega)).trans (hz.2.2 i j)
    · have h1 : (z' i : Int) = (z i : Int) - 3 := by dsimp [z']; split_ifs; omega
      have h2 : (z' j : Int) = (z j : Int) - 3 := by dsimp [z']; split_ifs; omega
      rw [h1, h2]
      have hstep := hper i j (y0 i + (z i : Int) - 3)
      have heq : y0 i + ((z i : Int) - 3) = y0 i + (z i : Int) - 3 := by ring
      have heq2 : y0 i + (z i : Int) - 3 + 3 = y0 i + (z i : Int) := by ring
      rw [heq2] at hstep
      have h3 := hz.2.2 i j
      rw [heq]
      omega
  have hsum_lt : ∑ j : Fin k, z' j < ∑ j : Fin k, z j := by
    apply Finset.sum_lt_sum
    · intro j _; dsimp [z']; split_ifs <;> omega
    · refine ⟨j0, Finset.mem_univ j0, ?_⟩
      dsimp [z']; split_ifs <;> omega
  have hmin := Nat.find_min' hexS (m := ∑ j : Fin k, z' j) ⟨z', ⟨hz'0, hz'P, hz'phi⟩, rfl⟩
  omega

def dpStep {k : Nat} (D : Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool)
    (B : Fin k → Fin D → Bool) : Fin k → Fin D → Bool :=
  fun j d =>
    let okQ : Bool :=
      if isBad j d then
        if h : 0 < d.val then E j || B j ⟨d.val - 1, by omega⟩ else E j
      else true
    okQ && (List.finRange k).all (fun i =>
      if h : psi i j d < D then B i ⟨psi i j d, h⟩ else true)

def dpIter {k : Nat} (D : Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool) : Nat → (Fin k → Fin D → Bool)
  | 0 => fun _ _ => true
  | t + 1 => dpStep D isBad psi E (dpIter D isBad psi E t)

lemma dpStep_mono {k D : Nat} (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool)
    {B1 B2 : Fin k → Fin D → Bool} (h : ∀ j d, B1 j d = true → B2 j d = true) :
    ∀ j d, dpStep D isBad psi E B1 j d = true → dpStep D isBad psi E B2 j d = true := by
  intro j d h1
  dsimp [dpStep] at h1 ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h1 ⊢
  refine ⟨?_, fun i => ?_⟩
  · have hq := h1.1
    split_ifs at hq ⊢ with hb hd
    · simp only [Bool.or_eq_true] at hq ⊢
      rcases hq with he | hprev
      · exact Or.inl he
      · exact Or.inr (h j _ hprev)
    · exact hq
    · rfl
  · have hi := h1.2 i
    split_ifs at hi ⊢ with hpsi
    · exact h i _ hi
    · rfl

lemma dpIter_antitone {k D : Nat} (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool) :
    ∀ t j d, dpIter D isBad psi E (t + 1) j d = true → dpIter D isBad psi E t j d = true := by
  intro t
  induction t with
  | zero => intro j d _; rfl
  | succ t ih => exact dpStep_mono isBad psi E ih

lemma dpIter_fixed {k D : Nat} (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool) :
    dpIter D isBad psi E (k * D + 1) = dpIter D isBad psi E (k * D) := by
  classical
  let cnt : Nat → Nat := fun t =>
    (Finset.univ.filter (fun p : Fin k × Fin D => dpIter D isBad psi E t p.1 p.2 = true)).card
  have hcnt_le : ∀ t, cnt (t + 1) ≤ cnt t := by
    intro t
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dpIter_antitone isBad psi E t p.1 p.2 (Finset.mem_filter.mp hp).2⟩
  have hcnt_lt : ∀ t, dpIter D isBad psi E (t + 1) ≠ dpIter D isBad psi E t → cnt (t + 1) < cnt t := by
    intro t hne
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dpIter_antitone isBad psi E t p.1 p.2 (Finset.mem_filter.mp hp).2⟩, ?_⟩
    intro heq
    apply hne
    funext j d
    have hm := Finset.ext_iff.mp heq (j, d)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    cases h1 : dpIter D isBad psi E (t + 1) j d <;> cases h2 : dpIter D isBad psi E t j d
    · rfl
    · rw [h1, h2] at hm; simp at hm
    · rw [h1, h2] at hm; simp at hm
    · rfl
  have hstab : ∀ t s, dpIter D isBad psi E (t + 1) = dpIter D isBad psi E t →
      t ≤ s → dpIter D isBad psi E s = dpIter D isBad psi E t := by
    intro t s hfix hts
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hts
    clear hts
    induction r with
    | zero => simp
    | succ r ih =>
      have heq : t + (r + 1) = (t + r) + 1 := by omega
      rw [heq]
      show dpStep D isBad psi E (dpIter D isBad psi E (t + r)) = dpIter D isBad psi E t
      rw [ih]; exact hfix
  by_contra hne_end
  have hne_all : ∀ t ≤ k * D, dpIter D isBad psi E (t + 1) ≠ dpIter D isBad psi E t := by
    intro t ht heq
    apply hne_end
    have h1 := hstab t (k * D + 1) heq (by omega)
    have h2 := hstab t (k * D) heq ht
    rw [h1, h2]
  have hdrop : ∀ t ≤ k * D + 1, cnt t + t ≤ k * D := by
    intro t
    induction t with
    | zero =>
      intro _
      have hle : cnt 0 ≤ (Finset.univ : Finset (Fin k × Fin D)).card := Finset.card_le_univ _
      simpa using hle
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hcnt_lt t (hne_all t (by omega))
      omega
  have := hdrop (k * D + 1) (le_refl _)
  omega

lemma dpIter_iff_validZ {k : Nat} (hk : 0 < k)
    (φ : Fin k → Fin k → Int → Int)
    (hmono : ∀ i j a b, a ≤ b → φ i j a ≤ φ i j b)
    (hper : ∀ i j a, φ i j (a + 3) = φ i j a + 3)
    (y0 : Fin k → Int) (hy0 : ∀ i j, φ i j (y0 i) ≤ y0 j)
    (isBadZ : Fin k → Int → Bool) (hBad3 : ∀ j a, isBadZ j (a - 3) = isBadZ j a)
    (psi : Fin k → Fin k → Fin (3 * k) → Nat)
    (hpsi : ∀ i j (d : Fin (3 * k)) (a : Nat), φ i j (y0 i + (a : Int)) ≤ y0 j + (d.val : Int) ↔ a ≤ psi i j d)
    (E : Fin k → Bool) :
    let D := 3 * k
    let isBad : Fin k → Fin D → Bool := fun j d => isBadZ j (y0 j + (d.val : Int))
    let BT := dpIter D isBad psi E (k * D)
    (BT ⟨0, hk⟩ ⟨0, by omega⟩ = true ∧ ∀ j : Fin k, ∃ d : Fin D, BT j d = true) ↔
    ∃ z : Fin k → Nat, z ⟨0, hk⟩ = 0 ∧
      (∀ j, isBadZ j (y0 j + (z j : Int)) = true → E j = true) ∧
      ∀ i j, φ i j (y0 i + (z i : Int)) ≤ y0 j + (z j : Int) := by
  intro D isBad BT
  constructor
  · rintro ⟨hB0, hexB⟩
    have hfix : dpStep D isBad psi E BT = BT := dpIter_fixed isBad psi E
    have hex_nat : ∀ j : Fin k, ∃ d : Nat, ∃ hd : d < D, BT j ⟨d, hd⟩ = true := by
      intro j; obtain ⟨d, hd⟩ := hexB j; exact ⟨d.val, d.isLt, hd⟩
    let z : Fin k → Nat := fun j => Nat.find (hex_nat j)
    have hz_lt : ∀ j, z j < D := fun j => (Nat.find_spec (hex_nat j)).1
    have hz_true : ∀ j, BT j ⟨z j, hz_lt j⟩ = true := fun j => (Nat.find_spec (hex_nat j)).2
    have hz_min : ∀ j (d : Fin D), BT j d = true → z j ≤ d.val :=
      fun j d hd => Nat.find_min' (hex_nat j) ⟨d.isLt, hd⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · have hle : z ⟨0, hk⟩ ≤ 0 := hz_min ⟨0, hk⟩ ⟨0, by omega⟩ hB0
      omega
    · intro j hbad
      have hstep : dpStep D isBad psi E BT j ⟨z j, hz_lt j⟩ = true := by rw [hfix]; exact hz_true j
      dsimp [dpStep] at hstep
      simp only [Bool.and_eq_true] at hstep
      have hq := hstep.1
      have hb : isBad j ⟨z j, hz_lt j⟩ = true := hbad
      simp only [hb, ↓reduceIte] at hq
      by_cases hpos : 0 < z j
      · simp only [hpos, ↓reduceDIte, Bool.or_eq_true] at hq
        rcases hq with he | hprev
        · exact he
        · exfalso
          have hle := hz_min j ⟨z j - 1, by have := hz_lt j; omega⟩ hprev
          dsimp at hle; omega
      · simp only [hpos, ↓reduceDIte] at hq; exact hq
    · intro i j
      rw [hpsi i j ⟨z j, hz_lt j⟩ (z i)]
      have hstep : dpStep D isBad psi E BT j ⟨z j, hz_lt j⟩ = true := by rw [hfix]; exact hz_true j
      dsimp [dpStep] at hstep
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hstep
      have hi := hstep.2 i
      by_cases hlt : psi i j ⟨z j, hz_lt j⟩ < D
      · simp only [hlt, ↓reduceDIte] at hi
        exact hz_min i ⟨psi i j ⟨z j, hz_lt j⟩, hlt⟩ hi
      · have := hz_lt i; omega
  · intro hex
    obtain ⟨z, hz0, hzlt, hzE, hzphi⟩ :=
      minimal_offset_bounded hk φ hmono hper y0 hy0
        (fun j a => isBadZ j a = true → E j = true)
        (fun j a => by rw [hBad3]) hex
    have hall : ∀ t j (d : Fin D), z j ≤ d.val → dpIter D isBad psi E t j d = true := by
      intro t
      induction t with
      | zero => intro j d _; rfl
      | succ t ih =>
        intro j d hzd
        dsimp [dpIter, dpStep]
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
        refine ⟨?_, fun i => ?_⟩
        · by_cases hb : isBad j d = true
          · simp [hb]
            by_cases hpos : 0 < d.val
            · simp only [hpos, ↓reduceDIte, Bool.or_eq_true]
              by_cases heq : z j = d.val
              · left; apply hzE j; rw [heq]; exact hb
              · right; exact ih j ⟨d.val - 1, by omega⟩ (by dsimp; omega)
            · simp only [hpos, ↓reduceDIte]
              have heq : z j = d.val := by omega
              apply hzE j; rw [heq]; exact hb
          · simp [hb]
        · by_cases hlt : psi i j d < D
          · simp only [hlt, ↓reduceDIte]
            apply ih i ⟨psi i j d, hlt⟩
            dsimp
            rw [← hpsi i j d (z i)]
            exact (hzphi i j).trans (by omega)
          · simp only [hlt, ↓reduceDIte]
    exact ⟨hall (k * D) ⟨0, hk⟩ ⟨0, by omega⟩ (by omega),
      fun j => ⟨⟨z j, hzlt j⟩, hall (k * D) j ⟨z j, hzlt j⟩ (le_refl _)⟩⟩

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

def buildStepList {k D : Nat} (falseW trueW : Nat)
    (inW : Fin k → Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat)
    (tab : Fin k → Fin D → Nat) (base : Nat) :
    List (Fin k × Fin D) → List Gate × (Fin k → Fin D → Nat)
  | [] => ([], tab)
  | (j, d) :: rest =>
    let r1 : List Gate × Nat :=
      if isBad j d then
        if h : 0 < d.val then
          ([⟨GateOp.or, [inW j, tab j ⟨d.val - 1, by omega⟩]⟩], base)
        else ([], inW j)
      else ([], trueW)
    let base1 := base + r1.1.length
    let reqs : List Nat :=
      r1.2 :: (List.finRange k).filterMap (fun i =>
        if h : psi i j d < D then some (tab i ⟨psi i j d, h⟩) else none)
    let r2 := andList base1 trueW reqs
    let base2 := base1 + r2.1.length
    let r3 := buildStepList falseW trueW inW isBad psi tab base2 rest
    (r1.1 ++ r2.1 ++ r3.1, fun j' d' => if j' = j ∧ d' = d then r2.2 else r3.2 j' d')

lemma buildStepList_spec {k D : Nat} (falseW trueW : Nat)
    (inW : Fin k → Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat)
    (tab : Fin k → Fin D → Nat) (base : Nat)
    (htrue : trueW < base) (hin : ∀ j, inW j < base) (htab : ∀ j d, tab j d < base)
    (pairs : List (Fin k × Fin D)) (hnd : pairs.Nodup) :
    let res := buildStepList falseW trueW inW isBad psi tab base pairs
    res.1.length ≤ pairs.length * (k + 2) ∧
    WfGates base res.1 ∧
    (∀ j d, res.2 j d < base + res.1.length) ∧
    ∀ (x : List Bool), x.length = base → x.getD trueW false = true →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      ∀ p ∈ pairs, wfin.getD (res.2 p.1 p.2) false =
        dpStep D isBad psi (fun j => x.getD (inW j) false) (fun j d => x.getD (tab j d) false) p.1 p.2 := by
  induction pairs generalizing base with
  | nil =>
    refine ⟨by simp [buildStepList], wfGates_nil base, fun j d => by simpa [buildStepList] using htab j d,
      fun _ _ _ _ hp => nomatch hp⟩
  | cons p rest ih =>
    rcases p with ⟨j, d⟩
    rw [List.nodup_cons] at hnd
    let r1 : List Gate × Nat :=
      if isBad j d then
        if h : 0 < d.val then
          ([⟨GateOp.or, [inW j, tab j ⟨d.val - 1, by omega⟩]⟩], base)
        else ([], inW j)
      else ([], trueW)
    have hr1_len : r1.1.length ≤ 1 := by
      dsimp [r1]; split_ifs <;> simp
    have hr1_out : r1.2 < base + r1.1.length := by
      dsimp [r1]; split_ifs
      · simp
      · simp; exact hin j
      · simp; exact htrue
    have hr1_wf : WfGates base r1.1 := by
      dsimp [r1]; split_ifs
      · exact wfGates_singleton_bin GateOp.or (Or.inr rfl) (hin j) (htab j _)
      · exact wfGates_nil base
      · exact wfGates_nil base
    let base1 := base + r1.1.length
    let reqs : List Nat :=
      r1.2 :: (List.finRange k).filterMap (fun i =>
        if h : psi i j d < D then some (tab i ⟨psi i j d, h⟩) else none)
    have hreqs_len : reqs.length ≤ k + 1 := by
      have hf : ((List.finRange k).filterMap (fun i =>
          if h : psi i j d < D then some (tab i ⟨psi i j d, h⟩) else none)).length ≤ (List.finRange k).length :=
        List.length_filterMap_le _ _
      simp only [reqs, List.length_cons, List.length_finRange] at hf ⊢; omega
    have hreqs_lt : ∀ w ∈ reqs, w < base1 := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw2
      · exact hr1_out
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hw2
        by_cases hlt : psi i j d < D
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi; subst hi
          exact lt_of_lt_of_le (htab i _) (Nat.le_add_right _ _)
        · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hi
    let r2 := andList base1 trueW reqs
    have hr2_sp := andList_spec base1 trueW reqs (lt_of_lt_of_le htrue (Nat.le_add_right _ _)) hreqs_lt
    let base2 := base1 + r2.1.length
    let r3 := buildStepList falseW trueW inW isBad psi tab base2 rest
    have hih := ih base2 (by dsimp only [base2, base1]; omega)
      (fun i => lt_of_lt_of_le (hin i) (by dsimp only [base2, base1]; omega))
      (fun i e => lt_of_lt_of_le (htab i e) (by dsimp only [base2, base1]; omega)) hnd.2
    change (r1.1 ++ r2.1 ++ r3.1).length ≤ ((j, d) :: rest).length * (k + 2) ∧
      WfGates base (r1.1 ++ r2.1 ++ r3.1) ∧
      (∀ j' d', (if j' = j ∧ d' = d then r2.2 else r3.2 j' d') < base + (r1.1 ++ r2.1 ++ r3.1).length) ∧
      ∀ (x : List Bool), x.length = base → x.getD trueW false = true →
        ∀ q ∈ ((j, d) :: rest),
          ((r1.1 ++ r2.1 ++ r3.1).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).getD
            (if q.1 = j ∧ q.2 = d then r2.2 else r3.2 q.1 q.2) false =
          dpStep D isBad psi (fun j => x.getD (inW j) false) (fun j d => x.getD (tab j d) false) q.1 q.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have h2 : r2.1.length ≤ reqs.length := hr2_sp.1
      have h3 : r3.1.length ≤ rest.length * (k + 2) := hih.1
      have hmul : (rest.length + 1) * (k + 2) = rest.length * (k + 2) + (k + 2) := by ring
      omega
    · have hlen12 : base + (r1.1 ++ r2.1).length = base2 := by
        simp only [base2, base1, List.length_append, Nat.add_assoc]
      exact wfGates_append (wfGates_append hr1_wf hr2_sp.2.2.1) (hlen12 ▸ hih.2.1)
    · intro j' d'
      split_ifs
      · have h2 : r2.2 < base1 + r2.1.length := hr2_sp.2.1
        dsimp only [base1] at h2
        simp only [List.length_append]; omega
      · have h3 : r3.2 j' d' < base2 + r3.1.length := hih.2.2.1 j' d'
        dsimp only [base2, base1] at h3
        simp only [List.length_append]; omega
    · intro x hx hxtrue q hq
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      let x2 := r2.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
      let x3 := r3.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x2
      have hx1_len : x1.length = base1 := by dsimp only [x1, base1]; rw [evalGates_length, hx]
      have hx2_len : x2.length = base2 := by dsimp only [x2, base2]; rw [evalGates_length, hx1_len]
      have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
        fun u hu => evalGates_prefix r1.1 x u (hx ▸ hu)
      have hx2_pref : ∀ u < base1, x2.getD u false = x1.getD u false :=
        fun u hu => evalGates_prefix r2.1 x1 u (hx1_len ▸ hu)
      have hx3_pref : ∀ u < base2, x3.getD u false = x2.getD u false :=
        fun u hu => evalGates_prefix r3.1 x2 u (hx2_len ▸ hu)
      have hfold_eq : ((r1.1 ++ r2.1 ++ r3.1).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x) = x3 := by
        simp only [evalGates_append, x1, x2, x3]
      rw [hfold_eq]
      rcases List.mem_cons.mp hq with rfl | hqrest
      · simp only [true_and, ↓reduceIte]
        rw [hx3_pref r2.2 hr2_sp.2.1]
        have hr2_ev := hr2_sp.2.2.2 x1 hx1_len (by rw [hx1_pref trueW htrue]; exact hxtrue)
        rw [hr2_ev]
        have hr1_ev : x1.getD r1.2 false =
            if isBad j d then
              if h : 0 < d.val then x.getD (inW j) false || x.getD (tab j ⟨d.val - 1, by omega⟩) false
              else x.getD (inW j) false
            else true := by
          dsimp [r1, x1]
          split_ifs with hb hd
          · rw [← hx, eval_bin_gate]; simp [GateOp.eval]
          · rfl
          · exact hxtrue
        dsimp [dpStep, reqs]
        rw [hr1_ev]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, List.mem_filterMap, List.mem_finRange, true_and, true_implies]
        constructor
        · intro hall i
          by_cases hlt : psi i j d < D
          · simp only [hlt, ↓reduceDIte]
            have hmem : ∃ a, (if h : psi a j d < D then some (tab a ⟨psi a j d, h⟩) else none) = some (tab i ⟨psi i j d, hlt⟩) :=
              ⟨i, by simp only [hlt, ↓reduceDIte]⟩
            have := hall (tab i ⟨psi i j d, hlt⟩) hmem
            rwa [hx1_pref _ (htab i _)] at this
          · simp only [hlt, ↓reduceDIte]
        · intro hall w hw
          obtain ⟨i, hi⟩ := hw
          by_cases hlt : psi i j d < D
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hi; subst hi
            rw [hx1_pref _ (htab i _)]
            have := hall i; simpa only [hlt, ↓reduceDIte] using this
          · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hi
      · have hne : ¬ (q.1 = j ∧ q.2 = d) := by
          rintro ⟨h1, h2⟩
          have hqeq : q = (j, d) := Prod.ext h1 h2
          rw [hqeq] at hqrest
          exact hnd.1 hqrest
        simp only [hne, ↓reduceIte]
        have hih_ev := hih.2.2.2 x2 hx2_len (by rw [hx2_pref trueW (lt_of_lt_of_le htrue (Nat.le_add_right _ _)), hx1_pref trueW htrue]; exact hxtrue) q hqrest
        have hsame_in : (fun j' => x2.getD (inW j') false) = (fun j' => x.getD (inW j') false) := by
          funext j'; rw [hx2_pref _ (lt_of_lt_of_le (hin j') (Nat.le_add_right _ _)), hx1_pref _ (hin j')]
        have hsame_tab : (fun j' d' => x2.getD (tab j' d') false) = (fun j' d' => x.getD (tab j' d') false) := by
          funext j' d'; rw [hx2_pref _ (lt_of_lt_of_le (htab j' d') (Nat.le_add_right _ _)), hx1_pref _ (htab j' d')]
        rw [hsame_in, hsame_tab] at hih_ev
        exact hih_ev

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

def buildIter {k D : Nat} (falseW trueW : Nat)
    (inW : Fin k → Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) :
    Nat → Nat → (Fin k → Fin D → Nat) → List Gate × (Fin k → Fin D → Nat)
  | 0, _, tab => ([], tab)
  | t + 1, base, tab =>
    let r1 := buildStepList falseW trueW inW isBad psi tab base (allPairs k D)
    let r2 := buildIter falseW trueW inW isBad psi t (base + r1.1.length) r1.2
    (r1.1 ++ r2.1, r2.2)

lemma buildIter_spec {k D : Nat} (falseW trueW : Nat)
    (inW : Fin k → Nat) (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat)
    (t base : Nat) (tab : Fin k → Fin D → Nat)
    (htrue : trueW < base) (hin : ∀ j, inW j < base) (htab : ∀ j d, tab j d < base) :
    let res := buildIter falseW trueW inW isBad psi t base tab
    res.1.length ≤ t * (k * D * (k + 2)) ∧
    WfGates base res.1 ∧
    (∀ j d, res.2 j d < base + res.1.length) ∧
    ∀ (x : List Bool) (B0 : Fin k → Fin D → Bool),
      x.length = base → x.getD trueW false = true →
      (∀ j d, x.getD (tab j d) false = B0 j d) →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      ∀ j d, wfin.getD (res.2 j d) false =
        (Nat.iterate (dpStep D isBad psi (fun j => x.getD (inW j) false)) t B0) j d := by
  induction t generalizing base tab with
  | zero =>
    refine ⟨by simp [buildIter], wfGates_nil base, fun j d => by simpa [buildIter] using htab j d,
      fun x B0 _ _ hB0 j d => hB0 j d⟩
  | succ t ih =>
    let r1 := buildStepList falseW trueW inW isBad psi tab base (allPairs k D)
    have hr1 := buildStepList_spec falseW trueW inW isBad psi tab base htrue hin htab (allPairs k D) (allPairs_nodup k D)
    have hr1_len : r1.1.length ≤ k * D * (k + 2) := by rw [← allPairs_length k D]; exact hr1.1
    have hih := ih (base + r1.1.length) r1.2
      (lt_of_lt_of_le htrue (Nat.le_add_right _ _))
      (fun j => lt_of_lt_of_le (hin j) (Nat.le_add_right _ _)) hr1.2.2.1
    dsimp only [buildIter]
    refine ⟨?_, wfGates_append hr1.2.1 hih.2.1, ?_, ?_⟩
    · simp only [List.length_append]
      have := hih.1
      calc r1.1.length + (buildIter falseW trueW inW isBad psi t (base + r1.1.length) r1.2).1.length
          ≤ k * D * (k + 2) + t * (k * D * (k + 2)) := Nat.add_le_add hr1_len this
        _ = (t + 1) * (k * D * (k + 2)) := by ring
    · intro j d
      have h := hih.2.2.1 j d
      simp only [List.length_append, r1] at h ⊢; omega
    · intro x B0 hx hxtrue hB0 j d
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      have hx1_len : x1.length = base + r1.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
      have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
        fun u hu => evalGates_prefix r1.1 x u (hx ▸ hu)
      have hx1_tab : ∀ j' d', x1.getD (r1.2 j' d') false =
          dpStep D isBad psi (fun j => x.getD (inW j) false) B0 j' d' := by
        intro j' d'
        have h1 := hr1.2.2.2 x hx hxtrue (j', d') (allPairs_mem (j', d'))
        have hB0_eq : (fun j d => x.getD (tab j d) false) = B0 := funext fun j => funext fun d => hB0 j d
        rwa [hB0_eq] at h1
      rw [evalGates_append]
      have hih_ev := hih.2.2.2 x1 (dpStep D isBad psi (fun j => x.getD (inW j) false) B0)
        hx1_len (by rw [hx1_pref trueW htrue]; exact hxtrue) hx1_tab j d
      have hsame_in : (fun j => x1.getD (inW j) false) = (fun j => x.getD (inW j) false) := by
        funext i; exact hx1_pref (inW i) (hin i)
      rw [hsame_in] at hih_ev
      rw [hih_ev, Function.iterate_succ_apply]

lemma iterate_dpStep_eq {k D : Nat} (isBad : Fin k → Fin D → Bool)
    (psi : Fin k → Fin k → Fin D → Nat) (E : Fin k → Bool) (t : Nat) :
    Nat.iterate (dpStep D isBad psi E) t (fun _ _ => true) = dpIter D isBad psi E t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

def buildOrRows {k D : Nat} (falseW : Nat) (tab : Fin k → Fin D → Nat) (base : Nat) :
    List (Fin k) → List Gate × List Nat
  | [] => ([], [])
  | j :: js =>
    let r1 := orList base falseW ((List.finRange D).map (fun d => tab j d))
    let r2 := buildOrRows falseW tab (base + r1.1.length) js
    (r1.1 ++ r2.1, r1.2 :: r2.2)

lemma buildOrRows_spec {k D : Nat} (falseW : Nat) (tab : Fin k → Fin D → Nat) (base : Nat)
    (hfalse : falseW < base) (htab : ∀ j d, tab j d < base) (js : List (Fin k)) :
    let res := buildOrRows falseW tab base js
    res.1.length ≤ js.length * D ∧
    WfGates base res.1 ∧
    (∀ w ∈ res.2, w < base + res.1.length) ∧
    ∀ x : List Bool, x.length = base → x.getD falseW false = false →
      let wfin := res.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      res.2.all (fun w => wfin.getD w false) =
      js.all (fun j => (List.finRange D).any (fun d => x.getD (tab j d) false)) := by
  induction js generalizing base with
  | nil =>
    refine ⟨by simp [buildOrRows], wfGates_nil base, fun _ h => (List.not_mem_nil h).elim, fun _ _ _ => rfl⟩
  | cons j js ih =>
    let r1 := orList base falseW ((List.finRange D).map (fun d => tab j d))
    have hr1 := orList_spec base falseW ((List.finRange D).map (fun d => tab j d)) hfalse
      (fun w hw => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact htab j d)
    have hr1_len : r1.1.length ≤ D := by simpa using hr1.1
    have hih := ih (base + r1.1.length) (lt_of_lt_of_le hfalse (Nat.le_add_right _ _))
      (fun j' d' => lt_of_lt_of_le (htab j' d') (Nat.le_add_right _ _))
    dsimp only [buildOrRows]
    refine ⟨?_, wfGates_append hr1.2.2.1 hih.2.1, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have := hih.1; calc r1.1.length + (buildOrRows falseW tab (base + r1.1.length) js).1.length
          ≤ D + js.length * D := Nat.add_le_add hr1_len this
        _ = (js.length + 1) * D := by ring
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw2
      · have h := hr1.2.1; simp only [List.length_append] at h ⊢; omega
      · have h : w < base + r1.1.length + (buildOrRows falseW tab (base + r1.1.length) js).1.length := hih.2.2.1 w hw2
        simp only [List.length_append]; dsimp only [r1] at h; omega
    · intro x hx hxfalse
      let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
      have hx1_len : x1.length = base + r1.1.length := by dsimp only [x1]; rw [evalGates_length, hx]
      have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
        fun u hu => evalGates_prefix r1.1 x u (hx ▸ hu)
      rw [evalGates_append, List.all_cons, List.all_cons]
      congr 1
      · rw [evalGates_prefix _ x1 r1.2 (hx1_len ▸ hr1.2.1)]
        have h1 := hr1.2.2.2 x hx hxfalse
        rw [h1, List.any_map]; rfl
      · have h2 := hih.2.2.2 x1 hx1_len (by rw [hx1_pref falseW hfalse]; exact hxfalse)
        rw [h2]
        congr 1; funext j'
        congr 1; funext d'
        exact hx1_pref (tab j' d') (htab j' d')

lemma build_one_residue {k : Nat} (hk : 0 < k) (falseW trueW base : Nat)
    (hfalse : falseW < base) (htrue : trueW < base)
    (inW : Fin k → Nat) (hin : ∀ j, inW j < base)
    (isBad : Fin k → Fin (3 * k) → Bool)
    (psi : Fin k → Fin k → Fin (3 * k) → Nat) :
    ∃ (gs : List Gate) (outW : Nat),
      gs.length ≤ 9 * k ^ 4 * (k + 2) + 3 * k ^ 2 + k + 1 ∧
      outW < base + gs.length ∧
      WfGates base gs ∧
      ∀ x : List Bool, x.length = base → x.getD falseW false = false → x.getD trueW false = true →
        let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        let BT := dpIter (3 * k) isBad psi (fun j => x.getD (inW j) false) (k * (3 * k))
        wfin.getD outW false = true ↔
          (BT ⟨0, hk⟩ ⟨0, by omega⟩ = true ∧ ∀ j : Fin k, ∃ d : Fin (3 * k), BT j d = true) := by
  let D := 3 * k
  let r1 := buildIter falseW trueW inW isBad psi (k * D) base (fun _ _ => trueW)
  have hr1 := buildIter_spec falseW trueW inW isBad psi (k * D) base (fun _ _ => trueW) htrue hin (fun _ _ => htrue)
  let base1 := base + r1.1.length
  let r2 := buildOrRows falseW r1.2 base1 (List.finRange k)
  have hr2 := buildOrRows_spec falseW r1.2 base1 (lt_of_lt_of_le hfalse (Nat.le_add_right _ _)) hr1.2.2.1 (List.finRange k)
  let base2 := base1 + r2.1.length
  let reqs := r1.2 ⟨0, hk⟩ ⟨0, by omega⟩ :: r2.2
  have hreqs_lt : ∀ w ∈ reqs, w < base2 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw2
    · exact lt_of_lt_of_le (hr1.2.2.1 _ _) (Nat.le_add_right _ _)
    · exact hr2.2.2.1 w hw2
  let r3 := andList base2 trueW reqs
  have hr3 := andList_spec base2 trueW reqs (lt_of_lt_of_le htrue (by omega)) hreqs_lt
  have hr2_len_list : r2.2.length = k := by
    have hgen : ∀ (js : List (Fin k)) (b : Nat), (buildOrRows falseW r1.2 b js).2.length = js.length := by
      intro js; induction js with
      | nil => intro _; rfl
      | cons j js ih => intro b; simp [buildOrRows, ih]
    simpa using hgen (List.finRange k) base1
  refine ⟨r1.1 ++ r2.1 ++ r3.1, r3.2, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have h1 : r1.1.length ≤ 9 * k ^ 4 * (k + 2) := by
      have := hr1.1
      have heq : k * D * (k * D * (k + 2)) = 9 * k ^ 4 * (k + 2) := by dsimp [D]; ring
      rwa [heq] at this
    have h2 : r2.1.length ≤ 3 * k ^ 2 := by
      have := hr2.1; simp only [List.length_finRange] at this
      have heq : k * D = 3 * k ^ 2 := by dsimp [D]; ring
      rwa [heq] at this
    have h3 : r3.1.length ≤ k + 1 := by
      have := hr3.1; simp only [reqs, List.length_cons, hr2_len_list] at this; exact this
    omega
  · simp only [List.length_append]; have h : r3.2 < base2 + r3.1.length := hr3.2.1; dsimp only [base2, base1] at h; omega
  · have hlen12 : base + (r1.1 ++ r2.1).length = base2 := by
      simp only [base2, base1, List.length_append, Nat.add_assoc]
    exact wfGates_append (wfGates_append hr1.2.1 hr2.2.1) (hlen12 ▸ hr3.2.2.1)
  · intro x hx hxfalse hxtrue
    let x1 := r1.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    let x2 := r2.1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
    have hx1_len : x1.length = base1 := by dsimp only [x1, base1]; rw [evalGates_length, hx]
    have hx2_len : x2.length = base2 := by dsimp only [x2, base2]; rw [evalGates_length, hx1_len]
    have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
      fun u hu => evalGates_prefix r1.1 x u (hx ▸ hu)
    have hx2_pref : ∀ u < base1, x2.getD u false = x1.getD u false :=
      fun u hu => evalGates_prefix r2.1 x1 u (hx1_len ▸ hu)
    have h1_ev : ∀ j d, x1.getD (r1.2 j d) false =
        dpIter D isBad psi (fun j => x.getD (inW j) false) (k * D) j d := by
      intro j d
      have := hr1.2.2.2 x (fun _ _ => true) hx hxtrue (fun _ _ => hxtrue) j d
      rwa [iterate_dpStep_eq] at this
    have h2_ev := hr2.2.2.2 x1 hx1_len (by rw [hx1_pref falseW hfalse]; exact hxfalse)
    have h3_ev := hr3.2.2.2 x2 hx2_len (by rw [hx2_pref trueW (lt_of_lt_of_le htrue (Nat.le_add_right _ _)), hx1_pref trueW htrue]; exact hxtrue)
    simp only [evalGates_append]
    rw [h3_ev]
    simp only [reqs, List.all_cons, Bool.and_eq_true]
    rw [hx2_pref _ (hr1.2.2.1 _ _), h1_ev, h2_ev]
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_implies]
    simp_rw [h1_ev]; rfl

lemma build_one_perm {h m n : Nat} (hn : 0 < n) (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ v : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (g : Fin (h + 1) → Fin 3) (hg : Proper src dst g) (A : Fin (h + 1) → Fin 3 → Bool)
    (port : Fin n → Fin n → Fin (h + 1))
    (hne : ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y)
    (σ : Equiv.Perm (Fin n)) (base : Nat) (hbase : n * n + 2 ≤ base) :
    let k := n * n
    ∃ (gs : List Gate) (outW : Nat),
      gs.length ≤ 42 * (k + 1) ^ 5 - 1 ∧
      outW < base + gs.length ∧
      WfGates base gs ∧
      ∀ E : Fin n → Fin n → Bool, ∀ x : List Bool,
        x.length = base →
        (∀ i j : Fin n, x.getD (i.val * n + j.val) false = E i j) →
        x.getD k false = false → x.getD (k + 1) false = true →
        let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
        wfin.getD outW false = true ↔
          ∃ f : Fin (h + 1) → Fin 3, Good src dst g A f ∧ ∀ i j : Fin n, f (port i j) = 1 → E i (σ j) = true := by
  classical
  intro k
  have hk : 0 < k := Nat.mul_pos hn hn
  let port' : Fin k → Fin (h + 1) := fun p => port ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % n, Nat.mod_lt _ hn⟩
  let inW : Fin k → Nat := fun p => (p.val / n) * n + (σ ⟨p.val % n, Nat.mod_lt _ hn⟩).val
  have hinW_lt : ∀ p : Fin k, inW p < base := by
    intro p
    have h1 : p.val / n < n := Nat.div_lt_of_lt_mul p.isLt
    have h2 : (σ ⟨p.val % n, Nat.mod_lt _ hn⟩).val < n := (σ _).isLt
    have h3 : (p.val / n) * n + (σ ⟨p.val % n, Nat.mod_lt _ hn⟩).val < n * n := by
      calc (p.val / n) * n + (σ ⟨p.val % n, Nat.mod_lt _ hn⟩).val
          < (p.val / n) * n + n := Nat.add_lt_add_left h2 _
        _ = (p.val / n + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n h1
    dsimp [inW]; omega
  obtain ⟨φ, hφ_mono, hφ_per, hφ_iff⟩ := exists_phiZ hconn hg port' hne
  let isBadZ : Fin k → Int → Bool := fun p a => decide (shiftColorZ (g (port' p)) a = 1)
  have hBad3 : ∀ p a, isBadZ p (a - 3) = isBadZ p a := by
    intro p a; simp [isBadZ, shiftColorZ_sub_three]
  have hone_r : ∀ (r0 : Fin 3) (b0 : Nat), base ≤ b0 →
      ∃ (gs : List Gate) (outW : Nat),
        gs.length ≤ 9 * k ^ 4 * (k + 2) + 3 * k ^ 2 + k + 1 ∧
        outW < b0 + gs.length ∧
        WfGates b0 gs ∧
        ∀ E : Fin n → Fin n → Bool, ∀ x : List Bool,
          x.length = b0 →
          (∀ i j : Fin n, x.getD (i.val * n + j.val) false = E i j) →
          x.getD k false = false → x.getD (k + 1) false = true →
          let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
          wfin.getD outW false = true ↔
            ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧ y (port' ⟨0, hk⟩) = (r0.val : Int) ∧
              ∀ p : Fin k, shiftColorZ (g (port' p)) (y (port' p)) = 1 →
                E ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ (σ ⟨p.val % n, Nat.mod_lt _ hn⟩) = true := by
    intro r0 b0 hb0
    let y0 : Fin k → Int := fun p => φ ⟨0, hk⟩ p (r0.val : Int)
    by_cases hr0_ok : y0 ⟨0, hk⟩ = (r0.val : Int)
    · have hy0_tri : ∀ i j, φ i j (y0 i) ≤ y0 j := by
        intro i j
        obtain ⟨y, hy, h0, hj⟩ := (hφ_iff ⟨0, hk⟩ j (r0.val : Int) (y0 j)).mp (le_refl _)
        have hi : y0 i ≤ y (port' i) := (hφ_iff ⟨0, hk⟩ i (r0.val : Int) (y (port' i))).mpr ⟨y, hy, h0, le_refl _⟩
        exact (hφ_iff i j (y0 i) (y0 j)).mpr ⟨y, hy, hi, hj⟩
      have hex_psi : ∀ (i j : Fin k) (d : Fin (3 * k)),
          ∃ a : Nat, ¬ (φ i j (y0 i + (a : Int)) ≤ y0 j + (d.val : Int)) := by
        intro i j d
        let m : Nat := (y0 j + (d.val : Int) - φ i j (y0 i)).toNat + 1
        refine ⟨3 * m, ?_⟩
        rw [Nat.cast_mul, Nat.cast_ofNat, phi_shift_nat φ hφ_per i j (y0 i) m]
        dsimp [m]; omega
      let psi : Fin k → Fin k → Fin (3 * k) → Nat := fun i j d => Nat.find (hex_psi i j d) - 1
      have hpsi_spec : ∀ (i j : Fin k) (d : Fin (3 * k)) (a : Nat),
          φ i j (y0 i + (a : Int)) ≤ y0 j + (d.val : Int) ↔ a ≤ psi i j d := by
        intro i j d a
        have hpos : 0 < Nat.find (hex_psi i j d) := by
          by_contra h0
          have heq0 : Nat.find (hex_psi i j d) = 0 := by omega
          have hbad := Nat.find_spec (hex_psi i j d)
          rw [heq0] at hbad; simp at hbad
          have := hy0_tri i j; omega
        constructor
        · intro hle
          by_contra hgt
          have hge : Nat.find (hex_psi i j d) ≤ a := by dsimp [psi] at hgt; omega
          have hbad := Nat.find_spec (hex_psi i j d)
          exact hbad ((hφ_mono i j _ _ (by omega)).trans hle)
        · intro hle
          have hlt : a < Nat.find (hex_psi i j d) := by dsimp [psi] at hle; omega
          by_contra hbad
          exact Nat.find_min (hex_psi i j d) hlt hbad
      let isBad : Fin k → Fin (3 * k) → Bool := fun p d => isBadZ p (y0 p + (d.val : Int))
      obtain ⟨gs, outW, hlen, hout, hwf, hev⟩ :=
        build_one_residue hk k (k + 1) b0 (by omega) (by omega) inW (fun p => lt_of_lt_of_le (hinW_lt p) hb0) isBad psi
      refine ⟨gs, outW, hlen, hout, hwf, fun E x hx hE hxF hxT => ?_⟩
      have hev' := hev x hx hxF hxT
      dsimp only at hev' ⊢
      rw [hev']
      have hE_eq : (fun p : Fin k => x.getD (inW p) false) =
          (fun p : Fin k => E ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ (σ ⟨p.val % n, Nat.mod_lt _ hn⟩)) := by
        funext p; dsimp only [inW]
        exact hE ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ (σ ⟨p.val % n, Nat.mod_lt _ hn⟩)
      rw [hE_eq]
      have hdp := dpIter_iff_validZ hk φ hφ_mono hφ_per y0 hy0_tri isBadZ hBad3 psi hpsi_spec
        (fun p : Fin k => E ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ (σ ⟨p.val % n, Nat.mod_lt _ hn⟩))
      dsimp only at hdp
      rw [hdp]
      constructor
      · rintro ⟨z, hz0, hzE, hzphi⟩
        have hpair : ∀ i j : Fin k, ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y ∧
            y0 i + (z i : Int) ≤ y (port' i) ∧ y (port' j) ≤ y0 j + (z j : Int) :=
          fun i j => (hφ_iff i j _ _).mp (hzphi i j)
        obtain ⟨y, hyP, hyx⟩ := (birkhoff_projZ hk port' (fun p => y0 p + (z p : Int))).mpr hpair
        refine ⟨y, hyP, ?_, fun p hp => ?_⟩
        · rw [hyx ⟨0, hk⟩, hz0, hr0_ok]; simp
        · rw [hyx p] at hp
          exact hzE p (by simp [isBadZ, hp])
      · rintro ⟨y, hyP, hy0_val, hyE⟩
        have hge_y0 : ∀ p : Fin k, y0 p ≤ y (port' p) :=
          fun p => (hφ_iff ⟨0, hk⟩ p (r0.val : Int) (y (port' p))).mpr ⟨y, hyP, le_of_eq hy0_val.symm, le_refl _⟩
        let z : Fin k → Nat := fun p => (y (port' p) - y0 p).toNat
        have hz_eq : ∀ p, y0 p + (z p : Int) = y (port' p) := by
          intro p; have := hge_y0 p; dsimp [z]; omega
        refine ⟨z, ?_, fun p hp => ?_, fun i j => ?_⟩
        · dsimp [z]; rw [hy0_val, hr0_ok]; simp
        · rw [hz_eq p] at hp; exact hyE p (of_decide_eq_true hp)
        · rw [hz_eq i, hz_eq j]
          exact (hφ_iff i j _ _).mpr ⟨y, hyP, le_refl _, le_refl _⟩
    · refine ⟨[], k, by simp, by omega, wfGates_nil b0, fun E x hx _ hxF _ => ?_⟩
      simp only [List.foldl_nil, hxF, Bool.false_eq_true, false_iff]
      rintro ⟨y, hyP, hy0_val, _⟩
      have hle1 : y0 ⟨0, hk⟩ ≤ (r0.val : Int) :=
        (hφ_iff ⟨0, hk⟩ ⟨0, hk⟩ (r0.val : Int) (r0.val : Int)).mpr ⟨y, hyP, le_of_eq hy0_val.symm, le_of_eq hy0_val⟩
      obtain ⟨y', hy', h1, h2⟩ := (hφ_iff ⟨0, hk⟩ ⟨0, hk⟩ (r0.val : Int) (y0 ⟨0, hk⟩)).mp (le_refl _)
      exact hr0_ok (le_antisymm hle1 (h1.trans h2))
  obtain ⟨g0, w0, hl0, ho0, hwf0, hev0⟩ := hone_r 0 base (le_refl _)
  let b1 := base + g0.length
  obtain ⟨g1, w1, hl1, ho1, hwf1, hev1⟩ := hone_r 1 b1 (Nat.le_add_right _ _)
  let b2 := b1 + g1.length
  obtain ⟨g2, w2, hl2, ho2, hwf2, hev2⟩ := hone_r 2 b2 (by dsimp [b2, b1]; omega)
  let b3 := b2 + g2.length
  let rOr := orList b3 k [w0, w1, w2]
  have hrOr := orList_spec b3 k [w0, w1, w2] (by dsimp [b3, b2, b1]; omega)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · dsimp [b3, b2, b1]; omega
      · dsimp [b3, b2]; omega
      · exact ho2)
  refine ⟨g0 ++ g1 ++ g2 ++ rOr.1, rOr.2, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have h4 : rOr.1.length ≤ 3 := hrOr.1
    have hbound : 3 * (9 * k ^ 4 * (k + 2) + 3 * k ^ 2 + k + 1) + 3 ≤ 42 * (k + 1) ^ 5 - 1 := by
      have h5 : 42 * (k + 1) ^ 5 = 42 * k ^ 5 + 210 * k ^ 4 + 420 * k ^ 3 + 420 * k ^ 2 + 210 * k + 42 := by ring
      have hl : 3 * (9 * k ^ 4 * (k + 2) + 3 * k ^ 2 + k + 1) + 3 = 27 * k ^ 5 + 54 * k ^ 4 + 9 * k ^ 2 + 3 * k + 6 := by ring
      omega
    omega
  · simp only [List.length_append]; have h : rOr.2 < b3 + rOr.1.length := hrOr.2.1; dsimp only [b3, b2, b1] at h; omega
  · have hlen2 : base + (g0 ++ g1).length = b2 := by
      simp only [b2, b1, List.length_append, Nat.add_assoc]
    have hlen3 : base + (g0 ++ g1 ++ g2).length = b3 := by
      simp only [b3, b2, b1, List.length_append, Nat.add_assoc]
    exact wfGates_append (wfGates_append (wfGates_append hwf0 hwf1) (hlen2 ▸ hwf2)) (hlen3 ▸ hrOr.2.2.1)
  · intro E x hx hE hxF hxT
    have hidx_lt : ∀ i j : Fin n, i.val * n + j.val < n * n := fun i j => by
      have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      have h2 : (i.val + 1) * n = i.val * n + n := by ring
      have h3 := j.isLt; omega
    let x1 := g0.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    let x2 := g1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1
    let x3 := g2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x2
    have hx1_len : x1.length = b1 := by dsimp only [x1, b1]; rw [evalGates_length, hx]
    have hx2_len : x2.length = b2 := by dsimp only [x2, b2]; rw [evalGates_length, hx1_len]
    have hx3_len : x3.length = b3 := by dsimp only [x3, b3]; rw [evalGates_length, hx2_len]
    have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
      fun u hu => evalGates_prefix g0 x u (hx ▸ hu)
    have hx2_pref : ∀ u < b1, x2.getD u false = x1.getD u false :=
      fun u hu => evalGates_prefix g1 x1 u (hx1_len ▸ hu)
    have hx3_pref : ∀ u < b2, x3.getD u false = x2.getD u false :=
      fun u hu => evalGates_prefix g2 x2 u (hx2_len ▸ hu)
    have hE1 : ∀ i j : Fin n, x1.getD (i.val * n + j.val) false = E i j := fun i j => by
      have hlt : i.val * n + j.val < base := by have := hidx_lt i j; omega
      rw [hx1_pref _ hlt, hE]
    have hE2 : ∀ i j : Fin n, x2.getD (i.val * n + j.val) false = E i j := fun i j => by
      have hlt : i.val * n + j.val < b1 := by have := hidx_lt i j; dsimp only [b1]; omega
      rw [hx2_pref _ hlt, hE1]
    have hF1 : x1.getD k false = false := by rw [hx1_pref k (by omega), hxF]
    have hT1 : x1.getD (k + 1) false = true := by rw [hx1_pref (k + 1) (by omega), hxT]
    have hF2 : x2.getD k false = false := by rw [hx2_pref k (by dsimp [b1]; omega), hF1]
    have hT2 : x2.getD (k + 1) false = true := by rw [hx2_pref (k + 1) (by dsimp [b1]; omega), hT1]
    have hF3 : x3.getD k false = false := by rw [hx3_pref k (by dsimp [b2, b1]; omega), hF2]
    simp only [evalGates_append]
    rw [hrOr.2.2.2 x3 hx3_len hF3]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rw [hx3_pref w0 (lt_of_lt_of_le ho0 (Nat.le_add_right _ _)), hx2_pref w0 ho0, hx3_pref w1 ho1]
    have he0 := hev0 E x hx hE hxF hxT; dsimp only at he0
    have he1 := hev1 E x1 hx1_len hE1 hF1 hT1; dsimp only at he1
    have he2 := hev2 E x2 hx2_len hE2 hF2 hT2; dsimp only at he2
    rw [he0, he1, he2]
    constructor
    · rintro (⟨y, hyP, _, hyE⟩ | ⟨y, hyP, _, hyE⟩ | ⟨y, hyP, _, hyE⟩)
      · refine ⟨fun v => shiftColorZ (g v) (y v), validPotZ_to_good hg hyP, fun i j hij => ?_⟩
        let p : Fin k := ⟨i.val * n + j.val, hidx_lt i j⟩
        have hp1 : p.val / n = i.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
        have hp2 : p.val % n = j.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hport : port' p = port i j := by dsimp [port']; congr 1 <;> exact Fin.ext (by assumption)
        have hres := hyE p (by rw [hport]; exact hij)
        have heq1 : (⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin n) = i := Fin.ext hp1
        have heq2 : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hp2
        rwa [heq1, heq2] at hres
      · refine ⟨fun v => shiftColorZ (g v) (y v), validPotZ_to_good hg hyP, fun i j hij => ?_⟩
        let p : Fin k := ⟨i.val * n + j.val, hidx_lt i j⟩
        have hp1 : p.val / n = i.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
        have hp2 : p.val % n = j.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hport : port' p = port i j := by dsimp [port']; congr 1 <;> exact Fin.ext (by assumption)
        have hres := hyE p (by rw [hport]; exact hij)
        have heq1 : (⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin n) = i := Fin.ext hp1
        have heq2 : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hp2
        rwa [heq1, heq2] at hres
      · refine ⟨fun v => shiftColorZ (g v) (y v), validPotZ_to_good hg hyP, fun i j hij => ?_⟩
        let p : Fin k := ⟨i.val * n + j.val, hidx_lt i j⟩
        have hp1 : p.val / n = i.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
        have hp2 : p.val % n = j.val := by
          dsimp [p]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hport : port' p = port i j := by dsimp [port']; congr 1 <;> exact Fin.ext (by assumption)
        have hres := hyE p (by rw [hport]; exact hij)
        have heq1 : (⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin n) = i := Fin.ext hp1
        have heq2 : (⟨p.val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hp2
        rwa [heq1, heq2] at hres
    · rintro ⟨f, hfG, hfE⟩
      obtain ⟨y, hyP, hycol⟩ := good_to_validPotZ hconn hg hfG
      let q : Int := y (port' ⟨0, hk⟩) / 3
      let y' : Fin (h + 1) → Int := fun v => y v + 3 * (-q)
      have hy'P : ValidPotZ src dst g A y' := validPotZ_shift hyP (-q)
      have hy'col : ∀ v, shiftColorZ (g v) (y' v) = f v := by
        intro v
        have h1 : shiftColorZ (g v) (y' v) = shiftColorZ (g v) (y v) := by
          apply Fin.ext; dsimp [y', shiftColorZ]; omega
        rw [h1, ← hycol v]
      have hy'0 : y' (port' ⟨0, hk⟩) = 0 ∨ y' (port' ⟨0, hk⟩) = 1 ∨ y' (port' ⟨0, hk⟩) = 2 := by
        dsimp [y', q]; omega
      have hy'E : ∀ p : Fin k, shiftColorZ (g (port' p)) (y' (port' p)) = 1 →
          E ⟨p.val / n, Nat.div_lt_of_lt_mul p.isLt⟩ (σ ⟨p.val % n, Nat.mod_lt _ hn⟩) = true := by
        intro p hp; rw [hy'col] at hp; exact hfE _ _ hp
      rcases hy'0 with h0 | h1 | h2
      · exact Or.inl ⟨y', hy'P, h0, hy'E⟩
      · exact Or.inr (Or.inl ⟨y', hy'P, h1, hy'E⟩)
      · exact Or.inr (Or.inr ⟨y', hy'P, h2, hy'E⟩)

lemma fact_le_two_pow_sq (n : Nat) : n.factorial ≤ 2 ^ (n * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ 2 ^ (2 * n + 1) := by
      have : n + 1 ≤ 2 ^ n + 1 := by
        have := Nat.lt_two_pow_self (n := n); omega
      have h2 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [pow_succ]; ring
      have hpos2 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ 2 (by omega)
      omega
    have h2 : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
    rw [h2, pow_add]
    calc (n + 1) * n.factorial ≤ 2 ^ (2 * n + 1) * 2 ^ (n * n) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (n * n) * 2 ^ (2 * n + 1) := by ring

lemma greedy_cover_step {n : Nat} (S U : Finset (Equiv.Perm (Fin n))) :
    ∃ σ : Equiv.Perm (Fin n),
      ((U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) := by
  classical
  have hsum_hit : ∑ σ : Equiv.Perm (Fin n), (U.filter (fun π => ∃ τ ∈ S, σ * τ = π)).card =
      U.card * S.card := by
    calc ∑ σ : Equiv.Perm (Fin n), (U.filter (fun π => ∃ τ ∈ S, σ * τ = π)).card
        = ∑ σ : Equiv.Perm (Fin n), ∑ π ∈ U, if (∃ τ ∈ S, σ * τ = π) then 1 else 0 := by
            apply Finset.sum_congr rfl; intro σ _; rw [Finset.card_filter]
      _ = ∑ π ∈ U, ∑ σ : Equiv.Perm (Fin n), if (∃ τ ∈ S, σ * τ = π) then 1 else 0 := Finset.sum_comm
      _ = ∑ π ∈ U, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∃ τ ∈ S, σ * τ = π)).card := by
            apply Finset.sum_congr rfl; intro π _; rw [Finset.card_filter]
      _ = ∑ _π ∈ U, S.card := by
            apply Finset.sum_congr rfl; intro π _
            symm
            refine Finset.card_bij (fun τ _ => π * τ⁻¹) ?_ ?_ ?_
            · intro τ hτ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, by group⟩
            · intro τ1 _ τ2 _ heq
              have h1 : τ1⁻¹ = τ2⁻¹ := mul_left_cancel heq
              exact inv_injective h1
            · intro σ hσ
              obtain ⟨τ, hτ, hmul⟩ := (Finset.mem_filter.mp hσ).2
              exact ⟨τ, hτ, by rw [← hmul]; group⟩
      _ = U.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_miss : ∑ σ : Equiv.Perm (Fin n), (U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card +
      U.card * S.card = n.factorial * U.card := by
    rw [← hsum_hit, ← Finset.sum_add_distrib]
    have hsplit : ∀ σ : Equiv.Perm (Fin n),
        (U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card +
        (U.filter (fun π => ∃ τ ∈ S, σ * τ = π)).card = U.card := by
      intro σ
      have hdisj : Disjoint (U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π))
          (U.filter (fun π => ∃ τ ∈ S, σ * τ = π)) := by
        rw [Finset.disjoint_left]; intro π h1 h2
        obtain ⟨τ, hτ, heq⟩ := (Finset.mem_filter.mp h2).2
        exact (Finset.mem_filter.mp h1).2 τ hτ heq
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext π
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hU
        by_cases h : ∃ τ ∈ S, σ * τ = π
        · exact Or.inr ⟨hU, h⟩
        · push Not at h; exact Or.inl ⟨hU, h⟩
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hex : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ((U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ) ≤
      (U.card : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) := by
    by_contra hno
    push Not at hno
    have hgt : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (U.card : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) <
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ((U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_univ 1⟩ (fun σ hσ => hno σ hσ)
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hlhs : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        (U.card : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) =
        (n.factorial : ℝ) * (U.card : ℝ) - (U.card : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hpos]
    have hrhs : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ((U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ)) =
        (n.factorial : ℝ) * (U.card : ℝ) - (U.card : ℝ) * (S.card : ℝ) := by
      rw [← Nat.cast_sum]
      have hcast : ((∑ σ : Equiv.Perm (Fin n), (U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π)).card : Nat) : ℝ) +
          ((U.card * S.card : Nat) : ℝ) = ((n.factorial * U.card : Nat) : ℝ) := by
        exact_mod_cast hsum_miss
      push_cast at hcast
      linarith
    linarith
  obtain ⟨σ, _, hσ⟩ := hex
  exact ⟨σ, hσ⟩

lemma exists_perm_cover {n : Nat} (hn : 0 < n) (S : Finset (Equiv.Perm (Fin n))) (hS : 0 < S.card) :
    let M := (n.factorial * (n * n)) / S.card + 1
    ∃ L : List (Equiv.Perm (Fin n)), L.length = M ∧
      ∀ π : Equiv.Perm (Fin n), ∃ σ ∈ L, ∃ τ ∈ S, σ * τ = π := by
  classical
  intro M
  have hiter : ∀ m : Nat, ∃ L : List (Equiv.Perm (Fin n)), L.length = m ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ) ≤
      (n.factorial : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      simp [Fintype.card_perm]
    | succ m ih =>
      obtain ⟨L, hLlen, hLcard⟩ := ih
      let U := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π)
      obtain ⟨σ, hσ⟩ := greedy_cover_step S U
      refine ⟨σ :: L, by simp [hLlen], ?_⟩
      have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ' ∈ σ :: L, ∀ τ ∈ S, σ' * τ ≠ π) =
          U.filter (fun π => ∀ τ ∈ S, σ * τ ≠ π) := by
        ext π; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · intro h; exact ⟨fun σ' h' => h σ' (Or.inr h'), h σ (Or.inl rfl)⟩
        · rintro ⟨h1, h2⟩ σ' (rfl | h'); exact h2; exact h1 σ' h'
      rw [hfilt, pow_succ]
      have hnn : 0 ≤ (1 - (S.card : ℝ) / (n.factorial : ℝ)) := by
        have hle : S.card ≤ n.factorial := by
          have := Finset.card_le_univ S; simpa [Fintype.card_perm] using this
        have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have : (S.card : ℝ) / (n.factorial : ℝ) ≤ 1 := (div_le_one hpos).mpr (Nat.cast_le.mpr hle)
        linarith
      rw [← mul_assoc]
      exact hσ.trans (mul_le_mul_of_nonneg_right hLcard hnn)
  obtain ⟨L, hLlen, hLcard⟩ := hiter M
  refine ⟨L, hLlen, ?_⟩
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hMK : n.factorial * (n * n) < M * S.card := by
    dsimp [M]
    have hdiv := Nat.div_add_mod (n.factorial * (n * n)) S.card
    have hmod := Nat.mod_lt (n.factorial * (n * n)) hS
    nlinarith
  have hexp_step : 1 - (S.card : ℝ) / (n.factorial : ℝ) ≤ Real.exp (-((S.card : ℝ) / (n.factorial : ℝ))) := by
    have := Real.add_one_le_exp (-((S.card : ℝ) / (n.factorial : ℝ)))
    linarith
  have hnn : 0 ≤ 1 - (S.card : ℝ) / (n.factorial : ℝ) := by
    have hle : S.card ≤ n.factorial := by
      have := Finset.card_le_univ S; simpa [Fintype.card_perm] using this
    have : (S.card : ℝ) / (n.factorial : ℝ) ≤ 1 := (div_le_one hpos).mpr (Nat.cast_le.mpr hle)
    linarith
  have hpow : (1 - (S.card : ℝ) / (n.factorial : ℝ)) ^ M ≤ Real.exp (-((M : ℝ) * (S.card : ℝ) / (n.factorial : ℝ))) := by
    calc (1 - (S.card : ℝ) / (n.factorial : ℝ)) ^ M
        ≤ (Real.exp (-((S.card : ℝ) / (n.factorial : ℝ)))) ^ M := pow_le_pow_left₀ hnn hexp_step M
      _ = Real.exp ((M : ℝ) * (-((S.card : ℝ) / (n.factorial : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((M : ℝ) * (S.card : ℝ) / (n.factorial : ℝ))) := by congr 1; ring
  have hlt_exp : Real.exp (-((M : ℝ) * (S.card : ℝ) / (n.factorial : ℝ))) < Real.exp (-((n * n : Nat) : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    have h1 : ((n.factorial * (n * n) : Nat) : ℝ) < ((M * S.card : Nat) : ℝ) := Nat.cast_lt.mpr hMK
    push_cast at h1
    have h2 : ((n * n : Nat) : ℝ) < (M : ℝ) * (S.card : ℝ) / (n.factorial : ℝ) := by
      rw [lt_div_iff₀ hpos]; push_cast; linarith
    linarith
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hfact_lt_exp : (n.factorial : ℝ) < Real.exp ((n * n : Nat) : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n * n) := by exact_mod_cast fact_le_two_pow_sq n
    have h2 : (2 : ℝ) ^ (n * n) < (Real.exp 1) ^ (n * n) :=
      pow_lt_pow_left₀ h2_lt_e (by norm_num) (Nat.ne_of_gt (Nat.mul_pos hn hn))
    have h3 : (Real.exp 1) ^ (n * n) = Real.exp ((n * n : Nat) : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have hlt1 : (n.factorial : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) ^ M < 1 := by
    calc (n.factorial : ℝ) * (1 - (S.card : ℝ) / (n.factorial : ℝ)) ^ M
        ≤ (n.factorial : ℝ) * Real.exp (-((M : ℝ) * (S.card : ℝ) / (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hpos)
      _ < (n.factorial : ℝ) * Real.exp (-((n * n : Nat) : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_exp hpos
      _ < Real.exp ((n * n : Nat) : ℝ) * Real.exp (-((n * n : Nat) : ℝ)) :=
          mul_lt_mul_of_pos_right hfact_lt_exp (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hzero : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π)).card = 0 := by
    have hlt_real : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π)).card : ℝ) < 1 :=
      lt_of_le_of_lt hLcard hlt1
    have hlt_nat : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π)).card < 1 := by
      exact_mod_cast hlt_real
    omega
  intro π
  by_contra hno
  push Not at hno
  have hmem : π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ σ ∈ L, ∀ τ ∈ S, σ * τ ≠ π) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ π, hno⟩
  have hpos_card := Finset.card_pos.mpr ⟨π, hmem⟩
  omega

lemma inBits_spec {n : Nat} (E : Fin n → Fin n → Bool) :
    let xs := ((List.finRange n).flatMap (fun i => List.ofFn (E i))) ++ [false, true]
    xs.length = n * n + 2 ∧
    (∀ i j : Fin n, xs.getD (i.val * n + j.val) false = E i j) ∧
    xs.getD (n * n) false = false ∧
    xs.getD (n * n + 1) false = true := by
  intro xs
  let pref := (List.finRange n).flatMap (fun i => List.ofFn (E i))
  have hpref_len : pref.length = n * n := by
    simp [pref, List.length_flatMap]
  have hxs_len : xs.length = n * n + 2 := by
    simp [xs, List.length_flatMap]
  have hpref_get : ∀ i j : Fin n, pref.getD (i.val * n + j.val) false = E i j := by
    intro i j
    have hgen : ∀ (l : List (Fin n)) (idx : Nat) (hidx : idx < l.length) (j : Fin n),
        (l.flatMap (fun r => List.ofFn (E r))).getD (idx * n + j.val) false = E l[idx] j := by
      intro l
      induction l with
      | nil => intro idx hidx; cases hidx
      | cons r l ih =>
        intro idx hidx j
        cases idx with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
          have hj : j.val < (List.ofFn (E r)).length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_ofFn]
          simp
        | succ idx =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hlen_r : (List.ofFn (E r)).length = n := by simp
          have hge : (List.ofFn (E r)).length ≤ (idx + 1) * n + j.val := by rw [hlen_r]; nlinarith
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen_r]
          have hsub : (idx + 1) * n + j.val - n = idx * n + j.val := by
            have h1 : (idx + 1) * n + j.val = (idx * n + j.val) + n := by ring
            rw [h1, Nat.add_sub_cancel]
          rw [hsub, ← List.getD_eq_getElem?_getD]
          exact ih idx (by simp at hidx; omega) j
    have h1 := hgen (List.finRange n) i.val (by simp) j
    simpa [pref] using h1
  refine ⟨hxs_len, fun i j => ?_, ?_, ?_⟩
  · have hlt : i.val * n + j.val < pref.length := by
      rw [hpref_len]
      have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      have h2 : (i.val + 1) * n = i.val * n + n := by ring
      have h3 := j.isLt; omega
    dsimp [xs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact hpref_get i j
  · dsimp [xs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpref_len]), hpref_len, Nat.sub_self]
    rfl
  · dsimp [xs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpref_len]; omega), hpref_len]
    have hsub : n * n + 1 - n * n = 1 := by omega
    rw [hsub]; rfl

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

lemma main_helper (h m n : Nat) (src dst : Fin m → Fin (h + 1)) (port : Fin n → Fin n → Fin (h + 1))
    (hconn : ∀ v : Fin (h + 1), Relation.ReflTransGen (Adj src dst) 0 v)
    (g : Fin (h + 1) → Fin 3) (hg : Proper src dst g) (A : Fin (h + 1) → Fin 3 → Bool)
    (hsound : ∀ f, Good src dst g A f → ∃ π : Equiv.Perm (Fin n), ∀ i, f (port i (π i)) = 1)
    (hK : 0 < (@Finset.filter (Equiv.Perm (Fin n)) (fun π =>
      ∃ f, Good src dst g A f ∧ ∀ i j, f (port i j) = 1 → π i = j)
      (fun _ => Classical.propDecidable _) Finset.univ).card) :
    let K := (@Finset.filter (Equiv.Perm (Fin n)) (fun π =>
      ∃ f, Good src dst g A f ∧ ∀ i j, f (port i j) = 1 → π i = j)
      (fun _ => Classical.propDecidable _) Finset.univ).card
    let inputs := n * n + 2
    ∃ C : Circuit,
      Monotone2 C ∧ ReadsBack inputs C ∧
      K * C.size ≤ 42 * (n * n + 1) ^ 6 * n.factorial ∧ C.output < inputs + C.size ∧
      ∀ E : Fin n → Fin n → Bool,
        let ws := C.wires (((List.finRange n).flatMap (fun i => List.ofFn (E i))) ++ [false, true])
        ws.getD C.output false = true ↔ ∃ π : Equiv.Perm (Fin n), ∀ i, E i (π i) = true := by
  classical
  intro K inputs
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⟨[], 1⟩, fun _ h => (List.not_mem_nil h).elim, fun _ h => (Nat.not_lt_zero _ h).elim, by simp [Circuit.size], by simp [inputs, Circuit.size], fun E => ?_⟩
    simp only [Circuit.wires, List.foldl_nil, List.finRange_zero, List.flatMap_nil, List.nil_append]
    exact ⟨fun _ => ⟨1, fun i => i.elim0⟩, fun _ => rfl⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let S : Finset (Equiv.Perm (Fin n)) := @Finset.filter (Equiv.Perm (Fin n)) (fun π =>
      ∃ f, Good src dst g A f ∧ ∀ i j, f (port i j) = 1 → π i = j)
      (fun _ => Classical.propDecidable _) Finset.univ
    have hS_card : S.card = K := rfl
    have hne_good : ∃ f, Good src dst g A f := by
      obtain ⟨π, hπ⟩ := Finset.card_pos.mp hK
      have hmem := (@Finset.mem_filter (Equiv.Perm (Fin n)) _ (fun _ => Classical.propDecidable _) Finset.univ π).mp hπ
      obtain ⟨f, hf, _⟩ := hmem.2
      exact ⟨f, hf⟩
    have hne_pot : ∃ y : Fin (h + 1) → Int, ValidPotZ src dst g A y := by
      obtain ⟨f, hf⟩ := hne_good
      obtain ⟨y, hy, _⟩ := good_to_validPotZ hconn hg hf
      exact ⟨y, hy⟩
    obtain ⟨L, hLlen, hLcov⟩ := exists_perm_cover hn S hK
    have hbuildL : ∀ (perms : List (Equiv.Perm (Fin n))) (base : Nat), inputs ≤ base →
        ∃ (gs : List Gate) (outs : List Nat),
          gs.length ≤ perms.length * (42 * (n * n + 1) ^ 5 - 1) ∧
          outs.length = perms.length ∧
          WfGates base gs ∧
          (∀ w ∈ outs, w < base + gs.length) ∧
          ∀ E : Fin n → Fin n → Bool, ∀ x : List Bool,
            x.length = base →
            (∀ i j : Fin n, x.getD (i.val * n + j.val) false = E i j) →
            x.getD (n * n) false = false → x.getD (n * n + 1) false = true →
            let wfin := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
            outs.any (fun w => wfin.getD w false) = true ↔
              ∃ σ ∈ perms, ∃ f : Fin (h + 1) → Fin 3, Good src dst g A f ∧
                ∀ i j : Fin n, f (port i j) = 1 → E i (σ j) = true := by
      intro perms
      induction perms with
      | nil =>
        intro base _
        refine ⟨[], [], by simp, rfl, wfGates_nil base, fun _ h => (List.not_mem_nil h).elim, fun _ _ _ _ _ _ => by simp⟩
      | cons σ rest ih =>
        intro base hbase
        obtain ⟨g1, w1, hl1, ho1, hwf1, hev1⟩ := build_one_perm hn src dst hconn g hg A port hne_pot σ base hbase
        obtain ⟨g2, outs2, hl2, hol2, hwf2, ho2, hev2⟩ := ih (base + g1.length) (le_trans hbase (Nat.le_add_right _ _))
        refine ⟨g1 ++ g2, w1 :: outs2, ?_, by simp [hol2], wfGates_append hwf1 hwf2, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]
          calc g1.length + g2.length ≤ (42 * (n * n + 1) ^ 5 - 1) + rest.length * (42 * (n * n + 1) ^ 5 - 1) := Nat.add_le_add hl1 hl2
            _ = (rest.length + 1) * (42 * (n * n + 1) ^ 5 - 1) := by ring
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw2
          · simp only [List.length_append]; omega
          · have := ho2 w hw2; simp only [List.length_append]; omega
        · intro E x hx hE hxF hxT
          let x1 := g1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
          have hx1_len : x1.length = base + g1.length := by dsimp only [x1]; rw [evalGates_length, hx]
          have hx1_pref : ∀ u < base, x1.getD u false = x.getD u false :=
            fun u hu => evalGates_prefix g1 x u (hx ▸ hu)
          have hE1 : ∀ i j : Fin n, x1.getD (i.val * n + j.val) false = E i j := fun i j => by
            have hlt : i.val * n + j.val < base := by
              have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
              have h2 : (i.val + 1) * n = i.val * n + n := by ring
              have h3 := j.isLt; dsimp only [inputs] at hbase; omega
            rw [hx1_pref _ hlt, hE]
          have hF1 : x1.getD (n * n) false = false := by rw [hx1_pref (n * n) (by dsimp [inputs] at hbase; omega), hxF]
          have hT1 : x1.getD (n * n + 1) false = true := by rw [hx1_pref (n * n + 1) (by dsimp [inputs] at hbase; omega), hxT]
          simp only [evalGates_append, List.any_cons, Bool.or_eq_true, List.mem_cons]
          rw [evalGates_prefix g2 x1 w1 (hx1_len ▸ ho1)]
          have he1 := hev1 E x hx hE hxF hxT; dsimp only at he1
          have he2 := hev2 E x1 hx1_len hE1 hF1 hT1; dsimp only at he2
          rw [he1, he2]
          constructor
          · rintro (h1 | ⟨σ', hσ', hf⟩)
            · exact ⟨σ, Or.inl rfl, h1⟩
            · exact ⟨σ', Or.inr hσ', hf⟩
          · rintro ⟨σ', rfl | hσ', hf⟩
            · exact Or.inl hf
            · exact Or.inr ⟨σ', hσ', hf⟩
    obtain ⟨gs1, outs, hlen1, hol1, hwf1, ho1, hev1⟩ := hbuildL L inputs (le_refl _)
    let rOr := orList (inputs + gs1.length) (n * n) outs
    have hrOr := orList_spec (inputs + gs1.length) (n * n) outs (by dsimp [inputs]; omega) ho1
    let C : Circuit := ⟨gs1 ++ rOr.1, rOr.2⟩
    have hwfC : WfGates inputs C.gates := wfGates_append hwf1 hrOr.2.2.1
    have hMR := wfGates_to_monotone_readsback C hwfC
    have hM_mul : K * L.length ≤ (n * n + 1) * n.factorial := by
      rw [hLlen, hS_card]
      have hdiv := Nat.div_mul_le_self (n.factorial * (n * n)) K
      have hKle : K ≤ n.factorial := by
        have := Finset.card_le_univ S; simpa [Fintype.card_perm] using this
      calc K * (n.factorial * (n * n) / K + 1)
          = (n.factorial * (n * n) / K) * K + K := by ring
        _ ≤ n.factorial * (n * n) + n.factorial := Nat.add_le_add hdiv hKle
        _ = (n * n + 1) * n.factorial := by ring
    have hCsize : C.size ≤ L.length * (42 * (n * n + 1) ^ 5) := by
      dsimp [C, Circuit.size]
      rw [List.length_append]
      have h2 : rOr.1.length ≤ L.length := by rw [← hol1]; exact hrOr.1
      have hpos5 : 1 ≤ 42 * (n * n + 1) ^ 5 := by
        have : 1 ≤ (n * n + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
        omega
      calc gs1.length + rOr.1.length
          ≤ L.length * (42 * (n * n + 1) ^ 5 - 1) + L.length := Nat.add_le_add hlen1 h2
        _ = L.length * ((42 * (n * n + 1) ^ 5 - 1) + 1) := by ring
        _ = L.length * (42 * (n * n + 1) ^ 5) := by rw [Nat.sub_add_cancel hpos5]
    refine ⟨C, hMR.1, hMR.2, ?_, ?_, fun E => ?_⟩
    · calc K * C.size ≤ K * (L.length * (42 * (n * n + 1) ^ 5)) := Nat.mul_le_mul_left K hCsize
        _ = (K * L.length) * (42 * (n * n + 1) ^ 5) := by ring
        _ ≤ ((n * n + 1) * n.factorial) * (42 * (n * n + 1) ^ 5) := Nat.mul_le_mul_right _ hM_mul
        _ = 42 * (n * n + 1) ^ 6 * n.factorial := by ring
    · dsimp [C, Circuit.size]; rw [List.length_append]; have h : rOr.2 < inputs + gs1.length + rOr.1.length := hrOr.2.1; omega
    · have hxs := inBits_spec E
      let xs := ((List.finRange n).flatMap (fun i => List.ofFn (E i))) ++ [false, true]
      let x1 := gs1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs
      have hx1_len : x1.length = inputs + gs1.length := by dsimp only [x1, inputs]; rw [evalGates_length, hxs.1]
      have hx1_F : x1.getD (n * n) false = false := by
        rw [evalGates_prefix gs1 xs (n * n) (by rw [hxs.1]; omega), hxs.2.2.1]
      dsimp only [C, Circuit.wires]
      rw [evalGates_append]
      rw [hrOr.2.2.2 x1 hx1_len hx1_F]
      have he1 := hev1 E xs hxs.1 hxs.2.1 hxs.2.2.1 hxs.2.2.2; dsimp only at he1
      rw [he1]
      constructor
      · rintro ⟨σ, _, f, hfG, hfE⟩
        obtain ⟨τ, hτ⟩ := hsound f hfG
        exact ⟨σ * τ, fun i => hfE i (τ i) (hτ i)⟩
      · rintro ⟨π, hπ⟩
        obtain ⟨σ, hσL, τ, hτS, hmul⟩ := hLcov π
        have hmem := (@Finset.mem_filter (Equiv.Perm (Fin n)) _ (fun _ => Classical.propDecidable _) Finset.univ τ).mp hτS
        obtain ⟨f, hfG, hfτ⟩ := hmem.2
        refine ⟨σ, hσL, f, hfG, fun i j hij => ?_⟩
        have hj : τ i = j := hfτ i j hij
        rw [← hj]
        have hpeq : (σ * τ) i = σ (τ i) := rfl
        rw [← hpeq, hmul]
        exact hπ i

lemma ite_eq_dec {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  by_cases h : P <;> simp [h]

lemma filter_card_eq_of_iff {α : Type*} {f1 f2 : Fintype α} {p1 p2 : α → Prop}
    {d1 : DecidablePred p1} {d2 : DecidablePred p2} (hp : ∀ x, p1 x ↔ p2 x) :
    (@Finset.filter α p1 d1 (@Finset.univ α f1)).card =
    (@Finset.filter α p2 d2 (@Finset.univ α f2)).card := by
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hp x

lemma card_pos_of_iff {α : Type*} {f1 f2 : Fintype α} {p1 p2 : α → Prop}
    {d1 : DecidablePred p1} {d2 : DecidablePred p2}
    (hp : ∀ x, p1 x ↔ p2 x)
    (h : 0 < (@Finset.filter α p1 d1 (@Finset.univ α f1)).card) :
    0 < (@Finset.filter α p2 d2 (@Finset.univ α f2)).card := by
  rwa [← filter_card_eq_of_iff (f1 := f1) (f2 := f2) (d1 := d1) (d2 := d2) hp]

lemma card_mul_le_of_iff {α : Type*} {f1 f2 : Fintype α} {p1 p2 : α → Prop}
    {d1 : DecidablePred p1} {d2 : DecidablePred p2} {a b : Nat}
    (hp : ∀ x, p1 x ↔ p2 x)
    (h : (@Finset.filter α p2 d2 (@Finset.univ α f2)).card * a ≤ b) :
    (@Finset.filter α p1 d1 (@Finset.univ α f1)).card * a ≤ b := by
  rwa [filter_card_eq_of_iff (f1 := f1) (f2 := f2) (d1 := d1) (d2 := d2) hp]

end PEqualNP.Outside.L_lib_1809

theorem PEqualNP.Outside.L_lib_1809 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h m n : Nat) (src dst : Fin m → Fin (h+1)) (port : Fin n → Fin n → Fin (h+1)),
  let V := Fin (h+1)
  let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let circ := fun (d : Fin m → Int) => ∀ v : V,
    (∑ e : Fin m, if src e = v then d e else 0) =
    (∑ e : Fin m, if dst e = v then d e else 0)
  let step := fun (f : V → Fin 3) (e : Fin m) =>
    if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
  let proper := fun (f : V → Fin 3) => ∀ e, f (src e) ≠ f (dst e)
  (∀ v : V, Relation.ReflTransGen adj 0 v) →
  ∀ (g : V → Fin 3), proper g → ∀ (A : V → Fin 3 → Bool),
  let good := fun f : V → Fin 3 => proper f ∧ (∀ v, A v (f v) = true) ∧
    ∀ d, circ d → (∑ e : Fin m, d e * step f e) = ∑ e : Fin m, d e * step g e
  (∀ f, good f → ∃ π : Equiv.Perm (Fin n), ∀ i, f (port i (π i)) = 1) →
  let K := (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    ∃ f, good f ∧ ∀ i j, f (port i j) = 1 → π i = j)).card
  0 < K →
  let inputs := n*n+2
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    K*C.size ≤ 42*(n*n+1)^6*Nat.factorial n ∧ C.output < inputs+C.size ∧
    ∀ E : Fin n → Fin n → Bool,
      let ws := C.wires (((List.finRange n).flatMap (fun i => List.ofFn (E i))) ++ [false,true])
      ws.getD C.output false = true ↔ ∃ π : Equiv.Perm (Fin n), ∀ i, E i (π i) = true) := by
  intro h m n src dst port
  dsimp only
  intro hconn g hg A hsound hK
  have hgood_iff : ∀ f : Fin (h + 1) → Fin 3,
      ((∀ e, f (src e) ≠ f (dst e)) ∧ (∀ v, A v (f v) = true) ∧
        ∀ d : Fin m → Int,
          (∀ v : Fin (h + 1),
            (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
            ∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0) →
          (∑ e : Fin m, d e * @ite Int (((f (src e)).val + 1) % 3 = (f (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) =
          ∑ e : Fin m, d e * @ite Int (((g (src e)).val + 1) % 3 = (g (dst e)).val)
            (Classical.propDecidable _) 1 (-1)) ↔
      PEqualNP.Outside.L_lib_1809.Good src dst g A f := by
    intro f
    unfold PEqualNP.Outside.L_lib_1809.Good PEqualNP.Outside.L_lib_1809.Proper
      PEqualNP.Outside.L_lib_1809.Circ PEqualNP.Outside.L_lib_1809.Step
    constructor
    · rintro ⟨hf1, hf2, hf3⟩
      refine ⟨hf1, hf2, fun d hd => ?_⟩
      have hd' : ∀ v, (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (d e) 0) =
          ∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (d e) 0 := by
        intro v; have hdv := hd v
        simpa only [PEqualNP.Outside.L_lib_1809.ite_eq_dec (Classical.propDecidable _) _] using hdv
      have hw := hf3 d hd'
      simpa only [PEqualNP.Outside.L_lib_1809.ite_eq_dec (Classical.propDecidable _) _] using hw
    · rintro ⟨hf1, hf2, hf3⟩
      refine ⟨hf1, hf2, fun d hd => ?_⟩
      have hd' : ∀ v, (∑ e : Fin m, if src e = v then d e else 0) =
          ∑ e : Fin m, if dst e = v then d e else 0 := by
        intro v; have hdv := hd v
        simpa only [PEqualNP.Outside.L_lib_1809.ite_eq_dec (Classical.propDecidable _) _] using hdv
      have hw := hf3 d hd'
      simpa only [PEqualNP.Outside.L_lib_1809.ite_eq_dec (Classical.propDecidable _) _] using hw
  have hsound' : ∀ f, PEqualNP.Outside.L_lib_1809.Good src dst g A f →
      ∃ π : Equiv.Perm (Fin n), ∀ i, f (port i (π i)) = 1 :=
    fun f hf => hsound f ((hgood_iff f).mpr hf)
  have hK' : 0 < (@Finset.filter (Equiv.Perm (Fin n))
      (fun π => ∃ f, PEqualNP.Outside.L_lib_1809.Good src dst g A f ∧ ∀ i j, f (port i j) = 1 → π i = j)
      (fun _ => Classical.propDecidable _) Finset.univ).card :=
    PEqualNP.Outside.L_lib_1809.card_pos_of_iff
      (fun π => ⟨fun ⟨f, hf, h1⟩ => ⟨f, (hgood_iff f).mp hf, h1⟩, fun ⟨f, hf, h1⟩ => ⟨f, (hgood_iff f).mpr hf, h1⟩⟩)
      hK
  obtain ⟨C, hM, hR, hsz, hout, hev⟩ :=
    PEqualNP.Outside.L_lib_1809.main_helper h m n src dst port hconn g hg A hsound' hK'
  refine ⟨C, hM, hR, ?_, hout, hev⟩
  exact PEqualNP.Outside.L_lib_1809.card_mul_le_of_iff
    (fun π => ⟨fun ⟨f, hf, h1⟩ => ⟨f, (hgood_iff f).mp hf, h1⟩, fun ⟨f, hf, h1⟩ => ⟨f, (hgood_iff f).mpr hf, h1⟩⟩)
    hsz
