import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_640

namespace RoundTwo.PostedCheckpoint640

def claim (m : Nat) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable

    let N := m+1
    let V := Fin (m+1)
    let offset := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
      ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
    let Q := Fin (2*N+1) × Fin (2*N+1) × Fin (3*N*N+1)
    let J := fun (h : V → Fin (2*N+1)) (v : V) => ((h v).val : ℤ) - (N : ℤ)
    let table := fun (c : SimpleGraph V × (V → Fin (2*N+1))) (q : Q) =>
      decide (∃ u : List (V × Bool), u.length ≤ q.2.2.val ∧
        (∀ j ≤ u.length, ∀ v z, c.1.Adj v z →
          (J c.2 v + 2 * offset u j v) % 3 ≠ (J c.2 z + 2 * offset u j z) % 3) ∧
        (∃ j ≤ u.length, (q.1.val : ℤ) - (N : ℤ) ≤ offset u j 0) ∧
        offset u u.length 0 ≤ -((q.2.1.val : ℤ) - (N : ℤ)))
    let hosts := (Finset.univ : Finset (SimpleGraph V × (V → Fin (2*N+1)))).filter (fun c =>
      c.1.Connected ∧ J c.2 0 = 0 ∧
      (∀ v z, c.1.Adj v z → |J c.2 v - J c.2 z| = 1))
    2 * (hosts.image table).card + (2*m).choose m =
      (2*N).choose N + (if m = 0 then 1 else 0)

end RoundTwo.PostedCheckpoint640

namespace RoundTwo.Checkpoint640
open Finset

def contribution (A B a b : ℤ) : ℤ :=
  max 0 (a-A) + max 0 (max 0 (a-A) + b-B)

def diagonal (C : ℤ → ℤ → ℤ) (a b : ℤ) : ℤ :=
  (C (a+1) b - C (a+1) (b-1)) - (C a b - C a (b-1))

def cell (C : ℤ → ℤ → ℤ) (a b : ℤ) : ℤ :=
  diagonal C a b - diagonal C (a-1) (b+1)

lemma delta_b (A B a b : ℤ) :
    contribution A B a b - contribution A B a (b-1) =
      (if B < max 0 (a-A)+b then 1 else 0) := by
  unfold contribution
  split_ifs <;> omega

theorem cumulative_diagonal (A B a b : ℤ) :
    diagonal (contribution A B) a b = (if A ≤ a ∧ A+B = a+b then 1 else 0) := by
  unfold diagonal
  rw [delta_b,delta_b]
  split_ifs <;> omega

theorem recover_single (A B a b : ℤ) :
    cell (contribution A B) a b = (if A = a ∧ B = b then 1 else 0) := by
  unfold cell
  rw [cumulative_diagonal,cumulative_diagonal]
  split_ifs <;> omega

def cost {V : Type} [Fintype V] (A B : V → ℤ) (a b : ℤ) : ℤ :=
  ∑ v, contribution (A v) (B v) a b

theorem recover_count {V : Type} [Fintype V] (A B : V → ℤ) (a b : ℤ) :
    cell (cost A B) a b = ∑ v, (if A v = a ∧ B v = b then (1 : ℤ) else 0) := by
  simp only [cell,diagonal,cost,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  exact recover_single _ _ _ _

theorem nonnegative (A B a b : ℤ) : 0 ≤ contribution A B a b := by
  unfold contribution; omega

theorem bounded_term (A B a b N : ℤ) (ha : a ≤ N) (hb : b ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) : contribution A B a b ≤ 3*N := by
  unfold contribution; omega

theorem thresholds_determine (M u v : Nat) (hu : u ≤ M) (hv : v ≤ M)
    (table : ∀ k : Fin (M+1), (u ≤ k.val) ↔ (v ≤ k.val)) : u = v := by
  apply Nat.le_antisymm
  · exact (table ⟨v,by omega⟩).mpr (Nat.le_refl _)
  · exact (table ⟨u,by omega⟩).mp (Nat.le_refl _)

end RoundTwo.Checkpoint640

namespace RoundTwo.Checkpoint640
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def displacement (w : List (V × Bool)) (i : V) : ℤ :=
  (w.map (fun e => if e.1 = i then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma append_displacement (u w : List (V × Bool)) (i : V) :
    displacement (u++w) i = displacement u i + displacement w i := by
  simp [displacement]

theorem total_displacement (w : List (V × Bool)) :
    ∑ i, |displacement w i| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp [displacement]
  | cons e w ih =>
    have one (i : V) : |displacement (e::w) i| ≤ |displacement w i| + (if i=e.1 then 1 else 0) := by
      by_cases hi : i=e.1
      · subst i
        change |(if e.1=e.1 then (if e.2 then (1 : ℤ) else -1) else 0) + displacement w e.1| ≤ _
        have h := abs_add_le (if e.2 then (1 : ℤ) else -1) (displacement w e.1)
        cases hb : e.2 <;> simp [hb,add_comm] at h ⊢ <;> omega
      · simp [displacement,hi,Ne.symm hi]
    calc
      ∑ i, |displacement (e::w) i| ≤ ∑ i, (|displacement w i| + (if i=e.1 then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => one i)
      _ = (∑ i, |displacement w i|) + 1 := by simp [Finset.sum_add_distrib]
      _ ≤ _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega

lemma contribution_le_variation (A B a b p q : ℤ) (floor : a-A ≤ p) (ceiling : q ≤ B-b) :
    contribution A B a b ≤ |p| + |q-p| := by
  have p₁ := le_abs_self p
  have p₂ := neg_le_abs p
  have p₃ := abs_nonneg p
  have q₁ := neg_le_abs (q-p)
  have q₂ := abs_nonneg (q-p)
  unfold contribution
  omega

theorem checkpoint_lower (A B : V → ℤ) (a b : ℤ) (w : List (V × Bool)) (k : Nat)
    (floor : ∀ i, a-A i ≤ displacement (w.take k) i)
    (ceiling : ∀ i, displacement w i ≤ B i-b) : cost A B a b ≤ (w.length : ℤ) := by
  have decomp (i : V) : displacement w i - displacement (w.take k) i = displacement (w.drop k) i := by
    have eq := append_displacement (w.take k) (w.drop k) i
    rw [List.take_append_drop] at eq
    omega
  calc
    cost A B a b ≤ ∑ i, (|displacement (w.take k) i| + |displacement (w.drop k) i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [← decomp] using contribution_le_variation _ _ _ _ _ _ (floor i) (ceiling i)
    _ = (∑ i, |displacement (w.take k) i|) + ∑ i, |displacement (w.drop k) i| :=
      Finset.sum_add_distrib
    _ ≤ ((w.take k).length : ℤ) + ((w.drop k).length : ℤ) := add_le_add (total_displacement _) (total_displacement _)
    _ = _ := by
      have h := congrArg List.length (List.take_append_drop k w)
      rw [List.length_append] at h
      exact_mod_cast h

end RoundTwo.Checkpoint640

namespace RoundTwo.Raise640
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def height (H x : V → ℤ) (i : V) := H i + 2*x i
def tight (G : SimpleGraph V) (H x : V → ℤ) :=
  ∀ i j, G.Adj i j → |height H x i - height H x j| = 1
def bump (x : V → ℤ) (v i : V) := x i + if i = v then 1 else 0
def remaining (x y : V → ℤ) := ∑ i, (y i-x i).toNat
def route (G : SimpleGraph V) (H : V → ℤ) (x y : V → ℤ) : List V → Prop
  | [] => x = y ∧ tight G H x
  | v::w => tight G H x ∧ route G H (bump x v) y w

lemma legal_mod {G : SimpleGraph V} {H x : V → ℤ} (valid : tight G H x) :
    ∀ i j, G.Adj i j → height H x i % 3 ≠ height H x j % 3 := by
  intro i j adj
  have h := valid i j adj
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h with h | h <;> omega

lemma amount (x y : V → ℤ) (v : V) (less : x v < y v) :
    remaining (bump x v) y + 1 = remaining x y := by
  have counts (i : V) : (y i-bump x v i).toNat + (if i=v then 1 else 0) = (y i-x i).toNat := by
    by_cases eq : i = v
    · subst i; simp [bump]; omega
    · simp [bump,eq]
  calc
    remaining (bump x v) y + 1 =
        ∑ i, ((y i-bump x v i).toNat + (if i=v then 1 else 0)) := by
          simp [remaining,Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => counts i)

theorem choose_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) (ne : x ≠ y) :
    ∃ v, x v < y v ∧ (∀ i, bump x v i ≤ y i) ∧ tight G H (bump x v) := by
  classical
  let S : Set V := {i | x i < y i}
  have nonempty : S.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have hi := le i
    have hn : ¬ x i < y i := fun h => no ⟨i,h⟩
    omega
  obtain ⟨v,hv,small⟩ := Set.exists_min_image S (height H x) (Set.toFinite _) nonempty
  change x v < y v at hv
  have low (j : V) (edge : G.Adj v j) : height H x j = height H x v + 1 := by
    have e := a v j edge
    have f := b v j edge
    have ex := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp e
    have fy := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp f
    have dv : height H x v + 2 ≤ height H y v := by unfold height; omega
    have dj := le j
    by_contra h
    have smaller : height H x j < height H x v := by omega
    have deficient : x j < y j := by unfold height at *; omega
    have hm := small j deficient
    omega
  refine ⟨v,hv,?_,?_⟩
  · intro j
    by_cases eq : j=v
    · subst j; simp [bump]; omega
    · simpa [bump,eq] using le j
  · intro i j edge
    have diff : i ≠ j := G.ne_of_adj edge
    by_cases ei : i=v
    · subst i
      have eq := low j edge
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      left
      simp [height,bump,Ne.symm diff] at eq ⊢
      omega
    by_cases ej : j=v
    · subst j
      have eq := low i edge.symm
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      right
      simp [height,bump,ei] at eq ⊢
      omega
    simpa [height,bump,ei,ej] using a i j edge

theorem shortest_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) : ∃ w, w.length = remaining x y ∧ route G H x y w := by
  classical
  generalize eq : remaining x y = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases same : x=y
    · subst x
      exact ⟨[],by simpa [remaining] using eq, rfl,a⟩
    obtain ⟨v,less,le',valid⟩ := choose_raise G H x y a b le same
    have count := amount x y v less
    have smaller : remaining (bump x v) y < n := by omega
    obtain ⟨w,len,rest⟩ := ih _ smaller _ valid le' rfl
    exact ⟨v::w,by simp only [List.length_cons]; omega,a,rest⟩

end RoundTwo.Raise640

namespace RoundTwo.Physical640
open RoundTwo.Checkpoint640 RoundTwo.Raise640
variable {V : Type} [Fintype V] [DecidableEq V]

def sample (H : V → ℤ) (w : List (V × Bool)) (j : Nat) :=
  height H (displacement (w.take j))

def legal (G : SimpleGraph V) (H : V → ℤ) (w : List (V × Bool)) :=
  ∀ j ≤ w.length, ∀ v z, G.Adj v z → sample H w j v % 3 ≠ sample H w j z % 3

lemma next (H : V → ℤ) (w : List (V × Bool)) (j : Nat) (hj : j < w.length) (i : V) :
    sample H w (j+1) i = sample H w j i +
      (if w[j].1=i then (if w[j].2 then (2 : ℤ) else -2) else 0) := by
  unfold sample height displacement
  rw [List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append]
  by_cases he : w[j].1=i <;> cases h : w[j].2 <;> simp [he,h] <;> omega

lemma prefix_tight (G : SimpleGraph V) (H : V → ℤ) (w : List (V × Bool))
    (initial : ∀ v z, G.Adj v z → |H v-H z|=1) (ok : legal G H w) (j : Nat) (hj : j ≤ w.length) :
    tight G H (displacement (w.take j)) := by
  induction j with
  | zero => simpa [tight,height,displacement] using initial
  | succ j ih =>
    intro v z edge
    have prev := ih (by omega) v z edge
    change |sample H w j v - sample H w j z|=1 at prev
    have d := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp prev
    have diff := ok (j+1) hj v z edge
    have hlt : j < w.length := by omega
    change |sample H w (j+1) v - sample H w (j+1) z|=1
    rw [next H w j hlt v,next H w j hlt z] at diff ⊢
    have ne : v ≠ z := G.ne_of_adj edge
    apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
    by_cases ev : w[j].1=v <;> by_cases ez : w[j].1=z <;> cases sign : w[j].2 <;>
      simp [ev,ez,sign] at diff ⊢ <;> omega

lemma along {G : SimpleGraph V} {H x : V → ℤ} (valid : tight G H x) {u v : V} (p : G.Walk u v) :
    height H x u - height H x v ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have h := (abs_le.mp (le_of_eq (valid _ _ e))).2
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

lemma metric_span {G : SimpleGraph V} {H x : V → ℤ} (valid : tight G H x) (conn : G.Connected) (u v : V) :
    height H x u - height H x v ≤ (G.dist u v : ℤ) := by
  obtain ⟨p,eq⟩ := conn.exists_walk_length_eq_dist u v
  rw [← eq]
  exact along valid p

theorem physical_lower (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ)
    (conn : G.Connected) (root : H r = 0) (initial : ∀ v z, G.Adj v z → |H v-H z|=1)
    (w : List (V × Bool)) (ok : legal G H w) (k : Nat) (hk : k ≤ w.length)
    (hit : a ≤ displacement (w.take k) r) (finish : displacement w r ≤ -b) :
    cost (fun i => ((G.dist r i : ℤ)+H i)/2) (fun i => ((G.dist r i : ℤ)-H i)/2) a b ≤
      (w.length : ℤ) := by
  apply checkpoint_lower _ _ _ _ w k
  · intro i
    have h := metric_span (prefix_tight G H w initial ok k hk) conn r i
    simp only [height,root,zero_add] at h
    omega
  · intro i
    have h := metric_span (prefix_tight G H w initial ok w.length (Nat.le_refl _)) conn i r
    rw [show G.dist i r = G.dist r i from G.dist_comm] at h
    simp only [height,List.take_length,root,zero_add] at h
    omega

end RoundTwo.Physical640

namespace RoundTwo.Trips640
open RoundTwo.Raise640 RoundTwo.Checkpoint640
variable {V : Type} [Fintype V] [DecidableEq V]

def shifted (x : V → ℤ) (w : List (V × Bool)) (i : V) := x i + displacement w i

structure Trip (G : SimpleGraph V) (H x y : V → ℤ) (w : List (V × Bool)) : Prop where
  finish : shifted x w = y
  every : ∀ k, tight G H (shifted x (w.take k))

lemma shift_nil (x : V → ℤ) : shifted x [] = x := by funext i; simp [shifted,displacement]

lemma shift_cons (x : V → ℤ) (v : V) (w : List (V × Bool)) :
    shifted x ((v,true)::w) = shifted (bump x v) w := by
  funext i
  by_cases eq : v=i <;> simp [shifted,displacement,bump,eq,Ne.symm,add_assoc]

theorem from_route (G : SimpleGraph V) (H x y : V → ℤ) (w : List V) (h : route G H x y w) :
    Trip G H x y (w.map (fun v => (v,true))) := by
  induction w generalizing x with
  | nil =>
    exact ⟨(shift_nil _).trans h.1,fun k => by simpa [shift_nil] using h.2⟩
  | cons v w ih =>
    have r := ih (bump x v) h.2
    constructor
    · exact (shift_cons _ _ _).trans r.finish
    · intro k
      cases k with
      | zero => simpa [shift_nil] using h.1
      | succ j =>
        simp only [List.map_cons,List.take_succ_cons,shift_cons]
        exact r.every j

def flip (e : V × Bool) := (e.1,!e.2)

lemma flipped (w : List (V × Bool)) (i : V) : displacement (w.map flip) i = -displacement w i := by
  induction w with
  | nil => simp [displacement]
  | cons e w ih =>
    change (if e.1=i then (if !e.2 then (1 : ℤ) else -1) else 0) + displacement (w.map flip) i =
      -((if e.1=i then (if e.2 then (1 : ℤ) else -1) else 0) + displacement w i)
    rw [ih]
    by_cases h : e.1=i <;> cases v : e.2 <;> simp [h,v] <;> ring

lemma neg_tight (G : SimpleGraph V) (H x : V → ℤ) :
    tight G (fun i => -H i) (fun i => -x i) ↔ tight G H x := by
  have eq (i j : V) : |height (fun i => -H i) (fun i => -x i) i -
        height (fun i => -H i) (fun i => -x i) j| = |height H x i-height H x j| := by
    rw [show height (fun i => -H i) (fun i => -x i) i - height (fun i => -H i) (fun i => -x i) j =
      -(height H x i-height H x j) by unfold height; ring,abs_neg]
  simp only [tight,eq]

theorem flip_trip {G : SimpleGraph V} {H x y : V → ℤ} {w : List (V × Bool)}
    (h : Trip G (fun i => -H i) (fun i => -x i) (fun i => -y i) w) :
    Trip G H x y (w.map flip) := by
  constructor
  · funext i
    have eq := congrFun h.finish i
    change -x i + displacement w i = -y i at eq
    simp only [shifted,flipped]; omega
  · intro k
    apply (neg_tight _ _ _).mp
    have eq : (fun i => -shifted x ((List.map flip w).take k) i) =
        shifted (fun i => -x i) (w.take k) := by
      funext i
      simp only [shifted,← List.map_take,flipped]
      ring
    rw [eq]; exact h.every k

lemma shift_join (x : V → ℤ) (u w : List (V × Bool)) :
    shifted x (u++w) = shifted (shifted x u) w := by
  funext i; simp [shifted,append_displacement,add_assoc]

theorem concatenate {G : SimpleGraph V} {H x y z : V → ℤ} {u w : List (V × Bool)}
    (a : Trip G H x y u) (b : Trip G H y z w) : Trip G H x z (u++w) := by
  constructor
  · rw [shift_join,a.finish,b.finish]
  · intro k
    by_cases early : k ≤ u.length
    · rw [List.take_append_of_le_length early]; exact a.every k
    · rw [List.take_append,List.take_of_length_le (by omega : u.length ≤ k),shift_join,a.finish]
      exact b.every _

end RoundTwo.Trips640

namespace RoundTwo.Envelopes640
open RoundTwo.Checkpoint640 RoundTwo.Raise640 Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def up (h d a : ℤ) := max 0 (a-(d+h)/2)
def down (h d a b : ℤ) := min (up h d a) ((d-h)/2-b)

lemma scalar_up (h k d e a : ℤ) (raw : |h-k|=1) (one : d ≤ e+1) (two : e ≤ d+1) :
    |(h+2*up h d a)-(k+2*up k e a)|=1 := by
  have hdiff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp raw
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
  unfold up
  omega

lemma scalar_down (h k d e a b : ℤ) (raw : |h-k|=1) (one : d ≤ e+1) (two : e ≤ d+1) :
    |(h+2*down h d a b)-(k+2*down k e a b)|=1 := by
  have hdiff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp raw
  have lifted := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (scalar_up h k d e a raw one two)
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
  unfold down
  omega

noncomputable def peak (G : SimpleGraph V) (H : V → ℤ) (r : V) (a : ℤ) (v : V) := up (H v) (G.dist r v) a
noncomputable def last (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ) (v : V) := down (H v) (G.dist r v) a b

lemma distances (G : SimpleGraph V) (conn : G.Connected) (r i j : V) (edge : G.Adj i j) :
    (G.dist r i : ℤ) ≤ (G.dist r j : ℤ)+1 ∧ (G.dist r j : ℤ) ≤ (G.dist r i : ℤ)+1 := by
  have h₁ : G.dist r i ≤ G.dist r j + G.dist j i := conn.dist_triangle
  have h₂ : G.dist r j ≤ G.dist r i + G.dist i j := conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge.symm] at h₁
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge] at h₂
  omega

theorem valid_envelopes (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ)
    (conn : G.Connected) (initial : ∀ i j, G.Adj i j → |H i-H j|=1) :
    tight G H (peak G H r a) ∧ tight G H (last G H r a b) := by
  constructor
  · intro i j edge
    obtain ⟨l,u⟩ := distances G conn r i j edge
    exact scalar_up _ _ _ _ a (initial i j edge) l u
  · intro i j edge
    obtain ⟨l,u⟩ := distances G conn r i j edge
    exact scalar_down _ _ _ _ a b (initial i j edge) l u

lemma root_bounds (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ) (atRoot : H r=0) :
    a ≤ peak G H r a r ∧ last G H r a b r ≤ -b := by
  simp [peak,last,up,down,atRoot]

theorem price (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ) :
    (remaining (fun _ => 0) (peak G H r a) : ℤ) +
      (remaining (fun i => -peak G H r a i) (fun i => -last G H r a b i) : ℤ) =
    cost (fun i => ((G.dist r i : ℤ)+H i)/2) (fun i => ((G.dist r i : ℤ)-H i)/2) a b := by
  simp only [remaining,Nat.cast_sum,cost,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold peak last down up contribution
  omega

end RoundTwo.Envelopes640

namespace RoundTwo.ExactCost640
open RoundTwo.Checkpoint640 RoundTwo.Raise640 RoundTwo.Physical640
open RoundTwo.Trips640 RoundTwo.Envelopes640
variable {V : Type} [Fintype V] [DecidableEq V]

def passes (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ) (B : Nat) :=
  ∃ w : List (V × Bool), w.length ≤ B ∧ legal G H w ∧
    (∃ j ≤ w.length, a ≤ displacement (w.take j) r) ∧ displacement w r ≤ -b

theorem checkpoint_formula (G : SimpleGraph V) (H : V → ℤ) (r : V) (a b : ℤ) (B : Nat)
    (conn : G.Connected) (root : H r=0) (initial : ∀ i j, G.Adj i j → |H i-H j|=1) :
    passes G H r a b B ↔
      cost (fun i => ((G.dist r i : ℤ)+H i)/2) (fun i => ((G.dist r i : ℤ)-H i)/2) a b ≤ (B : ℤ) := by
  constructor
  · rintro ⟨w,lim,ok,⟨k,hk,hit⟩,endAt⟩
    apply (physical_lower G H r a b conn root initial w ok k hk hit endAt).trans
    exact_mod_cast lim
  · intro budget
    let P := peak G H r a
    let F := last G H r a b
    have pos (i : V) : 0 ≤ P i := le_max_left _ _
    have small (i : V) : F i ≤ P i := min_le_left _ _
    obtain ⟨vP,vF⟩ := valid_envelopes G H r a b conn initial
    have zero : tight G H (fun _ => 0) := by simpa [tight,height] using initial
    obtain ⟨u,lu,upwards⟩ := shortest_raise G H (fun _ => 0) P zero vP pos
    obtain ⟨v,lv,downwards⟩ := shortest_raise G (fun i => -H i) (fun i => -P i) (fun i => -F i)
      ((neg_tight G H P).mpr vP) ((neg_tight G H F).mpr vF) (fun i => neg_le_neg (small i))
    let w₁ := u.map (fun i => (i,true))
    let w₂ := (v.map (fun i => (i,true))).map flip
    have trip₁ : Trip G H (fun _ => 0) P w₁ := from_route _ _ _ _ _ upwards
    have trip₂ : Trip G H P F w₂ := flip_trip (from_route _ _ _ _ _ downwards)
    have full := concatenate trip₁ trip₂
    obtain ⟨lo,hi⟩ := root_bounds G H r a b root
    have shift0 (w : List (V × Bool)) : shifted (fun _ : V => 0) w = displacement w := by
      funext i; simp [shifted]
    refine ⟨w₁++w₂,?_,?_,?_,?_⟩
    · have len : ((w₁++w₂).length : ℤ) =
          cost (fun i => ((G.dist r i : ℤ)+H i)/2) (fun i => ((G.dist r i : ℤ)-H i)/2) a b := by
        simp only [w₁,w₂,List.length_append,List.length_map,Nat.cast_add,lu,lv]
        exact price G H r a b
      exact_mod_cast len.le.trans budget
    · intro j _ i z edge
      have h := full.every j
      rw [shift0] at h
      exact legal_mod h i z edge
    · refine ⟨w₁.length,by simp,?_⟩
      rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length,← shift0,trip₁.finish]
      exact lo
    · rw [← shift0,full.finish]
      exact hi

end RoundTwo.ExactCost640

namespace RoundTwo.FiniteProfile640
open RoundTwo.Checkpoint640 RoundTwo.Physical640 RoundTwo.Raise640 Finset

theorem support {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (H : V → ℤ) (r : V)
    (conn : G.Connected) (root : H r=0) (initial : ∀ i j, G.Adj i j → |H i-H j|=1) (v : V) :
    0 ≤ ((G.dist r v : ℤ)+H v)/2 ∧ ((G.dist r v : ℤ)+H v)/2 < Fintype.card V ∧
    0 ≤ ((G.dist r v : ℤ)-H v)/2 ∧ ((G.dist r v : ℤ)-H v)/2 < Fintype.card V := by
  obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist r v
  have bound := (p.isPath_of_length_eq_dist len).support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,len] at bound
  have zero : tight G H (fun _ => 0) := by simpa [tight,height] using initial
  have h := metric_span zero conn r v
  have j := metric_span zero conn v r
  rw [show G.dist v r = G.dist r v from G.dist_comm] at j
  simp [height,root] at h j
  omega

theorem bound_cost {V : Type} [Fintype V] (A B : V → ℤ) (a b : ℤ)
    (A0 : ∀ v, 0 ≤ A v) (B0 : ∀ v, 0 ≤ B v) (ha : a ≤ Fintype.card V) (hb : b ≤ Fintype.card V) :
    0 ≤ cost A B a b ∧ cost A B a b ≤ (3*(Fintype.card V)*(Fintype.card V) : Nat) := by
  constructor
  · exact Finset.sum_nonneg (fun v _ => nonnegative _ _ _ _)
  · calc
      cost A B a b ≤ ∑ _v : V, (3*(Fintype.card V) : ℤ) :=
        Finset.sum_le_sum (fun v _ => bounded_term _ _ _ _ _ ha hb (A0 v) (B0 v) (by positivity))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

theorem bounded_thresholds (M : Nat) (u v : ℤ) (hu : 0 ≤ u ∧ u ≤ M) (hv : 0 ≤ v ∧ v ≤ M)
    (eq : ∀ k : Fin (M+1), (u ≤ k.val) ↔ (v ≤ k.val)) : u=v := by
  have x := eq ⟨u.toNat,by omega⟩
  have y := eq ⟨v.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg hu.1,Int.toNat_of_nonneg hv.1] at x y
  exact le_antisymm (y.mpr (by rfl)) (x.mp (by rfl))

theorem bounded_reconstruction (C D : ℤ → ℤ → ℤ) (N a b : ℤ)
    (ha : 0 ≤ a ∧ a < N) (hb : 0 ≤ b ∧ b < N)
    (eq : ∀ s t, -N ≤ s → s ≤ N → -N ≤ t → t ≤ N → C s t = D s t) : cell C a b = cell D a b := by
  have diag (s t : ℤ) (l : -N ≤ s) (u : s+1 ≤ N) (ll : -N ≤ t-1) (uu : t ≤ N) :
      diagonal C s t = diagonal D s t := by
    unfold diagonal
    rw [eq (s+1) t (by omega) u (by omega) uu, eq (s+1) (t-1) (by omega) u ll (by omega),
      eq s t l (by omega) (by omega) uu, eq s (t-1) l (by omega) ll (by omega)]
  unfold cell
  rw [diag a b (by omega) (by omega) (by omega) (by omega),
    diag (a-1) (b+1) (by omega) (by omega) (by omega) (by omega)]

end RoundTwo.FiniteProfile640

namespace RoundTwo.HistSum640
open Finset
variable {V W : Type} [Fintype V] [Fintype W]

def histogram (A B : V → ℤ) (s t : ℤ) := ∑ v, if A v=s ∧ B v=t then (1 : ℤ) else 0

lemma expand (A B : V → ℤ) (P : Finset (ℤ × ℤ)) (all : ∀ v, (A v,B v) ∈ P)
    (f : ℤ → ℤ → ℤ) :
    (∑ v, f (A v) (B v)) = ∑ p ∈ P, histogram A B p.1 p.2 * f p.1 p.2 := by
  classical
  calc
    _ = ∑ v, ∑ p ∈ P, (if (A v,B v)=p then f p.1 p.2 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      simp [all v]
    _ = ∑ p ∈ P, ∑ v, if (A v,B v)=p then f p.1 p.2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨s,t⟩ _
      unfold histogram
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      by_cases both : A v=s ∧ B v=t <;> simp [Prod.ext_iff,both]

theorem same_cost (A B : V → ℤ) (A' B' : W → ℤ)
    (eq : ∀ s t, histogram A B s t = histogram A' B' s t) (a b : ℤ) :
    RoundTwo.Checkpoint640.cost A B a b = RoundTwo.Checkpoint640.cost A' B' a b := by
  classical
  let P := (Finset.univ.image (fun v => (A v,B v))) ∪ (Finset.univ.image (fun w => (A' w,B' w)))
  have l (v : V) : (A v,B v) ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have r (w : W) : (A' w,B' w) ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f := fun s t => RoundTwo.Checkpoint640.contribution s t a b
  change (∑ v, f (A v) (B v)) = ∑ w, f (A' w) (B' w)
  rw [expand A B P l f, expand A' B' P r f]
  simp only [eq]

end RoundTwo.HistSum640

namespace RoundTwo.Histogram640
open Finset RoundTwo.Checkpoint640 RoundTwo.ExactCost640 RoundTwo.FiniteProfile640 RoundTwo.HistSum640

variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable def A (G : SimpleGraph V) (H : V → ℤ) (r v : V) := ((G.dist r v : ℤ)+H v)/2
noncomputable def B (G : SimpleGraph V) (H : V → ℤ) (r v : V) := ((G.dist r v : ℤ)-H v)/2

def unitHost (G : SimpleGraph V) (H : V → ℤ) (r : V) :=
  G.Connected ∧ H r=0 ∧ ∀ i j, G.Adj i j → |H i-H j|=1

def agrees (G G' : SimpleGraph V) (H H' : V → ℤ) (r : V) :=
  let N := Fintype.card V
  ∀ a b : ℤ, -(N : ℤ) ≤ a → a ≤ N → -(N : ℤ) ≤ b → b ≤ N →
    ∀ k : Fin (3*N*N+1), passes G H r a b k ↔ passes G' H' r a b k

theorem classified (G G' : SimpleGraph V) (H H' : V → ℤ) (r : V)
    (h : unitHost G H r) (h' : unitHost G' H' r) :
    agrees G G' H H' r ↔
      histogram (A G H r) (B G H r) = histogram (A G' H' r) (B G' H' r) := by
  let N := Fintype.card V
  have sup := support G H r h.1 h.2.1 h.2.2
  have sup' := support G' H' r h'.1 h'.2.1 h'.2.2
  have f (a b : ℤ) (k : Nat) := checkpoint_formula G H r a b k h.1 h.2.1 h.2.2
  have f' (a b : ℤ) (k : Nat) := checkpoint_formula G' H' r a b k h'.1 h'.2.1 h'.2.2
  constructor
  · intro tests
    have prices (a b : ℤ) (l : -(N:ℤ) ≤ a) (u : a ≤ N) (l' : -(N:ℤ) ≤ b) (u' : b ≤ N) :
        cost (A G H r) (B G H r) a b = cost (A G' H' r) (B G' H' r) a b := by
      apply bounded_thresholds (3*N*N)
      · exact bound_cost _ _ _ _ (fun v => (sup v).1) (fun v => (sup v).2.2.1) u u'
      · exact bound_cost _ _ _ _ (fun v => (sup' v).1) (fun v => (sup' v).2.2.1) u u'
      · intro k
        exact (f a b k).symm.trans ((tests a b l u l' u' k).trans (f' a b k))
    funext a b
    by_cases interior : (0 ≤ a ∧ a < N) ∧ (0 ≤ b ∧ b < N)
    · have c := bounded_reconstruction _ _ N a b interior.1 interior.2 prices
      simpa only [recover_count,histogram] using c
    · have empty (S T : V → ℤ) (valid : ∀ v, 0 ≤ S v ∧ S v < N ∧ 0 ≤ T v ∧ T v < N) :
          histogram S T a b=0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hv := valid v
        have ne : ¬(S v=a ∧ T v=b) := by rintro ⟨l,r⟩; apply interior; omega
        simp [ne]
      exact (empty (A G H r) (B G H r) sup).trans (empty (A G' H' r) (B G' H' r) sup').symm
  · intro same a b _ _ _ _ k
    have eq := same_cost _ _ _ _ (fun s t => congrFun (congrFun same s) t) a b
    exact (f a b k).trans ((by rw [show cost (A G H r) (B G H r) a b =
      cost (A G' H' r) (B G' H' r) a b from eq] : (cost (A G H r) (B G H r) a b ≤ (k:ℤ)) ↔
        (cost (A G' H' r) (B G' H' r) a b ≤ (k:ℤ))).trans (f' a b k).symm)

end RoundTwo.Histogram640

namespace RoundTwo.PostedTable640
open RoundTwo.Histogram640 RoundTwo.ExactCost640 RoundTwo.HistSum640
open RoundTwo.Physical640 RoundTwo.Raise640
open scoped Classical

abbrev V (m : Nat) := Fin (m+1)
abbrev Height (m : Nat) := V m → Fin (2*(m+1)+1)
abbrev Host (m : Nat) := SimpleGraph (V m) × Height m
abbrev Query (m : Nat) := Fin (2*(m+1)+1) × Fin (2*(m+1)+1) × Fin (3*(m+1)*(m+1)+1)

def H {m : Nat} (h : Height m) (v : V m) : ℤ := (h v).val - ((m+1 : Nat) : ℤ)
def allowed {m : Nat} (c : Host m) := unitHost c.1 (H c.2) 0
noncomputable def hosts (m : Nat) : Finset (Host m) := by
  classical
  exact Finset.univ.filter allowed
noncomputable def table {m : Nat} (c : Host m) (q : Query m) : Bool := by
  classical
  exact decide (passes c.1 (H c.2) 0 ((q.1.val : ℤ)-(m+1 : Nat)) ((q.2.1.val : ℤ)-(m+1 : Nat)) q.2.2.val)
noncomputable def observed {m : Nat} (c : Host m) :=
  histogram (A c.1 (H c.2) 0) (B c.1 (H c.2) 0)

theorem table_iff {m : Nat} (c d : Host m) :
    table c = table d ↔ agrees c.1 d.1 (H c.2) (H d.2) 0 := by
  classical
  unfold agrees
  simp only [V,Fintype.card_fin]
  constructor
  · intro eq a b la ua lb ub k
    let i : Fin (2*(m+1)+1) := ⟨(a+(m+1 : Nat)).toNat,by omega⟩
    let j : Fin (2*(m+1)+1) := ⟨(b+(m+1 : Nat)).toNat,by omega⟩
    have hi : (i.val : ℤ)-(m+1 : Nat)=a := by dsimp [i]; omega
    have hj : (j.val : ℤ)-(m+1 : Nat)=b := by dsimp [j]; omega
    let k' : Fin (3*(m+1)*(m+1)+1) := ⟨k.val,by simpa only [Fintype.card_fin] using k.isLt⟩
    have e := congrFun eq (i,j,k')
    simpa only [table,hi,hj,decide_eq_decide] using e
  · intro eq
    funext q
    rcases q with ⟨i,j,k⟩
    simp only [table,decide_eq_decide]
    let k' : Fin (3*Fintype.card (Fin (m+1))*Fintype.card (Fin (m+1))+1) :=
      ⟨k.val,by simpa only [Fintype.card_fin] using k.isLt⟩
    have hi := i.isLt
    have hj := j.isLt
    exact eq _ _ (by omega) (by omega) (by omega) (by omega) k'

theorem image_card_kernel {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (s : Finset X) (f : X → Y) (g : X → Z)
    (same : ∀ x ∈ s, ∀ y ∈ s, f x=f y ↔ g x=g y) :
    (s.image f).card = (s.image g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have sub : ∀ z ∈ s, z ∈ insert x s := fun z hz => Finset.mem_insert_of_mem hz
    have ih' := ih (fun u hu v hv => same u (sub u hu) v (sub v hv))
    have occurs : f x ∈ s.image f ↔ g x ∈ s.image g := by
      constructor
      · rintro he
        obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp he
        exact Finset.mem_image.mpr ⟨y,hy,(same y (sub y hy) x (Finset.mem_insert_self ..)).mp eq⟩
      · rintro he
        obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp he
        exact Finset.mem_image.mpr ⟨y,hy,(same y (sub y hy) x (Finset.mem_insert_self ..)).mpr eq⟩
    simp only [Finset.image_insert]
    by_cases h : f x ∈ s.image f
    · simp [h,occurs.mp h,ih']
    · have h' : g x ∉ s.image g := fun e => h (occurs.mpr e)
      simp [h,h',ih']

theorem table_card (m : Nat) : ((hosts m).image table).card = ((hosts m).image observed).card := by
  classical
  apply image_card_kernel
  intro x hx y hy
  simp only [hosts,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  exact (table_iff x y).trans (classified _ _ _ _ _ hx hy)

theorem posted (m : Nat) : RoundTwo.PostedCheckpoint640.claim m ↔
    2*((hosts m).image observed).card+(2*m).choose m =
      (2*(m+1)).choose (m+1)+(if m=0 then 1 else 0) := by
  classical
  rw [← table_card m]
  unfold RoundTwo.PostedCheckpoint640.claim
  dsimp only
  unfold table hosts allowed unitHost H passes legal sample height RoundTwo.Checkpoint640.displacement
  simp only [List.take_length]
  try congr!

end RoundTwo.PostedTable640

namespace RoundTwo.AnimalHost640
variable {V : Type}

def step (A B : V → Nat) (i j : V) := (A j=A i+1 ∧ B j=B i) ∨ (A j=A i ∧ B j=B i+1)
def graph (A B : V → Nat) : SimpleGraph V where
  Adj i j := step A B i j ∨ step A B j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> rcases h with h | h <;> omega⟩

def valid (A B : V → Nat) (r : V) := A r=0 ∧ B r=0 ∧
  ∀ v, v ≠ r → ∃ w, step A B w v

def signed (A B : V → Nat) (i : V) : ℤ := (A i : ℤ) - B i

lemma step_level {A B : V → Nat} {i j : V} (h : step A B i j) : A j+B j = A i+B i+1 := by
  rcases h with h | h <;> omega

theorem realized_height (A B : V → Nat) (v w : V) (edge : (graph A B).Adj v w) :
    |signed A B v-signed A B w|=1 := by
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
  unfold signed
  rcases edge with e | e <;> rcases e with e | e <;> omega

theorem descending (A B : V → Nat) (r : V) (animal : valid A B r) (v : V) :
    ∃ p : (graph A B).Walk v r, p.length = A v+B v := by
  generalize h : A v+B v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases eq : v=r
    · subst v
      exact ⟨.nil,by simp_all [animal.1,animal.2.1]⟩
    obtain ⟨w,pred⟩ := animal.2.2 v eq
    have sz := step_level pred
    obtain ⟨p,len⟩ := ih (A w+B w) (by omega) w rfl
    have he : (graph A B).Adj v w := Or.inr pred
    refine ⟨.cons he p,?_⟩
    change p.length+1=n
    omega

theorem connected (A B : V → Nat) (r : V) (animal : valid A B r) : (graph A B).Connected := by
  have reach (v : V) : (graph A B).Reachable v r := by
    obtain ⟨p,_⟩ := descending A B r animal v
    exact p.reachable
  exact ((graph A B).connected_iff_exists_forall_reachable).mpr ⟨r,fun v => (reach v).symm⟩

lemma level_bound (A B : V → Nat) {u v : V} (p : (graph A B).Walk u v) :
    A u+B u ≤ p.length+(A v+B v) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    change A a+B a ≤ (p.length+1)+(A c+B c)
    rcases e with e | e <;> have h := step_level e <;> omega

theorem realized_distance (A B : V → Nat) (r : V) (animal : valid A B r) (v : V) :
    (graph A B).dist r v = A v+B v := by
  rw [show (graph A B).dist r v = (graph A B).dist v r from SimpleGraph.dist_comm]
  obtain ⟨p,len⟩ := descending A B r animal v
  have up := SimpleGraph.dist_le p
  obtain ⟨q,eq⟩ := (connected A B r animal).exists_walk_length_eq_dist v r
  have lo := level_bound A B q
  rw [animal.1,animal.2.1,eq] at lo
  omega

theorem recover_coordinates (A B : V → Nat) (r : V) (animal : valid A B r) (v : V) :
    ((((graph A B).dist r v : ℤ)+signed A B v)/2 = A v) ∧
    ((((graph A B).dist r v : ℤ)-signed A B v)/2 = B v) := by
  rw [realized_distance _ _ _ animal]
  unfold signed
  push_cast
  omega

end RoundTwo.AnimalHost640

namespace RoundTwo.AnimalNecessity640
open RoundTwo.AnimalHost640 RoundTwo.FiniteProfile640
variable {V : Type} [Fintype V] [DecidableEq V]

lemma first_step {G : SimpleGraph V} {v r : V} (p : G.Walk v r) (ne : v ≠ r) :
    ∃ w, G.Adj v w ∧ ∃ q : G.Walk w r, p.length = q.length+1 := by
  cases p with
  | nil => exact False.elim (ne rfl)
  | cons e q => exact ⟨_,e,q,rfl⟩

lemma predecessor (G : SimpleGraph V) (conn : G.Connected) (r v : V) (ne : v ≠ r) :
    ∃ w, G.Adj v w ∧ G.dist r v = G.dist r w+1 := by
  obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist v r
  obtain ⟨w,edge,q,eq⟩ := first_step p ne
  have lo := SimpleGraph.dist_le q
  have hi : G.dist v r ≤ G.dist v w + G.dist w r := conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge] at hi
  refine ⟨w,edge,?_⟩
  rw [show G.dist r v=G.dist v r from G.dist_comm,show G.dist r w=G.dist w r from G.dist_comm]
  omega

noncomputable def left (G : SimpleGraph V) (H : V → ℤ) (r v : V) :=
  (((G.dist r v : ℤ)+H v)/2).toNat
noncomputable def right (G : SimpleGraph V) (H : V → ℤ) (r v : V) :=
  (((G.dist r v : ℤ)-H v)/2).toNat

theorem observed_animal (G : SimpleGraph V) (H : V → ℤ) (r : V) (conn : G.Connected)
    (root : H r=0) (initial : ∀ i j, G.Adj i j → |H i-H j|=1) :
    valid (left G H r) (right G H r) r := by
  refine ⟨by simp [left,root],by simp [right,root],?_⟩
  intro v ne
  obtain ⟨w,edge,d⟩ := predecessor G conn r v ne
  have bound := support G H r conn root initial w
  have sign := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (initial v w edge)
  have d' : (G.dist r v : ℤ) = (G.dist r w : ℤ)+1 := by exact_mod_cast d
  refine ⟨w,?_⟩
  unfold step left right
  omega

end RoundTwo.AnimalNecessity640

namespace RoundTwo.AnimalImages640
open RoundTwo.PostedTable640 RoundTwo.Histogram640 RoundTwo.HistSum640
open RoundTwo.AnimalHost640 RoundTwo.AnimalNecessity640
open scoped Classical

abbrev Placement (m : Nat) := V m → V m × V m
def X {m : Nat} (c : Placement m) (v : V m) := (c v).1.val
def Y {m : Nat} (c : Placement m) (v : V m) := (c v).2.val
def animal {m : Nat} (c : Placement m) := valid (X c) (Y c) 0
def profile {m : Nat} (c : Placement m) := histogram (fun v => (X c v : ℤ)) (fun v => (Y c v : ℤ))
noncomputable def profiles (m : Nat) : Finset (ℤ → ℤ → ℤ) := by
  classical
  exact (Finset.univ.filter animal).image (@profile m)

theorem observed_profile {m : Nat} (c : Host m) (h : allowed c) :
    ∃ p : Placement m, animal p ∧ observed c = profile p := by
  have bounds (v : V m) := RoundTwo.FiniteProfile640.support c.1 (H c.2) 0 h.1 h.2.1 h.2.2 v
  simp only [V,Fintype.card_fin] at bounds
  let p : Placement m := fun v =>
    (⟨left c.1 (H c.2) 0 v,by have hv := bounds v; unfold left; omega⟩,
     ⟨right c.1 (H c.2) 0 v,by have hv := bounds v; unfold right; omega⟩)
  refine ⟨p,observed_animal _ _ _ h.1 h.2.1 h.2.2,?_⟩
  unfold observed profile
  congr 1
  · funext v
    exact (Int.toNat_of_nonneg (bounds v).1).symm
  · funext v
    exact (Int.toNat_of_nonneg (bounds v).2.2.1).symm

theorem profile_observed {m : Nat} (p : Placement m) (h : animal p) :
    ∃ c : Host m, allowed c ∧ observed c = profile p := by
  let g := graph (X p) (Y p)
  let f : Height m := fun v =>
    ⟨(signed (X p) (Y p) v + (m+1 : Nat)).toNat,by
      have l := (p v).1.isLt
      have r := (p v).2.isLt
      unfold signed X Y
      omega⟩
  have height (v : V m) : H f v = signed (X p) (Y p) v := by
    have l := (p v).1.isLt
    have r := (p v).2.isLt
    dsimp only [H,f,signed,X,Y]
    omega
  refine ⟨(g,f),⟨connected _ _ 0 h,?_,?_⟩,?_⟩
  · change H f 0=0
    rw [height]
    simp [signed,h.1,h.2.1]
  · intro v w e
    change |H f v-H f w|=1
    rw [height,height]
    exact realized_height _ _ v w e
  · unfold observed profile
    congr 1
    · funext v
      change (((g.dist 0 v : ℤ)+H f v)/2 : ℤ) = X p v
      rw [height]
      exact (recover_coordinates _ _ _ h v).1
    · funext v
      change (((g.dist 0 v : ℤ)-H f v)/2 : ℤ) = Y p v
      rw [height]
      exact (recover_coordinates _ _ _ h v).2

theorem same_profiles (m : Nat) : (hosts m).image observed = profiles m := by
  classical
  ext z
  simp only [hosts,profiles,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨p,hp,eq⟩ := observed_profile c h
    exact ⟨p,hp,eq.symm⟩
  · rintro ⟨p,h,rfl⟩
    obtain ⟨c,hc,eq⟩ := profile_observed p h
    exact ⟨c,hc,eq⟩

theorem reduction (m : Nat) : RoundTwo.PostedCheckpoint640.claim m ↔
    2*(profiles m).card+(2*m).choose m =
      (2*(m+1)).choose (m+1)+(if m=0 then 1 else 0) := by
  rw [posted,same_profiles]

end RoundTwo.AnimalImages640

namespace RoundTwo.AnimalBag640
open RoundTwo.PostedTable640 RoundTwo.AnimalHost640 RoundTwo.AnimalImages640
open scoped Classical
abbrev Cell (m : Nat) := V m × V m
def bag {m : Nat} (p : Placement m) : Multiset (Cell m) := Finset.univ.val.map p
def parent {m : Nat} (u v : Cell m) :=
  (v.1.val=u.1.val+1 ∧ v.2.val=u.2.val) ∨ (v.1.val=u.1.val ∧ v.2.val=u.2.val+1)
def supported {m : Nat} (s : Multiset (Cell m)) :=
  s.card=m+1 ∧ s.count (0,0)=1 ∧
  ∀ v ∈ s, v ≠ (0,0) → ∃ w ∈ s, parent w v

lemma in_bag {m : Nat} (p : Placement m) (x : Cell m) : x ∈ bag p ↔ ∃ i,p i=x := by
  simp only [bag,Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]

lemma count_formula {m : Nat} (p : Placement m) (x : Cell m) :
    (bag p).count x = (Finset.univ.filter (fun i => x=p i)).card := by
  rw [bag,Multiset.count_map,Finset.card,Finset.filter_val]

lemma origin_exact {m : Nat} (p : Placement m) (h : animal p) (i : V m) :
    p i=(0,0) ↔ i=0 := by
  constructor
  · intro z
    by_contra ne
    obtain ⟨j,hj⟩ := h.2.2 i ne
    have sz := step_level hj
    change (p i).1.val+(p i).2.val=(p j).1.val+(p j).2.val+1 at sz
    rw [z] at sz
    simp at sz
  · rintro rfl
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2.1)

theorem bag_supported {m : Nat} (p : Placement m) (h : animal p) : supported (bag p) := by
  refine ⟨by simp [bag,V],?_,?_⟩
  · rw [count_formula]
    have eq : Finset.univ.filter (fun i => (0,0)=p i) = {0} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact eq_comm.trans (origin_exact p h i)
    rw [eq,Finset.card_singleton]
  · intro v hv nz
    obtain ⟨i,rfl⟩ := (in_bag p v).mp hv
    have ne : i≠0 := fun e => nz ((origin_exact p h i).mpr e)
    obtain ⟨j,edge⟩ := h.2.2 i ne
    exact ⟨p j,(in_bag p _).mpr ⟨j,rfl⟩,edge⟩

lemma bag_of_list {α : Type} (xs : List α) {n : Nat} (len : xs.length=n) :
    Finset.univ.val.map (fun i : Fin n => xs.get (i.cast len.symm)) = (xs : Multiset α) := by
  subst n
  simp [List.ofFn_get]

theorem supported_bag {m : Nat} (s : Multiset (Cell m)) (h : supported s) :
    ∃ p : Placement m, animal p ∧ bag p=s := by
  obtain ⟨size,one,down⟩ := h
  have rootmem : (0,0) ∈ s := Multiset.count_pos.mp (by omega)
  obtain ⟨rest,eq⟩ := Multiset.exists_cons_of_mem rootmem
  let xs := (0,0) :: rest.toList
  have repr : (xs : Multiset (Cell m)) = s := by
    change (0,0) ::ₘ (rest.toList : Multiset (Cell m)) = s
    rw [Multiset.coe_toList,eq]
  have len : xs.length=m+1 := by simpa only [← Multiset.coe_card,repr] using size
  let p : Placement m := fun i => xs.get (i.cast len.symm)
  have bp : bag p=s := (bag_of_list xs len).trans repr
  have rz : p 0=(0,0) := rfl
  have unique (i : V m) (hi : p i=(0,0)) : i=0 := by
    have one' : (Finset.univ.filter (fun j => (0,0)=p j)).card=1 := by
      rw [← count_formula,bp,one]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one'
    have inside (j : V m) (hj : p j=(0,0)) : j ∈ ({a} : Finset (V m)) := by
      rw [← ha]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
    exact (Finset.mem_singleton.mp (inside _ hi)).trans (Finset.mem_singleton.mp (inside _ rz)).symm
  refine ⟨p,⟨by simp [X,rz],by simp [Y,rz],?_⟩,bp⟩
  intro i ne
  have mem : p i ∈ s := bp ▸ ((in_bag p _).mpr ⟨i,rfl⟩)
  obtain ⟨w,hw,edge⟩ := down _ mem (fun eq => ne (unique i eq))
  rw [← bp] at hw
  obtain ⟨j,rfl⟩ := (in_bag p _).mp hw
  exact ⟨j,edge⟩

end RoundTwo.AnimalBag640

namespace RoundTwo.AnimalBag640
open RoundTwo.PostedTable640 RoundTwo.AnimalHost640 RoundTwo.AnimalImages640 RoundTwo.HistSum640
open scoped Classical

def point {m : Nat} (x : Cell m) : ℤ × ℤ := (x.1.val,x.2.val)
lemma point_inj (m : Nat) : Function.Injective (@point m) := by
  intro u v e
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [point] at x y
  apply Prod.ext <;> apply Fin.ext
  · exact_mod_cast x
  · exact_mod_cast y

lemma freq {m : Nat} (p : Placement m) (s t : ℤ) :
    profile p s t = (((bag p).map point).count (s,t) : ℤ) := by
  rw [bag,Multiset.map_map,Multiset.count_map,← Finset.filter_val]
  unfold profile histogram
  rw [Finset.sum_boole]
  have eq : Finset.univ.filter (fun i => (X p i : ℤ)=s ∧ (Y p i : ℤ)=t) =
      Finset.univ.filter (fun i => (s,t) = point (p i)) := by
    ext i
    constructor
    · intro hj
      obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext h₁.symm h₂.symm⟩
    · intro hj
      have e := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  exact congrArg (fun z : Finset (V m) => (z.card : ℤ)) eq

theorem profile_iff_bag {m : Nat} (p q : Placement m) : profile p=profile q ↔ bag p=bag q := by
  constructor
  · intro e
    apply Multiset.map_injective (point_inj m)
    apply Multiset.ext.mpr
    rintro ⟨s,t⟩
    have eq := congrFun (congrFun e s) t
    rw [freq,freq] at eq
    exact_mod_cast eq
  · intro e
    funext s t
    rw [freq,freq,e]

noncomputable def bags (m : Nat) : Finset (Multiset (Cell m)) :=
  (Finset.univ.filter animal).image (@bag m)

theorem mem_bags {m : Nat} (s : Multiset (Cell m)) : s ∈ bags m ↔ supported s := by
  simp only [bags,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact bag_supported p h
  · exact supported_bag s

theorem cardinal (m : Nat) : (profiles m).card=(bags m).card := by
  apply image_card_kernel
  intro x _ y _
  exact profile_iff_bag x y

theorem equivalent (m : Nat) : RoundTwo.PostedCheckpoint640.claim m ↔
    2*(bags m).card+(2*m).choose m =
      (2*(m+1)).choose (m+1)+(if m=0 then 1 else 0) := by
  rw [reduction,cardinal]

end RoundTwo.AnimalBag640

namespace RoundTwo.BoardPack640
abbrev Grid := Multiset (Nat × Nat)
abbrev Words := List (List Nat)

def entry (r : List Nat) (x : Nat) := r.getD x 0
def value (t : Words) (i x : Nat) := entry (t.getD i []) x
def rowPack (d : Nat) : Nat → List Nat → Grid
  | _,[] => 0
  | k,a::r => Multiset.replicate a (d,k) + rowPack d (k+1) r

def pack : Nat → Words → Grid
  | _,[] => 0
  | d,r::rs => rowPack d 0 r + pack (d+1) rs

def rowValues (s : Grid) (d w : Nat) := List.ofFn (fun k : Fin w => s.count (d,k.val))
def readRows (s : Grid) : Nat → Nat → Nat → Words
  | _,_,0 => []
  | d,w,h+1 => rowValues s d w :: readRows s (d+1) (w+1) h

def wide : Nat → Words → Prop
  | _,[] => True
  | w,r::rs => r.length=w ∧ wide (w+1) rs

theorem row_other (d k j x : Nat) (r : List Nat) (ne : d≠j) : (rowPack d k r).count (j,x)=0 := by
  induction r generalizing k with
  | nil => simp [rowPack]
  | cons a r ih => simp [rowPack,Multiset.count_replicate,ne,Ne.symm ne,ih]

lemma earlier (d k x : Nat) (r : List Nat) (lt : x<k) : (rowPack d k r).count (d,x)=0 := by
  induction r generalizing k with
  | nil => simp [rowPack]
  | cons a r ih =>
    have ne : x≠k := by omega
    simp [rowPack,Multiset.count_replicate,ne,Ne.symm ne,ih (k+1) (by omega)]

lemma row_count (d k x : Nat) (r : List Nat) : (rowPack d k r).count (d,k+x)=entry r x := by
  induction r generalizing k x with
  | nil => simp [rowPack,entry,List.getD]
  | cons a r ih =>
    cases x with
    | zero => simp [rowPack,Multiset.count_replicate,earlier d (k+1) k r (by omega),entry,List.getD]
    | succ x =>
      have ne : k+x.succ≠k := by omega
      have ix : k+x.succ=k+1+x := by omega
      simp only [rowPack,Multiset.count_add,Multiset.count_replicate]
      simp [ne,Ne.symm ne,ix,ih,entry,List.getD]
      omega

lemma previous (d j x : Nat) (t : Words) (lt : j<d) : (pack d t).count (j,x)=0 := by
  induction t generalizing d with
  | nil => simp [pack]
  | cons r rs ih => simp [pack,row_other _ _ _ _ _ (by omega : d≠j),ih (d+1) (by omega)]

theorem pack_cell (d i x : Nat) (t : Words) : (pack d t).count (d+i,x)=value t i x := by
  induction t generalizing d i with
  | nil => simp [pack,value,entry,List.getD]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [pack,Nat.add_zero,Multiset.count_add]
      rw [previous _ _ _ _ (by omega),Nat.add_zero]
      simpa [value,List.getD] using row_count d 0 x r
    | succ i =>
      have ne : d≠d+i.succ := by omega
      have ix : d+i.succ=d+1+i := by omega
      rw [pack,Multiset.count_add,row_other _ _ _ _ _ ne,Nat.zero_add,ix,ih]
      rfl

theorem read_cell (s : Grid) (d w h i x : Nat) : value (readRows s d w h) i x =
    if i<h ∧ x<w+i then s.count (d+i,x) else 0 := by
  induction h generalizing d w i with
  | zero => simp [readRows,value,entry,List.getD]
  | succ h ih =>
    cases i with
    | zero =>
      simp [readRows,value,entry,List.getD,rowValues,List.getElem?_ofFn]
      split <;> rfl
    | succ i =>
      change value (readRows s (d+1) (w+1) h) i x = _
      rw [ih]
      simp only [Nat.succ_lt_succ_iff]
      rw [show w+1+i=w+(i+1) by omega,show d+1+i=d+(i+1) by omega]

lemma read_wide (s : Grid) (d w h : Nat) : wide w (readRows s d w h) ∧ (readRows s d w h).length=h := by
  induction h generalizing d w with
  | zero => exact ⟨trivial,rfl⟩
  | succ h ih =>
    have e := ih (d+1) (w+1)
    simp [readRows,wide,rowValues,e.1,e.2]

end RoundTwo.BoardPack640

namespace RoundTwo.GridBags640
open RoundTwo.PostedTable640 RoundTwo.AnimalImages640 RoundTwo.AnimalBag640
open RoundTwo.BoardPack640 RoundTwo.AnimalHost640
open scoped Classical

def diag {m : Nat} (c : Cell m) := (c.1.val+c.2.val,c.1.val)
def decode (m : Nat) (u : Nat × Nat) : Cell m :=
  (Fin.ofNat (m+1) u.2,Fin.ofNat (m+1) (u.1-u.2))
def north (u v : Nat × Nat) := v.1=u.1+1 ∧ (v.2=u.2 ∨ v.2=u.2+1)
def valid (n : Nat) (s : Grid) := s.card=n ∧ s.count (0,0)=1 ∧
  ∀ v∈s, v.2≤v.1 ∧ v.1<n ∧ (v.1≠0 → ∃ u∈s,north u v)
noncomputable def grids (m : Nat) := (bags m).image (Multiset.map (@diag m))

lemma diag_inj (m : Nat) : Function.Injective (@diag m) := by
  intro u v e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [diag] at a b
  exact Prod.ext (Fin.ext b) (Fin.ext (by omega))
lemma step_iff {m : Nat} (u v : Cell m) : parent u v ↔ north (diag u) (diag v) := by
  unfold parent north diag
  simp only
  omega
lemma diag_zero (m : Nat) : diag ((0,0) : Cell m) = (0,0) := rfl

lemma level_small {m : Nat} (p : Placement m) (h : animal p) (i : V m) : (diag (p i)).1 < m+1 := by
  let g := graph (X p) (Y p)
  have conn := connected _ _ 0 h
  obtain ⟨w,len⟩ := conn.exists_walk_length_eq_dist 0 i
  have short := (w.isPath_of_length_eq_dist len).support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,len,realized_distance _ _ _ h] at short
  change X p i+Y p i<m+1
  simp only [V,Fintype.card_fin] at short
  omega

lemma count_zero {m : Nat} (s : Multiset (Cell m)) :
    (s.map diag).count (0,0) = s.count (0,0) := by
  simpa only [diag_zero] using Multiset.count_map_eq_count' diag s (diag_inj m) ((0,0) : Cell m)

lemma charted {m : Nat} (s : Multiset (Cell m)) (h : supported s) : valid (m+1) (s.map diag) := by
  obtain ⟨p,animalp,eq⟩ := supported_bag s h
  refine ⟨by simpa using h.1,(count_zero s).trans h.2.1,?_⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
  have mem := hz
  rw [← eq] at mem
  obtain ⟨i,pi⟩ := (in_bag p z).mp mem
  refine ⟨by simp [diag],pi ▸ level_small p animalp i,?_⟩
  intro nz
  have ne : z≠(0,0) := fun e => nz (e ▸ rfl)
  obtain ⟨u,hu,edge⟩ := h.2.2 z hz ne
  exact ⟨diag u,Multiset.mem_map.mpr ⟨u,hu,rfl⟩,(step_iff u z).mp edge⟩

lemma uncharted {m : Nat} (s : Multiset (Cell m)) (h : valid (m+1) (s.map diag)) : supported s := by
  refine ⟨by simpa using h.1,(count_zero s).symm.trans h.2.1,?_⟩
  intro v hv nz
  have pos : (diag v).1≠0 := by
    intro e
    apply nz
    have sz : v.1.val+v.2.val=0 := e
    exact Prod.ext (Fin.ext (by change v.1.val=0; omega)) (Fin.ext (by change v.2.val=0; omega))
  have mem : diag v ∈ s.map diag := Multiset.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨w,hw,edge⟩ := (h.2.2 (diag v) mem).2.2 pos
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
  exact ⟨z,hz,(step_iff _ _).mpr edge⟩

lemma decode_ok {m : Nat} (u : Nat × Nat) (tri : u.2≤u.1) (bound : u.1<m+1) :
    diag (decode m u) = u := by
  rcases u with ⟨d,k⟩
  simp only at tri bound
  have hk : k<m+1 := by omega
  have hj : d-k<m+1 := by omega
  simp [diag,decode,Fin.ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hj]
  omega

theorem grids_iff {m : Nat} (t : Grid) : t∈grids m ↔ valid (m+1) t := by
  constructor
  · rintro ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact charted s ((mem_bags _).mp hs)
  · intro ht
    let s := t.map (decode m)
    have eq : s.map diag=t := by
      rw [show s=t.map (decode m) from rfl,Multiset.map_map]
      calc
        _ = t.map id := Multiset.map_congr rfl (fun a ha => decode_ok a (ht.2.2 a ha).1 (ht.2.2 a ha).2.1)
        _ = _ := Multiset.map_id t
    refine Finset.mem_image.mpr ⟨s,(mem_bags _).mpr (uncharted s ?_),eq⟩
    rwa [eq]

theorem grids_card (m : Nat) : (grids m).card=(bags m).card :=
  Finset.card_image_of_injective _ (Multiset.map_injective (diag_inj m))

end RoundTwo.GridBags640

namespace RoundTwo.AnimalTransfer640
variable {R : Type} [CommRing R]

def a (b : R) := 1-b+b^2
def kernel (b : R) : Matrix (Fin 2) (Fin 2) R := !![a b, 1-a b; 1-b, b]
def jump (b : R) : Nat → R
  | 0 => 0
  | n+1 => 1-b+b^2*jump b n
def matrixAt (b r : R) : Matrix (Fin 2) (Fin 2) R := !![1-b*r, b*r; r, 1-r]

theorem powers (b : R) (n : Nat) : kernel b ^ n = matrixAt b (jump b n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jump,matrixAt,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,kernel,matrixAt,jump,a] <;> ring

theorem gap_identity (b : R) (d : Nat) :
    (kernel b ^ (d+1)) 1 1 = b * (kernel b ^ d) 0 0 := by
  rw [powers,powers]
  simp [matrixAt,jump]
  ring

theorem normalize (b : R) (n : Nat) (i : Fin 2) :
    (kernel b ^ n) i 0 + (kernel b ^ n) i 1 = 1 := by
  rw [powers]
  fin_cases i <;> simp [matrixAt] <;> ring

theorem stationary (b : R) (n : Nat) (j : Fin 2) :
    (kernel b ^ n) 0 j + b*(kernel b ^ n) 1 j = (if j=0 then 1 else b) := by
  rw [powers]
  fin_cases j <;> simp [matrixAt] <;> ring

def ones (b : R) (gaps : List Nat) : R :=
  b * (gaps.map (fun d => (kernel b ^ (d+1)) 1 1)).prod
def childZeros (b : R) (gaps : List Nat) : R :=
  a b ^ (gaps.length+1) * (gaps.map (fun d => (kernel b ^ d) 0 0)).prod

lemma gaps_product (b : R) (gaps : List Nat) :
    (gaps.map (fun d => (kernel b ^ (d+1)) 1 1)).prod =
      b^gaps.length * (gaps.map (fun d => (kernel b ^ d) 0 0)).prod := by
  induction gaps with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [gap_identity b n,ih,pow_succ b]
    ring

theorem row_identity (b : R) (gaps : List Nat) :
    a b ^ (gaps.length+1) * ones b gaps = b ^ (gaps.length+1) * childZeros b gaps := by
  unfold ones childZeros
  rw [gaps_product,pow_succ b]
  ring

end RoundTwo.AnimalTransfer640

namespace RoundTwo.AnimalTransfer640
variable {R : Type} [CommRing R]
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def seeOne : Mat R := !![0,0;0,1]
def seeZero : Mat R := !![1,0;0,0]

lemma projector_complement : (seeZero : Mat R) = 1 - seeOne := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seeZero,seeOne,Matrix.one_apply]

def subsets : List Bool → List (List Bool)
  | [] => [[]]
  | false::r => (subsets r).map (false::·)
  | true::r => (subsets r).map (false::·) ++ (subsets r).map (true::·)

def zerosRow (b : R) : List Bool → Mat R
  | [] => 1
  | false::r => kernel b * zerosRow b r
  | true::r => (seeZero * kernel b) * zerosRow b r

def signedOnes (b : R) : List Bool → Mat R
  | [] => 1
  | false::r => kernel b * signedOnes b r
  | true::r => -(seeOne * kernel b) * signedOnes b r

lemma left_sum {α : Type} (M : Mat R) (f : α → Mat R) (xs : List α) :
    (xs.map (fun x => M*f x)).sum = M*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem inclusion_exclusion (b : R) (marked : List Bool) :
    ((subsets marked).map (signedOnes b)).sum = zerosRow b marked := by
  induction marked with
  | nil => simp [subsets,zerosRow,signedOnes]
  | cons flag xs ih =>
    cases flag with
    | false =>
      simp only [subsets,List.map_map,Function.comp_def,signedOnes,zerosRow]
      rw [left_sum,ih]
    | true =>
      simp only [subsets,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        signedOnes,zerosRow]
      rw [left_sum,left_sum,ih,projector_complement,sub_mul,one_mul,sub_mul,neg_mul]
      abel

end RoundTwo.AnimalTransfer640

namespace RoundTwo.AnimalTransfer640
variable {R : Type} [CommRing R]

def projector (s : Fin 2) : Mat R := fun i j => if i=s ∧ j=s then 1 else 0
def weight (b : R) (M : Mat R) := M 0 0 + M 0 1 + b*(M 1 0+M 1 1)
def edges (b : R) (s : Fin 2) : List Nat → Mat R
  | [] => projector s
  | n::ns => projector s * kernel b ^ n * edges b s ns

lemma projector_sandwich (s : Fin 2) (M : Mat R) :
    projector s * M * projector s = M s s • projector s := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [projector,Matrix.mul_apply,Fin.sum_univ_two]

theorem collapse (b : R) (s : Fin 2) (gaps : List Nat) :
    edges b s gaps = (gaps.map (fun n => (kernel b ^ n) s s)).prod • projector s := by
  induction gaps with
  | nil => simp [edges]
  | cons n ns ih =>
    simp only [edges,List.map_cons,List.prod_cons,ih,Matrix.mul_smul,projector_sandwich,smul_smul]
    rw [mul_comm ((ns.map (fun n => (kernel b ^ n) s s)).prod)]

lemma weight_event (b : R) (s : Fin 2) (head tail : Nat) :
    weight b (kernel b ^ head * projector s * kernel b ^ tail) = if s=0 then 1 else b := by
  have normalize' := normalize b tail s
  have stationary' := stationary b head s
  fin_cases s <;>
    simp [weight,projector,Matrix.mul_apply,Fin.sum_univ_two] at * <;>
    linear_combination (kernel b ^ head) 0 _ * normalize' + b * (kernel b ^ head) 1 _ * normalize' + stationary'

theorem cylinder (b : R) (s : Fin 2) (head tail : Nat) (gaps : List Nat) :
    weight b (kernel b ^ head * edges b s gaps * kernel b ^ tail) =
      (if s=0 then 1 else b) * (gaps.map (fun n => (kernel b ^ n) s s)).prod := by
  rw [collapse,Matrix.mul_smul,Matrix.smul_mul]
  have lin (z : R) (M : Mat R) : weight b (z • M) = z * weight b M := by
    unfold weight
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  rw [lin,weight_event,mul_comm]

def childIntervals : List Nat → List Nat
  | [] => [1]
  | d::ds => 1::d::childIntervals ds

theorem child_product (b : R) (ds : List Nat) :
    ((childIntervals ds).map (fun n => (kernel b ^ n) 0 0)).prod = childZeros b ds := by
  induction ds with
  | nil => simp [childIntervals,childZeros,kernel]
  | cons d ds ih =>
    simp only [childIntervals,List.map_cons,List.prod_cons,pow_one,ih]
    change a b * ((kernel b ^ d) 0 0 * childZeros b ds) = _
    unfold childZeros
    simp only [List.length_cons,List.map_cons,List.prod_cons]
    rw [pow_succ (a b) (ds.length+1)]
    ring

theorem cylinder_identity (b : R) (ds : List Nat) :
    a b ^ (ds.length+1) *
      weight b (edges b 1 (ds.map (·+1))) = b ^ (ds.length+1) *
      weight b (edges b 0 (childIntervals ds)) := by
  have h₁ := cylinder b 1 0 0 (ds.map (·+1))
  have h₀ := cylinder b 0 0 0 (childIntervals ds)
  simp only [pow_zero,one_mul,mul_one,show (1 : Fin 2) ≠ 0 by decide,ite_false,List.map_map,Function.comp_def] at h₁
  simp only [pow_zero,one_mul,mul_one,ite_true,child_product] at h₀
  rw [h₁,h₀]
  exact row_identity b ds

end RoundTwo.AnimalTransfer640

namespace RoundTwo.AnimalTransfer640
variable {R : Type} [CommRing R]

def scan (b : R) (s : Fin 2) : List Bool → Mat R
  | [] => 1
  | false::xs => kernel b * scan b s xs
  | true::xs => (projector s * kernel b) * scan b s xs

def sourceMask : List Nat → List Bool
  | [] => [true]
  | d::ds => true :: (List.replicate d false ++ sourceMask ds)

def childMask : List Nat → List Bool
  | [] => [true,true]
  | 0::ds => true :: childMask ds
  | (d+1)::ds => true :: true :: (List.replicate d false ++ childMask ds)

def children (prior : Bool) : List Bool → List Bool
  | [] => [prior]
  | x::xs => (prior || x)::children x xs

lemma skip_false (b : R) (s : Fin 2) (n : Nat) (xs : List Bool) :
    scan b s (List.replicate n false ++ xs) = kernel b ^ n * scan b s xs := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,scan,ih,pow_succ',mul_assoc]

lemma squash (b : R) (s : Fin 2) (ns : List Nat) :
    projector s * edges b s ns = edges b s ns := by
  have hh : (projector s : Mat R)*(projector s)=projector s := by
    have t := projector_sandwich s (1 : Mat R)
    simpa using t
  rw [collapse,Matrix.mul_smul,hh]

theorem scan_source (b : R) (s : Fin 2) (ns : List Nat) :
    scan b s (sourceMask ns) = edges b s (ns.map (·+1)) * kernel b := by
  induction ns with
  | nil => simp [scan,sourceMask,edges]
  | cons d ds ih =>
    simp only [sourceMask,scan,skip_false,ih,List.map_cons,edges,pow_succ',mul_assoc]

theorem scan_children (b : R) (s : Fin 2) (ns : List Nat) :
    scan b s (childMask ns) = edges b s (childIntervals ns) * kernel b := by
  induction ns with
  | nil => simp [scan,childMask,edges,childIntervals,mul_assoc]
  | cons d ds ih =>
    cases d with
    | zero => simp [childMask,scan,childIntervals,edges,ih,mul_assoc,← mul_assoc (projector s) (edges b s _),squash]
    | succ d => simp [childMask,scan,childIntervals,edges,ih,skip_false,pow_succ',mul_assoc]

lemma first_true (prior : Bool) (xs : List Bool) :
    children prior (true::xs) = true :: children true xs := by cases prior <;> rfl

lemma strip_zeros (n : Nat) (xs : List Bool) :
    children false (List.replicate n false ++ xs) = List.replicate n false ++ children false xs := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,children,ih]

lemma children_prior (prior : Bool) (ds : List Nat) :
    children prior (sourceMask ds) = children false (sourceMask ds) := by
  cases ds <;> simp only [sourceMask,first_true]

theorem child_mask (ds : List Nat) : children false (sourceMask ds) = childMask ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | zero => simp [sourceMask,first_true,children_prior,ih,childMask]
    | succ d => simp [sourceMask,first_true,List.replicate_succ,children,strip_zeros,ih,childMask]

theorem scan_identity (b : R) (ds : List Nat) :
    a b ^ (ds.length+1) * weight b (scan b 1 (sourceMask ds)) =
      b ^ (ds.length+1) * weight b (scan b 0 (children false (sourceMask ds))) := by
  rw [child_mask,scan_source,scan_children]
  have h₁ := cylinder b 1 0 1 (ds.map (·+1))
  have h₀ := cylinder b 0 0 1 (childIntervals ds)
  simp only [pow_zero,pow_one,one_mul,show (1 : Fin 2) ≠ 0 by decide,ite_false,List.map_map,Function.comp_def] at h₁
  simp only [pow_zero,pow_one,one_mul,ite_true,child_product] at h₀
  rw [h₁,h₀]
  exact row_identity b ds

end RoundTwo.AnimalTransfer640

namespace RoundTwo.AnimalTransfer640
variable {R : Type} [CommRing R]

lemma flat_children (s : Bool) (n : Nat) :
    children s (List.replicate n false) = s :: List.replicate n false := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,children,ih]

lemma child_end (s : Bool) (xs : List Bool) (n : Nat) :
    children s (xs ++ List.replicate n false) = children s xs ++ List.replicate n false := by
  induction xs generalizing s with
  | nil => simp [children,flat_children]
  | cons x xs ih => simp [children,ih]

lemma scan_append (b : R) (s : Fin 2) (u v : List Bool) :
    scan b s (u++v)=scan b s u * scan b s v := by
  induction u with
  | nil => simp [scan]
  | cons x xs ih => cases x <;> simp [scan,ih,mul_assoc]

lemma scan_flat (b : R) (s : Fin 2) (n : Nat) : scan b s (List.replicate n false)=kernel b ^ n := by
  have e := skip_false b s n []
  simpa [scan] using e

lemma pad_weight (b : R) (M : Mat R) (h t : Nat) : weight b (kernel b ^ h * M * kernel b ^ t) = weight b M := by
  rw [powers,powers]
  simp [weight,matrixAt,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

lemma pad_scan (b : R) (s : Fin 2) (xs : List Bool) (h t : Nat) :
    weight b (scan b s (List.replicate h false ++ (xs ++ List.replicate t false))) =
      weight b (scan b s xs) := by
  rw [skip_false,scan_append,scan_flat,← mul_assoc,pad_weight]

lemma split_mask (xs : List Bool) :
    (∃ n,xs=List.replicate n false) ∨
      ∃ h t ds,xs=List.replicate h false ++ (sourceMask ds ++ List.replicate t false) := by
  induction xs with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨n,rfl⟩ | ⟨h,t,ds,rfl⟩
    · cases x
      · exact Or.inl ⟨n+1,by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨0,n,[],by simp [sourceMask]⟩
    · cases x
      · exact Or.inr ⟨h+1,t,ds,by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨0,t,h::ds,by simp [sourceMask,List.append_assoc]⟩

lemma mark_count (ds : List Nat) : (sourceMask ds).count true=ds.length+1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [sourceMask,ih,List.count_replicate]

theorem every_mask (b : R) (xs : List Bool) :
    (a b) ^ xs.count true * weight b (scan b 1 xs) =
      b ^ xs.count true * weight b (scan b 0 (children false xs)) := by
  rcases split_mask xs with ⟨n,rfl⟩ | ⟨h,t,ds,rfl⟩
  · have count : (List.replicate n false).count true = 0 := by simp [List.count_replicate]
    rw [count,pow_zero,pow_zero,one_mul,one_mul,flat_children]
    change weight b (scan b 1 (List.replicate n false)) =
      weight b (kernel b * scan b 0 (List.replicate n false))
    rw [scan_flat,scan_flat]
    have v := pad_weight b (1 : Mat R) n 0
    have w := pad_weight b (1 : Mat R) (n+1) 0
    simp only [pow_zero,mul_one] at v w
    rw [← pow_succ',v,w]
  · have count : (List.replicate h false ++ (sourceMask ds ++ List.replicate t false)).count true =
        ds.length+1 := by simp [List.count_replicate,mark_count]
    rw [count,strip_zeros,child_end,pad_scan,pad_scan,scan_identity]

end RoundTwo.AnimalTransfer640

namespace RoundTwo.AnimalSeries640
open PowerSeries
abbrev S := PowerSeries ℚ

noncomputable def cat : S := map (Nat.castRingHom ℚ) catalanSeries
noncomputable def central : S := derivative (cat * X)
noncomputable def b : S := 1 - cat

theorem cat_eq : cat^2 * X + 1 = cat := by
  have e := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa only [map_add,map_mul,map_pow,map_one,map_X,cat] using e

theorem central_coeff (n : Nat) : coeff n central = n.centralBinom := by
  rw [central,coeff_derivative,coeff_succ_mul_X,cat,coeff_map,catalanSeries_coeff]
  rw [← succ_mul_catalan_eq_centralBinom]
  push_cast
  ring

theorem central_cat : (2-cat)*central = cat := by
  have d := congrArg (derivative : S → S) cat_eq
  simp only [map_add,Derivation.leibniz,smul_eq_mul,derivative_X,derivative_one,add_zero,sq] at d
  have diff : (2-cat)*derivative cat = cat^3 := by
    linear_combination -cat*d + 2*(derivative cat)*cat_eq
  unfold central
  rw [Derivation.leibniz,derivative_X]
  simp only [smul_eq_mul,mul_one]
  linear_combination (X : S)*diff + cat*cat_eq

theorem gas_root : (1+b)*(central-1) = -2*b := by
  unfold b
  linear_combination central_cat

theorem fugacity : b*(1-X) = -X*(1-b+b^2) := by
  unfold b
  linear_combination cat_eq

theorem central_difference (m : Nat) :
    coeff (m+1) ((1-(X : S))*(central-1)) + (m.centralBinom : ℚ) =
      ((m+1).centralBinom : ℚ) + (if m=0 then 1 else 0) := by
  rw [sub_mul,one_mul,mul_comm (X : S),map_sub,coeff_succ_mul_X,map_sub,map_sub,
    central_coeff,central_coeff,coeff_one,coeff_one]
  split_ifs <;> simp_all <;> ring

end RoundTwo.AnimalSeries640

namespace RoundTwo.AnimalGas640
open PowerSeries RoundTwo.AnimalTransfer640
open RoundTwo.AnimalSeries640 (S b)
noncomputable def site : S := PowerSeries.mk (fun n => if n=0 then 0 else 1)
noncomputable def gas (xs : List Bool) : S := weight b (signedOnes b xs)

lemma fee : (1-X)*site = (X : S) := by
  ext n
  rw [sub_mul,one_mul,mul_comm (X : S),map_sub]
  cases n with
  | zero => simp [site]
  | succ n => simp [site,coeff_succ_mul_X,coeff_X]; split_ifs <;> simp_all

lemma b0 : constantCoeff b=0 := by
  rw [RoundTwo.AnimalSeries640.b,map_sub,map_one,← coeff_zero_eq_constantCoeff_apply,
    RoundTwo.AnimalSeries640.cat,coeff_map,catalanSeries_coeff]
  norm_num

lemma a_ne : a b≠0 := by
  intro e
  have h := congrArg constantCoeff e
  simp [a,b0] at h

lemma site_times_a : site*a b = -b := by
  have nx : (1-(X : S)) ≠ 0 := by
    intro h
    have eq := congrArg constantCoeff h
    simp at eq
  apply mul_left_cancel₀ nx
  calc
    (1-X)*(site*a b) = X*a b := by rw [← mul_assoc,fee]
    _ = (1-X)*(-b) := by
      unfold a
      linear_combination RoundTwo.AnimalSeries640.fugacity

lemma projector_one {R : Type} [CommRing R] : (projector 1 : Mat R) = seeOne := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projector,seeOne]
lemma projector_zero {R : Type} [CommRing R] : (projector 0 : Mat R) = seeZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projector,seeZero]

lemma unsigned_zero (xs : List Bool) : scan b 0 xs = zerosRow b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scan,zerosRow,ih,projector_zero]

lemma signed_scan (xs : List Bool) : signedOnes b xs = ((-1 : S)^xs.count true) • scan b 1 xs := by
  induction xs with
  | nil => simp [signedOnes,scan]
  | cons x xs ih =>
    cases x <;>
      simp [signedOnes,scan,ih,projector_one,Matrix.mul_smul,List.count_cons,pow_succ,neg_mul]

lemma weight_add (M N : Mat S) : weight b (M+N)=weight b M+weight b N := by
  simp [weight]; ring
lemma weight_scalar (z : S) (M : Mat S) : weight b (z • M) = z * weight b M := by
  simp [weight]; ring
lemma sum_weight (ms : List (Mat S)) : (ms.map (weight b)).sum = weight b ms.sum := by
  induction ms with
  | nil => simp [weight]
  | cons x xs ih => simp [ih,weight_add]

theorem recurrence (xs : List Bool) :
    gas xs = site ^ xs.count true * (((subsets (children false xs)).map gas).sum) := by
  let k := xs.count true
  have sum : ((subsets (children false xs)).map gas).sum = weight b (scan b 0 (children false xs)) := by
    rw [unsigned_zero,← inclusion_exclusion]
    rw [← sum_weight]
    simp only [List.map_map,Function.comp_def]
    rfl
  rw [sum,gas,signed_scan,weight_scalar]
  have transfer := every_mask b xs
  have fn : (a b)^k ≠ 0 := pow_ne_zero _ a_ne
  apply mul_left_cancel₀ fn
  calc
    a b ^ k * ((-1 : S)^k * weight b (scan b 1 xs)) =
      (-1 : S)^k * (a b^k * weight b (scan b 1 xs)) := by ring
    _ = (-1 : S)^k * (b^k * weight b (scan b 0 (children false xs))) := by rw [transfer]
    _ = a b^k * (site^k * weight b (scan b 0 (children false xs))) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_pow,mul_comm (a b),site_times_a,neg_one_mul]

end RoundTwo.AnimalGas640

namespace RoundTwo.AnimalGas640
open PowerSeries RoundTwo.AnimalTransfer640
open RoundTwo.AnimalSeries640 (S b central)

def solution (F : List Bool → S) :=
  (∀ xs,xs.count true=0 → F xs=1) ∧ ∀ xs, 0<xs.count true →
    F xs = site^xs.count true * ((subsets (children false xs)).map F).sum

lemma gas_empty (xs : List Bool) (none : xs.count true=0) : gas xs=1+b := by
  rcases split_mask xs with ⟨n,rfl⟩ | ⟨h,t,ds,rfl⟩
  · rw [gas,signed_scan,none,pow_zero,one_smul,scan_flat]
    have h := pad_weight b (1 : Mat S) n 0
    simp only [pow_zero,mul_one] at h
    rw [h]
    simp [weight,Matrix.one_apply]
  · simp [List.count_replicate,mark_count] at none

lemma gas_single : gas [true] = -b := by
  simp [gas,signedOnes,weight,seeOne,kernel,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma filter_degree (P U W : S) (n : Nat) (zero : coeff 0 P=0)
    (eq : ∀ j<n,coeff j U=coeff j W) : coeff n (P*U)=coeff n (P*W) := by
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ mem
  by_cases h : i=0
  · subst i
    simp [zero]
  · have sum : i+j=n := Finset.mem_antidiagonal.mp mem
    rw [eq j (by omega)]

lemma sum_family {α : Type} (p : α → S) (xs : List α) (z : S) :
    (xs.map (fun x => z*p x)).sum = z*(xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem unique_solution (F : List Bool → S) (h : solution F) (ys : List Bool) :
    gas ys = (1+b)*F ys := by
  have go (n : Nat) : ∀ xs, coeff n (gas xs)=coeff n ((1+b)*F xs) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs
      by_cases e : xs.count true=0
      · rw [gas_empty xs e,h.1 xs e,mul_one]
      · have pos : 0<xs.count true := Nat.pos_of_ne_zero e
        rw [recurrence,h.2 xs pos,mul_left_comm (1+b),← sum_family F (subsets (children false xs)) (1+b)]
        apply filter_degree
        · rw [coeff_zero_eq_constantCoeff_apply,map_pow]
          have s : constantCoeff site=0 := by simp [site,← coeff_zero_eq_constantCoeff_apply]
          rw [s,zero_pow e]
        · intro j lt
          generalize subsets (children false xs)=ts
          induction ts with
          | nil => simp
          | cons z zs prev => simp only [List.map_cons,List.sum_cons,map_add,ih j lt z,prev]
  ext n
  exact go n ys

lemma normalizer_ne : 1+b≠0 := by
  intro e
  have eq := congrArg constantCoeff e
  simp [b0] at eq

theorem root_series (F : List Bool → S) (h : solution F) :
    (2 : S)*F [true] = central-1 := by
  have e := unique_solution F h [true]
  rw [gas_single] at e
  apply mul_left_cancel₀ normalizer_ne
  linear_combination -2*e - RoundTwo.AnimalSeries640.gas_root

theorem root_coeff (F : List Bool → S) (h : solution F) (m : Nat) :
    2*coeff (m+1) ((1-(X : S))*F [true]) + (m.centralBinom : ℚ) =
      ((m+1).centralBinom : ℚ)+(if m=0 then 1 else 0) := by
  have eq : (1-(X : S))*(central-1) = (1-X)*F [true]+(1-X)*F [true] := by
    rw [← root_series F h]
    ring
  have c := RoundTwo.AnimalSeries640.central_difference m
  rw [eq,map_add] at c
  linarith

end RoundTwo.AnimalGas640

namespace RoundTwo.AnimalBoards640
open PowerSeries RoundTwo.AnimalTransfer640
open RoundTwo.AnimalSeries640 (S)

abbrev Board := List (List Nat)
def rows (lim : Nat) : List Bool → List (List Nat)
  | [] => [[]]
  | false::xs => (rows lim xs).map (0::·)
  | true::xs => (List.range lim).flatMap (fun j => (rows lim xs).map ((j+1)::·))

def boards (lim : Nat) : Nat → List Bool → List Board
  | 0, xs => if xs.count true=0 then [[]] else []
  | h+1, xs => (rows lim xs).flatMap (fun r =>
      ((subsets (children false xs)).flatMap (boards lim h)).map (r::·))

def mass (t : Board) := (t.map List.sum).sum
noncomputable def rowSeries (lim : Nat) : S := ((List.range lim).map (fun j => (X : S)^(j+1))).sum
noncomputable def boardSeries (lim h : Nat) (xs : List Bool) : S :=
  ((boards lim h xs).map (fun t => (X : S)^(mass t))).sum

lemma sum_prefix {D E : Type} (g : D → E → S) (l : List D) (t : D → List E) :
    ((l.flatMap (fun j => (t j).map (g j))).sum) = (l.map (fun j => ((t j).map (g j)).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma group_flat {D E : Type} (g : E → S) (l : List D) (t : D → List E) :
    ((l.flatMap t).map g).sum = (l.map (fun j => ((t j).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma mul_sum {D : Type} (g : D → S) (l : List D) (z : S) :
    (l.map (fun r => z*g r)).sum = z*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]
lemma sum_mul {D : Type} (g : D → S) (l : List D) (z : S) :
    (l.map (fun r => g r*z)).sum = (l.map g).sum*z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,add_mul]

theorem row_series (lim : Nat) (xs : List Bool) :
    ((rows lim xs).map (fun r => (X : S)^r.sum)).sum = rowSeries lim ^ xs.count true := by
  induction xs with
  | nil => simp [rows]
  | cons f xs ih =>
    cases f with
    | false => simpa [rows,Function.comp_def] using ih
    | true =>
      simp only [rows,group_flat,List.map_map,Function.comp_def,List.sum_cons,pow_add]
      simp only [mul_sum,ih,sum_mul]
      have n : (true::xs).count true=xs.count true+1 := by simp
      rw [n,pow_succ' (rowSeries lim),pow_one]
      apply congrArg (fun z : S => z * rowSeries lim ^ xs.count true)
      unfold rowSeries
      simpa only [pow_succ] using
        (sum_mul (fun j => (X : S)^j) (List.range lim) X).symm

theorem board_zero (lim : Nat) (xs : List Bool) :
    boardSeries lim 0 xs = if xs.count true=0 then 1 else 0 := by
  by_cases h : xs.count true=0 <;> simp [boardSeries,boards,h,mass]

theorem board_step (lim h : Nat) (xs : List Bool) :
    boardSeries lim (h+1) xs = rowSeries lim ^ xs.count true *
      ((subsets (children false xs)).map (boardSeries lim h)).sum := by
  unfold boardSeries
  simp only [boards,group_flat,List.map_map,Function.comp_def,mass,List.map_cons,List.sum_cons,pow_add]
  rw [← row_series]
  simp only [mul_sum,group_flat,sum_mul]

end RoundTwo.AnimalBoards640

namespace RoundTwo.AnimalFinite640
open PowerSeries RoundTwo.AnimalTransfer640 RoundTwo.AnimalGas640 RoundTwo.AnimalBoards640
open RoundTwo.AnimalSeries640 (S b)

theorem exists_solution : ∃ F,solution F := by
  have unit : IsUnit (1+b) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [b0])
  obtain ⟨u,hu⟩ := unit
  let F := fun xs => (↑(u⁻¹) : S)*gas xs
  refine ⟨F,⟨?_,?_⟩⟩
  · intro xs h
    change (↑(u⁻¹) : S)*gas xs=1
    rw [gas_empty xs h,← hu]
    simp
  · intro xs _
    change (↑(u⁻¹) : S)*gas xs = site^xs.count true * _
    rw [recurrence,mul_left_comm (↑(u⁻¹) : S)]
    congr 1
    exact (sum_family gas _ _).symm

def same (n : Nat) (P Q : S) := ∀ i≤n, coeff i P=coeff i Q
lemma same_mul {n : Nat} {P Q U V : S} (h : same n P Q) (j : same n U V) :
    same n (P*U) (Q*V) := by
  intro d le
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,k⟩ mem
  have add : i+k=d := Finset.mem_antidiagonal.mp mem
  rw [h i (by omega),j k (by omega)]

lemma same_pow {n : Nat} {P Q : S} (h : same n P Q) (k : Nat) : same n (P^k) (Q^k) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih => simpa only [pow_succ] using same_mul ih h

lemma row_coeff (lim n : Nat) : coeff n (rowSeries lim) =
    if 0<n ∧ n≤lim then 1 else 0 := by
  induction lim with
  | zero => simp [rowSeries]; omega
  | succ lim ih =>
    have step : rowSeries (lim+1) = rowSeries lim + (X : S)^(lim+1) := by
      simp [rowSeries,List.range_succ]
    rw [step,map_add,ih,coeff_X_pow]
    split_ifs <;> first | rfl | norm_num at * | omega
    all_goals omega

lemma same_site (lim : Nat) : same lim (rowSeries lim) site := by
  intro n le
  rw [row_coeff]
  simp only [site,coeff_mk]
  by_cases hz : n=0
  · subst n; simp
  · simp [le,hz,Nat.pos_of_ne_zero hz]

lemma site_constant : constantCoeff site=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,site,coeff_mk]
  rfl

lemma subset_flat (n : Nat) : subsets (List.replicate n false)=[List.replicate n false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,subsets,ih]

lemma empty_board (lim h n : Nat) : boardSeries lim h (List.replicate n false)=1 := by
  induction h generalizing n with
  | zero => simp [board_zero,List.count_replicate]
  | succ h ih =>
    rw [board_step,flat_children,← List.replicate_succ,subset_flat]
    simp [List.count_replicate,ih]

lemma empty_board' (lim h : Nat) (xs : List Bool) (hz : xs.count true=0) : boardSeries lim h xs=1 := by
  rcases split_mask xs with ⟨n,rfl⟩ | ⟨a,t,ds,rfl⟩
  · exact empty_board lim h n
  · simp [List.count_replicate,mark_count] at hz

theorem through_depth (F : List Bool → S) (hf : solution F) (lim h n : Nat)
    (old : n≤lim) (deep : n≤h) (xs : List Bool) : coeff n (boardSeries lim h xs) = coeff n (F xs) := by
  induction h generalizing n xs with
  | zero =>
    have hn : n=0 := by omega
    subst n
    rw [board_zero]
    by_cases e : xs.count true=0
    · rw [if_pos e,hf.1 _ e]
    · rw [if_neg e,hf.2 _ (Nat.pos_of_ne_zero e),coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply,map_mul,map_pow]
      rw [site_constant,zero_pow e,zero_mul,map_zero]
  | succ h ih =>
    by_cases e : xs.count true=0
    · rw [empty_board' _ _ _ e,hf.1 _ e]
    · rw [board_step,hf.2 _ (Nat.pos_of_ne_zero e)]
      let ts := subsets (children false xs)
      let P := site^xs.count true
      calc
        _ = coeff n (P * (ts.map (boardSeries lim h)).sum) :=
          same_mul (same_pow (same_site lim) _) (fun _ _ => rfl) _ old
        _ = _ := by
          apply filter_degree
          · change coeff 0 (site^xs.count true)=0
            rw [coeff_zero_eq_constantCoeff_apply,map_pow]
            rw [site_constant,zero_pow e]
          · intro j lt
            change coeff j (ts.map (boardSeries lim h)).sum = coeff j (ts.map F).sum
            induction ts with
            | nil => rfl
            | cons z zs prev =>
              simp only [List.map_cons,List.sum_cons,map_add,ih j (by omega) (by omega) z,prev]

noncomputable def fixed (lim h : Nat) : S := X *
  ((subsets (children false [true])).map (boardSeries lim h)).sum

theorem finite_target (m : Nat) :
    2*coeff (m+1) (fixed (m+1) m) + (m.centralBinom : ℚ) =
      ((m+1).centralBinom : ℚ)+(if m=0 then 1 else 0) := by
  obtain ⟨F,h⟩ := exists_solution
  have e := h.2 [true] (by decide)
  have single : [true].count true=1 := rfl
  rw [single,pow_one] at e
  have root := root_coeff F h m
  rw [e,← mul_assoc,fee,mul_comm (X : S),coeff_succ_mul_X] at root
  unfold fixed
  rw [mul_comm (X : S),coeff_succ_mul_X]
  have eq (ts : List (List Bool)) :
      coeff m (ts.map (boardSeries (m+1) m)).sum = coeff m (ts.map F).sum := by
    induction ts with
    | nil => rfl
    | cons z zs ih => simp only [List.map_cons,List.sum_cons,map_add,through_depth F h (m+1) m m (by omega) le_rfl z,ih]
  rw [eq]
  exact root

end RoundTwo.AnimalFinite640

namespace RoundTwo.BoardWords640
open RoundTwo.AnimalTransfer640 RoundTwo.AnimalBoards640

def marks (r : List Nat) := r.map (fun n => decide (0<n))
def allows : List Bool → List Bool → Prop
  | [],[] => True
  | x::xs,y::ys => (y=true → x=true) ∧ allows xs ys
  | _,_ => False

theorem among_subsets (xs ys : List Bool) : ys ∈ subsets xs ↔ allows xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [subsets,allows]
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [subsets,allows]
    | cons y ys => cases x <;> cases y <;> simp [subsets,allows,ih]

lemma allows_length {xs ys : List Bool} (h : allows xs ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [allows]
  | cons x xs ih => cases ys <;> simp_all [allows]

theorem row_member (lim : Nat) (xs : List Bool) (r : List Nat) :
    r ∈ rows lim xs ↔ marks r=xs ∧ ∀ a∈r,a≤lim := by
  induction xs generalizing r with
  | nil => cases r <;> simp [rows,marks]
  | cons x xs ih =>
    cases r with
    | nil => cases x <;> simp [rows,marks]
    | cons a r =>
      cases x with
      | false =>
        simp [rows,marks,List.mem_map,List.cons.injEq] at *
        aesop
      | true =>
        cases a with
        | zero => simp [rows,marks]
        | succ a =>
          constructor
          · intro h
            obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp h
            obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
            have t := (List.cons.inj e).2
            subst u
            have n := (List.cons.inj e).1
            have lt := List.mem_range.mp hj
            obtain ⟨same,bnd⟩ := (ih r).mp hu
            refine ⟨by simpa [marks] using same,?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with he | he
            · omega
            · exact bnd z he
          · rintro ⟨eq,bnd⟩
            have bound := bnd (a+1) (by simp)
            refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨r,?_,rfl⟩⟩
            apply (ih r).mpr
            refine ⟨?_,fun z hz => bnd z (List.mem_cons_of_mem _ hz)⟩
            simpa [marks] using eq

lemma nodup_fibers {A B : Type} {l : List A} (f : A → List B)
    (nd : l.Nodup) (each : ∀ a∈l,(f a).Nodup)
    (sep : ∀ a∈l, ∀ b∈l, ∀ x∈f a,x∈f b → a=b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have n := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append']
    refine ⟨each a (by simp),ih n.2 (fun y hy => each y (by simp [hy]))
      (fun u hu v hv z hz hz' => sep u (by simp [hu]) v (by simp [hv]) z hz hz'),?_⟩
    intro z hz hz'
    obtain ⟨b,hb,hz'⟩ := List.mem_flatMap.mp hz'
    exact n.1 ((sep a (by simp) b (by simp [hb]) z hz hz') ▸ hb)

lemma nd_prepend {A : Type} (a : A) {rs : List (List A)} (h : rs.Nodup) :
    (rs.map (a::·)).Nodup := h.map (fun _ _ e => (List.cons.inj e).2)

theorem subsets_nodup (xs : List Bool) : (subsets xs).Nodup := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases x with
    | false => exact nd_prepend _ ih
    | true =>
      rw [subsets,List.nodup_append']
      refine ⟨nd_prepend _ ih,nd_prepend _ ih,?_⟩
      intro z hz hz'
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hz'
      cases eq

theorem rows_nodup (lim : Nat) (xs : List Bool) : (rows lim xs).Nodup := by
  induction xs with
  | nil => simp [rows]
  | cons f xs ih =>
    cases f with
    | false => exact nd_prepend _ ih
    | true =>
      apply nodup_fibers _ List.nodup_range (fun _ _ => nd_prepend _ ih)
      intro a _ b _ z ha hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,e⟩ := List.mem_map.mp hb
      have eq := (List.cons.inj e).1
      omega

end RoundTwo.BoardWords640

namespace RoundTwo.BoardWords640
open RoundTwo.AnimalTransfer640 RoundTwo.AnimalBoards640

def tails (lim h : Nat) (cap : List Bool) := (subsets cap).flatMap (boards lim h)
def good (lim : Nat) : List Bool → Board → Prop
  | _,[] => True
  | cap,r::rs => allows cap (marks r) ∧ (∀ a∈r,a≤lim) ∧ good lim (children false (marks r)) rs

lemma zero_allowed (xs : List Bool) : allows xs (List.replicate xs.length false) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => simpa [List.replicate_succ,allows] using ih

lemma zero_shape (xs : List Bool) (e : xs.count true=0) : xs=List.replicate xs.length false := by
  rcases split_mask xs with ⟨n,rfl⟩ | ⟨h,t,ds,rfl⟩
  · simp
  · simp [List.count_replicate,mark_count] at e

theorem tail_iff (lim h : Nat) (cap : List Bool) (t : Board) :
    t∈tails lim h cap ↔ t.length=h ∧ good lim cap t := by
  induction h generalizing cap t with
  | zero =>
    constructor
    · intro e
      obtain ⟨xs,_,ht⟩ := List.mem_flatMap.mp e
      dsimp only [boards] at ht
      split at ht
      · simp only [List.mem_singleton] at ht
        subst t
        exact ⟨rfl,trivial⟩
      · simp at ht
    · rintro ⟨len,_⟩
      have ht : t=[] := List.length_eq_zero_iff.mp len
      subst t
      exact List.mem_flatMap.mpr ⟨_,(among_subsets _ _).mpr (zero_allowed cap),by simp [boards,List.count_replicate]⟩
  | succ h ih =>
    constructor
    · intro ht
      obtain ⟨xs,hxs,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨rest,hrest,rfl⟩ := List.mem_map.mp ht
      obtain ⟨eq,bounds⟩ := (row_member _ _ _).mp hr
      subst xs
      have restOk := (ih (children false (marks r)) rest).mp hrest
      exact ⟨by simp [restOk.1],(among_subsets _ _).mp hxs,bounds,restOk.2⟩
    · rintro ⟨len,ok⟩
      cases t with
      | nil => simp at len
      | cons r rest =>
        have tail := (ih (children false (marks r)) rest).mpr ⟨by simpa using len,ok.2.2⟩
        apply List.mem_flatMap.mpr
        refine ⟨marks r,(among_subsets _ _).mpr ok.1,?_⟩
        exact List.mem_flatMap.mpr ⟨r,(row_member _ _ _).mpr ⟨rfl,ok.2.1⟩,List.mem_map.mpr ⟨rest,tail,rfl⟩⟩

lemma common_source (lim h : Nat) (xs ys : List Bool) (eq : xs.length=ys.length) (t : Board)
    (u : t ∈ boards lim h xs) (v : t ∈ boards lim h ys) : xs=ys := by
  cases h with
  | zero =>
    have first (s : List Bool) (e : t∈boards lim 0 s) : s.count true=0 := by
      by_contra ne
      simp [boards,ne] at e
    rw [zero_shape xs (first xs u),eq,← zero_shape ys (first ys v)]
  | succ h =>
    obtain ⟨r,hr,e⟩ := List.mem_flatMap.mp u
    obtain ⟨rest,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨r',hr',e'⟩ := List.mem_flatMap.mp v
    obtain ⟨_,_,e'⟩ := List.mem_map.mp e'
    have eq' := (List.cons.inj e').1
    subst r'
    exact ((row_member _ _ _).mp hr).1.symm.trans ((row_member _ _ _).mp hr').1

lemma tails_nd_from (lim h : Nat) (cap : List Bool) (each : ∀ xs,(boards lim h xs).Nodup) :
    (tails lim h cap).Nodup := by
  apply nodup_fibers _ (subsets_nodup cap) (fun a _ => each a)
  intro a ha b hb t ta tb
  have eq := (allows_length ((among_subsets _ _).mp ha)).trans (allows_length ((among_subsets _ _).mp hb)).symm
  exact common_source lim h a b eq t ta tb

theorem boards_nd (lim h : Nat) (xs : List Bool) : (boards lim h xs).Nodup := by
  induction h generalizing xs with
  | zero => by_cases h : xs.count true=0 <;> simp [boards,h]
  | succ h ih =>
    apply nodup_fibers _ (rows_nodup _ _) (fun r _ => nd_prepend r (tails_nd_from _ _ _ ih))
    intro r _ r' _ t ht ht'
    obtain ⟨rest,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_,e⟩ := List.mem_map.mp ht'
    exact (List.cons.inj e).1.symm

theorem tails_nd (lim h : Nat) (cap : List Bool) : (tails lim h cap).Nodup :=
  tails_nd_from _ _ _ (boards_nd lim h)

end RoundTwo.BoardWords640

namespace RoundTwo.BoardCount640
open PowerSeries RoundTwo.AnimalTransfer640 RoundTwo.AnimalBoards640 RoundTwo.BoardWords640
open RoundTwo.AnimalFinite640
open RoundTwo.AnimalSeries640 (S)

def fixedWords (lim h : Nat) := (tails lim h (children false [true])).map (([1] : List Nat)::·)
def chosen (m : Nat) : Finset Board :=
  ((fixedWords (m+1) m).filter (fun t => decide (mass t=m+1))).toFinset

theorem fixed_poly (lim h : Nat) :
    ((fixedWords lim h).map (fun t => (X : S)^mass t)).sum = fixed lim h := by
  unfold fixedWords fixed
  simp only [List.map_map,Function.comp_def,mass,List.map_cons,List.sum_cons,List.sum_nil,Nat.add_zero,pow_add,pow_one]
  rw [mul_sum]
  congr 1
  unfold tails
  exact group_flat _ _ _

lemma count_poly (l : List Board) (n : Nat) :
    coeff n (l.map (fun t => (X : S)^mass t)).sum =
      ((l.filter (fun t => decide (mass t=n))).length : ℚ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,map_add,coeff_X_pow,ih]
    by_cases eq : mass x=n
    · simp [eq,add_comm]
    · simp [eq,Ne.symm eq]

theorem chosen_coeff (m : Nat) : coeff (m+1) (fixed (m+1) m) = ((chosen m).card : ℚ) := by
  rw [← fixed_poly,count_poly]
  have nd := (nd_prepend ([1] : List Nat) (tails_nd (m+1) m (children false [true]))).filter
    (fun t => decide (mass t=m+1))
  unfold chosen fixedWords
  rw [List.toFinset_card_of_nodup nd]

theorem chosen_spec (m : Nat) (t : Board) :
    t∈chosen m ↔ (∃ rs,t=[1]::rs) ∧ t.length=m+1 ∧ good (m+1) [true] t ∧ mass t=m+1 := by
  simp only [chosen,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,fixedWords,List.mem_map]
  constructor
  · rintro ⟨⟨rs,hm,rfl⟩,size⟩
    obtain ⟨len,tail⟩ := (tail_iff _ _ _ _).mp hm
    exact ⟨⟨rs,rfl⟩,by simp [len],⟨by simp [allows,marks],by simp,tail⟩,size⟩
  · rintro ⟨⟨rs,rfl⟩,len,ok,size⟩
    exact ⟨⟨rs,(tail_iff _ _ _ _).mpr ⟨by simpa using len,ok.2.2⟩,rfl⟩,size⟩

theorem chosen_formula (m : Nat) :
    2*(chosen m).card+(2*m).choose m =
      (2*(m+1)).choose (m+1)+(if m=0 then 1 else 0) := by
  have eq := finite_target m
  rw [chosen_coeff] at eq
  by_cases zero : m=0
  · subst m
    norm_num [Nat.centralBinom] at eq ⊢
    have n : 2*(chosen 0).card+1=3 := by exact_mod_cast eq
    omega
  · simp only [if_neg zero,add_zero,Nat.centralBinom] at eq ⊢
    exact_mod_cast eq

end RoundTwo.BoardCount640

namespace RoundTwo.BoardPack640
open RoundTwo.AnimalBoards640

lemma entry_of_lt (r : List Nat) {i : Nat} (hi : i<r.length) :
    entry r i=r[i] := by simp [entry,List.getD,hi]
lemma zero_outside (r : List Nat) {i : Nat} (hi : r.length ≤ i) : entry r i=0 := by
  simp [entry,List.getD,List.getElem?_eq_none hi]

theorem positive_inside {t : Words} {w : Nat} (wideh : wide w t) (i k : Nat)
    (pos : 0<value t i k) : i<t.length ∧ k<w+i := by
  induction t generalizing w i with
  | nil => simp [value,entry] at pos
  | cons r rs ih =>
    cases i with
    | zero =>
      change 0<entry r k at pos
      have len := wideh.1
      have small : k<r.length := by
        by_contra! bad
        rw [zero_outside r bad] at pos
        omega
      simp [len] at small
      exact ⟨by simp,by omega⟩
    | succ i =>
      have b := ih wideh.2 i pos
      simp only [List.length_cons]
      omega

lemma wide_ext (w : Nat) (u v : Words) (hu : wide w u) (hv : wide w v)
    (len : u.length=v.length) (eq : ∀ i k,value u i k=value v i k) : u=v := by
  induction u generalizing w v with
  | nil => cases v <;> simp_all
  | cons r rs ih =>
    cases v with
    | nil => simp at len
    | cons r' rs' =>
      have lens : r.length=r'.length := hu.1.trans hv.1.symm
      have er : r=r' := by
        apply List.ext_getElem lens
        intro k l l'
        have h := eq 0 k
        change entry r k = entry r' k at h
        simpa only [entry_of_lt r l,entry_of_lt r' l'] using h
      have tail := ih (w+1) rs' hu.2 hv.2 (by simpa using len) (fun i k => eq (i+1) k)
      exact congrArg₂ List.cons er tail

lemma card_row (d k : Nat) (r : List Nat) : (rowPack d k r).card=r.sum := by
  induction r generalizing k with
  | nil => rfl
  | cons x xs ih => simp [rowPack,ih]

lemma card_pack (d : Nat) (t : Words) : (pack d t).card=mass t := by
  induction t generalizing d with
  | nil => rfl
  | cons r rs ih => simp [pack,card_row,ih,mass]

lemma count_at (t : Words) (d k : Nat) : (pack 0 t).count (d,k)=value t d k := by
  simpa using pack_cell 0 d k t

theorem pack_inj (w : Nat) (u v : Words) (hu : wide w u) (hv : wide w v)
    (len : u.length=v.length) (eq : pack 0 u=pack 0 v) : u=v := by
  apply wide_ext w u v hu hv len
  intro i k
  rw [← count_at,← count_at,eq]

theorem pack_read (s : Grid) (n : Nat) (inside : ∀ v∈s,v.1<n ∧ v.2≤v.1) :
    pack 0 (readRows s 0 1 n)=s := by
  apply Multiset.ext.mpr
  rintro ⟨d,k⟩
  rw [count_at,read_cell,Nat.zero_add]
  by_cases e : d<n ∧ k<1+d
  · rw [if_pos e]
  · rw [if_neg e]
    symm
    apply Multiset.count_eq_zero.mpr
    intro h
    have z := inside (d,k) h
    apply e
    exact ⟨z.1,by have := z.2; dsimp at *; omega⟩

end RoundTwo.BoardPack640

namespace RoundTwo.BoardLocal640
open RoundTwo.AnimalTransfer640 RoundTwo.BoardWords640 RoundTwo.BoardPack640

def bit (xs : List Bool) (n : Nat) := xs.getD n false
def prev (r : List Nat) (k : Nat) := 0<entry r k ∨ ∃ j,k=j+1 ∧ 0<entry r j
def prior (t : Words) (i k : Nat) := 0<value t i k ∨ ∃ j,k=j+1 ∧ 0<value t i j

lemma bit_marks (r : List Nat) (k : Nat) : bit (marks r) k = decide (0<entry r k) := by
  induction r generalizing k with
  | nil => simp [bit,marks,entry]
  | cons a r ih => cases k with
    | zero => rfl
    | succ k => exact ih k

lemma child_head (p : Bool) (xs : List Bool) :
    bit (children p xs) 0 = (p || bit xs 0) := by cases xs <;> cases p <;> rfl

lemma child_succ (p : Bool) (xs : List Bool) (k : Nat) :
    bit (children p xs) (k+1) = (bit xs k || bit xs (k+1)) := by
  induction xs generalizing p k with
  | nil => cases k <;> simp [children,bit,List.getD]
  | cons x xs ih =>
    cases k with
    | zero => exact child_head x xs
    | succ k => exact ih x k

lemma child_pos (r : List Nat) (k : Nat) : bit (children false (marks r)) k=true ↔ prev r k := by
  cases k with
  | zero => simp [child_head,bit_marks,prev]
  | succ k =>
    rw [child_succ,bit_marks,bit_marks]
    simp [prev,or_comm]

lemma child_length (p : Bool) (xs : List Bool) : (children p xs).length=xs.length+1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [children,ih]

lemma allows_iff (cap xs : List Bool) :
    allows cap xs ↔ xs.length=cap.length ∧ ∀ k,bit xs k=true → bit cap k=true := by
  induction cap generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [allows]
    | cons x xs => simp [allows]
  | cons c cap ih =>
    cases xs with
    | nil => simp [allows]
    | cons x xs =>
      constructor
      · intro h
        obtain ⟨len,all⟩ := (ih xs).mp h.2
        refine ⟨by simp [len],?_⟩
        intro k
        cases k with
        | zero => exact h.1
        | succ k => exact all k
      · rintro ⟨len,all⟩
        exact ⟨all 0,(ih xs).mpr ⟨by simpa using len,fun k => all (k+1)⟩⟩

def localRule (lim : Nat) (cap : List Bool) (t : Words) :=
  wide cap.length t ∧ (∀ i k,value t i k≤lim) ∧
  (∀ k,0<value t 0 k → bit cap k=true) ∧
  ∀ i k,0<value t (i+1) k → prior t i k

lemma entry_bounds (r : List Nat) (lim : Nat) : (∀ a∈r,a≤lim) ↔ ∀ k,entry r k≤lim := by
  induction r with
  | nil => simp [entry]
  | cons a r ih =>
    constructor
    · intro h k
      cases k with
      | zero => exact h a List.mem_cons_self
      | succ k => exact ih.mp (fun z hz => h z (List.mem_cons_of_mem _ hz)) k
    · intro h z hz
      rcases List.mem_cons.mp hz with eq | m
      · exact eq ▸ h 0
      · exact ih.mpr (fun k => h (k+1)) z m

theorem good_local (lim : Nat) (cap : List Bool) (t : Words) : good lim cap t ↔ localRule lim cap t := by
  induction t generalizing cap with
  | nil => simp [good,localRule,wide,value,entry]
  | cons r rs ih =>
    let child := children false (marks r)
    have size : child.length=r.length+1 := by simp [child,child_length,marks]
    constructor
    · rintro ⟨ok,bound,rest⟩
      obtain ⟨len,head⟩ := (allows_iff _ _).mp ok
      have len' : r.length=cap.length := by simpa [marks] using len
      obtain ⟨w,b,top,more⟩ := (ih child).mp rest
      refine ⟨⟨len',by simpa [size,len'] using w⟩,?_,?_,?_⟩
      · intro i k
        cases i with
        | zero => exact (entry_bounds _ _).mp bound k
        | succ i => exact b i k
      · intro k pos
        exact head k ((bit_marks _ _).trans (decide_eq_true pos))
      · intro i k pos
        cases i with
        | zero => exact (child_pos r k).mp (top k pos)
        | succ i => exact more i k pos
    · rintro ⟨⟨len,w⟩,b,top,more⟩
      refine ⟨(allows_iff _ _).mpr ⟨by simpa [marks] using len,?_⟩,
        (entry_bounds _ _).mpr (b 0),(ih child).mpr ⟨by simpa [size,len] using w,fun i k => b (i+1) k,?_,?_⟩⟩
      · intro k pos
        rw [bit_marks,decide_eq_true_eq] at pos
        exact top k pos
      · intro k pos
        exact (child_pos r k).mpr (more 0 k pos)
      · intro i k pos
        exact more (i+1) k pos

end RoundTwo.BoardLocal640

namespace RoundTwo.FinalCheckpoint640
open RoundTwo.AnimalBoards640 RoundTwo.BoardPack640 RoundTwo.BoardLocal640 RoundTwo.BoardCount640
open RoundTwo.BoardWords640 RoundTwo.GridBags640

theorem pack_valid (m : Nat) (t : Board) (ht : t∈chosen m) : valid (m+1) (pack 0 t) := by
  obtain ⟨head,len,ok,size⟩ := (chosen_spec m t).mp ht
  have localOk := (good_local _ _ _).mp ok
  refine ⟨(card_pack 0 t).trans size,?_,?_⟩
  · obtain ⟨rs,rfl⟩ := head
    rw [count_at]
    rfl
  · rintro ⟨d,k⟩ hv
    have pos := Multiset.count_pos.mpr hv
    rw [count_at] at pos
    have bounds := positive_inside localOk.1 d k pos
    change d<t.length ∧ k<1+d at bounds
    refine ⟨by omega,by omega,?_⟩
    intro nz
    cases d with
    | zero => exact False.elim (nz rfl)
    | succ d =>
      obtain hp | ⟨j,eq,hp⟩ := localOk.2.2.2 d k pos
      · refine ⟨(d,k),Multiset.count_pos.mp ?_,⟨rfl,Or.inl rfl⟩⟩
        rwa [count_at]
      · refine ⟨(d,j),Multiset.count_pos.mp ?_,⟨rfl,Or.inr eq⟩⟩
        rwa [count_at]

theorem read_valid (m : Nat) (s : Grid) (hs : valid (m+1) s) : readRows s 0 1 (m+1)∈chosen m := by
  let t := readRows s 0 1 (m+1)
  have wt := read_wide s 0 1 (m+1)
  have eq : pack 0 t=s := pack_read _ _ (fun v hv => ⟨(hs.2.2 v hv).2.1,(hs.2.2 v hv).1⟩)
  have val (i k : Nat) : value t i k = s.count (i,k) := by rw [← count_at,eq]
  have head : rowValues s 0 1=[1] := by simp [rowValues,List.ofFn_succ,hs.2.1]
  apply (chosen_spec m t).mpr
  refine ⟨⟨readRows s 1 2 m,?_⟩,wt.2,(good_local _ _ _).mpr ⟨wt.1,?_,?_,?_⟩,?_⟩
  · change rowValues s 0 1 :: _ = _
    rw [head]
  · intro i k
    rw [val,← hs.1]
    exact Multiset.count_le_card ..
  · intro k pos
    have inside := positive_inside wt.1 0 k pos
    have z : k=0 := by omega
    subst k
    rfl
  · intro i k pos
    have hv := Multiset.count_pos.mp ((val (i+1) k) ▸ pos)
    obtain ⟨⟨d,j⟩,hu,edge⟩ := (hs.2.2 (i+1,k) hv).2.2 (by simp)
    obtain ⟨di,next⟩ := edge
    change i+1=d+1 at di
    have e : d=i := by omega
    subst d
    have parentPos : 0<value t i j := (val i j) ▸ Multiset.count_pos.mpr hu
    rcases next with l | r
    · change k=j at l
      exact Or.inl (l.symm ▸ parentPos)
    · exact Or.inr ⟨j,r,parentPos⟩
  · rw [← card_pack 0 t,eq,hs.1]

theorem counts (m : Nat) : (chosen m).card=(grids m).card := by
  apply Finset.card_bij' (fun t _ => pack 0 t) (fun s _ => readRows s 0 1 (m+1))
  · intro t ht
    exact (grids_iff _).mpr (pack_valid m t ht)
  · intro s hs
    exact read_valid m s ((grids_iff _).mp hs)
  · intro t ht
    have validt := pack_valid m t ht
    obtain ⟨_,len,ok,_⟩ := (chosen_spec m _).mp ht
    have bound := read_wide (pack 0 t) 0 1 (m+1)
    apply pack_inj 1 _ _ bound.1 ((good_local _ _ _).mp ok).1 (bound.2.trans len.symm)
    exact pack_read _ _ (fun v hv => ⟨(validt.2.2 v hv).2.1,(validt.2.2 v hv).1⟩)
  · intro s hs
    have validS := (grids_iff _).mp hs
    exact pack_read _ _ (fun v hv => ⟨(validS.2.2 v hv).2.1,(validS.2.2 v hv).1⟩)

theorem posted_all (m : Nat) : RoundTwo.PostedCheckpoint640.claim m := by
  apply (RoundTwo.AnimalBag640.equivalent m).mpr
  rw [← grids_card,← counts]
  exact chosen_formula m

end RoundTwo.FinalCheckpoint640

end PEqualNP.Outside.L_pcx_640

theorem PEqualNP.Outside.L_pcx_640 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ m : ℕ,
    let N := m+1
    let V := Fin (m+1)
    let offset := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
      ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
    let Q := Fin (2*N+1) × Fin (2*N+1) × Fin (3*N*N+1)
    let J := fun (h : V → Fin (2*N+1)) (v : V) => ((h v).val : ℤ) - (N : ℤ)
    let table := fun (c : SimpleGraph V × (V → Fin (2*N+1))) (q : Q) =>
      decide (∃ u : List (V × Bool), u.length ≤ q.2.2.val ∧
        (∀ j ≤ u.length, ∀ v z, c.1.Adj v z →
          (J c.2 v + 2 * offset u j v) % 3 ≠ (J c.2 z + 2 * offset u j z) % 3) ∧
        (∃ j ≤ u.length, (q.1.val : ℤ) - (N : ℤ) ≤ offset u j 0) ∧
        offset u u.length 0 ≤ -((q.2.1.val : ℤ) - (N : ℤ)))
    let hosts := (Finset.univ : Finset (SimpleGraph V × (V → Fin (2*N+1)))).filter (fun c =>
      c.1.Connected ∧ J c.2 0 = 0 ∧
      (∀ v z, c.1.Adj v z → |J c.2 v - J c.2 z| = 1))
    2 * (hosts.image table).card + (2*m).choose m =
      (2*N).choose N + (if m = 0 then 1 else 0)) := by
  intro m
  exact PEqualNP.Outside.L_pcx_640.RoundTwo.FinalCheckpoint640.posted_all m
