import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_pcx_635_aux
-- The directed distance and signed word construction is due to flixen5, L-lib-2344, PR 66044.

namespace King633
def initD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then
    (if ((f u).val + 1) % 3 = (f v).val then 0 else 1) else n + 1

def fwStep {n : ℕ} (D : Fin n → Fin n → ℕ) (j : Fin n) : Fin n → Fin n → ℕ :=
  fun u v => min (D u v) (D u j + D j v)

def distD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) : Fin n → Fin n → ℕ :=
  (List.finRange n).foldl fwStep (initD n G f)

def offsetL (r : ℕ) (w : List (Fin r × Bool)) (t : ℕ) (v : Fin r) : ℤ :=
  ((w.take t).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

theorem fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

theorem distD_le_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : distD n G f u v ≤ initD n G f u v :=
  fwFold_le _ _ _ _

theorem distD_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u : Fin n) : distD n G f u u = 0 := by
  have h := distD_le_init G f u u
  simp only [initD, ↓reduceIte] at h
  omega

theorem fwStep_preserves_tri {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hdiag : ∀ u, D u u = 0) (j : Fin n) :
    (∀ u, fwStep D j u u = 0) ∧
    (∀ a b, fwStep D j a b ≤ fwStep D j a j + fwStep D j j b) ∧
    (∀ i, (∀ a b, D a b ≤ D a i + D i b) → ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have h := hdiag u
    dsimp only [fwStep]
    omega
  · intro a b
    have hjj := hdiag j
    dsimp only [fwStep]
    omega
  · intro i hi a b
    have h1 := hi a b
    have h2 := hi a j
    have h3 := hi j b
    dsimp only [fwStep]
    omega

theorem fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
    (S : List (Fin n)) (hdiag : ∀ u, D u u = 0)
    (hS : ∀ i ∈ S, ∀ a b, D a b ≤ D a i + D i b) :
    ∀ i ∈ S ++ L, ∀ a b, (L.foldl fwStep D) a b ≤ (L.foldl fwStep D) a i + (L.foldl fwStep D) i b := by
  induction L generalizing D S with
  | nil => simpa using hS
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdiag', hj, hpres⟩ := fwStep_preserves_tri hdiag j
    have hS' : ∀ i ∈ S ++ [j], ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hpres i (hS i hi)
      · exact hj
    intro i hi a b
    have hi' : i ∈ (S ++ [j]) ++ rest := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hi ⊢
      tauto
    exact ih (fwStep D j) (S ++ [j]) hdiag' hS' i hi' a b

theorem distD_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u z v : Fin n) :
    distD n G f u v ≤ distD n G f u z + distD n G f z v := by
  have hdiag : ∀ a, initD n G f a a = 0 := fun a => by simp [initD]
  exact fwFold_tri (List.finRange n) (initD n G f) [] hdiag (by simp) z
    (by simp [List.mem_finRange]) u v

theorem offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

theorem offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

theorem offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

theorem offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

theorem offsetL_sub {r : ℕ} (u : List (Fin r × Bool)) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (v : Fin r) :
    offsetL r u s₂ v - offsetL r u s₁ v =
      offsetL r ((u.drop s₁).take (s₂ - s₁)) ((u.drop s₁).take (s₂ - s₁)).length v := by
  have htake : u.take s₂ = u.take s₁ ++ (u.drop s₁).take (s₂ - s₁) := by
    have := List.take_add (l := u) (i := s₁) (j := s₂ - s₁)
    rw [Nat.add_sub_of_le h12] at this
    exact this
  unfold offsetL
  rw [htake, List.map_append, List.sum_append, List.take_length]
  omega

theorem sum_finRange_natAbs_le_length {n : ℕ} (L : List (Fin n × Bool)) :
    ((List.finRange n).map (fun v => (offsetL n L L.length v).natAbs)).sum ≤ L.length := by
  induction L with
  | nil =>
    have : ∀ v ∈ List.finRange n, (offsetL n [] 0 v).natAbs = 0 := fun v _ => by simp [offsetL]
    simp [offsetL]
  | cons e rest ih =>
    have hstep : ∀ v : Fin n,
        (offsetL n (e :: rest) (e :: rest).length v).natAbs ≤
        (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0) := by
      intro v
      unfold offsetL
      simp only [List.take_length, List.map_cons, List.sum_cons]
      split_ifs <;> omega
    have hsum_le : ((List.finRange n).map (fun v => (offsetL n (e :: rest) (e :: rest).length v).natAbs)).sum ≤
        ((List.finRange n).map (fun v => (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0))).sum := by
      clear ih
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons]
        have := hstep v
        omega
    have hsplit : ∀ (M : List (Fin n)) (f1 f2 : Fin n → ℕ),
        (M.map (fun v => f1 v + f2 v)).sum = (M.map f1).sum + (M.map f2).sum := by
      intro M f1 f2
      induction M with
      | nil => simp
      | cons v vs ihv => simp only [List.map_cons, List.sum_cons, ihv]; omega
    have hind : ((List.finRange n).map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 1 := by
      have hmem : e.1 ∈ List.finRange n := List.mem_finRange e.1
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
      rw [heq] at hnd ⊢
      rw [List.nodup_append] at hnd
      have h1 : ∀ v ∈ l₁, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : v ≠ e.1 := fun h => hnd.2.2 v hv e.1 (by simp) h
        simp [hne.symm]
      have h2 : ∀ v ∈ l₂, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : e.1 ≠ v := fun h => by
          have hnd2 := (List.nodup_cons.mp hnd.2.1).1
          rw [← h] at hv
          exact hnd2 hv
        simp [hne]
      have hzero : ∀ (M : List (Fin n)), (∀ v ∈ M, (if e.1 = v then (1 : ℕ) else 0) = 0) →
          (M.map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 0 := by
        intro M hM
        induction M with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, hM x (by simp), zero_add]
          exact ihx (fun y hy => hM y (by simp [hy]))
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hzero l₁ h1, hzero l₂ h2]
      simp
    rw [hsplit, hind] at hsum_le
    exact le_trans hsum_le (by simp only [List.length_cons]; omega)

def heightColor {n : ℕ} (H : Fin n → ℤ) (v : Fin n) : Fin 3 :=
  ⟨((H v) % 3).toNat, by omega⟩

theorem edgeInitHeight {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    {a b : Fin n} (he : G.Adj a b) :
    2 * (initD n G (heightColor H) a b : ℤ) = 1 + H a - H b := by
  have h := hH a b he
  rw [abs_eq (by omega)] at h
  have hn := G.ne_of_adj he
  simp only [initD, hn, he, ↓reduceIte]
  split <;> rename_i hh <;> change _ at hh
  all_goals dsimp [heightColor] at hh
  all_goals rcases h with h | h <;> omega

theorem heightDiffWalk {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ v z, G.Adj v z → |H v - H z| = 1) {a b : Fin n}
    (p : G.Walk a b) : H a - H b ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w he p ih =>
    have h := hH u v he
    have := le_abs_self (H u - H v)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem heightDistance {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (a b : Fin n) :
    2 * (distD n G (heightColor H) a b : ℤ) = (G.dist a b : ℤ) + H a - H b := by
  let f := heightColor H
  have hinit : ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (initD n G f i j : ℤ) := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [initD]
    by_cases he : G.Adj i j
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr he]
      exact le_of_eq (edgeInitHeight hH he).symm
    obtain ⟨p, hp, hl⟩ := cg.exists_path_of_dist i j
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
    have hsign := heightDiffWalk hH p
    simp only [initD, hij, he, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    omega
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℕ),
      (∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (D i j : ℤ)) →
      ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * ((L.foldl fwStep D) i j : ℤ) := by
    intro L
    induction L with
    | nil => intro D h; exact h
    | cons t r ih =>
      intro D h
      apply ih
      intro i j
      have h1 := h i j
      have h2 := h i t
      have h3 := h t j
      have ht : G.dist i j ≤ G.dist i t + G.dist t j := cg.dist_triangle
      simp only [fwStep]
      omega
  have lower := hfold (List.finRange n) (initD n G f) hinit a b
  have hw : ∀ {i j} (p : G.Walk i j), 2 * (distD n G f i j : ℤ) ≤ (p.length : ℤ) + H i - H j := by
    intro i j p
    induction p with
    | nil => simp [distD_self]
    | @cons x y z he rest ih =>
      have htri := distD_tri G f x y z
      have hnear := distD_le_init G f x y
      have heq : 2 * (initD n G f x y : ℤ) = 1 + H x - H y := edgeInitHeight hH he
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨pp, hlen⟩ := cg.exists_walk_length_eq_dist a b
  have upper := hw pp
  rw [hlen] at upper
  change (G.dist a b : ℤ) + H a - H b ≤ 2 * (distD n G f a b : ℤ) at lower
  exact le_antisymm upper lower
def legal {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (u : List (Fin n × Bool)) : Prop :=
  ∀ j ≤ u.length, ∀ v z, G.Adj v z →
    (H v + 2 * offsetL n u j v) % 3 ≠ (H z + 2 * offsetL n u j z) % 3

def checkpoint {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (s t : Fin (k+1) → ℤ) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧
    ∃ j ≤ u.length, ∀ i, s i ≤ offsetL n u j (p i) ∧ offsetL n u u.length (p i) ≤ -(t i)

end King633

namespace King633

abbrev Sig (k : ℕ) := (Fin (k+1) → ℕ) × (Fin (k+1) → ℕ)

noncomputable def label {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (v : Fin n) : Sig k :=
  (fun i => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat,
   fun i => (((G.dist (p i) v : ℤ) - H v + H (p i)) / 2).toNat)

theorem label_eq_dir {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (p : Fin (k+1) → Fin n) (cg : G.Connected) {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) (i : Fin (k+1)) :
    (label G p H v).1 i = distD n G (heightColor H) v (p i) ∧
    (label G p H v).2 i = distD n G (heightColor H) (p i) v := by
  have hl := heightDistance cg hH v (p i)
  have hr := heightDistance cg hH (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at hl
  dsimp [label]
  constructor <;> omega

end King633

namespace King633
end King633

namespace K633

end K633

namespace King633

end King633
namespace K633
noncomputable section

variable {k n : Nat}
abbrev P (k : Nat) := Fin (k+1)
def peak (s : P k → Int) (a : P k → Nat) : Int :=
  Finset.univ.sup' Finset.univ_nonempty fun i => s i - a i
def piece (x y : Int) : Int := max 0 x + max 0 (max 0 x + y)
def cost (a b : Fin n → P k → Nat) (s t : P k → Int) : Int :=
  ∑ v, piece (peak s (a v)) (peak t (b v))
def down (s : P k → Int) : P k → Int := fun i => s i-1

theorem peak_le {s : P k → Int} {a : P k → Nat} {j : Int} :
    peak s a ≤ j ↔ ∀ i, s i - a i ≤ j := by
  simp [peak,Finset.sup'_le_iff]
theorem in_peak (s : P k → Int) (a : P k → Nat) (i : P k) :
    s i - a i ≤ peak s a := Finset.le_sup' (fun j => s j - (a j : Int)) (Finset.mem_univ i)
theorem peak_down (s : P k → Int) (a : P k → Nat) : peak (down s) a = peak s a-1 := by
  apply le_antisymm
  · apply peak_le.mpr
    intro i
    have := in_peak s a i
    dsimp [down]; omega
  · have : peak s a ≤ peak (down s) a + 1 := by
      apply peak_le.mpr
      intro i
      have := in_peak (down s) a i
      dsimp [down] at this; omega
    omega

theorem joint_formula (M x y z : Int) (hm : 0 ≤ M) (hx : x ≤ M) (hz : z ≤ -M) :
    (if x ≤ 0 ∧ y ≤ 0 then (1:Int) else 0) =
    1 - 2*(piece x z - piece (x-1) z) + piece x (y-1) - piece (x-1) y := by
  unfold piece
  split <;> omega

theorem joint_sum {k n M : Nat} (a b : Fin n → P k → Nat) (s t : P k → Int)
    (hs : ∀ i, s i ≤ (M:Int)) :
    (∑ v, if (∀ i, s i ≤ a v i) ∧ (∀ i, t i ≤ b v i) then (1:Int) else 0) =
    n - 2*(cost a b s (fun _ => -(M:Int)) - cost a b (down s) (fun _ => -(M:Int))) +
      cost a b s (down t) - cost a b (down s) t := by
  classical
  calc
    _ = ∑ v, (if peak s (a v) ≤ 0 ∧ peak t (b v) ≤ 0 then (1:Int) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [peak_le, sub_nonpos]
    _ = ∑ v, (1-2*(piece (peak s (a v)) (peak (fun _ => -(M:Int)) (b v)) -
        piece (peak (down s) (a v)) (peak (fun _ => -(M:Int)) (b v))) +
        piece (peak s (a v)) (peak (down t) (b v)) -
        piece (peak (down s) (a v)) (peak t (b v))) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [peak_down]
      apply joint_formula (M:Int) _ _ _ (by omega)
      · apply peak_le.mpr; intro i; have := hs i; omega
      · apply peak_le.mpr; intro i; omega
    _ = _ := by
      simp [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem measure_n {k n M : Nat} (a b : Fin n → P k → Nat)
    (hb : ∀ v i, b v i < M) :
    cost a b (fun _ => 0) (fun _ => (M:Int)) -
      cost a b (fun _ => 0) (fun _ => (M:Int)-1) = n := by
  classical
  unfold cost
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _v : Fin n, (1:Int) := by
      apply Finset.sum_congr rfl
      intro v _
      have hx : peak (fun _ : P k => (0:Int)) (a v) ≤ 0 :=
        peak_le.mpr (fun i => by simp)
      have hy := in_peak (fun _ : P k => (M:Int)) (b v) 0
      have hz : peak (fun _ : P k => (M:Int)-1) (b v) =
          peak (fun _ : P k => (M:Int)) (b v)-1 := peak_down _ _
      have hb' := hb v 0
      rw [hz]; unfold piece; omega
    _ = n := by simp

theorem bounds_cost {k n M : Nat} (a b : Fin n → P k → Nat)
    (hn : n ≤ M) (s t : P k → Int) (h : ∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) :
    0 ≤ cost a b s t ∧ cost a b s t ≤ 3*(M:Int)*M := by
  classical
  have hu (v) : peak s (a v) ≤ M := peak_le.mpr (fun i => by have := (abs_le.mp (h i).1).2; omega)
  have ht (v) : peak t (b v) ≤ M := peak_le.mpr (fun i => by have := (abs_le.mp (h i).2).2; omega)
  constructor
  · apply Finset.sum_nonneg; intro x _; unfold piece; omega
  · calc
      _ ≤ ∑ _v : Fin n, 3 * (M:Int) := by
        apply Finset.sum_le_sum
        intro v _
        have h1 := hu v; have h2 := ht v; unfold piece; omega
      _ = (n:Int) * (3*M) := by simp
      _ ≤ 3*(M:Int)*M := by exact_mod_cast (by nlinarith : n*(3*M) ≤ 3*M*M)

def both {α : Type*} (a b : α → P k → Nat) (v : α) : P k ⊕ P k → Nat :=
  Sum.elim (a v) (b v)

theorem count_univ {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] :
    ((List.finRange n).countP (fun i => decide (Q i)) : Int) =
    ∑ v, if Q v then (1:Int) else 0 := by
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (List.nodup_finRange _)]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons v l ih =>
    by_cases hv : Q v <;> simp [List.countP_cons,hv,ih] <;> omega

end
end K633

namespace PositiveHeight

def proper {V : Type} (E : V → V → Prop) (A : V → Int) : Prop :=
  ∀ v w, E v w → |A v - A w| = 1

def count {V : Type} [Fintype V] (A B : V → Int) : Nat :=
  ∑ v, ((B v-A v)/2).toNat

theorem reach {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (esymm : ∀ v w, E v w → E w v) (B : V → Int) (pB : proper E B)
    (A : V → Int) (pA : proper E A) (hab : ∀ v, A v ≤ B v)
    (hp : ∀ v, A v % 2 = B v % 2) :
    ∃ f : Nat → V → Int, f 0 = A ∧ f (count A B) = B ∧
      (∀ j, proper E (f j) ∧ ∀ v, A v ≤ f j v ∧ f j v ≤ B v) ∧
      ∀ j < count A B, ∃ v, f (j+1) v = f j v + 2 ∧ ∀ w, w ≠ v → f (j+1) w = f j w := by
  classical
  generalize hn : count A B = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases eq : A = B
    · subst A
      have hn0 : n = 0 := by simpa [count] using hn.symm
      subst n
      exact ⟨fun _ => B,rfl,rfl,fun _ => ⟨pB,fun _ => ⟨le_rfl,le_rfl⟩⟩,by omega⟩
    · let S := Finset.univ.filter fun v => A v < B v
      have hS : S.Nonempty := by
        by_contra hnS
        apply eq
        funext v
        have := hab v
        have h := fun (hh : A v < B v) =>
          hnS ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ v,hh⟩⟩
        exact le_antisymm (hab v) (le_of_not_gt h)
      obtain ⟨v,hv,hmin⟩ := S.exists_min_image A hS
      have hstrict := (Finset.mem_filter.mp hv).2
      have hgap : A v + 2 ≤ B v := by have := hp v; omega
      have hnbr (z : V) (hz : E v z) : A z = A v+1 := by
        have h₁ := pA v z hz
        have h₂ := pB v z hz
        by_contra bad
        have az : A z = A v-1 := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₁; omega
        have bz : A z < B z := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₂; omega
        have hminz := hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,bz⟩)
        omega
      let A' := Function.update A v (A v+2)
      have ne' (z : V) (hz : z ≠ v) : A' z = A z := Function.update_of_ne hz ..
      have ev : A' v = A v+2 := Function.update_self ..
      have proper' : proper E A' := by
        intro x y e
        by_cases xv : x = v
        · subst x
          have h := hnbr y e
          by_cases yv : y = v
          · subst y; omega
          rw [ev,ne' y yv,h,abs_of_nonneg (by omega)]; omega
        · by_cases yv : y = v
          · subst y
            have h := hnbr x (esymm x v e)
            rw [ev,ne' x xv,h,abs_of_nonpos (by omega)]; omega
          · rw [ne' x xv,ne' y yv]; exact pA x y e
      have between : ∀ z, A z ≤ A' z ∧ A' z ≤ B z := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; omega
        · rw [ne' z zv]; exact ⟨le_rfl,hab z⟩
      have hp' : ∀ z, A' z % 2 = B z % 2 := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; have := hp v; omega
        · rw [ne' z zv]; exact hp z
      have hcnt : count A' B + 1 = count A B := by
        unfold count
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
            ← Finset.sum_erase_add _ (fun z => ((B z-A z)/2).toNat) (Finset.mem_univ v)]
        have heq : ∀ z ∈ Finset.univ.erase v, ((B z-A' z)/2).toNat = ((B z-A z)/2).toNat := by
          intro z hz; rw [ne' z (Finset.mem_erase.mp hz).1]
        rw [Finset.sum_congr rfl heq,ev]; omega
      obtain ⟨g,hg0,hgB,hgood,hstep⟩ := ih (count A' B) (by omega) A'
        proper' (fun z => (between z).2) hp' rfl
      refine ⟨fun j => Nat.casesOn j A g,rfl,?_,?_,?_⟩
      · have he : n = count A' B + 1 := by omega
        rw [he]; exact hgB
      · intro j; cases j with
        | zero => exact ⟨pA,fun z => ⟨le_rfl,hab z⟩⟩
        | succ j => exact ⟨(hgood j).1,fun z => ⟨(between z).1.trans ((hgood j).2 z).1,((hgood j).2 z).2⟩⟩
      · intro j hj; cases j with
        | zero => exact ⟨v,by change g 0 v = A v + 2; rw [hg0]; exact ev,
                           fun z hz => by change g 0 z = A z; rw [hg0]; exact ne' z hz⟩
        | succ j => exact hstep j (by omega)

end PositiveHeight
namespace King633

theorem wordOfPath {n N : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (f : Nat → Fin n → Int) (d : Bool) (f0 : f 0=A) (fN : f N=B)
    (hp : ∀ j ≤ N, PositiveHeight.proper G.Adj (f j))
    (hs : ∀ j < N, ∃ v, f (j+1) v = f j v + (if d then 2 else -2) ∧
      ∀ z, z≠v → f (j+1) z=f j z) :
    ∃ w : List (Fin n × Bool), w.length=N ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  classical
  let who (j : Fin N) := (hs j j.isLt).choose
  let w : List (Fin n × Bool) := List.ofFn (fun j : Fin N => (who j,d))
  have hw : w.length=N := by simp [w]
  have states (j : Nat) (hj : j ≤ N) (v : Fin n) :
      A v+2*offsetL n w j v=f j v := by
    induction j with
    | zero => simp [offsetL_zero,f0]
    | succ j ih =>
      have hlt : j<N := by omega
      let q : Fin N := ⟨j,hlt⟩
      have hspec : f (j+1) (who q) = f j (who q) + (if d then 2 else -2) ∧
          ∀ z, z ≠ who q → f (j+1) z=f j z := (hs j hlt).choose_spec
      have hg : w[j]'(by omega)=(who q,d) := by simp [w,q]
      have hs' := offsetL_succ w (by omega : j<w.length) v
      rw [hg] at hs'
      have hi := ih (by omega)
      by_cases hx : who q=v
      · have he := hspec.1
        rw [hx] at he
        simp only [hx,ite_true] at hs'
        cases d <;> simp at he hs' <;> omega
      · have he := hspec.2 v (Ne.symm hx)
        simp only [hx,ite_false,add_zero] at hs'
        omega
  refine ⟨w,hw,?_,?_⟩
  · intro j hj x y edge
    rw [states j (by omega),states j (by omega)]
    have h := (abs_eq (by decide : 0≤(1:Int))).mp (hp j (by omega) x y edge)
    omega
  · intro v; rw [hw,states N le_rfl v,fN]

theorem unitRunUp {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (pa : PositiveHeight.proper G.Adj A) (pb : PositiveHeight.proper G.Adj B)
    (le : ∀ v, A v ≤ B v) (par : ∀ v, A v%2=B v%2) :
    ∃ w : List (Fin n × Bool), w.length=PositiveHeight.count A B ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  obtain ⟨f,h0,hN,hg,hs⟩ := PositiveHeight.reach G.Adj (fun _ _ h => h.symm) B pb A pa le par
  exact wordOfPath G A B f true h0 hN (fun j _ => (hg j).1) hs

theorem unitRunDown {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (pa : PositiveHeight.proper G.Adj A) (pb : PositiveHeight.proper G.Adj B)
    (le : ∀ v, B v ≤ A v) (par : ∀ v, A v%2=B v%2) :
    ∃ w : List (Fin n × Bool), w.length=PositiveHeight.count B A ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  have negProper {X : Fin n → Int} (proper : PositiveHeight.proper G.Adj X) :
      PositiveHeight.proper G.Adj (fun v => -X v) := by
    intro x y e; have hh := proper x y e
    rwa [show -X x - -X y = -(X x-X y) by omega,abs_neg]
  have hc : PositiveHeight.count (fun v => -A v) (fun v => -B v) = PositiveHeight.count B A := by
    unfold PositiveHeight.count; apply Finset.sum_congr rfl; intro v _; rw [show -B v - -A v = A v-B v by omega]
  obtain ⟨f,h0,hN,hg,hs⟩ := PositiveHeight.reach G.Adj (fun _ _ h => h.symm) (fun v => -B v) (negProper pb)
    (fun v => -A v) (negProper pa) (fun v => by have := le v; omega) (fun v => by have := par v; omega)
  rw [hc] at hN hs
  apply wordOfPath G A B (fun j v => -f j v) false
  · funext v; simp [h0]
  · funext v; simp [hN]
  · intro j _; exact negProper (hg j).1
  · intro j hj
    obtain ⟨v,hv,ho⟩ := hs j hj
    exact ⟨v,by dsimp; omega,fun z hz => by rw [ho z hz]⟩

theorem join_runs {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (u v : List (Fin n × Bool)) (hu : legal G A u) (hv : legal G B v)
    (hB : ∀ x, A x+2*offsetL n u u.length x=B x) :
    legal G A (u++v) := by
  intro j hj x y e
  by_cases h : j ≤ u.length
  · simpa only [offsetL_append_left u v h] using hu j h x y e
  · have he : j=u.length+(j-u.length) := by omega
    rw [he,offsetL_append_right,offsetL_append_right]
    have hm : j-u.length ≤ v.length := by rw [List.length_append] at hj; omega
    have h1 := hv (j-u.length) hm x y e
    rw [mul_add,mul_add,← add_assoc,← add_assoc,hB x,hB y]
    exact h1

end King633
namespace King633

theorem legalHeights {n} {G : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, G.Adj x y → |H x-H y| = 1) {w : List (Fin n × Bool)}
    (leg : legal G H w) {j} (hj : j ≤ w.length) :
    ∀ x y, G.Adj x y → |(H x+2*offsetL n w j x) - (H y+2*offsetL n w j y)| = 1 := by
  induction j with
  | zero => simpa [offsetL] using hH
  | succ j ih =>
    intro x y e
    have old := (abs_eq (by decide : (0:Int) ≤ 1)).mp (ih (by omega) x y e)
    have newH := leg (j+1) hj x y e
    have sx := offsetL_succ w (by omega : j < w.length) x
    have sy := offsetL_succ w (by omega : j < w.length) y
    have xy := G.ne_of_adj e
    apply (abs_eq (by decide : (0:Int) ≤ 1)).mpr
    by_cases ax : w[j].1 = x
    · have ay : w[j].1 ≠ y := fun eq => xy (ax.symm.trans eq)
      simp only [ax, ay, ite_true, ite_false] at sx sy
      cases hh : w[j].2 <;> simp_all only [hh,Bool.false_eq_true,ite_false,ite_true] <;> omega
    · by_cases ay : w[j].1 = y
      · simp only [ax, ay, ite_true, ite_false] at sx sy
        cases hh : w[j].2 <;> simp_all only [hh,Bool.false_eq_true,ite_false,ite_true] <;> omega
      · simp only [ax,ay,ite_false] at sx sy
        omega

private theorem distBound {n} {G : SimpleGraph (Fin n)} (cg : G.Connected) {F : Fin n → Int}
    (h : ∀ x y, G.Adj x y → |F x - F y| = 1) (u v : Fin n) :
    F u - F v ≤ (G.dist u v : Int) := by
  obtain ⟨w,hw⟩ := cg.exists_walk_length_eq_dist u v
  simpa only [hw] using heightDiffWalk h w

theorem physicalDisplacement {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1) {w : List (Fin n × Bool)}
    (leg : legal G H w) {j} (hj : j ≤ w.length) (u v : Fin n) :
    offsetL n w j v - offsetL n w j u ≤ (distD n G (heightColor H) u v : Int) := by
  have h := distBound cg (F := fun x => H x+2*offsetL n w j x) (legalHeights hH leg hj) v u
  have hD := heightDistance cg hH u v
  rw [SimpleGraph.dist_comm] at h
  omega

private theorem sumAbs {n} (L : List (Fin n × Bool)) :
    (∑ v : Fin n, (offsetL n L L.length v).natAbs) ≤ L.length := by
  have h := sum_finRange_natAbs_le_length L
  simpa [← List.ofFn_id, List.map_ofFn, List.sum_ofFn] using h

private theorem segNorm {n} (L : List (Fin n × Bool)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ L.length) :
    (∑ v : Fin n, (offsetL n L t v-offsetL n L s v).natAbs) ≤ t-s := by
  simp_rw [offsetL_sub L hst]
  exact (sumAbs _).trans <| by simp

theorem physLower {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) (B : Nat) (hc : checkpoint G p H s t B) :
    K633.cost (fun v i => distD n G (heightColor H) v (p i))
      (fun v i => distD n G (heightColor H) (p i) v) s t ≤ B := by
  obtain ⟨w,hB,leg,j,hj,ports⟩ := hc
  have hj0 := segNorm w (s:=0) (t:=j) (by omega) hj
  simp only [offsetL_zero,sub_zero,Nat.sub_zero] at hj0
  have hj1 := segNorm w (s:=j) (t:=w.length) hj le_rfl
  have total : (∑ v : Fin n, ((offsetL n w j v).natAbs +
          (offsetL n w w.length v-offsetL n w j v).natAbs)) ≤ B := by
    rw [Finset.sum_add_distrib]
    omega
  unfold K633.cost
  calc
    _ ≤ ∑ v : Fin n, (((offsetL n w j v).natAbs +
          (offsetL n w w.length v-offsetL n w j v).natAbs : Nat) : Int) := by
      apply Finset.sum_le_sum
      intro v _
      have x : K633.peak s (fun i => distD n G (heightColor H) v (p i)) ≤ offsetL n w j v := by
        apply Finset.sup'_le; intro i _; dsimp only
        have := physicalDisplacement cg H hH leg hj v (p i)
        have := (ports i).1
        omega
      have y : K633.peak t (fun i => distD n G (heightColor H) (p i) v) ≤ -offsetL n w w.length v := by
        apply Finset.sup'_le; intro i _; dsimp only
        have := physicalDisplacement cg H hH leg le_rfl (p i) v
        have := (ports i).2
        omega
      change K633.piece _ _ ≤ _
      have numeric (q r z w : Int) (hq : q ≤ z) (hr : r ≤ -w) :
          K633.piece q r ≤ ((z.natAbs+(w-z).natAbs:Nat):Int) := by
        unfold K633.piece
        rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
        have a := le_abs_self z
        have b := neg_le_abs z
        have c := le_abs_self (w-z)
        have d := neg_le_abs (w-z)
        omega
      exact numeric _ _ _ _ x y
    _ ≤ _ := by exact_mod_cast total

private theorem validOffsets {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    {H : Fin n → Int} (hH : ∀ x y, G.Adj x y → |H x-H y|=1) (f : Fin n → Int)
    (hf : ∀ u v, f v - f u ≤ (distD n G (heightColor H) u v : Int)) :
    ∀ u v, G.Adj u v → |(H u+2*f u)-(H v+2*f v)|=1 := by
  intro u v e
  have h₁ := hf u v
  have h₂ := hf v u
  have d₁ := heightDistance cg hH u v
  have d₂ := heightDistance cg hH v u
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at d₁
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at d₂
  have old := (abs_eq (by decide : (0:Int) ≤ 1)).mp (hH u v e)
  apply (abs_eq (by decide : (0:Int) ≤ 1)).mpr
  omega

private theorem twoCones {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) :
    let d := distD n G (heightColor H)
    let rise := fun v => max 0 (K633.peak s (fun i => d v (p i)))
    let fin  := fun v => min (rise v) (-K633.peak t (fun i => d (p i) v))
    (∀ u v, G.Adj u v → |(H u+2*rise u)-(H v+2*rise v)|=1) ∧
    (∀ u v, G.Adj u v → |(H u+2*fin u)-(H v+2*fin v)|=1) ∧
    ∀ i, s i ≤ rise (p i) ∧ fin (p i) ≤ - t i := by
  intro d rise fin
  have inpk (S : Fin (k+1) → Int) (a : Fin (k+1) → Nat) (i) :
      S i-a i ≤ K633.peak S a := Finset.le_sup' (fun j => S j - (a j : Int)) (Finset.mem_univ i)
  have dir (u v : Fin n) : rise v-rise u ≤ d u v := by
    have hmax : K633.peak s (fun i => d v (p i)) ≤ rise u + d u v := by
      apply Finset.sup'_le; intro i _
      have h := inpk s (fun i => d u (p i)) i
      have tri := distD_tri G (heightColor H) u v (p i)
      change d u (p i) ≤ d u v + d v (p i) at tri
      change s i-(d u (p i):Int) ≤ _ at h
      change s i-(d v (p i):Int) ≤ _
      have hlow : s i - (d v (p i) : Int) ≤ (s i - (d u (p i):Int)) + (d u v : Int) := by omega
      exact hlow.trans (add_le_add_left (h.trans (le_max_right 0 _)) _)
    dsimp only [rise] at *
    omega
  have rev (u v : Fin n) :
      K633.peak t (fun i => d (p i) u) - K633.peak t (fun i => d (p i) v) ≤ d u v := by
    suffices h : K633.peak t (fun i => d (p i) u) ≤
        K633.peak t (fun i => d (p i) v) + d u v by omega
    apply Finset.sup'_le; intro i _
    have h := inpk t (fun i => d (p i) v) i
    have tri := distD_tri G (heightColor H) (p i) u v
    change d (p i) v ≤ d (p i) u + d u v at tri
    change t i-(d (p i) v:Int) ≤ _ at h
    change t i-(d (p i) u:Int) ≤ _
    have hlow : t i - (d (p i) u : Int) ≤ (t i - (d (p i) v:Int)) + (d u v : Int) := by omega
    exact hlow.trans (add_le_add_left h _)
  refine ⟨validOffsets cg hH rise dir, validOffsets cg hH fin ?_, ?_⟩
  · intro u v
    have := dir u v
    have := rev u v
    change fin v - fin u ≤ d u v
    dsimp only [fin]
    omega
  · intro i
    have h := inpk s (fun j => d (p i) (p j)) i
    have h' := inpk t (fun j => d (p j) (p i)) i
    have zero : d (p i) (p i) = 0 := distD_self G (heightColor H) _
    change s i - (d (p i) (p i):Int) ≤ _ at h
    change t i - (d (p i) (p i):Int) ≤ _ at h'
    simp only [zero, Nat.cast_zero, sub_zero] at h h'
    exact ⟨h.trans (le_max_right 0 _), (min_le_right _ _).trans (neg_le_neg h')⟩

theorem physicalCost {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) (B : Nat) :
    checkpoint G p H s t B ↔ K633.cost (fun v i => distD n G (heightColor H) v (p i))
      (fun v i => distD n G (heightColor H) (p i) v) s t ≤ (B : Int) := by
  constructor
  · exact physLower cg p H hH s t B
  intro budget
  let d := distD n G (heightColor H)
  let pos (v : Fin n) := K633.peak s (fun i => d v (p i))
  let neg (v : Fin n) := K633.peak t (fun i => d (p i) v)
  let rise (v : Fin n) := max 0 (pos v)
  let last (v : Fin n) := min (rise v) (-neg v)
  let mid (v : Fin n) := H v+2*rise v
  let fin (v : Fin n) := H v+2*last v
  obtain ⟨hmid,hfin,hport⟩ := twoCones cg p H hH s t
  change PositiveHeight.proper G.Adj mid at hmid
  change PositiveHeight.proper G.Adj fin at hfin
  change ∀ i, s i ≤ rise (p i) ∧ last (p i) ≤ -t i at hport
  obtain ⟨w,hw,wleg,wends⟩ := unitRunUp G H mid hH hmid
    (by intro v; dsimp only [mid,rise]; omega) (by intro v; dsimp only [mid]; omega)
  obtain ⟨z,hz,zleg,zends⟩ := unitRunDown G mid fin hmid hfin
    (by intro v; dsimp only [mid,fin,last]; omega) (by intro v; dsimp only [mid,fin]; omega)
  refine ⟨w++z,?_,join_runs G H mid w z wleg zleg wends,w.length, by simp, ?_⟩
  · rw [List.length_append,hw,hz]
    unfold PositiveHeight.count
    rw [← Finset.sum_add_distrib]
    change (∑ v : Fin n, K633.piece (pos v) (neg v)) ≤ (B:Int) at budget
    have eq : ((∑ v : Fin n, ((((mid v-H v)/2).toNat)+(((mid v-fin v)/2).toNat))) : Int) =
        ∑ v : Fin n, K633.piece (pos v) (neg v) := by
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      unfold mid fin last rise K633.piece
      omega
    exact_mod_cast eq.le.trans budget
  · intro i
    have h1 := wends (p i)
    have h2 := zends (p i)
    have h3 := hport i
    rw [offsetL_append_left w z le_rfl,List.length_append,offsetL_append_right]
    dsimp only [mid,fin] at h1 h2
    omega

end King633
namespace King633

theorem label_lt_card {k n : ℕ} {G : SimpleGraph (Fin n)} (cg : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (p : Fin (k+1) → Fin n)
    (v : Fin n) (i : Fin (k+1)) : (label G p H v).1 i < n ∧ (label G p H v).2 i < n := by
  classical
  rcases cg.exists_path_of_dist (p i) v with ⟨walk, hp, hlen⟩
  have hc := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin, hlen] at hc
  have hpos := heightDistance cg hH v (p i)
  have hneg := heightDistance cg hH (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at hpos
  rcases label_eq_dir p cg hH v i with ⟨h,h'⟩
  rw [h,h']
  constructor <;> omega

end King633


namespace K635

inductive Plan (Q A R : Type) where
  | leaf (result : R)
  | node (query : Q) (branches : A → Plan Q A R)

namespace Plan

variable {Q A R S Q' A' : Type}

def read (q : Q) : Plan Q A A := .node q .leaf

def run (reply : Q → A) : Plan Q A R → R
  | .leaf r => r
  | .node q k => (k (reply q)).run reply

def calls (reply : Q → A) : Plan Q A R → Nat
  | .leaf _ => 0
  | .node q k => 1 + (k (reply q)).calls reply

def Good (valid : Q → Prop) : Plan Q A R → Prop
  | .leaf _ => True
  | .node q k => valid q ∧ ∀ a, (k a).Good valid

def bind : Plan Q A R → (R → Plan Q A S) → Plan Q A S
  | .leaf r, f => f r
  | .node q k, f => .node q (fun a => (k a).bind f)

@[simp] theorem run_leaf (f : Q → A) (r : R) : run f (.leaf r) = r := rfl
@[simp] theorem calls_leaf (f : Q → A) (r : R) : calls f (.leaf r) = 0 := rfl
@[simp] theorem run_read (f : Q → A) (q : Q) : run f (read q) = f q := rfl
@[simp] theorem calls_read (f : Q → A) (q : Q) : calls f (read q) = 1 := rfl
@[simp] theorem good_leaf (v : Q → Prop) (r : R) : Good v (.leaf r : Plan Q A R) := trivial
@[simp] theorem good_read (v : Q → Prop) (q : Q) : Good v (read q : Plan Q A A) ↔ v q := by
  simp [read,Good]

@[simp] theorem run_bind (reply : Q → A) (p : Plan Q A R) (f : R → Plan Q A S) :
    run reply (p.bind f) = run reply (f (p.run reply)) := by
  induction p with
  | leaf r => rfl
  | node q k ih => exact ih (reply q)

@[simp] theorem calls_bind (reply : Q → A) (p : Plan Q A R) (f : R → Plan Q A S) :
    calls reply (p.bind f) = calls reply p + calls reply (f (p.run reply)) := by
  induction p with
  | leaf r => simp [bind]
  | node q k ih => simp [bind,calls,run,ih,Nat.add_assoc]

theorem good_bind {v : Q → Prop} {p : Plan Q A R} {f : R → Plan Q A S}
    (hp : Good v p) (hf : ∀ r, Good v (f r)) : Good v (p.bind f) := by
  induction p with
  | leaf r => exact hf _
  | node q k ih => exact ⟨hp.1,fun a => ih a (hp.2 a)⟩

def compile (interp : Q → Plan Q' A' A) : Plan Q A R → Plan Q' A' R
  | .leaf r => .leaf r
  | .node q k => (interp q).bind fun a => compile interp (k a)

theorem run_compile (answer : Q' → A') (interp : Q → Plan Q' A' A) (p : Plan Q A R) :
    run answer (compile interp p) = run (fun q => run answer (interp q)) p := by
  induction p with
  | leaf r => rfl
  | node q k ih => simp only [compile,run_bind,run,ih]

theorem good_compile {v : Q → Prop} {v' : Q' → Prop} (interp : Q → Plan Q' A' A)
    (p : Plan Q A R) (hp : Good v p) (hq : ∀ q, v q → Good v' (interp q)) :
    Good v' (compile interp p) := by
  induction p with
  | leaf r => trivial
  | node q k ih => exact good_bind (hq q hp.1) (fun a => ih a (hp.2 a))

theorem calls_compile (answer : Q' → A') (interp : Q → Plan Q' A' A) (p : Plan Q A R)
    {valid : Q → Prop} (hp : Good valid p) (C : Nat)
    (hC : ∀ q, valid q → calls answer (interp q) ≤ C) :
    calls answer (compile interp p) ≤ calls (fun q => run answer (interp q)) p * C := by
  induction p with
  | leaf r => simp [compile]
  | node q k ih =>
    simp only [compile,calls_bind,calls,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (hC q hp.1) (ih _ (hp.2 _))

def search (test : Nat → Plan Q A Bool) : Nat → Nat → Nat → Plan Q A Nat
  | 0, lo, _ => .leaf lo
  | f+1, lo, hi =>
    if hi ≤ lo then .leaf lo else
      let mid := (lo+hi)/2
      (test mid).bind (fun b => if b then search test f lo mid else search test f (mid+1) hi)

def lowerBound (top : Nat) (test : Nat → Plan Q A Bool) : Plan Q A Nat :=
  search test (Nat.log2 (top+1)+1) 0 top

theorem run_search {reply : Q → A} {test : Nat → Plan Q A Bool} {j lo hi fuel : Nat}
    (hl : lo ≤ j) (hr : j ≤ hi) (hcap : hi-lo < 2^fuel)
    (htest : ∀ i, lo ≤ i → i ≤ hi → (run reply (test i) = true ↔ j ≤ i)) :
    run reply (search test fuel lo hi) = j := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at hcap; simp [search]; omega
  | succ fuel ih =>
    rw [search]
    split
    · simp only [run_leaf]; omega
    · simp only [run_bind]
      rw [Nat.pow_succ] at hcap
      have hlo : lo ≤ (lo+hi)/2 := by omega
      have hhi : (lo+hi)/2 < hi := by omega
      have hh := htest _ hlo (by omega)
      split
      · apply ih hl (hh.mp (by assumption)) (by omega) (fun i hi1 hi2 => htest i hi1 (by omega))
      · apply ih (by by_contra hc; exact (by assumption : ¬ run reply (test ((lo+hi)/2))=true) (hh.mpr (by omega))) hr (by omega)
          (fun i hi1 hi2 => htest i (by omega) hi2)

theorem run_lowerBound {reply : Q → A} {top value : Nat} {test : Nat → Plan Q A Bool}
    (hv : value ≤ top) (hs : ∀ j, j ≤ top → (run reply (test j) = true ↔ value ≤ j)) :
    run reply (lowerBound top test) = value := by
  apply run_search (Nat.zero_le _) hv _ (fun j _ hj => hs j hj)
  have hh := Nat.lt_log2_self (n := top+1)
  omega

theorem calls_search {reply : Q → A} {test : Nat → Plan Q A Bool} {C lo hi fuel : Nat}
    (hh : lo ≤ hi) (htest : ∀ j, lo≤j → j≤hi → calls reply (test j) ≤ C) :
    calls reply (search test fuel lo hi) ≤ fuel*C := by
  induction fuel generalizing lo hi with
  | zero => simp [search]
  | succ fuel ih =>
    rw [search]
    split
    · simp
    · simp only [calls_bind,Nat.succ_mul]
      have h1 : lo≤(lo+hi)/2 := by omega
      have h2 : (lo+hi)/2<hi := by omega
      have ht := htest _ h1 (by omega)
      split
      · have h := ih h1 (fun j hj hj' => htest j hj (by omega))
        omega
      · have h := ih (lo := (lo+hi)/2+1) (hi := hi) (by omega)
          (fun j hj hj' => htest j (by omega) hj')
        omega

theorem calls_lowerBound {reply : Q → A} {top C : Nat} {test : Nat → Plan Q A Bool}
    (hs : ∀ j, j ≤ top → calls reply (test j) ≤ C) :
    calls reply (lowerBound top test) ≤ (Nat.log2 (top+1)+1)*C :=
  calls_search (Nat.zero_le _) (fun j _ hj => hs j hj)

theorem good_search {valid : Q → Prop} {test : Nat → Plan Q A Bool} {lo hi fuel : Nat}
    (hl : lo≤hi) (hg : ∀ j, lo≤j → j≤hi → Good valid (test j)) :
    Good valid (search test fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero => trivial
  | succ fuel ih =>
    rw [search]; split
    · trivial
    · have h1 : lo≤(lo+hi)/2 := by omega
      have h2 : (lo+hi)/2<hi := by omega
      apply good_bind (hg _ h1 (by omega)); intro a; split
      · exact ih h1 (fun j h h' => hg j h (by omega))
      · exact ih (lo := (lo+hi)/2+1) (hi := hi) (by omega) (fun j h h' => hg j (by omega) h')

theorem good_lowerBound {valid : Q → Prop} {top : Nat} {test : Nat → Plan Q A Bool}
    (hg : ∀ j, j≤top → Good valid (test j)) : Good valid (lowerBound top test) :=
  good_search (Nat.zero_le _) (fun j _ hj => hg j hj)

end Plan
end K635
namespace K635.Plan

variable {Q R : Type}

def answers (reply : Q → Bool) : K635.Plan Q Bool R → List Bool
  | .leaf _ => []
  | .node q k => reply q :: answers reply (k (reply q))

def ask : K635.Plan Q Bool R → List Bool → Option Q
  | .leaf _, _ => none
  | .node q _, [] => some q
  | .node _ k, a::rest => ask (k a) rest

def decode [Inhabited R] : K635.Plan Q Bool R → List Bool → R
  | .leaf r, _ => r
  | .node _ _, [] => default
  | .node _ k, a::rest => decode (k a) rest

theorem ask_valid {valid : Q → Prop} (t : K635.Plan Q Bool R) (ht : Good valid t) :
    ∀ l q, ask t l = some q → valid q := by
  induction t with
  | leaf r => simp [ask]
  | node q k ih =>
    intro l x hx
    cases l with
    | nil =>
      have he : q=x := Option.some.inj hx
      exact he ▸ ht.1
    | cons a rest => exact ih a (ht.2 a) rest x hx

theorem answers_length (reply : Q → Bool) (t : K635.Plan Q Bool R) :
    (answers reply t).length = calls reply t := by
  induction t with
  | leaf r => rfl
  | node q k ih => simp [answers,calls,ih,Nat.add_comm]

theorem ask_end (reply : Q → Bool) (t : K635.Plan Q Bool R) :
    ask t (answers reply t) = none := by
  induction t with
  | leaf r => rfl
  | node q k ih => exact ih (reply q)

theorem decode_end [Inhabited R] (reply : Q → Bool) (t : K635.Plan Q Bool R) :
    decode t (answers reply t) = run reply t := by
  induction t with
  | leaf r => rfl
  | node q k ih => exact ih (reply q)

theorem ask_answers (reply : Q → Bool) (t : K635.Plan Q Bool R) :
    ∀ j < (answers reply t).length, ∃ q,
      ask t ((answers reply t).take j) = some q ∧
      ((answers reply t)[j]? = some true ↔ reply q = true) := by
  induction t with
  | leaf r => simp [answers]
  | node q k ih =>
    intro j hj
    cases j with
    | zero => exact ⟨q,rfl,by simp [answers]⟩
    | succ j =>
      have h : j < (answers reply (k (reply q))).length := by simpa [answers] using hj
      obtain ⟨x,hx,ht⟩ := ih (reply q) j h
      exact ⟨x,hx,ht⟩

end K635.Plan
namespace K635
noncomputable section

abbrev Port (k : Nat) := Fin (k+1)
abbrev I (k : Nat) := Port k ⊕ Port k
abbrev Row (k : Nat) := (Port k → Nat) × (Port k → Nat)
abbrev Query (k : Nat) := (Port k → Int) × (Port k → Int) × Nat

def good {k} (M : Nat) (q : Query k) : Prop :=
  (∀ i, |q.1 i| ≤ (M:Int) ∧ |q.2.1 i| ≤ (M:Int)) ∧ q.2.2 ≤ 3*M*M

def rows {k n} (a b : Fin n → Port k → Nat) : List (I k → Nat) :=
  (List.finRange n).map (K633.both a b)
def tail {k} (host : List (I k → Nat)) (q : I k → Nat) : Nat :=
  host.countP (fun row => decide (∀ j, q j ≤ row j))
def lowerS {k} (q : I k → Nat) (i : Port k) : Int := q (.inl i)
def lowerT {k} (q : I k → Nat) (i : Port k) : Int := q (.inr i)
def decodeRow {k} (row : I k → Nat) : Row k :=
  (fun i => row (.inl i), fun i => row (.inr i))
theorem row_perm {k n} (a b : Fin n → Port k → Nat) :
    ((rows a b).map decodeRow) = (List.finRange n).map (fun v => (a v,b v)) := by
  simp [rows,List.map_map]; intro v; rfl
theorem rangebound {k n M} (a b : Fin n → Port k → Nat)
    (h : ∀ v i, a v i < M ∧ b v i < M) (v) (hv : v ∈ rows a b) (i) : v i < M := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  cases i with
  | inl j => exact (h w j).1
  | inr j => exact (h w j).2

theorem decode_tail {k n M} (a b : Fin n → Port k → Nat)
    (q : I k → Nat) (hq : ∀ i, q i≤M) :
    (tail (rows a b) q : Int) =
      n-2*(K633.cost a b (lowerS q) (fun _ => -(M:Int)) -
        K633.cost a b (K633.down (lowerS q)) (fun _ => -(M:Int))) +
      K633.cost a b (lowerS q) (K633.down (lowerT q)) -
        K633.cost a b (K633.down (lowerS q)) (lowerT q) := by
  classical
  rw [← K633.joint_sum (M:=M) a b (lowerS q) (lowerT q) (fun i => by dsimp [lowerS]; exact_mod_cast hq (.inl i))]
  simp only [tail,rows,List.countP_map, Function.comp_def]
  rw [K633.count_univ (Q:=fun v => ∀ j, q j ≤ K633.both a b v j)]
  apply Finset.sum_congr rfl
  intro v _
  simp [Sum.forall,K633.both,lowerS,lowerT]

theorem zero_outside {k n M} (a b : Fin n → Port k → Nat)
    (h : ∀ v i, a v i < M ∧ b v i < M) {q : I k → Nat} (hq : ¬ ∀ i, q i≤M) :
    tail (rows a b) q = 0 := by
  classical
  push_neg at hq
  obtain ⟨j,hj⟩ := hq
  unfold tail
  apply List.countP_eq_zero.mpr
  intro v hv
  have hh := rangebound a b h v hv j
  have hh' : ¬ ∀ i, q i≤v i := fun he => (by have := he j; omega)
  simpa only [decide_eq_true_eq, Bool.not_eq_true] using hh'

theorem card_rows {k n} (a b : Fin n → Port k → Nat) : (rows a b).length = n := by simp [rows]

theorem distinct_rows {k n} (a b : Fin n → Port k → Nat) :
    (rows a b).toFinset.card = (Finset.univ.image (fun v => (a v,b v))).card := by
  classical
  let e : Row k ↪ (I k → Nat) := ⟨fun z => Sum.elim z.1 z.2, by
    intro z q h; apply Prod.ext
    · funext i; exact congrFun h (.inl i)
    · funext i; exact congrFun h (.inr i)⟩
  have h : (rows a b).toFinset = (Finset.univ.image (fun v => (a v,b v))).map e := by
    ext v
    simp [rows,Finset.mem_map,e,K633.both]; rfl
  rw [h,Finset.card_map]

end
end K635

namespace K635

noncomputable section
variable {k n M : Nat}

def oracle (a b : Fin n → Port k → Nat) (q : Query k) : Bool :=
  decide (K633.cost a b q.1 q.2.1 ≤ q.2.2)

def bounded (M : Nat) (s t : Port k → Int) : Prop :=
  ∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)

def pay (M : Nat) (s t : Port k → Int) : Plan (Query k) Bool Nat :=
  Plan.lowerBound (3*M*M) (fun j => Plan.read (s,t,j))

abbrev L (M : Nat) := Nat.log2 (3*M*M+1)+1

theorem pay_good {s t : Port k → Int} (h : bounded M s t) :
    (pay M s t).Good (good M) := by
  apply Plan.good_lowerBound
  intro j hj; exact (Plan.good_read _ _).mpr ⟨h,hj⟩

theorem pay_calls (reply : Query k → Bool) (s t : Port k → Int) :
    Plan.calls reply (pay M s t) ≤ L M := by
  simpa only [pay,L,Nat.mul_one] using
    (Plan.calls_lowerBound (top:=3*M*M) (reply:=reply) (C:=1)
      (test:=fun j => Plan.read ((s,t,j) : Query k)) (fun _ _ => by simp))

theorem pay_run (a b : Fin n → Port k → Nat) (hn : n≤M)
    {s t : Port k → Int} (h : bounded M s t) :
    ((Plan.run (oracle a b) (pay M s t) : Nat) : Int) = K633.cost a b s t := by
  obtain ⟨h0,h1⟩ := K633.bounds_cost a b hn s t h
  have he : ((3*M*M : Nat) : Int) = 3*(M:Int)*M := by push_cast; rfl
  have hh : (K633.cost a b s t).toNat ≤ 3*M*M := by omega
  rw [show Plan.run (oracle a b) (pay M s t) = (K633.cost a b s t).toNat from
    Plan.run_lowerBound hh (fun j _ => by simp [oracle])]
  exact Int.toNat_of_nonneg h0

def inferN (M : Nat) : Plan (Query k) Bool Nat :=
  (pay M (fun _ => 0) (fun _ => (M:Int))).bind fun x =>
    (pay M (fun _ => 0) (fun _ => (M:Int)-1)).bind fun y => .leaf (x-y)

theorem n_bounds (hM : 0<M) :
    bounded (k:=k) M (fun _=>0) (fun _=>(M:Int)) ∧
    bounded (k:=k) M (fun _=>0) (fun _=>(M:Int)-1) := by
  constructor <;> intro i <;> dsimp <;> constructor <;> apply abs_le.mpr <;> omega

theorem inferN_good (hM : 0<M) : (inferN (k:=k) M).Good (good M) :=
  Plan.good_bind (pay_good (n_bounds hM).1) fun _ =>
    Plan.good_bind (pay_good (n_bounds hM).2) fun _ => trivial

theorem inferN_calls (reply : Query k → Bool) : Plan.calls reply (inferN M) ≤ 2 * L M := by
  simp only [inferN,Plan.calls_bind,Plan.calls_leaf,Nat.add_zero]
  have h₁ := pay_calls (M:=M) reply (fun _=>0) (fun _=>(M:Int))
  have h₂ := pay_calls (M:=M) reply (fun _=>0) (fun _=>(M:Int)-1)
  omega

theorem inferN_run (a b : Fin n → Port k → Nat) (hM : 0<M)
    (hn : n ≤ M) (hh : ∀ v i, a v i<M ∧ b v i<M) :
    Plan.run (oracle a b) (inferN M) = n := by
  simp only [inferN,Plan.run_bind,Plan.run_leaf]
  have h₁ := pay_run a b hn (n_bounds hM).1
  have h₂ := pay_run a b hn (n_bounds hM).2
  have h := K633.measure_n (M:=M) a b (fun v i => (hh v i).2)
  rw [←h₁,←h₂] at h
  omega

def inferTail (M n : Nat) (q : I k → Nat) : Plan (Query k) Bool Nat :=
  if _h : ∀ i, q i≤M then
    (pay M (lowerS q) (fun _=> -(M:Int))).bind fun x =>
    (pay M (K633.down (lowerS q)) (fun _=> -(M:Int))).bind fun y =>
    (pay M (lowerS q) (K633.down (lowerT q))).bind fun z =>
    (pay M (K633.down (lowerS q)) (lowerT q)).bind fun w =>
      .leaf (((n:Int)-2*((x:Int)-(y:Int))+(z:Int)-(w:Int)).toNat)
  else .leaf 0

theorem tail_bounds {q : I k → Nat} (hM : 0<M) (hq : ∀i, q i≤M) :
    bounded M (lowerS q) (fun _=> -(M:Int)) ∧
    bounded M (K633.down (lowerS q)) (fun _=> -(M:Int)) ∧
    bounded M (lowerS q) (K633.down (lowerT q)) ∧
    bounded M (K633.down (lowerS q)) (lowerT q) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;>
    have hl := hq (.inl i) <;> have hr := hq (.inr i) <;>
    dsimp [lowerS,lowerT,K633.down] <;> constructor <;> apply abs_le.mpr <;> omega

theorem inferTail_good (hM : 0<M) (n) (q : I k → Nat) :
    (inferTail M n q).Good (good M) := by
  unfold inferTail; split
  · rename_i hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := tail_bounds hM hq
    exact Plan.good_bind (pay_good h₁) fun _ =>
      Plan.good_bind (pay_good h₂) fun _ =>
      Plan.good_bind (pay_good h₃) fun _ =>
      Plan.good_bind (pay_good h₄) fun _ => trivial
  · trivial

theorem inferTail_calls (reply : Query k → Bool) (n) (q : I k → Nat) :
    Plan.calls reply (inferTail M n q) ≤ 4 * L M := by
  unfold inferTail; split
  · simp only [Plan.calls_bind,Plan.calls_leaf,Nat.add_zero]
    have h₁ := pay_calls (M:=M) reply (lowerS q) (fun _=> -(M:Int))
    have h₂ := pay_calls (M:=M) reply (K633.down (lowerS q)) (fun _=> -(M:Int))
    have h₃ := pay_calls (M:=M) reply (lowerS q) (K633.down (lowerT q))
    have h₄ := pay_calls (M:=M) reply (K633.down (lowerS q)) (lowerT q)
    omega
  · simp

theorem inferTail_run (a b : Fin n → Port k → Nat) (hM : 0<M)
    (hn : n≤M) (hh : ∀v i, a v i<M ∧ b v i<M) (q : I k → Nat) :
    Plan.run (oracle a b) (inferTail M n q) = tail (rows a b) q := by
  unfold inferTail; split
  · rename_i hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := tail_bounds hM hq
    simp only [Plan.run_bind,Plan.run_leaf,pay_run a b hn h₁,pay_run a b hn h₂,
      pay_run a b hn h₃,pay_run a b hn h₄]
    rw [←decode_tail (M:=M) a b q hq]
    simp
  · rename_i hq; simpa using (zero_outside a b hh hq).symm

end
end K635
namespace K635.Peel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Row (I : Type) := I → Nat

def tail (xs : List (Row I)) (q : Row I) : Nat := by
  classical exact xs.countP (fun x => decide (∀ i, q i ≤ x i))

theorem tail_perm {xs ys : List (Row I)} (h : xs.Perm ys) (q : Row I) : tail xs q = tail ys q := by
  classical exact h.countP_eq _

@[simp] theorem tail_append (xs ys : List (Row I)) (q : Row I) :
    tail (xs ++ ys) q = tail xs q + tail ys q := by classical simp [tail]

theorem tail_pos {xs : List (Row I)} {q : Row I} : 0 < tail xs q ↔ ∃ x ∈ xs, q ≤ x := by
  classical simp [tail, List.countP_pos_iff, Pi.le_def]

def above (xs : List (Row I)) (q : Row I) := ∃ x ∈ xs, q ≤ x

theorem choose_peak {xs : List (Row I)} {q : Row I} (a : I) (h : above xs q) :
    ∃ x ∈ xs, q ≤ x ∧ ∀ y ∈ xs, q ≤ y → y a ≤ x a := by
  classical
  let s := xs.toFinset.filter (fun x => q ≤ x)
  obtain ⟨x,hx,hqx⟩ := h
  have hn : s.Nonempty := ⟨x, by simpa [s] using And.intro hx hqx⟩
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image s (fun t => t a) hn
  rw [Finset.mem_filter, List.mem_toFinset] at hy
  exact ⟨y,hy.1,hy.2,fun z hz hqz => hmax z (by simpa [s] using And.intro hz hqz)⟩

def tailFits {I : Type} (base : List (Row I)) (oracle : Row I → Nat) (xs : List (Row I)) [Fintype I] : Prop :=
  ∀ q, oracle q = tail base q + tail xs q

def clear (xs : List (Row I)) (q : Row I) : List (Row I) := by
  classical exact xs.filter (fun x => !(x == q))

theorem split_row (xs : List (Row I)) (q : Row I) :
    (List.replicate (xs.count q) q ++ clear xs q).Perm xs := by
  classical simpa [clear, List.filter_beq] using List.filter_append_perm (fun x => x == q) xs

theorem clear_card (xs : List (Row I)) (q : Row I) (hq : q ∈ xs) :
    (clear xs q).toFinset.card + 1 = xs.toFinset.card := by
  classical
  have hh : (clear xs q).toFinset = xs.toFinset.erase q := by
    ext x
    simp [clear, and_comm]
  rw [hh, Finset.card_erase_add_one]
  simpa using hq

theorem clear_mem {xs : List (Row I)} {q x : Row I} (h : x ∈ clear xs q) : x ∈ xs := by
  classical exact (List.mem_filter.mp h).1

theorem tail_of_top {xs : List (Row I)} {q : Row I} (maximal : ∀ x∈xs, q ≤ x → x=q) :
    tail xs q = xs.count q := by
  classical
  unfold tail
  rw [List.count, List.countP_congr]
  intro a ha
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨maximal a ha, fun e => e ▸ fun _ => le_rfl⟩
end
end K635.Peel
namespace K635.Peel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def probe (base : List (Row I)) (q : Row I) (a : I) (j : Nat) : Plan (Row I) Nat Bool :=
  let q' := Function.update q a (j+1)
  (Plan.read q').bind (fun m => .leaf (decide (m ≤ tail base q')))

def climb (M : Nat) (base : List (Row I)) : List I → Row I → Plan (Row I) Nat (Row I)
  | [], q => .leaf q
  | a :: as, q => (Plan.lowerBound (M-1) (probe base q a)).bind
      (fun t => climb M base as (Function.update q a t))

theorem upd_le {q x : Row I} (a : I) (t : Nat) :
    Function.update q a t ≤ x ↔ t ≤ x a ∧ ∀ j, j ≠ a → q j ≤ x j := by
  constructor
  · intro h
    exact ⟨by simpa using h a, fun j hj => by simpa [Function.update_of_ne hj] using h j⟩
  · rintro ⟨ha,ho⟩ j
    by_cases e : j=a
    · subst j; simpa using ha
    · simpa [Function.update_of_ne e] using ho j e

theorem climb_spec {M : Nat} (hM : 0<M) {base xs : List (Row I)} {oracle : Row I → Nat}
    (fit : tailFits base oracle xs) (lim : ∀x∈xs, ∀i, x i<M) (coords : List I) (q : Row I)
    (ready : above xs q) :
    let plan := climb M base coords q
    let v := plan.run oracle
    q ≤ v ∧ above xs v ∧ (∀ x ∈ xs, v ≤ x → ∀ i ∈ coords, x i=v i) ∧
      plan.calls oracle ≤ coords.length * (Nat.log2 M + 1) := by
  induction coords generalizing q with
  | nil => simp [climb]; exact ready
  | cons a cs ih =>
    obtain ⟨x,hx,hqx,hbest⟩ := choose_peak a ready
    let q' := Function.update q a (x a)
    have incr : q ≤ q' := by
      intro j
      by_cases e : j=a
      · subst j; simpa [q'] using hqx a
      · simp [q', Function.update_of_ne e]
    have work : q' ≤ x := (upd_le a (x a)).mpr ⟨le_rfl, fun j _ => hqx j⟩
    have pred (j : Nat) : (probe base q a j).run oracle = true ↔ x a ≤ j := by
      simp only [probe, Plan.run_bind, Plan.run_read, Plan.run_leaf]
      let z := Function.update q a (j+1)
      change decide (oracle z ≤ tail base z) = true ↔ x a≤j
      rw [decide_eq_true_eq, fit z]
      constructor
      · intro hz
        by_contra h
        have hzx : z ≤ x := (upd_le a (j+1)).mpr ⟨by omega, fun l _=>hqx l⟩
        have hp := tail_pos.mpr (show ∃ y ∈ xs, z ≤ y from ⟨x,hx,hzx⟩)
        omega
      · intro hj
        suffices tail xs z=0 by simp [this]
        by_contra hn
        obtain ⟨y,hy,hzy⟩ := tail_pos.mp (show 0<tail xs z by omega)
        have hyz := (upd_le a (j+1)).mp hzy
        have hqy : q ≤ y := fun l => by
          by_cases e : l=a
          · subst l; exact (hqx a).trans (hj.trans ((Nat.le_succ j).trans hyz.1))
          · exact hyz.2 l e
        have := hbest y hy hqy
        omega
    have ht := lim x hx a
    have hm : M-1+1=M := by omega
    have val := Plan.run_lowerBound (show x a≤M-1 by omega) (fun j _ => pred j)
    have cost := Plan.calls_lowerBound (top:=M-1) (reply:=oracle) (C:=1)
      (show ∀ j, j ≤ M-1 → (probe base q a j).calls oracle≤1 by intro j _; simp [probe])
    rw [hm, Nat.mul_one] at cost
    obtain ⟨hn,hw,hcl,hc⟩ := ih q' ⟨x,hx,work⟩
    simp only [climb, Plan.run_bind, Plan.calls_bind, val, List.length_cons, Nat.succ_mul]
    refine ⟨incr.trans hn, hw, ?_, Nat.add_comm _ _ ▸ Nat.add_le_add hc cost⟩
    intro t ht' hv j hj
    rcases List.mem_cons.mp hj with e | ej
    · subst j
      have hta := hbest t ht' (incr.trans (hn.trans hv))
      exact le_antisymm (hta.trans (by simpa [q'] using hn a)) (hv a)
    · exact hcl t ht' hv j ej

end
end K635.Peel
namespace K635.Peel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def loop (coords : List I) (M n : Nat) : Nat → List (Row I) → Plan (Row I) Nat (List (Row I))
  | 0, base => .leaf base
  | t+1, base => if n ≤ base.length then .leaf base else
    (climb M base coords (fun _ => 0)).bind fun q => (Plan.read q).bind fun m =>
      loop coords M n t (base ++ List.replicate (m - tail base q) q)

def peel (coords : List I) (M n : Nat) := loop coords M n n []

theorem loop_spec {M n : Nat} (hM : 0<M) (coords : List I) (allI : ∀ i, i∈coords)
    (oracle : Row I → Nat) (fuel : Nat) (base xs : List (Row I))
    (fit : tailFits base oracle xs) (lim : ∀x∈xs, ∀i, x i<M)
    (size : base.length+xs.length=n) (fuelled : xs.length ≤ fuel) :
    let plan := loop coords M n fuel base
    (plan.run oracle).Perm (base++xs) ∧
    plan.calls oracle ≤ xs.toFinset.card * (coords.length*(Nat.log2 M+1)+1) := by
  classical
  induction fuel generalizing base xs with
  | zero =>
    have h : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs; simp [loop]
  | succ t ih =>
    by_cases hn : n≤base.length
    · have h : xs=[] := List.length_eq_zero_iff.mp (by omega)
      subst xs; simp [loop,hn]
    · obtain ⟨w,hw⟩ : ∃x, x∈xs := List.exists_mem_of_ne_nil xs (by intro h; simp [h] at size; omega)
      let first := climb M base coords (fun _ => 0)
      let q := first.run oracle
      obtain ⟨_,alive,maximal,queries⟩ := climb_spec hM fit lim coords (fun _=>0) ⟨w,hw,fun _=>Nat.zero_le _⟩
      have eq_row : ∀ x∈xs, q≤x → x=q := fun x hx hqx => funext (fun i => maximal x hx hqx i (allI i))
      obtain ⟨w',hw',hq'⟩ := alive
      have hq : q∈xs := (eq_row w' hw' hq') ▸ hw'
      let copies := List.replicate (xs.count q) q
      let rest := clear xs q
      have sp : (copies++rest).Perm xs := split_row xs q
      have sw : ((base++copies)++rest).Perm (base++xs) := by
        rw [List.append_assoc]; exact sp.append_left base
      have fq : oracle q-tail base q=xs.count q := by rw [fit q, Nat.add_sub_cancel_left, tail_of_top eq_row]
      have new_fit : tailFits (base++copies) oracle rest := by
        intro a; rw [fit a,←tail_append,←tail_append]; exact (tail_perm sw a).symm
      have inc : 0<xs.count q := List.count_pos_iff.mpr hq
      have len : xs.count q+rest.length=xs.length := by simpa [copies] using sp.length_eq
      have nh : (base++copies).length+rest.length=n := by
        rw [List.length_append]; change base.length + (List.replicate _ q).length+rest.length=n
        rw [List.length_replicate]; omega
      obtain ⟨ok,ncost⟩ := ih (base++copies) rest new_fit
        (fun x hx i => lim x (clear_mem hx) i) nh (by omega)
      have hcount : rest.toFinset.card+1 = xs.toFinset.card := clear_card xs q hq
      simp only [loop, if_neg hn, Plan.run_bind, Plan.run_read, Plan.calls_bind, Plan.calls_read]
      change (Plan.run oracle (loop coords M n t (base++List.replicate (oracle q-tail base q) q))).Perm _ ∧
          first.calls oracle + (1+(loop coords M n t (base++List.replicate (oracle q-tail base q) q)).calls oracle) ≤ _
      rw [fq]
      refine ⟨ok.trans sw,?_⟩
      rw [←hcount, Nat.succ_mul]
      change first.calls oracle + (1+(loop coords M n t (base++copies)).calls oracle) ≤ _
      change first.calls oracle ≤ _ at queries
      omega

theorem peel_spec {M : Nat} (hM : 0<M) (coords : List I) (allI : ∀ i, i∈coords)
    (xs : List (Row I)) (lim : ∀ x∈xs, ∀ i, x i<M) :
    let plan := peel coords M xs.length
    (plan.run (tail xs)).Perm xs ∧
    plan.calls (tail xs) ≤ xs.toFinset.card*(coords.length*(Nat.log2 M+1)+1) := by
  classical
  have fit : tailFits [] (tail xs) xs := by intro q; simp [tail]
  simpa [peel] using loop_spec hM coords allI (tail xs) xs.length [] xs fit lim (by simp) le_rfl

end
end K635.Peel

namespace K635
noncomputable section

def coords (k : Nat) : List (I k) := Finset.univ.toList

theorem mem_coords {k} (i : I k) : i ∈ coords k := by simp [coords]
theorem length_coords (k : Nat) : (coords k).length = 2*(k+1) := by
  simp [coords,I,Port,Nat.two_mul]

def learn (k M : Nat) : Plan (Query k) Bool (List (Row k)) :=
  (inferN M).bind fun n =>
    (Plan.compile (inferTail M n) (Peel.peel (coords k) M n)).bind
      fun xs => .leaf (xs.map decodeRow)

theorem allGood {Q A R : Type} (p : Plan Q A R) : p.Good (fun _=>True) := by
  induction p with
  | leaf r => trivial
  | node q f ih => exact ⟨trivial,ih⟩

theorem learn_good {k M} (hM : 0<M) : (learn k M).Good (good M) := by
  apply Plan.good_bind (inferN_good hM)
  intro n; refine Plan.good_bind ?_ (fun _=>Plan.good_leaf _ _)
  exact Plan.good_compile _ _ (allGood _) (fun q _=> inferTail_good hM n q)

theorem learn_spec {k n M} (hM : 0<M) (a b : Fin n → Port k → Nat)
    (hn : n≤M) (hh : ∀ v i, a v i<M ∧ b v i<M) :
    ((learn k M).run (oracle a b)).Perm ((List.finRange n).map fun v=>(a v,b v)) ∧
    (learn k M).calls (oracle a b) ≤
      (2+4*(Finset.univ.image (fun v=>(a v,b v))).card*(2*(k+1)*(Nat.log2 M+1)+1))*L M := by
  classical
  let host := rows a b
  let quiz := Peel.peel (coords k) M n
  have he : (fun q => Plan.run (oracle a b) (inferTail M n q)) = Peel.tail host := by
    funext q
    rw [inferTail_run a b hM hn hh q]
    rfl
  have ps := Peel.peel_spec hM (coords k) mem_coords host (rangebound a b hh)
  have ph : Plan.run (Peel.tail host) quiz |>.Perm host := by
    dsimp only [host] at ps
    rw [card_rows] at ps
    exact ps.1
  have pc : Plan.calls (Peel.tail host) quiz ≤
      (Finset.univ.image (fun v=>(a v,b v))).card*(2*(k+1)*(Nat.log2 M+1)+1) := by
    dsimp only [host] at ps
    rw [card_rows,length_coords,distinct_rows] at ps
    exact ps.2
  have cr := Plan.calls_compile (oracle a b) (inferTail M n) quiz (allGood _) (4*L M)
    (fun q _=>inferTail_calls (oracle a b) n q)
  rw [he] at cr
  constructor
  · simp only [learn,Plan.run_bind,Plan.run_leaf,inferN_run a b hM hn hh,Plan.run_compile,he]
    rw [←row_perm a b]
    exact ph.map decodeRow
  · simp only [learn,Plan.calls_bind,inferN_run a b hM hn hh,Plan.calls_leaf,Nat.add_zero]
    have hnC := inferN_calls (M:=M) (oracle a b)
    calc
      _ ≤ 2*L M+quiz.calls (Peel.tail host)*(4*L M) := Nat.add_le_add hnC cr
      _ ≤ _ := by
        have lim := Nat.mul_le_mul_right (4*L M) pc
        calc
          _ ≤ 2*L M+_ := Nat.add_le_add_left lim _
          _ = _ := by ring

theorem physical_iff {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Port k→Fin n) (H : Fin n→Int) (hh : ∀x y,G.Adj x y→|H x-H y|=1) (q : Query k) :
    oracle (fun v=>(King633.label G p H v).1) (fun v=>(King633.label G p H v).2) q = true ↔
    King633.checkpoint G p H q.1 q.2.1 q.2.2 := by
  have hA : (fun v => (King633.label G p H v).1) =
      (fun v i => King633.distD n G (King633.heightColor H) v (p i)) :=
    funext fun v => funext fun i => (King633.label_eq_dir p cg hh v i).1
  have hB : (fun v => (King633.label G p H v).2) =
      (fun v i => King633.distD n G (King633.heightColor H) (p i) v) :=
    funext fun v => funext fun i => (King633.label_eq_dir p cg hh v i).2
  simp only [oracle,decide_eq_true_eq]
  rw [hA,hB]
  exact (King633.physicalCost cg p H hh q.1 q.2.1 q.2.2).symm

end
end K635

end PEqualNP.Outside.L_pcx_635_aux

open PEqualNP.Outside.L_pcx_635_aux

theorem PEqualNP.Outside.L_pcx_635 : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (k M : ℕ), 0 < M →
  let P := Fin (k+1)
  let Row := (P → ℕ) × (P → ℕ)
  let Query := (P → ℤ) × (P → ℤ) × ℕ
  let good := fun q : Query =>
    (∀ i, |q.1 i| ≤ (M : ℤ) ∧ |q.2.1 i| ≤ (M : ℤ)) ∧ q.2.2 ≤ 3*M*M
  ∃ (ask : List Bool → Option Query) (decode : List Bool → List Row),
    (∀ l q, ask l = some q → good q) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n) (H : Fin n → ℤ),
      n ≤ M → G.Connected → Function.Injective p →
      (∀ v z, G.Adj v z → |H v - H z| = 1) →
      let offset := fun (u : List (Fin n × Bool)) (j : ℕ) (v : Fin n) =>
        ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
      let reply := fun q : Query =>
        ∃ u : List (Fin n × Bool), u.length ≤ q.2.2 ∧
          (∀ j ≤ u.length, ∀ v z, G.Adj v z →
            (H v + 2 * offset u j v) % 3 ≠ (H z + 2 * offset u j z) % 3) ∧
          ∃ j ≤ u.length, ∀ i, q.1 i ≤ offset u j (p i) ∧
            offset u u.length (p i) ≤ -(q.2.1 i)
      let row := fun v : Fin n => Prod.mk
        (fun i : P => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat)
        (fun i : P => (((G.dist (p i) v : ℤ) - H v + H (p i)) / 2).toNat)
      let r := (Finset.univ.image row).card
      ∃ l : List Bool, ask l = none ∧
        (∀ j < l.length, ∃ q, ask (l.take j) = some q ∧
          (l[j]? = some true ↔ reply q)) ∧
        l.length ≤ (2 + 4*r*(2*(k+1)*(Nat.log2 M+1)+1)) * (Nat.log2 (3*M*M+1)+1) ∧
        (decode l).Perm ((List.finRange n).map row)
) := by
  classical
  intro k M hM
  let plan := K635.learn k M
  refine ⟨plan.ask,plan.decode,K635.Plan.ask_valid plan (K635.learn_good hM),?_⟩
  intro n G p H hn cg _hp hh
  let a := fun v => (King633.label G p H v).1
  let b := fun v => (King633.label G p H v).2
  let resp := K635.oracle a b
  let l := plan.answers resp
  have hb : ∀ v i, a v i < M ∧ b v i < M := by
    intro v i
    rcases King633.label_lt_card cg hh p v i with ⟨l,r⟩
    exact ⟨lt_of_lt_of_le l hn,lt_of_lt_of_le r hn⟩
  obtain ⟨hp,hc⟩ := K635.learn_spec hM a b hn hb
  refine ⟨l, K635.Plan.ask_end resp plan, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨q,hq,hr⟩ := K635.Plan.ask_answers resp plan j hj
    refine ⟨q,hq,hr.trans ((K635.physical_iff cg p H hh q).trans ?_)⟩
    dsimp only [King633.checkpoint,King633.legal,King633.offsetL]
    congr! 20
  · rw [K635.Plan.answers_length]
    convert! hc using 1
    congr! 10
  · rw [K635.Plan.decode_end]
    exact hp
