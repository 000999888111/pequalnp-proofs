import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2850_aux

def resStep {n m : Nat} (u v : Fin m → Fin n) (a b : Fin n) (e : Fin m) (s : Int) : Prop :=
  (s = 1 ∧ u e = a ∧ v e = b) ∨ (s = -1 ∧ v e = a ∧ u e = b)

def resCost {m : Nat} (f : Fin m → Int) (e : Fin m) (s : Int) : Int :=
  |f e + s| - |f e|

inductive Walk {n m : Nat} (u v : Fin m → Fin n) : Fin n → Fin n → Type
  | nil (a : Fin n) : Walk u v a a
  | cons {a b c : Fin n} (e : Fin m) (s : Int) (hs : resStep u v a b e s)
      (w : Walk u v b c) : Walk u v a c

def Walk.len {n m : Nat} {u v : Fin m → Fin n} : ∀ {a b : Fin n}, Walk u v a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ w => w.len + 1

def Walk.cost {n m : Nat} {u v : Fin m → Fin n} (f : Fin m → Int) :
    ∀ {a b : Fin n}, Walk u v a b → Int
  | _, _, .nil _ => 0
  | _, _, .cons e s _ w => resCost f e s + w.cost f

def Walk.append {n m : Nat} {u v : Fin m → Fin n} :
    ∀ {a b c : Fin n}, Walk u v a b → Walk u v b c → Walk u v a c
  | _, _, _, .nil _, w2 => w2
  | _, _, _, .cons e s hs w1, w2 => .cons e s hs (w1.append w2)

lemma Walk.len_append {n m : Nat} {u v : Fin m → Fin n} {a b c : Fin n}
    (w1 : Walk u v a b) (w2 : Walk u v b c) :
    (w1.append w2).len = w1.len + w2.len := by
  induction w1 with
  | nil _ => simp [Walk.append, Walk.len]
  | cons _ _ _ _ ih => simp [Walk.append, Walk.len, ih]; omega

lemma Walk.cost_append {n m : Nat} {u v : Fin m → Fin n} (f : Fin m → Int) {a b c : Fin n}
    (w1 : Walk u v a b) (w2 : Walk u v b c) :
    (w1.append w2).cost f = w1.cost f + w2.cost f := by
  induction w1 with
  | nil _ => simp [Walk.append, Walk.cost]
  | cons _ _ _ _ ih => simp [Walk.append, Walk.cost, ih, add_assoc]

def Walk.verts {n m : Nat} {u v : Fin m → Fin n} : ∀ {a b : Fin n}, Walk u v a b → List (Fin n)
  | _, _, .nil a => [a]
  | a, _, .cons _ _ _ w => a :: w.verts

def Walk.edges {n m : Nat} {u v : Fin m → Fin n} : ∀ {a b : Fin n}, Walk u v a b → List (Fin m)
  | _, _, .nil _ => []
  | _, _, .cons e _ _ w => e :: w.edges

lemma Walk.verts_length {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n} (w : Walk u v a b) :
    w.verts.length = w.len + 1 := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [Walk.verts, Walk.len, ih]

lemma Walk.start_mem_verts {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n} (w : Walk u v a b) :
    a ∈ w.verts := by
  cases w <;> simp [Walk.verts]

lemma Walk.end_mem_verts {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n} (w : Walk u v a b) :
    b ∈ w.verts := by
  induction w with
  | nil _ => simp [Walk.verts]
  | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

lemma Walk.edge_mem_verts {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n} (w : Walk u v a b)
    {e : Fin m} (he : e ∈ w.edges) : u e ∈ w.verts ∧ v e ∈ w.verts := by
  induction w with
  | nil _ => cases he
  | cons e' s hs w' ih =>
    simp only [Walk.edges, List.mem_cons] at he
    rcases he with rfl | hmem
    · rcases hs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ w'.start_mem_verts⟩
      · exact ⟨List.mem_cons_of_mem _ w'.start_mem_verts, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih hmem
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

lemma Walk.edges_nodup_of_verts_nodup {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n}
    (w : Walk u v a b) (hn : w.verts.Nodup) : w.edges.Nodup := by
  induction w with
  | nil _ => simp [Walk.edges]
  | cons e s hs w' ih =>
    simp only [Walk.verts, List.nodup_cons] at hn
    simp only [Walk.edges, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hmem
    obtain ⟨hu, hv⟩ := w'.edge_mem_verts hmem
    rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact hn.1 hu
    · exact hn.1 hv

lemma Walk.split_mem {n m : Nat} {u v : Fin m → Fin n} (f : Fin m → Int)
    {a b x : Fin n} (w : Walk u v a b) (hx : x ∈ w.verts) :
    ∃ (w1 : Walk u v a x) (w2 : Walk u v x b),
      w1.len + w2.len = w.len ∧ w1.cost f + w2.cost f = w.cost f := by
  induction w with
  | nil a =>
    simp only [Walk.verts, List.mem_singleton] at hx
    subst hx
    exact ⟨Walk.nil x, Walk.nil x, rfl, by simp [Walk.cost]⟩
  | cons e s hs w' ih =>
    simp only [Walk.verts, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨Walk.nil _, Walk.cons e s hs w', by simp [Walk.len], by simp [Walk.cost]⟩
    · obtain ⟨w1, w2, hlen, hcost⟩ := ih hmem
      exact ⟨Walk.cons e s hs w1, w2, by simp [Walk.len]; omega, by simp [Walk.cost]; linarith⟩

lemma Walk.cycle_of_not_nodup {n m : Nat} {u v : Fin m → Fin n} (f : Fin m → Int)
    {a b : Fin n} (w : Walk u v a b) (hnd : ¬ w.verts.Nodup) :
    ∃ (x : Fin n) (w1 : Walk u v a x) (c : Walk u v x x) (w2 : Walk u v x b),
      0 < c.len ∧ w1.len + c.len + w2.len = w.len ∧
      w1.cost f + c.cost f + w2.cost f = w.cost f := by
  induction w with
  | nil a =>
    exact absurd (List.nodup_singleton a) hnd
  | cons e s hs w' ih =>
    rename_i a0 b0 c0
    simp only [Walk.verts, List.nodup_cons, not_and] at hnd
    by_cases hmem : a0 ∈ w'.verts
    · obtain ⟨w1', w2', hlen, hcost⟩ := w'.split_mem f hmem
      exact ⟨a0, Walk.nil a0, Walk.cons e s hs w1', w2', by simp [Walk.len],
        by simp [Walk.len]; omega, by simp [Walk.cost]; linarith⟩
    · obtain ⟨x, w1', c, w2', hpos, hlen, hcost⟩ := ih (hnd hmem)
      exact ⟨x, Walk.cons e s hs w1', c, w2', hpos,
        by simp [Walk.len]; omega, by simp [Walk.cost]; linarith⟩

def Walk.delta {n m : Nat} {u v : Fin m → Fin n} :
    ∀ {a b : Fin n}, Walk u v a b → Fin m → Int
  | _, _, .nil _, _ => 0
  | _, _, .cons e s _ w, e' => (if e' = e then s else 0) + w.delta e'

lemma Walk.delta_eq_zero_of_not_mem {n m : Nat} {u v : Fin m → Fin n}
    {a b : Fin n} (w : Walk u v a b) {e : Fin m} (he : e ∉ w.edges) :
    w.delta e = 0 := by
  induction w with
  | nil _ => rfl
  | cons e' s _ w' ih =>
    simp only [Walk.edges, List.mem_cons, not_or] at he
    simp only [Walk.delta, he.1, ↓reduceIte, zero_add]
    exact ih he.2

lemma Walk.bal_delta {n m : Nat} {u v : Fin m → Fin n} {a b : Fin n}
    (w : Walk u v a b) (x : Fin n) :
    ((∑ e : Fin m, if v e = x then w.delta e else 0) -
     (∑ e : Fin m, if u e = x then w.delta e else 0)) =
      (if b = x then (1 : Int) else 0) - (if a = x then 1 else 0) := by
  induction w with
  | nil a => simp [Walk.delta]
  | cons e s hs w' ih =>
    rename_i a0 b0 c0
    have hsum1 : (∑ e' : Fin m, if v e' = x then (if e' = e then s else 0) + w'.delta e' else 0) =
        (if v e = x then s else 0) + ∑ e' : Fin m, if v e' = x then w'.delta e' else 0 := by
      have hite : ∀ e' : Fin m,
          (if v e' = x then (if e' = e then s else 0) + w'.delta e' else 0) =
          (if e' = e then (if v e' = x then s else 0) else 0) +
          (if v e' = x then w'.delta e' else 0) := by
        intro e'; split_ifs <;> omega
      simp_rw [hite]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hsum2 : (∑ e' : Fin m, if u e' = x then (if e' = e then s else 0) + w'.delta e' else 0) =
        (if u e = x then s else 0) + ∑ e' : Fin m, if u e' = x then w'.delta e' else 0 := by
      have hite : ∀ e' : Fin m,
          (if u e' = x then (if e' = e then s else 0) + w'.delta e' else 0) =
          (if e' = e then (if u e' = x then s else 0) else 0) +
          (if u e' = x then w'.delta e' else 0) := by
        intro e'; split_ifs <;> omega
      simp_rw [hite]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    dsimp [Walk.delta]
    rw [hsum1, hsum2]
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · split_ifs at ih ⊢ <;> linarith
    · split_ifs at ih ⊢ <;> linarith

lemma Walk.cost_eq_sum_diff {n m : Nat} {u v : Fin m → Fin n} (f : Fin m → Int)
    {a b : Fin n} (w : Walk u v a b) (hnd : w.edges.Nodup) :
    (∑ e : Fin m, (|f e + w.delta e| - |f e|)) = w.cost f := by
  induction w with
  | nil _ => simp [Walk.delta, Walk.cost]
  | cons e s _ w' ih =>
    simp only [Walk.edges, List.nodup_cons] at hnd
    have h0 : w'.delta e = 0 := w'.delta_eq_zero_of_not_mem hnd.1
    have hsplit : (∑ e' : Fin m, (|f e' + ((if e' = e then s else 0) + w'.delta e')| - |f e'|)) =
        (∑ e' : Fin m, (|f e' + w'.delta e'| - |f e'|)) +
        ((|f e + (s + w'.delta e)| - |f e|) - (|f e + w'.delta e| - |f e|)) := by
      have heq : (∑ e' : Fin m, (|f e' + ((if e' = e then s else 0) + w'.delta e')| - |f e'|)) -
          (∑ e' : Fin m, (|f e' + w'.delta e'| - |f e'|)) =
          ∑ e' : Fin m, if e' = e then
            (|f e' + (s + w'.delta e')| - |f e'|) - (|f e' + w'.delta e'| - |f e'|) else 0 := by
        rw [← Finset.sum_sub_distrib]
        congr 1; ext e'
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_ite_eq'] at heq
      simp only [Finset.mem_univ, ↓reduceIte] at heq
      linarith
    dsimp [Walk.delta, Walk.cost, resCost]
    rw [hsplit, ih hnd.2, h0]
    simp only [add_zero, sub_self, sub_zero]
    linarith

lemma no_neg_cycle {n m : Nat} (u v : Fin m → Fin n) (side : Fin n → Bool)
    (hBip : ∀ e, side (u e) ≠ side (v e))
    (f0 : Fin m → Int)
    (hmin : ∀ f : Fin m → Int,
      (∀ x : Fin n,
        (∑ e : Fin m, if v e = x then f e else 0) - (∑ e : Fin m, if u e = x then f e else 0) =
        (∑ e : Fin m, if v e = x then f0 e else 0) - (∑ e : Fin m, if u e = x then f0 e else 0)) →
      (∑ e : Fin m, (f0 e).natAbs) ≤ (∑ e : Fin m, (f e).natAbs)) :
    ∀ {a : Fin n} (c : Walk u v a a), 0 ≤ c.cost f0 := by
  classical
  by_contra hneg
  push_neg at hneg
  obtain ⟨a0, c0, hc0⟩ := hneg
  have hex : ∃ r : Nat, 0 < r ∧ ∃ a : Fin n, ∃ c : Walk u v a a, c.len = r ∧ c.cost f0 < 0 := by
    cases c0 with
    | nil _ => simp [Walk.cost] at hc0
    | cons e s hs w' => exact ⟨w'.len + 1, by omega, _, .cons e s hs w', rfl, hc0⟩
  let r := Nat.find hex
  obtain ⟨hr_pos, a, c, hclen, hccost⟩ := Nat.find_spec hex
  have hr_min : ∀ r' < r, ¬ (0 < r' ∧ ∃ a' : Fin n, ∃ c' : Walk u v a' a', c'.len = r' ∧ c'.cost f0 < 0) :=
    fun r' hr' => Nat.find_min hex hr'
  cases c with
  | nil _ => simp [Walk.len] at hclen; omega
  | cons e s hs w' =>
    rename_i b
    have hw'_nd : w'.verts.Nodup := by
      by_contra hnd
      obtain ⟨x, w1', c1, w2', hc1_pos, hlen', hcost'⟩ := w'.cycle_of_not_nodup f0 hnd
      let c2 : Walk u v a a := (Walk.cons e s hs w1').append w2'
      have hc2_len : c2.len = w1'.len + 1 + w2'.len := by
        simp [c2, Walk.len_append, Walk.len]
      have hc2_cost : c2.cost f0 = resCost f0 e s + w1'.cost f0 + w2'.cost f0 := by
        simp [c2, Walk.cost_append, Walk.cost, add_assoc]
      simp only [Walk.len] at hclen
      simp only [Walk.cost] at hccost
      by_cases h1 : c1.cost f0 < 0
      · exact hr_min c1.len (by omega) ⟨hc1_pos, x, c1, rfl, h1⟩
      · exact hr_min c2.len (by omega) ⟨by omega, a, c2, rfl, by linarith⟩
    have hce_nd : (Walk.cons e s hs w').edges.Nodup := by
      simp only [Walk.edges, List.nodup_cons]
      refine ⟨?_, w'.edges_nodup_of_verts_nodup hw'_nd⟩
      intro he_mem
      cases w' with
      | nil _ => cases he_mem
      | cons e' s' hs' w'' =>
        rename_i c'
        simp only [Walk.verts, List.nodup_cons] at hw'_nd
        simp only [Walk.edges, List.mem_cons] at he_mem
        rcases he_mem with rfl | he_in
        · have hab_ne : a ≠ b := by
            intro h; subst h
            rcases hs with ⟨_, hu, hv⟩ | ⟨_, hv, hu⟩ <;> exact hBip e (by rw [hu, hv])
          have hc'_eq : c' = a := by
            rcases hs with ⟨_, hu, hv⟩ | ⟨_, hv, hu⟩ <;> rcases hs' with ⟨_, hu', hv'⟩ | ⟨_, hv', hu'⟩
            · exact absurd (hu'.trans hv.symm) (fun h => hBip e (by rw [h]))
            · exact hu'.symm.trans hu
            · exact hv'.symm.trans hv
            · exact absurd (hv'.trans hu.symm) (fun h => hBip e (by rw [h]))
          subst hc'_eq
          cases w'' with
          | nil _ =>
            simp only [Walk.cost] at hccost
            have hs_opp : s' = -s := by
              rcases hs with ⟨rfl, hu, hv⟩ | ⟨rfl, hv, hu⟩ <;> rcases hs' with ⟨rfl, hu', hv'⟩ | ⟨rfl, hv', hu'⟩
              · exact absurd (hu'.trans hv.symm) (fun h => hBip e (by rw [h]))
              · rfl
              · rfl
              · exact absurd (hv'.trans hu.symm) (fun h => hBip e (by rw [h]))
            subst hs_opp
            dsimp [resCost] at hccost
            have h2abs : 2 * |f0 e| ≤ |f0 e + 1| + |f0 e + -1| := by
              by_cases hp : 0 < f0 e
              · rw [abs_of_pos hp, abs_of_pos (by omega : 0 < f0 e + 1), abs_of_nonneg (by omega : 0 ≤ f0 e + -1)]
                omega
              · by_cases hn' : f0 e < 0
                · rw [abs_of_neg hn', abs_of_nonpos (by omega : f0 e + 1 ≤ 0), abs_of_neg (by omega : f0 e + -1 < 0)]
                  omega
                · have hz : f0 e = 0 := by omega
                  simp [hz]
            rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · linarith
            · have : -(-1 : Int) = 1 := rfl
              rw [this] at hccost
              linarith
          | cons e'' s'' hs'' w''' =>
            simp only [Walk.verts, List.nodup_cons] at hw'_nd
            exact hw'_nd.2.1 w'''.end_mem_verts
        · obtain ⟨hu, hv⟩ := w''.edge_mem_verts he_in
          rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact hw'_nd.1 hv
          · exact hw'_nd.1 hu
    let cfull : Walk u v a a := .cons e s hs w'
    let f1 : Fin m → Int := fun e' => f0 e' + cfull.delta e'
    have hbal1 : ∀ x : Fin n,
        (∑ e' : Fin m, if v e' = x then f1 e' else 0) -
        (∑ e' : Fin m, if u e' = x then f1 e' else 0) =
        (∑ e' : Fin m, if v e' = x then f0 e' else 0) -
        (∑ e' : Fin m, if u e' = x then f0 e' else 0) := by
      intro x
      have hs1 : (∑ e' : Fin m, if v e' = x then f0 e' + cfull.delta e' else 0) =
          (∑ e' : Fin m, if v e' = x then f0 e' else 0) +
          (∑ e' : Fin m, if v e' = x then cfull.delta e' else 0) := by
        rw [← Finset.sum_add_distrib]; congr 1; ext e'; split_ifs <;> omega
      have hs2 : (∑ e' : Fin m, if u e' = x then f0 e' + cfull.delta e' else 0) =
          (∑ e' : Fin m, if u e' = x then f0 e' else 0) +
          (∑ e' : Fin m, if u e' = x then cfull.delta e' else 0) := by
        rw [← Finset.sum_add_distrib]; congr 1; ext e'; split_ifs <;> omega
      have hbd := cfull.bal_delta x
      dsimp [f1]; rw [hs1, hs2]; linarith
    have hle := hmin f1 hbal1
    have hdiff : (∑ e' : Fin m, ((f1 e').natAbs : Int)) - (∑ e' : Fin m, ((f0 e').natAbs : Int)) =
        cfull.cost f0 := by
      rw [← Finset.sum_sub_distrib]
      have heq : ∀ e' : Fin m, ((f1 e').natAbs : Int) - ((f0 e').natAbs : Int) =
          |f0 e' + cfull.delta e'| - |f0 e'| := by
        intro e'; simp [f1, Int.natCast_natAbs]
      simp_rw [heq]
      exact cfull.cost_eq_sum_diff f0 hce_nd
    have hle_int : (∑ e' : Fin m, ((f0 e').natAbs : Int)) ≤ (∑ e' : Fin m, ((f1 e').natAbs : Int)) := by
      exact_mod_cast hle
    linarith

def relaxEdge {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) (acc : Int) (e : Fin m) : Int :=
  let c1 := if v e = b then min acc (d (u e) + resCost f e 1) else acc
  if u e = b then min c1 (d (v e) + resCost f e (-1)) else c1

def bfNext {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int) (d : Fin n → Int) (b : Fin n) : Int :=
  (List.finRange m).foldl (relaxEdge u v f d b) (d b)

def bfDist {n m : Nat} (u v : Fin m → Fin n) (side : Fin n → Bool) (f : Fin m → Int) :
    Nat → Fin n → Int
  | 0, x => if side x then 1 else 0
  | k + 1, x => bfNext u v f (bfDist u v side f k) x

lemma relax_le_acc {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) (acc : Int) (e : Fin m) :
    relaxEdge u v f d b acc e ≤ acc := by
  dsimp [relaxEdge]
  split_ifs <;> omega

lemma foldl_relax_le_init {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) (l : List (Fin m)) (acc : Int) :
    l.foldl (relaxEdge u v f d b) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons e t ih => exact le_trans (ih _) (relax_le_acc u v f d b acc e)

lemma foldl_relax_le_mem {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) (l : List (Fin m)) (acc : Int)
    {e : Fin m} (he : e ∈ l) :
    l.foldl (relaxEdge u v f d b) acc ≤ relaxEdge u v f d b acc e := by
  induction l generalizing acc with
  | nil => cases he
  | cons e' t ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | ht
    · exact foldl_relax_le_init u v f d b t _
    · have h1 := ih (relaxEdge u v f d b acc e') ht
      have h2 : relaxEdge u v f d b (relaxEdge u v f d b acc e') e ≤ relaxEdge u v f d b acc e := by
        have hle := relax_le_acc u v f d b acc e'
        dsimp [relaxEdge]
        split_ifs <;> omega
      exact le_trans h1 h2

lemma bfNext_le_self {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) : bfNext u v f d b ≤ d b :=
  foldl_relax_le_init u v f d b _ _

lemma bfNext_le_arc {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) {a b : Fin n} {e : Fin m} {s : Int} (hs : resStep u v a b e s) :
    bfNext u v f d b ≤ d a + resCost f e s := by
  have h1 := foldl_relax_le_mem u v f d b (List.finRange m) (d b) (List.mem_finRange e)
  have h2 : relaxEdge u v f d b (d b) e ≤ d a + resCost f e s := by
    dsimp [relaxEdge]
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  exact le_trans h1 h2

lemma foldl_relax_cases {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (d : Fin n → Int) (b : Fin n) (l : List (Fin m)) (acc : Int) :
    l.foldl (relaxEdge u v f d b) acc = acc ∨
    ∃ (a : Fin n) (e : Fin m) (s : Int), resStep u v a b e s ∧
      l.foldl (relaxEdge u v f d b) acc = d a + resCost f e s := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons e t ih =>
    rcases ih (relaxEdge u v f d b acc e) with heq | hstep
    · simp only [List.foldl_cons]
      rw [heq]
      dsimp [relaxEdge]
      split_ifs with h1 h2 h3
      · by_cases hm1 : min acc (d (u e) + resCost f e 1) ≤ d (v e) + resCost f e (-1)
        · rw [min_eq_left hm1]
          by_cases hm2 : acc ≤ d (u e) + resCost f e 1
          · rw [min_eq_left hm2]; exact Or.inl rfl
          · rw [min_eq_right (le_of_not_ge hm2)]
            exact Or.inr ⟨u e, e, 1, Or.inl ⟨rfl, rfl, h2⟩, rfl⟩
        · rw [min_eq_right (le_of_not_ge hm1)]
          exact Or.inr ⟨v e, e, -1, Or.inr ⟨rfl, rfl, h1⟩, rfl⟩
      · by_cases hm3 : acc ≤ d (v e) + resCost f e (-1)
        · rw [min_eq_left hm3]; exact Or.inl rfl
        · rw [min_eq_right (le_of_not_ge hm3)]
          exact Or.inr ⟨v e, e, -1, Or.inr ⟨rfl, rfl, h1⟩, rfl⟩
      · by_cases hm2 : acc ≤ d (u e) + resCost f e 1
        · rw [min_eq_left hm2]; exact Or.inl rfl
        · rw [min_eq_right (le_of_not_ge hm2)]
          exact Or.inr ⟨u e, e, 1, Or.inl ⟨rfl, rfl, h3⟩, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr hstep

lemma resCost_odd {m : Nat} (f : Fin m → Int) (e : Fin m) {s : Int} (hs : s = 1 ∨ s = -1) :
    resCost f e s % 2 = 1 := by
  dsimp [resCost]
  rcases hs with rfl | rfl
  · by_cases h : 0 ≤ f e
    · have h1 : 0 ≤ f e + 1 := by omega
      rw [abs_of_nonneg h, abs_of_nonneg h1]; omega
    · have h1 : f e < 0 := by omega
      have h2 : f e + 1 ≤ 0 := by omega
      rw [abs_of_neg h1, abs_of_nonpos h2]; omega
  · by_cases h : 0 < f e
    · have h1 : 0 ≤ f e + -1 := by omega
      rw [abs_of_pos h, abs_of_nonneg h1]; omega
    · have h1 : f e ≤ 0 := by omega
      have h2 : f e + -1 < 0 := by omega
      rw [abs_of_nonpos h1, abs_of_neg h2]; omega

lemma bfDist_parity {n m : Nat} (u v : Fin m → Fin n) (side : Fin n → Bool)
    (hBip : ∀ e, side (u e) ≠ side (v e)) (f : Fin m → Int) (k : Nat) (x : Fin n) :
    bfDist u v side f k x % 2 = if side x then 1 else 0 := by
  induction k generalizing x with
  | zero =>
    dsimp [bfDist]
    cases side x <;> decide
  | succ k ih =>
    dsimp [bfDist, bfNext]
    rcases foldl_relax_cases u v f (bfDist u v side f k) x (List.finRange m) (bfDist u v side f k x) with
      heq | ⟨a, e, s, hs, heq⟩
    · rw [heq]; exact ih x
    · rw [heq]
      have hpa := ih a
      have hodd : resCost f e s % 2 = 1 := resCost_odd f e (by rcases hs with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
      have hne : side a ≠ side x := by
        rcases hs with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact hBip e
        · exact (hBip e).symm
      rw [Int.add_emod, hpa, hodd]
      cases hsa : side a <;> cases hsx : side x <;> simp_all

lemma bfDist_achieved {n m : Nat} (u v : Fin m → Fin n) (side : Fin n → Bool)
    (f : Fin m → Int) (k : Nat) (x : Fin n) :
    ∃ (y : Fin n) (w : Walk u v y x),
      w.len ≤ k ∧ (if side y then (1 : Int) else 0) + w.cost f = bfDist u v side f k x := by
  induction k generalizing x with
  | zero =>
    exact ⟨x, .nil x, le_rfl, by simp [bfDist, Walk.cost]⟩
  | succ k ih =>
    dsimp [bfDist, bfNext]
    rcases foldl_relax_cases u v f (bfDist u v side f k) x (List.finRange m) (bfDist u v side f k x) with
      heq | ⟨a, e, s, hs, heq⟩
    · rw [heq]
      obtain ⟨y, w, hlen, hcost⟩ := ih x
      exact ⟨y, w, by omega, hcost⟩
    · rw [heq]
      obtain ⟨y, w, hlen, hcost⟩ := ih a
      refine ⟨y, w.append (.cons e s hs (.nil x)), ?_, ?_⟩
      · simp [Walk.len_append, Walk.len]; omega
      · simp [Walk.cost_append, Walk.cost]; linarith

lemma bfDist_le_walk {n m : Nat} (u v : Fin m → Fin n) (side : Fin n → Bool)
    (f : Fin m → Int) {y x : Fin n} (w : Walk u v y x) :
    ∀ k : Nat, w.len ≤ k → bfDist u v side f k x ≤ (if side y then (1 : Int) else 0) + w.cost f := by
  have hstep : ∀ k (z : Fin n), bfDist u v side f (k + 1) z ≤ bfDist u v side f k z :=
    fun k z => bfNext_le_self u v f (bfDist u v side f k) z
  have hmono : ∀ k1 k2 (z : Fin n), k1 ≤ k2 → bfDist u v side f k2 z ≤ bfDist u v side f k1 z := by
    intro k1 k2 z hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (hstep _ z) ih
  have hwalk : ∀ {a b : Fin n} (w : Walk u v a b) (k : Nat),
      bfDist u v side f (k + w.len) b ≤ bfDist u v side f k a + w.cost f := by
    intro a b w
    induction w with
    | nil a => intro k; simp [Walk.len, Walk.cost]
    | cons e s hs w' ih =>
      rename_i a0 b0 c0
      intro k
      have h1 : bfDist u v side f (k + 1) b0 ≤ bfDist u v side f k a0 + resCost f e s :=
        bfNext_le_arc u v f (bfDist u v side f k) hs
      have h2 := ih (k + 1)
      have hidx : k + 1 + w'.len = k + (Walk.cons e s hs w').len := by simp [Walk.len]; omega
      rw [hidx] at h2
      simp only [Walk.cost]
      linarith
  intro k hle
  have h1 := hmono w.len k x hle
  have h2 := hwalk w 0
  simp only [Nat.zero_add, bfDist] at h2
  linarith

lemma shorten_walk {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int)
    (hno : ∀ {a : Fin n} (c : Walk u v a a), 0 ≤ c.cost f) :
    ∀ r : Nat, ∀ {y x : Fin n} (w : Walk u v y x), w.len = r →
      ∃ w' : Walk u v y x, w'.len < n ∧ w'.cost f ≤ w.cost f := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro y x w hlen
    by_cases hlt : w.len < n
    · exact ⟨w, hlt, le_rfl⟩
    · have hnd : ¬ w.verts.Nodup := by
        intro hnodup
        have hcard : w.verts.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
        rw [w.verts_length, Fintype.card_fin] at hcard
        omega
      obtain ⟨z, w1, c, w2, hc_pos, hlen', hcost'⟩ := w.cycle_of_not_nodup f hnd
      let w0 := w1.append w2
      have hw0_len : w0.len < r := by simp [w0, Walk.len_append]; omega
      have hw0_cost : w0.cost f ≤ w.cost f := by
        have hc0 := hno c
        simp only [w0, Walk.cost_append]
        linarith
      obtain ⟨w', hw'_lt, hw'_cost⟩ := ih w0.len hw0_len w0 rfl
      exact ⟨w', hw'_lt, le_trans hw'_cost hw0_cost⟩

lemma sum_flow_diff_eq {n m : Nat} (u v : Fin m → Fin n) (f : Fin m → Int) (h : Fin n → Int) :
    (∑ e : Fin m, f e * (h (v e) - h (u e))) =
      ∑ a : Fin n, h a *
        ((∑ e : Fin m, if v e = a then f e else 0) - (∑ e : Fin m, if u e = a then f e else 0)) := by
  have h1 : (∑ a : Fin n, h a * (∑ e : Fin m, if v e = a then f e else 0)) =
      ∑ e : Fin m, f e * h (v e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext e
    have : (∑ a : Fin n, h a * (if v e = a then f e else 0)) =
        ∑ a : Fin n, if a = v e then f e * h a else 0 := by
      congr 1; ext a
      by_cases ha : a = v e
      · subst ha; simp [mul_comm]
      · simp [ha, Ne.symm ha]
    rw [this, Finset.sum_ite_eq']
    simp
  have h2 : (∑ a : Fin n, h a * (∑ e : Fin m, if u e = a then f e else 0)) =
      ∑ e : Fin m, f e * h (u e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext e
    have : (∑ a : Fin n, h a * (if u e = a then f e else 0)) =
        ∑ a : Fin n, if a = u e then f e * h a else 0 := by
      congr 1; ext a
      by_cases ha : a = u e
      · subst ha; simp [mul_comm]
      · simp [ha, Ne.symm ha]
    rw [this, Finset.sum_ite_eq']
    simp
  have hsub : (∑ a : Fin n, h a *
      ((∑ e : Fin m, if v e = a then f e else 0) - (∑ e : Fin m, if u e = a then f e else 0))) =
      (∑ a : Fin n, h a * (∑ e : Fin m, if v e = a then f e else 0)) -
      (∑ a : Fin n, h a * (∑ e : Fin m, if u e = a then f e else 0)) := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext a; ring
  rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
  congr 1; ext e; ring

end PEqualNP.Outside.L_lib_2850_aux

theorem PEqualNP.Outside.L_lib_2850 : (∀ n m : Nat, let V := Fin n
  let E := Fin m
  ∀ (u v : E → V) (side : V → Bool) (w : E → Nat),
    (∀ e, side (u e) ≠ side (v e)) →
    let d := fun (h : V → Int) (e : E) => h (v e) - h (u e)
    let legal := fun h => ∀ e, |d h e| = 1
    let loss := fun h => ∑ e : E, if d h e = 1 then 0 else w e
    let bal := fun (f : E → Int) (a : V) =>
      (∑ e : E, if v e = a then f e else 0) - (∑ e : E, if u e = a then f e else 0)
    let ships := fun f => bal f = bal (fun e => (w e : Int))
    let length := fun (f : E → Int) => ∑ e : E, (f e).natAbs
    ∃ k t : Nat,
      (∃ h, legal h ∧ loss h = k) ∧ (∃ f, ships f ∧ length f = t) ∧
      (∀ h, legal h → k ≤ loss h) ∧ (∀ f, ships f → t ≤ length f) ∧
      2*k+t = (∑ e : E, w e) ∧
      ∀ f, ships f → length f = t → ∀ h, legal h →
        (loss h = k ↔ ∀ e, f e * d h e = |f e|)) := by
  classical
  intro n m V E u v side w hBip d legal loss bal ships length
  have hex_f : ∃ t : Nat, ∃ f : E → Int, ships f ∧ length f = t :=
    ⟨length (fun e => (w e : Int)), fun e => (w e : Int), rfl, rfl⟩
  let t := Nat.find hex_f
  obtain ⟨f0, hf0_ships, hf0_len⟩ := Nat.find_spec hex_f
  have hf0_min : ∀ f : E → Int, ships f → length f0 ≤ length f := by
    intro f hfs
    rw [hf0_len]
    exact Nat.find_min' hex_f ⟨f, hfs, rfl⟩
  have hno : ∀ {a : V} (c : PEqualNP.Outside.L_lib_2850_aux.Walk u v a a),
      0 ≤ c.cost f0 := by
    apply PEqualNP.Outside.L_lib_2850_aux.no_neg_cycle u v side hBip f0
    intro f hbal
    exact hf0_min f (funext hbal |>.trans hf0_ships)
  let h0 : V → Int := PEqualNP.Outside.L_lib_2850_aux.bfDist u v side f0 n
  have h0_eq : ∀ x : V, PEqualNP.Outside.L_lib_2850_aux.bfDist u v side f0 (n + 1) x = h0 x := by
    intro x
    apply le_antisymm
    · exact PEqualNP.Outside.L_lib_2850_aux.bfNext_le_self u v f0 h0 x
    · obtain ⟨y, wk, _, hcost⟩ := PEqualNP.Outside.L_lib_2850_aux.bfDist_achieved u v side f0 (n + 1) x
      obtain ⟨wk', hlt, hle⟩ := PEqualNP.Outside.L_lib_2850_aux.shorten_walk u v f0 hno wk.len wk rfl
      have h1 := PEqualNP.Outside.L_lib_2850_aux.bfDist_le_walk u v side f0 wk' n (Nat.le_of_lt hlt)
      linarith
  have h0_arc : ∀ {a b : V} {e : E} {s : Int},
      PEqualNP.Outside.L_lib_2850_aux.resStep u v a b e s →
      h0 b ≤ h0 a + PEqualNP.Outside.L_lib_2850_aux.resCost f0 e s := by
    intro a b e s hs
    rw [← h0_eq b]
    exact PEqualNP.Outside.L_lib_2850_aux.bfNext_le_arc u v f0 h0 hs
  have h0_legal : legal h0 := by
    intro e
    have h1 := h0_arc (Or.inl ⟨rfl, rfl, rfl⟩ : PEqualNP.Outside.L_lib_2850_aux.resStep u v (u e) (v e) e 1)
    have h2 := h0_arc (Or.inr ⟨rfl, rfl, rfl⟩ : PEqualNP.Outside.L_lib_2850_aux.resStep u v (v e) (u e) e (-1))
    dsimp [PEqualNP.Outside.L_lib_2850_aux.resCost] at h1 h2
    have hpu := PEqualNP.Outside.L_lib_2850_aux.bfDist_parity u v side hBip f0 n (u e)
    have hpv := PEqualNP.Outside.L_lib_2850_aux.bfDist_parity u v side hBip f0 n (v e)
    have hne := hBip e
    have hc1 : |f0 e + 1| - |f0 e| ≤ 1 := by
      have := abs_add_le (f0 e) 1; norm_num at this; linarith
    have hc2 : |f0 e + -1| - |f0 e| ≤ 1 := by
      have := abs_add_le (f0 e) (-1); norm_num at this; linarith
    have hd_le : h0 (v e) - h0 (u e) ≤ 1 := by linarith
    have hd_ge : -1 ≤ h0 (v e) - h0 (u e) := by linarith
    have hd_ne0 : h0 (v e) - h0 (u e) ≠ 0 := by
      cases hsu : side (u e) <;> cases hsv : side (v e) <;> simp_all
      · change h0 (u e) % 2 = 0 at hpu
        change h0 (v e) % 2 = 1 at hpv
        omega
      · change h0 (u e) % 2 = 1 at hpu
        change h0 (v e) % 2 = 0 at hpv
        omega
    dsimp [d]
    rw [abs_eq (by norm_num : (0 : Int) ≤ 1)]
    omega
  have h0_cs : ∀ e : E, f0 e * d h0 e = |f0 e| := by
    intro e
    have hl := h0_legal e
    dsimp [d] at hl ⊢
    by_cases hp : 0 < f0 e
    · have h2 := h0_arc (Or.inr ⟨rfl, rfl, rfl⟩ : PEqualNP.Outside.L_lib_2850_aux.resStep u v (v e) (u e) e (-1))
      dsimp [PEqualNP.Outside.L_lib_2850_aux.resCost] at h2
      rw [abs_of_pos hp, abs_of_nonneg (by omega : 0 ≤ f0 e + -1)] at h2
      have hde : h0 (v e) - h0 (u e) = 1 := by
        rw [abs_eq (by norm_num : (0 : Int) ≤ 1)] at hl; omega
      rw [hde, mul_one, abs_of_pos hp]
    · by_cases hn' : f0 e < 0
      · have h1 := h0_arc (Or.inl ⟨rfl, rfl, rfl⟩ : PEqualNP.Outside.L_lib_2850_aux.resStep u v (u e) (v e) e 1)
        dsimp [PEqualNP.Outside.L_lib_2850_aux.resCost] at h1
        rw [abs_of_neg hn', abs_of_nonpos (by omega : f0 e + 1 ≤ 0)] at h1
        have hde : h0 (v e) - h0 (u e) = -1 := by
          rw [abs_eq (by norm_num : (0 : Int) ≤ 1)] at hl; omega
        rw [hde, mul_neg_one, abs_of_neg hn']
      · have hz : f0 e = 0 := by omega
        simp [hz]
  have hduality : ∀ f : E → Int, ships f → ∀ h : V → Int, legal h →
      ((∑ e : E, w e : Nat) : Int) - 2 * (loss h : Int) = ∑ e : E, f e * d h e := by
    intro f hf h hh
    have h1 := PEqualNP.Outside.L_lib_2850_aux.sum_flow_diff_eq u v f h
    have h2 := PEqualNP.Outside.L_lib_2850_aux.sum_flow_diff_eq u v (fun e => (w e : Int)) h
    have hbal_eq : (∑ a : V, h a * bal f a) = ∑ a : V, h a * bal (fun e => (w e : Int)) a := by
      congr 1; ext a; rw [congrFun hf a]
    have hsum_eq : (∑ e : E, f e * d h e) = ∑ e : E, (w e : Int) * d h e := by
      dsimp [d]
      rw [h1, h2]
      exact hbal_eq
    rw [hsum_eq]
    have hterm : ∀ e : E, ((w e : Int) - 2 * ((if d h e = 1 then 0 else w e : Nat) : Int)) =
        (w e : Int) * d h e := by
      intro e
      have hl := hh e
      rw [abs_eq (by norm_num : (0 : Int) ≤ 1)] at hl
      rcases hl with hpos | hneg
      · simp [hpos]
      · simp [hneg]; ring
    have hcast1 : ((∑ e : E, w e : Nat) : Int) = ∑ e : E, (w e : Int) := by push_cast; rfl
    have hcast2 : (loss h : Int) = ∑ e : E, ((if d h e = 1 then 0 else w e : Nat) : Int) := by
      dsimp [loss]; push_cast; rfl
    rw [hcast1, hcast2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext e
    exact hterm e
  have hweak : ∀ f : E → Int, ships f → ∀ h : V → Int, legal h →
      (∑ e : E, w e) ≤ 2 * loss h + length f ∧
      (2 * loss h + length f = ∑ e : E, w e ↔ ∀ e : E, f e * d h e = |f e|) := by
    intro f hf h hh
    have hd := hduality f hf h hh
    have hlen_cast : (length f : Int) = ∑ e : E, |f e| := by
      dsimp [length]; push_cast; rfl
    have hle_term : ∀ e : E, f e * d h e ≤ |f e| := by
      intro e
      have hl := hh e
      rw [abs_eq (by norm_num : (0 : Int) ≤ 1)] at hl
      rcases hl with hpos | hneg
      · rw [hpos, mul_one]; exact le_abs_self (f e)
      · rw [hneg, mul_neg_one]; exact neg_le_abs (f e)
    have hdiff_sum : (∑ e : E, (|f e| - f e * d h e)) =
        (2 * (loss h : Int) + (length f : Int)) - ((∑ e : E, w e : Nat) : Int) := by
      rw [Finset.sum_sub_distrib, ← hlen_cast, ← hd]; ring
    have hnonneg : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ |f e| - f e * d h e :=
      fun e _ => sub_nonneg.mpr (hle_term e)
    have hsum_nonneg : 0 ≤ ∑ e : E, (|f e| - f e * d h e) := Finset.sum_nonneg hnonneg
    constructor
    · omega
    · constructor
      · intro heq e
        have hzero : (∑ e' : E, (|f e'| - f e' * d h e')) = 0 := by omega
        have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero e (Finset.mem_univ e)
        linarith
      · intro hall
        have hzero : (∑ e' : E, (|f e'| - f e' * d h e')) = 0 := by
          apply Finset.sum_eq_zero
          intro e _; rw [hall e, sub_self]
        omega
  let k := loss h0
  have hstrong : 2 * k + t = ∑ e : E, w e := by
    dsimp [k, t]
    rw [← hf0_len]
    exact (hweak f0 hf0_ships h0 h0_legal).2.mpr h0_cs
  refine ⟨k, t, ⟨h0, h0_legal, rfl⟩, ⟨f0, hf0_ships, hf0_len⟩, ?_, ?_, hstrong, ?_⟩
  · intro h hh
    have hw := (hweak f0 hf0_ships h hh).1
    omega
  · intro f hf
    have hw := (hweak f hf h0 h0_legal).1
    omega
  · intro f hf hflen h hh
    have ⟨_, hiff⟩ := hweak f hf h hh
    rw [← hiff, hflen]
    omega
