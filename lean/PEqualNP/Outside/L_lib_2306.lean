import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2306_aux

namespace S2130

lemma exists_min_int {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (f : α → ℤ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases hle : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact le_refl _
        · exact le_trans hle (hmin y hy)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · omega
        · exact hmin y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by rw [Finset.mem_singleton.1 hy]⟩

def pathEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: tl => (a, b) :: pathEdges (b :: tl)

lemma mem_pathEdges_append_right {V : Type*} (M N : List V) {e : V × V}
    (he : e ∈ pathEdges N) : e ∈ pathEdges (M ++ N) := by
  induction M with
  | nil => exact he
  | cons a tl ih =>
    cases h : tl ++ N with
    | nil =>
      have : N = [] := (List.append_eq_nil_iff.1 h).2
      subst this; cases he
    | cons b r =>
      have h1 : (a :: tl) ++ N = a :: b :: r := by simp [h]
      rw [h1, pathEdges]
      exact List.mem_cons_of_mem _ (h ▸ ih)

lemma mem_pathEdges_append_singleton {V : Type*} (L : List V) (c : V) {e : V × V}
    (he : e ∈ pathEdges (L ++ [c])) : e ∈ pathEdges L ∨ (L.getLast? = some e.1 ∧ e.2 = c) := by
  induction L with
  | nil => simp [pathEdges] at he
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, pathEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
      right
      cases he
      exact ⟨rfl, rfl⟩
    | cons b tl' =>
      simp only [List.cons_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl (Or.inl rfl)
      · rcases ih he with h1 | ⟨h2, h3⟩
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨by simpa [List.getLast?_cons_cons] using h2, h3⟩

lemma mem_pathEdges_skip_loop {V : Type*} (p1 p2 p3 : List V) (x : V) {e : V × V}
    (he : e ∈ pathEdges (p1 ++ x :: p3)) : e ∈ pathEdges (p1 ++ x :: p2 ++ x :: p3) := by
  induction p1 with
  | nil =>
    have heq : [] ++ x :: p2 ++ x :: p3 = (x :: p2) ++ (x :: p3) := by simp
    rw [heq]
    exact mem_pathEdges_append_right (x :: p2) (x :: p3) he
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (mem_pathEdges_append_right (x :: p2) (x :: p3) he)
    | cons b tl' =>
      simp only [List.cons_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih he)

lemma exists_simple_path {V : Type*} [DecidableEq V] (R : V → V → Prop) {s t : V}
    (h : Relation.ReflTransGen R s t) :
    ∃ L : List V, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
      ∀ e ∈ pathEdges L, R e.1 e.2 := by
  have hraw : ∃ L : List V, L.head? = some s ∧ L.getLast? = some t ∧
      ∀ e ∈ pathEdges L, R e.1 e.2 := by
    induction h with
    | refl => exact ⟨[s], rfl, rfl, fun e he => nomatch he⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hhd, hlt, hch⟩ := ih
      cases L with
      | nil => cases hhd
      | cons a tl =>
        refine ⟨(a :: tl) ++ [c], by simpa using hhd, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]; rfl, fun e he => ?_⟩
        rcases mem_pathEdges_append_singleton (a :: tl) c he with h1 | ⟨h2, h3⟩
        · exact hch e h1
        · rw [hlt] at h2
          cases h2
          cases h3
          exact hbc
  have hmin : ∀ k : ℕ, ∀ L : List V, L.length ≤ k →
      L.head? = some s → L.getLast? = some t → (∀ e ∈ pathEdges L, R e.1 e.2) →
      ∃ L' : List V, L'.Nodup ∧ L'.head? = some s ∧ L'.getLast? = some t ∧
        ∀ e ∈ pathEdges L', R e.1 e.2 := by
    intro k
    induction k with
    | zero =>
      intro L hlen hhd _ _
      cases L with
      | nil => cases hhd
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro L hlen hhd hlt hch
      by_cases hnd : L.Nodup
      · exact ⟨L, hnd, hhd, hlt, hch⟩
      · have hex : ∃ (p1 p2 p3 : List V) (x : V), L = p1 ++ x :: p2 ++ x :: p3 := by
          clear hlen hhd hlt hch ih
          induction L with
          | nil => exact (hnd List.nodup_nil).elim
          | cons a tl ihl =>
            rw [List.nodup_cons] at hnd
            by_cases ha : a ∈ tl
            · obtain ⟨p2, p3, rfl⟩ := List.append_of_mem ha
              exact ⟨[], p2, p3, a, rfl⟩
            · have hnd' : ¬tl.Nodup := fun h => hnd ⟨ha, h⟩
              obtain ⟨p1, p2, p3, x, rfl⟩ := ihl hnd'
              exact ⟨a :: p1, p2, p3, x, rfl⟩
        obtain ⟨p1, p2, p3, x, rfl⟩ := hex
        let L' := p1 ++ x :: p3
        have hlen' : L'.length ≤ k := by
          simp only [L', List.length_append, List.length_cons] at hlen ⊢
          omega
        have hhd' : L'.head? = some s := by
          cases p1 with
          | nil => simpa [L'] using hhd
          | cons a _ => simpa [L'] using hhd
        have hlt' : L'.getLast? = some t := by
          have h1 : (p1 ++ x :: p2 ++ x :: p3).getLast? = (x :: p3).getLast? := by
            have heq : p1 ++ x :: p2 ++ x :: p3 = (p1 ++ x :: p2) ++ (x :: p3) := by simp [List.append_assoc]
            rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x p3)]
          have h2 : L'.getLast? = (x :: p3).getLast? :=
            List.getLast?_append_of_ne_nil p1 (List.cons_ne_nil x p3)
          rw [h2, ← h1, hlt]
        have hch' : ∀ e ∈ pathEdges L', R e.1 e.2 :=
          fun e he => hch e (mem_pathEdges_skip_loop p1 p2 p3 x he)
        exact ih L' hlen' hhd' hlt' hch'
  obtain ⟨L, hhd, hlt, hch⟩ := hraw
  exact hmin L.length L (le_refl _) hhd hlt hch

lemma pathEdges_nodup_undir {V : Type*} {L : List V} (hnd : L.Nodup) :
    (pathEdges L).Nodup ∧ ∀ u w, (u, w) ∈ pathEdges L → (w, u) ∉ pathEdges L := by
  have hmem_sub : ∀ (M : List V) (e : V × V), e ∈ pathEdges M → e.1 ∈ M ∧ e.2 ∈ M := by
    intro M
    induction M with
    | nil => intro e he; cases he
    | cons a tl ih =>
      cases tl with
      | nil => intro e he; cases he
      | cons b tl' =>
        intro e he
        simp only [pathEdges, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨h1, h2⟩ := ih e he
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  induction L with
  | nil => exact ⟨List.nodup_nil, fun _ _ h => nomatch h⟩
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨List.nodup_nil, fun _ _ h => nomatch h⟩
    | cons b tl' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih hnd.2
      have hnot_ab : (a, b) ∉ pathEdges (b :: tl') := fun h => hnd.1 (hmem_sub _ _ h).1
      have hnot_ba : (b, a) ∉ pathEdges (b :: tl') := fun h => hnd.1 (hmem_sub _ _ h).2
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      refine ⟨List.nodup_cons.2 ⟨hnot_ab, ih1⟩, fun u w huw hwu => ?_⟩
      simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at huw hwu
      rcases huw with ⟨rfl, rfl⟩ | huw
      · rcases hwu with ⟨h1, _⟩ | hwu
        · exact hab h1.symm
        · exact hnot_ba hwu
      · rcases hwu with ⟨rfl, rfl⟩ | hwu
        · exact hnot_ba huw
        · exact ih2 u w huw hwu

lemma pathEdges_degree {V : Type*} [Fintype V] [DecidableEq V] {L : List V}
    {s t : V} (hhd : L.head? = some s) (hlt : L.getLast? = some t) :
    ∀ v : V,
      ((pathEdges L).filter (fun e => e.1 == v)).length -
      ((pathEdges L).filter (fun e => e.2 == v)).length =
        ((if v = s then (1 : ℤ) else 0) - (if v = t then (1 : ℤ) else 0)) := by
  induction L generalizing s with
  | nil => cases hhd
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      intro v; simp [pathEdges]
    | cons b tl' =>
      have hlt' : (b :: tl').getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hlt
      have ih' := ih rfl hlt'
      intro v
      have hv := ih' v
      simp only [pathEdges, List.filter_cons]
      by_cases hva : a = v <;> by_cases hvb : b = v
      · subst hva; subst hvb
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at hv ⊢
        omega
      · subst hva
        have hvb' : (b == a) = false := beq_false_of_ne hvb
        simp only [beq_self_eq_true, hvb', ↓reduceIte, Bool.false_eq_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, if_true, if_neg (Ne.symm hvb)] at hv ⊢
        omega
      · subst hvb
        have hva' : (a == b) = false := beq_false_of_ne hva
        simp only [hva', beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, if_true, if_neg (Ne.symm hva)] at hv ⊢
        omega
      · have hva' : (a == v) = false := beq_false_of_ne hva
        have hvb' : (b == v) = false := beq_false_of_ne hvb
        simp only [hva', hvb', Bool.false_eq_true, ↓reduceIte,
          if_neg (Ne.symm hva), if_neg (Ne.symm hvb)] at hv ⊢
        exact hv

lemma integral_transshipment {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (B : V → ℤ)
    (hsumB : ∑ v : V, B v = 0)
    (hcut : ∀ W : Finset V, ∑ v ∈ W, B v ≤ ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) :
    ∃ φ : V → V → ℕ, (∀ u w, φ u w ≤ cap u w) ∧
      ∀ v : V, (∑ w : V, (φ v w : ℤ)) - (∑ w : V, (φ w v : ℤ)) = B v := by
  classical
  let net : (V → V → ℕ) → V → ℤ := fun φ v => (∑ w : V, (φ v w : ℤ)) - (∑ w : V, (φ w v : ℤ))
  have hnet_sum : ∀ φ, ∑ v : V, net φ v = 0 := by
    intro φ
    simp only [net, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  have hnet_cut : ∀ (φ : V → V → ℕ) (W : Finset V),
      ∑ u ∈ W, net φ u = ∑ u ∈ W, ∑ w ∈ Wᶜ, ((φ u w : ℤ) - (φ w u : ℤ)) := by
    intro φ W
    have hsplit : ∀ f : V → V → ℤ,
        ∑ u ∈ W, ∑ w : V, f u w = (∑ u ∈ W, ∑ w ∈ W, f u w) + (∑ u ∈ W, ∑ w ∈ Wᶜ, f u w) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      exact (Finset.sum_add_sum_compl W (f u)).symm
    simp only [net, Finset.sum_sub_distrib]
    rw [hsplit (fun u w => (φ u w : ℤ)), hsplit (fun u w => (φ w u : ℤ))]
    have hdiag : (∑ u ∈ W, ∑ w ∈ W, (φ u w : ℤ)) = ∑ u ∈ W, ∑ w ∈ W, (φ w u : ℤ) :=
      Finset.sum_comm
    rw [hdiag]
    ring
  let defic : (V → V → ℕ) → ℕ := fun φ => ∑ v : V, (B v - net φ v).natAbs
  have hstep : ∀ k : ℕ, ∀ φ : V → V → ℕ, (∀ u w, φ u w ≤ cap u w) → defic φ ≤ k →
      ∃ ψ : V → V → ℕ, (∀ u w, ψ u w ≤ cap u w) ∧ ∀ v : V, net ψ v = B v := by
    intro k
    induction k with
    | zero =>
      intro φ hcap hdef
      refine ⟨φ, hcap, fun v => ?_⟩
      have h0 : defic φ = 0 := by omega
      have hv0 := Finset.sum_eq_zero_iff.1 h0 v (Finset.mem_univ v)
      have hsub : B v - net φ v = 0 := Int.natAbs_eq_zero.1 hv0
      omega
    | succ k ih =>
      intro φ hcap hdef
      by_cases hdone : defic φ = 0
      · exact ih φ hcap (by omega)
      · have hex_s : ∃ s : V, net φ s < B s := by
          by_contra hall
          have hge : ∀ v : V, B v ≤ net φ v := fun v => by
            by_contra hlt; exact hall ⟨v, by omega⟩
          have hsum_eq : ∑ v : V, (net φ v - B v) = 0 := by
            rw [Finset.sum_sub_distrib, hnet_sum φ, hsumB, sub_self]
          have hall_eq : ∀ v : V, net φ v = B v := by
            intro v
            by_contra hne
            have hpos : 0 < net φ v - B v := by have := hge v; omega
            have hsum_pos : 0 < ∑ u : V, (net φ u - B u) := by
              have h1 : (∑ u ∈ (Finset.univ.erase v), (0 : ℤ)) ≤ ∑ u ∈ (Finset.univ.erase v), (net φ u - B u) :=
                Finset.sum_le_sum (fun u _ => by have := hge u; omega)
              rw [Finset.sum_const_zero] at h1
              have h2 := Finset.add_sum_erase Finset.univ (fun u => net φ u - B u) (Finset.mem_univ v)
              omega
            omega
          apply hdone
          apply Finset.sum_eq_zero
          intro v _; rw [hall_eq v, sub_self]; rfl
        let Res : V → V → Prop := fun u w => φ u w < cap u w ∨ 0 < φ w u
        let W : Finset V := Finset.univ.filter (fun w => ∃ s : V, net φ s < B s ∧ Relation.ReflTransGen Res s w)
        by_cases hreach_t : ∃ t ∈ W, B t < net φ t
        · obtain ⟨t, htW, hBt⟩ := hreach_t
          obtain ⟨s, hBs, hpath⟩ := (Finset.mem_filter.1 htW).2
          obtain ⟨L, hnd, hhd, hlt, hE_res⟩ := exists_simple_path Res hpath
          obtain ⟨hE_nd, hE_anti⟩ := pathEdges_nodup_undir hnd
          let E : List (V × V) := pathEdges L
          let fwd : V → V → Bool := fun u w => decide ((u, w) ∈ E ∧ φ u w < cap u w)
          let bwd : V → V → Bool := fun u w => decide ((w, u) ∈ E ∧ ¬(φ w u < cap w u))
          let φ' : V → V → ℕ := fun u w =>
            if fwd u w then φ u w + 1
            else if bwd u w then φ u w - 1
            else φ u w
          have hdisj_fb : ∀ u w, ¬(fwd u w = true ∧ bwd u w = true) := by
            intro u w ⟨hf, hb⟩
            simp only [fwd, bwd, decide_eq_true_eq] at hf hb
            exact hE_anti u w hf.1 hb.1
          have hcap' : ∀ u w, φ' u w ≤ cap u w := by
            intro u w
            dsimp only [φ']
            split_ifs with h1 h2
            · simp only [fwd, decide_eq_true_eq] at h1; omega
            · have := hcap u w; omega
            · exact hcap u w
          have hdiff : ∀ u w, (φ' u w : ℤ) - (φ u w : ℤ) =
              (if fwd u w then 1 else 0) - (if bwd u w then 1 else 0) := by
            intro u w
            dsimp only [φ']
            by_cases hf : fwd u w = true
            · have hb : bwd u w = false := by
                cases h : bwd u w
                · rfl
                · exfalso; exact hdisj_fb u w ⟨hf, h⟩
              simp [hf, hb]
            · have hf' : fwd u w = false := by cases h : fwd u w <;> simp_all
              by_cases hb : bwd u w = true
              · have hpos : 0 < φ u w := by
                  simp only [bwd, decide_eq_true_eq] at hb
                  rcases hE_res (w, u) hb.1 with hlt_c | hpos
                  · exact (hb.2 hlt_c).elim
                  · exact hpos
                simp only [hf', hb, Bool.false_eq_true, ↓reduceIte]
                omega
              · have hb' : bwd u w = false := by cases h : bwd u w <;> simp_all
                simp [hf', hb']
          have hnet_diff : ∀ v : V, net φ' v - net φ v =
              (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
            intro v
            have h1 : net φ' v - net φ v =
                (∑ w : V, ((φ' v w : ℤ) - (φ v w : ℤ))) - (∑ w : V, ((φ' w v : ℤ) - (φ w v : ℤ))) := by
              simp only [net, Finset.sum_sub_distrib]; ring
            rw [h1]
            have hterm : ∀ w : V,
                (((φ' v w : ℤ) - (φ v w : ℤ)) - ((φ' w v : ℤ) - (φ w v : ℤ))) =
                (if (v, w) ∈ E then (1 : ℤ) else 0) - (if (w, v) ∈ E then (1 : ℤ) else 0) := by
              intro w
              rw [hdiff v w, hdiff w v]
              by_cases hvw : (v, w) ∈ E
              · have hwv : (w, v) ∉ E := hE_anti v w hvw
                have hfb1 : bwd v w = false := by simp [bwd, hwv]
                have hfb2 : fwd w v = false := by simp [fwd, hwv]
                by_cases hlt_c : φ v w < cap v w
                · have hf1 : fwd v w = true := by simp [fwd, hvw, hlt_c]
                  have hb2 : bwd w v = false := by simp [bwd, hvw, hlt_c]
                  simp [hvw, hwv, hf1, hfb1, hfb2, hb2]
                · have hf1 : fwd v w = false := decide_eq_false (fun h => hlt_c h.2)
                  have hb2 : bwd w v = true := decide_eq_true ⟨hvw, hlt_c⟩
                  simp [hvw, hwv, hf1, hfb1, hfb2, hb2]
              · by_cases hwv : (w, v) ∈ E
                · have hfb1 : fwd v w = false := by simp [fwd, hvw]
                  have hfb2 : bwd w v = false := by simp [bwd, hvw]
                  by_cases hlt_c : φ w v < cap w v
                  · have hb1 : bwd v w = false := by simp [bwd, hwv, hlt_c]
                    have hf2 : fwd w v = true := by simp [fwd, hwv, hlt_c]
                    simp [hvw, hwv, hfb1, hb1, hf2, hfb2]
                  · have hb1 : bwd v w = true := decide_eq_true ⟨hwv, hlt_c⟩
                    have hf2 : fwd w v = false := decide_eq_false (fun h => hlt_c h.2)
                    simp [hvw, hwv, hfb1, hb1, hf2, hfb2]
                · have hf1 : fwd v w = false := decide_eq_false (fun h => hvw h.1)
                  have hb1 : bwd v w = false := decide_eq_false (fun h => hwv h.1)
                  have hf2 : fwd w v = false := decide_eq_false (fun h => hwv h.1)
                  have hb2 : bwd w v = false := decide_eq_false (fun h => hvw h.1)
                  simp [hvw, hwv, hf1, hb1, hf2, hb2]
            have hcomb : (∑ w : V, ((φ' v w : ℤ) - (φ v w : ℤ))) - (∑ w : V, ((φ' w v : ℤ) - (φ w v : ℤ))) =
                ∑ w : V, (((φ' v w : ℤ) - (φ v w : ℤ)) - ((φ' w v : ℤ) - (φ w v : ℤ))) := by
              symm; exact Finset.sum_sub_distrib _ _
            rw [hcomb]
            simp_rw [hterm]
            rw [Finset.sum_sub_distrib]
            have hcnt1 : (∑ w : V, (if (v, w) ∈ E then (1 : ℤ) else 0)) =
                ((E.filter (fun e => e.1 == v)).length : ℤ) := by
              have hcard : (Finset.univ.filter (fun w : V => (v, w) ∈ E)).card =
                  (E.filter (fun e => e.1 == v)).length := by
                have hnd_f : (E.filter (fun e => e.1 == v)).Nodup := hE_nd.filter _
                rw [← List.toFinset_card_of_nodup hnd_f]
                apply Finset.card_bij (fun w _ => (v, w))
                · intro w hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, beq_self_eq_true, and_true] at hw ⊢
                  exact hw
                · intro w1 _ w2 _ h; exact (Prod.mk.inj h).2
                · intro e he
                  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at he
                  exact ⟨e.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← he.2]; exact he.1⟩, Prod.ext he.2.symm rfl⟩
              rw [Finset.sum_boole, hcard]
            have hcnt2 : (∑ w : V, (if (w, v) ∈ E then (1 : ℤ) else 0)) =
                ((E.filter (fun e => e.2 == v)).length : ℤ) := by
              have hcard : (Finset.univ.filter (fun w : V => (w, v) ∈ E)).card =
                  (E.filter (fun e => e.2 == v)).length := by
                have hnd_f : (E.filter (fun e => e.2 == v)).Nodup := hE_nd.filter _
                rw [← List.toFinset_card_of_nodup hnd_f]
                apply Finset.card_bij (fun w _ => (w, v))
                · intro w hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, beq_self_eq_true, and_true] at hw ⊢
                  exact hw
                · intro w1 _ w2 _ h; exact (Prod.mk.inj h).1
                · intro e he
                  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at he
                  exact ⟨e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← he.2]; exact he.1⟩, Prod.ext rfl he.2.symm⟩
              rw [Finset.sum_boole, hcard]
            rw [hcnt1, hcnt2]
            exact pathEdges_degree hhd hlt v
          have hst_ne : s ≠ t := fun h => by subst h; omega
          have hdef_lt : defic φ' < defic φ := by
            have hpt : ∀ v : V, (B v - net φ' v).natAbs ≤ (B v - net φ v).natAbs := by
              intro v
              have hd := hnet_diff v
              by_cases hvs : v = s
              · subst hvs; rw [if_pos rfl, if_neg hst_ne] at hd; omega
              · by_cases hvt : v = t
                · subst hvt; rw [if_neg (Ne.symm hst_ne), if_pos rfl] at hd; omega
                · rw [if_neg hvs, if_neg hvt] at hd
                  have : net φ' v = net φ v := by omega
                  rw [this]
            have hstrict : (B s - net φ' s).natAbs < (B s - net φ s).natAbs := by
              have hd := hnet_diff s
              rw [if_pos rfl, if_neg hst_ne] at hd
              omega
            exact Finset.sum_lt_sum (fun v _ => hpt v) ⟨s, Finset.mem_univ s, hstrict⟩
          exact ih φ' hcap' (by omega)
        · exfalso
          obtain ⟨s, hBs⟩ := hex_s
          have hsW : s ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ s, ⟨s, hBs, Relation.ReflTransGen.refl⟩⟩
          have hle_W : ∀ v ∈ W, net φ v ≤ B v := fun v hv => by
            by_contra hgt; exact hreach_t ⟨v, hv, by omega⟩
          have hsum_lt : ∑ v ∈ W, net φ v < ∑ v ∈ W, B v :=
            Finset.sum_lt_sum hle_W ⟨s, hsW, hBs⟩
          have hsat_cut : ∑ u ∈ W, ∑ w ∈ Wᶜ, ((φ u w : ℤ) - (φ w u : ℤ)) =
              ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ) := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro w hw
            have hwNot : w ∉ W := Finset.mem_compl.1 hw
            have hno_res : ¬Res u w := by
              intro hres
              obtain ⟨s0, hBs0, hp0⟩ := (Finset.mem_filter.1 hu).2
              exact hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, ⟨s0, hBs0, hp0.tail hres⟩⟩)
            have h1 : φ u w = cap u w := by
              have := hcap u w
              have hnot : ¬(φ u w < cap u w) := fun h => hno_res (Or.inl h)
              omega
            have h2 : φ w u = 0 := by
              have hnot : ¬(0 < φ w u) := fun h => hno_res (Or.inr h)
              omega
            rw [h1, h2]; simp
          have hcutW := hcut W
          rw [hnet_cut φ W, hsat_cut] at hsum_lt
          omega
  exact hstep (defic (fun _ _ => 0)) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (le_refl _)

def step3 (u v : Fin 3) : ℤ := if (u.val + 1) % 3 = v.val then 1 else -1

lemma step3_mod {u v : Fin 3} (hne : u ≠ v) :
    ((u.val : ℤ) + step3 u v) % 3 = (v.val : ℤ) := by
  have hu := u.isLt; have hv := v.isLt
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  unfold step3
  split_ifs <;> omega

lemma step3_of_mod {u v : Fin 3} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hmod : ((u.val : ℤ) + d) % 3 = (v.val : ℤ)) :
    u ≠ v ∧ step3 u v = d := by
  have hu := u.isLt; have hv := v.isLt
  unfold step3
  rcases hd with rfl | rfl
  · constructor
    · intro h; subst h; omega
    · rw [if_pos (by omega)]
  · constructor
    · intro h; subst h; omega
    · rw [if_neg (by omega)]

lemma fin3_eq_of_step {u v1 v2 : Fin 3} (h1 : u ≠ v1) (h2 : u ≠ v2)
    (hs : step3 u v1 = step3 u v2) : v1 = v2 := by
  have m1 := step3_mod h1
  have m2 := step3_mod h2
  rw [hs] at m1
  ext; omega

lemma square_circ_zero (c00 c10 c11 c01 : Fin 3)
    (h1 : c00 ≠ c10) (h2 : c10 ≠ c11) (h3 : c01 ≠ c11) (h4 : c00 ≠ c01) :
    step3 c00 c10 + step3 c10 c11 - step3 c01 c11 - step3 c00 c01 = 0 := by
  have a := step3_mod h1
  have b := step3_mod h2
  have c := step3_mod h3
  have d := step3_mod h4
  have h00 := c00.isLt; have h10 := c10.isLt; have h11 := c11.isLt; have h01 := c01.isLt
  unfold step3 at a b c d ⊢
  split_ifs at a b c d ⊢ <;> omega

def cellCirc (hx hy : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ :=
  hx x y + hy (x + 1) y - hx x (y + 1) - hy x y

lemma sum_cellCirc_rect (hx hy : ℕ → ℕ → ℤ) (x0 y0 lx ly : ℕ) :
    (∑ i ∈ Finset.range lx, ∑ j ∈ Finset.range ly, cellCirc hx hy (x0 + i) (y0 + j)) =
      (∑ i ∈ Finset.range lx, (hx (x0 + i) y0 - hx (x0 + i) (y0 + ly))) +
      (∑ j ∈ Finset.range ly, (hy (x0 + lx) (y0 + j) - hy x0 (y0 + j))) := by
  have h1 : ∀ i, ∑ j ∈ Finset.range ly, (hx (x0 + i) (y0 + j) - hx (x0 + i) (y0 + j + 1)) =
      hx (x0 + i) y0 - hx (x0 + i) (y0 + ly) := by
    intro i
    induction ly with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : y0 + k + 1 = y0 + (k + 1) := by omega
      rw [this]; ring
  have h2 : ∀ j, ∑ i ∈ Finset.range lx, (hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j)) =
      hy (x0 + lx) (y0 + j) - hy x0 (y0 + j) := by
    intro j
    induction lx with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : x0 + k + 1 = x0 + (k + 1) := by omega
      rw [this]; ring
  have hsplit : ∀ i j, cellCirc hx hy (x0 + i) (y0 + j) =
      (hx (x0 + i) (y0 + j) - hx (x0 + i) (y0 + j + 1)) +
      (hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j)) := by
    intro i j; unfold cellCirc
    have ha : x0 + i + 1 = x0 + i + 1 := rfl
    have hb : y0 + j + 1 = y0 + j + 1 := rfl
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range lx) (t := Finset.range ly)
    (f := fun i j => hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j))]
  simp_rw [h1, h2]

lemma sum_cellCirc_green (D : ℕ) (hD : 0 < D) (hx hy : ℕ → ℕ → ℤ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range D) ×ˢ (Finset.range D)) :
    (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then hx i 0 else 0) + (if (D - 1, i) ∈ U then hy D i else 0) -
         (if (i, D - 1) ∈ U then hx i D else 0) - (if (0, i) ∈ U then hy 0 i else 0))) +
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then
            (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then hy (v.1 + 1) v.2
             else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -hy (v.1 + 1) v.2
             else 0)
          else 0) +
         (if v.2 + 1 < D then
            (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -hx v.1 (v.2 + 1)
             else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then hx v.1 (v.2 + 1)
             else 0)
          else 0))) := by
  classical
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  have hsumU : (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      ∑ v ∈ cells, if v ∈ U then cellCirc hx hy v.1 v.2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv => ⟨hU hv, hv⟩, fun h => h.2⟩
  rw [hsumU]
  have hprod : ∀ g : ℕ → ℕ → ℤ, (∑ v ∈ cells, g v.1 v.2) =
      ∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, g x y :=
    fun g => Finset.sum_product (Finset.range D) (Finset.range D) (fun v : ℕ × ℕ => g v.1 v.2)
  have hX : ∀ x ∈ Finset.range D,
      (∑ y ∈ Finset.range D, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      (if (x, 0) ∈ U then hx x 0 else 0) - (if (x, D - 1) ∈ U then hx x D else 0) +
      (∑ y ∈ Finset.range D, if y + 1 < D then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0) := by
    intro x hx_mem; clear hx_mem
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    clear hU hsumU hD cells hprod
    induction m with
    | zero =>
      simp only [Finset.sum_range_one, Nat.add_sub_cancel, Nat.zero_add, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> ring
    | succ m ih =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub]
      rw [hsub0] at ih
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      have hrew : (∑ y ∈ Finset.range (m + 1), if y + 1 < m + 1 + 1 then
          (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
           else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
           else 0) else 0) =
          (∑ y ∈ Finset.range (m + 1), if y + 1 < m + 1 then
            (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
             else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
             else 0) else 0) +
          (if (x, m) ∈ U ∧ (x, m + 1) ∉ U then -hx x (m + 1)
           else if (x, m) ∉ U ∧ (x, m + 1) ∈ U then hx x (m + 1)
           else 0) := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        rw [if_pos (by omega : m + 1 < m + 1 + 1)]
        congr 1
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_range] at hy
        rw [if_pos (by omega : y + 1 < m + 1 + 1), if_pos (by omega : y + 1 < m + 1)]
      rw [hrew, ih]
      by_cases h1 : (x, m) ∈ U <;> by_cases h2 : (x, m + 1) ∈ U <;> simp [h1, h2] <;> ring
  have hY : ∀ y ∈ Finset.range D,
      (∑ x ∈ Finset.range D, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      (if (D - 1, y) ∈ U then hy D y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
      (∑ x ∈ Finset.range D, if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0) := by
    intro y hy_mem; clear hy_mem
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    clear hU hsumU hD cells hprod hX
    induction m with
    | zero =>
      simp only [Finset.sum_range_one, Nat.add_sub_cancel, Nat.zero_add, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> ring
    | succ m ih =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub]
      rw [hsub0] at ih
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      have hrew : (∑ x ∈ Finset.range (m + 1), if x + 1 < m + 1 + 1 then
          (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
           else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
           else 0) else 0) =
          (∑ x ∈ Finset.range (m + 1), if x + 1 < m + 1 then
            (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
             else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
             else 0) else 0) +
          (if (m, y) ∈ U ∧ (m + 1, y) ∉ U then hy (m + 1) y
           else if (m, y) ∉ U ∧ (m + 1, y) ∈ U then -hy (m + 1) y
           else 0) := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        rw [if_pos (by omega : m + 1 < m + 1 + 1)]
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_range] at hx
        rw [if_pos (by omega : x + 1 < m + 1 + 1), if_pos (by omega : x + 1 < m + 1)]
      rw [hrew, ih]
      by_cases h1 : (m, y) ∈ U <;> by_cases h2 : (m + 1, y) ∈ U <;> simp [h1, h2] <;> ring
  have hcell_split : ∀ v : ℕ × ℕ,
      (if v ∈ U then cellCirc hx hy v.1 v.2 else 0) =
      (if v ∈ U then (hx v.1 v.2 - hx v.1 (v.2 + 1)) else 0) +
      (if v ∈ U then (hy (v.1 + 1) v.2 - hy v.1 v.2) else 0) := by
    intro v; unfold cellCirc; split_ifs <;> ring
  simp_rw [hcell_split, Finset.sum_add_distrib]
  rw [hprod (fun x y => if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0),
      hprod (fun x y => if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0)]
  rw [Finset.sum_comm (s := Finset.range D) (t := Finset.range D)
      (f := fun x y => if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0)]
  have hsumX : (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      ∑ x ∈ Finset.range D, ((if (x, 0) ∈ U then hx x 0 else 0) - (if (x, D - 1) ∈ U then hx x D else 0) +
        ∑ y ∈ Finset.range D, if y + 1 < D then
          (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
           else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
           else 0) else 0) :=
    Finset.sum_congr rfl hX
  have hsumY : (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range D, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      ∑ y ∈ Finset.range D, ((if (D - 1, y) ∈ U then hy D y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
        ∑ x ∈ Finset.range D, if x + 1 < D then
          (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
           else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
           else 0) else 0) :=
    Finset.sum_congr rfl hY
  rw [hsumX, hsumY]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range D) (t := Finset.range D)
      (f := fun y x => if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  rw [← hprod (fun x y => if y + 1 < D then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0),
      ← hprod (fun x y => if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  ring

set_option maxHeartbeats 1600000 in
theorem main_proof (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let p := b + l
    let D := s * p + b
    let C := ℕ → ℕ → Fin 3
    let F := Fin s × Fin s
    let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
    let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))
    let step := fun (u v : Fin 3) => if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1
    let dx := fun (f : C) x y => step (f x y) (f (x + 1) y)
    let dy := fun (f : C) x y => step (f x y) (f x (y + 1))
    let around := fun (f : C) (x y len : ℕ) => ∑ i ∈ Finset.range len,
      (dx f (x + i) y + dy f (x + len) (y + i) - dx f (x + i) (y + len) - dy f x (y + i))
    let loc := fun a : F => (a.1.val * p + b, a.2.val * p + b)
    let cells := (Finset.range D) ×ˢ (Finset.range D)
    let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
      ∀ x < l, ∀ y < l, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
    let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
    let crossed := fun (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) =>
      if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1
    let boundary := fun U : Finset (ℕ × ℕ) => ∑ v ∈ cells,
      ((if v.1 + 1 < D then crossed U v (v.1 + 1, v.2) else 0) +
       (if v.2 + 1 < D then crossed U v (v.1, v.2 + 1) else 0))
    ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) →
    let charge := fun U : Finset (ℕ × ℕ) => boundary U + ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
       (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    let realizes := fun z : F → ℤ => ∃ f : C, legal f ∧
      (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
      ∀ a : F, around f (loc a).1 (loc a).2 l = 6 * z a
    ∃ pick : Finset F → Finset (ℕ × ℕ),
      (∀ S, region (pick S) ∧ holes (pick S) = S ∧
        ∀ U, region U → holes U = S → charge (pick S) ≤ charge U) ∧
      ∀ z, realizes z ↔ (6 * ∑ a, z a) = around rim 0 0 D ∧
        ∀ S : Finset F, 6 * (∑ a ∈ S, z a) ≤ charge (pick S) := by
  classical
  intro p D C F mesh legal step dx dy around loc cells region holes crossed boundary rim hrim charge realizes
  have hstep_eq : step = step3 := by
    funext u v; dsimp only [step, step3]; by_cases h : (u.val + 1) % 3 = v.val <;> simp [h]
  have hholes_iff : ∀ (U : Finset (ℕ × ℕ)) (a : F), a ∈ holes U ↔ loc a ∈ U := fun U a => by
    dsimp only [holes]
    rw [@Finset.mem_filter _ (fun a => loc a ∈ U) (fun a => Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  have hp_eq : p = b + l := rfl
  have hp_pos : 0 < p := by omega
  have hD_pos : 0 < D := by
    have : 2 * p ≤ s * p := Nat.mul_le_mul_right p hs
    dsimp [D, p] at this ⊢; omega
  let holeBox : F → Finset (ℕ × ℕ) := fun a =>
    ((Finset.range l) ×ˢ (Finset.range l)).image (fun q => ((loc a).1 + q.1, (loc a).2 + q.2))
  have hbox_sub : ∀ a : F, holeBox a ⊆ cells := by
    intro a v hv
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
    obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    have hx : a.1.val * p + b + qx < D := by dsimp [D, p] at h1 ⊢; nlinarith only [h1, hqx, hb]
    have hy : a.2.val * p + b + qy < D := by dsimp [D, p] at h2 ⊢; nlinarith only [h2, hqy, hb]
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩
  have hbox_mem_iff : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a ↔
      v.1 / p = a.1.val ∧ b ≤ v.1 % p ∧ v.2 / p = a.2.val ∧ b ≤ v.2 % p := by
    intro a ⟨vx, vy⟩
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl, rfl⟩
      have h1 : b + qx < p := by dsimp [p]; omega
      have h2 : b + qy < p := by dsimp [p]; omega
      have hxdiv : (a.1.val * p + (b + qx)) / p = a.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h1, add_zero]
      have hxmod : (a.1.val * p + (b + qx)) % p = b + qx := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hydiv : (a.2.val * p + (b + qy)) / p = a.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h2, add_zero]
      have hymod : (a.2.val * p + (b + qy)) % p = b + qy := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have ha1 : a.1.val * p + b + qx = a.1.val * p + (b + qx) := by omega
      have ha2 : a.2.val * p + b + qy = a.2.val * p + (b + qy) := by omega
      dsimp only [loc]
      rw [ha1, ha2, hxdiv, hxmod, hydiv, hymod]
      exact ⟨rfl, by omega, rfl, by omega⟩
    · rintro ⟨hxd, hxm, hyd, hym⟩
      have hxl : vx % p < p := Nat.mod_lt vx hp_pos
      have hyl : vy % p < p := Nat.mod_lt vy hp_pos
      refine ⟨(vx % p - b, vy % p - b), ⟨by omega, by omega⟩, ?_, ?_⟩
      · have hd := Nat.div_add_mod vx p; dsimp only [loc]; rw [hxd, Nat.mul_comm p] at hd; omega
      · have hd := Nat.div_add_mod vy p; dsimp only [loc]; rw [hyd, Nat.mul_comm p] at hd; omega
  have hbox_disj : ∀ a1 a2 : F, a1 ≠ a2 → Disjoint (holeBox a1) (holeBox a2) := by
    intro a1 a2 hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [hbox_mem_iff] at h1 h2
    exact hne (Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.2.1.symm.trans h2.2.2.1)))
  have hloc_mem : ∀ a : F, loc a ∈ holeBox a := fun a =>
    Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
      by simp [loc]⟩
  have hpick_ex : ∀ S : Finset F, ∃ U : Finset (ℕ × ℕ), region U ∧ holes U = S ∧
      ∀ U', region U' → holes U' = S → charge U ≤ charge U' := by
    intro S
    let cands := cells.powerset.filter (fun U => region U ∧ holes U = S)
    have hnonempty : cands.Nonempty := by
      let U0 := S.biUnion holeBox
      refine ⟨U0, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ⟨?_, ?_⟩, ?_⟩⟩
      · intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨a, _, ha⟩ := hv
        exact hbox_sub a ha
      · intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨a, _, ha⟩ := hv
        exact hbox_sub a ha
      · intro a x hx y hy
        simp only [U0, Finset.mem_biUnion]
        constructor
        · rintro ⟨a', ha', hmem⟩
          have hmem_a : ((loc a).1 + x, (loc a).2 + y) ∈ holeBox a :=
            Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem hmem_a
          subst heq
          exact ⟨a', ha', hloc_mem a'⟩
        · rintro ⟨a', ha', hmem⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem (hloc_mem a)
          subst heq
          exact ⟨a', ha', Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩⟩
      · ext a
        simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, U0, Finset.mem_biUnion]
        constructor
        · rintro ⟨a', ha', hmem⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem (hloc_mem a)
          rwa [← heq]
        · intro ha; exact ⟨a, ha, hloc_mem a⟩
    obtain ⟨U, hUc, hmin⟩ := exists_min_int cands hnonempty charge
    obtain ⟨_, hreg, hhol⟩ := Finset.mem_filter.1 hUc
    refine ⟨U, hreg, hhol, fun U' hreg' hhol' => hmin U' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hreg'.1, hreg', hhol'⟩)⟩
  let pick : Finset F → Finset (ℕ × ℕ) := fun S => Classical.choose (hpick_ex S)
  have hpick_spec : ∀ S, region (pick S) ∧ holes (pick S) = S ∧
      ∀ U, region U → holes U = S → charge (pick S) ≤ charge U :=
    fun S => Classical.choose_spec (hpick_ex S)
  let isHoleCell : ℕ × ℕ → Prop := fun v => b ≤ v.1 % p ∧ b ≤ v.2 % p
  have hcell_hole_iff : ∀ v ∈ cells, isHoleCell v ↔ ∃ a : F, v ∈ holeBox a := by
    intro v hv
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
    constructor
    · rintro ⟨h1, h2⟩
      have hxd : v.1 / p < s := by
        have hd := Nat.div_add_mod v.1 p
        rw [Nat.mul_comm p] at hd
        by_contra hge
        have hle : s * p ≤ (v.1 / p) * p := Nat.mul_le_mul_right p (by omega)
        dsimp only [D] at hv; omega
      have hyd : v.2 / p < s := by
        have hd := Nat.div_add_mod v.2 p
        rw [Nat.mul_comm p] at hd
        by_contra hge
        have hle : s * p ≤ (v.2 / p) * p := Nat.mul_le_mul_right p (by omega)
        dsimp only [D] at hv; omega
      exact ⟨(⟨v.1 / p, hxd⟩, ⟨v.2 / p, hyd⟩), (hbox_mem_iff _ v).2 ⟨rfl, h1, rfl, h2⟩⟩
    · rintro ⟨a, ha⟩
      rw [hbox_mem_iff] at ha
      exact ⟨ha.2.1, ha.2.2.2⟩
  have hsolid_mesh : ∀ v ∈ cells, ¬isHoleCell v →
      mesh v.1 v.2 ∧ mesh (v.1 + 1) v.2 ∧ mesh v.1 (v.2 + 1) ∧ mesh (v.1 + 1) (v.2 + 1) := by
    intro ⟨vx, vy⟩ _ hsol
    dsimp only [isHoleCell] at hsol
    have hlt : vx % p < b ∨ vy % p < b := by
      by_contra h; exact hsol ⟨by omega, by omega⟩
    dsimp only [mesh]
    rcases hlt with hx | hy
    · have hx1 : (vx + 1) % p = vx % p + 1 := by
        have := Nat.div_add_mod vx p
        have hltp : vx % p + 1 < p := by omega
        have heq : vx + 1 = p * (vx / p) + (vx % p + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltp]
      exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    · have hy1 : (vy + 1) % p = vy % p + 1 := by
        have := Nat.div_add_mod vy p
        have hltp : vy % p + 1 < p := by omega
        have heq : vy + 1 = p * (vy / p) + (vy % p + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltp]
      exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
  have hbox_sum : ∀ (hx hy : ℕ → ℕ → ℤ) (a : F),
      (∑ v ∈ holeBox a, cellCirc hx hy v.1 v.2) =
      ∑ i ∈ Finset.range l,
        (hx ((loc a).1 + i) (loc a).2 + hy ((loc a).1 + l) ((loc a).2 + i) -
         hx ((loc a).1 + i) ((loc a).2 + l) - hy (loc a).1 ((loc a).2 + i)) := by
    intro hx hy a
    have hinj : Set.InjOn (fun q : ℕ × ℕ => ((loc a).1 + q.1, (loc a).2 + q.2))
        (((Finset.range l) ×ˢ (Finset.range l) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product, sum_cellCirc_rect]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hregion_part : ∀ (U : Finset (ℕ × ℕ)), region U →
      ∀ (g : ℕ × ℕ → ℤ), (∀ v ∈ cells, ¬isHoleCell v → g v = 0) →
      (∑ v ∈ U, g v) = ∑ a ∈ holes U, ∑ v ∈ holeBox a, g v := by
    intro U hreg g hg_sol
    have hdisj_all : Set.PairwiseDisjoint (holes U : Set F) holeBox :=
      fun a1 _ a2 _ hne => hbox_disj a1 a2 hne
    rw [← Finset.sum_biUnion hdisj_all]
    have hsub : (holes U).biUnion holeBox ⊆ U := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨a, ha, hvbox⟩ := hv
      have hloc_in : loc a ∈ U := (hholes_iff U a).1 ha
      simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hvbox
      obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hvbox
      exact (hreg.2 a qx hqx qy hqy).2 hloc_in
    rw [← Finset.sum_subset hsub]
    intro v hvU hvNot
    have hv_cell : v ∈ cells := hreg.1 hvU
    apply hg_sol v hv_cell
    intro hhole
    obtain ⟨a, hva⟩ := (hcell_hole_iff v hv_cell).1 hhole
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hva
    obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hva
    have hloc_in : loc a ∈ U := (hreg.2 a qx hqx qy hqy).1 hvU
    have ha_in : a ∈ holes U := (hholes_iff U a).2 hloc_in
    exact hvNot (Finset.mem_biUnion.2 ⟨a, ha_in, Finset.mem_image.2 ⟨(qx, qy),
      Finset.mem_product.2 ⟨Finset.mem_range.2 hqx, Finset.mem_range.2 hqy⟩, rfl⟩⟩)
  refine ⟨pick, hpick_spec, fun z => ?_⟩
  constructor
  · rintro ⟨f, hleg, hrim_f, hwind⟩
    have hsol0 : ∀ v ∈ cells, ¬isHoleCell v → cellCirc (dx f) (dy f) v.1 v.2 = 0 := by
      intro ⟨vx, vy⟩ hv hsol
      obtain ⟨hm00, hm10, hm01, hm11⟩ := hsolid_mesh (vx, vy) hv hsol
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
      have h1 : f vx vy ≠ f (vx + 1) vy := (hleg vx (by omega) vy (by omega) hm00).1 hv.1 hm10
      have h2 : f (vx + 1) vy ≠ f (vx + 1) (vy + 1) := (hleg (vx + 1) (by omega) vy (by omega) hm10).2 hv.2 hm11
      have h3 : f vx (vy + 1) ≠ f (vx + 1) (vy + 1) := (hleg vx (by omega) (vy + 1) (by omega) hm01).1 hv.1 hm11
      have h4 : f vx vy ≠ f vx (vy + 1) := (hleg vx (by omega) vy (by omega) hm00).2 hv.2 hm01
      dsimp only [cellCirc, dx, dy]
      rw [hstep_eq]
      exact square_circ_zero (f vx vy) (f (vx + 1) vy) (f (vx + 1) (vy + 1)) (f vx (vy + 1)) h1 h2 h3 h4
    have hdx_rim0 : ∀ i < D, dx f i 0 = dx rim i 0 := fun i hi => by
      dsimp only [dx]; rw [(hrim_f i (by omega)).1, (hrim_f (i + 1) (by omega)).1]
    have hdx_rimD : ∀ i < D, dx f i D = dx rim i D := fun i hi => by
      dsimp only [dx]; rw [(hrim_f i (by omega)).2.1, (hrim_f (i + 1) (by omega)).2.1]
    have hdy_rim0 : ∀ i < D, dy f 0 i = dy rim 0 i := fun i hi => by
      dsimp only [dy]; rw [(hrim_f i (by omega)).2.2.1, (hrim_f (i + 1) (by omega)).2.2.1]
    have hdy_rimD : ∀ i < D, dy f D i = dy rim D i := fun i hi => by
      dsimp only [dy]; rw [(hrim_f i (by omega)).2.2.2, (hrim_f (i + 1) (by omega)).2.2.2]
    have hreg_cells : region cells := by
      refine ⟨Finset.Subset.refl _, fun a x hx y hy => ?_⟩
      have h1 : ((loc a).1 + x, (loc a).2 + y) ∈ cells :=
        hbox_sub a (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩)
      have h2 : loc a ∈ cells := hbox_sub a (hloc_mem a)
      simp [h1, h2]
    have hhol_cells : holes cells = Finset.univ := by
      ext a; simp [holes, hbox_sub a (hloc_mem a)]
    constructor
    · have h1 := hregion_part cells hreg_cells (fun v => cellCirc (dx f) (dy f) v.1 v.2) hsol0
      rw [hhol_cells] at h1
      have h2 : (∑ a : F, ∑ v ∈ holeBox a, cellCirc (dx f) (dy f) v.1 v.2) = 6 * ∑ a : F, z a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hbox_sum]
        exact hwind a
      rw [h2] at h1
      have h3 : (∑ v ∈ cells, cellCirc (dx f) (dy f) v.1 v.2) = around rim 0 0 D := by
        rw [Finset.sum_product]
        have := sum_cellCirc_rect (dx f) (dy f) 0 0 D D
        simp only [Nat.zero_add] at this
        rw [this]
        dsimp only [around]
        simp only [Nat.zero_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : ∑ i ∈ Finset.range D, dx f i 0 = ∑ i ∈ Finset.range D, dx rim i 0 :=
          Finset.sum_congr rfl (fun i hi => hdx_rim0 i (Finset.mem_range.1 hi))
        have s2 : ∑ i ∈ Finset.range D, dx f i D = ∑ i ∈ Finset.range D, dx rim i D :=
          Finset.sum_congr rfl (fun i hi => hdx_rimD i (Finset.mem_range.1 hi))
        have s3 : ∑ i ∈ Finset.range D, dy f D i = ∑ i ∈ Finset.range D, dy rim D i :=
          Finset.sum_congr rfl (fun i hi => hdy_rimD i (Finset.mem_range.1 hi))
        have s4 : ∑ i ∈ Finset.range D, dy f 0 i = ∑ i ∈ Finset.range D, dy rim 0 i :=
          Finset.sum_congr rfl (fun i hi => hdy_rim0 i (Finset.mem_range.1 hi))
        rw [s1, s2, s3, s4]; ring
      rw [← h1, h3]
    · intro S
      let U := pick S
      obtain ⟨hregU, hholU, _⟩ := hpick_spec S
      have h1 := hregion_part U hregU (fun v => cellCirc (dx f) (dy f) v.1 v.2) hsol0
      rw [hholU] at h1
      have h2 : (∑ a ∈ S, ∑ v ∈ holeBox a, cellCirc (dx f) (dy f) v.1 v.2) = 6 * ∑ a ∈ S, z a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hbox_sum]
        exact hwind a
      rw [h2] at h1
      rw [← h1, sum_cellCirc_green D hD_pos (dx f) (dy f) U hregU.1]
      have hrim_eq : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (D - 1, i) ∈ U then dy f D i else 0) -
           (if (i, D - 1) ∈ U then dx f i D else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) =
          (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
           (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [hdx_rim0 i hi, hdx_rimD i hi, hdy_rim0 i hi, hdy_rimD i hi]
      have hstep_le : ∀ u v : Fin 3, step u v ≤ 1 ∧ -step u v ≤ 1 := fun u v => by
        dsimp only [step]; split_ifs <;> omega
      have hbd_le : (∑ v ∈ cells,
          ((if v.1 + 1 < D then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < D then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0))) ≤ boundary U := by
        apply Finset.sum_le_sum
        intro v _
        have hA : (if v.1 + 1 < D then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) ≤ (if v.1 + 1 < D then crossed U v (v.1 + 1, v.2) else 0) := by
          by_cases hlt : v.1 + 1 < D
          · simp only [hlt, ↓reduceIte, crossed]
            by_cases h1 : v ∈ U <;> by_cases h2 : (v.1 + 1, v.2) ∈ U
            · simp [h1, h2]
            · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, iff_false, not_true_eq_false]
              exact (hstep_le _ _).1
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, false_iff, not_true_eq_false]
              exact (hstep_le _ _).2
            · simp [h1, h2]
          · simp only [hlt, ↓reduceIte]; exact le_refl 0
        have hB : (if v.2 + 1 < D then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0) ≤ (if v.2 + 1 < D then crossed U v (v.1, v.2 + 1) else 0) := by
          by_cases hlt : v.2 + 1 < D
          · simp only [hlt, ↓reduceIte, crossed]
            by_cases h1 : v ∈ U <;> by_cases h2 : (v.1, v.2 + 1) ∈ U
            · simp [h1, h2]
            · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, iff_false, not_true_eq_false]
              exact (hstep_le _ _).2
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, false_iff, not_true_eq_false]
              exact (hstep_le _ _).1
            · simp [h1, h2]
          · simp only [hlt, ↓reduceIte]; exact le_refl 0
        convert add_le_add hA hB
      have hfin : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (D - 1, i) ∈ U then dy f D i else 0) -
           (if (i, D - 1) ∈ U then dx f i D else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) +
          (∑ v ∈ cells,
            ((if v.1 + 1 < D then
                (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
                 else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
                 else 0)
              else 0) +
             (if v.2 + 1 < D then
                (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
                 else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
                 else 0)
              else 0))) ≤ boundary U +
          (∑ i ∈ Finset.range D,
            ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
             (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        linarith only [hrim_eq, hbd_le]
      dsimp only [charge]
      convert hfin
  · rintro ⟨htot, hcuts_pick⟩
    have hcuts : ∀ U, region U → 6 * (∑ a ∈ holes U, z a) ≤ charge U := fun U hregU =>
      le_trans (hcuts_pick (holes U)) ((hpick_spec (holes U)).2.2 U hregU rfl)
    let solidCells : Finset (ℕ × ℕ) := cells.filter (fun v => ¬isHoleCell v)
    let V := Sum F {v : ℕ × ℕ // v ∈ solidCells}
    let cellsOf : V → Finset (ℕ × ℕ) := fun u =>
      match u with
      | Sum.inl a => holeBox a
      | Sum.inr c => {c.val}
    have hcellsOf_sub : ∀ u : V, cellsOf u ⊆ cells := by
      intro u; cases u with
      | inl a => exact hbox_sub a
      | inr c => intro v hv; rw [Finset.mem_singleton.1 hv]; exact (Finset.mem_filter.1 c.property).1
    have hcellsOf_disj : ∀ u1 u2 : V, u1 ≠ u2 → Disjoint (cellsOf u1) (cellsOf u2) := by
      intro u1 u2 hne
      cases u1 with
      | inl a1 =>
        cases u2 with
        | inl a2 => exact hbox_disj a1 a2 (fun h => hne (congrArg Sum.inl h))
        | inr c2 =>
          rw [Finset.disjoint_right]
          intro v hv hbox
          rw [Finset.mem_singleton.1 hv] at hbox
          exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hbox⟩)
      | inr c1 =>
        cases u2 with
        | inl a2 =>
          rw [Finset.disjoint_left]
          intro v hv hbox
          rw [Finset.mem_singleton.1 hv] at hbox
          exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hbox⟩)
        | inr c2 =>
          rw [Finset.disjoint_singleton]
          exact fun h => hne (congrArg Sum.inr (Subtype.ext h))
    have hcellsOf_cover : ∀ v ∈ cells, ∃ u : V, v ∈ cellsOf u := by
      intro v hv
      by_cases hh : isHoleCell v
      · obtain ⟨a, ha⟩ := (hcell_hole_iff v hv).1 hh
        exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr ⟨v, Finset.mem_filter.2 ⟨hv, hh⟩⟩, Finset.mem_singleton_self v⟩
    let proj : ℕ × ℕ → V := fun v =>
      if hv : v ∈ cells then Classical.choose (hcellsOf_cover v hv)
      else Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hproj_mem : ∀ v ∈ cells, v ∈ cellsOf (proj v) := fun v hv => by
      dsimp only [proj]; rw [dif_pos hv]; exact Classical.choose_spec (hcellsOf_cover v hv)
    have hproj_eq : ∀ (v : ℕ × ℕ) (u : V), v ∈ cellsOf u → proj v = u := by
      intro v u hvu
      have hv : v ∈ cells := hcellsOf_sub u hvu
      by_contra hne
      exact Finset.disjoint_left.1 (hcellsOf_disj (proj v) u hne) (hproj_mem v hv) hvu
    have hproj_hole : ∀ (v : ℕ × ℕ), v ∈ cells → ∀ a : F, proj v = Sum.inl a → v ∈ holeBox a := by
      intro v hv a ha
      have h := hproj_mem v hv
      rw [ha] at h
      exact h
    have hproj_solid : ∀ (v : ℕ × ℕ), v ∈ cells → ∀ c : {v : ℕ × ℕ // v ∈ solidCells},
        proj v = Sum.inr c → v = c.val := by
      intro v hv c hc
      have h := hproj_mem v hv
      rw [hc] at h
      exact Finset.mem_singleton.1 h
    let Uof : Finset V → Finset (ℕ × ℕ) := fun W => W.biUnion cellsOf
    have hUof_mem : ∀ (W : Finset V) (v : ℕ × ℕ), v ∈ cells → (v ∈ Uof W ↔ proj v ∈ W) := by
      intro W v hv
      simp only [Uof, Finset.mem_biUnion]
      constructor
      · rintro ⟨u, huW, hvu⟩; rwa [hproj_eq v u hvu]
      · intro h; exact ⟨proj v, h, hproj_mem v hv⟩
    have hUof_reg : ∀ W : Finset V, region (Uof W) := by
      intro W
      refine ⟨fun v hv => by
        rw [Finset.mem_biUnion] at hv; obtain ⟨u, _, hvu⟩ := hv; exact hcellsOf_sub u hvu,
        fun a x hx y hy => ?_⟩
      have h1 : ((loc a).1 + x, (loc a).2 + y) ∈ cellsOf (Sum.inl a) :=
        Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩
      have h2 : loc a ∈ cellsOf (Sum.inl a) := hloc_mem a
      rw [hUof_mem W _ (hcellsOf_sub (Sum.inl a) h1), hUof_mem W _ (hcellsOf_sub (Sum.inl a) h2),
        hproj_eq _ (Sum.inl a) h1, hproj_eq _ (Sum.inl a) h2]
    have hUof_holes : ∀ W : Finset V, holes (Uof W) = Finset.univ.filter (fun a : F => Sum.inl a ∈ W) := by
      intro W; ext a
      have h2 : loc a ∈ cellsOf (Sum.inl a) := hloc_mem a
      simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hUof_mem W _ (hcellsOf_sub (Sum.inl a) h2), hproj_eq _ (Sum.inl a) h2]
    let E_h : Finset (ℕ × ℕ) := cells.filter (fun v => v.1 + 1 < D ∧ proj v ≠ proj (v.1 + 1, v.2))
    let E_v : Finset (ℕ × ℕ) := cells.filter (fun v => v.2 + 1 < D ∧ proj v ≠ proj (v.1, v.2 + 1))
    let cap : V → V → ℕ := fun u w =>
      (E_h.filter (fun v => proj v = u ∧ proj (v.1 + 1, v.2) = w)).card +
      (E_v.filter (fun v => proj v = u ∧ proj (v.1, v.2 + 1) = w)).card
    have hhole_interior : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a →
        0 < v.1 ∧ v.1 + 1 < D ∧ 0 < v.2 ∧ v.2 + 1 < D := by
      intro a v hv
      simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
      obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, p] at h1 h2 ⊢
      refine ⟨by omega, by nlinarith only [h1, hqx, hb], by omega, by nlinarith only [h2, hqy, hb]⟩
    have hcap_le1 : ∀ u w : V, cap u w ≤ 1 ∧ ¬(0 < cap u w ∧ 0 < cap w u) := by
      have hno_hole_adj : ∀ a1 a2 : F, a1 ≠ a2 →
          ∀ v1 ∈ holeBox a1, ∀ v2 ∈ holeBox a2,
            v2 ≠ (v1.1 + 1, v1.2) ∧ v2 ≠ (v1.1, v1.2 + 1) := by
        intro a1 a2 hne v1 h1 v2 h2
        rw [hbox_mem_iff] at h1 h2
        constructor
        · intro heq
          have hx : v2.1 = v1.1 + 1 := (Prod.mk.inj heq).1
          have hy : v2.2 = v1.2 := (Prod.mk.inj heq).2
          have ha2 : a1.2 = a2.2 := Fin.ext (h1.2.2.1.symm.trans (by rw [← hy]; exact h2.2.2.1))
          have ha1 : a1.1 ≠ a2.1 := fun h => hne (Prod.ext h ha2)
          have h1d := Nat.div_add_mod v1.1 p
          have h2d := Nat.div_add_mod v2.1 p
          rw [h1.1, Nat.mul_comm p] at h1d; rw [h2.1, Nat.mul_comm p] at h2d
          have hm1 : v1.1 % p < p := Nat.mod_lt _ hp_pos
          have hm2 : v2.1 % p < p := Nat.mod_lt _ hp_pos
          have hne_val : a1.1.val ≠ a2.1.val := fun h => ha1 (Fin.ext h)
          by_cases hlt : a1.1.val < a2.1.val
          · have hle : (a1.1.val + 1) * p ≤ a2.1.val * p := Nat.mul_le_mul_right p hlt
            nlinarith only [hle, h1d, h2d, hx, h1.2.1, h2.2.1, hm1, hm2, hb, hp_eq]
          · have hle : (a2.1.val + 1) * p ≤ a1.1.val * p := Nat.mul_le_mul_right p (by omega)
            nlinarith only [hle, h1d, h2d, hx, h1.2.1, h2.2.1, hm1, hm2, hb, hp_eq]
        · intro heq
          have hx : v2.1 = v1.1 := (Prod.mk.inj heq).1
          have hy : v2.2 = v1.2 + 1 := (Prod.mk.inj heq).2
          have ha1 : a1.1 = a2.1 := Fin.ext (h1.1.symm.trans (by rw [← hx]; exact h2.1))
          have ha2 : a1.2 ≠ a2.2 := fun h => hne (Prod.ext ha1 h)
          have h1d := Nat.div_add_mod v1.2 p
          have h2d := Nat.div_add_mod v2.2 p
          rw [h1.2.2.1, Nat.mul_comm p] at h1d; rw [h2.2.2.1, Nat.mul_comm p] at h2d
          have hm1 : v1.2 % p < p := Nat.mod_lt _ hp_pos
          have hm2 : v2.2 % p < p := Nat.mod_lt _ hp_pos
          have hne_val : a1.2.val ≠ a2.2.val := fun h => ha2 (Fin.ext h)
          by_cases hlt : a1.2.val < a2.2.val
          · have hle : (a1.2.val + 1) * p ≤ a2.2.val * p := Nat.mul_le_mul_right p hlt
            nlinarith only [hle, h1d, h2d, hy, h1.2.2.2, h2.2.2.2, hm1, hm2, hb, hp_eq]
          · have hle : (a2.2.val + 1) * p ≤ a1.2.val * p := Nat.mul_le_mul_right p (by omega)
            nlinarith only [hle, h1d, h2d, hy, h1.2.2.2, h2.2.2.2, hm1, hm2, hb, hp_eq]
      have hcard_le_one : ∀ (S : Finset (ℕ × ℕ)), (∀ x ∈ S, ∀ y ∈ S, x = y) → S.card ≤ 1 := by
        intro S huniq
        by_cases he : S.Nonempty
        · obtain ⟨x, hx⟩ := he
          have : S = {x} := by ext y; simp only [Finset.mem_singleton]; exact ⟨fun hy => huniq y hy x hx, fun hy => hy ▸ hx⟩
          rw [this, Finset.card_singleton]
        · rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.card_empty]; omega
      have hEh_sub : ∀ v, v ∈ E_h → v ∈ cells ∧ (v.1 + 1, v.2) ∈ cells := by
        intro v hv
        simp only [E_h, Finset.mem_filter] at hv
        refine ⟨hv.1, Finset.mem_product.2 ⟨Finset.mem_range.2 hv.2.1, (Finset.mem_product.1 hv.1).2⟩⟩
      have hEv_sub : ∀ v, v ∈ E_v → v ∈ cells ∧ (v.1, v.2 + 1) ∈ cells := by
        intro v hv
        simp only [E_v, Finset.mem_filter] at hv
        refine ⟨hv.1, Finset.mem_product.2 ⟨(Finset.mem_product.1 hv.1).1, Finset.mem_range.2 hv.2.1⟩⟩
      intro u w
      have hcap0_hh : ∀ a1 a2 : F, cap (Sum.inl a1) (Sum.inl a2) = 0 := by
        intro a1 a2
        have h1 : E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, h1, h2⟩
          have hne : a1 ≠ a2 := fun h => (Finset.mem_filter.1 hv).2.2 (by rw [h1, h2, h])
          exact (hno_hole_adj a1 a2 hne v (hproj_hole v (hEh_sub v hv).1 a1 h1) _
            (hproj_hole _ (hEh_sub v hv).2 a2 h2)).1 rfl
        have h2 : E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, h1, h2⟩
          have hne : a1 ≠ a2 := fun h => (Finset.mem_filter.1 hv).2.2 (by rw [h1, h2, h])
          exact (hno_hole_adj a1 a2 hne v (hproj_hole v (hEv_sub v hv).1 a1 h1) _
            (hproj_hole _ (hEv_sub v hv).2 a2 h2)).2 rfl
        simp [cap, h1, h2]
      have hbox_bounds : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a →
          (loc a).1 ≤ v.1 ∧ v.1 < (loc a).1 + l ∧ (loc a).2 ≤ v.2 ∧ v.2 < (loc a).2 + l := by
        intro a v hv
        simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
        obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
        exact ⟨by omega, by omega, by omega, by omega⟩
      cases u with
      | inl a1 =>
        cases w with
        | inl a2 => rw [hcap0_hh]; simp
        | inr c2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1 + 1, v2.2) = c2.val := hproj_solid _ (hEh_sub v2 h2.1).2 c2 h2.2.2
            have he := e1.trans e2.symm
            exact Prod.ext (by have := congrArg Prod.fst he; dsimp at this; omega) (by have := congrArg Prod.snd he; exact this)
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : (v1.1, v1.2 + 1) = c2.val := hproj_solid _ (hEv_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            have he := e1.trans e2.symm
            exact Prod.ext (by have := congrArg Prod.fst he; exact this) (by have := congrArg Prod.snd he; dsimp at this; omega)
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have hm1 : v1 ∈ holeBox a1 := hproj_hole v1 (hEh_sub v1 h1.1).1 a1 h1.2.1
            have hm2 : v2 ∈ holeBox a1 := hproj_hole v2 (hEv_sub v2 h2.1).1 a1 h2.2.1
            have e1 : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            have hb1 := hbox_bounds a1 v1 hm1
            have hb2 := hbox_bounds a1 v2 hm2
            have hcs : c2.val ∈ holeBox a1 := by
              refine Finset.mem_image.2 ⟨(c2.val.1 - (loc a1).1, c2.val.2 - (loc a1).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rw [← e2]; dsimp only; omega
              · rw [← e1]; dsimp only; omega
              · ext <;> dsimp only
                · rw [← e1]; omega
                · rw [← e2]; omega
            exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hcs⟩)
          have hno_rev : ¬(0 < cap (Sum.inl a1) (Sum.inr c2) ∧ 0 < cap (Sum.inr c2) (Sum.inl a1)) := by
            rintro ⟨hf, hb_r⟩
            have h1 : ∃ v ∈ holeBox a1, (v.1 + 1, v.2) = c2.val ∨ (v.1, v.2 + 1) = c2.val := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEh_sub v hv.1).1 a1 hv.2.1,
                  Or.inl (hproj_solid _ (hEh_sub v hv.1).2 c2 hv.2.2)⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card := by dsimp [cap] at hf; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEv_sub v hv.1).1 a1 hv.2.1,
                  Or.inr (hproj_solid _ (hEv_sub v hv.1).2 c2 hv.2.2)⟩
            have h2 : ∃ v ∈ holeBox a1, (c2.val.1 + 1, c2.val.2) = v ∨ (c2.val.1, c2.val.2 + 1) = v := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr c2 ∧ proj (v.1 + 1, v.2) = Sum.inl a1)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                have ev : v = c2.val := hproj_solid v (hEh_sub v hv.1).1 c2 hv.2.1
                exact ⟨(v.1 + 1, v.2), hproj_hole _ (hEh_sub v hv.1).2 a1 hv.2.2, Or.inl (by rw [ev])⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr c2 ∧ proj (v.1, v.2 + 1) = Sum.inl a1)).card := by dsimp [cap] at hb_r; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                have ev : v = c2.val := hproj_solid v (hEv_sub v hv.1).1 c2 hv.2.1
                exact ⟨(v.1, v.2 + 1), hproj_hole _ (hEv_sub v hv.1).2 a1 hv.2.2, Or.inr (by rw [ev])⟩
            obtain ⟨v1, hv1, hr1⟩ := h1
            obtain ⟨v2, hv2, hr2⟩ := h2
            have hb1 := hbox_bounds a1 v1 hv1
            have hb2 := hbox_bounds a1 v2 hv2
            have hcs : c2.val ∈ holeBox a1 := by
              refine Finset.mem_image.2 ⟨(c2.val.1 - (loc a1).1, c2.val.2 - (loc a1).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · ext <;> dsimp only <;>
                  (rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                   (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                    have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                    dsimp only at h1a h1b h2a h2b; omega))
            exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hcs⟩)
          refine ⟨?_, hno_rev⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
      | inr c1 =>
        cases w with
        | inl a2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEh_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEv_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            have hm1 : (c1.val.1 + 1, c1.val.2) ∈ holeBox a2 := by
              rw [← e1]; exact hproj_hole _ (hEh_sub v1 h1.1).2 a2 h1.2.2
            have hm2 : (c1.val.1, c1.val.2 + 1) ∈ holeBox a2 := by
              rw [← e2]; exact hproj_hole _ (hEv_sub v2 h2.1).2 a2 h2.2.2
            have hb1 := hbox_bounds a2 _ hm1
            have hb2 := hbox_bounds a2 _ hm2
            have hcs : c1.val ∈ holeBox a2 := by
              refine Finset.mem_image.2 ⟨(c1.val.1 - (loc a2).1, c1.val.2 - (loc a2).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp at hb1 hb2; omega),
                  Finset.mem_range.2 (by dsimp at hb1 hb2; omega)⟩, ?_⟩
              ext <;> (dsimp at hb1 hb2 ⊢; omega)
            exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hcs⟩)
          have hno_rev : ¬(0 < cap (Sum.inr c1) (Sum.inl a2) ∧ 0 < cap (Sum.inl a2) (Sum.inr c1)) := by
            rintro ⟨hf, hb_r⟩
            have h2 : ∃ v ∈ holeBox a2, (v.1 + 1, v.2) = c1.val ∨ (v.1, v.2 + 1) = c1.val := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inl a2 ∧ proj (v.1 + 1, v.2) = Sum.inr c1)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEh_sub v hv.1).1 a2 hv.2.1,
                  Or.inl (hproj_solid _ (hEh_sub v hv.1).2 c1 hv.2.2)⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inl a2 ∧ proj (v.1, v.2 + 1) = Sum.inr c1)).card := by dsimp [cap] at hb_r; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEv_sub v hv.1).1 a2 hv.2.1,
                  Or.inr (hproj_solid _ (hEv_sub v hv.1).2 c1 hv.2.2)⟩
            have h1 : ∃ v ∈ holeBox a2, (c1.val.1 + 1, c1.val.2) = v ∨ (c1.val.1, c1.val.2 + 1) = v := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                have ev : v = c1.val := hproj_solid v (hEh_sub v hv.1).1 c1 hv.2.1
                exact ⟨(v.1 + 1, v.2), hproj_hole _ (hEh_sub v hv.1).2 a2 hv.2.2, Or.inl (by rw [ev])⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).card := by dsimp [cap] at hf; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                have ev : v = c1.val := hproj_solid v (hEv_sub v hv.1).1 c1 hv.2.1
                exact ⟨(v.1, v.2 + 1), hproj_hole _ (hEv_sub v hv.1).2 a2 hv.2.2, Or.inr (by rw [ev])⟩
            obtain ⟨v1, hv1, hr1⟩ := h2
            obtain ⟨v2, hv2, hr2⟩ := h1
            have hb1 := hbox_bounds a2 v1 hv1
            have hb2 := hbox_bounds a2 v2 hv2
            have hcs : c1.val ∈ holeBox a2 := by
              refine Finset.mem_image.2 ⟨(c1.val.1 - (loc a2).1, c1.val.2 - (loc a2).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · ext <;> dsimp only <;>
                  (rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                   (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                    have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                    dsimp only at h1a h1b h2a h2b; omega))
            exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hcs⟩)
          refine ⟨?_, hno_rev⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
        | inr c2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEh_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEv_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hlt_sum : ∀ u' w' : {v : ℕ × ℕ // v ∈ solidCells}, 0 < cap (Sum.inr u') (Sum.inr w') →
              u'.val.1 + u'.val.2 + 1 = w'.val.1 + w'.val.2 := by
            intro u' w' hpos
            by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr u' ∧ proj (v.1 + 1, v.2) = Sum.inr w')).card
            · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
              simp only [Finset.mem_filter] at hv
              have e1 : v = u'.val := hproj_solid v (hEh_sub v hv.1).1 u' hv.2.1
              have e2 : (v.1 + 1, v.2) = w'.val := hproj_solid _ (hEh_sub v hv.1).2 w' hv.2.2
              rw [← e1, ← e2]; dsimp; omega
            · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr u' ∧ proj (v.1, v.2 + 1) = Sum.inr w')).card := by dsimp [cap] at hpos; omega
              obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
              simp only [Finset.mem_filter] at hv
              have e1 : v = u'.val := hproj_solid v (hEv_sub v hv.1).1 u' hv.2.1
              have e2 : (v.1, v.2 + 1) = w'.val := hproj_solid _ (hEv_sub v hv.1).2 w' hv.2.2
              rw [← e1, ← e2]; dsimp; omega
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have e1a : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e1b : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2a : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            have e2b : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            rw [e1a] at e1b; rw [e2a] at e2b
            have := congrArg Prod.fst (e1b.trans e2b.symm); dsimp at this; omega
          refine ⟨?_, fun ⟨h1, h2⟩ => by have := hlt_sum c1 c2 h1; have := hlt_sum c2 c1 h2; omega⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
    let rimTerm : Finset (ℕ × ℕ) → ℤ := fun U => ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
       (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    have hrim_add : ∀ W : Finset V, rimTerm (Uof W) = ∑ u ∈ W, rimTerm (cellsOf u) := by
      intro W
      have h1 : ∀ (q : ℕ × ℕ) (val : ℤ), q ∈ cells →
          (if q ∈ Uof W then val else 0) = ∑ u ∈ W, if q ∈ cellsOf u then val else 0 := by
        intro q val hq
        by_cases hm : proj q ∈ W
        · rw [if_pos ((hUof_mem W q hq).2 hm)]
          rw [Finset.sum_eq_single (proj q)]
          · rw [if_pos (hproj_mem q hq)]
          · intro u _ hne; rw [if_neg (fun h => hne (hproj_eq q u h).symm)]
          · intro hnot; exact (hnot hm).elim
        · rw [if_neg (fun h => hm ((hUof_mem W q hq).1 h))]
          symm; apply Finset.sum_eq_zero
          intro u huW; rw [if_neg (fun h => hm (hproj_eq q u h ▸ huW))]
      dsimp only [rimTerm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h0 : (i, 0) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hD_pos⟩
      have h1' : (D - 1, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hi⟩
      have h2 : (i, D - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (by omega)⟩
      have h3 : (0, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hD_pos, Finset.mem_range.2 hi⟩
      rw [h1 _ _ h0, h1 _ _ h1', h1 _ _ h2, h1 _ _ h3]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    let D_raw : V → ℤ := fun u =>
      (match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0) - rimTerm (cellsOf u)
    have hD_raw_sum_W : ∀ W : Finset V,
        ∑ u ∈ W, D_raw u = 6 * (∑ a ∈ holes (Uof W), z a) - rimTerm (Uof W) := by
      intro W
      simp only [D_raw, Finset.sum_sub_distrib, ← hrim_add W]
      congr 1
      rw [hUof_holes W, Finset.mul_sum]
      have h1 : (∑ u ∈ W, match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0) =
          ∑ u ∈ W.filter (fun u => ∃ a, u = Sum.inl a), match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _; cases u <;> simp
      rw [h1]
      apply Finset.sum_bij (fun u _ => match u with | Sum.inl a => a | Sum.inr _ => (⟨0, by omega⟩, ⟨0, by omega⟩))
      · intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨huW, a, rfl⟩ := hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a, huW⟩
      · intro u1 h1 u2 h2 heq
        obtain ⟨_, a1, rfl⟩ := Finset.mem_filter.1 h1
        obtain ⟨_, a2, rfl⟩ := Finset.mem_filter.1 h2
        dsimp at heq; rw [heq]
      · intro a ha
        exact ⟨Sum.inl a, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, ⟨a, rfl⟩⟩, rfl⟩
      · intro u hu
        obtain ⟨_, a, rfl⟩ := Finset.mem_filter.1 hu; rfl
    have hUof_univ : Uof Finset.univ = cells := by
      ext v
      simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu⟩ => hcellsOf_sub u hu, hcellsOf_cover v⟩
    have hD_raw_tot : ∑ u : V, D_raw u = 0 := by
      rw [hD_raw_sum_W Finset.univ, hUof_univ]
      have hh : holes cells = Finset.univ := by ext a; simp [holes, hbox_sub a (hloc_mem a)]
      rw [hh, htot]
      have hrim_all : rimTerm cells = around rim 0 0 D := by
        dsimp only [rimTerm, around]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have h0 : (i, 0) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hD_pos⟩
        have h1' : (D - 1, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hi⟩
        have h2 : (i, D - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (by omega)⟩
        have h3 : (0, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hD_pos, Finset.mem_range.2 hi⟩
        simp [h0, h1', h2, h3]
      rw [hrim_all, sub_self]
    have hcut_eq : ∀ W : Finset V,
        (∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) = boundary (Uof W) := by
      intro W
      have hcap_sum : ∀ (P : V → V → Prop),
          (∑ u : V, ∑ w : V, if P u w then (cap u w : ℤ) else 0) =
          (∑ v ∈ E_h, if P (proj v) (proj (v.1 + 1, v.2)) then (1 : ℤ) else 0) +
          (∑ v ∈ E_v, if P (proj v) (proj (v.1, v.2 + 1)) then (1 : ℤ) else 0) := by
        intro P
        have hpart : ∀ (E0 : Finset (ℕ × ℕ)) (f1 f2 : ℕ × ℕ → V),
            (∑ u : V, ∑ w : V, if P u w then ((E0.filter (fun v => f1 v = u ∧ f2 v = w)).card : ℤ) else 0) =
            ∑ v ∈ E0, if P (f1 v) (f2 v) then (1 : ℤ) else 0 := by
          intro E0 f1 f2
          have hstep1 : ∀ u w : V,
              (if P u w then ((E0.filter (fun v => f1 v = u ∧ f2 v = w)).card : ℤ) else 0) =
              ∑ v ∈ E0, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0 := by
            intro u w
            by_cases hP : P u w
            · simp only [hP, true_and, ↓reduceIte, Finset.sum_boole]
            · simp [hP]
          simp_rw [hstep1]
          trans (∑ v ∈ E0, ∑ u : V, ∑ w : V, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0)
          · trans (∑ u : V, ∑ v ∈ E0, ∑ w : V, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0)
            · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
            · exact Finset.sum_comm
          · apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_eq_single (f1 v)]
            · rw [Finset.sum_eq_single (f2 v)]
              · simp
              · intro w _ hne; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro u _ hne
              apply Finset.sum_eq_zero; intro w _; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [cap, Nat.cast_add, ite_add_zero]
        simp_rw [Finset.sum_add_distrib]
        rw [hpart E_h proj (fun v => proj (v.1 + 1, v.2)),
            hpart E_v proj (fun v => proj (v.1, v.2 + 1))]
      have hL : (∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) =
          ∑ u : V, ∑ w : V, if (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W) then (cap u w : ℤ) else 0 := by
        have h1 : (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) =
            ∑ u : V, ∑ w : V, if u ∈ W ∧ w ∉ W then (cap u w : ℤ) else 0 := by
          symm
          have hrow : ∀ u : V, (∑ w : V, if u ∈ W ∧ w ∉ W then (cap u w : ℤ) else 0) =
              if u ∈ W then ∑ w ∈ Wᶜ, (cap u w : ℤ) else 0 := by
            intro u
            by_cases hu : u ∈ W
            · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter]
              congr 1; ext w; simp
            · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have h2 : (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap w u : ℤ)) =
            ∑ u : V, ∑ w : V, if u ∉ W ∧ w ∈ W then (cap u w : ℤ) else 0 := by
          rw [Finset.sum_comm]
          symm
          have hrow : ∀ u : V, (∑ w : V, if u ∉ W ∧ w ∈ W then (cap u w : ℤ) else 0) =
              if u ∉ W then ∑ w ∈ W, (cap u w : ℤ) else 0 := by
            intro u
            by_cases hu : u ∈ W
            · simp only [hu, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
            · simp only [hu, not_false_eq_true, true_and, ↓reduceIte, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp_rw [hrow, ← Finset.sum_filter]
          congr 1; ext u; simp
        simp_rw [Finset.sum_add_distrib]
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : u ∈ W <;> by_cases hw : w ∈ W <;> simp [hu, hw]
      rw [hL]
      have hcs : (∑ u : V, ∑ w : V, if (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W) then (cap u w : ℤ) else 0) =
          (∑ v ∈ E_h, if (proj v ∈ W ∧ proj (v.1 + 1, v.2) ∉ W) ∨ (proj v ∉ W ∧ proj (v.1 + 1, v.2) ∈ W) then (1 : ℤ) else 0) +
          (∑ v ∈ E_v, if (proj v ∈ W ∧ proj (v.1, v.2 + 1) ∉ W) ∨ (proj v ∉ W ∧ proj (v.1, v.2 + 1) ∈ W) then (1 : ℤ) else 0) := by
        convert hcap_sum (fun u w => (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W))
      rw [hcs]
      dsimp only [boundary]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [E_h, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hlt : v.1 + 1 < D
        · have hv2 : (v.1 + 1, v.2) ∈ cells :=
            Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, (Finset.mem_product.1 hv).2⟩
          rw [if_pos hlt]
          dsimp only [crossed]
          rw [hUof_mem W v hv, hUof_mem W _ hv2]
          by_cases heq : proj v = proj (v.1 + 1, v.2)
          · simp [heq]
          · rw [if_pos ⟨hlt, heq⟩]
            by_cases h1 : proj v ∈ W <;> by_cases h2 : proj (v.1 + 1, v.2) ∈ W <;> simp [h1, h2]
        · simp [hlt]
      · simp only [E_v, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hlt : v.2 + 1 < D
        · have hv2 : (v.1, v.2 + 1) ∈ cells :=
            Finset.mem_product.2 ⟨(Finset.mem_product.1 hv).1, Finset.mem_range.2 hlt⟩
          rw [if_pos hlt]
          dsimp only [crossed]
          rw [hUof_mem W v hv, hUof_mem W _ hv2]
          by_cases heq : proj v = proj (v.1, v.2 + 1)
          · simp [heq]
          · rw [if_pos ⟨hlt, heq⟩]
            by_cases h1 : proj v ∈ W <;> by_cases h2 : proj (v.1, v.2 + 1) ∈ W <;> simp [h1, h2]
        · simp [hlt]
    have hdeg_parity : ∀ u : V,
        Even ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) := by
      intro u
      have hsub_ev : ∀ a b : ℤ, Even (a + b) → Even (a - b) := fun a b ⟨k, hk⟩ => ⟨k - b, by omega⟩
      have htot_deg : (∑ w : V, ((cap u w : ℤ) + (cap w u : ℤ))) = boundary (Uof {u}) := by
        have h := hcut_eq {u}
        simp only [Finset.sum_singleton] at h
        have hc0 : cap u u = 0 := by
          have : ¬(0 < cap u u ∧ 0 < cap u u) := (hcap_le1 u u).2
          omega
        have hcompl : (∑ w ∈ ({u} : Finset V)ᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) =
            ∑ w : V, ((cap u w : ℤ) + (cap w u : ℤ)) := by
          have := Finset.sum_add_sum_compl {u} (fun w => (cap u w : ℤ) + (cap w u : ℤ))
          simp only [Finset.sum_singleton, hc0, Nat.cast_zero, add_zero, zero_add] at this
          exact this
        rw [← hcompl, h]
      have hdiff_ev : Even ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) ↔
          Even (boundary (Uof {u}) + D_raw u) := by
        rw [← htot_deg]
        simp only [Finset.sum_add_distrib]
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k + (∑ w : V, (cap w u : ℤ)) + D_raw u, by omega⟩
        · exact ⟨k - (∑ w : V, (cap w u : ℤ)) - D_raw u, by omega⟩
      rw [hdiff_ev]
      have hU_eq : Uof {u} = cellsOf u := by simp [Uof]
      rw [hU_eq]
      cases u with
      | inl a =>
        have hrim0 : rimTerm (holeBox a) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hnot0 : (i, 0) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.1; omega
          have hnot1 : (D - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
          have hnot2 : (i, D - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
          have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
          simp [hnot0, hnot1, hnot2, hnot3]
        have hbd_ev : Even (boundary (holeBox a)) := by
          have hones := sum_cellCirc_green D hD_pos (fun _ _ => 1) (fun _ _ => 1) (holeBox a) (hbox_sub a)
          have hzero_l : (∑ v ∈ holeBox a, cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
            apply Finset.sum_eq_zero; intro v _; simp [cellCirc]
          have hzero_r : (∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ holeBox a then (1 : ℤ) else 0) + (if (D - 1, i) ∈ holeBox a then 1 else 0) -
               (if (i, D - 1) ∈ holeBox a then 1 else 0) - (if (0, i) ∈ holeBox a then 1 else 0))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hnot0 : (i, 0) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.1; omega
            have hnot1 : (D - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
            have hnot2 : (i, D - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
            have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
            simp [hnot0, hnot1, hnot2, hnot3]
          rw [hzero_l, hzero_r, zero_add] at hones
          have hsum_ev : Even (boundary (holeBox a) +
              (∑ v ∈ cells,
                ((if v.1 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0)
                  else 0) +
                 (if v.2 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0)
                  else 0)))) := by
            dsimp only [boundary]
            rw [← Finset.sum_add_distrib]
            apply Finset.even_sum
            intro v _
            have hA : Even ((if v.1 + 1 < D then crossed (holeBox a) v (v.1 + 1, v.2) else 0) +
                (if v.1 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.1 + 1 < D
              · by_cases h1 : v ∈ holeBox a <;> by_cases h2 : (v.1 + 1, v.2) ∈ holeBox a <;>
                  (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
              · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
            have hB : Even ((if v.2 + 1 < D then crossed (holeBox a) v (v.1, v.2 + 1) else 0) +
                (if v.2 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.2 + 1 < D
              · by_cases h1 : v ∈ holeBox a <;> by_cases h2 : (v.1, v.2 + 1) ∈ holeBox a <;>
                  (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
              · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
            obtain ⟨ka, hka⟩ := hA; obtain ⟨kb, hkb⟩ := hB
            exact ⟨ka + kb, by omega⟩
          rw [← hones, add_zero] at hsum_ev
          exact hsum_ev
        obtain ⟨kb, hkb⟩ := hbd_ev
        dsimp only [D_raw, cellsOf]
        rw [hrim0, sub_zero]
        exact ⟨kb + 3 * z a, by omega⟩
      | inr c =>
        have hstep_odd : ∀ u v : Fin 3, step u v = 1 ∨ step u v = -1 := fun u v => by
          dsimp only [step]; split_ifs <;> simp
        have hones := sum_cellCirc_green D hD_pos (fun _ _ => 1) (fun _ _ => 1) {c.val}
          (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 c.property).1)
        have hzero_l : (∑ v ∈ ({c.val} : Finset (ℕ × ℕ)), cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
          simp [cellCirc]
        rw [hzero_l] at hones
        have hrim_par : Even (rimTerm {c.val} -
            ∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0) +
               (if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
               (if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
               (if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0))) := by
          dsimp only [rimTerm]
          rw [← Finset.sum_sub_distrib]
          apply Finset.even_sum
          intro i _
          have e1 : Even ((if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then dx rim i 0 else 0) -
              (if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dx]; rcases hstep_odd (rim i 0) (rim (i + 1) 0) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e2 : Even ((if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then dy rim D i else 0) -
              (if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dy]; rcases hstep_odd (rim D i) (rim D (i + 1)) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e3 : Even ((if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then dx rim i D else 0) -
              (if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dx]; rcases hstep_odd (rim i D) (rim (i + 1) D) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e4 : Even ((if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then dy rim 0 i else 0) -
              (if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dy]; rcases hstep_odd (rim 0 i) (rim 0 (i + 1)) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2; obtain ⟨k3, hk3⟩ := e3; obtain ⟨k4, hk4⟩ := e4
          exact ⟨k1 + k2 - k3 - k4, by omega⟩
        have hbd_par : Even (boundary {c.val} +
            (∑ v ∈ cells,
              ((if v.1 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0)
                else 0) +
               (if v.2 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0)
                else 0)))) := by
          dsimp only [boundary]
          rw [← Finset.sum_add_distrib]
          apply Finset.even_sum
          intro v _
          have hA : Even ((if v.1 + 1 < D then crossed {c.val} v (v.1 + 1, v.2) else 0) +
              (if v.1 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.1 + 1 < D
            · by_cases h1 : v ∈ ({c.val} : Finset (ℕ × ℕ)) <;> by_cases h2 : (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) <;>
                (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
            · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
          have hB : Even ((if v.2 + 1 < D then crossed {c.val} v (v.1, v.2 + 1) else 0) +
              (if v.2 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.2 + 1 < D
            · by_cases h1 : v ∈ ({c.val} : Finset (ℕ × ℕ)) <;> by_cases h2 : (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) <;>
                (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
            · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
          obtain ⟨ka, hka⟩ := hA; obtain ⟨kb, hkb⟩ := hB
          exact ⟨ka + kb, by omega⟩
        obtain ⟨k1, hk1⟩ := hrim_par; obtain ⟨k2, hk2⟩ := hbd_par
        dsimp only [D_raw, cellsOf]
        dsimp only [cells] at hk2
        exact ⟨k2 - k1, by omega⟩
    let B : V → ℤ := fun u => ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) / 2
    have h2B : ∀ u : V, 2 * B u = (∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u := by
      intro u; obtain ⟨k, hk⟩ := hdeg_parity u
      dsimp only [B]; omega
    have hsumB : ∑ u : V, B u = 0 := by
      have h2 : 2 * (∑ u : V, B u) = 0 := by
        rw [Finset.mul_sum]
        simp_rw [h2B]
        simp only [Finset.sum_sub_distrib, hD_raw_tot, sub_zero]
        rw [Finset.sum_comm (f := fun u w => (cap w u : ℤ))]
        exact sub_self _
      omega
    have hcutB : ∀ W : Finset V, ∑ u ∈ W, B u ≤ ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ) := by
      intro W
      have h2 : 2 * (∑ u ∈ W, B u) ≤ 2 * (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) := by
        rw [Finset.mul_sum]
        simp_rw [h2B]
        simp only [Finset.sum_sub_distrib]
        have hnet_cap : (∑ u ∈ W, ∑ w : V, (cap u w : ℤ)) - (∑ u ∈ W, ∑ w : V, (cap w u : ℤ)) =
            (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) - (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap w u : ℤ)) := by
          have hs : ∀ f : V → V → ℤ,
              ∑ u ∈ W, ∑ w : V, f u w = (∑ u ∈ W, ∑ w ∈ W, f u w) + (∑ u ∈ W, ∑ w ∈ Wᶜ, f u w) := by
            intro f; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
            exact (Finset.sum_add_sum_compl W (f u)).symm
          rw [hs (fun u w => (cap u w : ℤ)), hs (fun u w => (cap w u : ℤ))]
          have hdiag : (∑ u ∈ W, ∑ w ∈ W, (cap u w : ℤ)) = ∑ u ∈ W, ∑ w ∈ W, (cap w u : ℤ) := Finset.sum_comm
          rw [hdiag]; ring
        have hcomp_D : -(∑ u ∈ W, D_raw u) = ∑ u ∈ Wᶜ, D_raw u := by
          have := Finset.sum_add_sum_compl W D_raw
          rw [hD_raw_tot] at this; omega
        have hcut_Wc : ∑ u ∈ Wᶜ, D_raw u ≤ boundary (Uof Wᶜ) := by
          rw [hD_raw_sum_W Wᶜ]
          have hct := hcuts (Uof Wᶜ) (hUof_reg Wᶜ)
          have hct' : 6 * (∑ a ∈ holes (Uof Wᶜ), z a) ≤ boundary (Uof Wᶜ) + rimTerm (Uof Wᶜ) := by
            convert hct
          omega
        have hbd_symm : boundary (Uof Wᶜ) = ∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ)) := by
          rw [← hcut_eq Wᶜ]
          have hcc : Wᶜᶜ = W := compl_compl W
          rw [hcc, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w _; ring
        rw [hnet_cap]
        have hadd := Finset.sum_add_distrib (s := W) (f := fun u => ∑ w ∈ Wᶜ, (cap u w : ℤ))
          (g := fun u => ∑ w ∈ Wᶜ, (cap w u : ℤ))
        simp_rw [Finset.sum_add_distrib] at hbd_symm
        omega
      omega
    obtain ⟨φ, hφ_le, hφ_net⟩ := integral_transshipment cap B hsumB hcutB
    let sgn : V → V → ℤ := fun u w => (cap u w : ℤ) - 2 * (φ u w : ℤ)
    have hsgn_edge : ∀ u w : V, cap u w = 1 → sgn u w = 1 ∨ sgn u w = -1 := by
      intro u w hc
      have := hφ_le u w
      dsimp only [sgn]; rw [hc]; omega
    have hsgn_net : ∀ u : V, (∑ w : V, sgn u w) - (∑ w : V, sgn w u) = D_raw u := by
      intro u
      have h1 := h2B u
      have h2 := hφ_net u
      dsimp only [sgn]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      omega
    let hy : ℕ → ℕ → ℤ := fun x y =>
      if x = 0 then dy rim 0 y
      else if x = D then dy rim D y
      else if hlt : x < D ∧ y < D then
        if proj (x - 1, y) = proj (x, y) then 0
        else sgn (proj (x - 1, y)) (proj (x, y))
      else 0
    let hx : ℕ → ℕ → ℤ := fun x y =>
      if y = 0 then dx rim x 0
      else if y = D then dx rim x D
      else if hlt : x < D ∧ y < D then
        if proj (x, y - 1) = proj (x, y) then 0
        else -sgn (proj (x, y - 1)) (proj (x, y))
      else 0
    have hcirc_node : ∀ u : V, ∑ v ∈ cellsOf u, cellCirc hx hy v.1 v.2 =
        match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0 := by
      intro u
      rw [sum_cellCirc_green D hD_pos hx hy (cellsOf u) (hcellsOf_sub u)]
      have hrim_u : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ cellsOf u then hx i 0 else 0) + (if (D - 1, i) ∈ cellsOf u then hy D i else 0) -
           (if (i, D - 1) ∈ cellsOf u then hx i D else 0) - (if (0, i) ∈ cellsOf u then hy 0 i else 0))) =
          rimTerm (cellsOf u) := by
        dsimp only [rimTerm]
        apply Finset.sum_congr rfl; intro i _
        have h1 : hx i 0 = dx rim i 0 := by simp [hx]
        have h2 : hx i D = dx rim i D := by simp [hx, Nat.ne_of_gt hD_pos]
        have h3 : hy 0 i = dy rim 0 i := by simp [hy]
        have h4 : hy D i = dy rim D i := by simp [hy, Nat.ne_of_gt hD_pos]
        rw [h1, h2, h3, h4]
      have hbd_u : (∑ v ∈ cells,
          ((if v.1 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1, v.2 + 1) ∉ cellsOf u then -hx v.1 (v.2 + 1)
               else if v ∉ cellsOf u ∧ (v.1, v.2 + 1) ∈ cellsOf u then hx v.1 (v.2 + 1)
               else 0)
            else 0))) = (∑ w : V, sgn u w) - (∑ w : V, sgn w u) := by
        have hsgn_zero : ∀ u1 u2 : V, cap u1 u2 = 0 → sgn u1 u2 = 0 := by
          intro u1 u2 hc0
          have h0 : φ u1 u2 = 0 := by have := hφ_le u1 u2; omega
          simp [sgn, hc0, h0]
        have hsum_dir : ∀ (P : V → V → Prop),
            (∑ u1 : V, ∑ u2 : V, if P u1 u2 then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if P (proj v) (proj (v.1 + 1, v.2)) then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if P (proj v) (proj (v.1, v.2 + 1)) then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          intro P
          have hcell_pair : ∀ u1 u2 : V,
              (if P u1 u2 then sgn u1 u2 else 0) =
              ((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) +
              ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) := by
            intro u1 u2
            by_cases hc : cap u1 u2 = 0
            · have hs0 := hsgn_zero u1 u2 hc
              have hc1 : (E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card = 0 := by dsimp [cap] at hc; omega
              have hc2 : (E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card = 0 := by dsimp [cap] at hc; omega
              simp [hs0, hc1, hc2]
            · have hc1 : cap u1 u2 = 1 := by have := (hcap_le1 u1 u2).1; omega
              rw [← add_mul]
              have : ((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) +
                  ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) = 1 := by
                have : (E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card +
                    (E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card = 1 := hc1
                omega
              rw [this, one_mul]
          have hpart : ∀ (E0 : Finset (ℕ × ℕ)) (f1 f2 : ℕ × ℕ → V),
              (∑ u1 : V, ∑ u2 : V, ((E0.filter (fun v => f1 v = u1 ∧ f2 v = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0)) =
              ∑ v ∈ E0, if P (f1 v) (f2 v) then sgn (f1 v) (f2 v) else 0 := by
            intro E0 f1 f2
            have hs1 : ∀ u1 u2 : V,
                ((E0.filter (fun v => f1 v = u1 ∧ f2 v = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) =
                ∑ v ∈ E0, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0 := by
              intro u1 u2
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            simp_rw [hs1]
            trans (∑ v ∈ E0, ∑ u1 : V, ∑ u2 : V, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0)
            · trans (∑ u1 : V, ∑ v ∈ E0, ∑ u2 : V, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0)
              · apply Finset.sum_congr rfl; intro u1 _; exact Finset.sum_comm
              · exact Finset.sum_comm
            · apply Finset.sum_congr rfl; intro v _
              rw [Finset.sum_eq_single (f1 v)]
              · rw [Finset.sum_eq_single (f2 v)]
                · simp
                · intro u2 _ hne; simp [Ne.symm hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro u1 _ hne; apply Finset.sum_eq_zero; intro u2 _; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          have hrew_pair : (∑ u1 : V, ∑ u2 : V, if P u1 u2 then sgn u1 u2 else 0) =
              ∑ u1 : V, ∑ u2 : V,
                (((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) +
                 ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0)) :=
            Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => hcell_pair u1 u2))
          rw [hrew_pair]
          simp_rw [Finset.sum_add_distrib]
          rw [hpart E_h proj (fun v => proj (v.1 + 1, v.2)),
              hpart E_v proj (fun v => proj (v.1, v.2 + 1))]
        have hout : (∑ w : V, sgn u w) = ∑ u1 : V, ∑ u2 : V, if u1 = u then sgn u1 u2 else 0 := by
          symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro u1 _ hne; apply Finset.sum_eq_zero; intro u2 _; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hin : (∑ w : V, sgn w u) = ∑ u1 : V, ∑ u2 : V, if u2 = u then sgn u1 u2 else 0 := by
          apply Finset.sum_congr rfl; intro u1 _
          symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro u2 _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hd1 : (∑ u1 : V, ∑ u2 : V, if u1 = u then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if proj v = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if proj v = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          convert hsum_dir (fun u1 _ => u1 = u)
        have hd2 : (∑ u1 : V, ∑ u2 : V, if u2 = u then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if proj (v.1 + 1, v.2) = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if proj (v.1, v.2 + 1) = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          convert hsum_dir (fun _ u2 => u2 = u)
        rw [hout, hin, hd1, hd2]
        rw [Finset.sum_add_distrib]
        have hpart_h : (∑ v ∈ cells, if v.1 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0) else 0) =
            (∑ v ∈ E_h, if proj v = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) -
            (∑ v ∈ E_h, if proj (v.1 + 1, v.2) = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_h, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.1 + 1 < D
          · have hv2 : (v.1 + 1, v.2) ∈ cells :=
              Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, (Finset.mem_product.1 hv).2⟩
            have hy_val : hy (v.1 + 1) v.2 =
                if proj v = proj (v.1 + 1, v.2) then 0 else sgn (proj v) (proj (v.1 + 1, v.2)) := by
              dsimp only [hy]
              have hne0 : v.1 + 1 ≠ 0 := by omega
              have hneD : v.1 + 1 ≠ D := by omega
              have hyD : v.2 < D := Finset.mem_range.1 (Finset.mem_product.1 hv).2
              rw [if_neg hne0, if_neg hneD, dif_pos ⟨hlt, hyD⟩]
              simp only [Nat.add_sub_cancel]
            have hm1 : v ∈ cellsOf u ↔ proj v = u :=
              ⟨fun h => hproj_eq v u h, fun h => h ▸ hproj_mem v hv⟩
            have hm2 : (v.1 + 1, v.2) ∈ cellsOf u ↔ proj (v.1 + 1, v.2) = u :=
              ⟨fun h => hproj_eq _ u h, fun h => h ▸ hproj_mem _ hv2⟩
            by_cases h1 : proj v = u <;> by_cases h2 : proj (v.1 + 1, v.2) = u <;>
              by_cases heq : proj v = proj (v.1 + 1, v.2) <;>
              simp [hlt, hy_val, hm1, hm2, h1, h2, heq]
          · simp [hlt]
        have hpart_v : (∑ v ∈ cells, if v.2 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1, v.2 + 1) ∉ cellsOf u then -hx v.1 (v.2 + 1)
               else if v ∉ cellsOf u ∧ (v.1, v.2 + 1) ∈ cellsOf u then hx v.1 (v.2 + 1)
               else 0) else 0) =
            (∑ v ∈ E_v, if proj v = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) -
            (∑ v ∈ E_v, if proj (v.1, v.2 + 1) = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_v, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.2 + 1 < D
          · have hv2 : (v.1, v.2 + 1) ∈ cells :=
              Finset.mem_product.2 ⟨(Finset.mem_product.1 hv).1, Finset.mem_range.2 hlt⟩
            have hx_val : hx v.1 (v.2 + 1) =
                if proj v = proj (v.1, v.2 + 1) then 0 else -sgn (proj v) (proj (v.1, v.2 + 1)) := by
              dsimp only [hx]
              have hne0 : v.2 + 1 ≠ 0 := by omega
              have hneD : v.2 + 1 ≠ D := by omega
              have hxD : v.1 < D := Finset.mem_range.1 (Finset.mem_product.1 hv).1
              rw [if_neg hne0, if_neg hneD, dif_pos ⟨hxD, hlt⟩]
              simp only [Nat.add_sub_cancel]
            have hm1 : v ∈ cellsOf u ↔ proj v = u :=
              ⟨fun h => hproj_eq v u h, fun h => h ▸ hproj_mem v hv⟩
            have hm2 : (v.1, v.2 + 1) ∈ cellsOf u ↔ proj (v.1, v.2 + 1) = u :=
              ⟨fun h => hproj_eq _ u h, fun h => h ▸ hproj_mem _ hv2⟩
            by_cases h1 : proj v = u <;> by_cases h2 : proj (v.1, v.2 + 1) = u <;>
              by_cases heq : proj v = proj (v.1, v.2 + 1) <;>
              simp [hlt, hx_val, hm1, hm2, h1, h2, heq] <;> split_ifs <;> ring
          · simp [hlt]
        rw [hpart_h, hpart_v]; ring
      dsimp only [cells] at hbd_u
      rw [hrim_u, hbd_u, hsgn_net u]
      dsimp only [D_raw]; ring
    have hcirc_solid : ∀ x < D, ∀ y < D, ¬isHoleCell (x, y) → cellCirc hx hy x y = 0 := by
      intro x hxD y hyD hsol
      have hc : (x, y) ∈ solidCells := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 hyD⟩, hsol⟩
      have h := hcirc_node (Sum.inr ⟨(x, y), hc⟩)
      simpa [cellsOf] using h
    have hcirc_hole : ∀ a : F,
        ∑ i ∈ Finset.range l,
          (hx ((loc a).1 + i) (loc a).2 + hy ((loc a).1 + l) ((loc a).2 + i) -
           hx ((loc a).1 + i) ((loc a).2 + l) - hy (loc a).1 ((loc a).2 + i)) = 6 * z a := by
      intro a
      rw [← hbox_sum hx hy a]
      exact hcirc_node (Sum.inl a)
    have hx_pm1 : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y → hx x y = 1 ∨ hx x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hx]
      by_cases hy0 : y = 0
      · rw [if_pos hy0]; dsimp only [dx, step]; split_ifs <;> simp
      · rw [if_neg hy0]
        by_cases hyD' : y = D
        · rw [if_pos hyD']; dsimp only [dx, step]; split_ifs <;> simp
        · rw [if_neg hyD', dif_pos ⟨hxD, by omega⟩]
          have hne : proj (x, y - 1) ≠ proj (x, y) := by
            intro heq
            have hc1 : (x, y - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩
            have hc2 : (x, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩
            have h1 := hproj_mem (x, y - 1) hc1
            have h2 := hproj_mem (x, y) hc2
            rw [heq] at h1
            cases hpv : proj (x, y) with
            | inr c =>
              rw [hpv] at h1 h2
              have e1 := Finset.mem_singleton.1 h1
              have e2 := Finset.mem_singleton.1 h2
              have := congrArg Prod.snd (e1.trans e2.symm); dsimp at this; omega
            | inl a =>
              rw [hpv] at h1 h2
              rw [hbox_mem_iff] at h1 h2
              have hxm : b ≤ x % p := h2.2.1
              have hx1_gt : ¬((x + 1) % p ≤ b) ∨ ¬(x % p ≤ b) := by
                have hltp : x % p < p := Nat.mod_lt x hp_pos
                by_cases hxb : x % p = b
                · left
                  have : (x + 1) % p = b + 1 := by
                    have := Nat.div_add_mod x p
                    have heq' : x + 1 = p * (x / p) + (b + 1) := by omega
                    rw [heq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
                  omega
                · right; omega
              have hym1 : (y - 1) % p ≥ b := h1.2.2.2
              have hym2 : y % p ≥ b := h2.2.2.2
              have hyd1 : (y - 1) / p = a.2.val := h1.2.2.1
              have hyd2 : y / p = a.2.val := h2.2.2.1
              have hy_gt : b < y % p := by
                have d1 := Nat.div_add_mod (y - 1) p
                have d2 := Nat.div_add_mod y p
                rw [hyd1] at d1; rw [hyd2] at d2; omega
              dsimp only [mesh] at hm1 hm2
              omega
          rw [if_neg hne]
          have hmem_Ev : (x, y - 1) ∈ E_v := by
            simp only [E_v, Finset.mem_filter]
            have hsub : y - 1 + 1 = y := by omega
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩, by omega, by rwa [hsub]⟩
          have hcap_pos : 0 < cap (proj (x, y - 1)) (proj (x, y)) := by
            have hsub : y - 1 + 1 = y := by omega
            have hmem : (x, y - 1) ∈ E_v.filter (fun v => proj v = proj (x, y - 1) ∧ proj (v.1, v.2 + 1) = proj (x, y)) :=
              Finset.mem_filter.2 ⟨hmem_Ev, rfl, by simp [hsub]⟩
            have hpos := Finset.card_pos.2 ⟨(x, y - 1), hmem⟩
            dsimp only [cap]; omega
          have hcap1 : cap (proj (x, y - 1)) (proj (x, y)) = 1 := by
            have := (hcap_le1 (proj (x, y - 1)) (proj (x, y))).1; omega
          rcases hsgn_edge _ _ hcap1 with h | h <;> simp [h]
    have hy_pm1 : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) → hy x y = 1 ∨ hy x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hy]
      by_cases hx0 : x = 0
      · rw [if_pos hx0]; dsimp only [dy, step]; split_ifs <;> simp
      · rw [if_neg hx0]
        by_cases hxD' : x = D
        · rw [if_pos hxD']; dsimp only [dy, step]; split_ifs <;> simp
        · rw [if_neg hxD', dif_pos ⟨by omega, hyD⟩]
          have hne : proj (x - 1, y) ≠ proj (x, y) := by
            intro heq
            have hc1 : (x - 1, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩
            have hc2 : (x, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩
            have h1 := hproj_mem (x - 1, y) hc1
            have h2 := hproj_mem (x, y) hc2
            rw [heq] at h1
            cases hpv : proj (x, y) with
            | inr c =>
              rw [hpv] at h1 h2
              have e1 := Finset.mem_singleton.1 h1
              have e2 := Finset.mem_singleton.1 h2
              have := congrArg Prod.fst (e1.trans e2.symm); dsimp at this; omega
            | inl a =>
              rw [hpv] at h1 h2
              rw [hbox_mem_iff] at h1 h2
              have hym : b ≤ y % p := h2.2.2.2
              have hy1_gt : ¬((y + 1) % p ≤ b) ∨ ¬(y % p ≤ b) := by
                have hltp : y % p < p := Nat.mod_lt y hp_pos
                by_cases hyb : y % p = b
                · left
                  have : (y + 1) % p = b + 1 := by
                    have := Nat.div_add_mod y p
                    have heq' : y + 1 = p * (y / p) + (b + 1) := by omega
                    rw [heq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
                  omega
                · right; omega
              have hxm1 : (x - 1) % p ≥ b := h1.2.1
              have hxm2 : x % p ≥ b := h2.2.1
              have hxd1 : (x - 1) / p = a.1.val := h1.1
              have hxd2 : x / p = a.1.val := h2.1
              have hx_gt : b < x % p := by
                have d1 := Nat.div_add_mod (x - 1) p
                have d2 := Nat.div_add_mod x p
                rw [hxd1] at d1; rw [hxd2] at d2; omega
              dsimp only [mesh] at hm1 hm2
              omega
          rw [if_neg hne]
          have hmem_Eh : (x - 1, y) ∈ E_h := by
            simp only [E_h, Finset.mem_filter]
            have hsub : x - 1 + 1 = x := by omega
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩, by omega, by rwa [hsub]⟩
          have hcap_pos : 0 < cap (proj (x - 1, y)) (proj (x, y)) := by
            have hsub : x - 1 + 1 = x := by omega
            have hmem : (x - 1, y) ∈ E_h.filter (fun v => proj v = proj (x - 1, y) ∧ proj (v.1 + 1, v.2) = proj (x, y)) :=
              Finset.mem_filter.2 ⟨hmem_Eh, rfl, by simp [hsub]⟩
            have hpos := Finset.card_pos.2 ⟨(x - 1, y), hmem⟩
            dsimp only [cap]; omega
          have hcap1 : cap (proj (x - 1, y)) (proj (x, y)) = 1 := by
            have := (hcap_le1 (proj (x - 1, y)) (proj (x, y))).1; omega
          exact hsgn_edge _ _ hcap1
    let Hvert : ℕ → ℕ → ℤ := fun x y =>
      ((rim 0 0).val : ℤ) + (∑ i ∈ Finset.range x, hx i 0) + (∑ j ∈ Finset.range y, hy x j)
    let H : ℕ → ℕ → ℤ := fun x y =>
      if x % p ≤ b then Hvert x y
      else
        let x0 := (x / p) * p + b
        Hvert x0 y + ∑ i ∈ Finset.range (x - x0), hx (x0 + i) y
    have hHvert_col : ∀ x y, x < D → y ≤ D → x % p < b →
        Hvert (x + 1) y - Hvert x y = hx x y := by
      intro x y hxD hyD hxm
      have hrect := sum_cellCirc_rect hx hy x 0 1 y
      simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add] at hrect
      have hzero : (∑ j ∈ Finset.range y, cellCirc hx hy x j) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hj
        exact hcirc_solid x hxD j (by omega) (fun h => by dsimp only [isHoleCell] at h; omega)
      rw [hzero] at hrect
      dsimp only [Hvert]
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_sub_distrib] at hrect
      omega
    have hH_dx : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y →
        (H (x + 1) y - H x y) % 3 = (hx x y) % 3 := by
      intro x hxD y hyD hm1 hm2
      by_cases hx_lt : x % p < b
      · have hx1_le : (x + 1) % p ≤ b := by
          have d := Nat.div_add_mod x p
          have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hx_le : x % p ≤ b := by omega
        dsimp only [H]; rw [if_pos hx1_le, if_pos hx_le, hHvert_col x y hxD hyD hx_lt]
      · have hxm_ge : b ≤ x % p := by omega
        have hxd_lt : x / p < s := by
          by_contra hge
          have hle : s * p ≤ (x / p) * p := Nat.mul_le_mul_right p (by omega)
          have hd := Nat.div_add_mod x p
          rw [Nat.mul_comm p] at hd
          dsimp only [D] at hxD; omega
        have hx1_gt : ¬((x + 1) % p ≤ b) ∨ (x + 1) % p = 0 := by
          have hltp : x % p < p := Nat.mod_lt x hp_pos
          by_cases hlast : x % p + 1 = p
          · right
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p + 1) := by nlinarith only [d, hlast]
            rw [heq, Nat.mul_mod_right]
          · left
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hxb : x % p = b
        · have hx1_not : ¬((x + 1) % p ≤ b) := by
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (b + 1) := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hx1_div : (x + 1) / p = x / p := by
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (b + 1) := by omega
            rw [heq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : b + 1 < p), add_zero]
          have hx0 : (x / p) * p + b = x := by
            have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; omega
          dsimp only [H]
          rw [if_neg hx1_not, if_pos (by omega), hx1_div, hx0]
          have h1 : x + 1 - x = 1 := by omega
          rw [h1, Finset.sum_range_one, Nat.add_zero]
          ring_nf
        · have hx_not : ¬(x % p ≤ b) := by omega
          rcases hx1_gt with hx1_not | hx1_zero
          · have hx1_div : (x + 1) / p = x / p := by
              have hltp : x % p < p := Nat.mod_lt x hp_pos
              have hne : x % p + 1 < p := by
                by_contra hge
                have hlast : x % p + 1 = p := by omega
                have d := Nat.div_add_mod x p
                have heq : x + 1 = p * (x / p + 1) := by nlinarith only [d, hlast]
                rw [heq, Nat.mul_mod_right] at hx1_not
                exact hx1_not (Nat.zero_le b)
              have d := Nat.div_add_mod x p
              have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
              rw [heq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hne, add_zero]
            have hx_ge : (x / p) * p + b ≤ x := by
              have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; omega
            dsimp only [H]
            rw [if_neg hx1_not, if_neg hx_not, hx1_div]
            have hsub : x + 1 - ((x / p) * p + b) = (x - ((x / p) * p + b)) + 1 := by omega
            rw [hsub, Finset.sum_range_succ]
            have hadd : (x / p) * p + b + (x - ((x / p) * p + b)) = x := by omega
            rw [hadd]
            ring_nf
          · have hx_last : x % p = p - 1 := by
              have hltp : x % p < p := Nat.mod_lt x hp_pos
              by_contra hne
              have hlt' : x % p + 1 < p := by omega
              have d := Nat.div_add_mod x p
              have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt'] at hx1_zero
              omega
            have hym_le : y % p ≤ b := by
              dsimp only [mesh] at hm1
              rcases hm1 with h | h
              · exact (hx_not h).elim
              · exact h
            let a1 : Fin s := ⟨x / p, hxd_lt⟩
            let x0 := a1.val * p + b
            have hx_eq : x + 1 = x0 + l := by
              have d := Nat.div_add_mod x p
              rw [Nat.mul_comm p] at d
              dsimp only [x0, a1]; omega
            have hsub_l : x - x0 = l - 1 := by omega
            have hrect := sum_cellCirc_rect hx hy x0 0 l y
            simp only [Nat.zero_add] at hrect
            have hsum_rect_mod : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) =
                6 * ∑ a2 ∈ Finset.univ.filter (fun a2 : Fin s => (a2.val + 1) * p ≤ y), z (a1, a2) := by
              let Rset : Finset (ℕ × ℕ) := (Finset.range l ×ˢ Finset.range y).image (fun q => (x0 + q.1, q.2))
              have hR_sum : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) =
                  ∑ v ∈ Rset, cellCirc hx hy v.1 v.2 := by
                have hinj : Set.InjOn (fun q : ℕ × ℕ => (x0 + q.1, q.2))
                    (((Finset.range l) ×ˢ (Finset.range y) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
                  rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
                rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
              rw [hR_sum]
              have hR_reg : region Rset := by
                refine ⟨fun v hv => ?_, fun a qx hqx qy hqy => ?_⟩
                · simp only [Rset, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
                  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hv
                  exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
                · simp only [Rset, Finset.mem_image, Finset.mem_product, Finset.mem_range]
                  constructor
                  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                    have he1 : x0 + i = (loc a).1 + qx := (Prod.mk.inj he).1
                    have he2 : j = (loc a).2 + qy := (Prod.mk.inj he).2
                    have ha1 : a.1 = a1 := by
                      have hmem := (hbox_mem_iff a ((loc a).1 + qx, (loc a).2 + qy)).1
                        (Finset.mem_image.2 ⟨(qx, qy), Finset.mem_product.2 ⟨Finset.mem_range.2 hqx, Finset.mem_range.2 hqy⟩, rfl⟩)
                      have hmem2 := (hbox_mem_iff (a1, a.2) (x0 + i, (loc a).2 + qy)).1
                        (Finset.mem_image.2 ⟨(i, qy), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hqy⟩, rfl⟩)
                      rw [he1] at hmem2
                      exact Fin.ext (hmem.1.symm.trans hmem2.1)
                    refine ⟨(0, (loc a).2), ⟨by omega, by omega⟩, Prod.ext ?_ rfl⟩
                    dsimp only [loc, x0]; rw [ha1]; omega
                  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                    have he1 : x0 + i = (loc a).1 := (Prod.mk.inj he).1
                    have he2 : j = (loc a).2 := (Prod.mk.inj he).2
                    have ha1 : a.1 = a1 := by
                      have h1 : (loc a).1 / p = a.1.val := ((hbox_mem_iff a (loc a)).1 (hloc_mem a)).1
                      have h2 : (x0 + i) / p = a1.val := by
                        have : (x0 + i) = p * a1.val + (b + i) := by dsimp [x0]; ring
                        rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
                      exact Fin.ext (h1.symm.trans (by rw [← he1, h2]))
                    have hy_ok : (loc a).2 + qy < y := by
                      have hlt1 : a.2.val * p + b < y := by dsimp [loc] at he2; omega
                      have yd := Nat.div_add_mod y p
                      rw [Nat.mul_comm p] at yd
                      have hdiv_gt : a.2.val < y / p := by
                        by_contra hle
                        have : (y / p) * p ≤ a.2.val * p := Nat.mul_le_mul_right p (by omega)
                        nlinarith only [this, yd, hym_le, hlt1]
                      have hmul : (a.2.val + 1) * p ≤ (y / p) * p := Nat.mul_le_mul_right p hdiv_gt
                      have hmul' : (a.2.val + 1) * p = a.2.val * p + p := by ring
                      dsimp only [loc]; omega
                    refine ⟨(qx, (loc a).2 + qy), ⟨hqx, hy_ok⟩, Prod.ext ?_ rfl⟩
                    dsimp only [loc, x0]; rw [ha1]
              have hR_hol : holes Rset = (Finset.univ.filter (fun a2 : Fin s => (a2.val + 1) * p ≤ y)).image (fun a2 => (a1, a2)) := by
                ext ⟨b1, b2⟩
                simp only [holes, Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_product, Finset.mem_range]
                constructor
                · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                  have he1 : x0 + i = (loc (b1, b2)).1 := (Prod.mk.inj he).1
                  have he2 : j = (loc (b1, b2)).2 := (Prod.mk.inj he).2
                  have hb1 : b1 = a1 := by
                    have h1 : (loc (b1, b2)).1 / p = b1.val := ((hbox_mem_iff (b1, b2) (loc (b1, b2))).1 (hloc_mem (b1, b2))).1
                    have h2 : (x0 + i) / p = a1.val := by
                      have : (x0 + i) = p * a1.val + (b + i) := by dsimp [x0]; ring
                      rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
                    exact Fin.ext (h1.symm.trans (by rw [← he1, h2]))
                  refine ⟨b2, ?_, Prod.ext hb1.symm rfl⟩
                  have hlt1 : b2.val * p + b < y := by dsimp [loc] at he2; omega
                  have yd := Nat.div_add_mod y p
                  rw [Nat.mul_comm p] at yd
                  have hdiv_gt : b2.val < y / p := by
                    by_contra hle
                    have : (y / p) * p ≤ b2.val * p := Nat.mul_le_mul_right p (by omega)
                    nlinarith only [this, yd, hym_le, hlt1]
                  have hmul : (b2.val + 1) * p ≤ (y / p) * p := Nat.mul_le_mul_right p hdiv_gt
                  omega
                · rintro ⟨a2, hle, he⟩
                  have hb1 : a1 = b1 := (Prod.mk.inj he).1
                  have hb2 : a2 = b2 := (Prod.mk.inj he).2
                  subst hb1; subst hb2
                  refine ⟨(0, a2.val * p + b), ⟨by omega, ?_⟩, Prod.ext (by simp [loc, x0]) (by simp [loc])⟩
                  nlinarith only [hle, hl, hp_eq]
              rw [hregion_part Rset hR_reg (fun v => cellCirc hx hy v.1 v.2)
                (fun v hv hsol => hcirc_solid v.1 (Finset.mem_range.1 (Finset.mem_product.1 hv).1)
                  v.2 (Finset.mem_range.1 (Finset.mem_product.1 hv).2) hsol)]
              rw [hR_hol, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2), Finset.mul_sum]
              apply Finset.sum_congr rfl; intro a2 _
              rw [hbox_sum hx hy (a1, a2), hcirc_hole (a1, a2)]
            have hdiff_H : H (x + 1) y - H x y = hx x y +
                (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) := by
              dsimp only [H]
              rw [if_pos (by rw [hx1_zero]; exact Nat.zero_le b), if_neg hx_not]
              change Hvert (x + 1) y - (Hvert x0 y + ∑ i ∈ Finset.range (x - x0), hx (x0 + i) y) = _
              rw [hrect, hsub_l, hx_eq]
              dsimp only [Hvert]
              have hsum_split : (∑ i ∈ Finset.range (x0 + l), hx i 0) =
                  (∑ i ∈ Finset.range x0, hx i 0) + (∑ i ∈ Finset.range l, hx (x0 + i) 0) :=
                Finset.sum_range_add (fun i => hx i 0) x0 l
              have hsum_l : (∑ i ∈ Finset.range l, hx (x0 + i) y) =
                  (∑ i ∈ Finset.range (l - 1), hx (x0 + i) y) + hx x y := by
                have hl1 : l = (l - 1) + 1 := by omega
                conv_lhs => rw [hl1, Finset.sum_range_succ]
                have hx_last' : x0 + (l - 1) = x := by omega
                rw [hx_last']
              rw [hsum_split]
              simp only [Finset.sum_sub_distrib]
              rw [hsum_l]
              ring
            rw [hdiff_H, hsum_rect_mod]
            omega
    have hH_dy : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) →
        H x (y + 1) - H x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      by_cases hxm : x % p ≤ b
      · dsimp only [H]; rw [if_pos hxm, if_pos hxm]
        dsimp only [Hvert]; rw [Finset.sum_range_succ]; ring
      · have hym1 : y % p ≤ b := by
          dsimp only [mesh] at hm1; rcases hm1 with h | h; exact (hxm h).elim; exact h
        have hym2 : (y + 1) % p ≤ b := by
          dsimp only [mesh] at hm2; rcases hm2 with h | h; exact (hxm h).elim; exact h
        have hym_lt : y % p < b := by
          by_contra hge
          have hyb : y % p = b := by omega
          have d := Nat.div_add_mod y p
          have heq : y + 1 = p * (y / p) + (b + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)] at hym2
          omega
        let x0 := (x / p) * p + b
        have hx_gt : x0 < x := by have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; dsimp only [x0]; omega
        have hrect := sum_cellCirc_rect hx hy x0 y (x - x0) 1
        simp only [Finset.sum_range_one, Nat.add_zero] at hrect
        have hzero : (∑ i ∈ Finset.range (x - x0), cellCirc hx hy (x0 + i) y) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [Finset.mem_range] at hi
          exact hcirc_solid (x0 + i) (by omega) y hyD (fun h => by dsimp only [isHoleCell] at h; omega)
        rw [hzero] at hrect
        have hx0_add : x0 + (x - x0) = x := by omega
        rw [hx0_add] at hrect
        dsimp only [H]
        rw [if_neg hxm, if_neg hxm]
        dsimp only [Hvert]
        rw [Finset.sum_range_succ]
        simp only [Finset.sum_sub_distrib] at hrect
        dsimp only [x0] at hrect
        omega
    let f : C := fun x y => ⟨((H x y % 3).toNat), by
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      have : H x y % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    have hf_val : ∀ x y, ((f x y).val : ℤ) = H x y % 3 := fun x y => by
      dsimp only [f]
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      omega
    have hf_dx : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y →
        f x y ≠ f (x + 1) y ∧ dx f x y = hx x y := by
      intro x hxD y hyD hm1 hm2
      have hpm := hx_pm1 x hxD y hyD hm1 hm2
      have hd := hH_dx x hxD y hyD hm1 hm2
      have hmod : (((f x y).val : ℤ) + hx x y) % 3 = ((f (x + 1) y).val : ℤ) := by
        rw [hf_val, hf_val]
        have h1 : (H x y % 3 + hx x y) % 3 = (H x y + hx x y) % 3 := by omega
        have h2 : (H x y + hx x y) % 3 = H (x + 1) y % 3 := by omega
        omega
      dsimp only [dx]; rw [hstep_eq]
      exact step3_of_mod hpm hmod
    have hf_dy : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) →
        f x y ≠ f x (y + 1) ∧ dy f x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      have hpm := hy_pm1 x hxD y hyD hm1 hm2
      have hd := hH_dy x hxD y hyD hm1 hm2
      have hmod : (((f x y).val : ℤ) + hy x y) % 3 = ((f x (y + 1)).val : ℤ) := by
        rw [hf_val, hf_val]; omega
      dsimp only [dy]; rw [hstep_eq]
      exact step3_of_mod hpm hmod
    have hD_mod : D % p = b := by
      dsimp only [D]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h0_mod : 0 % p = 0 := Nat.zero_mod p
    have hmesh_rim : ∀ i ≤ D, mesh i 0 ∧ mesh i D ∧ mesh 0 i ∧ mesh D i := fun i _ =>
      ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    have hf00 : f 0 0 = rim 0 0 := by
      ext
      have h0 : H 0 0 = ((rim 0 0).val : ℤ) := by
        dsimp only [H]; rw [if_pos (by omega)]; simp [Hvert]
      have h1 := hf_val 0 0
      rw [h0] at h1
      have hlt := (rim 0 0).isLt
      omega
    have hbot : ∀ i ≤ D, f i 0 = rim i 0 := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dx k (by omega) 0 (Nat.zero_le D) (hmesh_rim k (by omega)).1 (hmesh_rim (k + 1) hi).1
        have hxe : hx k 0 = dx rim k 0 := by simp [hx]
        rw [hxe] at hstep
        have hne_f : rim k 0 ≠ f (k + 1) 0 := by rw [← hk]; exact hstep.1
        have hne_r : rim k 0 ≠ rim (k + 1) 0 := (hrim k (by omega)).1
        have hseq : step3 (rim k 0) (f (k + 1) 0) = step3 (rim k 0) (rim (k + 1) 0) := by
          dsimp only [dx] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have hleft : ∀ i ≤ D, f 0 i = rim 0 i := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dy 0 (Nat.zero_le D) k (by omega) (hmesh_rim k (by omega)).2.2.1 (hmesh_rim (k + 1) hi).2.2.1
        have hye : hy 0 k = dy rim 0 k := by simp [hy]
        rw [hye] at hstep
        have hne_f : rim 0 k ≠ f 0 (k + 1) := by rw [← hk]; exact hstep.1
        have hne_r : rim 0 k ≠ rim 0 (k + 1) := (hrim k (by omega)).2.2.1
        have hseq : step3 (rim 0 k) (f 0 (k + 1)) = step3 (rim 0 k) (rim 0 (k + 1)) := by
          dsimp only [dy] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have htop : ∀ i ≤ D, f i D = rim i D := by
      intro i hi
      induction i with
      | zero => exact hleft D (le_refl D)
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dx k (by omega) D (le_refl D) (hmesh_rim k (by omega)).2.1 (hmesh_rim (k + 1) hi).2.1
        have hxe : hx k D = dx rim k D := by simp [hx, Nat.ne_of_gt hD_pos]
        rw [hxe] at hstep
        have hne_f : rim k D ≠ f (k + 1) D := by rw [← hk]; exact hstep.1
        have hne_r : rim k D ≠ rim (k + 1) D := (hrim k (by omega)).2.1
        have hseq : step3 (rim k D) (f (k + 1) D) = step3 (rim k D) (rim (k + 1) D) := by
          dsimp only [dx] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have hright : ∀ i ≤ D, f D i = rim D i := by
      intro i hi
      induction i with
      | zero => exact hbot D (le_refl D)
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dy D (le_refl D) k (by omega) (hmesh_rim k (by omega)).2.2.2 (hmesh_rim (k + 1) hi).2.2.2
        have hye : hy D k = dy rim D k := by simp [hy, Nat.ne_of_gt hD_pos]
        rw [hye] at hstep
        have hne_f : rim D k ≠ f D (k + 1) := by rw [← hk]; exact hstep.1
        have hne_r : rim D k ≠ rim D (k + 1) := (hrim k (by omega)).2.2.2
        have hseq : step3 (rim D k) (f D (k + 1)) = step3 (rim D k) (rim D (k + 1)) := by
          dsimp only [dy] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    refine ⟨f, fun x hxD y hyD hm => ⟨fun hlt hm2 => (hf_dx x hlt y hyD hm hm2).1,
      fun hlt hm2 => (hf_dy x hxD y hlt hm hm2).1⟩,
      fun i hi => ⟨hbot i hi, htop i hi, hleft i hi, hright i hi⟩, ?_⟩
    intro a
    rw [← hcirc_hole a]
    dsimp only [around]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    have hloc1_mod : (loc a).1 % p = b := by
      dsimp only [loc]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
    have hloc2_mod : (loc a).2 % p = b := by
      dsimp only [loc]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
    have hloc1_l_mod : ((loc a).1 + l) % p = 0 := by
      have : (loc a).1 + l = (a.1.val + 1) * p := by dsimp [loc, p]; ring
      rw [this, Nat.mul_mod_left]
    have hloc2_l_mod : ((loc a).2 + l) % p = 0 := by
      have : (loc a).2 + l = (a.2.val + 1) * p := by dsimp [loc, p]; ring
      rw [this, Nat.mul_mod_left]
    have hbd_x : (loc a).1 + i < D := by dsimp [loc, D, p] at h1 ⊢; nlinarith only [h1, hi, hb]
    have hbd_y : (loc a).2 + i < D := by dsimp [loc, D, p] at h2 ⊢; nlinarith only [h2, hi, hb]
    have hbd_xl : (loc a).1 + l ≤ D := by dsimp [loc, D, p] at h1 ⊢; nlinarith only [h1, hb]
    have hbd_yl : (loc a).2 + l ≤ D := by dsimp [loc, D, p] at h2 ⊢; nlinarith only [h2, hb]
    have e1 := (hf_dx ((loc a).1 + i) hbd_x (loc a).2 (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))).2
    have e2 := (hf_dy ((loc a).1 + l) hbd_xl ((loc a).2 + i) hbd_y
      (Or.inl (by omega)) (Or.inl (by omega))).2
    have e3 := (hf_dx ((loc a).1 + i) hbd_x ((loc a).2 + l) hbd_yl
      (Or.inr (by omega)) (Or.inr (by omega))).2
    have e4 := (hf_dy (loc a).1 (by omega) ((loc a).2 + i) hbd_y
      (Or.inl (by omega)) (Or.inl (by omega))).2
    rw [e1, e2, e3, e4]

end S2130

namespace S2184

def extBit (σ : ℤ) : Bool := decide (σ = -1)

lemma rim_add_const (b : Bool) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (if b = true then σ else 0) + (if σ = -1 then (1 : ℤ) else 0) =
      if b = extBit σ then 0 else 1 := by
  rcases hσ with rfl | rfl <;> cases b <;> simp [extBit]

lemma bool_diff_triangle (a b c : Bool) :
    (if a = c then (0 : ℤ) else 1) ≤
      (if a = b then (0 : ℤ) else 1) + (if b = c then (0 : ℤ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

lemma trans_le_sum_Ico (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (if f a = f b then (0 : ℤ) else 1) ≤
      ∑ i ∈ Finset.Ico a b, if f i = f (i + 1) then (0 : ℤ) else 1 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hle ih =>
    rw [Finset.sum_Ico_succ_top hle]
    exact (bool_diff_triangle (f a) (f m) (f (m + 1))).trans (Int.add_le_add_right ih _)

def lineCost (M : ℕ) (eL eR : Bool) (f : ℕ → Bool) : ℤ :=
  (if eL = f 0 then (0 : ℤ) else 1) +
  (∑ i ∈ Finset.range (M - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
  (if f (M - 1) = eR then (0 : ℤ) else 1)

lemma sum_Ico_partition (g : ℕ → ℤ) (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k) :
    (∑ i ∈ Finset.Ico 0 d, g i) +
    (∑ q ∈ Finset.range (N - 1), ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) +
    (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), g i) =
      ∑ i ∈ Finset.range (k * N - 1), g i := by
  have hmid : ∀ m : ℕ,
      (∑ i ∈ Finset.Ico 0 d, g i) +
      (∑ q ∈ Finset.range m, ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) =
        ∑ i ∈ Finset.Ico 0 (k * m + d), g i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      exact Finset.sum_Ico_consecutive g (Nat.zero_le _) (by nlinarith)
  rw [hmid (N - 1)]
  have hle : k * (N - 1) + d ≤ k * N - 1 := by
    have h1 : k * N = k * (N - 1) + k := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
    omega
  rw [Finset.sum_Ico_consecutive g (Nat.zero_le _) hle, Nat.Ico_zero_eq_range]

lemma lineCost_subsample (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k)
    (eL eR : Bool) (f : ℕ → Bool) :
    lineCost N eL eR (fun q => f (k * q + d)) ≤ lineCost (k * N) eL eR f := by
  unfold lineCost
  have hL : (if eL = f (k * 0 + d) then (0 : ℤ) else 1) ≤
      (if eL = f 0 then (0 : ℤ) else 1) +
        ∑ i ∈ Finset.Ico 0 d, if f i = f (i + 1) then (0 : ℤ) else 1 := by
    have ht := bool_diff_triangle eL (f 0) (f d)
    have hs := trans_le_sum_Ico f (Nat.zero_le d)
    simpa using ht.trans (Int.add_le_add_left hs _)
  have hM : (∑ q ∈ Finset.range (N - 1),
        if f (k * q + d) = f (k * (q + 1) + d) then (0 : ℤ) else 1) ≤
      ∑ q ∈ Finset.range (N - 1),
        ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), if f i = f (i + 1) then (0 : ℤ) else 1 := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact trans_le_sum_Ico f (by nlinarith)
  have hR : (if f (k * (N - 1) + d) = eR then (0 : ℤ) else 1) ≤
      (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
        (if f (k * N - 1) = eR then (0 : ℤ) else 1) := by
    have hle : k * (N - 1) + d ≤ k * N - 1 := by
      have h1 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    have ht := bool_diff_triangle (f (k * (N - 1) + d)) (f (k * N - 1)) eR
    have hs := trans_le_sum_Ico f hle
    exact ht.trans (Int.add_le_add_right hs _)
  have hpart := sum_Ico_partition (fun i => if f i = f (i + 1) then (0 : ℤ) else 1) N k d hN hk hd
  linarith

lemma sum_range_mul (k N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), f i = ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range k, f (k * q + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma sum_range_mul_div (k N : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), g (i / k) = (k : ℤ) * ∑ q ∈ Finset.range N, g q := by
  rw [sum_range_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hterm : ∀ r ∈ Finset.range k, g ((k * q + r) / k) = g q := by
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hrk, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_range_if_succ_lt (M : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range M, (if x + 1 < M then f x else 0) = ∑ x ∈ Finset.range (M - 1), f x := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : x + 1 < M + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hx) 1
    simp [hlt]

def crossedStd (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if decide (v ∈ U) = decide (w ∈ U) then 0 else 1

lemma crossedStd_eq (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) :
    (if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1) = crossedStd U v w := by
  unfold crossedStd
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [hv, hw]

def chargeStd (N k : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  let D := k * N
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  (∑ v ∈ cells,
    ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
  ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
     (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
     (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
     (if (0, i) ∈ U then sign 3 (i / k) else 0))

lemma chargeStd_add_const (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < N → sign dir i = 1 ∨ sign dir i = -1) (U : Finset (ℕ × ℕ)) :
    let D := k * N
    let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
    chargeStd N k sign U + (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) +
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) := by
  intro D C0
  have hC0 : (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, if sign 3 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ y ∈ Finset.range D, if sign 1 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 0 (x / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 2 (x / k) = -1 then (1 : ℤ) else 0) := by
    have h4 : C0 =
        (∑ q ∈ Finset.range N, if sign 3 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 1 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 0 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 2 q = -1 then (1 : ℤ) else 0) := by
      simp only [C0, Fin.sum_univ_four]
      ring
    dsimp only [D]
    rw [h4, mul_add, mul_add, mul_add]
    simp_rw [← sum_range_mul_div k N hk]
  have hcells :
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) =
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
  have hrim :
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (∑ x ∈ Finset.range D, if (x, 0) ∈ U then sign 0 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (D - 1, y) ∈ U then sign 1 (y / k) else 0) +
      (∑ x ∈ Finset.range D, if (x, D - 1) ∈ U then sign 2 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (0, y) ∈ U then sign 3 (y / k) else 0) := by
    simp only [Finset.sum_add_distrib]
  have hdivlt : ∀ i ∈ Finset.range D, i / k < N := by
    intro i hi
    exact Nat.div_lt_of_lt_mul (by simpa [D] using Finset.mem_range.mp hi)
  have hpair : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if decide (P i) = extBit (sign dir (i / k)) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := rim_add_const (decide (P i)) (sign dir (i / k)) (hsign dir (i / k) (hdivlt i hi))
    simpa [decide_eq_true_eq] using h
  have hpair_symm : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if extBit (sign dir (i / k)) = decide (P i) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [hpair dir P]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : decide (P i) = extBit (sign dir (i / k))
    · simp [h]
    · have h' : extBit (sign dir (i / k)) ≠ decide (P i) := Ne.symm h
      simp [h, h']
  have h0 := hpair_symm 0 (fun x => (x, 0) ∈ U)
  have h1 := hpair 1 (fun y => (D - 1, y) ∈ U)
  have h2 := hpair 2 (fun x => (x, D - 1) ∈ U)
  have h3 := hpair_symm 3 (fun y => (0, y) ∈ U)
  have hrhs1 :
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) =
      (∑ y ∈ Finset.range D, if extBit (sign 3 (y / k)) = decide ((0, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, if decide ((D - 1, y) ∈ U) = extBit (sign 1 (y / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hrhs2 :
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) =
      (∑ x ∈ Finset.range D, if extBit (sign 0 (x / k)) = decide ((x, 0) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, if decide ((x, D - 1) ∈ U) = extBit (sign 2 (x / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hch : chargeStd N k sign U =
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) := rfl
  linarith

lemma chargeStd_lift (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (U0 : Finset (ℕ × ℕ)) (hU0 : U0 ⊆ (Finset.range N) ×ˢ (Finset.range N)) :
    let U := ((Finset.range (k * N)) ×ˢ (Finset.range (k * N))).filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
    chargeStd N k sign U = (k : ℤ) * chargeStd N 1 sign U0 := by
  intro U
  have hmemU : ∀ x y, x < k * N → y < k * N → ((x, y) ∈ U ↔ (x / k, y / k) ∈ U0) := by
    intro x y hx hy
    simp [U, hx, hy]
  have hD1 : (k * N - 1) / k = N - 1 := by
    have h1 : k * N - 1 = k * (N - 1) + (k - 1) := by
      have h2 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  have hhoriz :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.1 + 1 < k * N then crossedStd U v (v.1 + 1, v.2) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.1 + 1 < N then crossedStd U0 v (v.1 + 1, v.2) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    rw [sum_range_mul k N]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqN : q < N := Finset.mem_range.mp hq
    rw [Finset.mul_sum]
    have hinner : ∀ dx ∈ Finset.range k,
        (∑ y ∈ Finset.range (k * N),
          if k * q + dx + 1 < k * N then crossedStd U (k * q + dx, y) (k * q + dx + 1, y) else 0) =
        if dx = k - 1 then
          (k : ℤ) * ∑ r ∈ Finset.range N, if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0
        else 0 := by
      intro dx hdx
      have hdxk : dx < k := Finset.mem_range.mp hdx
      by_cases hlast : dx = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r < N := Finset.mem_range.mp hr
        have hstep : ∀ dy ∈ Finset.range k,
            (if k * q + dx + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx + 1, k * r + dy) else 0) =
            (if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0) := by
          intro dy hdy
          have hdyk : dy < k := Finset.mem_range.mp hdy
          have hadd : k * q + dx + 1 = k * (q + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * q + dx + 1 < k * N ↔ q + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hq1 : q + 1 < N
          · have hlt1 : k * q + dx + 1 < k * N := hlt_iff.mpr hq1
            rw [if_pos hlt1, if_pos hq1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx + 1, k * r + dy) ∈ U ↔ (q + 1, r) ∈ U0 := by
              rw [hmemU _ _ hlt1 (by nlinarith), hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q + 1, r) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hq1), if_neg hq1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyD : y < k * N := Finset.mem_range.mp hy
        have hlt1 : k * q + dx + 1 < k * N := by
          have h1 : k * (q + 1) ≤ k * N := Nat.mul_le_mul_left k hqN
          have h2 : k * (q + 1) = k * q + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (k * q + dx, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          rw [hmemU _ _ (by nlinarith) hyD, Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
        have hm2 : (k * q + dx + 1, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          have hdx1 : dx + 1 < k := by omega
          rw [hmemU _ _ hlt1 hyD, show k * q + dx + 1 = k * q + (dx + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdx1, add_zero]
        by_cases h1 : (q, y / k) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hvert :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.2 + 1 < k * N then crossedStd U v (v.1, v.2 + 1) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.2 + 1 < N then crossedStd U0 v (v.1, v.2 + 1) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm,
        show (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) =
          (∑ y ∈ Finset.range N, ∑ x ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) from Finset.sum_comm,
        Finset.mul_sum, sum_range_mul k N]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r < N := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    have hinner : ∀ dy ∈ Finset.range k,
        (∑ x ∈ Finset.range (k * N),
          if k * r + dy + 1 < k * N then crossedStd U (x, k * r + dy) (x, k * r + dy + 1) else 0) =
        if dy = k - 1 then
          (k : ℤ) * ∑ q ∈ Finset.range N, if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0
        else 0 := by
      intro dy hdy
      have hdyk : dy < k := Finset.mem_range.mp hdy
      by_cases hlast : dy = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqN : q < N := Finset.mem_range.mp hq
        have hstep : ∀ dx ∈ Finset.range k,
            (if k * r + dy + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx, k * r + dy + 1) else 0) =
            (if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0) := by
          intro dx hdx
          have hdxk : dx < k := Finset.mem_range.mp hdx
          have hadd : k * r + dy + 1 = k * (r + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * r + dy + 1 < k * N ↔ r + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hr1 : r + 1 < N
          · have hlt1 : k * r + dy + 1 < k * N := hlt_iff.mpr hr1
            rw [if_pos hlt1, if_pos hr1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx, k * r + dy + 1) ∈ U ↔ (q, r + 1) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) hlt1, hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q, r + 1) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hr1), if_neg hr1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxD : x < k * N := Finset.mem_range.mp hx
        have hlt1 : k * r + dy + 1 < k * N := by
          have h1 : k * (r + 1) ≤ k * N := Nat.mul_le_mul_left k hrN
          have h2 : k * (r + 1) = k * r + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (x, k * r + dy) ∈ U ↔ (x / k, r) ∈ U0 := by
          rw [hmemU _ _ hxD (by nlinarith), Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
        have hm2 : (x, k * r + dy + 1) ∈ U ↔ (x / k, r) ∈ U0 := by
          have hdy1 : dy + 1 < k := by omega
          rw [hmemU _ _ hxD hlt1, show k * r + dy + 1 = k * r + (dy + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdy1, add_zero]
        by_cases h1 : (x / k, r) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hrim :
      (∑ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (k : ℤ) * (∑ i ∈ Finset.range N,
        ((if (i, 0) ∈ U0 then sign 0 (i / 1) else 0) +
         (if (N - 1, i) ∈ U0 then sign 1 (i / 1) else 0) +
         (if (i, N - 1) ∈ U0 then sign 2 (i / 1) else 0) +
         (if (0, i) ∈ U0 then sign 3 (i / 1) else 0))) := by
    have heq : ∀ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0)) =
        ((if (i / k, 0) ∈ U0 then sign 0 (i / k) else 0) +
         (if (N - 1, i / k) ∈ U0 then sign 1 (i / k) else 0) +
         (if (i / k, N - 1) ∈ U0 then sign 2 (i / k) else 0) +
         (if (0, i / k) ∈ U0 then sign 3 (i / k) else 0)) := by
      intro i hi
      have hiD : i < k * N := Finset.mem_range.mp hi
      have h0D : 0 < k * N := by nlinarith
      have hDm1 : k * N - 1 < k * N := by omega
      have m0 : (i, 0) ∈ U ↔ (i / k, 0) ∈ U0 := by
        rw [hmemU i 0 hiD h0D, Nat.zero_div]
      have m1 : (k * N - 1, i) ∈ U ↔ (N - 1, i / k) ∈ U0 := by
        rw [hmemU (k * N - 1) i hDm1 hiD, hD1]
      have m2 : (i, k * N - 1) ∈ U ↔ (i / k, N - 1) ∈ U0 := by
        rw [hmemU i (k * N - 1) hiD hDm1, hD1]
      have m3 : (0, i) ∈ U ↔ (0, i / k) ∈ U0 := by
        rw [hmemU 0 i h0D hiD, Nat.zero_div]
      simp only [m0, m1, m2, m3]
    rw [Finset.sum_congr rfl heq]
    have hmul := sum_range_mul_div k N hk (fun q =>
      (if (q, 0) ∈ U0 then sign 0 q else 0) +
      (if (N - 1, q) ∈ U0 then sign 1 q else 0) +
      (if (q, N - 1) ∈ U0 then sign 2 q else 0) +
      (if (0, q) ∈ U0 then sign 3 q else 0))
    simpa [Nat.div_one] using hmul
  unfold chargeStd
  dsimp only
  rw [one_mul, Finset.sum_add_distrib, hhoriz, hvert, hrim]
  conv_rhs => rw [Finset.sum_add_distrib]
  ring

lemma block_coord_unique {s b l : ℕ} (hb : 0 < b) (_hl : 2 ≤ l)
    {a1 a2 : Fin s} {x1 x2 : ℕ} (hx1 : x1 < l) (hx2 : x2 < l)
    (heq : a1.val * (b + l) + b + x1 = a2.val * (b + l) + b + x2) :
    a1 = a2 := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a1.val + 1) * (b + l) ≤ a2.val * (b + l) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have h1 : (a2.val + 1) * (b + l) ≤ a1.val * (b + l) := Nat.mul_le_mul_right _ hgt
    nlinarith

lemma main_proof (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < s * (b + l) + b → sign dir i = 1 ∨ sign dir i = -1) :
    let p := b + l
    let F := Fin s × Fin s
    let N := s * p + b
    ∃ A : Finset F → ℤ, ∀ k : ℕ, 0 < k →
      let D := k * N
      let side := k * l
      let loc := fun a : F => (k * (a.1.val * p + b), k * (a.2.val * p + b))
      let cells := (Finset.range D) ×ˢ (Finset.range D)
      let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
        ∀ x < side, ∀ y < side, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
      let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
      ∀ S : Finset F, ∃ U, region U ∧ holes U = S ∧ chargeStd N k sign U = (k : ℤ) * A S ∧
        ∀ V, region V → holes V = S → (k : ℤ) * A S ≤ chargeStd N k sign V := by
  intro p F N
  have hN : 0 < N := by dsimp only [N]; omega
  let cells1 := (Finset.range N) ×ˢ (Finset.range N)
  let loc1 : F → ℕ × ℕ := fun a => (a.1.val * p + b, a.2.val * p + b)
  let reg1 : Finset (ℕ × ℕ) → Prop := fun U => U ⊆ cells1 ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc1 a).1 + x, (loc1 a).2 + y) ∈ U ↔ loc1 a ∈ U
  let holes1 : Finset (ℕ × ℕ) → Finset F := fun U => Finset.univ.filter (fun a : F => loc1 a ∈ U)
  have hloc1_lt : ∀ (a : F) (x y : ℕ), x < l → y < l →
      (loc1 a).1 + x < N ∧ (loc1 a).2 + y < N := by
    intro a x y hx hy
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    dsimp only [loc1, N, p] at *
    constructor <;> nlinarith
  have hex_coarse : ∀ S : Finset F, ∃ U0 : Finset (ℕ × ℕ),
      reg1 U0 ∧ holes1 U0 = S ∧
        ∀ V0 : Finset (ℕ × ℕ), reg1 V0 → holes1 V0 = S →
          chargeStd N 1 sign U0 ≤ chargeStd N 1 sign V0 := by
    intro S
    let cand : Finset (Finset (ℕ × ℕ)) :=
      cells1.powerset.filter (fun U => reg1 U ∧ holes1 U = S)
    have hne : cand.Nonempty := by
      let U_S : Finset (ℕ × ℕ) :=
        cells1.filter (fun v => ∃ a ∈ S,
          (loc1 a).1 ≤ v.1 ∧ v.1 < (loc1 a).1 + l ∧
          (loc1 a).2 ≤ v.2 ∧ v.2 < (loc1 a).2 + l)
      have hmem_sq : ∀ (a : F) (x y : ℕ), x < l → y < l →
          (((loc1 a).1 + x, (loc1 a).2 + y) ∈ U_S ↔ a ∈ S) := by
        intro a x y hx hy
        have hlt := hloc1_lt a x y hx hy
        simp only [U_S, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                   hlt.1, hlt.2, and_self, true_and]
        constructor
        · rintro ⟨a', ha', h1, h2, h3, h4⟩
          have hx' : (loc1 a).1 + x - (loc1 a').1 < l := by omega
          have hy' : (loc1 a).2 + y - (loc1 a').2 < l := by omega
          have heq1 : a.1.val * (b + l) + b + x =
              a'.1.val * (b + l) + b + ((loc1 a).1 + x - (loc1 a').1) := by
            dsimp only [loc1, p] at h1 h2 ⊢; omega
          have heq2 : a.2.val * (b + l) + b + y =
              a'.2.val * (b + l) + b + ((loc1 a).2 + y - (loc1 a').2) := by
            dsimp only [loc1, p] at h3 h4 ⊢; omega
          have h1' := block_coord_unique hb hl hx hx' heq1
          have h2' := block_coord_unique hb hl hy hy' heq2
          have haeq : a = a' := Prod.ext h1' h2'
          rwa [haeq]
        · intro ha
          exact ⟨a, ha, by omega, by omega, by omega, by omega⟩
      refine ⟨U_S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩⟩
      · refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        have hxy := hmem_sq a x y hx hy
        simp only [add_zero] at h0
        exact hxy.trans h0.symm
      · ext a
        simp only [holes1, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        simpa only [add_zero] using h0
    obtain ⟨U0, hU0mem, hU0min⟩ := Finset.exists_min_image cand (chargeStd N 1 sign) hne
    have hU0 := (Finset.mem_filter.mp hU0mem).2
    refine ⟨U0, hU0.1, hU0.2, fun V0 hregV0 hholV0 => ?_⟩
    exact hU0min V0 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hregV0.1, hregV0, hholV0⟩)
  let A : Finset F → ℤ := fun S => chargeStd N 1 sign (Classical.choose (hex_coarse S))
  refine ⟨A, fun k hk => ?_⟩
  intro D side loc cells region holes S
  let U0 := Classical.choose (hex_coarse S)
  have hU0 := Classical.choose_spec (hex_coarse S)
  have hAS : A S = chargeStd N 1 sign U0 := rfl
  let U := cells.filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
  have hU_reg : region U := by
    refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
    have hlt_xy : (loc a).1 + x < D ∧ (loc a).2 + y < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p, side] at *
      constructor <;> nlinarith
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [U, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range,
               hlt_xy.1, hlt_xy.2, hlt_0.1, hlt_0.2, and_self, true_and]
    have hdx : ((loc a).1 + x) / k = (loc1 a).1 + x / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hdy : ((loc a).2 + y) / k = (loc1 a).2 + y / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hx' : x / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hx)
    have hy' : y / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hy)
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [hdx, hdy, h0x, h0y]
    exact hU0.1.2 a (x / k) hx' (y / k) hy'
  have hU_hol : holes U = S := by
    rw [← hU0.2.1]
    ext a
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [holes, holes1, U, Finset.mem_filter, Finset.mem_univ, true_and,
               cells, Finset.mem_product, Finset.mem_range, hlt_0.1, hlt_0.2, and_self]
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [h0x, h0y]
  have hU_ch : chargeStd N k sign U = (k : ℤ) * A S := by
    rw [hAS]
    exact chargeStd_lift N k hN hk sign U0 hU0.1.1
  refine ⟨U, hU_reg, hU_hol, hU_ch, fun V hVreg hVhol => ?_⟩
  let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
  let slice : ℕ → ℕ → Finset (ℕ × ℕ) := fun dx dy =>
    cells1.filter (fun v => (k * v.1 + dx, k * v.2 + dy) ∈ V)
  have hslice_bound : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      A S ≤ chargeStd N 1 sign (slice dx dy) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hreg_sl : reg1 (slice dx dy) := by
      refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
      have hlt := hloc1_lt a x y hx hy
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [slice, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                 hlt.1, hlt.2, hlt0.1, hlt0.2, and_self, true_and]
      have hx1 : k * ((loc1 a).1 + x) + dx = (loc a).1 + (k * x + dx) := by
        dsimp only [loc, loc1]; ring
      have hy1 : k * ((loc1 a).2 + y) + dy = (loc a).2 + (k * y + dy) := by
        dsimp only [loc, loc1]; ring
      have hxb : k * x + dx < side := by dsimp only [side]; nlinarith
      have hyb : k * y + dy < side := by dsimp only [side]; nlinarith
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      rw [hx1, hy1]
      exact (hVreg.2 a (k * x + dx) hxb (k * y + dy) hyb).trans (hVreg.2 a dx hdx_s dy hdy_s).symm
    have hhol_sl : holes1 (slice dx dy) = S := by
      rw [← hVhol]
      ext a
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [holes1, holes, slice, Finset.mem_filter, Finset.mem_univ, true_and,
                 cells1, Finset.mem_product, Finset.mem_range, hlt0.1, hlt0.2, and_self]
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      exact hVreg.2 a dx hdx_s dy hdy_s
    exact hU0.2.2 (slice dx dy) hreg_sl hhol_sl
  have hsum_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) ≤
      ∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0) := by
    refine Finset.sum_le_sum fun dx hdx => Finset.sum_le_sum fun dy hdy => ?_
    linarith [hslice_bound dx hdx dy hdy]
  have hlhs :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) =
        (k : ℤ) * ((k : ℤ) * (A S + C0)) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hslice_expand : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      chargeStd N 1 sign (slice dx dy) + C0 ≤
        (∑ r ∈ Finset.range N,
          lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
            (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ q ∈ Finset.range N,
          lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
            (fun y => decide ((k * q + dx, y) ∈ V))) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hexp := chargeStd_add_const N 1 hN Nat.zero_lt_one sign hsign (slice dx dy)
    simp only [one_mul, Nat.cast_one, Nat.div_one] at hexp
    rw [hexp]
    refine Int.add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun r hr => ?_
      have hrN : r < N := Finset.mem_range.mp hr
      have hdiv : (k * r + dy) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
      rw [hdiv]
      have hfun : (fun q => decide ((q, r) ∈ slice dx dy)) =
          (fun q => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext q
        by_cases hqN : q < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * q := Nat.mul_le_mul_left k (Nat.le_of_not_lt hqN)
            omega
          simp [slice, cells1, hqN, hnotV]
      have hle := lineCost_subsample N k dx hN hk hdxk (extBit (sign 3 r)) (extBit (sign 1 r))
        (fun x => decide ((x, k * r + dy) ∈ V))
      simpa only [hfun] using hle
    · refine Finset.sum_le_sum fun q hq => ?_
      have hqN : q < N := Finset.mem_range.mp hq
      have hdiv : (k * q + dx) / k = q := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
      rw [hdiv]
      have hfun : (fun r => decide ((q, r) ∈ slice dx dy)) =
          (fun r => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext r
        by_cases hrN : r < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * r := Nat.mul_le_mul_left k (Nat.le_of_not_lt hrN)
            omega
          simp [slice, cells1, hrN, hnotV]
      have hle := lineCost_subsample N k dy hN hk hdyk (extBit (sign 0 q)) (extBit (sign 2 q))
        (fun y => decide ((k * q + dx, y) ∈ V))
      simpa only [hfun] using hle
  have hrhs_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) := by
    have h1 :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun dx hdx => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun dy hdy => hslice_expand dx hdx dy hdy
    have hH :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
        (k : ℤ) * ∑ y ∈ Finset.range D,
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)) := by
      have hswap :
          (∑ dy ∈ Finset.range k, ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
          ∑ y ∈ Finset.range D,
            lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
              (fun x => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun y =>
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hV :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
        (k : ℤ) * ∑ x ∈ Finset.range D,
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)) := by
      rw [Finset.sum_comm]
      have hswap :
          (∑ dx ∈ Finset.range k, ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
          ∑ x ∈ Finset.range D,
            lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
              (fun y => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun x =>
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hH, hV, ← mul_add, ← chargeStd_add_const N k hN hk sign hsign V] at h1
    exact h1
  have hfinal : (k : ℤ) * ((k : ℤ) * (A S + C0)) ≤ (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) :=
    hlhs ▸ hsum_le.trans hrhs_le
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  nlinarith

lemma ite_congr_inst {α : Type*} {P : Prop} (h1 h2 : Decidable P) (a b : α) :
    @ite α P h1 a b = @ite α P h2 a b := by
  by_cases h : P <;> simp [h]

lemma filter_univ_eq {α : Type*}
    (instF1 instF2 : Fintype α) (p q : α → Prop) (hp : DecidablePred p) (hq : DecidablePred q)
    (h : ∀ x : α, p x ↔ q x) :
    @Finset.filter α p hp (@Finset.univ α instF1) =
      @Finset.filter α q hq (@Finset.univ α instF2) := by
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ _ instF1, @Finset.mem_univ _ instF2, true_and]
  exact h x

end S2184

def step3 (u v : Fin 3) : ℤ :=
  if (u.val + 1) % 3 = v.val then 1 else -1

def dx3 (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := step3 (f x y) (f (x + 1) y)
def dy3 (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := step3 (f x y) (f x (y + 1))

def around3 (f : ℕ → ℕ → Fin 3) (x y len : ℕ) : ℤ :=
  ∑ i ∈ Finset.range len,
    (dx3 f (x + i) y + dy3 f (x + len) (y + i) - dx3 f (x + i) (y + len) - dy3 f x (y + i))

def rimSteps3 (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  if e = 0 then dx3 f i 0
  else if e = 1 then dy3 f d i
  else if e = 2 then -(dx3 f i d)
  else -(dy3 f 0 i)

lemma rimSteps3_0 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 0 i = dx3 f i 0 := by
  simp [rimSteps3]

lemma rimSteps3_1 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 1 i = dy3 f d i := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  simp [rimSteps3, h10]

lemma rimSteps3_2 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 2 i = -(dx3 f i d) := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  simp [rimSteps3, h20, h21]

lemma rimSteps3_3 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 3 i = -(dy3 f 0 i) := by
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp [rimSteps3, h30, h31, h32]

def crossed3 (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if (v ∈ U ↔ w ∈ U) then 0 else 1

def charge3 (D : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
    ((if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
  ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then sign 0 i else 0) +
     (if (D - 1, i) ∈ U then sign 1 i else 0) +
     (if (i, D - 1) ∈ U then sign 2 i else 0) +
     (if (0, i) ∈ U then sign 3 i else 0))

def gap3 (n : ℕ) (i j : Fin n) : ℕ := (j.val + n - i.val) % n

def arc3 (n : ℕ) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun h : Fin n => gap3 n i h < gap3 n i j)

def obs3 (n : ℕ) (z : Fin n → ℤ) (i j : Fin n) : ℤ :=
  ∑ h ∈ arc3 n i j, z h

def toFin3 (x : ℤ) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

lemma toFin3_eq_of_mod (x y : ℤ) (h : x % 3 = y % 3) : toFin3 x = toFin3 y := by
  ext
  simp [toFin3, h]

lemma toFin3_ne (x δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : toFin3 x ≠ toFin3 (x + δ) := by
  intro h
  have hv : (x % 3).toNat = ((x + δ) % 3).toNat := congrArg Fin.val h
  rcases hδ with rfl | rfl <;> omega

lemma step3_toFin3 (x δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    step3 (toFin3 x) (toFin3 (x + δ)) = δ := by
  unfold step3 toFin3
  dsimp only
  rcases hδ with rfl | rfl
  · split_ifs <;> omega
  · split_ifs <;> omega

lemma step3_mod3 (u v : Fin 3) (hne : u ≠ v) :
    ((u.val : ℤ) + step3 u v) % 3 = (v.val : ℤ) % 3 := by
  fin_cases u <;> fin_cases v <;> simp [step3] at hne ⊢

lemma fin3_eq_of_step3 (u v₁ v₂ : Fin 3) (h1 : u ≠ v₁) (h2 : u ≠ v₂)
    (hs : step3 u v₁ = step3 u v₂) : v₁ = v₂ := by
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp [step3] at h1 h2 hs ⊢

lemma step3_pm1 (u v : Fin 3) : step3 u v = 1 ∨ step3 u v = -1 := by
  unfold step3
  split_ifs <;> [left; right] <;> rfl

lemma rimSteps3_pm1 (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) :
    rimSteps3 f d e i = 1 ∨ rimSteps3 f d e i = -1 := by
  unfold rimSteps3 dx3 dy3
  split_ifs
  · exact step3_pm1 _ _
  · exact step3_pm1 _ _
  · rcases step3_pm1 (f i d) (f (i + 1) d) with h | h <;> omega
  · rcases step3_pm1 (f 0 i) (f 0 (i + 1)) with h | h <;> omega

lemma sum_mod3_telescope (g : ℕ → Fin 3) (m : ℕ) (h : ∀ i < m, g i ≠ g (i + 1)) :
    (∑ i ∈ Finset.range m, step3 (g i) (g (i + 1))) % 3 = ((g m).val - (g 0).val : ℤ) % 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := step3_mod3 (g m) (g (m + 1)) (h m (Nat.lt_succ_self m))
    omega

lemma three_dvd_around3 (rim : ℕ → ℕ → Fin 3) (D : ℕ)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    (3 : ℤ) ∣ around3 rim 0 0 D := by
  have h1 := sum_mod3_telescope (fun i => rim i 0) D (fun i hi => (hrim i hi).1)
  have h2 := sum_mod3_telescope (fun i => rim D i) D (fun i hi => (hrim i hi).2.2.2)
  have h3 := sum_mod3_telescope (fun i => rim i D) D (fun i hi => (hrim i hi).2.1)
  have h4 := sum_mod3_telescope (fun i => rim 0 i) D (fun i hi => (hrim i hi).2.2.1)
  have har : around3 rim 0 0 D =
      (∑ i ∈ Finset.range D, step3 (rim i 0) (rim (i + 1) 0)) +
      (∑ i ∈ Finset.range D, step3 (rim D i) (rim D (i + 1))) -
      (∑ i ∈ Finset.range D, step3 (rim i D) (rim (i + 1) D)) -
      (∑ i ∈ Finset.range D, step3 (rim 0 i) (rim 0 (i + 1))) := by
    unfold around3 dx3 dy3
    simp only [Nat.zero_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [har]
  omega

lemma sum_div_k (D k : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * D), g (i / k) = (k : ℤ) * ∑ j ∈ Finset.range D, g j := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst : ∀ r ∈ Finset.range k, g ((k * D + r) / k) = g D := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hdiv : (k * D + r) / k = D := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]
      rw [hdiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

def botSum (k : ℕ) (sign : Fin 4 → ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ i ∈ Finset.range x, sign 0 (i / k)

def rgtSum (D k : ℕ) (sign : Fin 4 → ℕ → ℤ) (y : ℕ) : ℤ :=
  botSum k sign (k * D) + ∑ i ∈ Finset.range y, sign 1 (i / k)

def lftSum (k : ℕ) (sign : Fin 4 → ℕ → ℤ) (y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range y, -(sign 3 (i / k))

def topSum (D k : ℕ) (sign : Fin 4 → ℕ → ℤ) (x : ℕ) : ℤ :=
  lftSum k sign (k * D) + ∑ i ∈ Finset.range x, -(sign 2 (i / k))

def rimK (D k : ℕ) (r00 : Fin 3) (sign : Fin 4 → ℕ → ℤ) (x y : ℕ) : Fin 3 :=
  if y = 0 then toFin3 ((r00.val : ℤ) + botSum k sign x)
  else if x = k * D then toFin3 ((r00.val : ℤ) + rgtSum D k sign y)
  else if x = 0 then toFin3 ((r00.val : ℤ) + lftSum k sign y)
  else toFin3 ((r00.val : ℤ) + topSum D k sign x)

lemma rimK_props (D k : ℕ) (hD : 0 < D) (hk : 0 < k) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    let sign := rimSteps3 rim D
    let rk := rimK D k (rim 0 0) sign
    let d := k * D
    (∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ rk i d ≠ rk (i + 1) d ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk d i ≠ rk d (i + 1)) ∧
    rk 0 0 = rim 0 0 ∧
    (∀ e i, i < d → rimSteps3 rk d e i = sign e (i / k)) ∧
    around3 rk 0 0 d = (k : ℤ) * around3 rim 0 0 D := by
  intro sign rk d
  have hd : 0 < d := Nat.mul_pos hk hD
  have hsign_pm : ∀ e i, sign e i = 1 ∨ sign e i = -1 := fun e i => rimSteps3_pm1 rim D e i
  have htot_eq : around3 rim 0 0 D =
      ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
    unfold around3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sign, rimSteps3_0, rimSteps3_1, rimSteps3_2, rimSteps3_3, Nat.zero_add]
    ring
  have h3tot : (3 : ℤ) ∣ around3 rim 0 0 D := three_dvd_around3 rim D hrim
  have hcorner : rgtSum D k sign d - topSum D k sign d = (k : ℤ) * around3 rim 0 0 D := by
    unfold rgtSum botSum topSum lftSum
    simp only [Finset.sum_neg_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3), htot_eq]
    simp only [Finset.sum_add_distrib]
    ring
  have hcorner_mod : ((rim 0 0).val + rgtSum D k sign d) % 3 =
      ((rim 0 0).val + topSum D k sign d) % 3 := by
    rcases h3tot with ⟨q, hq⟩
    have hdiff : ((rim 0 0).val + rgtSum D k sign d) =
        ((rim 0 0).val + topSum D k sign d) + 3 * ((k : ℤ) * q) := by
      rw [hq] at hcorner; linarith
    rw [hdiff]
    omega
  have hbot : ∀ i, rk i 0 = toFin3 ((rim 0 0).val + botSum k sign i) := fun i => by
    simp [rk, rimK]
  have hrgt : ∀ i, rk d i = toFin3 ((rim 0 0).val + rgtSum D k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, rgtSum, d]
    · simp [rk, rimK, hi, d]
  have hlft : ∀ i, rk 0 i = toFin3 ((rim 0 0).val + lftSum k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, botSum, lftSum]
    · have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
      simp [rk, rimK, hi, h0d]
  have htop : ∀ i, rk i d = toFin3 ((rim 0 0).val + topSum D k sign i) := fun i => by
    have hd0 : k * D ≠ 0 := Nat.ne_of_gt hd
    by_cases hi : i = k * D
    · subst hi
      simp only [rk, rimK, d, hd0, ↓reduceIte]
      exact toFin3_eq_of_mod _ _ hcorner_mod
    · by_cases hi0 : i = 0
      · subst hi0
        have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
        simp [rk, rimK, d, hd0, h0d, topSum]
      · simp [rk, rimK, d, hd0, hi, hi0]
  have hdx0 : ∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ dx3 rk i 0 = sign 0 (i / k) := by
    intro i _
    rw [hbot i, hbot (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + botSum k sign (i + 1) =
        ((rim 0 0).val + botSum k sign i) + sign 0 (i / k) := by
      unfold botSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 0 (i / k)), ?_⟩
    unfold dx3; rw [hbot i, hbot (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 0 (i / k))
  have hdyd : ∀ i < d, rk d i ≠ rk d (i + 1) ∧ dy3 rk d i = sign 1 (i / k) := by
    intro i _
    rw [hrgt i, hrgt (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + rgtSum D k sign (i + 1) =
        ((rim 0 0).val + rgtSum D k sign i) + sign 1 (i / k) := by
      unfold rgtSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 1 (i / k)), ?_⟩
    unfold dy3; rw [hrgt i, hrgt (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 1 (i / k))
  have hdxd : ∀ i < d, rk i d ≠ rk (i + 1) d ∧ dx3 rk i d = -(sign 2 (i / k)) := by
    intro i _
    have hpm : -(sign 2 (i / k)) = 1 ∨ -(sign 2 (i / k)) = -1 := by
      rcases hsign_pm 2 (i / k) with h | h <;> omega
    rw [htop i, htop (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + topSum D k sign (i + 1) =
        ((rim 0 0).val + topSum D k sign i) + -(sign 2 (i / k)) := by
      unfold topSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dx3; rw [htop i, htop (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  have hdy0 : ∀ i < d, rk 0 i ≠ rk 0 (i + 1) ∧ dy3 rk 0 i = -(sign 3 (i / k)) := by
    intro i _
    have hpm : -(sign 3 (i / k)) = 1 ∨ -(sign 3 (i / k)) = -1 := by
      rcases hsign_pm 3 (i / k) with h | h <;> omega
    rw [hlft i, hlft (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + lftSum k sign (i + 1) =
        ((rim 0 0).val + lftSum k sign i) + -(sign 3 (i / k)) := by
      unfold lftSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dy3; rw [hlft i, hlft (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  refine ⟨fun i hi => ⟨(hdx0 i hi).1, (hdxd i hi).1, (hdy0 i hi).1, (hdyd i hi).1⟩, ?_, ?_, ?_⟩
  · rw [hbot 0]; ext; simp [toFin3, botSum]; omega
  · intro e i hi
    fin_cases e
    · change rimSteps3 rk d 0 i = sign 0 (i / k); rw [rimSteps3_0]; exact (hdx0 i hi).2
    · change rimSteps3 rk d 1 i = sign 1 (i / k); rw [rimSteps3_1]; exact (hdyd i hi).2
    · change rimSteps3 rk d 2 i = sign 2 (i / k); rw [rimSteps3_2, (hdxd i hi).2]; ring
    · change rimSteps3 rk d 3 i = sign 3 (i / k); rw [rimSteps3_3, (hdy0 i hi).2]; ring
  · have har : around3 rk 0 0 d =
        ∑ i ∈ Finset.range d, (sign 0 (i / k) + sign 1 (i / k) + sign 2 (i / k) + sign 3 (i / k)) := by
      unfold around3
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [Nat.zero_add]
      rw [(hdx0 i hi).2, (hdyd i hi).2, (hdxd i hi).2, (hdy0 i hi).2]
      ring
    rw [har, htot_eq]
    simp only [Finset.sum_add_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3)]
    ring

lemma rim_eq_iff_steps (d : ℕ) (f rk : ℕ → ℕ → Fin 3)
    (hf : ∀ i < d, f i 0 ≠ f (i + 1) 0 ∧ f i d ≠ f (i + 1) d ∧
      f 0 i ≠ f 0 (i + 1) ∧ f d i ≠ f d (i + 1))
    (hrk : ∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ rk i d ≠ rk (i + 1) d ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk d i ≠ rk d (i + 1)) :
    (f 0 0 = rk 0 0 ∧ ∀ e i, i < d → rimSteps3 f d e i = rimSteps3 rk d e i) ↔
    (∀ i ≤ d, f i 0 = rk i 0 ∧ f i d = rk i d ∧ f 0 i = rk 0 i ∧ f d i = rk d i) := by
  constructor
  · rintro ⟨h00, hst⟩
    have hbot : ∀ i ≤ d, f i 0 = rk i 0 := by
      intro i hi
      induction i with
      | zero => exact h00
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs0 := hst 0 i hi'
        rw [rimSteps3_0, rimSteps3_0] at hs0
        unfold dx3 at hs0
        rw [heq] at hs0
        exact fin3_eq_of_step3 (rk i 0) (f (i + 1) 0) (rk (i + 1) 0)
          (heq ▸ (hf i hi').1) (hrk i hi').1 hs0
    have hlft : ∀ i ≤ d, f 0 i = rk 0 i := by
      intro i hi
      induction i with
      | zero => exact h00
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs3 := hst 3 i hi'
        rw [rimSteps3_3, rimSteps3_3] at hs3
        unfold dy3 at hs3
        have hs3' : step3 (rk 0 i) (f 0 (i + 1)) = step3 (rk 0 i) (rk 0 (i + 1)) := by
          rw [heq] at hs3; linarith
        exact fin3_eq_of_step3 (rk 0 i) (f 0 (i + 1)) (rk 0 (i + 1))
          (heq ▸ (hf i hi').2.2.1) (hrk i hi').2.2.1 hs3'
    have hrgt : ∀ i ≤ d, f d i = rk d i := by
      intro i hi
      induction i with
      | zero => exact hbot d le_rfl
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs1 := hst 1 i hi'
        rw [rimSteps3_1, rimSteps3_1] at hs1
        unfold dy3 at hs1
        rw [heq] at hs1
        exact fin3_eq_of_step3 (rk d i) (f d (i + 1)) (rk d (i + 1))
          (heq ▸ (hf i hi').2.2.2) (hrk i hi').2.2.2 hs1
    have htop : ∀ i ≤ d, f i d = rk i d := by
      intro i hi
      induction i with
      | zero => exact hlft d le_rfl
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs2 := hst 2 i hi'
        rw [rimSteps3_2, rimSteps3_2] at hs2
        unfold dx3 at hs2
        have hs2' : step3 (rk i d) (f (i + 1) d) = step3 (rk i d) (rk (i + 1) d) := by
          rw [heq] at hs2; linarith
        exact fin3_eq_of_step3 (rk i d) (f (i + 1) d) (rk (i + 1) d)
          (heq ▸ (hf i hi').2.1) (hrk i hi').2.1 hs2'
    intro i hi
    exact ⟨hbot i hi, htop i hi, hlft i hi, hrgt i hi⟩
  · intro hall
    refine ⟨(hall 0 (Nat.zero_le d)).1, fun e i hi => ?_⟩
    have hi0 := hall i (Nat.le_of_lt hi)
    have hi1 := hall (i + 1) hi
    fin_cases e
    · change rimSteps3 f d 0 i = rimSteps3 rk d 0 i; rw [rimSteps3_0, rimSteps3_0]; unfold dx3; rw [hi0.1, hi1.1]
    · change rimSteps3 f d 1 i = rimSteps3 rk d 1 i; rw [rimSteps3_1, rimSteps3_1]; unfold dy3; rw [hi0.2.2.2, hi1.2.2.2]
    · change rimSteps3 f d 2 i = rimSteps3 rk d 2 i; rw [rimSteps3_2, rimSteps3_2]; unfold dx3; rw [hi0.2.1, hi1.2.1]
    · change rimSteps3 f d 3 i = rimSteps3 rk d 3 i; rw [rimSteps3_3, rimSteps3_3]; unfold dy3; rw [hi0.2.2.1, hi1.2.2.1]


lemma sum_mod2 {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, (f x % 2)) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    omega

lemma charge3_empty (D : ℕ) (sign : Fin 4 → ℕ → ℤ) : charge3 D sign ∅ = 0 := by
  unfold charge3 crossed3
  simp

lemma charge3_cells (D : ℕ) (hD : 0 < D) (sign : Fin 4 → ℕ → ℤ) :
    charge3 D sign ((Finset.range D) ×ˢ (Finset.range D)) =
      ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
  unfold charge3 crossed3
  have h1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
      ((if v.1 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
          (v.1 + 1, v.2) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) +
       (if v.2 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
          (v.1, v.2 + 1) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0))) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
    have ha : (if v.1 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
        (v.1 + 1, v.2) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) = 0 := by
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; simp [Finset.mem_product, Finset.mem_range, hv.1, hv.2, h1]
      · rfl
    have hb : (if v.2 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
        (v.1, v.2 + 1) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) = 0 := by
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; simp [Finset.mem_product, Finset.mem_range, hv.1, hv.2, h1]
      · rfl
    omega
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h0 : 0 < D := hD
  have hD1 : D - 1 < D := Nat.sub_lt hD (by omega)
  simp [Finset.mem_product, Finset.mem_range, hi, h0, hD1]

lemma crossed3_submod (U V : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) :
    crossed3 (U ∪ V) v w + crossed3 (U ∩ V) v w ≤ crossed3 U v w + crossed3 V v w := by
  unfold crossed3
  by_cases h1 : v ∈ U <;> by_cases h2 : w ∈ U <;> by_cases h3 : v ∈ V <;> by_cases h4 : w ∈ V <;>
    simp [h1, h2, h3, h4]

lemma charge3_submod (D : ℕ) (sign : Fin 4 → ℕ → ℤ) (U V : Finset (ℕ × ℕ)) :
    charge3 D sign (U ∪ V) + charge3 D sign (U ∩ V) ≤
      charge3 D sign U + charge3 D sign V := by
  unfold charge3
  have h1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (U ∪ V) v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 (U ∪ V) v (v.1, v.2 + 1) else 0))) +
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (U ∩ V) v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 (U ∩ V) v (v.1, v.2 + 1) else 0))) ≤
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 V v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 V v (v.1, v.2 + 1) else 0))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have ha := crossed3_submod U V v (v.1 + 1, v.2)
    have hb := crossed3_submod U V v (v.1, v.2 + 1)
    split_ifs <;> linarith
  have h2 : ∀ (p : ℕ × ℕ) (s : ℤ),
      (if p ∈ U ∪ V then s else 0) + (if p ∈ U ∩ V then s else 0) =
      (if p ∈ U then s else 0) + (if p ∈ V then s else 0) := by
    intro p s
    by_cases hU : p ∈ U <;> by_cases hV : p ∈ V <;> simp [hU, hV]
  have h3 : (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U ∪ V then sign 0 i else 0) + (if (D - 1, i) ∈ U ∪ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ U ∪ V then sign 2 i else 0) + (if (0, i) ∈ U ∪ V then sign 3 i else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U ∩ V then sign 0 i else 0) + (if (D - 1, i) ∈ U ∩ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ U ∩ V then sign 2 i else 0) + (if (0, i) ∈ U ∩ V then sign 3 i else 0))) =
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 i else 0) + (if (D - 1, i) ∈ U then sign 1 i else 0) +
         (if (i, D - 1) ∈ U then sign 2 i else 0) + (if (0, i) ∈ U then sign 3 i else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ V then sign 0 i else 0) + (if (D - 1, i) ∈ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ V then sign 2 i else 0) + (if (0, i) ∈ V then sign 3 i else 0))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := h2 (i, 0) (sign 0 i)
    have hb := h2 (D - 1, i) (sign 1 i)
    have hc := h2 (i, D - 1) (sign 2 i)
    have hd := h2 (0, i) (sign 3 i)
    linarith
  linarith

lemma even_charge3 (D : ℕ) (hD : 0 < D) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ e i, i < D → sign e i = 1 ∨ sign e i = -1)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range D) ×ˢ (Finset.range D)) :
    (2 : ℤ) ∣ charge3 D sign U := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [charge3_empty]; exact dvd_zero 2
  | @insert c U hcU ih =>
    have hc : c ∈ Finset.range D ×ˢ Finset.range D := hU (Finset.mem_insert_self c U)
    have hU' : U ⊆ Finset.range D ×ˢ Finset.range D :=
      Finset.Subset.trans (Finset.subset_insert c U) hU
    have hev := ih hU'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    suffices hdiff : (charge3 D sign (insert c U) - charge3 D sign U) % 2 = 0 by
      rcases hev with ⟨q, hq⟩
      omega
    have hflip : ∀ (v w : ℕ × ℕ), v ≠ w →
        (crossed3 (insert c U) v w - crossed3 U v w) % 2 =
          if v = c ∨ w = c then 1 else 0 := by
      intro v w hne
      unfold crossed3
      by_cases hvc : v = c
      · subst hvc
        have hwc : w ≠ v := Ne.symm hne
        by_cases hwU : w ∈ U <;> simp [hcU, hwc, hwU]
      · by_cases hwc : w = c
        · subst hwc
          by_cases hvU : v ∈ U <;> simp [hcU, hvc, hvU]
        · simp [hvc, hwc]
    have hH : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
         (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0))) % 2 =
        ((if c.1 + 1 < D then (1 : ℤ) else 0) + (if 0 < c.1 then 1 else 0)) % 2 := by
      rw [sum_mod2]
      have hpt : ∀ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
           (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0)) % 2 =
          (if v = c ∧ c.1 + 1 < D then (1 : ℤ) else 0) +
          (if v = (c.1 - 1, c.2) ∧ 0 < c.1 then (1 : ℤ) else 0) := by
        intro v _
        by_cases hlt : v.1 + 1 < D
        · simp only [hlt, ↓reduceIte]
          have hne : v ≠ (v.1 + 1, v.2) := by intro h; have := congrArg Prod.fst h; omega
          rw [hflip v (v.1 + 1, v.2) hne]
          by_cases h1 : v = c
          · subst h1
            have h2 : ¬(v = (v.1 - 1, v.2) ∧ 0 < v.1) := by
              rintro ⟨he, hpos⟩; have := congrArg Prod.fst he; omega
            simp [hlt, h2]
          · have h3 : ((v.1 + 1, v.2) = c) ↔ (v = (c.1 - 1, c.2) ∧ 0 < c.1) := by
              constructor
              · intro he; cases v; cases c; simp at he; refine ⟨?_, by omega⟩; ext <;> simp <;> omega
              · rintro ⟨he, hpos⟩; rw [he]; ext <;> simp <;> omega
            by_cases h4 : (v.1 + 1, v.2) = c
            · have h4' := h3.mp h4
              rw [if_pos (Or.inr h4), if_neg (fun hx => h1 hx.1), if_pos h4', zero_add]
            · have h4' : ¬(v = (c.1 - 1, c.2) ∧ 0 < c.1) := fun hx => h4 (h3.mpr hx)
              rw [if_neg (by tauto), if_neg (fun hx => h1 hx.1), if_neg h4', add_zero]
        · simp only [hlt, ↓reduceIte, sub_self, Int.zero_emod]
          have h1 : ¬(v = c ∧ c.1 + 1 < D) := by rintro ⟨rfl, hc1⟩; exact hlt hc1
          have h2 : ¬(v = (c.1 - 1, c.2) ∧ 0 < c.1) := by
            rintro ⟨rfl, hpos⟩; apply hlt; simp; omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hs1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = c ∧ c.1 + 1 < D then (1 : ℤ) else 0) = if c.1 + 1 < D then 1 else 0 := by
        by_cases h : c.1 + 1 < D
        · simp [h, Finset.mem_product, Finset.mem_range, hc.1, hc.2]
        · simp [h]
      have hs2 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = (c.1 - 1, c.2) ∧ 0 < c.1 then (1 : ℤ) else 0) = if 0 < c.1 then 1 else 0 := by
        by_cases h : 0 < c.1
        · have hmem : (c.1 - 1, c.2) ∈ Finset.range D ×ˢ Finset.range D := by
            simp [Finset.mem_product, Finset.mem_range]; omega
          simp [h, hmem]
        · simp [h]
      rw [hs1, hs2]
    have hV : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
         (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) % 2 =
        ((if c.2 + 1 < D then (1 : ℤ) else 0) + (if 0 < c.2 then 1 else 0)) % 2 := by
      rw [sum_mod2]
      have hpt : ∀ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
           (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0)) % 2 =
          (if v = c ∧ c.2 + 1 < D then (1 : ℤ) else 0) +
          (if v = (c.1, c.2 - 1) ∧ 0 < c.2 then (1 : ℤ) else 0) := by
        intro v _
        by_cases hlt : v.2 + 1 < D
        · simp only [hlt, ↓reduceIte]
          have hne : v ≠ (v.1, v.2 + 1) := by intro h; have := congrArg Prod.snd h; omega
          rw [hflip v (v.1, v.2 + 1) hne]
          by_cases h1 : v = c
          · subst h1
            have h2 : ¬(v = (v.1, v.2 - 1) ∧ 0 < v.2) := by
              rintro ⟨he, hpos⟩; have := congrArg Prod.snd he; omega
            simp [hlt, h2]
          · have h3 : ((v.1, v.2 + 1) = c) ↔ (v = (c.1, c.2 - 1) ∧ 0 < c.2) := by
              constructor
              · intro he; cases v; cases c; simp at he; refine ⟨?_, by omega⟩; ext <;> simp <;> omega
              · rintro ⟨he, hpos⟩; rw [he]; ext <;> simp <;> omega
            by_cases h4 : (v.1, v.2 + 1) = c
            · have h4' := h3.mp h4
              rw [if_pos (Or.inr h4), if_neg (fun hx => h1 hx.1), if_pos h4', zero_add]
            · have h4' : ¬(v = (c.1, c.2 - 1) ∧ 0 < c.2) := fun hx => h4 (h3.mpr hx)
              rw [if_neg (by tauto), if_neg (fun hx => h1 hx.1), if_neg h4', add_zero]
        · simp only [hlt, ↓reduceIte, sub_self, Int.zero_emod]
          have h1 : ¬(v = c ∧ c.2 + 1 < D) := by rintro ⟨rfl, hc2⟩; exact hlt hc2
          have h2 : ¬(v = (c.1, c.2 - 1) ∧ 0 < c.2) := by
            rintro ⟨rfl, hpos⟩; apply hlt; simp; omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hs1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = c ∧ c.2 + 1 < D then (1 : ℤ) else 0) = if c.2 + 1 < D then 1 else 0 := by
        by_cases h : c.2 + 1 < D
        · simp [h, Finset.mem_product, Finset.mem_range, hc.1, hc.2]
        · simp [h]
      have hs2 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = (c.1, c.2 - 1) ∧ 0 < c.2 then (1 : ℤ) else 0) = if 0 < c.2 then 1 else 0 := by
        by_cases h : 0 < c.2
        · have hmem : (c.1, c.2 - 1) ∈ Finset.range D ×ˢ Finset.range D := by
            simp [Finset.mem_product, Finset.mem_range]; omega
          simp [h, hmem]
        · simp [h]
      rw [hs1, hs2]
    have hrim_one : ∀ (e : Fin 4) (f : ℕ → ℕ × ℕ) (P : Prop) [Decidable P] (idx : ℕ),
        (∀ i < D, f i = c ↔ (i = idx ∧ P)) → (P → idx < D) →
        (∑ i ∈ Finset.range D,
          ((if f i ∈ insert c U then sign e i else 0) -
           (if f i ∈ U then sign e i else 0))) % 2 = (if P then (1 : ℤ) else 0) % 2 := by
      intro e f P _ idx hiff hidx
      rw [sum_mod2]
      have hpt : ∀ i ∈ Finset.range D,
          ((if f i ∈ insert c U then sign e i else 0) -
           (if f i ∈ U then sign e i else 0)) % 2 =
          if i = idx ∧ P then 1 else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hfi : f i = c
        · have h1 := (hiff i hi).mp hfi
          have hs := hsign e i hi
          rw [hfi, if_pos (Finset.mem_insert_self c U), if_neg hcU, sub_zero, if_pos h1]
          rcases hs with h | h <;> rw [h] <;> decide
        · have h1 : ¬(i = idx ∧ P) := fun hx => hfi ((hiff i hi).mpr hx)
          simp [Finset.mem_insert, hfi, h1]
      rw [Finset.sum_congr rfl hpt]
      by_cases hP : P
      · simp [hP, Finset.mem_range, hidx hP]
      · simp [hP]
    have hr0 := hrim_one 0 (fun i => (i, 0)) (c.2 = 0) c.1
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.1)
    have hr1 := hrim_one 1 (fun i => (D - 1, i)) (c.1 = D - 1) c.2
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.2)
    have hr2 := hrim_one 2 (fun i => (i, D - 1)) (c.2 = D - 1) c.1
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.1)
    have hr3 := hrim_one 3 (fun i => (0, i)) (c.1 = 0) c.2
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.2)
    have hsplit : charge3 D sign (insert c U) - charge3 D sign U =
        (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
           (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0))) +
        (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
           (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ insert c U then sign 0 i else 0) - (if (i, 0) ∈ U then sign 0 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (D - 1, i) ∈ insert c U then sign 1 i else 0) - (if (D - 1, i) ∈ U then sign 1 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (i, D - 1) ∈ insert c U then sign 2 i else 0) - (if (i, D - 1) ∈ U then sign 2 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (0, i) ∈ insert c U then sign 3 i else 0) - (if (0, i) ∈ U then sign 3 i else 0))) := by
      unfold charge3
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hx1 : (if c.1 + 1 < D then (1 : ℤ) else 0) + (if c.1 = D - 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hx2 : (if 0 < c.1 then (1 : ℤ) else 0) + (if c.1 = 0 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hy1 : (if c.2 + 1 < D then (1 : ℤ) else 0) + (if c.2 = D - 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hy2 : (if 0 < c.2 then (1 : ℤ) else 0) + (if c.2 = 0 then 1 else 0) = 1 := by
      split_ifs <;> omega
    omega


def obs4 (z : Fin 4 → ℤ) (a : Fin 4) (pair : Bool) : ℤ :=
  if pair then z a + z (a + 1) else z a

lemma fin4_sum (f : Fin 4 → ℤ) (a : Fin 4) :
    ∑ h : Fin 4, f h = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  fin_cases a <;> simp [Fin.sum_univ_four] <;> ring

lemma fin4_distinct (a : Fin 4) :
    a ≠ a + 1 ∧ a ≠ a + 2 ∧ a ≠ a + 3 ∧
    a + 1 ≠ a + 2 ∧ a + 1 ≠ a + 3 ∧ a + 2 ≠ a + 3 := by
  fin_cases a <;> decide

lemma fin4_cases_shift (a h : Fin 4) :
    h = a ∨ h = a + 1 ∨ h = a + 2 ∨ h = a + 3 := by
  fin_cases a <;> fin_cases h <;> decide

set_option maxHeartbeats 800000 in
lemma polyhedral_2306 (total : ℤ) (A B : Finset (Fin 4) → ℤ) (T : ℤ)
    (hT : total = 2 * T) (hAB : ∀ S, A S = 2 * B S)
    (hBsub : ∀ X Y, B (X ∪ Y) + B (X ∩ Y) ≤ B X + B Y)
    (hA0 : A ∅ ≤ 0) (hAu : A Finset.univ ≤ total)
    (realises : ℕ → (Fin 4 → ℤ) → Prop)
    (hreal : ∀ k > 0, ∀ z, realises k z ↔
      6 * (∑ h : Fin 4, z h) = (k : ℤ) * total ∧
      ∀ S : Finset (Fin 4), 6 * (∑ h ∈ S, z h) ≤ (k : ℤ) * A S)
    (m : ℕ) (hm : 0 < m) (a : Fin 4) (K t : ℤ) (ht : 0 < t)
    (hexK : ∃ x, realises (3 * m) x ∧ x a + x (a + 2) = K)
    (hmaxK : ∀ x, realises (3 * m) x → x a + x (a + 2) ≤ K) :
    let k := 3 * m
    let Dsum := fun z : Fin 4 → ℤ => z a + z (a + 2)
    let balanced := fun z : Fin 4 → ℤ => 6 * (∑ h, z h) = (k : ℤ) * total
    let pairBounds := fun (x y z : Fin 4 → ℤ) => ∀ h pair,
      min (obs4 x h pair) (obs4 y h pair) ≤ obs4 z h pair ∧
      obs4 z h pair ≤ max (obs4 x h pair) (obs4 y h pair)
    ((∃ z, balanced z ∧ K + t ≤ Dsum z ∧ ∀ h pair, ∃ x y,
      realises k x ∧ realises k y ∧ obs4 x h pair ≤ obs4 z h pair ∧ obs4 z h pair ≤ obs4 y h pair) ↔
     ∃ x y, realises k x ∧ realises k y ∧ Dsum x = K ∧ Dsum y = K ∧
       (∀ h, x h - y h = if h = a ∨ h = a + 3 then t else -t) ∧
       let z := fun h => if h = a ∨ h = a + 1 then x h else y h
       balanced z ∧ Dsum z = K + t ∧ pairBounds x y z) ∧
    (∀ x y z, realises k x → realises k y → balanced z → K + t ≤ Dsum z →
      pairBounds x y z → ∀ h, t ≤ |x h - y h|) := by
  intro k Dsum balanced pairBounds
  have hk_pos : 0 < k := by dsimp only [k]; omega
  let M : ℤ := (m : ℤ) * T
  let b : Finset (Fin 4) → ℤ := fun S => (m : ℤ) * B S
  have hbal_iff : ∀ z, balanced z ↔ ∑ h : Fin 4, z h = M := by
    intro z; dsimp only [balanced, k, M]; rw [hT]; push_cast
    constructor <;> intro h <;> linarith
  have hreal_b : ∀ z, realises k z ↔ (∑ h : Fin 4, z h = M ∧ ∀ S : Finset (Fin 4), ∑ h ∈ S, z h ≤ b S) := by
    intro z
    rw [hreal k hk_pos z]
    dsimp only [k, M, b]
    rw [hT]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, fun S => ?_⟩
      have hS := h2 S; rw [hAB S] at hS; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, fun S => ?_⟩
      have hS := h2 S; rw [hAB S]; linarith
  obtain ⟨x0, hx0r, hx0K⟩ := hexK
  have hx0b := (hreal_b x0).mp hx0r
  have hb0 : b ∅ = 0 := by
    have h1 := hx0b.2 ∅; simp at h1
    have h2 : B ∅ ≤ 0 := by have := hAB ∅; linarith
    have h3 : b ∅ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h2
    linarith
  have hbu : b Finset.univ = M := by
    have h1 := hx0b.2 Finset.univ; rw [hx0b.1] at h1
    have h2 : B Finset.univ ≤ T := by have := hAB Finset.univ; linarith
    have h3 : b Finset.univ ≤ M := mul_le_mul_of_nonneg_left h2 (by omega)
    linarith
  have hbsub : ∀ X Y, b (X ∪ Y) + b (X ∩ Y) ≤ b X + b Y := by
    intro X Y; dsimp only [b]
    have h := mul_le_mul_of_nonneg_left (hBsub X Y) (show (0 : ℤ) ≤ (m : ℤ) by omega)
    linarith
  have hd := fin4_distinct a
  have hsum_S : ∀ (z : Fin 4 → ℤ) (S : Finset (Fin 4)),
      ∑ h ∈ S, z h = (if a ∈ S then z a else 0) + (if a + 1 ∈ S then z (a + 1) else 0) +
        (if a + 2 ∈ S then z (a + 2) else 0) + (if a + 3 ∈ S then z (a + 3) else 0) := by
    intro z S
    have h1 : ∑ h ∈ S, z h = ∑ h : Fin 4, if h ∈ S then z h else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [h1, fin4_sum (fun h => if h ∈ S then z h else 0) a]
  have hK_le : K ≤ b {a, a + 2} := by
    have h1 := hx0b.2 {a, a + 2}
    rw [Finset.sum_pair hd.2.1] at h1
    linarith
  let S02 : Finset (Fin 4) := {a, a + 2}
  let S012 : Finset (Fin 4) := {a, a + 1, a + 2}
  let S023 : Finset (Fin 4) := {a, a + 2, a + 3}
  have hface_real : ∀ (u v : ℤ),
      b S02 - b {a + 2} ≤ u → u ≤ b {a} →
      M - b S023 ≤ v → v ≤ b S012 - b S02 →
      let w : Fin 4 → ℤ := fun h =>
        if h = a then u else if h = a + 1 then v else if h = a + 2 then b S02 - u else M - b S02 - v
      realises k w ∧ w a + w (a + 2) = b S02 := by
    intro u v huL huU hvL hvU w
    have hw0 : w a = u := by simp [w]
    have hw1 : w (a + 1) = v := by simp [w, hd.1.symm]
    have hw2 : w (a + 2) = b S02 - u := by simp [w, hd.2.1.symm, hd.2.2.2.1.symm]
    have hw3 : w (a + 3) = M - b S02 - v := by simp [w, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
    refine ⟨(hreal_b w).mpr ⟨?_, ?_⟩, by rw [hw0, hw2]; ring⟩
    · rw [fin4_sum w a]; linarith
    · intro S
      have hsm := hbsub S S02
      rw [hsum_S w S, hw0, hw1, hw2, hw3]
      have hsub_eq : ∀ (P0 P1 P2 P3 : Prop),
          (a ∈ S ↔ P0) → (a + 1 ∈ S ↔ P1) → (a + 2 ∈ S ↔ P2) → (a + 3 ∈ S ↔ P3) →
          ∀ T' : Finset (Fin 4),
          (a ∈ T' ↔ P0) → (a + 1 ∈ T' ↔ P1) → (a + 2 ∈ T' ↔ P2) → (a + 3 ∈ T' ↔ P3) → S = T' := by
        intro P0 P1 P2 P3 c0 c1 c2 c3 T' d0 d1 d2 d3
        ext x
        rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl
        · exact c0.trans d0.symm
        · exact c1.trans d1.symm
        · exact c2.trans d2.symm
        · exact c3.trans d3.symm
      by_cases m0 : a ∈ S <;> by_cases m1 : a + 1 ∈ S <;> by_cases m2 : a + 2 ∈ S <;> by_cases m3 : a + 3 ∈ S
      · have hSeq : S = Finset.univ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3]
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq, hbu]; linarith
      · have hSeq : S = S012 := hsub_eq True True True False (by simp [m0]) (by simp [m1]) (by simp [m2]) (by simp [m3])
          S012 (by simp [S012]) (by simp [S012]) (by simp [S012]) (by simp [S012, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm])
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq]; linarith
      · have hu : S ∪ S02 = Finset.univ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        have hi : S ∩ S02 = {a} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm]
        rw [hu, hi, hbu] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hu : S ∪ S02 = S012 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S012, m0, m1, m2, m3, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
        have hi : S ∩ S02 = {a} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm]
        rw [hu, hi] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hSeq : S = S023 := hsub_eq True False True True (by simp [m0]) (by simp [m1]) (by simp [m2]) (by simp [m3])
          S023 (by simp [S023]) (by simp [S023, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1]) (by simp [S023]) (by simp [S023])
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq]; linarith
      · have hSeq : S = S02 := hsub_eq True False True False (by simp [m0]) (by simp [m1]) (by simp [m2]) (by simp [m3])
          S02 (by simp [S02]) (by simp [S02, hd.1.symm, hd.2.2.2.1]) (by simp [S02]) (by simp [S02, hd.2.2.1.symm, hd.2.2.2.2.2.symm])
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq]; linarith
      · have hu : S ∪ S02 = S023 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S023, m0, m1, m2, m3, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1]
        have hi : S ∩ S02 = {a} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm]
        rw [hu, hi] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hSeq : S = {a} := hsub_eq True False False False (by simp [m0]) (by simp [m1]) (by simp [m2]) (by simp [m3])
          {a} (by simp) (by simp [hd.1.symm]) (by simp [hd.2.1.symm]) (by simp [hd.2.2.1.symm])
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq]; linarith
      · have hu : S ∪ S02 = Finset.univ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        have hi : S ∩ S02 = {a + 2} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2.symm]
        rw [hu, hi, hbu] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hu : S ∪ S02 = S012 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S012, m0, m1, m2, m3, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
        have hi : S ∩ S02 = {a + 2} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2.symm]
        rw [hu, hi] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hu : S ∪ S02 = Finset.univ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        have hi : S ∩ S02 = ∅ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        rw [hu, hi, hbu, hb0] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hu : S ∪ S02 = S012 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S012, m0, m1, m2, m3, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
        have hi : S ∩ S02 = ∅ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        rw [hu, hi, hb0] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hu : S ∪ S02 = S023 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S023, m0, m1, m2, m3, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1]
        have hi : S ∩ S02 = {a + 2} := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3, hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2.symm]
        rw [hu, hi] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hSeq : S = {a + 2} := hsub_eq False False True False (by simp [m0]) (by simp [m1]) (by simp [m2]) (by simp [m3])
          {a + 2} (by simp [hd.2.1]) (by simp [hd.2.2.2.1]) (by simp) (by simp [hd.2.2.2.2.2.symm])
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq]; linarith
      · have hu : S ∪ S02 = S023 := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, S023, m0, m1, m2, m3, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1]
        have hi : S ∩ S02 = ∅ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S02, m0, m1, m2, m3]
        rw [hu, hi, hb0] at hsm; simp only [m0, m1, m2, m3, ↓reduceIte]; linarith
      · have hSeq : S = ∅ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3]
        simp only [m0, m1, m2, m3, ↓reduceIte]; rw [hSeq, hb0]; linarith
  have hK_eq : K = b S02 := by
    have h1 : b S02 - b {a + 2} ≤ b {a} := by
      have hsm := hbsub {a} {a + 2}
      have hu : ({a} : Finset (Fin 4)) ∪ {a + 2} = S02 := rfl
      have hi : ({a} : Finset (Fin 4)) ∩ {a + 2} = ∅ := by
        ext x; simp [Finset.mem_inter, hd.2.1]
      rw [hu, hi, hb0] at hsm; linarith
    have h2 : M - b S023 ≤ b S012 - b S02 := by
      have hsm := hbsub S012 S023
      have hu : S012 ∪ S023 = Finset.univ := by ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;> simp [S012, S023]
      have hi : S012 ∩ S023 = S02 := by
        ext x; rcases fin4_cases_shift a x with rfl | rfl | rfl | rfl <;>
          simp [S012, S023, S02, hd.1.symm, hd.2.2.1.symm, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm]
      rw [hu, hi, hbu] at hsm; linarith
    obtain ⟨hwr, hwD⟩ := hface_real (b {a}) (b S012 - b S02) h1 le_rfl h2 le_rfl
    have hle := hmaxK _ hwr
    linarith
  constructor
  · constructor
    · rintro ⟨z, hzbal, hzD, hzobs⟩
      have hzsum : z a + z (a + 1) + z (a + 2) + z (a + 3) = M := by
        have := (hbal_iff z).mp hzbal; rw [fin4_sum z a] at this; exact this
      have hz0_le : z a ≤ b {a} := by
        obtain ⟨_, y, _, hyr, _, hzy⟩ := hzobs a false
        have hy := ((hreal_b y).mp hyr).2 {a}
        simp [obs4] at hzy hy; linarith
      have hz2_le : z (a + 2) ≤ b {a + 2} := by
        obtain ⟨_, y, _, hyr, _, hzy⟩ := hzobs (a + 2) false
        have hy := ((hreal_b y).mp hyr).2 {a + 2}
        simp [obs4] at hzy hy; linarith
      have hz1_ge : M - b S023 ≤ z (a + 1) := by
        obtain ⟨x, _, hxr, _, hxz, _⟩ := hzobs (a + 1) false
        have hx := (hreal_b x).mp hxr
        have hxS := hx.2 S023
        rw [hsum_S x S023] at hxS
        have hxsum := hx.1; rw [fin4_sum x a] at hxsum
        simp [obs4, S023, hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1] at hxz hxS
        linarith
      have hz3_ge : M - b S012 ≤ z (a + 3) := by
        obtain ⟨x, _, hxr, _, hxz, _⟩ := hzobs (a + 3) false
        have hx := (hreal_b x).mp hxr
        have hxS := hx.2 S012
        rw [hsum_S x S012] at hxS
        have hxsum := hx.1; rw [fin4_sum x a] at hxsum
        simp [obs4, S012, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm] at hxz hxS
        linarith
      let L1 : ℤ := K - b {a + 2}
      let L2 : ℤ := M - b S023
      have ht1 : L1 + t ≤ b {a} := by dsimp only [L1, Dsum] at *; linarith
      have ht2 : L2 + t ≤ b S012 - K := by dsimp only [L2, Dsum] at *; linarith
      obtain ⟨hxr, _⟩ := hface_real (L1 + t) L2 (by dsimp only [L1]; linarith) ht1 le_rfl (by dsimp only [L2]; linarith)
      obtain ⟨hyr, _⟩ := hface_real L1 (L2 + t) (by dsimp only [L1]; linarith) (by linarith) (by dsimp only [L2]; linarith) (by rw [← hK_eq]; exact ht2)
      let x : Fin 4 → ℤ := fun h =>
        if h = a then L1 + t else if h = a + 1 then L2 else if h = a + 2 then b S02 - (L1 + t) else M - b S02 - L2
      let y : Fin 4 → ℤ := fun h =>
        if h = a then L1 else if h = a + 1 then L2 + t else if h = a + 2 then b S02 - L1 else M - b S02 - (L2 + t)
      have hx0 : x a = L1 + t := by simp [x]
      have hx1 : x (a + 1) = L2 := by simp [x, hd.1.symm]
      have hx2 : x (a + 2) = K - L1 - t := by simp [x, hd.2.1.symm, hd.2.2.2.1.symm, ← hK_eq]; ring
      have hx3 : x (a + 3) = M - K - L2 := by simp [x, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, ← hK_eq]
      have hy0 : y a = L1 := by simp [y]
      have hy1 : y (a + 1) = L2 + t := by simp [y, hd.1.symm]
      have hy2 : y (a + 2) = K - L1 := by simp [y, hd.2.1.symm, hd.2.2.2.1.symm, ← hK_eq]
      have hy3 : y (a + 3) = M - K - L2 - t := by simp [y, hd.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm, ← hK_eq]; ring
      refine ⟨x, y, hxr, hyr, by dsimp only [Dsum]; rw [hx0, hx2]; ring, by dsimp only [Dsum]; rw [hy0, hy2]; ring, ?_, ?_, ?_, ?_⟩
      · intro h
        rcases fin4_cases_shift a h with heq | heq | heq | heq
        · rw [heq]; simp [hx0, hy0]
        · rw [heq]; simp [hd.1.symm, hd.2.2.2.2.1, hx1, hy1]
        · rw [heq]; simp [hd.2.1.symm, hd.2.2.2.2.2, hx2, hy2]
        · rw [heq]; simp [hx3, hy3]
      · rw [hbal_iff, fin4_sum _ a]
        have hz0 : (if a = a ∨ a = a + 1 then x a else y a) = x a := by simp
        have hz1 : (if a + 1 = a ∨ a + 1 = a + 1 then x (a + 1) else y (a + 1)) = x (a + 1) := by simp
        have hz2 : (if a + 2 = a ∨ a + 2 = a + 1 then x (a + 2) else y (a + 2)) = y (a + 2) := by
          simp [hd.2.1.symm, hd.2.2.2.1.symm]
        have hz3 : (if a + 3 = a ∨ a + 3 = a + 1 then x (a + 3) else y (a + 3)) = y (a + 3) := by
          simp [hd.2.2.1.symm, hd.2.2.2.2.1.symm]
        linarith
      · dsimp only [Dsum]
        have hz0 : (if a = a ∨ a = a + 1 then x a else y a) = x a := by simp
        have hz2 : (if a + 2 = a ∨ a + 2 = a + 1 then x (a + 2) else y (a + 2)) = y (a + 2) := by
          simp [hd.2.1.symm, hd.2.2.2.1.symm]
        rw [hz0, hz2]; linarith
      · intro h pair
        have hz_eq0 : (if a = a ∨ a = a + 1 then x a else y a) = x a := by simp
        have hz_eq1 : (if a + 1 = a ∨ a + 1 = a + 1 then x (a + 1) else y (a + 1)) = x (a + 1) := by simp
        have hz_eq2 : (if a + 2 = a ∨ a + 2 = a + 1 then x (a + 2) else y (a + 2)) = y (a + 2) := by
          simp [hd.2.1.symm, hd.2.2.2.1.symm]
        have hz_eq3 : (if a + 3 = a ∨ a + 3 = a + 1 then x (a + 3) else y (a + 3)) = y (a + 3) := by
          simp [hd.2.2.1.symm, hd.2.2.2.2.1.symm]
        have hsucc : a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a + 3 ∧ a + 3 + 1 = a := by
          fin_cases a <;> decide
        cases pair
        · simp only [obs4, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ⟨min_le_left _ _, le_max_left _ _⟩
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
        · simp only [obs4, ↓reduceIte]
          rcases fin4_cases_shift a h with heq | heq | heq | heq
          · rw [heq, hz_eq0, hz_eq1]; exact ⟨min_le_left _ _, le_max_left _ _⟩
          · rw [heq, hsucc.1, hz_eq1, hz_eq2, hx1, hx2, hy1, hy2]
            exact ⟨le_trans (min_le_left _ _) (by omega), le_trans (by omega) (le_max_right _ _)⟩
          · rw [heq, hsucc.2.1, hz_eq2, hz_eq3]; exact ⟨min_le_right _ _, le_max_right _ _⟩
          · rw [heq, hsucc.2.2, hz_eq3, hz_eq0, hx3, hx0, hy3, hy0]
            exact ⟨le_trans (min_le_right _ _) (by omega), le_trans (by omega) (le_max_left _ _)⟩
    · rintro ⟨x, y, hxr, hyr, _, _, _, hzbal, hzD, hzpb⟩
      refine ⟨fun h => if h = a ∨ h = a + 1 then x h else y h, hzbal, by linarith, fun h pair => ?_⟩
      obtain ⟨hmin, hmax⟩ := hzpb h pair
      by_cases hle : obs4 x h pair ≤ obs4 y h pair
      · refine ⟨x, y, hxr, hyr, ?_, ?_⟩
        · rwa [min_eq_left hle] at hmin
        · rwa [max_eq_right hle] at hmax
      · refine ⟨y, x, hyr, hxr, ?_, ?_⟩
        · rwa [min_eq_right (le_of_not_ge hle)] at hmin
        · rwa [max_eq_left (le_of_not_ge hle)] at hmax
  · intro x y z hxr hyr hzbal hzD hzpb h
    have hxD : x a + x (a + 2) ≤ K := hmaxK x hxr
    have hyD : y a + y (a + 2) ≤ K := hmaxK y hyr
    have hxsum : x a + x (a + 1) + x (a + 2) + x (a + 3) = M := by
      have := ((hreal_b x).mp hxr).1; rw [fin4_sum x a] at this; exact this
    have hysum : y a + y (a + 1) + y (a + 2) + y (a + 3) = M := by
      have := ((hreal_b y).mp hyr).1; rw [fin4_sum y a] at this; exact this
    have hzsum : z a + z (a + 1) + z (a + 2) + z (a + 3) = M := by
      have := (hbal_iff z).mp hzbal; rw [fin4_sum z a] at this; exact this
    have hb0' := hzpb a false
    have hb1' := hzpb (a + 1) false
    have hb2' := hzpb (a + 2) false
    have hb3' := hzpb (a + 3) false
    simp only [obs4, Bool.false_eq_true, ↓reduceIte, min_le_iff, le_max_iff] at hb0' hb1' hb2' hb3'
    dsimp only [Dsum] at hzD
    rcases fin4_cases_shift a h with heq | heq | heq | heq
    · rw [heq, le_abs]; omega
    · rw [heq, le_abs]; omega
    · rw [heq, le_abs]; omega
    · rw [heq, le_abs]; omega


def order4 : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun a :=
    if a = 0 then (0, 0)
    else if a = 1 then (1, 0)
    else if a = 2 then (1, 1)
    else (0, 1)
  invFun g :=
    if g.1 = 0 ∧ g.2 = 0 then 0
    else if g.1 = 1 ∧ g.2 = 0 then 1
    else if g.1 = 1 ∧ g.2 = 1 then 2
    else 3
  left_inv a := by fin_cases a <;> decide
  right_inv g := by rcases g with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

lemma order4_loc (b l : ℕ) (a : Fin 4) :
    ((order4 a).1.val * (b + l) + b, (order4 a).2.val * (b + l) + b) =
    ((if a = 1 ∨ a = 2 then (b + l) + b else b), (if a = 2 ∨ a = 3 then (b + l) + b else b)) := by
  fin_cases a <;> simp [order4]

lemma main_proof_2306 (b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l)
    (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < 2 * (b + l) + b, rim i 0 ≠ rim (i + 1) 0 ∧ rim i (2 * (b + l) + b) ≠ rim (i + 1) (2 * (b + l) + b) ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim (2 * (b + l) + b) i ≠ rim (2 * (b + l) + b) (i + 1))
    (m : ℕ) (hm : 0 < m) (a : Fin 4) (K t : ℤ) (ht : 0 < t) :
    let p := b + l
    let D := 2 * p + b
    let F := Fin 4
    let loc := fun h : F => ((order4 h).1.val * p + b, (order4 h).2.val * p + b)
    let C := ℕ → ℕ → Fin 3
    let sign := rimSteps3 rim D
    let total := around3 rim 0 0 D
    let realises := fun (k : ℕ) (z : F → ℤ) =>
      let d := k * D
      let mesh := fun (x y : ℕ) => x % (k * p) ≤ k * b ∨ y % (k * p) ≤ k * b
      ∃ f : C, (∀ x ≤ d, ∀ y ≤ d, mesh x y →
        (x < d → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
        (y < d → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
        f 0 0 = rim 0 0 ∧ (∀ e i, i < d → rimSteps3 f d e i = sign e (i / k)) ∧
        ∀ h : F, around3 f (k * (loc h).1) (k * (loc h).2) (k * l) = 6 * z h
    let k := 3 * m
    let Dsum := fun z : F → ℤ => z a + z (a + 2)
    let balanced := fun z : F → ℤ => 6 * (∑ h, z h) = (k : ℤ) * total
    let pairBounds := fun (x y z : F → ℤ) => ∀ h pair,
      min (obs4 x h pair) (obs4 y h pair) ≤ obs4 z h pair ∧
      obs4 z h pair ≤ max (obs4 x h pair) (obs4 y h pair)
    (∃ x, realises k x ∧ Dsum x = K) → (∀ x, realises k x → Dsum x ≤ K) →
    ((∃ z, balanced z ∧ K + t ≤ Dsum z ∧ ∀ h pair, ∃ x y,
      realises k x ∧ realises k y ∧ obs4 x h pair ≤ obs4 z h pair ∧ obs4 z h pair ≤ obs4 y h pair) ↔
     ∃ x y, realises k x ∧ realises k y ∧ Dsum x = K ∧ Dsum y = K ∧
       (∀ h, x h - y h = if h = a ∨ h = a + 3 then t else -t) ∧
       let z := fun h => if h = a ∨ h = a + 1 then x h else y h
       balanced z ∧ Dsum z = K + t ∧ pairBounds x y z) ∧
    (∀ x y z, realises k x → realises k y → balanced z → K + t ≤ Dsum z →
      pairBounds x y z → ∀ h, t ≤ |x h - y h|) := by
  intro p D F loc C sign total realises k Dsum balanced pairBounds hexK hmaxK
  have hs : (2 : ℕ) ≤ 2 := le_rfl
  have hD : 0 < D := by dsimp only [D, p]; omega
  have hsign_pm : ∀ dir i, i < 2 * (b + l) + b → sign dir i = 1 ∨ sign dir i = -1 :=
    fun dir i _ => rimSteps3_pm1 rim D dir i
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ h : F,
    ∀ x < l, ∀ y < l, ((loc h).1 + x, (loc h).2 + y) ∈ U ↔ loc h ∈ U
  let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun h : F => loc h ∈ U)
  have htot_sum : total = ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
    dsimp only [total]
    unfold around3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sign, rimSteps3_0, rimSteps3_1, rimSteps3_2, rimSteps3_3, Nat.zero_add]
    ring
  have hcharge_cells : charge3 D sign cells = total := by
    rw [charge3_cells D hD sign, htot_sum]
  have hev_tot : (2 : ℤ) ∣ total := by
    rw [← hcharge_cells]
    exact even_charge3 D hD sign hsign_pm cells (Finset.Subset.refl _)
  obtain ⟨T, hT⟩ := hev_tot
  rcases S2184.main_proof 2 b l hs hb hl sign hsign_pm with ⟨Agrid, hAgrid⟩
  let A : Finset F → ℤ := fun S => Agrid (S.image order4)
  have hcharge_std1 : ∀ U, S2184.chargeStd D 1 sign U = charge3 D sign U := by
    intro U
    unfold S2184.chargeStd charge3 S2184.crossedStd crossed3
    simp only [one_mul, Nat.div_one, decide_eq_decide]
  have hreg_iff : ∀ W, (W ⊆ (Finset.range (1 * D)) ×ˢ (Finset.range (1 * D)) ∧
      ∀ g : Fin 2 × Fin 2, ∀ x < 1 * l, ∀ y < 1 * l,
        ((1 * (g.1.val * p + b)) + x, (1 * (g.2.val * p + b)) + y) ∈ W ↔
          (1 * (g.1.val * p + b), 1 * (g.2.val * p + b)) ∈ W) ↔ region W := by
    intro W
    simp only [one_mul, region, cells, loc]
    constructor
    · rintro ⟨hsub, hall⟩; exact ⟨hsub, fun h x hx y hy => hall (order4 h) x hx y hy⟩
    · rintro ⟨hsub, hall⟩
      refine ⟨hsub, fun g x hx y hy => ?_⟩
      have h := hall (order4.symm g) x hx y hy
      simpa [Equiv.apply_symm_apply] using h
  have hhol_iff : ∀ (S : Finset F) (W : Finset (ℕ × ℕ)),
      (Finset.univ.filter (fun g : Fin 2 × Fin 2 =>
        (1 * (g.1.val * p + b), 1 * (g.2.val * p + b)) ∈ W) = S.image order4) ↔ holes W = S := by
    intro S W
    simp only [one_mul, holes, loc]
    constructor
    · intro h; ext h0
      have ha : order4 h0 ∈ Finset.univ.filter (fun g : Fin 2 × Fin 2 =>
          (g.1.val * p + b, g.2.val * p + b) ∈ W) ↔ order4 h0 ∈ S.image order4 := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at ha ⊢
      constructor
      · intro hm; rcases ha.mp hm with ⟨b0, hbS, hbe⟩; rw [← order4.injective hbe]; exact hbS
      · intro haS; exact ha.mpr ⟨h0, haS, rfl⟩
    · intro h; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hm
        refine ⟨order4.symm g, ?_, order4.apply_symm_apply g⟩
        rw [← h]; simp [Equiv.apply_symm_apply, hm]
      · rintro ⟨h0, haS, rfl⟩
        rw [← h] at haS; simp at haS; exact haS
  have hA : ∀ S : Finset F, ∃ U, region U ∧ holes U = S ∧ charge3 D sign U = A S ∧
      ∀ V, region V → holes V = S → A S ≤ charge3 D sign V := by
    intro S
    obtain ⟨U, hUreg, hUhol, hUch, hUmin⟩ := hAgrid 1 (by omega) (S.image order4)
    refine ⟨U, (hreg_iff U).mp hUreg, (hhol_iff S U).mp hUhol, ?_, fun V hVreg hVhol => ?_⟩
    · rw [← hcharge_std1 U, hUch]; simp [A]
    · have hle := hUmin V ((hreg_iff V).mpr hVreg) ((hhol_iff S V).mpr hVhol)
      rw [hcharge_std1 V] at hle; simpa [A] using hle
  have hev_A : ∀ S, (2 : ℤ) ∣ A S := by
    intro S
    obtain ⟨U, hUreg, _, hUch, _⟩ := hA S
    rw [← hUch]
    exact even_charge3 D hD sign hsign_pm U hUreg.1
  let B : Finset F → ℤ := fun S => A S / 2
  have hAB : ∀ S, A S = 2 * B S := by
    intro S; rcases hev_A S with ⟨q, hq⟩; dsimp only [B]; omega
  have hBsub : ∀ X Y, B (X ∪ Y) + B (X ∩ Y) ≤ B X + B Y := by
    intro X Y
    obtain ⟨U, hUreg, hUhol, hUch, _⟩ := hA X
    obtain ⟨V, hVreg, hVhol, hVch, _⟩ := hA Y
    have hUVreg : region (U ∪ V) := by
      refine ⟨Finset.union_subset hUreg.1 hVreg.1, fun h x hx y hy => ?_⟩
      simp only [Finset.mem_union, hUreg.2 h x hx y hy, hVreg.2 h x hx y hy]
    have hUVhol : holes (U ∪ V) = X ∪ Y := by
      ext h; simp only [holes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hUhol, ← hVhol]; simp [holes]
    have hUVireg : region (U ∩ V) := by
      refine ⟨Finset.Subset.trans Finset.inter_subset_left hUreg.1, fun h x hx y hy => ?_⟩
      simp only [Finset.mem_inter, hUreg.2 h x hx y hy, hVreg.2 h x hx y hy]
    have hUVihol : holes (U ∩ V) = X ∩ Y := by
      ext h; simp only [holes, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hUhol, ← hVhol]; simp [holes]
    obtain ⟨_, _, _, _, h1min⟩ := hA (X ∪ Y)
    obtain ⟨_, _, _, _, h2min⟩ := hA (X ∩ Y)
    have h1 := h1min (U ∪ V) hUVreg hUVhol
    have h2 := h2min (U ∩ V) hUVireg hUVihol
    have hsm := charge3_submod D sign U V
    have hA1 := hAB (X ∪ Y); have hA2 := hAB (X ∩ Y); have hA3 := hAB X; have hA4 := hAB Y
    linarith
  have hA0 : A ∅ ≤ 0 := by
    have hreg0 : region ∅ := ⟨Finset.empty_subset _, fun _ _ _ _ _ => by simp⟩
    have hhol0 : holes ∅ = ∅ := by ext h; simp [holes]
    obtain ⟨_, _, _, _, hmin0⟩ := hA ∅
    have hle := hmin0 ∅ hreg0 hhol0
    rw [charge3_empty] at hle; exact hle
  have hAu : A Finset.univ ≤ total := by
    have hloc_in : ∀ h : F, ∀ x < l, ∀ y < l, ((loc h).1 + x, (loc h).2 + y) ∈ cells := by
      intro h x hx y hy
      have h1 : ((order4 h).1.val + 1) * p ≤ 2 * p := Nat.mul_le_mul_right p (order4 h).1.isLt
      have h2 : ((order4 h).2.val + 1) * p ≤ 2 * p := Nat.mul_le_mul_right p (order4 h).2.isLt
      simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p] at h1 h2 hx hy ⊢
      constructor <;> nlinarith
    have hloc0_in : ∀ h : F, loc h ∈ cells := fun h => by
      have := hloc_in h 0 (by omega) 0 (by omega)
      simpa using this
    have hregU : region cells := ⟨Finset.Subset.refl _, fun h x hx y hy => by
      simp [hloc_in h x hx y hy, hloc0_in h]⟩
    have hholU : holes cells = Finset.univ := by
      ext h; simp [holes, hloc0_in h]
    obtain ⟨_, _, _, _, hminU⟩ := hA Finset.univ
    have hle := hminU cells hregU hholU
    rw [hcharge_cells] at hle; exact hle
  have hreal : ∀ k0 > 0, ∀ z : F → ℤ, realises k0 z ↔
      6 * (∑ h : F, z h) = (k0 : ℤ) * total ∧
      ∀ S : Finset F, 6 * (∑ h ∈ S, z h) ≤ (k0 : ℤ) * A S := by
    intro k0 hk0 z
    obtain ⟨hrk_prop, hrk_00, hrk_st, hrk_tot⟩ := rimK_props D k0 hD hk0 rim hrim
    let rk := rimK D k0 (rim 0 0) sign
    have hd_eq : 2 * (k0 * b + k0 * l) + k0 * b = k0 * D := by dsimp only [D, p]; ring
    have hp_eq : k0 * b + k0 * l = k0 * p := by dsimp only [p]; ring
    have hloc_eq : ∀ g : Fin 2 × Fin 2,
        (g.1.val * (k0 * b + k0 * l) + k0 * b, g.2.val * (k0 * b + k0 * l) + k0 * b) =
        (k0 * (g.1.val * p + b), k0 * (g.2.val * p + b)) := by
      intro g; dsimp only [p]; ext <;> ring
    have hrk_2130 : ∀ i < 2 * (k0 * b + k0 * l) + k0 * b,
        rk i 0 ≠ rk (i + 1) 0 ∧ rk i (2 * (k0 * b + k0 * l) + k0 * b) ≠ rk (i + 1) (2 * (k0 * b + k0 * l) + k0 * b) ∧
        rk 0 i ≠ rk 0 (i + 1) ∧ rk (2 * (k0 * b + k0 * l) + k0 * b) i ≠ rk (2 * (k0 * b + k0 * l) + k0 * b) (i + 1) := by
      intro i hi; rw [hd_eq] at hi ⊢; exact hrk_prop i hi
    refine Exists.elim (S2130.main_proof 2 (k0 * b) (k0 * l) hs (Nat.mul_pos hk0 hb) (by nlinarith) rk hrk_2130) ?_
    rintro pick ⟨hpick, hreal2130⟩
    have hcharge2130_eq : ∀ U : Finset (ℕ × ℕ),
        (∑ v ∈ Finset.range (2 * (k0 * b + k0 * l) + k0 * b) ×ˢ Finset.range (2 * (k0 * b + k0 * l) + k0 * b),
          ((@ite ℤ (v.1 + 1 < 2 * (k0 * b + k0 * l) + k0 * b) (Classical.propDecidable _)
              (@ite ℤ (v ∈ U ↔ (v.1 + 1, v.2) ∈ U) (Classical.propDecidable _) 0 1) 0) +
           (@ite ℤ (v.2 + 1 < 2 * (k0 * b + k0 * l) + k0 * b) (Classical.propDecidable _)
              (@ite ℤ (v ∈ U ↔ (v.1, v.2 + 1) ∈ U) (Classical.propDecidable _) 0 1) 0))) +
        ∑ i ∈ Finset.range (2 * (k0 * b + k0 * l) + k0 * b),
          ((@ite ℤ ((i, 0) ∈ U) (Classical.propDecidable _)
              (@ite ℤ (((rk i 0).val + 1) % 3 = (rk (i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) 0) +
           (@ite ℤ ((2 * (k0 * b + k0 * l) + k0 * b - 1, i) ∈ U) (Classical.propDecidable _)
              (@ite ℤ (((rk (2 * (k0 * b + k0 * l) + k0 * b) i).val + 1) % 3 = (rk (2 * (k0 * b + k0 * l) + k0 * b) (i + 1)).val)
                (Classical.propDecidable _) 1 (-1)) 0) -
           (@ite ℤ ((i, 2 * (k0 * b + k0 * l) + k0 * b - 1) ∈ U) (Classical.propDecidable _)
              (@ite ℤ (((rk i (2 * (k0 * b + k0 * l) + k0 * b)).val + 1) % 3 = (rk (i + 1) (2 * (k0 * b + k0 * l) + k0 * b)).val)
                (Classical.propDecidable _) 1 (-1)) 0) -
           (@ite ℤ ((0, i) ∈ U) (Classical.propDecidable _)
              (@ite ℤ (((rk 0 i).val + 1) % 3 = (rk 0 (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0)) =
        S2184.chargeStd D k0 sign U := by
      intro U
      unfold S2184.chargeStd
      simp only [hd_eq]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        · rw [S2184.ite_congr_inst _ inferInstance]
          congr 1
          rw [S2184.ite_congr_inst _ inferInstance]
          exact S2184.crossedStd_eq U v (v.1 + 1, v.2)
        · rw [S2184.ite_congr_inst _ inferInstance]
          congr 1
          rw [S2184.ite_congr_inst _ inferInstance]
          exact S2184.crossedStd_eq U v (v.1, v.2 + 1)
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hs0 : dx3 rk i 0 = sign 0 (i / k0) := by rw [← rimSteps3_0 rk (k0 * D) i]; exact hrk_st 0 i hi
        have hs1 : dy3 rk (k0 * D) i = sign 1 (i / k0) := by rw [← rimSteps3_1 rk (k0 * D) i]; exact hrk_st 1 i hi
        have hs2 : -(dx3 rk i (k0 * D)) = sign 2 (i / k0) := by rw [← rimSteps3_2 rk (k0 * D) i]; exact hrk_st 2 i hi
        have hs3 : -(dy3 rk 0 i) = sign 3 (i / k0) := by rw [← rimSteps3_3 rk (k0 * D) i]; exact hrk_st 3 i hi
        simp only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
        have he0 : (if ((rk i 0).val + 1) % 3 = (rk (i + 1) 0).val then (1 : ℤ) else -1) = sign 0 (i / k0) := hs0
        have he1 : (if ((rk (k0 * D) i).val + 1) % 3 = (rk (k0 * D) (i + 1)).val then (1 : ℤ) else -1) = sign 1 (i / k0) := hs1
        have he2 : -(if ((rk i (k0 * D)).val + 1) % 3 = (rk (i + 1) (k0 * D)).val then (1 : ℤ) else -1) = sign 2 (i / k0) := hs2
        have he3 : -(if ((rk 0 i).val + 1) % 3 = (rk 0 (i + 1)).val then (1 : ℤ) else -1) = sign 3 (i / k0) := hs3
        rw [he0, he1]
        by_cases c1 : (i, k0 * D - 1) ∈ U <;> by_cases c2 : (0, i) ∈ U <;>
          simp only [c1, c2, ↓reduceIte] <;> linarith
    have hpick_eq : ∀ S' : Finset (Fin 2 × Fin 2), S2184.chargeStd D k0 sign (pick S') = (k0 : ℤ) * Agrid S' := by
      intro S'
      obtain ⟨U1, hU1reg, hU1hol, hU1ch, hU1min⟩ := hAgrid k0 hk0 S'
      obtain ⟨hpreg, hphol, hpmin⟩ := hpick S'
      have hhol_eq : ∀ W : Finset (ℕ × ℕ),
          @Finset.filter (Fin 2 × Fin 2)
            (fun g => (g.1.val * (k0 * b + k0 * l) + k0 * b, g.2.val * (k0 * b + k0 * l) + k0 * b) ∈ W)
            (fun _ => Classical.propDecidable _) (@Finset.univ (Fin 2 × Fin 2) _) =
          Finset.univ.filter (fun g : Fin 2 × Fin 2 => (k0 * (g.1.val * p + b), k0 * (g.2.val * p + b)) ∈ W) := fun W =>
        S2184.filter_univ_eq _ _ _ _ _ _ (fun g => by rw [hloc_eq g])
      have hreg_eq : ∀ W : Finset (ℕ × ℕ),
          (W ⊆ Finset.range (2 * (k0 * b + k0 * l) + k0 * b) ×ˢ Finset.range (2 * (k0 * b + k0 * l) + k0 * b) ∧
            ∀ g : Fin 2 × Fin 2, ∀ x < k0 * l, ∀ y < k0 * l,
              ((g.1.val * (k0 * b + k0 * l) + k0 * b) + x, (g.2.val * (k0 * b + k0 * l) + k0 * b) + y) ∈ W ↔
              (g.1.val * (k0 * b + k0 * l) + k0 * b, g.2.val * (k0 * b + k0 * l) + k0 * b) ∈ W) ↔
          (W ⊆ Finset.range (k0 * D) ×ˢ Finset.range (k0 * D) ∧
            ∀ g : Fin 2 × Fin 2, ∀ x < k0 * l, ∀ y < k0 * l,
              (k0 * (g.1.val * p + b) + x, k0 * (g.2.val * p + b) + y) ∈ W ↔
              (k0 * (g.1.val * p + b), k0 * (g.2.val * p + b)) ∈ W) := by
        intro W
        simp only [hd_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun g x hx y hy => ?_⟩
          have h := h2 g x hx y hy
          have ha := hloc_eq g
          simp only [Prod.mk.injEq] at ha
          simpa [ha.1, ha.2] using h
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun g x hx y hy => ?_⟩
          have h := h2 g x hx y hy
          have ha := hloc_eq g
          simp only [Prod.mk.injEq] at ha
          simpa [ha.1, ha.2] using h
      have h1 := hU1min (pick S') ((hreg_eq (pick S')).mp hpreg) ((hhol_eq (pick S')).symm.trans hphol)
      have h2 := hpmin U1 ((hreg_eq U1).mpr hU1reg) ((hhol_eq U1).trans hU1hol)
      dsimp only at h2
      rw [hcharge2130_eq (pick S'), hcharge2130_eq U1, hU1ch] at h2
      linarith
    let z' : (Fin 2 × Fin 2) → ℤ := fun g => z (order4.symm g)
    have hreal_iff_2130 : realises k0 z ↔
        (6 * ∑ g : Fin 2 × Fin 2, z' g) =
          (∑ i ∈ Finset.range (2 * (k0 * b + k0 * l) + k0 * b),
            ((@ite ℤ (((rk (0 + i) 0).val + 1) % 3 = (rk (0 + i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) +
             (@ite ℤ (((rk (0 + (2 * (k0 * b + k0 * l) + k0 * b)) (0 + i)).val + 1) % 3 =
                (rk (0 + (2 * (k0 * b + k0 * l) + k0 * b)) (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((rk (0 + i) (0 + (2 * (k0 * b + k0 * l) + k0 * b))).val + 1) % 3 =
                (rk (0 + i + 1) (0 + (2 * (k0 * b + k0 * l) + k0 * b))).val) (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((rk 0 (0 + i)).val + 1) % 3 = (rk 0 (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) ∧
        ∀ S' : Finset (Fin 2 × Fin 2), 6 * ∑ g ∈ S', z' g ≤ S2184.chargeStd D k0 sign (pick S') := by
      have hr := hreal2130 z'
      have hreal_eq : realises k0 z ↔
          ∃ f : C,
            (∀ x ≤ 2 * (k0 * b + k0 * l) + k0 * b, ∀ y ≤ 2 * (k0 * b + k0 * l) + k0 * b,
              (x % (k0 * b + k0 * l) ≤ k0 * b ∨ y % (k0 * b + k0 * l) ≤ k0 * b) →
              (x < 2 * (k0 * b + k0 * l) + k0 * b →
                ((x + 1) % (k0 * b + k0 * l) ≤ k0 * b ∨ y % (k0 * b + k0 * l) ≤ k0 * b) → f x y ≠ f (x + 1) y) ∧
              (y < 2 * (k0 * b + k0 * l) + k0 * b →
                (x % (k0 * b + k0 * l) ≤ k0 * b ∨ (y + 1) % (k0 * b + k0 * l) ≤ k0 * b) → f x y ≠ f x (y + 1))) ∧
            (∀ i ≤ 2 * (k0 * b + k0 * l) + k0 * b,
              f i 0 = rk i 0 ∧ f i (2 * (k0 * b + k0 * l) + k0 * b) = rk i (2 * (k0 * b + k0 * l) + k0 * b) ∧
              f 0 i = rk 0 i ∧ f (2 * (k0 * b + k0 * l) + k0 * b) i = rk (2 * (k0 * b + k0 * l) + k0 * b) i) ∧
            ∀ g : Fin 2 × Fin 2,
              (∑ i ∈ Finset.range (k0 * l),
                ((@ite ℤ (((f (g.1.val * (k0 * b + k0 * l) + k0 * b + i) (g.2.val * (k0 * b + k0 * l) + k0 * b)).val + 1) % 3 =
                    (f (g.1.val * (k0 * b + k0 * l) + k0 * b + i + 1) (g.2.val * (k0 * b + k0 * l) + k0 * b)).val)
                    (Classical.propDecidable _) 1 (-1)) +
                 (@ite ℤ (((f (g.1.val * (k0 * b + k0 * l) + k0 * b + k0 * l) (g.2.val * (k0 * b + k0 * l) + k0 * b + i)).val + 1) % 3 =
                    (f (g.1.val * (k0 * b + k0 * l) + k0 * b + k0 * l) (g.2.val * (k0 * b + k0 * l) + k0 * b + i + 1)).val)
                    (Classical.propDecidable _) 1 (-1)) -
                 (@ite ℤ (((f (g.1.val * (k0 * b + k0 * l) + k0 * b + i) (g.2.val * (k0 * b + k0 * l) + k0 * b + k0 * l)).val + 1) % 3 =
                    (f (g.1.val * (k0 * b + k0 * l) + k0 * b + i + 1) (g.2.val * (k0 * b + k0 * l) + k0 * b + k0 * l)).val)
                    (Classical.propDecidable _) 1 (-1)) -
                 (@ite ℤ (((f (g.1.val * (k0 * b + k0 * l) + k0 * b) (g.2.val * (k0 * b + k0 * l) + k0 * b + i)).val + 1) % 3 =
                    (f (g.1.val * (k0 * b + k0 * l) + k0 * b) (g.2.val * (k0 * b + k0 * l) + k0 * b + i + 1)).val)
                    (Classical.propDecidable _) 1 (-1)))) = 6 * z' g := by
        dsimp only [realises]
        simp only [hd_eq]
        simp only [hp_eq]
        have hrim_mesh : ∀ f : C,
            (∀ x ≤ k0 * D, ∀ y ≤ k0 * D, (x % (k0 * p) ≤ k0 * b ∨ y % (k0 * p) ≤ k0 * b) →
              (x < k0 * D → ((x + 1) % (k0 * p) ≤ k0 * b ∨ y % (k0 * p) ≤ k0 * b) → f x y ≠ f (x + 1) y) ∧
              (y < k0 * D → (x % (k0 * p) ≤ k0 * b ∨ (y + 1) % (k0 * p) ≤ k0 * b) → f x y ≠ f x (y + 1))) →
            ∀ i < k0 * D, f i 0 ≠ f (i + 1) 0 ∧ f i (k0 * D) ≠ f (i + 1) (k0 * D) ∧
              f 0 i ≠ f 0 (i + 1) ∧ f (k0 * D) i ≠ f (k0 * D) (i + 1) := by
          intro f hf i hi
          have h0m : 0 % (k0 * p) ≤ k0 * b := by simp
          have hdm : (k0 * D) % (k0 * p) ≤ k0 * b := by
            have h1 : k0 * D = k0 * b + (k0 * p) * 2 := by dsimp only [D, p]; ring
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by dsimp only [p]; nlinarith)]
          refine ⟨(hf i (le_of_lt hi) 0 (Nat.zero_le _) (Or.inr h0m)).1 hi (Or.inr h0m),
            (hf i (le_of_lt hi) (k0 * D) le_rfl (Or.inr hdm)).1 hi (Or.inr hdm),
            (hf 0 (Nat.zero_le _) i (le_of_lt hi) (Or.inl h0m)).2 hi (Or.inl h0m),
            (hf (k0 * D) le_rfl i (le_of_lt hi) (Or.inl hdm)).2 hi (Or.inl hdm)⟩
        have har_eq : ∀ f h0,
            around3 f (k0 * (loc h0).1) (k0 * (loc h0).2) (k0 * l) =
            ∑ i ∈ Finset.range (k0 * l),
              ((@ite ℤ (((f ((order4 h0).1.val * (k0 * p) + k0 * b + i) ((order4 h0).2.val * (k0 * p) + k0 * b)).val + 1) % 3 =
                  (f ((order4 h0).1.val * (k0 * p) + k0 * b + i + 1) ((order4 h0).2.val * (k0 * p) + k0 * b)).val)
                  (Classical.propDecidable _) 1 (-1)) +
               (@ite ℤ (((f ((order4 h0).1.val * (k0 * p) + k0 * b + k0 * l) ((order4 h0).2.val * (k0 * p) + k0 * b + i)).val + 1) % 3 =
                  (f ((order4 h0).1.val * (k0 * p) + k0 * b + k0 * l) ((order4 h0).2.val * (k0 * p) + k0 * b + i + 1)).val)
                  (Classical.propDecidable _) 1 (-1)) -
               (@ite ℤ (((f ((order4 h0).1.val * (k0 * p) + k0 * b + i) ((order4 h0).2.val * (k0 * p) + k0 * b + k0 * l)).val + 1) % 3 =
                  (f ((order4 h0).1.val * (k0 * p) + k0 * b + i + 1) ((order4 h0).2.val * (k0 * p) + k0 * b + k0 * l)).val)
                  (Classical.propDecidable _) 1 (-1)) -
               (@ite ℤ (((f ((order4 h0).1.val * (k0 * p) + k0 * b) ((order4 h0).2.val * (k0 * p) + k0 * b + i)).val + 1) % 3 =
                  (f ((order4 h0).1.val * (k0 * p) + k0 * b) ((order4 h0).2.val * (k0 * p) + k0 * b + i + 1)).val)
                  (Classical.propDecidable _) 1 (-1))) := by
          intro f h0
          unfold around3 dx3 dy3 step3
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : k0 * (loc h0).1 = (order4 h0).1.val * (k0 * p) + k0 * b := by dsimp only [loc]; ring
          have h2 : k0 * (loc h0).2 = (order4 h0).2.val * (k0 * p) + k0 * b := by dsimp only [loc]; ring
          simp only [h1, h2, S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
        constructor
        · rintro ⟨f, hfleg, hf00, hfst, hfa⟩
          refine ⟨f, hfleg, ?_, ?_⟩
          · exact (rim_eq_iff_steps (k0 * D) f rk (hrim_mesh f hfleg) hrk_prop).mp
              ⟨hf00.trans hrk_00.symm, fun e i hi => (hfst e i hi).trans (hrk_st e i hi).symm⟩
          · intro g
            have h := hfa (order4.symm g)
            rw [har_eq f (order4.symm g), Equiv.apply_symm_apply] at h
            simpa only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance] using h
        · rintro ⟨f, hfleg, hfrim, hfg⟩
          obtain ⟨hf00, hfst⟩ := (rim_eq_iff_steps (k0 * D) f rk (hrim_mesh f hfleg) hrk_prop).mpr hfrim
          refine ⟨f, hfleg, hf00.trans hrk_00, fun e i hi => (hfst e i hi).trans (hrk_st e i hi), ?_⟩
          intro h0
          have h := hfg (order4 h0)
          dsimp only [z'] at h
          rw [Equiv.symm_apply_apply] at h
          rw [har_eq f h0]
          simpa only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance] using h
      dsimp only at hr
      rw [hreal_eq, hr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun S' => ?_⟩
        rw [← hcharge2130_eq (pick S')]
        exact h2 S'
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun S' => ?_⟩
        rw [hcharge2130_eq (pick S')]
        exact h2 S'
    rw [hreal_iff_2130]
    have hsum_z' : ∑ g : Fin 2 × Fin 2, z' g = ∑ h : F, z h :=
      Fintype.sum_equiv order4.symm z' z (fun _ => rfl)
    have har_rk_eq :
        (∑ i ∈ Finset.range (2 * (k0 * b + k0 * l) + k0 * b),
          ((@ite ℤ (((rk (0 + i) 0).val + 1) % 3 = (rk (0 + i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) +
           (@ite ℤ (((rk (0 + (2 * (k0 * b + k0 * l) + k0 * b)) (0 + i)).val + 1) % 3 =
              (rk (0 + (2 * (k0 * b + k0 * l) + k0 * b)) (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
           (@ite ℤ (((rk (0 + i) (0 + (2 * (k0 * b + k0 * l) + k0 * b))).val + 1) % 3 =
              (rk (0 + i + 1) (0 + (2 * (k0 * b + k0 * l) + k0 * b))).val) (Classical.propDecidable _) 1 (-1)) -
           (@ite ℤ (((rk 0 (0 + i)).val + 1) % 3 = (rk 0 (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) =
        (k0 : ℤ) * total := by
      rw [← hrk_tot]
      unfold around3 dx3 dy3 step3
      dsimp only [rk, sign]
      simp only [hd_eq, Nat.zero_add]
    rw [hsum_z', har_rk_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun S => ?_⟩
      have hS := h2 (S.image order4)
      rw [hpick_eq] at hS
      have hsumS : ∑ g ∈ S.image order4, z' g = ∑ h ∈ S, z h := by
        rw [Finset.sum_image (fun a _ b _ h => order4.injective h)]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [z']
      rw [hsumS] at hS
      exact hS
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun S' => ?_⟩
      let S : Finset F := S'.image order4.symm
      have hS_im : S.image order4 = S' := by
        ext g
        simp only [S, Finset.mem_image]
        exact ⟨by rintro ⟨h, ⟨g', hg', rfl⟩, rfl⟩; simpa using hg',
          fun hg => ⟨order4.symm g, ⟨g, hg, rfl⟩, order4.apply_symm_apply g⟩⟩
      have hsumS : ∑ g ∈ S', z' g = ∑ h ∈ S, z h := by
        rw [← hS_im, Finset.sum_image (fun a _ b _ h => order4.injective h)]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [z']
      rw [hsumS, hpick_eq, ← hS_im]
      exact h2 S
  exact polyhedral_2306 total A B T hT hAB hBsub hA0 hAu realises hreal m hm a K t ht hexK hmaxK

end PEqualNP.Outside.L_lib_2306_aux

theorem PEqualNP.Outside.L_lib_2306 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ b l : Nat, 0 < b → 2 ≤ l →
  let p := b+l
  let D := 2*p+b
  let F := Fin 4
  let loc := fun a : F => ((if a = 1 ∨ a = 2 then p+b else b), (if a = 2 ∨ a = 3 then p+b else b))
  let C := Nat → Nat → Fin 3
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let rimSteps := fun (f : C) (d : Nat) (e : Fin 4) (i : Nat) =>
    if e = 0 then dx f i 0 else if e = 1 then dy f d i
    else if e = 2 then -(dx f i d) else -(dy f 0 i)
  ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i+1) 0 ∧ rim i D ≠ rim (i+1) D ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim D i ≠ rim D (i+1)) →
  let sign := rimSteps rim D
  let total := around rim 0 0 D
  let realises := fun (k : Nat) (z : F → Int) =>
    let d := k*D
    let mesh := fun (x y : Nat) => x % (k*p) ≤ k*b ∨ y % (k*p) ≤ k*b
    ∃ f : C, (∀ x ≤ d, ∀ y ≤ d, mesh x y →
      (x < d → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < d → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
      f 0 0 = rim 0 0 ∧ (∀ e i, i < d → rimSteps f d e i = sign e (i/k)) ∧
      ∀ a : F, around f (k*(loc a).1) (k*(loc a).2) (k*l) = 6*z a
  let obs := fun (z : F → Int) (a : F) (pair : Bool) =>
    if pair then z a + z (a+1) else z a
  ∀ m : Nat, 0 < m → ∀ (a : F) (K t : Int), 0 < t →
    let k := 3*m
    let Dsum := fun z : F → Int => z a + z (a+2)
    let balanced := fun z : F → Int => 6*(∑ h, z h) = (k : Int)*total
    let pairBounds := fun (x y z : F → Int) => ∀ h pair,
      min (obs x h pair) (obs y h pair) ≤ obs z h pair ∧
      obs z h pair ≤ max (obs x h pair) (obs y h pair)
    (∃ x, realises k x ∧ Dsum x = K) → (∀ x, realises k x → Dsum x ≤ K) →
    ((∃ z, balanced z ∧ K+t ≤ Dsum z ∧ ∀ h pair, ∃ x y,
      realises k x ∧ realises k y ∧ obs x h pair ≤ obs z h pair ∧ obs z h pair ≤ obs y h pair) ↔
     ∃ x y, realises k x ∧ realises k y ∧ Dsum x = K ∧ Dsum y = K ∧
       (∀ h, x h - y h = if h = a ∨ h = a+3 then t else -t) ∧
       let z := fun h => if h = a ∨ h = a+1 then x h else y h
       balanced z ∧ Dsum z = K+t ∧ pairBounds x y z) ∧
    (∀ x y z, realises k x → realises k y → balanced z → K+t ≤ Dsum z →
      pairBounds x y z → ∀ h, t ≤ |x h-y h|)) := by
  dsimp only
  intro b l hb hl rim hrim m hm a K t ht
  have hstep_eq : ∀ u v : Fin 3,
      @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
        PEqualNP.Outside.L_lib_2306_aux.step3 u v := fun u v =>
    PEqualNP.Outside.L_lib_2306_aux.S2184.ite_congr_inst _ inferInstance 1 (-1)
  have hrimS_eq : ∀ f d e i,
      (@ite ℤ (e = 0) (Classical.propDecidable _)
          (@ite ℤ (((f i 0).val + 1) % 3 = (f (i + 1) 0).val) (Classical.propDecidable _) 1 (-1))
          (@ite ℤ (e = 1) (Classical.propDecidable _)
            (@ite ℤ (((f d i).val + 1) % 3 = (f d (i + 1)).val) (Classical.propDecidable _) 1 (-1))
            (@ite ℤ (e = 2) (Classical.propDecidable _)
              (-(@ite ℤ (((f i d).val + 1) % 3 = (f (i + 1) d).val) (Classical.propDecidable _) 1 (-1)))
              (-(@ite ℤ (((f 0 i).val + 1) % 3 = (f 0 (i + 1)).val) (Classical.propDecidable _) 1 (-1)))))) =
        PEqualNP.Outside.L_lib_2306_aux.rimSteps3 f d e i := by
    intro f d e i
    unfold PEqualNP.Outside.L_lib_2306_aux.rimSteps3 PEqualNP.Outside.L_lib_2306_aux.dx3
      PEqualNP.Outside.L_lib_2306_aux.dy3
    simp only [hstep_eq, PEqualNP.Outside.L_lib_2306_aux.S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
  have har_eq : ∀ f x y len,
      (∑ i ∈ Finset.range len,
        ((@ite ℤ (((f (x + i) y).val + 1) % 3 = (f (x + i + 1) y).val) (Classical.propDecidable _) 1 (-1)) +
         (@ite ℤ (((f (x + len) (y + i)).val + 1) % 3 = (f (x + len) (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((f (x + i) (y + len)).val + 1) % 3 = (f (x + i + 1) (y + len)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((f x (y + i)).val + 1) % 3 = (f x (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) =
        PEqualNP.Outside.L_lib_2306_aux.around3 f x y len := by
    intro f x y len
    unfold PEqualNP.Outside.L_lib_2306_aux.around3 PEqualNP.Outside.L_lib_2306_aux.dx3
      PEqualNP.Outside.L_lib_2306_aux.dy3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hstep_eq]
  have hobs_eq : ∀ (z : Fin 4 → ℤ) (h : Fin 4) (pair : Bool),
      @ite ℤ (pair = true) (Classical.propDecidable _) (z h + z (h + 1)) (z h) =
        PEqualNP.Outside.L_lib_2306_aux.obs4 z h pair := fun z h pair =>
    PEqualNP.Outside.L_lib_2306_aux.S2184.ite_congr_inst _ inferInstance _ _
  have hloc_eq : ∀ h : Fin 4,
      (@ite ℕ (h = 1 ∨ h = 2) (Classical.propDecidable _) (b + l + b) b,
       @ite ℕ (h = 2 ∨ h = 3) (Classical.propDecidable _) (b + l + b) b) =
      ((PEqualNP.Outside.L_lib_2306_aux.order4 h).1.val * (b + l) + b,
       (PEqualNP.Outside.L_lib_2306_aux.order4 h).2.val * (b + l) + b) := by
    intro h
    rw [PEqualNP.Outside.L_lib_2306_aux.order4_loc]
    simp only [PEqualNP.Outside.L_lib_2306_aux.S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
  have hres := PEqualNP.Outside.L_lib_2306_aux.main_proof_2306 b l hb hl rim hrim m hm a K t ht
  dsimp only at hres
  simp only [har_eq, hrimS_eq, hobs_eq]
  simp only [PEqualNP.Outside.L_lib_2306_aux.S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
  have hloc1 : ∀ h : Fin 4,
      (if h = 1 ∨ h = 2 then b + l + b else b) =
      (PEqualNP.Outside.L_lib_2306_aux.order4 h).1.val * (b + l) + b := fun h => by
    have := congrArg Prod.fst (PEqualNP.Outside.L_lib_2306_aux.order4_loc b l h)
    exact this.symm
  have hloc2 : ∀ h : Fin 4,
      (if h = 2 ∨ h = 3 then b + l + b else b) =
      (PEqualNP.Outside.L_lib_2306_aux.order4 h).2.val * (b + l) + b := fun h => by
    have := congrArg Prod.snd (PEqualNP.Outside.L_lib_2306_aux.order4_loc b l h)
    exact this.symm
  simp only [hloc1, hloc2]
  simp only [PEqualNP.Outside.L_lib_2306_aux.obs4] at hres ⊢
  exact hres
