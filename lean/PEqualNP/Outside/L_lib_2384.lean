import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2384_aux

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


private lemma ite_congr_inst {α : Sort*} {p : Prop} (d1 d2 : Decidable p) (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  congr

private def step3 (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

private def hx3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f (x + i) y) (f (x + i + 1) y)

private def vy3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f x (y + i)) (f x (y + i + 1))

private def around3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hx3 l f x y + vy3 l f (x + l) y - hx3 l f x (y + l) - vy3 l f x y

private def diagRim (x y : ℕ) : Fin 3 :=
  ⟨(x + y) % 3, Nat.mod_lt _ (by omega)⟩

private lemma step3_diagRim_x (x y : ℕ) :
    step3 (diagRim x y) (diagRim (x + 1) y) = 1 := by
  unfold step3 diagRim
  have h : ((x + y) % 3 + 1) % 3 = (x + 1 + y) % 3 := by omega
  simp [h]

private lemma step3_diagRim_y (x y : ℕ) :
    step3 (diagRim x y) (diagRim x (y + 1)) = 1 := by
  unfold step3 diagRim
  have h : ((x + y) % 3 + 1) % 3 = (x + (y + 1)) % 3 := by omega
  simp [h]

private lemma diagRim_ne_x (x y : ℕ) : diagRim x y ≠ diagRim (x + 1) y := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [diagRim] at hv
  omega

private lemma diagRim_ne_y (x y : ℕ) : diagRim x y ≠ diagRim x (y + 1) := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [diagRim] at hv
  omega

private def fits3 (s b l : ℕ) (w : Fin s × Fin s → ℤ) : Prop :=
  let p := b + l
  let D := s * p + b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  ∃ f : ℕ → ℕ → Fin 3,
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
    (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x + y) % 3) ∧
    ∀ i : Fin s × Fin s, around3 l f (i.1.val * p + b) (i.2.val * p + b) = 6 * w i

private lemma fits3_zero (s b l : ℕ) : fits3 s b l (fun _ => 0) := by
  refine ⟨diagRim, ?_, ?_, ?_⟩
  · intro x _ y _ _
    exact ⟨fun _ _ => diagRim_ne_x x y, fun _ _ => diagRim_ne_y x y⟩
  · intro x _ y _ _; rfl
  · intro i
    unfold around3 hx3 vy3
    simp only [step3_diagRim_x, step3_diagRim_y, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    ring

private def crossed3 (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if (v ∈ U ↔ w ∈ U) then 0 else 1

private def rowCh (D : ℕ) (U : Finset (ℕ × ℕ)) (y : ℕ) : ℤ :=
  (∑ x ∈ Finset.range (D - 1), crossed3 U (x, y) (x + 1, y)) +
    (if (D - 1, y) ∈ U then (1 : ℤ) else 0) - (if (0, y) ∈ U then (1 : ℤ) else 0)

private def colCh (D : ℕ) (U : Finset (ℕ × ℕ)) (x : ℕ) : ℤ :=
  (∑ y ∈ Finset.range (D - 1), crossed3 U (x, y) (x, y + 1)) +
    (if (x, 0) ∈ U then (1 : ℤ) else 0) - (if (x, D - 1) ∈ U then (1 : ℤ) else 0)

private lemma tv_bounds (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hab : a ≤ b) :
    (if P b then (1 : ℤ) else 0) - (if P a then 1 else 0) ≤
      (∑ i ∈ Finset.Ico a b, if (P i ↔ P (i + 1)) then (0 : ℤ) else 1) ∧
    (if P a then (1 : ℤ) else 0) - (if P b then 1 else 0) ≤
      (∑ i ∈ Finset.Ico a b, if (P i ↔ P (i + 1)) then (0 : ℤ) else 1) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases h : a ≤ k
    · obtain ⟨h1, h2⟩ := ih h
      rw [Finset.sum_Ico_succ_top h]
      by_cases pk : P k <;> by_cases pk1 : P (k + 1) <;> simp [pk, pk1] at h1 h2 ⊢ <;> omega
    · have ha : a = k + 1 := by omega
      subst ha; simp

private lemma rowCh_nonneg (D : ℕ) (hD : 0 < D) (U : Finset (ℕ × ℕ)) (y : ℕ) :
    0 ≤ rowCh D U y := by
  unfold rowCh crossed3
  have h := (tv_bounds (fun x => (x, y) ∈ U) 0 (D - 1) (Nat.zero_le _)).2
  rw [Nat.Ico_zero_eq_range] at h
  linarith

private lemma colCh_nonneg (D : ℕ) (hD : 0 < D) (U : Finset (ℕ × ℕ)) (x : ℕ) :
    0 ≤ colCh D U x := by
  unfold colCh crossed3
  have h := (tv_bounds (fun y => (x, y) ∈ U) 0 (D - 1) (Nat.zero_le _)).1
  rw [Nat.Ico_zero_eq_range] at h
  linarith

private lemma rowCh_ge_two (D : ℕ) (U : Finset (ℕ × ℕ)) (y x0 x1 : ℕ)
    (hx01 : x0 < x1) (hx1 : x1 < D) (h0 : (x0, y) ∉ U) (h1 : (x1, y) ∈ U) :
    2 ≤ rowCh D U y := by
  unfold rowCh crossed3
  let P : ℕ → Prop := fun x => (x, y) ∈ U
  let g : ℕ → ℤ := fun i => if (P i ↔ P (i + 1)) then 0 else 1
  have hs1 : ∑ i ∈ Finset.range (D - 1), g i =
      (∑ i ∈ Finset.Ico 0 x0, g i) + (∑ i ∈ Finset.Ico x0 x1, g i) + (∑ i ∈ Finset.Ico x1 (D - 1), g i) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le x0) (le_of_lt hx01),
      Finset.sum_Ico_consecutive g (Nat.zero_le x1) (by omega)]
  have b1 := (tv_bounds P 0 x0 (Nat.zero_le x0)).2
  have b2 := (tv_bounds P x0 x1 (le_of_lt hx01)).1
  have b3 := (tv_bounds P x1 (D - 1) (by omega)).2
  change (∑ i ∈ Finset.range (D - 1), g i) + (if P (D - 1) then 1 else 0) - (if P 0 then 1 else 0) ≥ 2
  rw [hs1]
  have hp0 : ¬P x0 := h0
  have hp1 : P x1 := h1
  simp only [hp0, hp1, ↓reduceIte] at b1 b2 b3
  linarith

private lemma colCh_ge_two (D : ℕ) (U : Finset (ℕ × ℕ)) (x y0 y1 : ℕ)
    (hy01 : y0 < y1) (hy1 : y1 < D) (h0 : (x, y0) ∈ U) (h1 : (x, y1) ∉ U) :
    2 ≤ colCh D U x := by
  unfold colCh crossed3
  let P : ℕ → Prop := fun y => (x, y) ∈ U
  let g : ℕ → ℤ := fun i => if (P i ↔ P (i + 1)) then 0 else 1
  have hs1 : ∑ i ∈ Finset.range (D - 1), g i =
      (∑ i ∈ Finset.Ico 0 y0, g i) + (∑ i ∈ Finset.Ico y0 y1, g i) + (∑ i ∈ Finset.Ico y1 (D - 1), g i) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive g (Nat.zero_le y0) (le_of_lt hy01),
      Finset.sum_Ico_consecutive g (Nat.zero_le y1) (by omega)]
  have b1 := (tv_bounds P 0 y0 (Nat.zero_le y0)).1
  have b2 := (tv_bounds P y0 y1 (le_of_lt hy01)).2
  have b3 := (tv_bounds P y1 (D - 1) (by omega)).1
  change (∑ i ∈ Finset.range (D - 1), g i) + (if P 0 then 1 else 0) - (if P (D - 1) then 1 else 0) ≥ 2
  rw [hs1]
  have hp0 : P y0 := h0
  have hp1 : ¬P y1 := h1
  simp only [hp0, hp1, ↓reduceIte] at b1 b2 b3
  linarith

private lemma charge_eq_row_col (D : ℕ) (hD : 0 < D) (U : Finset (ℕ × ℕ)) :
    (∑ v ∈ Finset.range D ×ˢ Finset.range D,
      ((if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) +
       (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
    ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then (1 : ℤ) else 0) +
       (if (D - 1, i) ∈ U then 1 else 0) -
       (if (i, D - 1) ∈ U then 1 else 0) -
       (if (0, i) ∈ U then 1 else 0)) =
    (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x) := by
  have hD1 : D = (D - 1) + 1 := by omega
  have hH : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
      if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) =
      ∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1), crossed3 U (x, y) (x + 1, y) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Finset.range D = Finset.range ((D - 1) + 1) by rw [← hD1], Finset.sum_range_succ]
    have hlast : ¬((D - 1) + 1 < D) := by omega
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hlt : x + 1 < D := by omega
    simp [hlt]
  have hV : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
      if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0) =
      ∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1), crossed3 U (x, y) (x, y + 1) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show Finset.range D = Finset.range ((D - 1) + 1) by rw [← hD1], Finset.sum_range_succ]
    have hlast : ¬((D - 1) + 1 < D) := by omega
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    have hlt : y + 1 < D := by omega
    simp [hlt]
  rw [Finset.sum_add_distrib, hH, hV]
  unfold rowCh colCh
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma fits3_iff_charge (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) :
    let p := b + l
    let D := s * p + b
    let cells := Finset.range D ×ˢ Finset.range D
    let region := fun U : Finset (ℕ × ℕ) => U ⊆ cells ∧ ∀ q : Fin s × Fin s,
      ∀ x < l, ∀ y < l, (q.1.val * p + b + x, q.2.val * p + b + y) ∈ U ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U
    let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U)
    fits3 s b l w ↔
      (∑ q : Fin s × Fin s, w q = 0 ∧
        ∀ U : Finset (ℕ × ℕ), region U →
          6 * (∑ q ∈ holes U, w q) ≤ (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x)) := by
  intro p D cells region holes
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  have hrk : ∀ i < D, diagRim i 0 ≠ diagRim (i + 1) 0 ∧ diagRim i D ≠ diagRim (i + 1) D ∧
      diagRim 0 i ≠ diagRim 0 (i + 1) ∧ diagRim D i ≠ diagRim D (i + 1) :=
    fun i _ => ⟨diagRim_ne_x i 0, diagRim_ne_x i D, diagRim_ne_y 0 i, diagRim_ne_y D i⟩
  obtain ⟨pick, hpick, hreal⟩ := S2130.main_proof s b l hs hb hl diagRim hrk
  have hr := hreal w
  dsimp only at hr
  have har_eq : ∀ f x y,
      (∑ i ∈ Finset.range l,
        ((@ite ℤ (((f (x + i) y).val + 1) % 3 = (f (x + i + 1) y).val) (Classical.propDecidable _) 1 (-1)) +
         (@ite ℤ (((f (x + l) (y + i)).val + 1) % 3 = (f (x + l) (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((f (x + i) (y + l)).val + 1) % 3 = (f (x + i + 1) (y + l)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((f x (y + i)).val + 1) % 3 = (f x (y + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) =
      around3 l f x y := by
    intro f x y
    unfold around3 hx3 vy3 step3
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_congr_inst (Classical.propDecidable _) inferInstance]
  have hrim_iff : ∀ f : ℕ → ℕ → Fin 3,
      (∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D → (f x y).val = (x + y) % 3) ↔
      (∀ i ≤ D, f i 0 = diagRim i 0 ∧ f i D = diagRim i D ∧ f 0 i = diagRim 0 i ∧ f D i = diagRim D i) := by
    intro f
    constructor
    · intro h i hi
      refine ⟨Fin.ext (h i hi 0 (Nat.zero_le _) (Or.inr (Or.inr (Or.inl rfl)))),
        Fin.ext (h i hi D le_rfl (Or.inr (Or.inr (Or.inr rfl)))),
        Fin.ext (h 0 (Nat.zero_le _) i hi (Or.inl rfl)),
        Fin.ext (h D le_rfl i hi (Or.inr (Or.inl rfl)))⟩
    · intro h x hx y hy hbd
      rcases hbd with rfl | rfl | rfl | rfl
      · exact congrArg Fin.val (h y hy).2.2.1
      · exact congrArg Fin.val (h y hy).2.2.2
      · exact congrArg Fin.val (h x hx).1
      · exact congrArg Fin.val (h x hx).2.1
  have hfits_eq : fits3 s b l w ↔
      ∃ f : ℕ → ℕ → Fin 3,
        (∀ x ≤ D, ∀ y ≤ D, (x % p ≤ b ∨ y % p ≤ b) →
          (x < D → ((x + 1) % p ≤ b ∨ y % p ≤ b) → f x y ≠ f (x + 1) y) ∧
          (y < D → (x % p ≤ b ∨ (y + 1) % p ≤ b) → f x y ≠ f x (y + 1))) ∧
        (∀ i ≤ D, f i 0 = diagRim i 0 ∧ f i D = diagRim i D ∧ f 0 i = diagRim 0 i ∧ f D i = diagRim D i) ∧
        ∀ i : Fin s × Fin s,
          (∑ j ∈ Finset.range l,
            ((@ite ℤ (((f (i.1.val * p + b + j) (i.2.val * p + b)).val + 1) % 3 =
                (f (i.1.val * p + b + j + 1) (i.2.val * p + b)).val) (Classical.propDecidable _) 1 (-1)) +
             (@ite ℤ (((f (i.1.val * p + b + l) (i.2.val * p + b + j)).val + 1) % 3 =
                (f (i.1.val * p + b + l) (i.2.val * p + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((f (i.1.val * p + b + j) (i.2.val * p + b + l)).val + 1) % 3 =
                (f (i.1.val * p + b + j + 1) (i.2.val * p + b + l)).val) (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((f (i.1.val * p + b) (i.2.val * p + b + j)).val + 1) % 3 =
                (f (i.1.val * p + b) (i.2.val * p + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)))) = 6 * w i := by
    unfold fits3
    constructor
    · rintro ⟨f, h1, h2, h3⟩
      refine ⟨f, h1, (hrim_iff f).mp h2, fun i => ?_⟩
      rw [har_eq]; exact h3 i
    · rintro ⟨f, h1, h2, h3⟩
      refine ⟨f, h1, (hrim_iff f).mpr h2, fun i => ?_⟩
      rw [← har_eq]; exact h3 i
  have htot0 :
      (∑ i ∈ Finset.range D,
        ((@ite ℤ (((diagRim (0 + i) 0).val + 1) % 3 = (diagRim (0 + i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) +
         (@ite ℤ (((diagRim (0 + D) (0 + i)).val + 1) % 3 = (diagRim (0 + D) (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((diagRim (0 + i) (0 + D)).val + 1) % 3 = (diagRim (0 + i + 1) (0 + D)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((diagRim 0 (0 + i)).val + 1) % 3 = (diagRim 0 (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Nat.zero_add, ite_congr_inst (Classical.propDecidable _) inferInstance]
    have e1 := step3_diagRim_x i 0
    have e2 := step3_diagRim_y D i
    have e3 := step3_diagRim_x i D
    have e4 := step3_diagRim_y 0 i
    unfold step3 at e1 e2 e3 e4
    rw [e1, e2, e3, e4]; ring
  have hch_eq : ∀ U : Finset (ℕ × ℕ),
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((@ite ℤ (v.1 + 1 < D) (Classical.propDecidable _)
            (@ite ℤ (v ∈ U ↔ (v.1 + 1, v.2) ∈ U) (Classical.propDecidable _) 0 1) 0) +
         (@ite ℤ (v.2 + 1 < D) (Classical.propDecidable _)
            (@ite ℤ (v ∈ U ↔ (v.1, v.2 + 1) ∈ U) (Classical.propDecidable _) 0 1) 0))) +
      ∑ i ∈ Finset.range D,
        ((@ite ℤ ((i, 0) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((diagRim i 0).val + 1) % 3 = (diagRim (i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) 0) +
         (@ite ℤ ((D - 1, i) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((diagRim D i).val + 1) % 3 = (diagRim D (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0) -
         (@ite ℤ ((i, D - 1) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((diagRim i D).val + 1) % 3 = (diagRim (i + 1) D).val) (Classical.propDecidable _) 1 (-1)) 0) -
         (@ite ℤ ((0, i) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((diagRim 0 i).val + 1) % 3 = (diagRim 0 (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0)) =
      (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x) := by
    intro U
    rw [← charge_eq_row_col D hD U]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      unfold crossed3
      simp only [ite_congr_inst (Classical.propDecidable _) inferInstance]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_congr_inst (Classical.propDecidable _) inferInstance]
      have e1 := step3_diagRim_x i 0
      have e2 := step3_diagRim_y D i
      have e3 := step3_diagRim_x i D
      have e4 := step3_diagRim_y 0 i
      unfold step3 at e1 e2 e3 e4
      rw [e1, e2, e3, e4]
  have hhol_eq : ∀ U : Finset (ℕ × ℕ),
      @Finset.filter (Fin s × Fin s) (fun q => (q.1.val * p + b, q.2.val * p + b) ∈ U)
        (fun _ => Classical.propDecidable _) Finset.univ = holes U := by
    intro U; ext q; simp [holes]
  rw [hfits_eq, hr, htot0]
  constructor
  · rintro ⟨hsum, hcuts⟩
    refine ⟨by omega, fun U hU => ?_⟩
    have hS := hcuts (holes U)
    obtain ⟨_, _, hpmin⟩ := hpick (holes U)
    dsimp only at hpmin
    have hle := hpmin U hU ((hhol_eq U).trans rfl)
    rw [hch_eq (pick (holes U)), hch_eq U] at hle
    rw [hch_eq (pick (holes U))] at hS
    linarith
  · rintro ⟨hsum, hcuts⟩
    refine ⟨by omega, fun S => ?_⟩
    obtain ⟨hpreg, hphol, _⟩ := hpick S
    dsimp only at hpreg hphol
    rw [hch_eq (pick S)]
    have h1 := hcuts (pick S) hpreg
    have h2 : holes (pick S) = S := (hhol_eq (pick S)).symm.trans hphol
    rwa [h2] at h1

private lemma fits3_sum_zero (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) :
    ∑ q : Fin s × Fin s, w q = 0 :=
  ((fits3_iff_charge s b l hs hb hl w).mp hw).1

private lemma fits3_nw_le (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) (c r : ℕ) (hc : c ≤ s) (hr : r ≤ s) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin s × Fin s => q.1.val < c ∧ r ≤ q.2.val), w q ≤ 0 := by
  let p := b + l
  let D := s * p + b
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  let U : Finset (ℕ × ℕ) := Finset.range (c * p) ×ˢ Finset.Ico (r * p) D
  have hU_sub : U ⊆ Finset.range D ×ˢ Finset.range D := by
    intro v hv
    simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hv ⊢
    have hcp : c * p ≤ s * p := Nat.mul_le_mul_right p hc
    exact ⟨by dsimp only [D] at *; omega, hv.2.2⟩
  have hU_reg : ∀ q : Fin s × Fin s, ∀ x < l, ∀ y < l,
      (q.1.val * p + b + x, q.2.val * p + b + y) ∈ U ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U := by
    intro q x hx y hy
    simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hq1 : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hx_iff : q.1.val * p + b + x < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge
        omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have hy_iff : r * p ≤ q.2.val * p + b + y ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt
        have hp : p = b + l := rfl; nlinarith
      · intro h
        have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h
        omega
    have hy_lt : q.2.val * p + b + y < D := by have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
    have hy0_lt : q.2.val * p + b < D := by have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
    have h0 : q.1.val * p + b < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have h1 : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt
        have hp : p = b + l := rfl; nlinarith
      · intro h
        have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h; omega
    simp only [hx_iff, h0, hy_iff, h1, hy_lt, hy0_lt, and_true]
  have hU_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U) =
      Finset.univ.filter (fun q : Fin s × Fin s => q.1.val < c ∧ r ≤ q.2.val) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hy0_lt : q.2.val * p + b < D := by have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
    have h0 : q.1.val * p + b < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have h1 : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt
        have hp : p = b + l := rfl; nlinarith
      · intro h
        have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h; omega
    simp only [h0, h1, hy0_lt, and_true]
  have hrow0 : ∀ y ∈ Finset.range D, rowCh D U y = 0 := by
    intro y hy
    rw [Finset.mem_range] at hy
    unfold rowCh crossed3
    by_cases hyr : r * p ≤ y ∧ 0 < c
    · have hcp_pos : 0 < c * p := Nat.mul_pos hyr.2 (by dsimp only [p]; omega)
      have hcp_lt : c * p < D := by
        have : c * p ≤ s * p := Nat.mul_le_mul_right p hc
        dsimp only [D]; omega
      have h0in : (0, y) ∈ U := by simp [U, hcp_pos, hyr.1, hy]
      have hDout : (D - 1, y) ∉ U := by simp [U]; omega
      have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = 1 := by
        have hpt : ∀ x ∈ Finset.range (D - 1),
            (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = if x = c * p - 1 then 1 else 0 := by
          intro x _
          simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico, hyr.1, hy, true_and, and_true]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hpt]
        have hmem : c * p - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
        simp [hmem]
      rw [hsum]; simp [h0in, hDout]
    · have hnone : ∀ x, (x, y) ∉ U := by
        intro x hx; simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hx
        have hc0 : c = 0 ∨ ¬(r * p ≤ y) := by by_cases h1 : r * p ≤ y <;> [left; right] <;> omega
        rcases hc0 with rfl | hnr
        · simp at hx
        · exact hnr hx.2.1
      have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hnone x, hnone (x + 1)]
      rw [hsum]; simp [hnone 0, hnone (D - 1)]
  have hcol0 : ∀ x ∈ Finset.range D, colCh D U x = 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold colCh crossed3
    by_cases hxc : x < c * p
    · by_cases hr0 : r = 0
      · have hall : ∀ y < D, (x, y) ∈ U := fun y hy => by simp [U, hxc, hr0, hy]
        have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [hall y (by omega), hall (y + 1) (by omega)]
        rw [hsum]; simp [hall 0 hD, hall (D - 1) (by omega)]
      · have hrp_pos : 0 < r * p := Nat.mul_pos (by omega) (by dsimp only [p]; omega)
        have hrp_lt : r * p < D := by
          have : r * p ≤ s * p := Nat.mul_le_mul_right p hr
          dsimp only [D]; omega
        have h0out : (x, 0) ∉ U := by simp [U]; omega
        have hDin : (x, D - 1) ∈ U := by simp [U, hxc]; omega
        have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 1 := by
          have hpt : ∀ y ∈ Finset.range (D - 1),
              (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = if y = r * p - 1 then 1 else 0 := by
            intro y hy
            rw [Finset.mem_range] at hy
            simp only [U, Finset.mem_product, Finset.mem_range, Finset.mem_Ico, hxc, true_and]
            have hlt1 : y < D := by omega
            have hlt2 : y + 1 < D := by omega
            simp only [hlt1, hlt2, and_true]
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hpt]
          have hmem : r * p - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
          simp [hmem]
        rw [hsum]; simp [h0out, hDin]
    · have hnone : ∀ y, (x, y) ∉ U := fun y hy => hxc (by simp [U] at hy; exact hy.1)
      have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hnone y, hnone (y + 1)]
      rw [hsum]; simp [hnone 0, hnone (D - 1)]
  have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 U ⟨hU_sub, hU_reg⟩
  dsimp only at hle
  rw [Finset.sum_eq_zero hrow0, Finset.sum_eq_zero hcol0, add_zero, hU_hol] at hle
  omega


private lemma fits3_se_ge (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) (c r : ℕ) (hc : c ≤ s) (hr : r ≤ s) :
    0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin s × Fin s => c ≤ q.1.val ∧ q.2.val < r), w q := by
  let p := b + l
  let D := s * p + b
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  let U : Finset (ℕ × ℕ) := (Finset.range D ×ˢ Finset.range D).filter (fun v => v.1 < c * p ∨ r * p ≤ v.2)
  have hU_sub : U ⊆ Finset.range D ×ˢ Finset.range D := Finset.filter_subset _ _
  have hU_reg : ∀ q : Fin s × Fin s, ∀ x < l, ∀ y < l,
      (q.1.val * p + b + x, q.2.val * p + b + y) ∈ U ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U := by
    intro q x hx y hy
    have hq1 : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hp : p = b + l := rfl
    have hD' : D = s * p + b := rfl
    have hx_in : q.1.val * p + b + x < D := by nlinarith
    have hx0_in : q.1.val * p + b < D := by nlinarith
    have hy_in : q.2.val * p + b + y < D := by nlinarith
    have hy0_in : q.2.val * p + b < D := by nlinarith
    have hx_iff : q.1.val * p + b + x < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h; have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h; nlinarith
    have hx0_iff : q.1.val * p + b < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h; have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h; nlinarith
    have hy_iff : r * p ≤ q.2.val * p + b + y ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt; nlinarith
      · intro h; have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h; omega
    have hy0_iff : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt; nlinarith
      · intro h; have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h; omega
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx_in, hx0_in, hy_in, hy0_in,
      and_self, true_and, hx_iff, hx0_iff, hy_iff, hy0_iff]
  have hU_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U) =
      Finset.univ.filter (fun q : Fin s × Fin s => ¬(c ≤ q.1.val ∧ q.2.val < r)) := by
    ext q
    have hq1 : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hp : p = b + l := rfl
    have hD' : D = s * p + b := rfl
    have hx0_in : q.1.val * p + b < D := by nlinarith
    have hy0_in : q.2.val * p + b < D := by nlinarith
    have hx0_iff : q.1.val * p + b < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push_neg at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h; have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h; nlinarith
    have hy0_iff : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push_neg at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt; nlinarith
      · intro h; have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_product, Finset.mem_range,
      hx0_in, hy0_in, and_self, hx0_iff, hy0_iff]
    omega
  have hrow0 : ∀ y ∈ Finset.range D, rowCh D U y = 0 := by
    intro y hy
    rw [Finset.mem_range] at hy
    unfold rowCh crossed3
    by_cases hyr : r * p ≤ y
    · have hall : ∀ x < D, (x, y) ∈ U := fun x hx => by simp [U, hx, hy, hyr]
      have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [Finset.mem_range] at hx; simp [hall x (by omega), hall (x + 1) (by omega)]
      rw [hsum]; simp [hall 0 hD, hall (D - 1) (by omega)]
    · by_cases hc0 : c = 0
      · have hnone : ∀ x < D, (x, y) ∉ U := fun x _ hm => by simp [U, hc0, hyr] at hm
        have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [Finset.mem_range] at hx; simp [hnone x (by omega), hnone (x + 1) (by omega)]
        rw [hsum]; simp [hnone 0 hD, hnone (D - 1) (by omega)]
      · have hcp_pos : 0 < c * p := Nat.mul_pos (by omega) (by dsimp only [p]; omega)
        have hcp_lt : c * p < D := by
          have : c * p ≤ s * p := Nat.mul_le_mul_right p hc; dsimp only [D]; omega
        have h0in : (0, y) ∈ U := by simp [U, hD, hy, hcp_pos]
        have hDout : (D - 1, y) ∉ U := by simp [U, hyr]; omega
        have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = 1 := by
          have hpt : ∀ x ∈ Finset.range (D - 1),
              (if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) = if x = c * p - 1 then 1 else 0 := by
            intro x hx
            rw [Finset.mem_range] at hx
            have h1 : x < D := by omega
            have h2 : x + 1 < D := by omega
            simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range, h1, h2, hy, hyr,
              and_self, true_and, or_false]
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hpt]
          have hmem : c * p - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
          simp [hmem]
        rw [hsum]; simp [h0in, hDout]
  have hcol0 : ∀ x ∈ Finset.range D, colCh D U x = 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold colCh crossed3
    by_cases hxc : x < c * p
    · have hall : ∀ y < D, (x, y) ∈ U := fun y hy => by simp [U, hx, hy, hxc]
      have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [hall y (by omega), hall (y + 1) (by omega)]
      rw [hsum]; simp [hall 0 hD, hall (D - 1) (by omega)]
    · by_cases hr0 : r = 0
      · have hall : ∀ y < D, (x, y) ∈ U := fun y hy => by simp [U, hx, hy, hr0]
        have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 0 :=
          Finset.sum_eq_zero fun y hy => by rw [Finset.mem_range] at hy; simp [hall y (by omega), hall (y + 1) (by omega)]
        rw [hsum]; simp [hall 0 hD, hall (D - 1) (by omega)]
      · have hrp_pos : 0 < r * p := Nat.mul_pos (by omega) (by dsimp only [p]; omega)
        have hrp_lt : r * p < D := by
          have : r * p ≤ s * p := Nat.mul_le_mul_right p hr; dsimp only [D]; omega
        have h0out : (x, 0) ∉ U := by simp [U, hxc]; omega
        have hDin : (x, D - 1) ∈ U := by simp [U, hx, show D - 1 < D by omega]; right; omega
        have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = 1 := by
          have hpt : ∀ y ∈ Finset.range (D - 1),
              (if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) = if y = r * p - 1 then 1 else 0 := by
            intro y hy
            rw [Finset.mem_range] at hy
            have h1 : y < D := by omega
            have h2 : y + 1 < D := by omega
            simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx, h1, h2, hxc,
              and_self, true_and, false_or]
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hpt]
          have hmem : r * p - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
          simp [hmem]
        rw [hsum]; simp [h0out, hDin]
  have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 U ⟨hU_sub, hU_reg⟩
  dsimp only at hle
  rw [Finset.sum_eq_zero hrow0, Finset.sum_eq_zero hcol0, add_zero, hU_hol] at hle
  have htot := fits3_sum_zero s b l hs hb hl w hw
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s × Fin s))
    (fun q : Fin s × Fin s => c ≤ q.1.val ∧ q.2.val < r) w
  omega

private lemma fits3_single_le (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) (q0 : Fin s × Fin s) :
    6 * w q0 ≤ 4 * (l : ℤ) ∧ -6 * w q0 ≤ 4 * (l : ℤ) := by
  let p := b + l
  let D := s * p + b
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  have hq1 : (q0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.1.isLt
  have hq2 : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
  have hp : p = b + l := rfl
  have hD' : D = s * p + b := rfl
  let x0 := q0.1.val * p + b
  let y0 := q0.2.val * p + b
  have hx0_def : x0 = q0.1.val * p + b := rfl
  have hy0_def : y0 = q0.2.val * p + b := rfl
  have hx0_pos : 0 < x0 := by omega
  have hy0_pos : 0 < y0 := by omega
  have hx0_hi : x0 + l < D := by nlinarith
  have hy0_hi : y0 + l < D := by nlinarith
  let H : Finset (ℕ × ℕ) := Finset.Ico x0 (x0 + l) ×ˢ Finset.Ico y0 (y0 + l)
  have hH_sub : H ⊆ Finset.range D ×ˢ Finset.range D := by
    intro v hv; simp only [H, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hv ⊢
    exact ⟨by omega, by omega⟩
  have hcell : ∀ (a c t : ℕ), t < l →
      ((c * p + b ≤ a * p + b + t ∧ a * p + b + t < c * p + b + l) ↔ a = c) := by
    intro a c t ht
    constructor
    · intro ⟨hlo, hhi⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (a + 1) * p ≤ c * p := Nat.mul_le_mul_right p hlt
        nlinarith only [hp, hb, hl, ht, hlo, hm]
      · have hm : (c + 1) * p ≤ a * p := Nat.mul_le_mul_right p hgt
        nlinarith only [hp, hb, hl, ht, hhi, hm]
    · rintro rfl; omega
  have hH_reg : ∀ q : Fin s × Fin s, ∀ x < l, ∀ y < l,
      (q.1.val * p + b + x, q.2.val * p + b + y) ∈ H ↔ (q.1.val * p + b, q.2.val * p + b) ∈ H := by
    intro q x hx y hy
    simp only [H, Finset.mem_product, Finset.mem_Ico, x0, y0]
    have hx1 := hcell q.1.val q0.1.val x hx
    have hx0 := hcell q.1.val q0.1.val 0 (by omega)
    have hy1 := hcell q.2.val q0.2.val y hy
    have hy0 := hcell q.2.val q0.2.val 0 (by omega)
    simp only [Nat.add_zero] at hx0 hy0
    rw [hx1, hx0, hy1, hy0]
  have hH_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ H) = {q0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, H, Finset.mem_product, Finset.mem_Ico, x0, y0]
    have hx0 := hcell q.1.val q0.1.val 0 (by omega)
    have hy0 := hcell q.2.val q0.2.val 0 (by omega)
    simp only [Nat.add_zero] at hx0 hy0
    rw [hx0, hy0, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  have hrowH : ∀ y ∈ Finset.range D, rowCh D H y = if y ∈ Finset.Ico y0 (y0 + l) then 2 else 0 := by
    intro y hy
    rw [Finset.mem_range] at hy
    unfold rowCh crossed3
    by_cases hyH : y ∈ Finset.Ico y0 (y0 + l)
    · simp only [hyH, ↓reduceIte]
      have h0out : (0, y) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hDout : (D - 1, y) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hpt : ∀ x ∈ Finset.range (D - 1),
          (if ((x, y) ∈ H ↔ (x + 1, y) ∈ H) then (0 : ℤ) else 1) =
            (if x = x0 - 1 then 1 else 0) + (if x = x0 + l - 1 then 1 else 0) := by
        intro x _
        simp only [H, Finset.mem_product, Finset.mem_Ico, hyH, and_true]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hm1 : x0 - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
      have hm2 : x0 + l - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
      simp [hm1, hm2, h0out, hDout]
    · simp only [hyH, ↓reduceIte]
      have hnone : ∀ x, (x, y) ∉ H := fun x hm => hyH (Finset.mem_product.mp hm).2
      have hsum : ∑ x ∈ Finset.range (D - 1), (if ((x, y) ∈ H ↔ (x + 1, y) ∈ H) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hnone x, hnone (x + 1)]
      rw [hsum]; simp [hnone 0, hnone (D - 1)]
  have hcolH : ∀ x ∈ Finset.range D, colCh D H x = if x ∈ Finset.Ico x0 (x0 + l) then 2 else 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    unfold colCh crossed3
    by_cases hxH : x ∈ Finset.Ico x0 (x0 + l)
    · simp only [hxH, ↓reduceIte]
      have h0out : (x, 0) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hDout : (x, D - 1) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hpt : ∀ y ∈ Finset.range (D - 1),
          (if ((x, y) ∈ H ↔ (x, y + 1) ∈ H) then (0 : ℤ) else 1) =
            (if y = y0 - 1 then 1 else 0) + (if y = y0 + l - 1 then 1 else 0) := by
        intro y _
        simp only [H, Finset.mem_product, Finset.mem_Ico, hxH, true_and]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hm1 : y0 - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
      have hm2 : y0 + l - 1 ∈ Finset.range (D - 1) := by rw [Finset.mem_range]; omega
      simp [hm1, hm2, h0out, hDout]
    · simp only [hxH, ↓reduceIte]
      have hnone : ∀ y, (x, y) ∉ H := fun y hm => hxH (Finset.mem_product.mp hm).1
      have hsum : ∑ y ∈ Finset.range (D - 1), (if ((x, y) ∈ H ↔ (x, y + 1) ∈ H) then (0 : ℤ) else 1) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hnone y, hnone (y + 1)]
      rw [hsum]; simp [hnone 0, hnone (D - 1)]
  have hchH : (∑ y ∈ Finset.range D, rowCh D H y) + (∑ x ∈ Finset.range D, colCh D H x) = 4 * (l : ℤ) := by
    rw [Finset.sum_congr rfl hrowH, Finset.sum_congr rfl hcolH]
    have hs1 : (∑ y ∈ Finset.range D, if y ∈ Finset.Ico y0 (y0 + l) then (2 : ℤ) else 0) = 2 * l := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : Finset.Ico y0 (y0 + l) ⊆ Finset.range D := fun y hy => by
        rw [Finset.mem_Ico] at hy; rw [Finset.mem_range]; omega
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Nat.card_Ico]; simp; ring
    have hs2 : (∑ x ∈ Finset.range D, if x ∈ Finset.Ico x0 (x0 + l) then (2 : ℤ) else 0) = 2 * l := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : Finset.Ico x0 (x0 + l) ⊆ Finset.range D := fun x hx => by
        rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Nat.card_Ico]; simp; ring
    rw [hs1, hs2]; ring
  constructor
  · have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 H ⟨hH_sub, hH_reg⟩
    dsimp only at hle
    rw [hH_hol, Finset.sum_singleton, hchH] at hle
    exact hle
  · let Hc := (Finset.range D ×ˢ Finset.range D) \ H
    have hHc_sub : Hc ⊆ Finset.range D ×ˢ Finset.range D := Finset.sdiff_subset
    have hHc_reg : ∀ q : Fin s × Fin s, ∀ x < l, ∀ y < l,
        (q.1.val * p + b + x, q.2.val * p + b + y) ∈ Hc ↔ (q.1.val * p + b, q.2.val * p + b) ∈ Hc := by
      intro q x hx y hy
      have hqa : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
      have hqb : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
      have h1 : (q.1.val * p + b + x, q.2.val * p + b + y) ∈ Finset.range D ×ˢ Finset.range D := by
        simp only [Finset.mem_product, Finset.mem_range]; exact ⟨by nlinarith, by nlinarith⟩
      have h2 : (q.1.val * p + b, q.2.val * p + b) ∈ Finset.range D ×ˢ Finset.range D := by
        simp only [Finset.mem_product, Finset.mem_range]; exact ⟨by nlinarith, by nlinarith⟩
      simp only [Hc, Finset.mem_sdiff, h1, h2, true_and, hH_reg q x hx y hy]
    have hHc_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ Hc) =
        Finset.univ.erase q0 := by
      ext q
      have hqa : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
      have hqb : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
      have h2 : (q.1.val * p + b, q.2.val * p + b) ∈ Finset.range D ×ˢ Finset.range D := by
        simp only [Finset.mem_product, Finset.mem_range]; exact ⟨by nlinarith, by nlinarith⟩
      have hmemH : (q.1.val * p + b, q.2.val * p + b) ∈ H ↔ q = q0 := by
        have := Finset.ext_iff.mp hH_hol q
        simpa using this
      simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, h2, hmemH, Finset.mem_erase, and_true]
    have hrowHc : ∀ y ∈ Finset.range D, rowCh D Hc y = rowCh D H y := by
      intro y hy
      rw [Finset.mem_range] at hy
      unfold rowCh crossed3
      have h0 : (0, y) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hDm : (D - 1, y) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have h0c : (0, y) ∈ Hc := by simp [Hc, hD, hy, h0]
      have hDmc : (D - 1, y) ∈ Hc := by simp [Hc, show D - 1 < D by omega, hy, hDm]
      have hsum : (∑ x ∈ Finset.range (D - 1), if ((x, y) ∈ Hc ↔ (x + 1, y) ∈ Hc) then (0 : ℤ) else 1) =
          (∑ x ∈ Finset.range (D - 1), if ((x, y) ∈ H ↔ (x + 1, y) ∈ H) then (0 : ℤ) else 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        have hx1 : (x, y) ∈ Finset.range D ×ˢ Finset.range D := by simp [Finset.mem_product, Finset.mem_range]; omega
        have hx2 : (x + 1, y) ∈ Finset.range D ×ˢ Finset.range D := by simp [Finset.mem_product, Finset.mem_range]; omega
        simp only [Hc, Finset.mem_sdiff, hx1, hx2, true_and, not_iff_not]
      rw [hsum]; simp [h0, hDm, h0c, hDmc]
    have hcolHc : ∀ x ∈ Finset.range D, colCh D Hc x = colCh D H x := by
      intro x hx
      rw [Finset.mem_range] at hx
      unfold colCh crossed3
      have h0 : (x, 0) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have hDm : (x, D - 1) ∉ H := by simp only [H, Finset.mem_product, Finset.mem_Ico]; omega
      have h0c : (x, 0) ∈ Hc := by simp [Hc, hD, hx, h0]
      have hDmc : (x, D - 1) ∈ Hc := by simp [Hc, show D - 1 < D by omega, hx, hDm]
      have hsum : (∑ y ∈ Finset.range (D - 1), if ((x, y) ∈ Hc ↔ (x, y + 1) ∈ Hc) then (0 : ℤ) else 1) =
          (∑ y ∈ Finset.range (D - 1), if ((x, y) ∈ H ↔ (x, y + 1) ∈ H) then (0 : ℤ) else 1) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        have hy1 : (x, y) ∈ Finset.range D ×ˢ Finset.range D := by simp [Finset.mem_product, Finset.mem_range]; omega
        have hy2 : (x, y + 1) ∈ Finset.range D ×ˢ Finset.range D := by simp [Finset.mem_product, Finset.mem_range]; omega
        simp only [Hc, Finset.mem_sdiff, hy1, hy2, true_and, not_iff_not]
      rw [hsum]; simp [h0, hDm, h0c, hDmc]
    have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 Hc ⟨hHc_sub, hHc_reg⟩
    dsimp only at hle
    rw [Finset.sum_congr rfl hrowHc, Finset.sum_congr rfl hcolHc, hchH, hHc_hol] at hle
    have htot := fits3_sum_zero s b l hs hb hl w hw
    have her := Finset.add_sum_erase Finset.univ w (Finset.mem_univ q0)
    linarith

private lemma pair_blocks_ge_4l (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (U : Finset (ℕ × ℕ)) (hU_reg : ∀ q : Fin s × Fin s, ∀ x < l, ∀ y < l,
      (q.1.val * (b + l) + b + x, q.2.val * (b + l) + b + y) ∈ U ↔
      (q.1.val * (b + l) + b, q.2.val * (b + l) + b) ∈ U)
    (q0 p0 : Fin s × Fin s) (hx : q0.1.val < p0.1.val) (hy : p0.2.val < q0.2.val)
    (hq_out : (q0.1.val * (b + l) + b, q0.2.val * (b + l) + b) ∉ U)
    (hp_in : (p0.1.val * (b + l) + b, p0.2.val * (b + l) + b) ∈ U) :
    let p := b + l
    let D := s * p + b
    4 * (l : ℤ) ≤
      (∑ y ∈ Finset.Ico (p0.2.val * p + b) (p0.2.val * p + b + l), rowCh D U y) +
      (∑ y ∈ Finset.Ico (q0.2.val * p + b) (q0.2.val * p + b + l), rowCh D U y) +
      (∑ x ∈ Finset.Ico (q0.1.val * p + b) (q0.1.val * p + b + l), colCh D U x) +
      (∑ x ∈ Finset.Ico (p0.1.val * p + b) (p0.1.val * p + b + l), colCh D U x) := by
  intro p D
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  have hp_cell : ∀ i < l, ∀ j < l, (p0.1.val * p + b + i, p0.2.val * p + b + j) ∈ U :=
    fun i hi j hj => (hU_reg p0 i hi j hj).mpr hp_in
  have hq_cell : ∀ i < l, ∀ j < l, (q0.1.val * p + b + i, q0.2.val * p + b + j) ∉ U :=
    fun i hi j hj hm => hq_out ((hU_reg q0 i hi j hj).mp hm)
  have hIco : ∀ (g : ℕ → ℤ) (a : ℕ), ∑ t ∈ Finset.Ico a (a + l), g t = ∑ i ∈ Finset.range l, g (a + i) := by
    intro g a; clear * -
    induction l with
    | zero => simp
    | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1, Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
  have h1 : (2 * l : ℤ) ≤
      (∑ y ∈ Finset.Ico (p0.2.val * p + b) (p0.2.val * p + b + l), rowCh D U y) +
      (∑ x ∈ Finset.Ico (q0.1.val * p + b) (q0.1.val * p + b + l), colCh D U x) := by
    rw [hIco, hIco, ← Finset.sum_add_distrib]
    calc (2 * l : ℤ) = ∑ _i ∈ Finset.range l, (2 : ℤ) := by simp; ring
      _ ≤ ∑ i ∈ Finset.range l, (rowCh D U (p0.2.val * p + b + i) + colCh D U (q0.1.val * p + b + i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hq1lt : q0.1.val * p + b + i < p0.1.val * p + b + i := by
          have : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
          have hp' : p = b + l := rfl; nlinarith
        have hp2lt : p0.2.val * p + b + i < q0.2.val * p + b + i := by
          have : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
          have hp' : p = b + l := rfl; nlinarith
        have hp1D : p0.1.val * p + b + i < D := by
          have : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
          have hp' : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
        have hq2D : q0.2.val * p + b + i < D := by
          have : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
          have hp' : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
        by_cases hc : (q0.1.val * p + b + i, p0.2.val * p + b + i) ∈ U
        · have hc2 := colCh_ge_two D U (q0.1.val * p + b + i) (p0.2.val * p + b + i)
            (q0.2.val * p + b + i) hp2lt hq2D hc (hq_cell i hi i hi)
          have hr0 := rowCh_nonneg D hD U (p0.2.val * p + b + i)
          linarith
        · have hr2 := rowCh_ge_two D U (p0.2.val * p + b + i) (q0.1.val * p + b + i)
            (p0.1.val * p + b + i) hq1lt hp1D hc (hp_cell i hi i hi)
          have hc0 := colCh_nonneg D hD U (q0.1.val * p + b + i)
          linarith
  have h2 : (2 * l : ℤ) ≤
      (∑ y ∈ Finset.Ico (q0.2.val * p + b) (q0.2.val * p + b + l), rowCh D U y) +
      (∑ x ∈ Finset.Ico (p0.1.val * p + b) (p0.1.val * p + b + l), colCh D U x) := by
    rw [hIco, hIco, ← Finset.sum_add_distrib]
    calc (2 * l : ℤ) = ∑ _i ∈ Finset.range l, (2 : ℤ) := by simp; ring
      _ ≤ ∑ i ∈ Finset.range l, (rowCh D U (q0.2.val * p + b + i) + colCh D U (p0.1.val * p + b + i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hq1lt : q0.1.val * p + b + i < p0.1.val * p + b + i := by
          have : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
          have hp' : p = b + l := rfl; nlinarith
        have hp2lt : p0.2.val * p + b + i < q0.2.val * p + b + i := by
          have : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
          have hp' : p = b + l := rfl; nlinarith
        have hp1D : p0.1.val * p + b + i < D := by
          have : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
          have hp' : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
        have hq2D : q0.2.val * p + b + i < D := by
          have : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
          have hp' : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
        by_cases hc : (p0.1.val * p + b + i, q0.2.val * p + b + i) ∈ U
        · have hr2 := rowCh_ge_two D U (q0.2.val * p + b + i) (q0.1.val * p + b + i)
            (p0.1.val * p + b + i) hq1lt hp1D (hq_cell i hi i hi) hc
          have hc0 := colCh_nonneg D hD U (p0.1.val * p + b + i)
          linarith
        · have hc2 := colCh_ge_two D U (p0.1.val * p + b + i) (p0.2.val * p + b + i)
            (q0.2.val * p + b + i) hp2lt hq2D (hp_cell i hi i hi) hc
          have hr0 := rowCh_nonneg D hD U (q0.2.val * p + b + i)
          linarith
  linarith

private def srcIdx {m n : ℕ} (i : Fin m) : Fin (m + n) := ⟨i.val, by omega⟩
private def snkIdx {m n : ℕ} (j : Fin n) : Fin (m + n) := ⟨m + j.val, by omega⟩

private lemma sum_fin_add {m n : ℕ} (f : Fin (m + n) → ℤ) :
    ∑ u : Fin (m + n), f u = (∑ i : Fin m, f (srcIdx i)) + (∑ j : Fin n, f (snkIdx j)) := by
  let heq : Fin (m + n) ≃ Fin m ⊕ Fin n :=
    { toFun := fun u => if h : u.val < m then Sum.inl ⟨u.val, h⟩ else Sum.inr ⟨u.val - m, by omega⟩
      invFun := fun s => s.elim srcIdx snkIdx
      left_inv := fun u => by
        by_cases h : u.val < m
        · simp [h, srcIdx]
        · ext; simp [h, snkIdx]; omega
      right_inv := fun s => by
        rcases s with i | j
        · simp [srcIdx, i.isLt]
        · simp [snkIdx] }
  rw [← Fintype.sum_equiv heq.symm (fun s => f (heq.symm s)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

private def goodFam (m n : ℕ) (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) : Prop :=
  ∀ d : Option (Fin m × Fin n),
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : Fin (m + n), ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : Fin m × Fin n, d = some e →
        (i.val, j.val) ≠ (e.1.val, m + e.2.val)

private def accepts3 (m n b l : ℕ)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) : Prop :=
  ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
    fits3 (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)

private lemma fits_bipartite_iff (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) :
    let K : ℤ := ((2 * l / 3 : ℕ) : ℤ)
    let x : Fin m → ℤ := fun i => -z (srcIdx i)
    let y : Fin n → ℤ := fun j => z (snkIdx j)
    fits3 (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0) ↔
      (∑ i : Fin m, x i = ∑ j : Fin n, y j) ∧
      (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ K) ∧
      (∀ j : Fin n, 0 ≤ y j ∧ y j ≤ K) ∧
      (∀ e : Fin m × Fin n, d = some e → x e.1 + y e.2 ≤ ∑ i : Fin m, x i) := by
  intro K x y
  have hs : 2 ≤ m + n := by omega
  have hpinj1 : Function.Injective (fun i => (p d i).1) := (hp d).1
  have hpinj2 : Function.Injective (fun i => (p d i).2) := (hp d).2.1
  have hpinj : Function.Injective (p d) := fun a b hab => hpinj1 (congrArg Prod.fst hab)
  have hnw_iff := (hp d).2.2
  let w : Fin (m + n) × Fin (m + n) → ℤ := fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0
  have hw_at : ∀ u : Fin (m + n), w (p d u) = z u := by
    intro u; dsimp only [w]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [show p d v ≠ p d u from fun h => hvu (hpinj h)]
    · intro h; exact (h (Finset.mem_univ u)).elim
  have hsum_w : ∀ S : Finset (Fin (m + n) × Fin (m + n)),
      ∑ h ∈ S, w h = ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => p d i ∈ S), z i := by
    intro S
    dsimp only [w]
    rw [Finset.sum_comm]
    have hpt : ∀ i : Fin (m + n), (∑ h ∈ S, if p d i = h then z i else 0) = if p d i ∈ S then z i else 0 := by
      intro i
      have h1 : ∀ h : Fin (m + n) × Fin (m + n), (if p d i = h then z i else 0) = if h = p d i then z i else 0 := by
        intro h; by_cases he : p d i = h
        · simp [he]
        · simp [he, Ne.symm he]
      simp_rw [h1]
      simp
    simp_rw [hpt, ← Finset.sum_filter]
  have hK_iff : ∀ v : ℤ, 6 * v ≤ 4 * (l : ℤ) ↔ v ≤ K := by
    intro v; dsimp only [K]; omega
  constructor
  · intro hw
    have hsum0 : ∑ i : Fin m, x i = ∑ j : Fin n, y j := by
      have h0 := fits3_sum_zero (m + n) b l hs hb hl w hw
      rw [hsum_w Finset.univ] at h0
      have hfilt : Finset.univ.filter (fun i : Fin (m + n) => p d i ∈ (Finset.univ : Finset _)) = Finset.univ := by
        ext i; simp
      rw [hfilt, sum_fin_add z] at h0
      have hxsum : ∑ i : Fin m, x i = -∑ i : Fin m, z (srcIdx i) := by
        dsimp only [x]; rw [Finset.sum_neg_distrib]
      dsimp only [y]; omega
    have hx_bounds : ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ K := by
      intro i
      constructor
      · have hle := fits3_nw_le (m + n) b l hs hb hl w hw ((p d (srcIdx i)).1.val + 1) (p d (srcIdx i)).2.val
          (Nat.succ_le_of_lt (p d (srcIdx i)).1.isLt) (le_of_lt (p d (srcIdx i)).2.isLt)
        rw [hsum_w] at hle
        have hf : Finset.univ.filter (fun u : Fin (m + n) => p d u ∈
            Finset.univ.filter (fun q : Fin (m + n) × Fin (m + n) =>
              q.1.val < (p d (srcIdx i)).1.val + 1 ∧ (p d (srcIdx i)).2.val ≤ q.2.val)) = {srcIdx i} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            by_contra hne
            have hne1 : (p d u).1.val ≠ (p d (srcIdx i)).1.val := fun e => hne (hpinj1 (Fin.ext e))
            have hne2 : (p d u).2.val ≠ (p d (srcIdx i)).2.val := fun e => hne (hpinj2 (Fin.ext e))
            have hnw := (hnw_iff u (srcIdx i)).mp ⟨by change (p d u).1.val < (p d (srcIdx i)).1.val; omega,
              by change (p d (srcIdx i)).2.val < (p d u).2.val; omega⟩
            have : (srcIdx (n := n) i).val < m := i.isLt
            omega
          · rintro rfl; exact ⟨by omega, le_rfl⟩
        rw [hf, Finset.sum_singleton] at hle
        dsimp only [x]; omega
      · have hle := (fits3_single_le (m + n) b l hs hb hl w hw (p d (srcIdx i))).2
        rw [hw_at] at hle
        have : 6 * x i ≤ 4 * (l : ℤ) := by dsimp only [x]; linarith
        exact (hK_iff (x i)).mp this
    have hy_bounds : ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ K := by
      intro j
      constructor
      · have hge := fits3_se_ge (m + n) b l hs hb hl w hw (p d (snkIdx j)).1.val ((p d (snkIdx j)).2.val + 1)
          (le_of_lt (p d (snkIdx j)).1.isLt) (Nat.succ_le_of_lt (p d (snkIdx j)).2.isLt)
        rw [hsum_w] at hge
        have hf : Finset.univ.filter (fun u : Fin (m + n) => p d u ∈
            Finset.univ.filter (fun q : Fin (m + n) × Fin (m + n) =>
              (p d (snkIdx j)).1.val ≤ q.1.val ∧ q.2.val < (p d (snkIdx j)).2.val + 1)) = {snkIdx j} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            by_contra hne
            have hne1 : (p d u).1.val ≠ (p d (snkIdx j)).1.val := fun e => hne (hpinj1 (Fin.ext e))
            have hne2 : (p d u).2.val ≠ (p d (snkIdx j)).2.val := fun e => hne (hpinj2 (Fin.ext e))
            have hnw := (hnw_iff (snkIdx j) u).mp ⟨by change (p d (snkIdx j)).1.val < (p d u).1.val; omega,
              by change (p d u).2.val < (p d (snkIdx j)).2.val; omega⟩
            have : m ≤ (snkIdx (m := m) j).val := by dsimp only [snkIdx]; omega
            omega
          · rintro rfl; exact ⟨le_rfl, by omega⟩
        rw [hf, Finset.sum_singleton] at hge
        exact hge
      · have hle := (fits3_single_le (m + n) b l hs hb hl w hw (p d (snkIdx j))).1
        rw [hw_at] at hle
        exact (hK_iff (y j)).mp hle
    refine ⟨hsum0, hx_bounds, hy_bounds, ?_⟩
    intro e hd
    have hnotnw : ¬((p d (srcIdx e.1)).1 < (p d (snkIdx e.2)).1 ∧ (p d (snkIdx e.2)).2 < (p d (srcIdx e.1)).2) := by
      intro h
      have hbad := (hnw_iff (srcIdx e.1) (snkIdx e.2)).mp h
      exact hbad.2.2 e hd rfl
    have hne_idx : srcIdx e.1 ≠ snkIdx e.2 := by
      intro h; have := congrArg Fin.val h; dsimp only [srcIdx, snkIdx] at this; have := e.1.isLt; omega
    have hne1 : (p d (srcIdx e.1)).1.val ≠ (p d (snkIdx e.2)).1.val := fun h => hne_idx (hpinj1 (Fin.ext h))
    have hne2 : (p d (srcIdx e.1)).2.val ≠ (p d (snkIdx e.2)).2.val := fun h => hne_idx (hpinj2 (Fin.ext h))
    have hsplit_e : (p d (snkIdx e.2)).1.val < (p d (srcIdx e.1)).1.val ∨
        (p d (srcIdx e.1)).2.val < (p d (snkIdx e.2)).2.val := by
      by_contra h
      push_neg at h
      exact hnotnw ⟨by change (p d (srcIdx e.1)).1.val < (p d (snkIdx e.2)).1.val; omega,
        by change (p d (snkIdx e.2)).2.val < (p d (srcIdx e.1)).2.val; omega⟩
    have hsum_target : ∀ S : Finset (Fin (m + n)),
        (∀ i : Fin m, srcIdx i ∈ S ↔ i ≠ e.1) →
        (∀ j : Fin n, snkIdx j ∈ S ↔ j = e.2) →
        ∑ u ∈ S, z u = y e.2 - ((∑ i : Fin m, x i) - x e.1) := by
      intro S hS1 hS2
      have h1 : ∑ u ∈ S, z u = ∑ u : Fin (m + n), if u ∈ S then z u else 0 := by
        rw [← Finset.sum_filter]; simp
      rw [h1, sum_fin_add]
      have ha : (∑ i : Fin m, if srcIdx i ∈ S then z (srcIdx i) else 0) =
          -(∑ i : Fin m, x i) + x e.1 := by
        have hpt : ∀ i : Fin m, (if srcIdx i ∈ S then z (srcIdx i) else 0) =
            if i = e.1 then 0 else -x i := by
          intro i; simp only [hS1 i, x]; by_cases hi : i = e.1 <;> simp [hi]
        simp_rw [hpt]
        have hsum_neg : (∑ i : Fin m, if i = e.1 then (0 : ℤ) else -x i) =
            (∑ i : Fin m, -x i) - (-x e.1) := by
          have her := Finset.add_sum_erase Finset.univ (fun i : Fin m => -x i) (Finset.mem_univ e.1)
          have h2 : (∑ i : Fin m, if i = e.1 then (0 : ℤ) else -x i) = ∑ i ∈ Finset.univ.erase e.1, (-x i) := by
            have hpt' : ∀ i : Fin m, (if i = e.1 then (0 : ℤ) else -x i) = if i ≠ e.1 then -x i else 0 := by
              intro i; by_cases hi : i = e.1 <;> simp [hi]
            simp_rw [hpt', ← Finset.sum_filter]
            congr 1; ext i; simp [Finset.mem_erase]
          linarith
        rw [hsum_neg, Finset.sum_neg_distrib]; ring
      have hb' : (∑ j : Fin n, if snkIdx j ∈ S then z (snkIdx j) else 0) = y e.2 := by
        have hpt : ∀ j : Fin n, (if snkIdx j ∈ S then z (snkIdx j) else 0) = if j = e.2 then y j else 0 := by
          intro j; simp only [hS2 j, y]
        simp_rw [hpt]; simp
      rw [ha, hb']; ring
    rcases hsplit_e with hxlt | hylt
    · have hle := fits3_nw_le (m + n) b l hs hb hl w hw ((p d (snkIdx e.2)).1.val + 1) 0
        (Nat.succ_le_of_lt (p d (snkIdx e.2)).1.isLt) (Nat.zero_le _)
      rw [hsum_w] at hle
      let S := Finset.univ.filter (fun u : Fin (m + n) => p d u ∈
        Finset.univ.filter (fun q : Fin (m + n) × Fin (m + n) => q.1.val < (p d (snkIdx e.2)).1.val + 1 ∧ 0 ≤ q.2.val))
      have hS1 : ∀ i : Fin m, srcIdx i ∈ S ↔ i ≠ e.1 := by
        intro i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, and_true]
        constructor
        · intro h hi; subst hi; omega
        · intro hi
          have hnw := (hnw_iff (srcIdx i) (snkIdx e.2)).mpr ⟨i.isLt, by dsimp only [snkIdx]; omega, fun e' hd' => by
            rw [hd] at hd'; cases hd'; intro heq
            have h1 := congrArg Prod.fst heq; dsimp only [srcIdx] at h1; exact hi (Fin.ext h1)⟩
          have : (p d (srcIdx i)).1.val < (p d (snkIdx e.2)).1.val := hnw.1
          omega
      have hS2 : ∀ j : Fin n, snkIdx j ∈ S ↔ j = e.2 := by
        intro j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, and_true]
        constructor
        · intro h; by_contra hj
          have hnw := (hnw_iff (srcIdx e.1) (snkIdx j)).mpr ⟨e.1.isLt, by dsimp only [snkIdx]; omega, fun e' hd' => by
            rw [hd] at hd'; cases hd'; intro heq
            have h2 := congrArg Prod.snd heq; dsimp only [snkIdx] at h2; exact hj (Fin.ext (by omega))⟩
          have : (p d (srcIdx e.1)).1.val < (p d (snkIdx j)).1.val := hnw.1
          omega
        · rintro rfl; omega
      have hst := hsum_target S hS1 hS2
      change ∑ u ∈ S, z u ≤ 0 at hle
      linarith
    · have hle := fits3_nw_le (m + n) b l hs hb hl w hw (m + n) (p d (snkIdx e.2)).2.val le_rfl (le_of_lt (p d (snkIdx e.2)).2.isLt)
      rw [hsum_w] at hle
      let S := Finset.univ.filter (fun u : Fin (m + n) => p d u ∈
        Finset.univ.filter (fun q : Fin (m + n) × Fin (m + n) => q.1.val < m + n ∧ (p d (snkIdx e.2)).2.val ≤ q.2.val))
      have hS1 : ∀ i : Fin m, srcIdx i ∈ S ↔ i ≠ e.1 := by
        intro i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, (p d (srcIdx i)).1.isLt, true_and]
        constructor
        · intro h hi; subst hi; omega
        · intro hi
          have hnw := (hnw_iff (srcIdx i) (snkIdx e.2)).mpr ⟨i.isLt, by dsimp only [snkIdx]; omega, fun e' hd' => by
            rw [hd] at hd'; cases hd'; intro heq
            have h1 := congrArg Prod.fst heq; dsimp only [srcIdx] at h1; exact hi (Fin.ext h1)⟩
          have : (p d (snkIdx e.2)).2.val < (p d (srcIdx i)).2.val := hnw.2
          omega
      have hS2 : ∀ j : Fin n, snkIdx j ∈ S ↔ j = e.2 := by
        intro j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, (p d (snkIdx j)).1.isLt, true_and]
        constructor
        · intro h; by_contra hj
          have hnw := (hnw_iff (srcIdx e.1) (snkIdx j)).mpr ⟨e.1.isLt, by dsimp only [snkIdx]; omega, fun e' hd' => by
            rw [hd] at hd'; cases hd'; intro heq
            have h2 := congrArg Prod.snd heq; dsimp only [snkIdx] at h2; exact hj (Fin.ext (by omega))⟩
          have : (p d (snkIdx j)).2.val < (p d (srcIdx e.1)).2.val := hnw.2
          omega
        · rintro rfl; exact le_rfl
      have hst := hsum_target S hS1 hS2
      change ∑ u ∈ S, z u ≤ 0 at hle
      linarith
  · rintro ⟨hsum0, hx_bd, hy_bd, hcut_e⟩
    let pitch := b + l
    let D := (m + n) * pitch + b
    have hD : 0 < D := by dsimp only [D, pitch]; nlinarith
    refine (fits3_iff_charge (m + n) b l hs hb hl w).mpr ⟨?_, ?_⟩
    · rw [hsum_w Finset.univ]
      have hf : Finset.univ.filter (fun i : Fin (m + n) => p d i ∈ (Finset.univ : Finset _)) = Finset.univ := by ext i; simp
      rw [hf, sum_fin_add z]
      have hxsum : ∑ i : Fin m, x i = -∑ i : Fin m, z (srcIdx i) := by
        dsimp only [x]; rw [Finset.sum_neg_distrib]
      dsimp only [y] at hsum0; omega
    · intro U hU
      let holesU := Finset.univ.filter (fun q : Fin (m + n) × Fin (m + n) => (q.1.val * pitch + b, q.2.val * pitch + b) ∈ U)
      change 6 * ∑ q ∈ holesU, w q ≤ (∑ y0 ∈ Finset.range D, rowCh D U y0) + (∑ x0 ∈ Finset.range D, colCh D U x0)
      have hch_nn : 0 ≤ (∑ y0 ∈ Finset.range D, rowCh D U y0) + (∑ x0 ∈ Finset.range D, colCh D U x0) := by
        exact add_nonneg (Finset.sum_nonneg fun y0 _ => rowCh_nonneg D hD U y0)
          (Finset.sum_nonneg fun x0 _ => colCh_nonneg D hD U x0)
      let A : Finset (Fin m) := Finset.univ.filter (fun i => p d (srcIdx i) ∈ holesU)
      let Ac : Finset (Fin m) := Finset.univ.filter (fun i => p d (srcIdx i) ∉ holesU)
      let B : Finset (Fin n) := Finset.univ.filter (fun j => p d (snkIdx j) ∈ holesU)
      have hsum_AB : ∑ q ∈ holesU, w q = (∑ j ∈ B, y j) - (∑ i ∈ A, x i) := by
        rw [hsum_w holesU]
        have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin (m + n) => p d u ∈ holesU), z u =
            ∑ u : Fin (m + n), if p d u ∈ holesU then z u else 0 := by
          rw [← Finset.sum_filter]
        rw [h1, sum_fin_add]
        have ha : (∑ i : Fin m, if p d (srcIdx i) ∈ holesU then z (srcIdx i) else 0) = -(∑ i ∈ A, x i) := by
          rw [← Finset.sum_neg_distrib]
          have h2 : ∑ i ∈ A, (-x i) = ∑ i : Fin m, if p d (srcIdx i) ∈ holesU then -x i else 0 := by
            rw [← Finset.sum_filter]
          rw [h2]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [x]; simp
        have hb' : (∑ j : Fin n, if p d (snkIdx j) ∈ holesU then z (snkIdx j) else 0) = ∑ j ∈ B, y j := by
          rw [← Finset.sum_filter]
        rw [ha, hb']; ring
      have hsum_Ac : ∑ i ∈ A, x i + ∑ i ∈ Ac, x i = ∑ i : Fin m, x i :=
        Finset.sum_filter_add_sum_filter_not Finset.univ _ x
      have hbound_B : ∑ q ∈ holesU, w q ≤ (B.card : ℤ) * K := by
        rw [hsum_AB]
        have h1 : ∑ j ∈ B, y j ≤ (B.card : ℤ) * K := by
          calc ∑ j ∈ B, y j ≤ ∑ _j ∈ B, K := Finset.sum_le_sum fun j _ => (hy_bd j).2
            _ = (B.card : ℤ) * K := by simp
        have h2 : 0 ≤ ∑ i ∈ A, x i := Finset.sum_nonneg fun i _ => (hx_bd i).1
        linarith
      have hbound_Ac : ∑ q ∈ holesU, w q ≤ (Ac.card : ℤ) * K := by
        rw [hsum_AB]
        have h1 : ∑ j ∈ B, y j ≤ ∑ j : Fin n, y j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun j _ _ => (hy_bd j).1)
        have h2 : ∑ i ∈ Ac, x i ≤ (Ac.card : ℤ) * K := by
          calc ∑ i ∈ Ac, x i ≤ ∑ _i ∈ Ac, K := Finset.sum_le_sum fun i _ => (hx_bd i).2
            _ = (Ac.card : ℤ) * K := by simp
        linarith
      have h6K : 6 * K ≤ 4 * (l : ℤ) := by dsimp only [K]; omega
      have hmatch_charge : ∀ (r : ℕ) (f : Fin r → Fin m) (g : Fin r → Fin n),
          Function.Injective f → Function.Injective g →
          (∀ t, f t ∈ Ac ∧ g t ∈ B ∧ ∀ e : Fin m × Fin n, d = some e → (f t, g t) ≠ e) →
          (r : ℤ) * (4 * (l : ℤ)) ≤ (∑ y0 ∈ Finset.range D, rowCh D U y0) + (∑ x0 ∈ Finset.range D, colCh D U x0) := by
        intro r f g hf_inj hg_inj hfg
        let pts : Fin r ⊕ Fin r → Fin (m + n) := Sum.elim (fun t => srcIdx (f t)) (fun t => snkIdx (g t))
        have hpts_inj : Function.Injective pts := by
          intro a1 a2 heq
          rcases a1 with t1 | t1 <;> rcases a2 with t2 | t2
          · simp only [pts, Sum.elim_inl] at heq
            have h1 := congrArg Fin.val heq; dsimp only [srcIdx] at h1
            exact congrArg Sum.inl (hf_inj (Fin.ext h1))
          · simp only [pts, Sum.elim_inl, Sum.elim_inr] at heq
            have h1 := congrArg Fin.val heq; dsimp only [srcIdx, snkIdx] at h1; have := (f t1).isLt; omega
          · simp only [pts, Sum.elim_inl, Sum.elim_inr] at heq
            have h1 := congrArg Fin.val heq; dsimp only [srcIdx, snkIdx] at h1; have := (f t2).isLt; omega
          · simp only [pts, Sum.elim_inr] at heq
            have h1 := congrArg Fin.val heq; dsimp only [snkIdx] at h1
            exact congrArg Sum.inr (hg_inj (Fin.ext (by omega)))
        let rowBlk : Fin r ⊕ Fin r → Finset ℕ := fun u =>
          Finset.Ico ((p d (pts u)).2.val * pitch + b) ((p d (pts u)).2.val * pitch + b + l)
        let colBlk : Fin r ⊕ Fin r → Finset ℕ := fun u =>
          Finset.Ico ((p d (pts u)).1.val * pitch + b) ((p d (pts u)).1.val * pitch + b + l)
        have hrow_disj : ∀ u1 u2 : Fin r ⊕ Fin r, u1 ≠ u2 → Disjoint (rowBlk u1) (rowBlk u2) := by
          intro u1 u2 hne
          rw [Finset.disjoint_left]
          intro y0 hy1 hy2
          simp only [rowBlk, Finset.mem_Ico] at hy1 hy2
          have hne_y : (p d (pts u1)).2.val ≠ (p d (pts u2)).2.val := fun e => hne (hpts_inj (hpinj2 (Fin.ext e)))
          have hp' : pitch = b + l := rfl
          rcases lt_or_gt_of_ne hne_y with hlt | hgt
          · have : ((p d (pts u1)).2.val + 1) * pitch ≤ (p d (pts u2)).2.val * pitch := Nat.mul_le_mul_right pitch hlt
            nlinarith
          · have : ((p d (pts u2)).2.val + 1) * pitch ≤ (p d (pts u1)).2.val * pitch := Nat.mul_le_mul_right pitch hgt
            nlinarith
        have hcol_disj : ∀ u1 u2 : Fin r ⊕ Fin r, u1 ≠ u2 → Disjoint (colBlk u1) (colBlk u2) := by
          intro u1 u2 hne
          rw [Finset.disjoint_left]
          intro x0 hx1 hx2
          simp only [colBlk, Finset.mem_Ico] at hx1 hx2
          have hne_x : (p d (pts u1)).1.val ≠ (p d (pts u2)).1.val := fun e => hne (hpts_inj (hpinj1 (Fin.ext e)))
          have hp' : pitch = b + l := rfl
          rcases lt_or_gt_of_ne hne_x with hlt | hgt
          · have : ((p d (pts u1)).1.val + 1) * pitch ≤ (p d (pts u2)).1.val * pitch := Nat.mul_le_mul_right pitch hlt
            nlinarith
          · have : ((p d (pts u2)).1.val + 1) * pitch ≤ (p d (pts u1)).1.val * pitch := Nat.mul_le_mul_right pitch hgt
            nlinarith
        have hrow_sub : Finset.univ.biUnion rowBlk ⊆ Finset.range D := by
          intro y0 hy0
          rcases Finset.mem_biUnion.mp hy0 with ⟨u, _, hyu⟩
          simp only [rowBlk, Finset.mem_Ico] at hyu
          rw [Finset.mem_range]
          have : ((p d (pts u)).2.val + 1) * pitch ≤ (m + n) * pitch := Nat.mul_le_mul_right pitch (p d (pts u)).2.isLt
          have hp' : pitch = b + l := rfl; have hD' : D = (m + n) * pitch + b := rfl; nlinarith
        have hcol_sub : Finset.univ.biUnion colBlk ⊆ Finset.range D := by
          intro x0 hx0
          rcases Finset.mem_biUnion.mp hx0 with ⟨u, _, hxu⟩
          simp only [colBlk, Finset.mem_Ico] at hxu
          rw [Finset.mem_range]
          have : ((p d (pts u)).1.val + 1) * pitch ≤ (m + n) * pitch := Nat.mul_le_mul_right pitch (p d (pts u)).1.isLt
          have hp' : pitch = b + l := rfl; have hD' : D = (m + n) * pitch + b := rfl; nlinarith
        have hRle : (∑ u : Fin r ⊕ Fin r, ∑ y0 ∈ rowBlk u, rowCh D U y0) ≤ ∑ y0 ∈ Finset.range D, rowCh D U y0 := by
          rw [← Finset.sum_biUnion (fun u1 _ u2 _ hne => hrow_disj u1 u2 hne)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hrow_sub (fun y0 _ _ => rowCh_nonneg D hD U y0)
        have hCle : (∑ u : Fin r ⊕ Fin r, ∑ x0 ∈ colBlk u, colCh D U x0) ≤ ∑ x0 ∈ Finset.range D, colCh D U x0 := by
          rw [← Finset.sum_biUnion (fun u1 _ u2 _ hne => hcol_disj u1 u2 hne)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hcol_sub (fun x0 _ _ => colCh_nonneg D hD U x0)
        have hsum_pairs : (r : ℤ) * (4 * (l : ℤ)) ≤
            (∑ u : Fin r ⊕ Fin r, ∑ y0 ∈ rowBlk u, rowCh D U y0) +
            (∑ u : Fin r ⊕ Fin r, ∑ x0 ∈ colBlk u, colCh D U x0) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hrearr :
              ((∑ t : Fin r, ∑ y0 ∈ rowBlk (Sum.inl t), rowCh D U y0) +
               (∑ t : Fin r, ∑ y0 ∈ rowBlk (Sum.inr t), rowCh D U y0)) +
              ((∑ t : Fin r, ∑ x0 ∈ colBlk (Sum.inl t), colCh D U x0) +
               (∑ t : Fin r, ∑ x0 ∈ colBlk (Sum.inr t), colCh D U x0)) =
              ∑ t : Fin r,
                ((∑ y0 ∈ rowBlk (Sum.inr t), rowCh D U y0) +
                 (∑ y0 ∈ rowBlk (Sum.inl t), rowCh D U y0) +
                 (∑ x0 ∈ colBlk (Sum.inl t), colCh D U x0) +
                 (∑ x0 ∈ colBlk (Sum.inr t), colCh D U x0)) := by
            simp only [Finset.sum_add_distrib]; ring
          rw [hrearr]
          calc (r : ℤ) * (4 * (l : ℤ)) = ∑ _t : Fin r, (4 * (l : ℤ)) := by simp
            _ ≤ _ := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hnw := (hnw_iff (srcIdx (f t)) (snkIdx (g t))).mpr ⟨(f t).isLt, by dsimp only [snkIdx]; omega,
                fun e hd' heq => (hfg t).2.2 e hd' (Prod.ext (Fin.ext (congrArg Prod.fst heq))
                  (Fin.ext (by have := congrArg Prod.snd heq; dsimp only [snkIdx] at this; dsimp only; omega)))⟩
              have hqout : ((p d (srcIdx (f t))).1.val * pitch + b, (p d (srcIdx (f t))).2.val * pitch + b) ∉ U := by
                have hfA := (Finset.mem_filter.mp (hfg t).1).2
                intro hm; exact hfA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              have hpin : ((p d (snkIdx (g t))).1.val * pitch + b, (p d (snkIdx (g t))).2.val * pitch + b) ∈ U :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (hfg t).2.1).2).2
              exact pair_blocks_ge_4l (m + n) b l hs hb hl U hU.2 (p d (srcIdx (f t))) (p d (snkIdx (g t)))
                hnw.1 hnw.2 hqout hpin
        linarith
      let r := min Ac.card B.card
      have hr_le : ∑ q ∈ holesU, w q ≤ (r : ℤ) * K := by
        dsimp only [r]
        by_cases hle : Ac.card ≤ B.card
        · rw [min_eq_left hle]; exact hbound_Ac
        · rw [min_eq_right (le_of_not_ge hle)]; exact hbound_B
      by_cases hr0 : r = 0
      · rw [hr0] at hr_le; simp at hr_le; linarith
      · by_cases hr1 : r = 1
        · by_cases hex : ∃ i ∈ Ac, ∃ j ∈ B, ∀ e : Fin m × Fin n, d = some e → (i, j) ≠ e
          · obtain ⟨i0, hi0, j0, hj0, hne_e⟩ := hex
            have hmc := hmatch_charge 1 (fun _ => i0) (fun _ => j0)
              (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b)
              (fun _ => ⟨hi0, hj0, hne_e⟩)
            rw [hr1] at hr_le; simp at hr_le hmc; linarith
          · push_neg at hex
            have hAc_ne : Ac.Nonempty := Finset.card_pos.mp (by omega)
            have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨i0, hi0⟩ := hAc_ne
            obtain ⟨j0, hj0⟩ := hB_ne
            obtain ⟨e0, hde0, he0⟩ := hex i0 hi0 j0 hj0
            have hAc_eq : Ac = {e0.1} := by
              ext i
              simp only [Finset.mem_singleton]
              constructor
              · intro hi
                obtain ⟨e1, hde1, he1⟩ := hex i hi j0 hj0
                rw [hde0] at hde1; cases hde1; exact congrArg Prod.fst he1
              · rintro rfl; rw [← congrArg Prod.fst he0]; exact hi0
            have hB_eq : B = {e0.2} := by
              ext j
              simp only [Finset.mem_singleton]
              constructor
              · intro hj
                obtain ⟨e1, hde1, he1⟩ := hex i0 hi0 j hj
                rw [hde0] at hde1; cases hde1; exact congrArg Prod.snd he1
              · rintro rfl; rw [← congrArg Prod.snd he0]; exact hj0
            have hcut := hcut_e e0 hde0
            rw [hAc_eq, Finset.sum_singleton] at hsum_Ac
            rw [hsum_AB, hB_eq, Finset.sum_singleton]
            linarith
        · have hr2 : 2 ≤ r := by omega
          obtain ⟨Ac0, hAc0_sub, hAc0_card⟩ := Finset.exists_subset_card_eq (min_le_left Ac.card B.card)
          obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq (min_le_right Ac.card B.card)
          have heA : Nonempty (Fin r ≃ {i // i ∈ Ac0}) := by
            rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hAc0_card]
          have heB : Nonempty (Fin r ≃ {j // j ∈ B0}) := by
            rw [← Fintype.card_eq, Fintype.card_fin, Fintype.card_coe, hB0_card]
          obtain ⟨eA⟩ := heA
          obtain ⟨eB⟩ := heB
          let f0 : Fin r → Fin m := fun t => (eA t).val
          let g0 : Fin r → Fin n := fun t => (eB t).val
          have hf0_inj : Function.Injective f0 := fun a b h => eA.injective (Subtype.ext h)
          have hg0_inj : Function.Injective g0 := fun a b h => eB.injective (Subtype.ext h)
          have hmc : (r : ℤ) * (4 * (l : ℤ)) ≤
              (∑ y0 ∈ Finset.range D, rowCh D U y0) + (∑ x0 ∈ Finset.range D, colCh D U x0) := by
            by_cases hbad : ∃ t0 : Fin r, ∃ e : Fin m × Fin n, d = some e ∧ (f0 t0, g0 t0) = e
            · obtain ⟨t0, e, hd, hte⟩ := hbad
              let t1 : Fin r := ⟨(t0.val + 1) % r, Nat.mod_lt _ (by omega)⟩
              have ht01 : t0 ≠ t1 := by
                intro h; have := congrArg Fin.val h; dsimp only [t1] at this
                by_cases hlt : t0.val + 1 < r
                · rw [Nat.mod_eq_of_lt hlt] at this; omega
                · have hteq : t0.val + 1 = r := by omega
                  rw [hteq, Nat.mod_self] at this; omega
              let g1 : Fin r → Fin n := fun t => g0 (Equiv.swap t0 t1 t)
              have hg1_inj : Function.Injective g1 := hg0_inj.comp (Equiv.swap t0 t1).injective
              refine hmatch_charge r f0 g1 hf0_inj hg1_inj fun t => ⟨hAc0_sub (eA t).property, hB0_sub (eB _).property, ?_⟩
              intro e' hd' heq
              rw [hd] at hd'; cases hd'
              have hf_eq : f0 t = f0 t0 := (congrArg Prod.fst heq).trans (congrArg Prod.fst hte).symm
              have ht_eq : t = t0 := hf0_inj hf_eq
              rw [ht_eq] at heq
              have hg_eq : g0 t1 = g0 t0 := by
                have := (congrArg Prod.snd heq).trans (congrArg Prod.snd hte).symm
                simpa [g1] using this
              exact ht01 (hg0_inj hg_eq).symm
            · push_neg at hbad
              exact hmatch_charge r f0 g0 hf0_inj hg0_inj fun t =>
                ⟨hAc0_sub (eA t).property, hB0_sub (eB t).property, hbad t⟩
          have hr_mul : 6 * ((r : ℤ) * K) ≤ (r : ℤ) * (4 * (l : ℤ)) := by nlinarith
          linarith


private def disagrees3 (m n b l : ℕ)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (A : Fin (m + n) → Set ℤ) (e : Fin m × Fin n) : Prop :=
  accepts3 m n b l p (some e) A ≠ accepts3 m n b l p none A

private lemma accepts3_some_imp_none (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (A : Fin (m + n) → Set ℤ) (e : Fin m × Fin n) :
    accepts3 m n b l p (some e) A → accepts3 m n b l p none A := by
  rintro ⟨z, hzA, hfit⟩
  have h1 := (fits_bipartite_iff m n b l hm hmn hb hl p hp (some e) z).mp hfit
  refine ⟨z, hzA, (fits_bipartite_iff m n b l hm hmn hb hl p hp none z).mpr ?_⟩
  exact ⟨h1.1, h1.2.1, h1.2.2.1, fun _ h => by cases h⟩

private lemma disagrees3_iff (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (A : Fin (m + n) → Set ℤ) (e : Fin m × Fin n) :
    disagrees3 m n b l p A e ↔ accepts3 m n b l p none A ∧ ¬ accepts3 m n b l p (some e) A := by
  unfold disagrees3
  constructor
  · intro hne
    by_cases h0 : accepts3 m n b l p none A
    · refine ⟨h0, fun hs => hne (propext ⟨fun _ => h0, fun _ => hs⟩)⟩
    · exfalso
      have hs : ¬ accepts3 m n b l p (some e) A := fun h => h0 (accepts3_some_imp_none m n b l hm hmn hb hl p hp A e h)
      exact hne (propext ⟨fun h => (hs h).elim, fun h => (h0 h).elim⟩)
  · rintro ⟨h0, hs⟩ heq
    exact hs (heq.mpr h0)

private lemma disagrees_is_star (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (A : Fin (m + n) → Set ℤ) :
    (∃ i0 : Fin m, (∀ e, disagrees3 m n b l p A e → e.1 = i0) ∧
      ∀ S : Finset (Fin n), (∀ j ∈ S, disagrees3 m n b l p A (i0, j)) → S.card ≤ 2 * l / 3) ∨
    (∃ j0 : Fin n, (∀ e, disagrees3 m n b l p A e → e.2 = j0) ∧
      ∀ S : Finset (Fin m), (∀ i ∈ S, disagrees3 m n b l p A (i, j0)) → S.card ≤ 2 * l / 3) := by
  by_cases hex : ∃ e0 : Fin m × Fin n, disagrees3 m n b l p A e0
  · obtain ⟨e0, he0⟩ := hex
    have h0 := ((disagrees3_iff m n b l hm hmn hb hl p hp A e0).mp he0).1
    obtain ⟨z, hzA, hfit0⟩ := h0
    have hbip0 := (fits_bipartite_iff m n b l hm hmn hb hl p hp none z).mp hfit0
    let K : ℤ := ((2 * l / 3 : ℕ) : ℤ)
    let x : Fin m → ℤ := fun i => -z (srcIdx i)
    let y : Fin n → ℤ := fun j => z (snkIdx j)
    let M : ℤ := ∑ i : Fin m, x i
    have hsum : M = ∑ j : Fin n, y j := hbip0.1
    have hx_bd : ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ K := hbip0.2.1
    have hy_bd : ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ K := hbip0.2.2.1
    have hgt : ∀ e : Fin m × Fin n, disagrees3 m n b l p A e → M < x e.1 + y e.2 := by
      intro e he
      have hns := ((disagrees3_iff m n b l hm hmn hb hl p hp A e).mp he).2
      by_contra hle
      push_neg at hle
      apply hns
      refine ⟨z, hzA, (fits_bipartite_iff m n b l hm hmn hb hl p hp (some e) z).mpr ?_⟩
      refine ⟨hbip0.1, hbip0.2.1, hbip0.2.2.1, fun e' heq => ?_⟩
      cases heq; exact hle
    have hnodisj : ∀ e1 e2 : Fin m × Fin n, disagrees3 m n b l p A e1 → disagrees3 m n b l p A e2 →
        e1.1 = e2.1 ∨ e1.2 = e2.2 := by
      intro e1 e2 h1 h2
      by_contra h
      push_neg at h
      have hlt1 := hgt e1 h1
      have hlt2 := hgt e2 h2
      have hx2 : x e1.1 + x e2.1 ≤ M := by
        have hsub : ({e1.1, e2.1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hx_bd i).1)
        rw [Finset.sum_pair h.1] at hle
        exact hle
      have hy2 : y e1.2 + y e2.2 ≤ M := by
        have hsub : ({e1.2, e2.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hy_bd j).1)
        rw [Finset.sum_pair h.2] at hle
        rw [← hsum] at hle
        exact hle
      linarith
    by_cases hrow : ∀ e : Fin m × Fin n, disagrees3 m n b l p A e → e.1 = e0.1
    · left
      refine ⟨e0.1, hrow, fun S hS => ?_⟩
      have hxleM : x e0.1 ≤ M := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({e0.1} : Finset (Fin m)))
          (fun i _ _ => (hx_bd i).1)
        simpa using hle
      have hsumS : (S.card : ℤ) * (M - x e0.1 + 1) ≤ M := by
        calc (S.card : ℤ) * (M - x e0.1 + 1) = ∑ _j ∈ S, (M - x e0.1 + 1) := by simp
          _ ≤ ∑ j ∈ S, y j := Finset.sum_le_sum fun j hj => by have h := hgt (e0.1, j) (hS j hj); dsimp only at h; omega
          _ ≤ ∑ j : Fin n, y j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => (hy_bd j).1)
          _ = M := hsum.symm
      have hpos : 0 < M - x e0.1 + 1 := by omega
      have hbig : M < (x e0.1 + 1) * (M - x e0.1 + 1) := by
        have h0x : 0 ≤ x e0.1 := (hx_bd e0.1).1
        have hmx : 0 ≤ M - x e0.1 := by omega
        nlinarith
      have hltZ : (S.card : ℤ) < x e0.1 + 1 := by nlinarith
      have hxK : x e0.1 ≤ K := (hx_bd e0.1).2
      dsimp only [K] at hxK
      omega
    · right
      push_neg at hrow
      obtain ⟨e1, he1, hne1⟩ := hrow
      have he12 : e1.2 = e0.2 := by
        rcases hnodisj e1 e0 he1 he0 with h | h
        · exact (hne1 h).elim
        · exact h
      have hcol : ∀ e : Fin m × Fin n, disagrees3 m n b l p A e → e.2 = e0.2 := by
        intro e he
        by_contra hne2
        have h1 : e.1 = e0.1 := (hnodisj e e0 he he0).resolve_right hne2
        have h2 : e.1 = e1.1 := (hnodisj e e1 he he1).resolve_right (by rw [he12]; exact hne2)
        exact hne1 (h2.symm.trans h1)
      refine ⟨e0.2, hcol, fun S hS => ?_⟩
      have hyleM : y e0.2 ≤ M := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({e0.2} : Finset (Fin n)))
          (fun j _ _ => (hy_bd j).1)
        rw [← hsum] at hle
        simpa using hle
      have hsumS : (S.card : ℤ) * (M - y e0.2 + 1) ≤ M := by
        calc (S.card : ℤ) * (M - y e0.2 + 1) = ∑ _i ∈ S, (M - y e0.2 + 1) := by simp
          _ ≤ ∑ i ∈ S, x i := Finset.sum_le_sum fun i hi => by have h := hgt (i, e0.2) (hS i hi); dsimp only at h; omega
          _ ≤ ∑ i : Fin m, x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => (hx_bd i).1)
      have hpos : 0 < M - y e0.2 + 1 := by omega
      have hbig : M < (y e0.2 + 1) * (M - y e0.2 + 1) := by
        have h0y : 0 ≤ y e0.2 := (hy_bd e0.2).1
        have hmy : 0 ≤ M - y e0.2 := by omega
        nlinarith
      have hltZ : (S.card : ℤ) < y e0.2 + 1 := by nlinarith
      have hyK : y e0.2 ≤ K := (hy_bd e0.2).2
      dsimp only [K] at hyK
      omega
  · push_neg at hex
    left
    refine ⟨⟨0, hm⟩, fun e he => (hex e he).elim, fun S hS => ?_⟩
    have hSe : S = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; exact hex (⟨0, hm⟩, j) (hS j hj)
    rw [hSe]; simp

private lemma singleton_row_star (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (i0 : Fin m) (S : Finset (Fin n)) (hS : S.card ≤ 2 * l / 3) :
    ∃ A : Fin (m + n) → Set ℤ, (∀ u, ∃ z : ℤ, A u = {z}) ∧
      accepts3 m n b l p none A ∧
      ∀ e : Fin m × Fin n, accepts3 m n b l p (some e) A ↔ ¬(e.1 = i0 ∧ e.2 ∈ S) := by
  let z0 : Fin (m + n) → ℤ := fun u =>
    if h : u.val < m then
      if u.val = i0.val then -(S.card : ℤ) else 0
    else
      if (⟨u.val - m, by omega⟩ : Fin n) ∈ S then 1 else 0
  let A : Fin (m + n) → Set ℤ := fun u => {z0 u}
  have hacc_iff : ∀ d, accepts3 m n b l p d A ↔
      fits3 (m + n) b l (fun h => ∑ u : Fin (m + n), if p d u = h then z0 u else 0) := by
    intro d
    constructor
    · rintro ⟨z, hzA, hfit⟩
      have hz_eq : z = z0 := funext fun u => Set.mem_singleton_iff.mp (hzA u)
      rwa [← hz_eq]
    · intro hfit
      exact ⟨z0, fun u => Set.mem_singleton _, hfit⟩
  have hx_eq : ∀ i : Fin m, -z0 (srcIdx i) = if i = i0 then (S.card : ℤ) else 0 := by
    intro i
    dsimp only [z0, srcIdx]
    rw [dif_pos i.isLt]
    by_cases hi : i = i0
    · subst hi; simp
    · have hne : i.val ≠ i0.val := fun h => hi (Fin.ext h)
      simp [hi, hne]
  have hy_eq : ∀ j : Fin n, z0 (snkIdx j) = if j ∈ S then 1 else 0 := by
    intro j
    dsimp only [z0, snkIdx]
    rw [dif_neg (by omega)]
    have hj : (⟨m + j.val - m, by have := j.isLt; omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    rw [hj]
  have hx_sum : (∑ i : Fin m, -z0 (srcIdx i)) = (S.card : ℤ) := by
    simp_rw [hx_eq]; simp
  have hy_sum : (∑ j : Fin n, z0 (snkIdx j)) = (S.card : ℤ) := by
    simp_rw [hy_eq]; rw [← Finset.sum_filter]; simp
  have hx_bd : ∀ i : Fin m, 0 ≤ -z0 (srcIdx i) ∧ -z0 (srcIdx i) ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro i; rw [hx_eq i]; split_ifs <;> omega
  have hy_bd : ∀ j : Fin n, 0 ≤ z0 (snkIdx j) ∧ z0 (snkIdx j) ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro j; rw [hy_eq j]; split_ifs <;> omega
  refine ⟨A, fun u => ⟨z0 u, rfl⟩, ?_, ?_⟩
  · have hbip := fits_bipartite_iff m n b l hm hmn hb hl p hp none z0
    dsimp only at hbip
    rw [hacc_iff, hbip]
    exact ⟨hx_sum.trans hy_sum.symm, hx_bd, hy_bd, fun _ h => by cases h⟩
  · intro e
    have hbip := fits_bipartite_iff m n b l hm hmn hb hl p hp (some e) z0
    dsimp only at hbip
    rw [hacc_iff, hbip]
    constructor
    · rintro ⟨_, _, _, hcut⟩ ⟨h1, h2⟩
      have hle := hcut e rfl
      rw [hx_sum, hx_eq e.1, hy_eq e.2] at hle
      simp only [h1, h2, ↓reduceIte] at hle
      omega
    · intro hnot
      refine ⟨hx_sum.trans hy_sum.symm, hx_bd, hy_bd, fun e' heq => ?_⟩
      cases heq
      rw [hx_sum, hx_eq e.1, hy_eq e.2]
      by_cases h1 : e.1 = i0
      · have h2 : e.2 ∉ S := fun hm => hnot ⟨h1, hm⟩
        simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h2 : e.2 ∈ S
        · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e.2, h2⟩
          simp only [h1, h2, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; omega

private lemma singleton_col_star (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (j0 : Fin n) (S : Finset (Fin m)) (hS : S.card ≤ 2 * l / 3) :
    ∃ A : Fin (m + n) → Set ℤ, (∀ u, ∃ z : ℤ, A u = {z}) ∧
      accepts3 m n b l p none A ∧
      ∀ e : Fin m × Fin n, accepts3 m n b l p (some e) A ↔ ¬(e.2 = j0 ∧ e.1 ∈ S) := by
  let z0 : Fin (m + n) → ℤ := fun u =>
    if h : u.val < m then
      if (⟨u.val, h⟩ : Fin m) ∈ S then -1 else 0
    else
      if u.val - m = j0.val then (S.card : ℤ) else 0
  let A : Fin (m + n) → Set ℤ := fun u => {z0 u}
  have hacc_iff : ∀ d, accepts3 m n b l p d A ↔
      fits3 (m + n) b l (fun h => ∑ u : Fin (m + n), if p d u = h then z0 u else 0) := by
    intro d
    constructor
    · rintro ⟨z, hzA, hfit⟩
      have hz_eq : z = z0 := funext fun u => Set.mem_singleton_iff.mp (hzA u)
      rwa [← hz_eq]
    · intro hfit
      exact ⟨z0, fun u => Set.mem_singleton _, hfit⟩
  have hx_eq : ∀ i : Fin m, -z0 (srcIdx i) = if i ∈ S then 1 else 0 := by
    intro i
    dsimp only [z0, srcIdx]
    rw [dif_pos i.isLt]
    have hi : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
    rw [hi]
    by_cases h : i ∈ S <;> simp [h]
  have hy_eq : ∀ j : Fin n, z0 (snkIdx j) = if j = j0 then (S.card : ℤ) else 0 := by
    intro j
    dsimp only [z0, snkIdx]
    rw [dif_neg (by omega)]
    by_cases hj : j = j0
    · subst hj; simp
    · have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
      simp [hj, hne]
  have hx_sum : (∑ i : Fin m, -z0 (srcIdx i)) = (S.card : ℤ) := by
    simp_rw [hx_eq]; rw [← Finset.sum_filter]; simp
  have hy_sum : (∑ j : Fin n, z0 (snkIdx j)) = (S.card : ℤ) := by
    simp_rw [hy_eq]; simp
  have hx_bd : ∀ i : Fin m, 0 ≤ -z0 (srcIdx i) ∧ -z0 (srcIdx i) ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro i; rw [hx_eq i]; split_ifs <;> omega
  have hy_bd : ∀ j : Fin n, 0 ≤ z0 (snkIdx j) ∧ z0 (snkIdx j) ≤ ((2 * l / 3 : ℕ) : ℤ) := by
    intro j; rw [hy_eq j]; split_ifs <;> omega
  refine ⟨A, fun u => ⟨z0 u, rfl⟩, ?_, ?_⟩
  · have hbip := fits_bipartite_iff m n b l hm hmn hb hl p hp none z0
    dsimp only at hbip
    rw [hacc_iff, hbip]
    exact ⟨hx_sum.trans hy_sum.symm, hx_bd, hy_bd, fun _ h => by cases h⟩
  · intro e
    have hbip := fits_bipartite_iff m n b l hm hmn hb hl p hp (some e) z0
    dsimp only at hbip
    rw [hacc_iff, hbip]
    constructor
    · rintro ⟨_, _, _, hcut⟩ ⟨h1, h2⟩
      have hle := hcut e rfl
      rw [hx_sum, hx_eq e.1, hy_eq e.2] at hle
      simp only [h1, h2, ↓reduceIte] at hle
      omega
    · intro hnot
      refine ⟨hx_sum.trans hy_sum.symm, hx_bd, hy_bd, fun e' heq => ?_⟩
      cases heq
      rw [hx_sum, hx_eq e.1, hy_eq e.2]
      by_cases h1 : e.2 = j0
      · have h2 : e.1 ∉ S := fun hm => hnot ⟨h1, hm⟩
        simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h2 : e.1 ∈ S
        · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e.1, h2⟩
          simp only [h1, h2, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]; omega

private def singleton3 (m n : ℕ) (A : Fin (m + n) → Set ℤ) : Prop :=
  ∀ u, ∃ z : ℤ, A u = {z}

private def solveA (m n b l : ℕ)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (Q : (Fin (m + n) → Set ℤ) → Prop) (t : ℕ) : Prop :=
  ∃ (ask : List Bool → (Fin (m + n) → Set ℤ)) (bits : Option (Fin m × Fin n) → Fin t → Bool),
    (∀ h, Q (ask h)) ∧ Function.Injective bits ∧
    ∀ d j, bits d j = true ↔ accepts3 m n b l p d (ask ((List.ofFn (bits d)).take j.val))

private lemma nat_eq_of_bits_eq (h : ℕ) :
    ∀ x y : ℕ, x < 2 ^ h → y < 2 ^ h →
      (∀ b < h, (x / 2 ^ b) % 2 = (y / 2 ^ b) % 2) → x = y := by
  induction h with
  | zero =>
    intro x y hx hy _
    simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy hbits
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hx' : x / 2 < 2 ^ k := by omega
    have hy' : y / 2 < 2 ^ k := by omega
    have hdiv : x / 2 = y / 2 := by
      refine ih (x / 2) (y / 2) hx' hy' fun b hb => ?_
      have h1 := hbits (b + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have hp : 2 * 2 ^ b = 2 ^ (b + 1) := by rw [pow_succ']
      rw [hp]; exact h1
    have hmod : x % 2 = y % 2 := by
      have h0 := hbits 0 (by omega)
      simpa using h0
    omega

private def firstFalse : List Bool → Option ℕ
  | [] => none
  | false :: _ => some 0
  | true :: rest => (firstFalse rest).map (· + 1)

private lemma firstFalse_eq_none_iff (l : List Bool) :
    firstFalse l = none ↔ ∀ i (hi : i < l.length), l[i] = true := by
  induction l with
  | nil => simp [firstFalse]
  | cons a rest ih =>
    cases a with
    | false =>
      simp only [firstFalse, reduceCtorEq, false_iff, not_forall]
      refine ⟨0, Nat.zero_lt_succ _, by simp⟩
    | true =>
      simp only [firstFalse, Option.map_eq_none_iff, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => rfl
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hi)
      · intro h k hk
        exact h (k + 1) (Nat.succ_lt_succ hk)

private lemma firstFalse_eq_some_iff (l : List Bool) (s0 : ℕ) :
    firstFalse l = some s0 ↔
      ∃ hs0 : s0 < l.length, l[s0] = false ∧ ∀ i (hi : i < s0), l[i]'(by omega) = true := by
  induction l generalizing s0 with
  | nil => simp [firstFalse]
  | cons a rest ih =>
    cases a with
    | false =>
      simp only [firstFalse, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.zero_lt_succ _, rfl, fun i hi => by omega⟩
      · rintro ⟨hs0, hval, hpre⟩
        cases s0 with
        | zero => rfl
        | succ k =>
          have h0 := hpre 0 (Nat.zero_lt_succ k)
          simp at h0
    | true =>
      simp only [firstFalse, Option.map_eq_some_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨hklt, hval, hpre⟩ := (ih k).mp hk
        refine ⟨Nat.succ_lt_succ hklt, hval, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ j => exact hpre j (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hs0, hval, hpre⟩
        cases s0 with
        | zero => simp at hval
        | succ k =>
          refine ⟨k, (ih k).mpr ⟨Nat.lt_of_succ_lt_succ hs0, hval, fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj)⟩, rfl⟩

private lemma singleton_star_subset (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (c : Fin m ⊕ Fin n) (S : Finset (Fin m × Fin n))
    (hinc : ∀ e ∈ S, match c with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0)
    (hcard : S.card ≤ 2 * l / 3) :
    ∃ A : Fin (m + n) → Set ℤ, singleton3 m n A ∧
      accepts3 m n b l p none A ∧
      ∀ e : Fin m × Fin n, accepts3 m n b l p (some e) A ↔ e ∉ S := by
  cases c with
  | inl i0 =>
    let T : Finset (Fin n) := S.image Prod.snd
    have hT_card : T.card ≤ 2 * l / 3 := le_trans Finset.card_image_le hcard
    obtain ⟨A, hsing, hnone, hsome⟩ := singleton_row_star m n b l hm hmn hb hl p hp i0 T hT_card
    refine ⟨A, hsing, hnone, fun e => ?_⟩
    rw [hsome e]
    have hiff : (e.1 = i0 ∧ e.2 ∈ T) ↔ e ∈ S := by
      constructor
      · rintro ⟨h1, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨e', he'S, he'2⟩
        have he'1 : e'.1 = i0 := hinc e' he'S
        have heq : e = e' := Prod.ext (h1.trans he'1.symm) he'2.symm
        rwa [heq]
      · intro heS
        exact ⟨hinc e heS, Finset.mem_image.mpr ⟨e, heS, rfl⟩⟩
    rw [hiff]
  | inr j0 =>
    let T : Finset (Fin m) := S.image Prod.fst
    have hT_card : T.card ≤ 2 * l / 3 := le_trans Finset.card_image_le hcard
    obtain ⟨A, hsing, hnone, hsome⟩ := singleton_col_star m n b l hm hmn hb hl p hp j0 T hT_card
    refine ⟨A, hsing, hnone, fun e => ?_⟩
    rw [hsome e]
    have hiff : (e.2 = j0 ∧ e.1 ∈ T) ↔ e ∈ S := by
      constructor
      · rintro ⟨h2, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨e', he'S, he'1⟩
        have he'2 : e'.2 = j0 := hinc e' he'S
        have heq : e = e' := Prod.ext he'1.symm (h2.trans he'2.symm)
        rwa [heq]
      · intro heS
        exact ⟨hinc e heS, Finset.mem_image.mpr ⟨e, heS, rfl⟩⟩
    rw [hiff]

private lemma solveA_of_assign (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (t : ℕ) (center : Fin t → Fin m ⊕ Fin n) (assign : Fin m × Fin n → Fin t)
    (hinc : ∀ e, match center (assign e) with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0)
    (hcap : ∀ j : Fin t, (Finset.univ.filter (fun e => assign e = j)).card ≤ min (2 * l / 3) (2 ^ j.val)) :
    solveA m n b l p (singleton3 m n) t := by
  let S : Fin t → Finset (Fin m × Fin n) := fun j => Finset.univ.filter (fun e => assign e = j)
  have hS_inc : ∀ j e, e ∈ S j → match center j with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0 := by
    intro j e he
    have hje := (Finset.mem_filter.mp he).2
    rw [← hje]; exact hinc e
  have hS_K : ∀ j, (S j).card ≤ 2 * l / 3 := fun j => le_trans (hcap j) (min_le_left _ _)
  have hS_pow : ∀ j, (S j).card ≤ 2 ^ j.val := fun j => le_trans (hcap j) (min_le_right _ _)
  have hidx_ex : ∀ j : Fin t, Nonempty ({e // e ∈ S j} ≃ Fin (S j).card) := by
    intro j
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_fin]
  let idx : ∀ j : Fin t, {e // e ∈ S j} ≃ Fin (S j).card := fun j => Classical.choice (hidx_ex j)
  have hmain_ex : ∀ j : Fin t, ∃ A : Fin (m + n) → Set ℤ, singleton3 m n A ∧
      accepts3 m n b l p none A ∧ ∀ e, accepts3 m n b l p (some e) A ↔ e ∉ S j :=
    fun j => singleton_star_subset m n b l hm hmn hb hl p hp (center j) (S j) (hS_inc j) (hS_K j)
  let Amain : Fin t → (Fin (m + n) → Set ℤ) := fun j => Classical.choose (hmain_ex j)
  have hAmain : ∀ j, singleton3 m n (Amain j) ∧ accepts3 m n b l p none (Amain j) ∧
      ∀ e, accepts3 m n b l p (some e) (Amain j) ↔ e ∉ S j :=
    fun j => Classical.choose_spec (hmain_ex j)
  let Ssub : Fin t → ℕ → Finset (Fin m × Fin n) := fun j bit =>
    (S j).attach.filter (fun e => (((idx j e).val / 2 ^ bit) % 2) = 0) |>.image Subtype.val
  have hSsub_sub : ∀ j bit, Ssub j bit ⊆ S j := by
    intro j bit e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact e'.property
  have hSsub_ex : ∀ (j : Fin t) (bit : ℕ), ∃ A : Fin (m + n) → Set ℤ, singleton3 m n A ∧
      accepts3 m n b l p none A ∧ ∀ e, accepts3 m n b l p (some e) A ↔ e ∉ Ssub j bit :=
    fun j bit => singleton_star_subset m n b l hm hmn hb hl p hp (center j) (Ssub j bit)
      (fun e he => hS_inc j e (hSsub_sub j bit he)) (le_trans (Finset.card_le_card (hSsub_sub j bit)) (hS_K j))
  let Asub : Fin t → ℕ → (Fin (m + n) → Set ℤ) := fun j bit => Classical.choose (hSsub_ex j bit)
  have hAsub : ∀ j bit, singleton3 m n (Asub j bit) ∧ accepts3 m n b l p none (Asub j bit) ∧
      ∀ e, accepts3 m n b l p (some e) (Asub j bit) ↔ e ∉ Ssub j bit :=
    fun j bit => Classical.choose_spec (hSsub_ex j bit)
  have hpad_ex := singleton_row_star m n b l hm hmn hb hl p hp ⟨0, hm⟩ ∅ (by simp)
  let Apad : Fin (m + n) → Set ℤ := Classical.choose hpad_ex
  have hApad : singleton3 m n Apad := (Classical.choose_spec hpad_ex).1
  let ask : List Bool → (Fin (m + n) → Set ℤ) := fun h =>
    if hlen : h.length < t then
      match firstFalse h with
      | none => Amain ⟨t - 1 - h.length, by omega⟩
      | some s0 =>
        if hs0 : s0 < h.length then
          Asub ⟨t - 1 - s0, by omega⟩ (h.length - s0 - 1)
        else Apad
    else Apad
  let bits : Option (Fin m × Fin n) → Fin t → Bool := fun d k =>
    match d with
    | none => true
    | some e =>
      let rem0 := assign e
      let s0 := t - 1 - rem0.val
      if k.val < s0 then true
      else if k.val = s0 then false
      else decide ((((idx rem0 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val / 2 ^ (k.val - s0 - 1)) % 2) = 1)
  refine ⟨ask, bits, ?_, ?_, ?_⟩
  · intro h
    dsimp only [ask]
    split_ifs
    · cases firstFalse h with
      | none => exact (hAmain _).1
      | some s0 =>
        dsimp only
        split_ifs
        · exact (hAsub _ _).1
        · exact hApad
    · exact hApad
  · intro d1 d2 hEq
    rcases d1 with _ | e1 <;> rcases d2 with _ | e2
    · rfl
    · exfalso
      let s0 := t - 1 - (assign e2).val
      have hs0lt : s0 < t := by have := (assign e2).isLt; omega
      have h1 := congrFun hEq ⟨s0, hs0lt⟩
      simp [bits, s0] at h1
    · exfalso
      let s0 := t - 1 - (assign e1).val
      have hs0lt : s0 < t := by have := (assign e1).isLt; omega
      have h1 := congrFun hEq ⟨s0, hs0lt⟩
      simp [bits, s0] at h1
    · congr 1
      let s1 := t - 1 - (assign e1).val
      let s2 := t - 1 - (assign e2).val
      have hs1lt : s1 < t := by have := (assign e1).isLt; omega
      have hs2lt : s2 < t := by have := (assign e2).isLt; omega
      have hs12 : s1 = s2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := congrFun hEq ⟨s1, hs1lt⟩
          simp [bits, s1, s2, hlt] at h1
        · have h1 := congrFun hEq ⟨s2, hs2lt⟩
          simp [bits, s1, s2, hgt] at h1
      have hrem_eq : assign e1 = assign e2 := Fin.ext (by
        have := (assign e1).isLt; have := (assign e2).isLt; dsimp only [s1, s2] at hs12; omega)
      let rem0 := assign e1
      have he1S : e1 ∈ S rem0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have he2S : e2 ∈ S rem0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_eq.symm⟩
      have hbits_eq : ∀ b < rem0.val,
          ((idx rem0 ⟨e1, he1S⟩).val / 2 ^ b) % 2 = ((idx rem0 ⟨e2, he2S⟩).val / 2 ^ b) % 2 := by
        intro b hb0
        have hklt : s1 + 1 + b < t := by dsimp only [s1, rem0]; have := (assign e1).isLt; omega
        have hk := congrFun hEq ⟨s1 + 1 + b, hklt⟩
        have hgt1 : ¬(s1 + 1 + b < s1) := by omega
        have hne1 : s1 + 1 + b ≠ s1 := by omega
        have hsub : s1 + 1 + b - s1 - 1 = b := by omega
        have hgt2 : ¬(s1 + 1 + b < s2) := by omega
        have hne2 : s1 + 1 + b ≠ s2 := by omega
        have hsub2 : s1 + 1 + b - s2 - 1 = b := by omega
        have hk' : decide (((idx rem0 ⟨e1, he1S⟩).val / 2 ^ b) % 2 = 1) =
            decide (((idx rem0 ⟨e2, he2S⟩).val / 2 ^ b) % 2 = 1) := by
          have hbe1 : bits (some e1) ⟨s1 + 1 + b, hklt⟩ = decide (((idx rem0 ⟨e1, he1S⟩).val / 2 ^ b) % 2 = 1) := by
            dsimp only [bits]; rw [if_neg hgt1, if_neg hne1, hsub]
          have hbe2 : bits (some e2) ⟨s1 + 1 + b, hklt⟩ = decide (((idx rem0 ⟨e2, he2S⟩).val / 2 ^ b) % 2 = 1) := by
            have hidx2 : (idx (assign e2) ⟨e2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val =
                (idx rem0 ⟨e2, he2S⟩).val := by
              have hgen : ∀ (r1 r2 : Fin t), r1 = r2 → ∀ (h1 : e2 ∈ S r1) (h2 : e2 ∈ S r2),
                  (idx r1 ⟨e2, h1⟩).val = (idx r2 ⟨e2, h2⟩).val := by
                rintro r1 _ rfl h1 h2; rfl
              exact hgen (assign e2) rem0 hrem_eq.symm _ he2S
            dsimp only [bits]; rw [if_neg hgt2, if_neg hne2, hsub2, hidx2]
          rw [← hbe1, ← hbe2, hk]
        have hm1 : ((idx rem0 ⟨e1, he1S⟩).val / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hm2 : ((idx rem0 ⟨e2, he2S⟩).val / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases hb1 : ((idx rem0 ⟨e1, he1S⟩).val / 2 ^ b) % 2 = 1
        · simp [hb1] at hk'; omega
        · simp [hb1] at hk'; omega
      have hidx_val_eq : (idx rem0 ⟨e1, he1S⟩).val = (idx rem0 ⟨e2, he2S⟩).val :=
        nat_eq_of_bits_eq rem0.val _ _ (lt_of_lt_of_le (idx rem0 ⟨e1, he1S⟩).isLt (hS_pow rem0))
          (lt_of_lt_of_le (idx rem0 ⟨e2, he2S⟩).isLt (hS_pow rem0)) hbits_eq
      have hsub_eq : (⟨e1, he1S⟩ : {e // e ∈ S rem0}) = ⟨e2, he2S⟩ :=
        (idx rem0).injective (Fin.ext hidx_val_eq)
      exact congrArg Subtype.val hsub_eq
  · intro d k
    let pref := (List.ofFn (bits d)).take k.val
    have hplen : pref.length = k.val := by
      simp [pref, List.length_take, List.length_ofFn, Nat.min_eq_left (le_of_lt k.isLt)]
    have hpget : ∀ i (hi : i < pref.length), pref[i] = bits d ⟨i, by omega⟩ := by
      intro i hi
      simp only [pref, List.getElem_take, List.getElem_ofFn]
    rcases d with _ | e
    · have hff : firstFalse pref = none := by
        rw [firstFalse_eq_none_iff]
        intro i hi; rw [hpget i hi]
      have hask : ask pref = Amain ⟨t - 1 - k.val, by omega⟩ := by
        dsimp only [ask]; rw [dif_pos (by omega), hff]; simp only [hplen]
      rw [hask]
      simp [bits, (hAmain _).2.1]
    · let rem0 := assign e
      let s0 := t - 1 - rem0.val
      have hs0lt : s0 < t := by have := rem0.isLt; omega
      by_cases hlt : k.val < s0
      · have hff : firstFalse pref = none := by
          rw [firstFalse_eq_none_iff]
          intro i hi; rw [hpget i hi]; dsimp only [bits]; rw [if_pos (by omega)]
        have hask : ask pref = Amain ⟨t - 1 - k.val, by omega⟩ := by
          dsimp only [ask]; rw [dif_pos (by omega), hff]; simp only [hplen]
        rw [hask, (hAmain _).2.2 e]
        have hnotS : e ∉ S ⟨t - 1 - k.val, by omega⟩ := by
          intro hm; have heq := (Finset.mem_filter.mp hm).2
          have hv := congrArg Fin.val heq; dsimp only [s0, rem0] at hv hlt; omega
        dsimp only [bits]; rw [if_pos hlt]; simp [hnotS]
      · by_cases heq : k.val = s0
        · have hff : firstFalse pref = none := by
            rw [firstFalse_eq_none_iff]
            intro i hi; rw [hpget i hi]; dsimp only [bits]; rw [if_pos (by omega)]
          have hask : ask pref = Amain rem0 := by
            dsimp only [ask]; rw [dif_pos (by omega), hff]; simp only [hplen]
            congr 1; exact Fin.ext (by dsimp only [s0]; omega)
          rw [hask, (hAmain rem0).2.2 e]
          have hmemS : e ∈ S rem0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          dsimp only [bits]; rw [if_neg hlt, if_pos heq]; simp [hmemS]
        · have hgt : s0 < k.val := by omega
          have hff : firstFalse pref = some s0 := by
            rw [firstFalse_eq_some_iff]
            refine ⟨by omega, ?_, fun i hi => ?_⟩
            · rw [hpget s0 (by omega)]; dsimp only [bits]; rw [if_neg (by omega), if_pos rfl]
            · rw [hpget i (by omega)]; dsimp only [bits]; rw [if_pos hi]
          have hask : ask pref = Asub rem0 (k.val - s0 - 1) := by
            dsimp only [ask]; rw [dif_pos (by omega), hff]; dsimp only
            rw [dif_pos (by omega)]
            have hrem_e : (⟨t - 1 - s0, by omega⟩ : Fin t) = rem0 := Fin.ext (by dsimp only [s0]; omega)
            rw [hrem_e, hplen]
          rw [hask, (hAsub rem0 (k.val - s0 - 1)).2.2 e]
          have heS : e ∈ S rem0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hmem_sub : e ∈ Ssub rem0 (k.val - s0 - 1) ↔
              (((idx rem0 ⟨e, heS⟩).val / 2 ^ (k.val - s0 - 1)) % 2) = 0 := by
            simp only [Ssub, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · rintro ⟨e', he', h0, rfl⟩; exact h0
            · intro h0; exact ⟨e, heS, h0, rfl⟩
          rw [hmem_sub]
          have hmod2 : ((idx rem0 ⟨e, heS⟩).val / 2 ^ (k.val - s0 - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
          dsimp only [bits]
          rw [if_neg hlt, if_neg heq]
          simp only [decide_eq_true_eq]
          dsimp only [rem0, s0] at hmod2 ⊢
          constructor <;> omega

private lemma solveA_imp_bounds (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (t : ℕ) (hsolve : solveA m n b l p (fun _ => True) t) :
    (∃ center : Fin t → Fin m ⊕ Fin n,
      ∀ (I : Finset (Fin m)) (H : Finset (Fin n)), I.card * H.card ≤
        ∑ j : Fin t, @ite ℕ ((center j).elim (fun i => i ∈ I) (fun k => k ∈ H))
          (Classical.propDecidable _) (min (2 * l / 3) (2 ^ j.val)) 0) ∧
    (m * n ≤ ∑ j ∈ Finset.range t, min (min (2 * l / 3) n) (2 ^ j)) := by
  obtain ⟨ask, bits, _, hinj, hbits⟩ := hsolve
  let A0 : Fin t → (Fin (m + n) → Set ℤ) := fun k => ask ((List.ofFn (bits none)).take k.val)
  have hctr_ex : ∀ k : Fin t, ∃ u : Fin m ⊕ Fin n,
      match u with
      | Sum.inl i0 => (∀ e, disagrees3 m n b l p (A0 k) e → e.1 = i0) ∧
          ∀ S : Finset (Fin n), (∀ j ∈ S, disagrees3 m n b l p (A0 k) (i0, j)) → S.card ≤ 2 * l / 3
      | Sum.inr j0 => (∀ e, disagrees3 m n b l p (A0 k) e → e.2 = j0) ∧
          ∀ S : Finset (Fin m), (∀ i ∈ S, disagrees3 m n b l p (A0 k) (i, j0)) → S.card ≤ 2 * l / 3 := by
    intro k
    rcases disagrees_is_star m n b l hm hmn hb hl p hp (A0 k) with ⟨i0, h1, h2⟩ | ⟨j0, h1, h2⟩
    · exact ⟨Sum.inl i0, h1, h2⟩
    · exact ⟨Sum.inr j0, h1, h2⟩
  let ctr0 : Fin t → Fin m ⊕ Fin n := fun k => Classical.choose (hctr_ex k)
  have hctr0 : ∀ k : Fin t, match ctr0 k with
      | Sum.inl i0 => (∀ e, disagrees3 m n b l p (A0 k) e → e.1 = i0) ∧
          ∀ S : Finset (Fin n), (∀ j ∈ S, disagrees3 m n b l p (A0 k) (i0, j)) → S.card ≤ 2 * l / 3
      | Sum.inr j0 => (∀ e, disagrees3 m n b l p (A0 k) e → e.2 = j0) ∧
          ∀ S : Finset (Fin m), (∀ i ∈ S, disagrees3 m n b l p (A0 k) (i, j0)) → S.card ≤ 2 * l / 3 :=
    fun k => Classical.choose_spec (hctr_ex k)
  have hdiff_ex : ∀ e : Fin m × Fin n, ∃ k : Fin t, bits (some e) k ≠ bits none k := by
    intro e
    by_contra hall
    push_neg at hall
    have heq : bits (some e) = bits none := funext hall
    have hnone := hinj heq
    cases hnone
  let diffSet : Fin m × Fin n → Finset (Fin t) := fun e =>
    (Finset.univ : Finset (Fin t)).filter (fun k => bits (some e) k ≠ bits none k)
  have hdiff_ne : ∀ e, (diffSet e).Nonempty := fun e => by
    obtain ⟨k, hk⟩ := hdiff_ex e
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let firstDiff : Fin m × Fin n → Fin t := fun e => (diffSet e).min' (hdiff_ne e)
  have hfd_ne : ∀ e, bits (some e) (firstDiff e) ≠ bits none (firstDiff e) := fun e =>
    (Finset.mem_filter.mp (Finset.min'_mem (diffSet e) (hdiff_ne e))).2
  have hfd_pre : ∀ e (k : Fin t), k < firstDiff e → bits (some e) k = bits none k := by
    intro e k hlt
    by_contra hne
    have hmem : k ∈ diffSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle := Finset.min'_le (diffSet e) k hmem
    exact not_lt_of_ge hle hlt
  have hfd_dis : ∀ e, disagrees3 m n b l p (A0 (firstDiff e)) e := by
    intro e
    have hpref_eq : (List.ofFn (bits (some e))).take (firstDiff e).val =
        (List.ofFn (bits none)).take (firstDiff e).val := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [List.length_take, List.length_ofFn]
      · simp only [List.getElem_take, List.getElem_ofFn]
        have hi_lt : i < (firstDiff e).val := by
          simp [List.length_take, List.length_ofFn] at hi1; omega
        exact hfd_pre e ⟨i, by have := (firstDiff e).isLt; omega⟩ hi_lt
    have h1 := hbits (some e) (firstDiff e)
    have h2 := hbits none (firstDiff e)
    rw [hpref_eq] at h1
    intro heq
    have hb_iff : bits (some e) (firstDiff e) = true ↔ bits none (firstDiff e) = true := by
      rw [h1, h2, heq]
    have hb_eq : bits (some e) (firstDiff e) = bits none (firstDiff e) := by
      cases hs : bits (some e) (firstDiff e) <;> cases hn : bits none (firstDiff e) <;> simp [hs, hn] at hb_iff ⊢
    exact hfd_ne e hb_eq
  let Dk : Fin t → Finset (Fin m × Fin n) := fun k => Finset.univ.filter (fun e => firstDiff e = k)
  have hDk_K : ∀ k : Fin t, (Dk k).card ≤ 2 * l / 3 ∧ (Dk k).card ≤ n := by
    intro k
    have hc := hctr0 k
    cases hck : ctr0 k with
    | inl i0 =>
      rw [hck] at hc
      let S := (Dk k).image Prod.snd
      have hinj_snd : Set.InjOn Prod.snd (Dk k : Set (Fin m × Fin n)) := by
        intro e1 he1 e2 he2 h2
        rw [Finset.mem_coe] at he1 he2
        have hd1 : disagrees3 m n b l p (A0 k) e1 := by
          have := (Finset.mem_filter.mp he1).2; rw [← this]; exact hfd_dis e1
        have hd2 : disagrees3 m n b l p (A0 k) e2 := by
          have := (Finset.mem_filter.mp he2).2; rw [← this]; exact hfd_dis e2
        exact Prod.ext ((hc.1 e1 hd1).trans (hc.1 e2 hd2).symm) h2
      have hcard_eq : (Dk k).card = S.card := (Finset.card_image_of_injOn hinj_snd).symm
      rw [hcard_eq]
      refine ⟨hc.2 S fun j hj => ?_, le_trans (Finset.card_le_univ S) (by simp)⟩
      rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
      have hde : disagrees3 m n b l p (A0 k) e := by
        have := (Finset.mem_filter.mp he).2; rw [← this]; exact hfd_dis e
      have he1 : e.1 = i0 := hc.1 e hde
      rw [← he1]; exact hde
    | inr j0 =>
      rw [hck] at hc
      let S := (Dk k).image Prod.fst
      have hinj_fst : Set.InjOn Prod.fst (Dk k : Set (Fin m × Fin n)) := by
        intro e1 he1 e2 he2 h1
        rw [Finset.mem_coe] at he1 he2
        have hd1 : disagrees3 m n b l p (A0 k) e1 := by
          have := (Finset.mem_filter.mp he1).2; rw [← this]; exact hfd_dis e1
        have hd2 : disagrees3 m n b l p (A0 k) e2 := by
          have := (Finset.mem_filter.mp he2).2; rw [← this]; exact hfd_dis e2
        exact Prod.ext h1 ((hc.1 e1 hd1).trans (hc.1 e2 hd2).symm)
      have hcard_eq : (Dk k).card = S.card := (Finset.card_image_of_injOn hinj_fst).symm
      rw [hcard_eq]
      refine ⟨hc.2 S fun i hi => ?_, le_trans (Finset.card_le_univ S) (by simp; omega)⟩
      rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
      have hde : disagrees3 m n b l p (A0 k) e := by
        have := (Finset.mem_filter.mp he).2; rw [← this]; exact hfd_dis e
      have he2 : e.2 = j0 := hc.1 e hde
      rw [← he2]; exact hde
  have hDk_pow : ∀ k : Fin t, (Dk k).card ≤ 2 ^ (t - 1 - k.val) := by
    intro k
    let suf : Fin m × Fin n → (Fin (t - 1 - k.val) → Bool) := fun e r =>
      bits (some e) ⟨k.val + 1 + r.val, by have := r.isLt; omega⟩
    have hsuf_inj : Set.InjOn suf ↑(Dk k) := by
      intro e1 he1 e2 he2 heq
      have hfd1 : firstDiff e1 = k := (Finset.mem_filter.mp he1).2
      have hfd2 : firstDiff e2 = k := (Finset.mem_filter.mp he2).2
      have hball : bits (some e1) = bits (some e2) := by
        funext j
        by_cases hlt : j.val < k.val
        · rw [hfd_pre e1 j (by rw [hfd1]; exact hlt), hfd_pre e2 j (by rw [hfd2]; exact hlt)]
        · by_cases hjeq : j.val = k.val
          · have hjk : j = k := Fin.ext hjeq
            subst hjk
            have hn1 : bits (some e1) j ≠ bits none j := by rw [← hfd1]; exact hfd_ne e1
            have hn2 : bits (some e2) j ≠ bits none j := by rw [← hfd2]; exact hfd_ne e2
            cases h1 : bits (some e1) j <;> cases h2 : bits (some e2) j <;> cases h0 : bits none j <;> simp_all
          · have hgt : k.val < j.val := by omega
            let r : Fin (t - 1 - k.val) := ⟨j.val - k.val - 1, by have := j.isLt; omega⟩
            have hr := congrFun heq r
            have hidx : (⟨k.val + 1 + r.val, by have := r.isLt; omega⟩ : Fin t) = j :=
              Fin.ext (by dsimp only [r]; omega)
            simpa [suf, hidx] using hr
      have hopt := hinj hball
      cases hopt; rfl
    calc (Dk k).card ≤ (Finset.univ : Finset (Fin (t - 1 - k.val) → Bool)).card :=
          Finset.card_le_card_of_injOn suf (fun _ _ => Finset.mem_univ _) hsuf_inj
      _ = 2 ^ (t - 1 - k.val) := by simp
  let rev : Fin t ≃ Fin t :=
    { toFun := fun j => ⟨t - 1 - j.val, by have := j.isLt; omega⟩
      invFun := fun j => ⟨t - 1 - j.val, by have := j.isLt; omega⟩
      left_inv := fun j => Fin.ext (by dsimp only; have := j.isLt; omega)
      right_inv := fun j => Fin.ext (by dsimp only; have := j.isLt; omega) }
  let center : Fin t → Fin m ⊕ Fin n := fun j => ctr0 (rev j)
  constructor
  · refine ⟨center, fun I H => ?_⟩
    have hpart : (I ×ˢ H).card = ∑ k : Fin t, ((I ×ˢ H).filter (fun e => firstDiff e = k)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (firstDiff e))
    rw [← Finset.card_product, hpart]
    rw [Fintype.sum_equiv rev (fun j => @ite ℕ ((center j).elim (fun i => i ∈ I) (fun k => k ∈ H))
        (Classical.propDecidable _) (min (2 * l / 3) (2 ^ j.val)) 0)
      (fun k => @ite ℕ ((ctr0 k).elim (fun i => i ∈ I) (fun r => r ∈ H))
        (Classical.propDecidable _) (min (2 * l / 3) (2 ^ (t - 1 - k.val))) 0)
      (fun j => by
        have h2 : t - 1 - (rev j).val = j.val := by change t - 1 - (t - 1 - j.val) = j.val; have := j.isLt; omega
        simp only [center, h2])]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hhit : (ctr0 k).elim (fun i => i ∈ I) (fun r => r ∈ H)
    · rw [if_pos hhit]
      have hsub : (I ×ˢ H).filter (fun e => firstDiff e = k) ⊆ Dk k :=
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      exact le_trans (Finset.card_le_card hsub) (le_min (hDk_K k).1 (hDk_pow k))
    · rw [if_neg hhit]
      have hemp : (I ×ˢ H).filter (fun e => firstDiff e = k) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
        intro ⟨heI, heH⟩ hfd
        have hdis : disagrees3 m n b l p (A0 k) e := by rw [← hfd]; exact hfd_dis e
        have hc := hctr0 k
        cases hck : ctr0 k with
        | inl i0 =>
          rw [hck] at hc hhit
          have he1 := hc.1 e hdis
          exact hhit (by rw [← he1]; exact heI)
        | inr j0 =>
          rw [hck] at hc hhit
          have he2 := hc.1 e hdis
          exact hhit (by rw [← he2]; exact heH)
      rw [hemp]; simp
  · have hpart : (Finset.univ : Finset (Fin m × Fin n)).card = ∑ k : Fin t, (Dk k).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (firstDiff e))
    have hmn_eq : m * n = (Finset.univ : Finset (Fin m × Fin n)).card := by simp
    rw [hmn_eq, hpart]
    have hsum_range : ∑ j ∈ Finset.range t, min (min (2 * l / 3) n) (2 ^ j) =
        ∑ k : Fin t, min (min (2 * l / 3) n) (2 ^ (t - 1 - k.val)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => min (min (2 * l / 3) n) (2 ^ j)) t]
      exact Fintype.sum_equiv rev _ _ (fun j => by
        have : t - 1 - (rev j).val = j.val := by change t - 1 - (t - 1 - j.val) = j.val; have := j.isLt; omega
        rw [this])
    rw [hsum_range]
    refine Finset.sum_le_sum fun k _ => le_min (le_min (hDk_K k).1 (hDk_K k).2) (hDk_pow k)

private lemma ite_int_cl (P : Prop) [Decidable P] (a b : ℤ) :
    @ite ℤ P (Classical.propDecidable P) a b = if P then a else b := by
  congr

private lemma pack_into_slots {α β : Type*} [DecidableEq α] [DecidableEq β]
    (d0 : β) (T : Finset β) (cap : β → ℕ) :
    ∀ S : Finset α, S.card ≤ ∑ b ∈ T, cap b →
      ∃ f : α → β, (∀ x ∈ S, f x ∈ T) ∧
        ∀ b ∈ T, (S.filter (fun x => f x = b)).card ≤ cap b := by
  induction T using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.sum_empty, Nat.le_zero, Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => d0, fun x hx => (Finset.notMem_empty x hx).elim,
      fun b hb => (Finset.notMem_empty b hb).elim⟩
  | @insert b0 T' hb0 ih =>
    intro S hS
    rw [Finset.sum_insert hb0] at hS
    obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq (min_le_left S.card (cap b0))
    have hrem_card : (S \ S0).card ≤ ∑ b ∈ T', cap b := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card hS0_sub
      rw [hS0_card] at hsdiff
      by_cases hle : S.card ≤ cap b0
      · rw [min_eq_left hle] at hsdiff; omega
      · rw [min_eq_right (le_of_not_ge hle)] at hsdiff; omega
    obtain ⟨f', hf'_mem, hf'_cap⟩ := ih (S \ S0) hrem_card
    refine ⟨fun x => if x ∈ S0 then b0 else f' x, ?_, ?_⟩
    · intro x hx
      by_cases hx0 : x ∈ S0
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        exact Finset.mem_insert_of_mem (hf'_mem x (Finset.mem_sdiff.mpr ⟨hx, hx0⟩))
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbT'
      · have hfilt : S.filter (fun x => (if x ∈ S0 then b else f' x) = b) = S0 := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxS, hfx⟩
            by_contra hx0
            simp only [hx0, ↓reduceIte] at hfx
            exact hb0 (hfx ▸ hf'_mem x (Finset.mem_sdiff.mpr ⟨hxS, hx0⟩))
          · intro hx0; exact ⟨hS0_sub hx0, by simp [hx0]⟩
        rw [hfilt, hS0_card]
        exact min_le_right _ _
      · have hne : b0 ≠ b := fun h => hb0 (h ▸ hbT')
        have hfilt : S.filter (fun x => (if x ∈ S0 then b0 else f' x) = b) =
            (S \ S0).filter (fun x => f' x = b) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          by_cases hx0 : x ∈ S0 <;> simp [hx0, hne]
        rw [hfilt]
        exact hf'_cap b hbT'

private lemma sum_pow_two_range (s : ℕ) :
    ∑ j ∈ Finset.range s, 2 ^ j = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

private lemma sum_pow_two_bits (s : ℕ) :
    ∀ L : ℕ, L < 2 ^ s →
      (∑ j ∈ (Finset.range s).filter (fun j => (L / 2 ^ j) % 2 = 1), 2 ^ j) = L := by
  induction s with
  | zero =>
    intro L hL; simp at hL; subst hL; simp
  | succ k ih =>
    intro L hL
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hL2 : L / 2 < 2 ^ k := by omega
    rw [Finset.sum_filter, Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range k, if (L / 2 ^ (j + 1)) % 2 = 1 then 2 ^ (j + 1) else 0) =
        2 * (∑ j ∈ Finset.range k, if ((L / 2) / 2 ^ j) % 2 = 1 then 2 ^ j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.div_div_eq_div_mul]
      have hp : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
      rw [hp]
      split_ifs <;> ring
    rw [hshift]
    have hih := ih (L / 2) hL2
    rw [Finset.sum_filter] at hih
    rw [hih]
    simp only [pow_zero, Nat.div_one]
    have hm : L % 2 < 2 := Nat.mod_lt L (by omega)
    split_ifs <;> omega

private lemma star_partition (m n L : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hLpos : 0 < L) (hLn : L ≤ n)
    (hdiv : L ≤ m ∨ L ∣ n) :
    let q := (m * n) / L
    let r := (m * n) % L
    let N := if r = 0 then q else q + 1
    ∃ (sc : Fin N → Fin m ⊕ Fin n) (sid : Fin m × Fin n → Fin N),
      (∀ e, match sc (sid e) with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0) ∧
      ∀ u : Fin N, (Finset.univ.filter (fun e => sid e = u)).card ≤ if u.val < q then L else r := by
  intro q r N
  rcases hdiv with hLm | hLdvd
  · let k := n / L
    let rem := n % L
    have hn_eq : n = k * L + rem := by dsimp only [k, rem]; have := Nat.div_add_mod n L; nlinarith
    have hrem_lt : rem < L := Nat.mod_lt n hLpos
    have hq_eq : q = m * k + (m * rem) / L := by
      dsimp only [q]
      have hmn_eq : m * n = m * rem + (m * k) * L := by rw [hn_eq]; ring
      rw [hmn_eq, Nat.add_mul_div_right _ _ hLpos]; omega
    have hr_eq : r = (m * rem) % L := by
      dsimp only [r]
      have hmn_eq : m * n = m * rem + (m * k) * L := by rw [hn_eq]; ring
      rw [hmn_eq, Nat.add_mul_mod_self_right]
    have hres_div_lt : ∀ t < m * rem, t / L < n := by
      intro t ht
      have h1 : m * rem < m * L := Nat.mul_lt_mul_of_pos_left hrem_lt hm
      have h2 : m * L ≤ n * L := Nat.mul_le_mul_right L hmn
      exact Nat.div_lt_of_lt_mul (by nlinarith)
    let resMap : ℕ → Fin m × Fin n := fun t =>
      if ht : t < m * rem then (⟨t % m, Nat.mod_lt t hm⟩, ⟨t / L, hres_div_lt t ht⟩)
      else (⟨0, hm⟩, ⟨0, by omega⟩)
    let Res : Finset (Fin m × Fin n) := (Finset.range (m * rem)).image resMap
    have hres_inj : Set.InjOn resMap ↑(Finset.range (m * rem)) := by
      intro t1 ht1 t2 ht2 heq
      rw [Finset.mem_coe, Finset.mem_range] at ht1 ht2
      dsimp only [resMap] at heq
      rw [dif_pos ht1, dif_pos ht2] at heq
      have hmod : t1 % m = t2 % m := congrArg (fun x => x.1.val) heq
      have hdiv_eq : t1 / L = t2 / L := congrArg (fun x => x.2.val) heq
      have h1 := Nat.div_add_mod t1 m
      have h2 := Nat.div_add_mod t2 m
      have h3 := Nat.div_add_mod t1 L
      have h4 := Nat.div_add_mod t2 L
      have hm1 : t1 % L < L := Nat.mod_lt t1 hLpos
      have hm2 : t2 % L < L := Nat.mod_lt t2 hLpos
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hqlt : t1 / m < t2 / m := by
          by_contra hge; push_neg at hge
          have : m * (t2 / m) ≤ m * (t1 / m) := Nat.mul_le_mul_left m hge
          omega
        have hmul : (t1 / m + 1) * m ≤ (t2 / m) * m := Nat.mul_le_mul_right m hqlt
        have hdiff : m + t1 ≤ t2 := by nlinarith only [h1, h2, hmod, hmul]
        rw [hdiv_eq] at h3; omega
      · have hqlt : t2 / m < t1 / m := by
          by_contra hge; push_neg at hge
          have : m * (t1 / m) ≤ m * (t2 / m) := Nat.mul_le_mul_left m hge
          omega
        have hmul : (t2 / m + 1) * m ≤ (t1 / m) * m := Nat.mul_le_mul_right m hqlt
        have hdiff : m + t2 ≤ t1 := by nlinarith only [h1, h2, hmod, hmul]
        rw [hdiv_eq] at h3; omega
    have hrow_card : ∀ i : Fin m,
        ((Finset.univ : Finset (Fin n)).filter (fun j => (i, j) ∉ Res)).card ≤ k * L := by
      intro i
      let hit : Finset (Fin n) := Finset.univ.filter (fun j => (i, j) ∈ Res)
      let f : Fin rem → Fin n := fun u => ⟨(u.val * m + i.val) / L, by
        have ht : u.val * m + i.val < m * rem := by
          have : (u.val + 1) * m ≤ rem * m := Nat.mul_le_mul_right m u.isLt
          nlinarith [i.isLt]
        exact hres_div_lt _ ht⟩
      have hf_maps : ∀ u ∈ (Finset.univ : Finset (Fin rem)), f u ∈ hit := by
        intro u _
        have ht : u.val * m + i.val < m * rem := by
          have : (u.val + 1) * m ≤ rem * m := Nat.mul_le_mul_right m u.isLt
          nlinarith [i.isLt]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨u.val * m + i.val, Finset.mem_range.mpr ht, ?_⟩⟩
        dsimp only [resMap, f]
        rw [dif_pos ht]
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hf_inj : Set.InjOn f ↑(Finset.univ : Finset (Fin rem)) := by
        intro u1 _ u2 _ heq
        have hv : (u1.val * m + i.val) / L = (u2.val * m + i.val) / L := congrArg Fin.val heq
        ext
        by_contra hne
        have h1 := Nat.div_add_mod (u1.val * m + i.val) L
        have h2 := Nat.div_add_mod (u2.val * m + i.val) L
        have hm1 : (u1.val * m + i.val) % L < L := Nat.mod_lt _ hLpos
        have hm2 : (u2.val * m + i.val) % L < L := Nat.mod_lt _ hLpos
        rw [hv] at h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : (u1.val + 1) * m ≤ u2.val * m := Nat.mul_le_mul_right m hlt
          have hdiff : m + (u1.val * m + i.val) ≤ u2.val * m + i.val := by nlinarith only [hmul]
          omega
        · have hmul : (u2.val + 1) * m ≤ u1.val * m := Nat.mul_le_mul_right m hgt
          have hdiff : m + (u2.val * m + i.val) ≤ u1.val * m + i.val := by nlinarith only [hmul]
          omega
      have hhit_ge : rem ≤ hit.card := by
        have := Finset.card_le_card_of_injOn f hf_maps hf_inj
        simpa using this
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => (i, j) ∈ Res) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hsplit
      change (Finset.univ.filter (fun j : Fin n => (i, j) ∉ Res)).card ≤ k * L
      change hit.card + (Finset.univ.filter (fun j : Fin n => (i, j) ∉ Res)).card = n at hsplit
      omega
    have hk_pos : 0 < k := Nat.div_pos hLn hLpos
    have hpack_ex : ∀ i : Fin m, ∃ g : Fin n → Fin k,
        ∀ b : Fin k, ((Finset.univ.filter (fun j : Fin n => (i, j) ∉ Res)).filter (fun j => g j = b)).card ≤ L := by
      intro i
      have hsum : ∑ _b ∈ (Finset.univ : Finset (Fin k)), L = k * L := by simp
      obtain ⟨g, _, hcap⟩ := pack_into_slots ⟨0, hk_pos⟩ (Finset.univ : Finset (Fin k)) (fun _ => L)
        (Finset.univ.filter (fun j : Fin n => (i, j) ∉ Res)) (by rw [hsum]; exact hrow_card i)
      exact ⟨g, fun b => hcap b (Finset.mem_univ b)⟩
    let rowB : Fin m → Fin n → Fin k := fun i => Classical.choose (hpack_ex i)
    have hrowB : ∀ i b, ((Finset.univ.filter (fun j : Fin n => (i, j) ∉ Res)).filter (fun j => rowB i j = b)).card ≤ L :=
      fun i b => Classical.choose_spec (hpack_ex i) b
    have hN_ge : m * k ≤ N := by
      have h1 : m * k ≤ q := by rw [hq_eq]; exact Nat.le_add_right _ _
      dsimp only [N]; split_ifs <;> omega
    have hres_j_bound : ∀ i j, (i, j) ∈ Res → m * k + j.val < N := by
      intro i j hij
      rcases Finset.mem_image.mp hij with ⟨t, ht, hteq⟩
      rw [Finset.mem_range] at ht
      dsimp only [resMap] at hteq
      rw [dif_pos ht] at hteq
      have hjv : j.val = t / L := (congrArg (fun x => x.2.val) hteq).symm
      rw [hjv]
      dsimp only [N]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]
        have hmul : m * rem = ((m * rem) / L) * L := by
          have := Nat.div_add_mod (m * rem) L; rw [← hr_eq, hr0] at this; nlinarith
        have hlt : t / L < (m * rem) / L := Nat.div_lt_of_lt_mul (by nlinarith)
        omega
      · simp only [hr0, ↓reduceIte]
        have hle : t / L ≤ (m * rem) / L := Nat.div_le_div_right (le_of_lt ht)
        omega
    have hcol_lt_n : ∀ u : Fin N, m * k ≤ u.val → u.val - m * k < n := by
      intro u hu
      have h1 : (m * rem) / L < n := by
        have ha : m * rem < m * L := Nat.mul_lt_mul_of_pos_left hrem_lt hm
        have hb : m * L ≤ n * L := Nat.mul_le_mul_right L hmn
        exact Nat.div_lt_of_lt_mul (by nlinarith)
      have huN : u.val < N := u.isLt
      dsimp only [N] at huN
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte] at huN; omega
      · simp only [hr0, ↓reduceIte] at huN
        have h2 : (m * rem) / L + 1 ≤ n := h1
        by_cases hlt : u.val - m * k < (m * rem) / L
        · omega
        · have heq : u.val - m * k = (m * rem) / L := by omega
          omega
    let sc : Fin N → Fin m ⊕ Fin n := fun u =>
      if hu : u.val < m * k then Sum.inl ⟨u.val / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      else Sum.inr ⟨u.val - m * k, hcol_lt_n u (by omega)⟩
    let sid : Fin m × Fin n → Fin N := fun e =>
      if he : e ∈ Res then ⟨m * k + e.2.val, hres_j_bound e.1 e.2 he⟩
      else ⟨e.1.val * k + (rowB e.1 e.2).val, by
        have : (e.1.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k e.1.isLt
        have := (rowB e.1 e.2).isLt
        nlinarith⟩
    refine ⟨sc, sid, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ Res
      · dsimp only [sid]; rw [dif_pos he]
        dsimp only [sc]; rw [dif_neg (by omega)]
        exact Fin.ext (by dsimp only; omega)
      · dsimp only [sid]; rw [dif_neg he]
        have hlt : e.1.val * k + (rowB e.1 e.2).val < m * k := by
          have : (e.1.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k e.1.isLt
          have := (rowB e.1 e.2).isLt; nlinarith
        dsimp only [sc]; rw [dif_pos hlt]
        exact Fin.ext (by
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (rowB e.1 e.2).isLt, Nat.add_zero])
    · intro u
      by_cases hu : u.val < m * k
      · have huq : u.val < q := by
          have h1 : m * k ≤ q := by rw [hq_eq]; exact Nat.le_add_right _ _
          omega
        simp only [huq, ↓reduceIte]
        let i0 : Fin m := ⟨u.val / k, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let b0 : Fin k := ⟨u.val % k, Nat.mod_lt _ hk_pos⟩
        have hmaps : ∀ e ∈ Finset.univ.filter (fun e : Fin m × Fin n => sid e = u),
            e.2 ∈ (Finset.univ.filter (fun j : Fin n => (i0, j) ∉ Res)).filter (fun j => rowB i0 j = b0) := by
          intro e he
          have hsid := (Finset.mem_filter.mp he).2
          have hnotRes : e ∉ Res := by
            intro hR; dsimp only [sid] at hsid; rw [dif_pos hR] at hsid
            have hv := congrArg Fin.val hsid; dsimp only at hv; omega
          dsimp only [sid] at hsid; rw [dif_neg hnotRes] at hsid
          have hv := congrArg Fin.val hsid; dsimp only at hv
          have hi0 : e.1 = i0 := Fin.ext (by
            dsimp only [i0]; rw [← hv, Nat.mul_comm, Nat.mul_add_div hk_pos,
              Nat.div_eq_of_lt (rowB e.1 e.2).isLt, Nat.add_zero])
          have hb0 : rowB e.1 e.2 = b0 := Fin.ext (by
            dsimp only [b0]; rw [← hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (rowB e.1 e.2).isLt])
          rw [← hi0]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotRes⟩, hb0⟩
        have hinj : Set.InjOn Prod.snd ((Finset.univ.filter (fun e : Fin m × Fin n => sid e = u)) : Set (Fin m × Fin n)) := by
          intro e1 he1 e2 he2 h2
          rw [Finset.mem_coe] at he1 he2
          have h1 : e1.1 = i0 := by
            have hsid := (Finset.mem_filter.mp he1).2
            have hnotRes : e1 ∉ Res := fun hR => by
              dsimp only [sid] at hsid; rw [dif_pos hR] at hsid
              have hv := congrArg Fin.val hsid; dsimp only at hv; omega
            dsimp only [sid] at hsid; rw [dif_neg hnotRes] at hsid
            have hv := congrArg Fin.val hsid; dsimp only at hv
            exact Fin.ext (by dsimp only [i0]; rw [← hv, Nat.mul_comm, Nat.mul_add_div hk_pos,
              Nat.div_eq_of_lt (rowB e1.1 e1.2).isLt, Nat.add_zero])
          have h1' : e2.1 = i0 := by
            have hsid := (Finset.mem_filter.mp he2).2
            have hnotRes : e2 ∉ Res := fun hR => by
              dsimp only [sid] at hsid; rw [dif_pos hR] at hsid
              have hv := congrArg Fin.val hsid; dsimp only at hv; omega
            dsimp only [sid] at hsid; rw [dif_neg hnotRes] at hsid
            have hv := congrArg Fin.val hsid; dsimp only at hv
            exact Fin.ext (by dsimp only [i0]; rw [← hv, Nat.mul_comm, Nat.mul_add_div hk_pos,
              Nat.div_eq_of_lt (rowB e2.1 e2.2).isLt, Nat.add_zero])
          exact Prod.ext (h1.trans h1'.symm) h2
        exact le_trans (Finset.card_le_card_of_injOn Prod.snd hmaps hinj) (hrowB i0 b0)
      · let c := u.val - m * k
        let T : Finset ℕ := (Finset.range (m * rem)).filter (fun t => t / L = c)
        have hsub : Finset.univ.filter (fun e : Fin m × Fin n => sid e = u) ⊆ T.image resMap := by
          intro e he
          have hsid := (Finset.mem_filter.mp he).2
          have hR : e ∈ Res := by
            by_contra hnot
            dsimp only [sid] at hsid; rw [dif_neg hnot] at hsid
            have hv := congrArg Fin.val hsid; dsimp only at hv
            have : (e.1.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k e.1.isLt
            have := (rowB e.1 e.2).isLt; nlinarith
          dsimp only [sid] at hsid; rw [dif_pos hR] at hsid
          have hv := congrArg Fin.val hsid; dsimp only at hv
          rcases Finset.mem_image.mp hR with ⟨t, ht, hteq⟩
          rw [Finset.mem_range] at ht
          have hdiv_t : t / L = c := by
            dsimp only [resMap] at hteq; rw [dif_pos ht] at hteq
            have hj := congrArg (fun x => x.2.val) hteq; dsimp only at hj
            dsimp only [c]; omega
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdiv_t⟩, hteq⟩
        have hT_sub : T ⊆ Finset.Ico (c * L) (min (m * rem) ((c + 1) * L)) := by
          intro t ht
          obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
          rw [Finset.mem_range] at ht1
          rw [Finset.mem_Ico]
          have hdiv := Nat.div_add_mod t L
          have hmod : t % L < L := Nat.mod_lt t hLpos
          rw [ht2] at hdiv
          have hcomm : L * c = c * L := Nat.mul_comm L c
          constructor
          · omega
          · refine lt_min ht1 ?_
            have h1 : (c + 1) * L = c * L + L := by ring
            omega
        have hcard_le : (Finset.univ.filter (fun e : Fin m × Fin n => sid e = u)).card ≤
            min (m * rem) ((c + 1) * L) - c * L := by
          calc (Finset.univ.filter (fun e : Fin m × Fin n => sid e = u)).card
              ≤ (T.image resMap).card := Finset.card_le_card hsub
            _ ≤ T.card := Finset.card_image_le
            _ ≤ (Finset.Ico (c * L) (min (m * rem) ((c + 1) * L))).card := Finset.card_le_card hT_sub
            _ = min (m * rem) ((c + 1) * L) - c * L := Nat.card_Ico _ _
        by_cases huq : u.val < q
        · simp only [huq, ↓reduceIte]
          have : min (m * rem) ((c + 1) * L) ≤ (c + 1) * L := min_le_right _ _
          have hsub_le : (c + 1) * L - c * L = L := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
          omega
        · simp only [huq, ↓reduceIte]
          have hc_eq : c = (m * rem) / L := by
            have huN := u.isLt; dsimp only [N] at huN
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte] at huN; omega
            · simp only [hr0, ↓reduceIte] at huN; dsimp only [c]; omega
          have h1 : min (m * rem) ((c + 1) * L) ≤ m * rem := min_le_left _ _
          have hdiv := Nat.div_add_mod (m * rem) L
          rw [← hc_eq, ← hr_eq] at hdiv
          have hcomm : L * c = c * L := Nat.mul_comm L c
          have : m * rem - c * L = r := by omega
          omega
  · obtain ⟨k, hk⟩ := hLdvd
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk; omega
    have hq_eq : q = m * k := by
      dsimp only [q]; rw [hk, show m * (L * k) = (m * k) * L by ring, Nat.mul_div_cancel _ hLpos]
    have hr_eq : r = 0 := by
      dsimp only [r]; rw [hk, show m * (L * k) = (m * k) * L by ring, Nat.mul_mod_left]
    have hN_eq : N = m * k := by dsimp only [N]; simp [hr_eq, hq_eq]
    have hdiv_lt_k : ∀ j : Fin n, j.val / L < k := fun j =>
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt hk)
    let sc : Fin N → Fin m ⊕ Fin n := fun u =>
      Sum.inl ⟨u.val / k, Nat.div_lt_of_lt_mul (by
        have hu : u.val < m * k := lt_of_lt_of_eq u.isLt hN_eq
        rwa [mul_comm])⟩
    let sid : Fin m × Fin n → Fin N := fun e =>
      ⟨e.1.val * k + e.2.val / L, by
        rw [hN_eq]
        have h1 : (e.1.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k e.1.isLt
        have h2 : e.2.val / L < k := hdiv_lt_k e.2
        nlinarith only [h1, h2]⟩
    refine ⟨sc, sid, ?_, ?_⟩
    · intro e
      dsimp only [sc, sid]
      have h2 : e.2.val / L < k := hdiv_lt_k e.2
      exact Fin.ext (by
        dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt h2, Nat.add_zero])
    · intro u
      have huq : u.val < q := by have := u.isLt; omega
      simp only [huq, ↓reduceIte]
      have hmaps : ∀ e ∈ Finset.univ.filter (fun e : Fin m × Fin n => sid e = u), e.2.val % L ∈ Finset.range L :=
        fun e _ => Finset.mem_range.mpr (Nat.mod_lt _ hLpos)
      have hinj : Set.InjOn (fun e : Fin m × Fin n => e.2.val % L) ((Finset.univ.filter (fun e => sid e = u)) : Set (Fin m × Fin n)) := by
        intro e1 he1 e2 he2 hmod
        rw [Finset.mem_coe] at he1 he2
        have hs1 := congrArg Fin.val (Finset.mem_filter.mp he1).2
        have hs2 := congrArg Fin.val (Finset.mem_filter.mp he2).2
        dsimp only [sid] at hs1 hs2
        have hd1 : e1.2.val / L < k := hdiv_lt_k e1.2
        have hd2 : e2.2.val / L < k := hdiv_lt_k e2.2
        have he1_eq : e1.1 = e2.1 := Fin.ext (by
          have ha : (e1.1.val * k + e1.2.val / L) / k = e1.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hd1, Nat.add_zero]
          have hb : (e2.1.val * k + e2.2.val / L) / k = e2.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hd2, Nat.add_zero]
          rw [← ha, hs1, ← hs2, hb])
        have hq12 : e1.2.val / L = e2.2.val / L := by
          have ha : (e1.1.val * k + e1.2.val / L) % k = e1.2.val / L := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd1]
          have hb : (e2.1.val * k + e2.2.val / L) % k = e2.2.val / L := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
          rw [← ha, hs1, ← hs2, hb]
        have he2_eq : e1.2 = e2.2 := Fin.ext (by
          have d1 := Nat.div_add_mod e1.2.val L
          have d2 := Nat.div_add_mod e2.2.val L
          dsimp only at hmod
          rw [hq12, hmod] at d1; omega)
        exact Prod.ext he1_eq he2_eq
      calc (Finset.univ.filter (fun e : Fin m × Fin n => sid e = u)).card
          ≤ (Finset.range L).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = L := Finset.card_range L

private lemma enough2384_imp_solveA (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (hdiv : min (2 * l / 3) n ≤ m ∨ min (2 * l / 3) n ∣ n)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (t : ℕ) (henough : m * n ≤ ∑ j ∈ Finset.range t, min (min (2 * l / 3) n) (2 ^ j)) :
    solveA m n b l p (singleton3 m n) t := by
  let L := min (2 * l / 3) n
  have hLK : L ≤ 2 * l / 3 := min_le_left _ _
  have hLn : L ≤ n := min_le_right _ _
  have hLpos : 0 < L := lt_min (by omega) (by omega)
  have htpos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    subst h0; simp at henough; omega
  let q := (m * n) / L
  let r := (m * n) % L
  let N := if r = 0 then q else q + 1
  have hmn_div : m * n = q * L + r := by
    dsimp only [q, r]; have := Nat.div_add_mod (m * n) L; nlinarith
  have hr_lt : r < L := Nat.mod_lt _ hLpos
  have hpart_raw := star_partition m n L hm hmn hLpos hLn hdiv
  change ∃ (sc : Fin N → Fin m ⊕ Fin n) (sid : Fin m × Fin n → Fin N),
      (∀ e, match sc (sid e) with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0) ∧
      ∀ u : Fin N, (Finset.univ.filter (fun e => sid e = u)).card ≤ if u.val < q then L else r at hpart_raw
  obtain ⟨sc, sid, hsc_inc, hsc_cap⟩ := hpart_raw
  let bigSet := (Finset.range (t + 1)).filter (fun j => j = t ∨ L ≤ 2 ^ j)
  have hbig_ne : bigSet.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩⟩
  let s := bigSet.min' hbig_ne
  have hs_le_t : s ≤ t := by
    have := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem bigSet hbig_ne)).1); omega
  have hs_lt : ∀ j < s, 2 ^ j < L := by
    intro j hj
    by_contra hge; push_neg at hge
    have hm' : j ∈ bigSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr hge⟩
    exact not_lt_of_ge (Finset.min'_le bigSet j hm') hj
  have hs_ge : ∀ j, s ≤ j → j < t → L ≤ 2 ^ j := by
    intro j hsj hjt
    have hsm := (Finset.mem_filter.mp (Finset.min'_mem bigSet hbig_ne)).2
    rcases hsm with hst | hsL
    · omega
    · exact le_trans hsL (Nat.pow_le_pow_right (by omega) hsj)
  have hsum_split : ∑ j ∈ Finset.range t, min L (2 ^ j) = (2 ^ s - 1) + (t - s) * L := by
    have h1 : Finset.range t = Finset.Ico 0 s ∪ Finset.Ico s t := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 0 s) (Finset.Ico s t) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj]
    have ha : ∑ j ∈ Finset.Ico 0 s, min L (2 ^ j) = 2 ^ s - 1 := by
      rw [Nat.Ico_zero_eq_range, ← sum_pow_two_range s]
      refine Finset.sum_congr rfl fun j hj => min_eq_right (le_of_lt (hs_lt j (Finset.mem_range.mp hj)))
    have hb : ∑ j ∈ Finset.Ico s t, min L (2 ^ j) = (t - s) * L := by
      have hcongr : ∑ j ∈ Finset.Ico s t, min L (2 ^ j) = ∑ _j ∈ Finset.Ico s t, L :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_Ico] at hj; exact min_eq_left (hs_ge j hj.1 hj.2)
      rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [ha, hb]
  have hpow_bound : 2 ^ s - 1 < 2 * L := by
    cases hs0 : s with
    | zero => simp; omega
    | succ s' =>
      have hlt := hs_lt s' (by omega)
      rw [pow_succ']
      omega
  have hq_le : q ≤ (t - s) + 1 := by
    rw [hsum_split] at henough
    nlinarith
  have hfinish : ∀ (center : Fin t → Fin m ⊕ Fin n) (assign : Fin m × Fin n → Fin t),
      (∀ e, match center (assign e) with | Sum.inl i0 => e.1 = i0 | Sum.inr j0 => e.2 = j0) →
      (∀ j : Fin t, (Finset.univ.filter (fun e => assign e = j)).card ≤ min L (2 ^ j.val)) →
      solveA m n b l p (singleton3 m n) t := by
    intro center assign hinc hcap
    exact solveA_of_assign m n b l hm hmn hb hl p hp t center assign hinc fun j =>
      le_trans (hcap j) (min_le_min_right (2 ^ j.val) hLK)
  by_cases hN_le : N ≤ t - s
  · let center : Fin t → Fin m ⊕ Fin n := fun j =>
      if hj : s ≤ j.val ∧ j.val - s < N then sc ⟨j.val - s, hj.2⟩ else Sum.inl ⟨0, hm⟩
    let assign : Fin m × Fin n → Fin t := fun e => ⟨s + (sid e).val, by have := (sid e).isLt; omega⟩
    refine hfinish center assign ?_ ?_
    · intro e
      dsimp only [center, assign]
      rw [dif_pos ⟨by omega, by have := (sid e).isLt; omega⟩]
      have h1 : (⟨s + (sid e).val - s, by have := (sid e).isLt; omega⟩ : Fin N) = sid e :=
        Fin.ext (by dsimp only; omega)
      rw [h1]; exact hsc_inc e
    · intro j
      by_cases hj : s ≤ j.val ∧ j.val - s < N
      · let u : Fin N := ⟨j.val - s, hj.2⟩
        have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) =
            Finset.univ.filter (fun e => sid e = u) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign, u, Fin.ext_iff]
          omega
        rw [hfilt]
        have hcap_u := hsc_cap u
        have hminL : min L (2 ^ j.val) = L := min_eq_left (hs_ge j.val hj.1 j.isLt)
        rw [hminL]
        split_ifs at hcap_u <;> omega
      · have hemp : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro heq; have hv := congrArg Fin.val heq; dsimp only [assign] at hv
          have := (sid e).isLt; omega
        rw [hemp]; simp
  · by_cases hq_eq_ts : q = t - s
    · have hr_pos : 0 < r := by dsimp only [N] at hN_le; split_ifs at hN_le <;> omega
      have hN_eq : N = q + 1 := by dsimp only [N]; simp [show r ≠ 0 by omega]
      have hr_le_pow : r ≤ 2 ^ s - 1 := by rw [hsum_split] at henough; nlinarith
      let uLast : Fin N := ⟨q, by omega⟩
      let Slast : Finset (Fin m × Fin n) := Finset.univ.filter (fun e => sid e = uLast)
      have hSlast_card : Slast.card ≤ ∑ j ∈ (Finset.univ.filter (fun j : Fin t => j.val < s)), 2 ^ j.val := by
        have hsum_s : ∑ j ∈ (Finset.univ.filter (fun j : Fin t => j.val < s)), 2 ^ j.val = 2 ^ s - 1 := by
          rw [← sum_pow_two_range s]
          refine Finset.sum_nbij (fun j : Fin t => j.val) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), rfl⟩
          · intro _ _; rfl
        rw [hsum_s]
        have hcap_l : Slast.card ≤ r := by
          have h := hsc_cap uLast
          simpa [Slast, uLast] using h
        omega
      let powSlots : Finset (Fin t) := Finset.univ.filter (fun j : Fin t => j.val < s)
      obtain ⟨fLast, hfLast_mem, hfLast_cap⟩ := pack_into_slots ⟨0, htpos⟩ powSlots (fun j => 2 ^ j.val) Slast hSlast_card
      let center : Fin t → Fin m ⊕ Fin n := fun j =>
        if hj : j.val < s then sc uLast else sc ⟨j.val - s, by have := j.isLt; omega⟩
      let assign : Fin m × Fin n → Fin t := fun e =>
        if h : (sid e).val < q then ⟨s + (sid e).val, by omega⟩ else fLast e
      refine hfinish center assign ?_ ?_
      · intro e
        by_cases h : (sid e).val < q
        · dsimp only [assign]; rw [dif_pos h]
          dsimp only [center]; rw [dif_neg (by omega)]
          have h1 : (⟨s + (sid e).val - s, by omega⟩ : Fin N) = sid e := Fin.ext (by dsimp only; omega)
          rw [h1]; exact hsc_inc e
        · dsimp only [assign]; rw [dif_neg h]
          have heS : e ∈ Slast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by have := (sid e).isLt; dsimp only [uLast]; omega)⟩
          have hj_lt : (fLast e).val < s := (Finset.mem_filter.mp (hfLast_mem e heS)).2
          dsimp only [center]; rw [dif_pos hj_lt]
          have hsid_eq : sid e = uLast := (Finset.mem_filter.mp heS).2
          rw [← hsid_eq]; exact hsc_inc e
      · intro j
        by_cases hj : j.val < s
        · have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) ⊆
              Slast.filter (fun e => fLast e = j) := by
            intro e he
            have ha := (Finset.mem_filter.mp he).2
            have hnotq : ¬((sid e).val < q) := by
              intro hlt; dsimp only [assign] at ha; rw [dif_pos hlt] at ha
              have hv := congrArg Fin.val ha; dsimp only at hv; omega
            dsimp only [assign] at ha; rw [dif_neg hnotq] at ha
            have heS : e ∈ Slast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by have := (sid e).isLt; dsimp only [uLast]; omega)⟩
            exact Finset.mem_filter.mpr ⟨heS, ha⟩
          rw [min_eq_right (le_of_lt (hs_lt j.val hj))]
          exact le_trans (Finset.card_le_card hfilt) (hfLast_cap j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
        · let u : Fin N := ⟨j.val - s, by have := j.isLt; omega⟩
          have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) ⊆
              Finset.univ.filter (fun e => sid e = u) := by
            intro e he
            have ha := (Finset.mem_filter.mp he).2
            by_cases hlt : (sid e).val < q
            · dsimp only [assign] at ha; rw [dif_pos hlt] at ha
              have hv := congrArg Fin.val ha; dsimp only at hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp only [u]; omega)⟩
            · dsimp only [assign] at ha; rw [dif_neg hlt] at ha
              have heS : e ∈ Slast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by have := (sid e).isLt; dsimp only [uLast]; omega)⟩
              have hjlt : (fLast e).val < s := (Finset.mem_filter.mp (hfLast_mem e heS)).2
              rw [ha] at hjlt; omega
          rw [min_eq_left (hs_ge j.val (by omega) j.isLt)]
          have hcap_u := hsc_cap u
          have huq : u.val < q := by dsimp only [u]; have := j.isLt; omega
          simp only [huq, ↓reduceIte] at hcap_u
          exact le_trans (Finset.card_le_card hfilt) hcap_u
    · have hNq : N ≤ q + 1 := by dsimp only [N]; split_ifs <;> omega
      have hq_eq : q = (t - s) + 1 := by omega
      have hLr_le : L + r ≤ 2 ^ s - 1 := by rw [hsum_split] at henough; nlinarith
      have hL_lt_pow : L < 2 ^ s := by omega
      let TA : Finset (Fin t) := Finset.univ.filter (fun j : Fin t => j.val < s ∧ (L / 2 ^ j.val) % 2 = 1)
      let TB : Finset (Fin t) := Finset.univ.filter (fun j : Fin t => j.val < s ∧ (L / 2 ^ j.val) % 2 ≠ 1)
      have hTA_sum : ∑ j ∈ TA, 2 ^ j.val = L := by
        rw [← sum_pow_two_bits s L hL_lt_pow]
        refine Finset.sum_nbij (fun j : Fin t => j.val) ?_ ?_ ?_ ?_
        · intro j hj; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro j hj; rw [Finset.mem_coe] at hj; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at h1
          exact ⟨⟨j, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩), rfl⟩
        · intro _ _; rfl
      have hTB_sum : ∑ j ∈ TB, 2 ^ j.val = (2 ^ s - 1) - L := by
        have htot : (∑ j ∈ TA, 2 ^ j.val) + (∑ j ∈ TB, 2 ^ j.val) = 2 ^ s - 1 := by
          have hdisj : Disjoint TA TB := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            exact (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2.2
          rw [← Finset.sum_union hdisj]
          have hunion : TA ∪ TB = Finset.univ.filter (fun j : Fin t => j.val < s) := by
            ext j; simp only [TA, TB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : j.val < s <;> by_cases h2 : (L / 2 ^ j.val) % 2 = 1 <;> simp [h1, h2]
          rw [hunion, ← sum_pow_two_range s]
          refine Finset.sum_nbij (fun j : Fin t => j.val) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), rfl⟩
          · intro _ _; rfl
        omega
      let uA : Fin N := ⟨t - s, by dsimp only [N]; split_ifs <;> omega⟩
      let SA : Finset (Fin m × Fin n) := Finset.univ.filter (fun e => sid e = uA)
      have hSA_card : SA.card ≤ ∑ j ∈ TA, 2 ^ j.val := by
        rw [hTA_sum]; have h := hsc_cap uA; dsimp only [uA] at h
        have hlt : t - s < q := by omega
        simp only [hlt, ↓reduceIte] at h; exact h
      obtain ⟨fA, hfA_mem, hfA_cap⟩ := pack_into_slots ⟨0, htpos⟩ TA (fun j => 2 ^ j.val) SA hSA_card
      let SB : Finset (Fin m × Fin n) := Finset.univ.filter (fun e => q ≤ (sid e).val)
      have hSB_card : SB.card ≤ ∑ j ∈ TB, 2 ^ j.val := by
        rw [hTB_sum]
        by_cases hr0 : r = 0
        · have hemp : SB = ∅ := by
            ext e; simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have := (sid e).isLt; dsimp only [N] at this; simp only [hr0, ↓reduceIte] at this; omega
          rw [hemp]; simp
        · let uB : Fin N := ⟨q, by dsimp only [N]; simp [hr0]⟩
          have hSB_eq : SB = Finset.univ.filter (fun e => sid e = uB) := by
            ext e; simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, uB, Fin.ext_iff]
            have := (sid e).isLt; dsimp only [N] at this; simp only [hr0, ↓reduceIte] at this; omega
          rw [hSB_eq]
          have h : (Finset.univ.filter (fun e => sid e = uB)).card ≤ r := by
            have h0 := hsc_cap uB; simpa [uB] using h0
          omega
      obtain ⟨fB, hfB_mem, hfB_cap⟩ := pack_into_slots ⟨0, htpos⟩ TB (fun j => 2 ^ j.val) SB hSB_card
      let scB : Fin m ⊕ Fin n := if hqN : q < N then sc ⟨q, hqN⟩ else Sum.inl ⟨0, hm⟩
      let center : Fin t → Fin m ⊕ Fin n := fun j =>
        if hj : j.val < s then
          if (L / 2 ^ j.val) % 2 = 1 then sc uA else scB
        else sc ⟨j.val - s, by have := j.isLt; dsimp only [N]; split_ifs <;> omega⟩
      let assign : Fin m × Fin n → Fin t := fun e =>
        if h1 : (sid e).val < t - s then ⟨s + (sid e).val, by omega⟩
        else if h2 : (sid e).val = t - s then fA e
        else fB e
      refine hfinish center assign ?_ ?_
      · intro e
        by_cases h1 : (sid e).val < t - s
        · dsimp only [assign]; rw [dif_pos h1]
          dsimp only [center]; rw [dif_neg (by omega)]
          have h1' : (⟨s + (sid e).val - s, by dsimp only [N]; split_ifs <;> omega⟩ : Fin N) = sid e :=
            Fin.ext (by dsimp only; omega)
          rw [h1']; exact hsc_inc e
        · by_cases h2 : (sid e).val = t - s
          · dsimp only [assign]; rw [dif_neg h1, dif_pos h2]
            have heA : e ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩
            have hmem := (Finset.mem_filter.mp (hfA_mem e heA)).2
            dsimp only [center]; rw [dif_pos hmem.1, if_pos hmem.2]
            have hsid_eq : sid e = uA := Fin.ext h2
            rw [← hsid_eq]; exact hsc_inc e
          · dsimp only [assign]; rw [dif_neg h1, dif_neg h2]
            have hge : q ≤ (sid e).val := by omega
            have heB : e ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hmem := (Finset.mem_filter.mp (hfB_mem e heB)).2
            dsimp only [center]; rw [dif_pos hmem.1, if_neg hmem.2]
            have hqN : q < N := by have := (sid e).isLt; omega
            dsimp only [scB]; rw [dif_pos hqN]
            have hsid_eq : sid e = ⟨q, hqN⟩ := Fin.ext (by
              dsimp only; have := (sid e).isLt; dsimp only [N] at this; split_ifs at this <;> omega)
            rw [← hsid_eq]; exact hsc_inc e
      · intro j
        by_cases hj : j.val < s
        · rw [min_eq_right (le_of_lt (hs_lt j.val hj))]
          by_cases hbit : (L / 2 ^ j.val) % 2 = 1
          · have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) ⊆
                SA.filter (fun e => fA e = j) := by
              intro e he
              have ha := (Finset.mem_filter.mp he).2
              by_cases h1 : (sid e).val < t - s
              · dsimp only [assign] at ha; rw [dif_pos h1] at ha
                have hv := congrArg Fin.val ha; dsimp only at hv; omega
              · by_cases h2 : (sid e).val = t - s
                · dsimp only [assign] at ha; rw [dif_neg h1, dif_pos h2] at ha
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩, ha⟩
                · dsimp only [assign] at ha; rw [dif_neg h1, dif_neg h2] at ha
                  have heB : e ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                  have hnb := (Finset.mem_filter.mp (hfB_mem e heB)).2.2
                  rw [ha] at hnb; exact (hnb hbit).elim
            exact le_trans (Finset.card_le_card hfilt) (hfA_cap j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hbit⟩))
          · have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) ⊆
                SB.filter (fun e => fB e = j) := by
              intro e he
              have ha := (Finset.mem_filter.mp he).2
              by_cases h1 : (sid e).val < t - s
              · dsimp only [assign] at ha; rw [dif_pos h1] at ha
                have hv := congrArg Fin.val ha; dsimp only at hv; omega
              · by_cases h2 : (sid e).val = t - s
                · dsimp only [assign] at ha; rw [dif_neg h1, dif_pos h2] at ha
                  have heA : e ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩
                  have hb1 := (Finset.mem_filter.mp (hfA_mem e heA)).2.2
                  rw [ha] at hb1; exact (hbit hb1).elim
                · dsimp only [assign] at ha; rw [dif_neg h1, dif_neg h2] at ha
                  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ha⟩
            exact le_trans (Finset.card_le_card hfilt) (hfB_cap j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hbit⟩))
        · rw [min_eq_left (hs_ge j.val (by omega) j.isLt)]
          let u : Fin N := ⟨j.val - s, by have := j.isLt; dsimp only [N]; split_ifs <;> omega⟩
          have hfilt : Finset.univ.filter (fun e : Fin m × Fin n => assign e = j) ⊆
              Finset.univ.filter (fun e => sid e = u) := by
            intro e he
            have ha := (Finset.mem_filter.mp he).2
            by_cases h1 : (sid e).val < t - s
            · dsimp only [assign] at ha; rw [dif_pos h1] at ha
              have hv := congrArg Fin.val ha; dsimp only at hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp only [u]; omega)⟩
            · by_cases h2 : (sid e).val = t - s
              · dsimp only [assign] at ha; rw [dif_neg h1, dif_pos h2] at ha
                have heA : e ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩
                have hjlt := (Finset.mem_filter.mp (hfA_mem e heA)).2.1
                rw [ha] at hjlt; omega
              · dsimp only [assign] at ha; rw [dif_neg h1, dif_neg h2] at ha
                have heB : e ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                have hjlt := (Finset.mem_filter.mp (hfB_mem e heB)).2.1
                rw [ha] at hjlt; omega
          have hcap_u := hsc_cap u
          have huq : u.val < q := by dsimp only [u]; have := j.isLt; omega
          simp only [huq, ↓reduceIte] at hcap_u
          exact le_trans (Finset.card_le_card hfilt) hcap_u

private lemma main_proof_2384 (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (hdiv : min (2 * l / 3) n ≤ m ∨ min (2 * l / 3) n ∣ n)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodFam m n p)
    (t : ℕ) :
    let enough := m * n ≤ ∑ j ∈ Finset.range t, min (min (2 * l / 3) n) (2 ^ j)
    (solveA m n b l p (fun _ => True) t ↔ enough) ∧ (solveA m n b l p (singleton3 m n) t ↔ enough) := by
  intro enough
  have h1 : solveA m n b l p (fun _ => True) t → enough := fun h => (solveA_imp_bounds m n b l hm hmn hb hl p hp t h).2
  have h2 : enough → solveA m n b l p (singleton3 m n) t := enough2384_imp_solveA m n b l hm hmn hb hl hdiv p hp t
  have h3 : solveA m n b l p (singleton3 m n) t → solveA m n b l p (fun _ => True) t := by
    rintro ⟨ask, bits, _, hinj, hbits⟩
    exact ⟨ask, bits, fun _ => trivial, hinj, hbits⟩
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h1 (h3 h), h2⟩⟩

end PEqualNP.Outside.L_lib_2384_aux

theorem PEqualNP.Outside.L_lib_2384 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → m ≤ n → 0 < b → 2 ≤ l →
  let s := m+n
  let pitch := b+l
  let D := s*pitch+b
  let mesh := fun (x y : ℕ) => x % pitch ≤ b ∨ y % pitch ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*pitch+b) (i.2.val*pitch+b) = 6*w i
  let J := Fin s
  let E := Fin m × Fin n
  let Family := Option E → J → F
  let good := fun (p : Family) => ∀ d : Option E,
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : J, ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : E, d = some e →
        (i.val,j.val) ≠ (e.1.val,m+e.2.val)
  let Menu := J → Set ℤ
  let accepts := fun (p : Family) (d : Option E) (A : Menu) => ∃ z : J → ℤ,
    (∀ i, z i ∈ A i) ∧ fits (fun h => ∑ i : J, if p d i = h then z i else 0)
  let K := 2*l/3
  let singleton := fun (A : Menu) => ∀ i, ∃ z : ℤ, A i = {z}
  let solve := fun (p : Family) (Q : Menu → Prop) (t : ℕ) =>
    ∃ (ask : List Bool → Menu) (bits : Option E → Fin t → Bool),
      (∀ h, Q (ask h)) ∧ Function.Injective bits ∧
      ∀ d j, bits d j = true ↔ accepts p d (ask ((List.ofFn (bits d)).take j.val))
  let L := min K n
  (L ≤ m ∨ L ∣ n) → ∀ (p : Family), good p → ∀ t : ℕ,
    let enough := m*n ≤ ∑ j ∈ Finset.range t, min L (2^j)
    (solve p (fun _ => True) t ↔ enough) ∧ (solve p singleton t ↔ enough) := by
  dsimp only
  intro m n b l hm hmn hb hl hdiv p hp t
  have hmain := PEqualNP.Outside.L_lib_2384_aux.main_proof_2384 m n b l hm hmn hb hl hdiv p hp t
  dsimp only at hmain
  have hacc : ∀ d A,
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        ∃ f : ℕ → ℕ → Fin 3,
          (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
            (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
            (x < (m + n) * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
            (y < (m + n) * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
          (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
            x = 0 ∨ x = (m + n) * (b + l) + b ∨ y = 0 ∨ y = (m + n) * (b + l) + b → (f x y).val = (x + y) % 3) ∧
          ∀ i : Fin (m + n) × Fin (m + n),
            (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val) (Classical.propDecidable _) 1 (-1)) +
            (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val) (Classical.propDecidable _) 1 (-1)) -
            (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val) (Classical.propDecidable _) 1 (-1)) -
            (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val) (Classical.propDecidable _) 1 (-1)) =
            6 * ∑ j : Fin (m + n), @ite ℤ (p d j = i) (Classical.propDecidable _) (z j) 0) ↔
      PEqualNP.Outside.L_lib_2384_aux.accepts3 m n b l p d A := by
    intro d A
    simp only [PEqualNP.Outside.L_lib_2384_aux.ite_int_cl]
    rfl
  have hsolve : ∀ Q : (Fin (m + n) → Set ℤ) → Prop,
      (∃ (ask : List Bool → (Fin (m + n) → Set ℤ)) (bits : Option (Fin m × Fin n) → Fin t → Bool),
        (∀ h, Q (ask h)) ∧ Function.Injective bits ∧
        ∀ d j, bits d j = true ↔
          ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask ((List.ofFn (bits d)).take j.val) i) ∧
            ∃ f : ℕ → ℕ → Fin 3,
              (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
                (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
                (x < (m + n) * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
                (y < (m + n) * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
              (∀ x ≤ (m + n) * (b + l) + b, ∀ y ≤ (m + n) * (b + l) + b,
                x = 0 ∨ x = (m + n) * (b + l) + b ∨ y = 0 ∨ y = (m + n) * (b + l) + b → (f x y).val = (x + y) % 3) ∧
              ∀ i : Fin (m + n) × Fin (m + n),
                (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
                    (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val) (Classical.propDecidable _) 1 (-1)) +
                (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                    (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val) (Classical.propDecidable _) 1 (-1)) -
                (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
                    (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val) (Classical.propDecidable _) 1 (-1)) -
                (∑ k ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
                    (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val) (Classical.propDecidable _) 1 (-1)) =
                6 * ∑ j' : Fin (m + n), @ite ℤ (p d j' = i) (Classical.propDecidable _) (z j') 0) ↔
      PEqualNP.Outside.L_lib_2384_aux.solveA m n b l p Q t := by
    intro Q
    simp_rw [hacc]
    rfl
  exact ⟨(hsolve (fun _ => True)).trans hmain.1, (hsolve _).trans hmain.2⟩
