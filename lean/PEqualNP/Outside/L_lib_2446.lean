import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2446_aux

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
      · intro h; by_contra hge; push Not at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge
        omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have hy_iff : r * p ≤ q.2.val * p + b + y ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push Not at hlt
        have : (q.2.val + 1) * p ≤ r * p := Nat.mul_le_mul_right p hlt
        have hp : p = b + l := rfl; nlinarith
      · intro h
        have : r * p ≤ q.2.val * p := Nat.mul_le_mul_right p h
        omega
    have hy_lt : q.2.val * p + b + y < D := by have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
    have hy0_lt : q.2.val * p + b < D := by have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl; nlinarith
    have h0 : q.1.val * p + b < c * p ↔ q.1.val < c := by
      constructor
      · intro h; by_contra hge; push Not at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have h1 : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push Not at hlt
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
      · intro h; by_contra hge; push Not at hge
        have : c * p ≤ q.1.val * p := Nat.mul_le_mul_right p hge; omega
      · intro h
        have : (q.1.val + 1) * p ≤ c * p := Nat.mul_le_mul_right p h
        have hp : p = b + l := rfl; nlinarith
    have h1 : r * p ≤ q.2.val * p + b ↔ r ≤ q.2.val := by
      constructor
      · intro h; by_contra hlt; push Not at hlt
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

private lemma tel_int (m : ℕ) (g : ℕ → ℤ) :
    g m - g 0 = ∑ x ∈ Finset.range m, (g (x + 1) - g x) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma rowCh_eq_two_steps (D : ℕ) (U : Finset (ℕ × ℕ)) (y : ℕ) :
    rowCh D U y = ∑ x ∈ Finset.range (D - 1), if (x, y) ∉ U ∧ (x + 1, y) ∈ U then (2 : ℤ) else 0 := by
  unfold rowCh crossed3
  have ht := tel_int (D - 1) (fun x => if (x, y) ∈ U then (1 : ℤ) else 0)
  have h1 : (∑ x ∈ Finset.range (D - 1), if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (if (D - 1, y) ∈ U then (1 : ℤ) else 0) - (if (0, y) ∈ U then (1 : ℤ) else 0) =
      (∑ x ∈ Finset.range (D - 1), if ((x, y) ∈ U ↔ (x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      ((if (D - 1, y) ∈ U then (1 : ℤ) else 0) - (if (0, y) ∈ U then (1 : ℤ) else 0)) := by ring
  rw [h1, ht, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  by_cases ha : (x, y) ∈ U <;> by_cases hb : (x + 1, y) ∈ U <;> simp [ha, hb]

private lemma colCh_eq_two_steps (D : ℕ) (U : Finset (ℕ × ℕ)) (x : ℕ) :
    colCh D U x = ∑ y ∈ Finset.range (D - 1), if (x, y) ∈ U ∧ (x, y + 1) ∉ U then (2 : ℤ) else 0 := by
  unfold colCh crossed3
  have ht := tel_int (D - 1) (fun y => if (x, y) ∈ U then (1 : ℤ) else 0)
  have ht' : (if (x, 0) ∈ U then (1 : ℤ) else 0) - (if (x, D - 1) ∈ U then (1 : ℤ) else 0) =
      ∑ y ∈ Finset.range (D - 1), ((if (x, y) ∈ U then (1 : ℤ) else 0) - (if (x, y + 1) ∈ U then (1 : ℤ) else 0)) := by
    have : -(∑ y ∈ Finset.range (D - 1), ((if (x, y + 1) ∈ U then (1 : ℤ) else 0) - (if (x, y) ∈ U then (1 : ℤ) else 0))) =
        ∑ y ∈ Finset.range (D - 1), ((if (x, y) ∈ U then (1 : ℤ) else 0) - (if (x, y + 1) ∈ U then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y _; ring
    linarith
  have h1 : (∑ y ∈ Finset.range (D - 1), if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) +
      (if (x, 0) ∈ U then (1 : ℤ) else 0) - (if (x, D - 1) ∈ U then (1 : ℤ) else 0) =
      (∑ y ∈ Finset.range (D - 1), if ((x, y) ∈ U ↔ (x, y + 1) ∈ U) then (0 : ℤ) else 1) +
      ((if (x, 0) ∈ U then (1 : ℤ) else 0) - (if (x, D - 1) ∈ U then (1 : ℤ) else 0)) := by ring
  rw [h1, ht', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases ha : (x, y) ∈ U <;> by_cases hb : (x, y + 1) ∈ U <;> simp [ha, hb]

private lemma fits3_nw_downset_le (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) (S0 : Finset (Fin s × Fin s)) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin s × Fin s => ∃ r ∈ S0, q.1 ≤ r.1 ∧ r.2 ≤ q.2), w q ≤ 0 := by
  let p := b + l
  let D := s * p + b
  let cells := Finset.range D ×ˢ Finset.range D
  let U : Finset (ℕ × ℕ) := cells.filter (fun c => ∃ r ∈ S0, c.1 < (r.1.val + 1) * p ∧ r.2.val * p + b ≤ c.2)
  have hcell_pt : ∀ (q : Fin s × Fin s) (dx dy : ℕ), dx < l → dy < l →
      (q.1.val * p + b + dx, q.2.val * p + b + dy) ∈ cells := by
    intro q dx dy hdx hdy
    simp only [cells, Finset.mem_product, Finset.mem_range]
    have hq1 : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hp : p = b + l := rfl
    have hD : D = s * p + b := rfl
    exact ⟨by nlinarith only [hq1, hdx, hp, hD], by nlinarith only [hq2, hdy, hp, hD]⟩
  have hx_iff : ∀ (q r : Fin s × Fin s) (dx : ℕ), dx < l →
      (q.1.val * p + b + dx < (r.1.val + 1) * p ↔ q.1 ≤ r.1) := by
    intro q r dx hdx
    have hp : p = b + l := rfl
    constructor
    · intro h; by_contra hgt; push Not at hgt
      have h1 : (r.1.val + 1) * p ≤ q.1.val * p := Nat.mul_le_mul_right p hgt
      omega
    · intro hle
      have h1 : (q.1.val + 1) * p ≤ (r.1.val + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ hle)
      nlinarith only [h1, hdx, hp]
  have hy_iff : ∀ (q r : Fin s × Fin s) (dy : ℕ), dy < l →
      (r.2.val * p + b ≤ q.2.val * p + b + dy ↔ r.2 ≤ q.2) := by
    intro q r dy hdy
    have hp : p = b + l := rfl
    constructor
    · intro h; by_contra hgt; push Not at hgt
      have h1 : (q.2.val + 1) * p ≤ r.2.val * p := Nat.mul_le_mul_right p hgt
      nlinarith only [h1, hdy, hp, h]
    · intro hle
      have h1 : r.2.val * p ≤ q.2.val * p := Nat.mul_le_mul_right p hle
      omega
  have hU_reg : U ⊆ cells ∧ ∀ q : Fin s × Fin s, ∀ dx < l, ∀ dy < l,
      (q.1.val * p + b + dx, q.2.val * p + b + dy) ∈ U ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U := by
    refine ⟨Finset.filter_subset _ _, fun q dx hdx dy hdy => ?_⟩
    have hc1 := hcell_pt q dx dy hdx hdy
    have hc0 : (q.1.val * p + b, q.2.val * p + b) ∈ cells := by
      simpa using hcell_pt q 0 0 (by omega) (by omega)
    simp only [U, Finset.mem_filter, hc1, hc0, true_and]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, by simpa using (hx_iff q r 0 (by omega)).mpr ((hx_iff q r dx hdx).mp h1),
        by simpa using (hy_iff q r 0 (by omega)).mpr ((hy_iff q r dy hdy).mp h2)⟩
    · rintro ⟨r, hr, h1, h2⟩
      have h1' : q.1.val * p + b + 0 < (r.1.val + 1) * p := by simpa using h1
      have h2' : r.2.val * p + b ≤ q.2.val * p + b + 0 := by simpa using h2
      exact ⟨r, hr, (hx_iff q r dx hdx).mpr ((hx_iff q r 0 (by omega)).mp h1'),
        (hy_iff q r dy hdy).mpr ((hy_iff q r 0 (by omega)).mp h2')⟩
  have hU_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U) =
      Finset.univ.filter (fun q : Fin s × Fin s => ∃ r ∈ S0, q.1 ≤ r.1 ∧ r.2 ≤ q.2) := by
    ext q
    have hc0 : (q.1.val * p + b, q.2.val * p + b) ∈ cells := by
      simpa using hcell_pt q 0 0 (by omega) (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, hc0]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      have h1' : q.1.val * p + b + 0 < (r.1.val + 1) * p := by simpa using h1
      have h2' : r.2.val * p + b ≤ q.2.val * p + b + 0 := by simpa using h2
      exact ⟨r, hr, (hx_iff q r 0 (by omega)).mp h1', (hy_iff q r 0 (by omega)).mp h2'⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, by simpa using (hx_iff q r 0 (by omega)).mpr h1,
        by simpa using (hy_iff q r 0 (by omega)).mpr h2⟩
  have hrow0 : ∀ y ∈ Finset.range D, rowCh D U y = 0 := by
    intro y hy; rw [Finset.mem_range] at hy
    rw [rowCh_eq_two_steps]
    apply Finset.sum_eq_zero; intro x hx; rw [Finset.mem_range] at hx
    rw [if_neg]; intro ⟨hn, hp1⟩; apply hn
    simp only [U, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range] at hp1 ⊢
    obtain ⟨_, r, hr, h1, h2⟩ := hp1
    exact ⟨⟨by omega, hy⟩, r, hr, by omega, h2⟩
  have hcol0 : ∀ x ∈ Finset.range D, colCh D U x = 0 := by
    intro x hx; rw [Finset.mem_range] at hx
    rw [colCh_eq_two_steps]
    apply Finset.sum_eq_zero; intro y hy; rw [Finset.mem_range] at hy
    rw [if_neg]; intro ⟨hm1, hnp⟩; apply hnp
    simp only [U, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range] at hm1 ⊢
    obtain ⟨_, r, hr, h1, h2⟩ := hm1
    exact ⟨⟨hx, by omega⟩, r, hr, h1, by omega⟩
  have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 U hU_reg
  dsimp only at hle
  rw [Finset.sum_eq_zero hrow0, Finset.sum_eq_zero hcol0, add_zero, hU_hol] at hle
  omega

private lemma fits3_abs_le_K (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → ℤ) (hw : fits3 s b l w) (q0 : Fin s × Fin s) :
    (w q0).natAbs ≤ 2 * l / 3 := by
  let p := b + l
  let D := s * p + b
  let cells := Finset.range D ×ˢ Finset.range D
  have hsum0 : ∑ q : Fin s × Fin s, w q = 0 := fits3_sum_zero s b l hs hb hl w hw
  have hx0_pos : 1 ≤ q0.1.val * p + b := by omega
  have hy0_pos : 1 ≤ q0.2.val * p + b := by omega
  have hx0_lt : q0.1.val * p + b + l < D := by
    have h1 : (q0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.1.isLt
    have hp : p = b + l := rfl; have hD : D = s * p + b := rfl
    nlinarith only [h1, hb, hp, hD]
  have hy0_lt : q0.2.val * p + b + l < D := by
    have h1 : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
    have hp : p = b + l := rfl; have hD : D = s * p + b := rfl
    nlinarith only [h1, hb, hp, hD]
  let U1 : Finset (ℕ × ℕ) := cells.filter (fun c =>
    q0.1.val * p + b ≤ c.1 ∧ c.1 < q0.1.val * p + b + l ∧
    q0.2.val * p + b ≤ c.2 ∧ c.2 < q0.2.val * p + b + l)
  have hU1_mem : ∀ c : ℕ × ℕ, c ∈ U1 ↔
      q0.1.val * p + b ≤ c.1 ∧ c.1 < q0.1.val * p + b + l ∧
      q0.2.val * p + b ≤ c.2 ∧ c.2 < q0.2.val * p + b + l := by
    intro c; simp only [U1, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range]
    constructor; exact fun h => h.2; intro h; exact ⟨⟨by omega, by omega⟩, h⟩
  have hcoord_iff : ∀ (i j dx : ℕ), dx < l →
      (j * p + b ≤ i * p + b + dx ∧ i * p + b + dx < j * p + b + l ↔ i = j) := by
    intro i j dx hdx
    have hp : p = b + l := rfl
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : (i + 1) * p ≤ j * p := Nat.mul_le_mul_right p hlt
      constructor
      · rintro ⟨h2, _⟩; nlinarith only [h1, h2, hdx, hb, hp]
      · intro h; omega
    · constructor <;> omega
    · have h1 : (j + 1) * p ≤ i * p := Nat.mul_le_mul_right p hgt
      constructor
      · rintro ⟨_, h2⟩; nlinarith only [h1, h2, hdx, hb, hp]
      · intro h; omega
  have hU1_reg : U1 ⊆ cells ∧ ∀ q : Fin s × Fin s, ∀ dx < l, ∀ dy < l,
      (q.1.val * p + b + dx, q.2.val * p + b + dy) ∈ U1 ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U1 := by
    refine ⟨Finset.filter_subset _ _, fun q dx hdx dy hdy => ?_⟩
    rw [hU1_mem, hU1_mem]
    have hL : (q0.1.val * p + b ≤ q.1.val * p + b + dx ∧ q.1.val * p + b + dx < q0.1.val * p + b + l ∧
        q0.2.val * p + b ≤ q.2.val * p + b + dy ∧ q.2.val * p + b + dy < q0.2.val * p + b + l) ↔
        q.1.val = q0.1.val ∧ q.2.val = q0.2.val := by
      constructor
      · rintro ⟨c1, c2, c3, c4⟩
        exact ⟨(hcoord_iff q.1.val q0.1.val dx hdx).mp ⟨c1, c2⟩, (hcoord_iff q.2.val q0.2.val dy hdy).mp ⟨c3, c4⟩⟩
      · rintro ⟨e1, e2⟩
        obtain ⟨c1, c2⟩ := (hcoord_iff q.1.val q0.1.val dx hdx).mpr e1
        obtain ⟨c3, c4⟩ := (hcoord_iff q.2.val q0.2.val dy hdy).mpr e2
        exact ⟨c1, c2, c3, c4⟩
    have hR : (q0.1.val * p + b ≤ q.1.val * p + b ∧ q.1.val * p + b < q0.1.val * p + b + l ∧
        q0.2.val * p + b ≤ q.2.val * p + b ∧ q.2.val * p + b < q0.2.val * p + b + l) ↔
        q.1.val = q0.1.val ∧ q.2.val = q0.2.val := by
      constructor
      · rintro ⟨c1, c2, c3, c4⟩
        exact ⟨(hcoord_iff q.1.val q0.1.val 0 (by omega)).mp ⟨by omega, by omega⟩,
          (hcoord_iff q.2.val q0.2.val 0 (by omega)).mp ⟨by omega, by omega⟩⟩
      · rintro ⟨e1, e2⟩
        obtain ⟨c1, c2⟩ := (hcoord_iff q.1.val q0.1.val 0 (by omega)).mpr e1
        obtain ⟨c3, c4⟩ := (hcoord_iff q.2.val q0.2.val 0 (by omega)).mpr e2
        exact ⟨by omega, by omega, by omega, by omega⟩
    exact hL.trans hR.symm
  have hU1_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U1) = {q0} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hU1_mem]
    constructor
    · rintro ⟨c1, c2, c3, c4⟩
      have e1 := (hcoord_iff q.1.val q0.1.val 0 (by omega)).mp ⟨by omega, by omega⟩
      have e2 := (hcoord_iff q.2.val q0.2.val 0 (by omega)).mp ⟨by omega, by omega⟩
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
    · rintro rfl; omega
  have hU1_ch : (∑ y ∈ Finset.range D, rowCh D U1 y) + (∑ x ∈ Finset.range D, colCh D U1 x) ≤ 4 * (l : ℤ) := by
    have hh : ∑ y ∈ Finset.range D, rowCh D U1 y ≤ 2 * (l : ℤ) := by
      let Yset := Finset.Ico (q0.2.val * p + b) (q0.2.val * p + b + l)
      have hsub : ∑ y ∈ Finset.range D, rowCh D U1 y = ∑ y ∈ Yset, rowCh D U1 y := by
        symm; apply Finset.sum_subset
        · intro y hy; rw [Finset.mem_Ico] at hy; rw [Finset.mem_range]; omega
        · intro y _ hy; rw [Finset.mem_Ico] at hy
          rw [rowCh_eq_two_steps]; apply Finset.sum_eq_zero; intro x _
          rw [if_neg]; intro ⟨_, hmem⟩; rw [hU1_mem] at hmem; omega
      rw [hsub]
      have hle : ∀ y ∈ Yset, rowCh D U1 y ≤ 2 := by
        intro y _; rw [rowCh_eq_two_steps]
        have hxsub : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U1 ∧ (x + 1, y) ∈ U1 then (2 : ℤ) else 0) =
            ∑ x ∈ ({q0.1.val * p + b - 1} : Finset ℕ), (if (x, y) ∉ U1 ∧ (x + 1, y) ∈ U1 then (2 : ℤ) else 0) := by
          symm; apply Finset.sum_subset
          · intro x hx; rw [Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
          · intro x _ hx; rw [Finset.mem_singleton] at hx
            rw [if_neg]; intro ⟨hn, hp1⟩; rw [hU1_mem] at hn hp1; apply hn; omega
        rw [hxsub, Finset.sum_singleton]; split_ifs <;> omega
      have hsum_le : ∑ y ∈ Yset, rowCh D U1 y ≤ ∑ _y ∈ Yset, (2 : ℤ) := Finset.sum_le_sum hle
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard : Yset.card = l := by dsimp [Yset]; rw [Nat.card_Ico]; omega
      rw [hcard] at hsum_le; linarith
    have hv : ∑ x ∈ Finset.range D, colCh D U1 x ≤ 2 * (l : ℤ) := by
      let Xset := Finset.Ico (q0.1.val * p + b) (q0.1.val * p + b + l)
      have hsub : ∑ x ∈ Finset.range D, colCh D U1 x = ∑ x ∈ Xset, colCh D U1 x := by
        symm; apply Finset.sum_subset
        · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
        · intro x _ hx; rw [Finset.mem_Ico] at hx
          rw [colCh_eq_two_steps]; apply Finset.sum_eq_zero; intro y _
          rw [if_neg]; intro ⟨hmem, _⟩; rw [hU1_mem] at hmem; omega
      rw [hsub]
      have hle : ∀ x ∈ Xset, colCh D U1 x ≤ 2 := by
        intro x _; rw [colCh_eq_two_steps]
        have hysub : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U1 ∧ (x, y + 1) ∉ U1 then (2 : ℤ) else 0) =
            ∑ y ∈ ({q0.2.val * p + b + l - 1} : Finset ℕ), (if (x, y) ∈ U1 ∧ (x, y + 1) ∉ U1 then (2 : ℤ) else 0) := by
          symm; apply Finset.sum_subset
          · intro y hy; rw [Finset.mem_singleton] at hy; rw [Finset.mem_range]; omega
          · intro y _ hy; rw [Finset.mem_singleton] at hy
            rw [if_neg]; intro ⟨hm1, hnp⟩; rw [hU1_mem] at hm1 hnp; apply hnp; omega
        rw [hysub, Finset.sum_singleton]; split_ifs <;> omega
      have hsum_le : ∑ x ∈ Xset, colCh D U1 x ≤ ∑ _x ∈ Xset, (2 : ℤ) := Finset.sum_le_sum hle
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard : Xset.card = l := by dsimp [Xset]; rw [Nat.card_Ico]; omega
      rw [hcard] at hsum_le; linarith
    linarith
  have hw_le : 6 * w q0 ≤ 4 * (l : ℤ) := by
    have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 U1 hU1_reg
    dsimp only at hle; rw [hU1_hol, Finset.sum_singleton] at hle; linarith
  let U2 : Finset (ℕ × ℕ) := cells \ U1
  have hcell_pt : ∀ (q : Fin s × Fin s) (dx dy : ℕ), dx < l → dy < l →
      (q.1.val * p + b + dx, q.2.val * p + b + dy) ∈ cells := by
    intro q dx dy hdx hdy
    simp only [cells, Finset.mem_product, Finset.mem_range]
    have hq1 : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
    have hq2 : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
    have hp : p = b + l := rfl; have hD : D = s * p + b := rfl
    exact ⟨by nlinarith only [hq1, hdx, hp, hD], by nlinarith only [hq2, hdy, hp, hD]⟩
  have hU2_reg : U2 ⊆ cells ∧ ∀ q : Fin s × Fin s, ∀ dx < l, ∀ dy < l,
      (q.1.val * p + b + dx, q.2.val * p + b + dy) ∈ U2 ↔ (q.1.val * p + b, q.2.val * p + b) ∈ U2 := by
    refine ⟨Finset.sdiff_subset, fun q dx hdx dy hdy => ?_⟩
    have hc1 := hcell_pt q dx dy hdx hdy
    have hc0 : (q.1.val * p + b, q.2.val * p + b) ∈ cells := by simpa using hcell_pt q 0 0 (by omega) (by omega)
    simp only [U2, Finset.mem_sdiff, hc1, hc0, true_and]
    exact not_congr (hU1_reg.2 q dx hdx dy hdy)
  have hU2_hol : Finset.univ.filter (fun q : Fin s × Fin s => (q.1.val * p + b, q.2.val * p + b) ∈ U2) =
      Finset.univ.erase q0 := by
    ext q
    have hc0 : (q.1.val * p + b, q.2.val * p + b) ∈ cells := by simpa using hcell_pt q 0 0 (by omega) (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U2, Finset.mem_sdiff, hc0, Finset.mem_erase]
    have hiff : (q.1.val * p + b, q.2.val * p + b) ∈ U1 ↔ q = q0 := by
      have := Finset.ext_iff.mp hU1_hol q; simpa using this
    rw [hiff]; simp
  have hU2_ch : (∑ y ∈ Finset.range D, rowCh D U2 y) + (∑ x ∈ Finset.range D, colCh D U2 x) ≤ 4 * (l : ℤ) := by
    have hU2_mem : ∀ x < D, ∀ y < D, (x, y) ∈ U2 ↔ (x, y) ∉ U1 := by
      intro x hx y hy
      have hc : (x, y) ∈ cells := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩
      simp [U2, hc]
    have hh : ∑ y ∈ Finset.range D, rowCh D U2 y ≤ 2 * (l : ℤ) := by
      let Yset := Finset.Ico (q0.2.val * p + b) (q0.2.val * p + b + l)
      have hsub : ∑ y ∈ Finset.range D, rowCh D U2 y = ∑ y ∈ Yset, rowCh D U2 y := by
        symm; apply Finset.sum_subset
        · intro y hy; rw [Finset.mem_Ico] at hy; rw [Finset.mem_range]; omega
        · intro y hyD hy; rw [Finset.mem_range] at hyD; rw [Finset.mem_Ico] at hy
          rw [rowCh_eq_two_steps]; apply Finset.sum_eq_zero; intro x hxD; rw [Finset.mem_range] at hxD
          rw [if_neg]; intro ⟨hn, _⟩
          rw [hU2_mem x (by omega) y hyD, not_not, hU1_mem] at hn; omega
      rw [hsub]
      have hle : ∀ y ∈ Yset, rowCh D U2 y ≤ 2 := by
        intro y hy; rw [Finset.mem_Ico] at hy
        rw [rowCh_eq_two_steps]
        have hxsub : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U2 ∧ (x + 1, y) ∈ U2 then (2 : ℤ) else 0) =
            ∑ x ∈ ({q0.1.val * p + b + l - 1} : Finset ℕ), (if (x, y) ∉ U2 ∧ (x + 1, y) ∈ U2 then (2 : ℤ) else 0) := by
          symm; apply Finset.sum_subset
          · intro x hx; rw [Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
          · intro x hxD hx; rw [Finset.mem_range] at hxD; rw [Finset.mem_singleton] at hx
            rw [if_neg]; intro ⟨hn, hp1⟩
            rw [hU2_mem x (by omega) y (by omega), not_not, hU1_mem] at hn
            rw [hU2_mem (x + 1) (by omega) y (by omega), hU1_mem] at hp1
            apply hp1; omega
        rw [hxsub, Finset.sum_singleton]; split_ifs <;> omega
      have hsum_le : ∑ y ∈ Yset, rowCh D U2 y ≤ ∑ _y ∈ Yset, (2 : ℤ) := Finset.sum_le_sum hle
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard : Yset.card = l := by dsimp [Yset]; rw [Nat.card_Ico]; omega
      rw [hcard] at hsum_le; linarith
    have hv : ∑ x ∈ Finset.range D, colCh D U2 x ≤ 2 * (l : ℤ) := by
      let Xset := Finset.Ico (q0.1.val * p + b) (q0.1.val * p + b + l)
      have hsub : ∑ x ∈ Finset.range D, colCh D U2 x = ∑ x ∈ Xset, colCh D U2 x := by
        symm; apply Finset.sum_subset
        · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
        · intro x hxD hx; rw [Finset.mem_range] at hxD; rw [Finset.mem_Ico] at hx
          rw [colCh_eq_two_steps]; apply Finset.sum_eq_zero; intro y hyD; rw [Finset.mem_range] at hyD
          rw [if_neg]; intro ⟨_, hnp⟩
          rw [hU2_mem x hxD (y + 1) (by omega), not_not, hU1_mem] at hnp; omega
      rw [hsub]
      have hle : ∀ x ∈ Xset, colCh D U2 x ≤ 2 := by
        intro x hx; rw [Finset.mem_Ico] at hx
        rw [colCh_eq_two_steps]
        have hysub : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U2 ∧ (x, y + 1) ∉ U2 then (2 : ℤ) else 0) =
            ∑ y ∈ ({q0.2.val * p + b - 1} : Finset ℕ), (if (x, y) ∈ U2 ∧ (x, y + 1) ∉ U2 then (2 : ℤ) else 0) := by
          symm; apply Finset.sum_subset
          · intro y hy; rw [Finset.mem_singleton] at hy; rw [Finset.mem_range]; omega
          · intro y hyD hy; rw [Finset.mem_range] at hyD; rw [Finset.mem_singleton] at hy
            rw [if_neg]; intro ⟨hm1, hnp⟩
            rw [hU2_mem x (by omega) y (by omega), hU1_mem] at hm1
            rw [hU2_mem x (by omega) (y + 1) (by omega), not_not, hU1_mem] at hnp
            apply hm1; omega
        rw [hysub, Finset.sum_singleton]; split_ifs <;> omega
      have hsum_le : ∑ x ∈ Xset, colCh D U2 x ≤ ∑ _x ∈ Xset, (2 : ℤ) := Finset.sum_le_sum hle
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hcard : Xset.card = l := by dsimp [Xset]; rw [Nat.card_Ico]; omega
      rw [hcard] at hsum_le; linarith
    linarith
  have hw_ge : -4 * (l : ℤ) ≤ 6 * w q0 := by
    have hle := ((fits3_iff_charge s b l hs hb hl w).mp hw).2 U2 hU2_reg
    dsimp only at hle; rw [hU2_hol] at hle
    have her := Finset.add_sum_erase Finset.univ w (Finset.mem_univ q0)
    rw [hsum0] at her; linarith
  omega

private lemma pref_mono {m : ℕ} (f : Fin m → ℕ) :
    ∀ k1 k2, k1 ≤ k2 → (∑ i : Fin m, if i.val < k1 then f i else 0) ≤ ∑ i : Fin m, if i.val < k2 then f i else 0 := by
  intro k1 k2 h12
  apply Finset.sum_le_sum; intro i _; split_ifs <;> omega

private lemma pref_step {m : ℕ} (f : Fin m → ℕ) (i0 : Fin m) :
    (∑ i : Fin m, if i.val < i0.val + 1 then f i else 0) =
    (∑ i : Fin m, if i.val < i0.val then f i else 0) + f i0 := by
  have h1 : (∑ i : Fin m, if i.val < i0.val + 1 then f i else 0) =
      ∑ i : Fin m, ((if i.val < i0.val then f i else 0) + (if i = i0 then f i else 0)) := by
    apply Finset.sum_congr rfl; intro i _
    by_cases he : i = i0
    · subst he; simp
    · have hne : i.val ≠ i0.val := fun h => he (Fin.ext h)
      split_ifs <;> omega
  rw [h1, Finset.sum_add_distrib]
  simp

private lemma pref_full {m : ℕ} (f : Fin m → ℕ) :
    (∑ i : Fin m, if i.val < m then f i else 0) = ∑ i : Fin m, f i := by
  apply Finset.sum_congr rfl; intro i _; rw [if_pos i.isLt]

private lemma meet_card_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : Fin m → ℤ) (v : Fin n → ℤ) :
    let X := fun (k : ℕ) => ∑ i : Fin m, if i.val < k then (u i).natAbs else 0
    let Y := fun (k : ℕ) => ∑ j : Fin n, if j.val < k then (v j).natAbs else 0
    let meet := fun (i : Fin m) (j : Fin n) => max (X i.val) (Y j.val) < min (X (i.val + 1)) (Y (j.val + 1))
    (Finset.univ.filter (fun e : Fin m × Fin n => meet e.1 e.2)).card < m + n := by
  intro X Y meet
  let M : Finset (Fin m × Fin n) := Finset.univ.filter (fun e => meet e.1 e.2)
  let A : Finset (Fin m × Fin n) := M.filter (fun e => X (e.1.val + 1) ≤ Y (e.2.val + 1))
  let B : Finset (Fin m × Fin n) := M.filter (fun e => Y (e.2.val + 1) < X (e.1.val + 1))
  have hM_split : M.card = A.card + B.card := by
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : A ∪ B = M := by
      ext e; simp only [A, B, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h); exact h.1; exact h.1
      · intro h; by_cases hc : X (e.1.val + 1) ≤ Y (e.2.val + 1)
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hA_inj : Set.InjOn Prod.fst (A : Set (Fin m × Fin n)) := by
    intro e1 h1 e2 h2 heq
    simp only [Finset.mem_coe, A, M, Finset.mem_filter, Finset.mem_univ, true_and, meet] at h1 h2
    have h1x := h1.1; have h1le := h1.2
    have h2x := h2.1; have h2le := h2.2
    have he2 : e1.2 = e2.2 := by
      rcases lt_trichotomy e1.2.val e2.2.val with hlt | he | hgt
      · have hym : Y (e1.2.val + 1) ≤ Y e2.2.val := pref_mono _ _ _ hlt
        rw [heq] at h1le; omega
      · exact Fin.ext he
      · have hym : Y (e2.2.val + 1) ≤ Y e1.2.val := pref_mono _ _ _ hgt
        rw [← heq] at h2le; omega
    exact Prod.ext heq he2
  have hB_inj : Set.InjOn Prod.snd (B : Set (Fin m × Fin n)) := by
    intro e1 h1 e2 h2 heq
    simp only [Finset.mem_coe, B, M, Finset.mem_filter, Finset.mem_univ, true_and, meet] at h1 h2
    have h1x := h1.1; have h1lt := h1.2
    have h2x := h2.1; have h2lt := h2.2
    have he1 : e1.1 = e2.1 := by
      rcases lt_trichotomy e1.1.val e2.1.val with hlt | he | hgt
      · have hxm : X (e1.1.val + 1) ≤ X e2.1.val := pref_mono _ _ _ hlt
        rw [heq] at h1lt; omega
      · exact Fin.ext he
      · have hxm : X (e2.1.val + 1) ≤ X e1.1.val := pref_mono _ _ _ hgt
        rw [← heq] at h2lt; omega
    exact Prod.ext he1 heq
  have hA_le_m : A.card ≤ m := by
    calc A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hA_inj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hB_le_n : B.card ≤ n := by
    calc B.card = (B.image Prod.snd).card := (Finset.card_image_of_injOn hB_inj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  by_cases hXY : X m ≤ Y n
  · have hB_lt : B.card ≤ n - 1 := by
      let lastN : Fin n := ⟨n - 1, by omega⟩
      have hsub : B.image Prod.snd ⊆ Finset.univ.erase lastN := by
        intro j hj
        obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hlast
        have hlt := (Finset.mem_filter.mp heB).2
        have h1 : e.2.val + 1 = n := by rw [hlast]; dsimp [lastN]; omega
        have h2 : X (e.1.val + 1) ≤ X m := pref_mono _ _ _ e.1.isLt
        rw [h1] at hlt; omega
      have hcard : (Finset.univ.erase lastN).card = n - 1 := by simp [Finset.card_erase_of_mem]
      calc B.card = (B.image Prod.snd).card := (Finset.card_image_of_injOn hB_inj).symm
        _ ≤ (Finset.univ.erase lastN).card := Finset.card_le_card hsub
        _ = n - 1 := hcard
    change M.card < m + n; omega
  · have hA_lt : A.card ≤ m - 1 := by
      let lastM : Fin m := ⟨m - 1, by omega⟩
      have hsub : A.image Prod.fst ⊆ Finset.univ.erase lastM := by
        intro i hi
        obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hlast
        have hle := (Finset.mem_filter.mp heA).2
        have h1 : e.1.val + 1 = m := by rw [hlast]; dsimp [lastM]; omega
        have h2 : Y (e.2.val + 1) ≤ Y n := pref_mono _ _ _ e.2.isLt
        rw [h1] at hle; omega
      have hcard : (Finset.univ.erase lastM).card = m - 1 := by simp [Finset.card_erase_of_mem]
      calc A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hA_inj).symm
        _ ≤ (Finset.univ.erase lastM).card := Finset.card_le_card hsub
        _ = m - 1 := hcard
    change M.card < m + n; omega

private lemma overlap_row_sum {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hXY : (∑ i : Fin m, (u i).natAbs) = ∑ j : Fin n, (v j).natAbs) (i0 : Fin m) :
    let X := fun (k : ℕ) => ∑ i : Fin m, if i.val < k then (u i).natAbs else 0
    let Y := fun (k : ℕ) => ∑ j : Fin n, if j.val < k then (v j).natAbs else 0
    ∑ j : Fin n, (min (X (i0.val + 1)) (Y (j.val + 1)) - max (X i0.val) (Y j.val)) = (u i0).natAbs := by
  intro X Y
  have hY0 : Y 0 = 0 := by dsimp [Y]; simp
  have hYm : ∀ k1 k2, k1 ≤ k2 → Y k1 ≤ Y k2 := fun k1 k2 h => pref_mono _ k1 k2 h
  have haux : ∀ r ≤ n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r),
      (min (X (i0.val + 1)) (Y (j.val + 1)) - max (X i0.val) (Y j.val))) =
      min (X (i0.val + 1)) (Y r) - min (X i0.val) (Y r) := by
    intro r
    induction r with
    | zero => intro _; simp [hY0]
    | succ k ih =>
      intro hkn
      let jk : Fin n := ⟨k, by omega⟩
      have hset : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
          insert jk (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jk]; omega
      rw [hset, Finset.sum_insert (by simp [jk]), ih (by omega)]
      have hstep : Y k ≤ Y (k + 1) := hYm k (k + 1) (by omega)
      have hXst : X i0.val ≤ X (i0.val + 1) := pref_mono _ _ _ (by omega)
      dsimp [jk]; omega
  have hall : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by ext j; simp [j.isLt]
  have hres := haux n (le_refl n)
  rw [hall] at hres
  have hYn : Y n = X m := by dsimp [X, Y]; rw [pref_full, pref_full, hXY]
  have hXle : X (i0.val + 1) ≤ X m := pref_mono _ _ _ i0.isLt
  have hXle0 : X i0.val ≤ X (i0.val + 1) := pref_mono _ _ _ (by omega)
  have hXst : X (i0.val + 1) = X i0.val + (u i0).natAbs := pref_step _ i0
  rw [hres, hYn]; omega

private lemma monotone_uncross {m n : ℕ} {s : ℕ}
    (a : Fin m → Fin s × Fin s) (c : Fin n → Fin s × Fin s)
    (ha1 : StrictMono (fun i => (a i).1)) (ha2 : StrictMono (fun i => (a i).2))
    (hc1 : StrictMono (fun j => (c j).1)) (hc2 : StrictMono (fun j => (c j).2))
    (u : Fin m → ℤ) (v : Fin n → ℤ)
    (f0 : Fin m × Fin n → ℕ)
    (hrow : ∀ i : Fin m, ∑ j : Fin n, f0 (i, j) = (u i).natAbs)
    (hcol : ∀ j : Fin n, ∑ i : Fin m, f0 (i, j) = (v j).natAbs)
    (hcomp : ∀ i j, 0 < f0 (i, j) →
      (u i < 0 ∧ 0 < v j ∧ (a i).1 < (c j).1 ∧ (c j).2 < (a i).2) ∨
      (v j < 0 ∧ 0 < u i ∧ (c j).1 < (a i).1 ∧ (a i).2 < (c j).2)) :
    let X := fun (k : ℕ) => ∑ i : Fin m, if i.val < k then (u i).natAbs else 0
    let Y := fun (k : ℕ) => ∑ j : Fin n, if j.val < k then (v j).natAbs else 0
    ∀ i j, max (X i.val) (Y j.val) < min (X (i.val + 1)) (Y (j.val + 1)) →
      (u i < 0 ∧ 0 < v j ∧ (a i).1 < (c j).1 ∧ (c j).2 < (a i).2) ∨
      (v j < 0 ∧ 0 < u i ∧ (c j).1 < (a i).1 ∧ (a i).2 < (c j).2) := by
  intro X Y
  let M := X m
  let Valid : (Fin m × Fin n → Fin (M + 1)) → Prop := fun f =>
    (∀ i : Fin m, ∑ j : Fin n, (f (i, j)).val = (u i).natAbs) ∧
    (∀ j : Fin n, ∑ i : Fin m, (f (i, j)).val = (v j).natAbs) ∧
    (∀ i j, 0 < (f (i, j)).val →
      (u i < 0 ∧ 0 < v j ∧ (a i).1 < (c j).1 ∧ (c j).2 < (a i).2) ∨
      (v j < 0 ∧ 0 < u i ∧ (c j).1 < (a i).1 ∧ (a i).2 < (c j).2))
  have hf0_le : ∀ e : Fin m × Fin n, f0 e ≤ M := by
    intro ⟨i, j⟩
    have h1 : f0 (i, j) ≤ ∑ j' : Fin n, f0 (i, j') :=
      Finset.single_le_sum (f := fun j' => f0 (i, j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (u i).natAbs ≤ ∑ i' : Fin m, (u i').natAbs :=
      Finset.single_le_sum (f := fun i' => (u i').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hM : M = ∑ i' : Fin m, (u i').natAbs := pref_full _
    rw [hrow i] at h1; omega
  let f0Fin : Fin m × Fin n → Fin (M + 1) := fun e => ⟨f0 e, Nat.lt_succ_of_le (hf0_le e)⟩
  let Svalid : Finset (Fin m × Fin n → Fin (M + 1)) := Finset.univ.filter Valid
  have hS_ne : Svalid.Nonempty := ⟨f0Fin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow, hcol, hcomp⟩⟩
  let phi : (Fin m × Fin n → Fin (M + 1)) → ℕ := fun f =>
    ∑ i : Fin m, ∑ j : Fin n, (f (i, j)).val * i.val * j.val
  obtain ⟨f, hfS, hf_max⟩ := Finset.exists_max_image Svalid phi hS_ne
  obtain ⟨hf_row, hf_col, hf_comp⟩ := (Finset.mem_filter.mp hfS).2
  have hno_cross : ∀ i1 i2 : Fin m, ∀ j1 j2 : Fin n, i1 < i2 → j2 < j1 →
      (f (i1, j1)).val = 0 ∨ (f (i2, j2)).val = 0 := by
    intro i1 i2 j1 j2 hi hj
    by_contra hboth
    push Not at hboth
    have h1pos : 0 < (f (i1, j1)).val := Nat.pos_of_ne_zero hboth.1
    have h2pos : 0 < (f (i2, j2)).val := Nat.pos_of_ne_zero hboth.2
    have hc11 := hf_comp i1 j1 h1pos
    have hc22 := hf_comp i2 j2 h2pos
    have ha1_lt : (a i1).1 < (a i2).1 := ha1 hi
    have ha2_lt : (a i1).2 < (a i2).2 := ha2 hi
    have hc1_lt : (c j2).1 < (c j1).1 := hc1 hj
    have hc2_lt : (c j2).2 < (c j1).2 := hc2 hj
    have hswap_ok :
        ((u i1 < 0 ∧ 0 < v j2 ∧ (a i1).1 < (c j2).1 ∧ (c j2).2 < (a i1).2) ∨
         (v j2 < 0 ∧ 0 < u i1 ∧ (c j2).1 < (a i1).1 ∧ (a i1).2 < (c j2).2)) ∧
        ((u i2 < 0 ∧ 0 < v j1 ∧ (a i2).1 < (c j1).1 ∧ (c j1).2 < (a i2).2) ∨
         (v j1 < 0 ∧ 0 < u i2 ∧ (c j1).1 < (a i2).1 ∧ (a i2).2 < (c j1).2)) := by
      rcases hc11 with ⟨hu1, hv1, hax1, hay1⟩ | ⟨hv1, hu1, hcx1, hcy1⟩ <;>
        rcases hc22 with ⟨hu2, hv2, hax2, hay2⟩ | ⟨hv2, hu2, hcx2, hcy2⟩
      · exact ⟨Or.inl ⟨hu1, hv2, lt_trans ha1_lt hax2, lt_trans hc2_lt hay1⟩,
          Or.inl ⟨hu2, hv1, lt_trans hax2 hc1_lt, lt_trans hay1 ha2_lt⟩⟩
      · exfalso; exact lt_asymm (lt_trans hc2_lt hay1) (lt_trans ha2_lt hcy2)
      · exfalso; exact lt_asymm (lt_trans hc1_lt hcx1) (lt_trans ha1_lt hax2)
      · exact ⟨Or.inr ⟨hv2, hu1, lt_trans hc1_lt hcx1, lt_trans ha2_lt hcy2⟩,
          Or.inr ⟨hv1, hu2, lt_trans hcx1 ha1_lt, lt_trans hcy2 hc2_lt⟩⟩
    have hi_ne : i1 ≠ i2 := ne_of_lt hi
    have hj_ne : j1 ≠ j2 := ne_of_gt hj
    let gVal : Fin m × Fin n → ℕ := fun e =>
      if e = (i1, j1) ∨ e = (i2, j2) then (f e).val - 1
      else if e = (i1, j2) ∨ e = (i2, j1) then (f e).val + 1
      else (f e).val
    have hg_row : ∀ i : Fin m, ∑ j : Fin n, gVal (i, j) = (u i).natAbs := by
      intro i
      rw [← hf_row i]
      by_cases hi1 : i = i1
      · rw [hi1]
        have hpt : ∀ j : Fin n, (gVal (i1, j) : ℤ) = (f (i1, j)).val +
            (if j = j2 then (1 : ℤ) else 0) - (if j = j1 then 1 else 0) := by
          intro j; dsimp [gVal]
          by_cases h1 : j = j1
          · rw [h1]; simp [hj_ne]; omega
          · by_cases h2 : j = j2
            · rw [h2]; simp [hi_ne, hj_ne.symm]
            · simp [h1, h2]
        have hz : (∑ j : Fin n, (gVal (i1, j) : ℤ)) = ∑ j : Fin n, ((f (i1, j)).val : ℤ) := by
          rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp
        exact Int.ofNat.inj (by simpa using hz)
      · by_cases hi2 : i = i2
        · rw [hi2]
          have hpt : ∀ j : Fin n, (gVal (i2, j) : ℤ) = (f (i2, j)).val +
              (if j = j1 then (1 : ℤ) else 0) - (if j = j2 then 1 else 0) := by
            intro j; dsimp [gVal]
            by_cases h2 : j = j2
            · rw [h2]; simp [hi_ne.symm, hj_ne.symm]; omega
            · by_cases h1 : j = j1
              · rw [h1]; simp [hi_ne.symm, hj_ne]
              · simp [hi_ne.symm, h1, h2]
          have hz : (∑ j : Fin n, (gVal (i2, j) : ℤ)) = ∑ j : Fin n, ((f (i2, j)).val : ℤ) := by
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_add_distrib]
            simp
          exact Int.ofNat.inj (by simpa using hz)
        · apply Finset.sum_congr rfl; intro j _; dsimp [gVal]; simp [hi1, hi2]
    have hg_col : ∀ j : Fin n, ∑ i : Fin m, gVal (i, j) = (v j).natAbs := by
      intro j
      rw [← hf_col j]
      by_cases hj1 : j = j1
      · rw [hj1]
        have hpt : ∀ i : Fin m, (gVal (i, j1) : ℤ) = (f (i, j1)).val +
            (if i = i2 then (1 : ℤ) else 0) - (if i = i1 then 1 else 0) := by
          intro i; dsimp [gVal]
          by_cases h1 : i = i1
          · rw [h1]; simp [hi_ne, hj_ne]; omega
          · by_cases h2 : i = i2
            · rw [h2]; simp [hi_ne.symm, hj_ne]
            · simp [h1, h2]
        have hz : (∑ i : Fin m, (gVal (i, j1) : ℤ)) = ∑ i : Fin m, ((f (i, j1)).val : ℤ) := by
          rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp
        exact Int.ofNat.inj (by simpa using hz)
      · by_cases hj2 : j = j2
        · rw [hj2]
          have hpt : ∀ i : Fin m, (gVal (i, j2) : ℤ) = (f (i, j2)).val +
              (if i = i1 then (1 : ℤ) else 0) - (if i = i2 then 1 else 0) := by
            intro i; dsimp [gVal]
            by_cases h2 : i = i2
            · rw [h2]; simp [hi_ne.symm, hj_ne.symm]; omega
            · by_cases h1 : i = i1
              · rw [h1]; simp [hi_ne, hj_ne.symm]
              · simp [h1, h2]
          have hz : (∑ i : Fin m, (gVal (i, j2) : ℤ)) = ∑ i : Fin m, ((f (i, j2)).val : ℤ) := by
            rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_add_distrib]
            simp
          exact Int.ofNat.inj (by simpa using hz)
        · apply Finset.sum_congr rfl; intro i _; dsimp [gVal]; simp [hj1, hj2]
    have hg_le : ∀ e : Fin m × Fin n, gVal e ≤ M := by
      intro ⟨i, j⟩
      have h1 : gVal (i, j) ≤ ∑ j' : Fin n, gVal (i, j') :=
        Finset.single_le_sum (f := fun j' => gVal (i, j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : (u i).natAbs ≤ ∑ i' : Fin m, (u i').natAbs :=
        Finset.single_le_sum (f := fun i' => (u i').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hM : M = ∑ i' : Fin m, (u i').natAbs := pref_full _
      rw [hg_row i] at h1; omega
    let gFin : Fin m × Fin n → Fin (M + 1) := fun e => ⟨gVal e, Nat.lt_succ_of_le (hg_le e)⟩
    have hgS : gFin ∈ Svalid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_row, hg_col, fun i j hpos => ?_⟩
      dsimp [gFin, gVal] at hpos
      by_cases e1 : (i, j) = (i1, j1) ∨ (i, j) = (i2, j2)
      · rw [if_pos e1] at hpos; exact hf_comp i j (by omega)
      · rw [if_neg e1] at hpos
        by_cases e2 : (i, j) = (i1, j2) ∨ (i, j) = (i2, j1)
        · rcases e2 with h | h
          · cases h; exact hswap_ok.1
          · cases h; exact hswap_ok.2
        · rw [if_neg e2] at hpos; exact hf_comp i j hpos
    have hphi_lt : phi f < phi gFin := by
      have hdiff : (phi gFin : ℤ) - (phi f : ℤ) =
          ((i2.val : ℤ) - (i1.val : ℤ)) * ((j1.val : ℤ) - (j2.val : ℤ)) := by
        have h1 : (phi gFin : ℤ) - (phi f : ℤ) =
            ∑ i : Fin m, ∑ j : Fin n, (((gVal (i, j) : ℤ) - ((f (i, j)).val : ℤ)) * (i.val : ℤ) * (j.val : ℤ)) := by
          dsimp [phi, gFin]
          push_cast
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [h1]
        have hpt : ∀ (i : Fin m) (j : Fin n),
            (((gVal (i, j) : ℤ) - ((f (i, j)).val : ℤ)) * (i.val : ℤ) * (j.val : ℤ)) =
            (if i = i1 ∧ j = j2 then ((i1.val : ℤ) * (j2.val : ℤ)) else 0) +
            (if i = i2 ∧ j = j1 then ((i2.val : ℤ) * (j1.val : ℤ)) else 0) -
            (if i = i1 ∧ j = j1 then ((i1.val : ℤ) * (j1.val : ℤ)) else 0) -
            (if i = i2 ∧ j = j2 then ((i2.val : ℤ) * (j2.val : ℤ)) else 0) := by
          intro i j; dsimp [gVal]
          by_cases c1 : i = i1 ∧ j = j1
          · rw [c1.1, c1.2]; simp [hi_ne, hj_ne]
            have hs1 : (((f (i1, j1)).val - 1 : ℕ) : ℤ) - ((f (i1, j1)).val : ℤ) = -1 := by omega
            rw [hs1]; ring
          · by_cases c2 : i = i2 ∧ j = j2
            · rw [c2.1, c2.2]; simp [hi_ne.symm, hj_ne.symm]
              have hs2 : (((f (i2, j2)).val - 1 : ℕ) : ℤ) - ((f (i2, j2)).val : ℤ) = -1 := by omega
              rw [hs2]; ring
            · by_cases c3 : i = i1 ∧ j = j2
              · rcases c3 with ⟨rfl, rfl⟩; simp [hi_ne, hj_ne.symm]
              · by_cases c4 : i = i2 ∧ j = j1
                · rcases c4 with ⟨rfl, rfl⟩; simp [hi_ne.symm, hj_ne]
                · have hne1 : ¬ ((i, j) = (i1, j1) ∨ (i, j) = (i2, j2)) := by simp [Prod.ext_iff, c1, c2]
                  have hne2 : ¬ ((i, j) = (i1, j2) ∨ (i, j) = (i2, j1)) := by simp [Prod.ext_iff, c3, c4]
                  simp [hne1, hne2, c1, c2, c3, c4]
        have hsum_eval : ∀ (i0 : Fin m) (j0 : Fin n) (val : ℤ),
            (∑ i : Fin m, ∑ j : Fin n, if i = i0 ∧ j = j0 then val else 0) = val := by
          intro i0 j0 val
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hne; apply Finset.sum_eq_zero; intro j _; rw [if_neg (fun h => hne h.1)]
          · intro hm; exact (hm (Finset.mem_univ i0)).elim
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_eval]
        ring
      have hpos_i : (0 : ℤ) < (i2.val : ℤ) - (i1.val : ℤ) := by
        have : i1.val < i2.val := hi; omega
      have hpos_j : (0 : ℤ) < (j1.val : ℤ) - (j2.val : ℤ) := by
        have : j2.val < j1.val := hj; omega
      have hprod : (0 : ℤ) < ((i2.val : ℤ) - (i1.val : ℤ)) * ((j1.val : ℤ) - (j2.val : ℤ)) :=
        mul_pos hpos_i hpos_j
      omega
    exact not_lt_of_ge (hf_max gFin hgS) hphi_lt
  intro i0 j0 hmeet
  apply hf_comp i0 j0
  by_contra hf0_z
  have hf_z : (f (i0, j0)).val = 0 := by omega
  have hdisj_rect : (∀ i : Fin m, ∀ j : Fin n, i.val ≤ i0.val → j0.val < j.val → (f (i, j)).val = 0) ∨
      (∀ i : Fin m, ∀ j : Fin n, i0.val < i.val → j.val ≤ j0.val → (f (i, j)).val = 0) := by
    by_contra hboth; push Not at hboth
    obtain ⟨⟨i1, j1, hi1, hj1, hnz1⟩, ⟨i2, j2, hi2, hj2, hnz2⟩⟩ := hboth
    have hcr := hno_cross i1 i2 j1 j2 (by change i1.val < i2.val; omega) (by change j2.val < j1.val; omega)
    rcases hcr with h | h <;> exact (by omega)
  rcases hdisj_rect with hR1 | hR2
  · by_cases hex : ∃ i1 : Fin m, i1.val < i0.val ∧ 0 < (f (i1, j0)).val
    · obtain ⟨i1, hi1, hpos1⟩ := hex
      have hrow0 : ∑ j : Fin n, (f (i0, j)).val = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rcases lt_trichotomy j.val j0.val with hlt | heq | hgt
        · rcases hno_cross i1 i0 j0 j (by change i1.val < i0.val; omega) (by change j.val < j0.val; omega) with h | h
          · omega
          · exact h
        · have : j = j0 := Fin.ext heq; rw [this, hf_z]
        · exact hR1 i0 j (le_refl _) hgt
      rw [hf_row i0] at hrow0
      have hst := pref_step (fun i => (u i).natAbs) i0
      dsimp [X] at hmeet; omega
    · push Not at hex
      have hle : X (i0.val + 1) ≤ Y j0.val := by
        have h1 : X (i0.val + 1) = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val + 1),
            ∑ j : Fin n, (f (i, j)).val := by
          dsimp [X]; rw [← Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; exact (hf_row i).symm
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val + 1), ∑ j : Fin n, (f (i, j)).val =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val + 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val), (f (i, j)).val := by
          apply Finset.sum_congr rfl; intro i hi
          have hilt := (Finset.mem_filter.mp hi).2
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases heq : j.val = j0.val
          · have hjj : j = j0 := Fin.ext heq; rw [hjj]
            by_cases hiq : i.val = i0.val
            · have hii : i = i0 := Fin.ext hiq; rw [hii, hf_z]
            · have := hex i (by omega); omega
          · exact hR1 i j (by omega) (by omega)
        have h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val), (f (i, j)).val) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val), ∑ i : Fin m, (f (i, j)).val := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro j _
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h4 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val), ∑ i : Fin m, (f (i, j)).val = Y j0.val := by
          dsimp [Y]; rw [← Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; exact hf_col j
        omega
      omega
  · by_cases hex : ∃ j1 : Fin n, j1.val < j0.val ∧ 0 < (f (i0, j1)).val
    · obtain ⟨j1, hj1, hpos1⟩ := hex
      have hcol0 : ∑ i : Fin m, (f (i, j0)).val = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rcases lt_trichotomy i.val i0.val with hlt | heq | hgt
        · rcases hno_cross i i0 j0 j1 (by change i.val < i0.val; omega) (by change j1.val < j0.val; omega) with h | h
          · exact h
          · omega
        · have : i = i0 := Fin.ext heq; rw [this, hf_z]
        · exact hR2 i j0 hgt (le_refl _)
      rw [hf_col j0] at hcol0
      have hst := pref_step (fun j => (v j).natAbs) j0
      dsimp [Y] at hmeet; omega
    · push Not at hex
      have hle : Y (j0.val + 1) ≤ X i0.val := by
        have h1 : Y (j0.val + 1) = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val + 1),
            ∑ i : Fin m, (f (i, j)).val := by
          dsimp [Y]; rw [← Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; exact (hf_col j).symm
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val + 1), ∑ i : Fin m, (f (i, j)).val =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val + 1),
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val), (f (i, j)).val := by
          apply Finset.sum_congr rfl; intro j hj
          have hjlt := (Finset.mem_filter.mp hj).2
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases heq : i.val = i0.val
          · have hii : i = i0 := Fin.ext heq; rw [hii]
            by_cases hjq : j.val = j0.val
            · have hjj : j = j0 := Fin.ext hjq; rw [hjj, hf_z]
            · have := hex j (by omega); omega
          · exact hR2 i j (by omega) (by omega)
        have h3 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j0.val + 1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val), (f (i, j)).val) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val), ∑ j : Fin n, (f (i, j)).val := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro i _
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h4 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < i0.val), ∑ j : Fin n, (f (i, j)).val = X i0.val := by
          dsimp [X]; rw [← Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; exact hf_row i
        omega
      omega

lemma main_2446 (m n b l : ℕ) (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) (hl : 2 ≤ l) :
    let s := m + n
    let F := Fin s × Fin s
    let K := 2 * l / 3
    let I := Fin m
    let J := Fin n
    let nw := fun (u v : F) => u.1 < v.1 ∧ v.2 < u.2
    let good := fun (a : I → F) (c : J → F) =>
      Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
      Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
      StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
      StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
    let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
      fits3 s b l (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
    ∀ (a : I → F) (c : J → F), good a c → ∀ (u : I → ℤ) (v : J → ℤ),
      let X := fun (k : ℕ) => ∑ i : I, if i.val < k then (u i).natAbs else 0
      let Y := fun (k : ℕ) => ∑ j : J, if j.val < k then (v j).natAbs else 0
      let meet := fun (i : I) (j : J) =>
        max (X i.val) (Y j.val) < min (X (i.val + 1)) (Y (j.val + 1))
      let compatible := fun (i : I) (j : J) =>
        (u i < 0 ∧ 0 < v j ∧ nw (a i) (c j)) ∨
        (v j < 0 ∧ 0 < u i ∧ nw (c j) (a i))
      (realizes a c u v ↔ (∀ i, (u i).natAbs ≤ K) ∧ (∀ j, (v j).natAbs ≤ K) ∧
        X m = Y n ∧ ∀ i j, meet i j → compatible i j) ∧
      (Finset.univ.filter (fun e : I × J => meet e.1 e.2)).card < m + n := by
  intro s F K I J nw good realizes a c hgood u v X Y meet compatible
  have hs : 2 ≤ s := by dsimp [s]; omega
  obtain ⟨hinj1, hinj2, ha1, ha2, hc1, hc2⟩ := hgood
  let locT : I ⊕ J → F := Sum.elim a c
  let valT : I ⊕ J → ℤ := Sum.elim u v
  have hloc_inj : Function.Injective locT := fun t1 t2 h => hinj1 (congrArg Prod.fst h)
  let w : F → ℤ := fun h => (∑ i : I, if a i = h then u i else 0) + ∑ j : J, if c j = h then v j else 0
  have hw_loc : ∀ t : I ⊕ J, w (locT t) = valT t := by
    intro t
    cases t with
    | inl i0 =>
      dsimp [w, locT, valT]
      have h1 : (∑ i : I, if a i = a i0 then u i else 0) = u i0 := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hne; rw [if_neg (fun (h : a i = a i0) => hne (Sum.inl.inj (hloc_inj (show locT (Sum.inl i) = locT (Sum.inl i0) from h))))]
        · intro h; exact (h (Finset.mem_univ i0)).elim
      have h2 : (∑ j : J, if c j = a i0 then v j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg (fun (h : c j = a i0) => by have := hloc_inj (show locT (Sum.inr j) = locT (Sum.inl i0) from h); cases this)]
      omega
    | inr j0 =>
      dsimp [w, locT, valT]
      have h1 : (∑ i : I, if a i = c j0 then u i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg (fun (h : a i = c j0) => by have := hloc_inj (show locT (Sum.inl i) = locT (Sum.inr j0) from h); cases this)]
      have h2 : (∑ j : J, if c j = c j0 then v j else 0) = v j0 := by
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hne; rw [if_neg (fun (h : c j = c j0) => hne (Sum.inr.inj (hloc_inj (show locT (Sum.inr j) = locT (Sum.inr j0) from h))))]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      omega
  have hw_out : ∀ h : F, (∀ t : I ⊕ J, locT t ≠ h) → w h = 0 := by
    intro h hout
    dsimp [w]
    have h1 : (∑ i : I, if a i = h then u i else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => if_neg (hout (Sum.inl i)))
    have h2 : (∑ j : J, if c j = h then v j else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => if_neg (hout (Sum.inr j)))
    omega
  have hsum_w_sub : ∀ S : Finset F, ∑ h ∈ S, w h =
      ∑ t ∈ Finset.univ.filter (fun t : I ⊕ J => locT t ∈ S), valT t := by
    intro S
    have hsub : ∑ h ∈ S, w h = ∑ h ∈ S ∩ Finset.univ.image locT, w h := by
      symm; apply Finset.sum_subset Finset.inter_subset_left
      intro h hS hni
      apply hw_out h; intro t ht; apply hni
      exact Finset.mem_inter.mpr ⟨hS, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩⟩
    have him : S ∩ Finset.univ.image locT = (Finset.univ.filter (fun t : I ⊕ J => locT t ∈ S)).image locT := by
      ext h; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hS, t, rfl⟩; exact ⟨t, hS, rfl⟩
      · rintro ⟨t, htS, rfl⟩; exact ⟨htS, t, rfl⟩
    rw [hsub, him, Finset.sum_image (fun x _ y _ h => hloc_inj h)]
    apply Finset.sum_congr rfl; intro t _; exact hw_loc t
  have hnw_same_I : ∀ i1 i2 : I, ¬ nw (a i1) (a i2) := by
    intro i1 i2 ⟨h1, h2⟩
    have hlt1 : i1 < i2 := ha1.lt_iff_lt.mp h1
    have hlt2 : i2 < i1 := ha2.lt_iff_lt.mp h2
    exact lt_asymm hlt1 hlt2
  have hnw_same_J : ∀ j1 j2 : J, ¬ nw (c j1) (c j2) := by
    intro j1 j2 ⟨h1, h2⟩
    have hlt1 : j1 < j2 := hc1.lt_iff_lt.mp h1
    have hlt2 : j2 < j1 := hc2.lt_iff_lt.mp h2
    exact lt_asymm hlt1 hlt2
  refine ⟨?_, meet_card_lt hm hn u v⟩
  constructor
  · intro hfit
    have huK : ∀ i : I, (u i).natAbs ≤ K := fun i => by
      have h := fits3_abs_le_K s b l hs hb hl w hfit (a i)
      have hwai : w (a i) = u i := hw_loc (Sum.inl i)
      rw [hwai] at h; exact h
    have hvK : ∀ j : J, (v j).natAbs ≤ K := fun j => by
      have h := fits3_abs_le_K s b l hs hb hl w hfit (c j)
      have hwcj : w (c j) = v j := hw_loc (Sum.inr j)
      rw [hwcj] at h; exact h
    have hsum0 : ∑ t : I ⊕ J, valT t = 0 := by
      have h0 := fits3_sum_zero s b l hs hb hl w hfit
      have h1 := hsum_w_sub Finset.univ
      simp only [Finset.mem_univ, Finset.filter_true] at h1
      linarith
    let Upos := (t : I ⊕ J) × Fin (valT t).toNat
    let Uneg := (t : I ⊕ J) × Fin (-valT t).toNat
    let neigh : Upos → Finset Uneg := fun x =>
      Finset.univ.filter (fun y : Uneg => nw (locT y.1) (locT x.1))
    have hhall : ∀ A : Finset Upos, A.card ≤ (A.biUnion neigh).card := by
      intro A
      let Spos : Finset (I ⊕ J) := A.image Sigma.fst
      let S0 : Finset F := Spos.image locT
      have hdn := fits3_nw_downset_le s b l hs hb hl w hfit S0
      rw [hsum_w_sub] at hdn
      let Dset : Finset (I ⊕ J) := Finset.univ.filter (fun t : I ⊕ J => ∃ r ∈ S0, (locT t).1 ≤ r.1 ∧ r.2 ≤ (locT t).2)
      have hD_eq : Finset.univ.filter (fun t : I ⊕ J =>
          locT t ∈ Finset.univ.filter (fun q : F => ∃ r ∈ S0, q.1 ≤ r.1 ∧ r.2 ≤ q.2)) = Dset := by
        ext t; simp [Dset]
      rw [hD_eq] at hdn
      have hSpos_sub : Spos ⊆ Dset := by
        intro t ht; simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨locT t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, le_refl _, le_refl _⟩
      have hD_neg_sub : ∀ t ∈ Dset, valT t < 0 → ∃ x ∈ A, nw (locT t) (locT x.1) := by
        intro t ht hneg
        obtain ⟨r, hr0, h1, h2⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨p0, hp0S, rfl⟩ := Finset.mem_image.mp hr0
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hp0S
        have hxpos : 0 < valT x.1 := by have := x.2.isLt; omega
        have hne : t ≠ x.1 := fun h => by rw [h] at hneg; omega
        have h1lt : (locT t).1 < (locT x.1).1 := lt_of_le_of_ne h1 (fun h => hne (hinj1 h))
        have h2lt : (locT x.1).2 < (locT t).2 := lt_of_le_of_ne h2 (fun h => hne (hinj2 h.symm))
        exact ⟨x, hxA, h1lt, h2lt⟩
      have hA_le : (A.card : ℤ) ≤ ∑ t ∈ Spos, ((valT t).toNat : ℤ) := by
        have hsub : A ⊆ Spos.biUnion (fun t => Finset.univ.filter (fun x : Upos => x.1 = t)) := by
          intro x hx; exact Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by simp⟩
        have hdisj : Set.PairwiseDisjoint (Spos : Set (I ⊕ J)) (fun t => Finset.univ.filter (fun x : Upos => x.1 = t)) := by
          intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcard_f : ∀ t : I ⊕ J, (Finset.univ.filter (fun x : Upos => x.1 = t)).card = (valT t).toNat := by
          intro t
          let g : Fin (valT t).toNat → Upos := fun k => ⟨t, k⟩
          have him : Finset.univ.filter (fun x : Upos => x.1 = t) = Finset.univ.image g := by
            ext ⟨t', k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
            constructor
            · rintro rfl; exact ⟨k, rfl⟩
            · rintro ⟨k', heq⟩; cases heq; rfl
          rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj] at hle
        simp_rw [hcard_f] at hle
        exact_mod_cast hle
      have hSpos_sum : ∑ t ∈ Spos, ((valT t).toNat : ℤ) = ∑ t ∈ Spos, valT t := by
        apply Finset.sum_congr rfl; intro t ht
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
        have := x.2.isLt; omega
      have hD_pos : ∑ t ∈ Spos, valT t ≤ ∑ t ∈ Dset.filter (fun t => 0 < valT t), valT t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; refine Finset.mem_filter.mpr ⟨hSpos_sub ht, ?_⟩
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; have := x.2.isLt; omega
        · intro t ht _; exact le_of_lt (Finset.mem_filter.mp ht).2
      have hD_split : ∑ t ∈ Dset, valT t =
          (∑ t ∈ Dset.filter (fun t => 0 < valT t), valT t) -
          (∑ t ∈ Dset.filter (fun t => valT t < 0), (-valT t)) := by
        have h1 : ∑ t ∈ Dset, valT t =
            ∑ t ∈ Dset, ((if 0 < valT t then valT t else 0) - (if valT t < 0 then -valT t else 0)) := by
          apply Finset.sum_congr rfl; intro t _; split_ifs <;> omega
        rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hneg_card : (∑ t ∈ Dset.filter (fun t => valT t < 0), (-valT t)) ≤ ((A.biUnion neigh).card : ℤ) := by
        let Dneg := Dset.filter (fun t => valT t < 0)
        have hsub : Dneg.biUnion (fun t => Finset.univ.filter (fun y : Uneg => y.1 = t)) ⊆ A.biUnion neigh := by
          intro y hy
          obtain ⟨t, htD, hyf⟩ := Finset.mem_biUnion.mp hy
          have hyt : y.1 = t := (Finset.mem_filter.mp hyf).2
          subst hyt
          obtain ⟨x, hxA, hnw⟩ := hD_neg_sub y.1 (Finset.mem_filter.mp htD).1 (Finset.mem_filter.mp htD).2
          exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnw⟩⟩
        have hdisj : Set.PairwiseDisjoint (Dneg : Set (I ⊕ J)) (fun t => Finset.univ.filter (fun y : Uneg => y.1 = t)) := by
          intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcard_f : ∀ t : I ⊕ J, (Finset.univ.filter (fun y : Uneg => y.1 = t)).card = (-valT t).toNat := by
          intro t
          let g : Fin (-valT t).toNat → Uneg := fun k => ⟨t, k⟩
          have him : Finset.univ.filter (fun y : Uneg => y.1 = t) = Finset.univ.image g := by
            ext ⟨t', k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
            constructor
            · rintro rfl; exact ⟨k, rfl⟩
            · rintro ⟨k', heq⟩; cases heq; rfl
          rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj] at hle
        simp_rw [hcard_f] at hle
        have heq : ∑ t ∈ Dneg, ((-valT t).toNat : ℤ) = ∑ t ∈ Dneg, (-valT t) := by
          apply Finset.sum_congr rfl; intro t ht; have := (Finset.mem_filter.mp ht).2; omega
        have hleZ : (∑ t ∈ Dneg, ((-valT t).toNat : ℤ)) ≤ ((A.biUnion neigh).card : ℤ) := by exact_mod_cast hle
        linarith
      omega
    obtain ⟨σ, hσ_inj, hσ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neigh).mp hhall
    have hcard_eq : Fintype.card Upos = Fintype.card Uneg := by
      simp only [Upos, Uneg, Fintype.card_sigma, Fintype.card_fin]
      have hbal : (∑ t : I ⊕ J, ((valT t).toNat : ℤ)) = ∑ t : I ⊕ J, ((-valT t).toNat : ℤ) := by
        have : ∑ t : I ⊕ J, (((valT t).toNat : ℤ) - ((-valT t).toNat : ℤ)) = ∑ t : I ⊕ J, valT t := by
          apply Finset.sum_congr rfl; intro t _; omega
        rw [Finset.sum_sub_distrib, hsum0] at this; linarith
      exact Int.ofNat.inj (by simpa using hbal)
    have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, hcard_eq⟩
    let f0 : I × J → ℕ := fun e =>
      (Finset.univ.filter (fun x : Upos =>
        (x.1 = Sum.inr e.2 ∧ (σ x).1 = Sum.inl e.1) ∨
        (x.1 = Sum.inl e.1 ∧ (σ x).1 = Sum.inr e.2))).card
    have hf0_comp : ∀ i j, 0 < f0 (i, j) → compatible i j := by
      intro i j hpos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hx' := (Finset.mem_filter.mp hx).2
      have hnw : nw (locT (σ x).1) (locT x.1) := (Finset.mem_filter.mp (hσ_mem x)).2
      have hxp : 0 < valT x.1 := by have := x.2.isLt; omega
      have hyn : valT (σ x).1 < 0 := by have := (σ x).2.isLt; omega
      rcases hx' with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · rw [hx1, hy1] at hnw; rw [hx1] at hxp; rw [hy1] at hyn
        exact Or.inl ⟨hyn, hxp, hnw⟩
      · rw [hx1, hy1] at hnw; rw [hx1] at hxp; rw [hy1] at hyn
        exact Or.inr ⟨hyn, hxp, hnw⟩
    have hf0_row : ∀ i : I, ∑ j : J, f0 (i, j) = (u i).natAbs := by
      intro i
      by_cases hu0 : 0 ≤ u i
      · have hzero : ∀ (j : J) (x : Upos), ¬ (x.1 = Sum.inr j ∧ (σ x).1 = Sum.inl i) := by
          intro j x ⟨_, hy⟩
          have hpos : 0 < (-valT (σ x).1).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) (σ x).2.isLt
          rw [hy] at hpos; dsimp [valT] at hpos; omega
        have hpart : ∑ j : J, f0 (i, j) = (Finset.univ.filter (fun x : Upos => x.1 = Sum.inl i)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨j, h | h⟩; exact (hzero j x h).elim; exact h.1
            · intro hx1
              cases hy : (σ x).1 with
              | inl i' =>
                have hnw : nw (locT (σ x).1) (locT x.1) := (Finset.mem_filter.mp (hσ_mem x)).2
                rw [hx1, hy] at hnw; exact (hnw_same_I i' i hnw).elim
              | inr j => exact ⟨j, Or.inr ⟨hx1, rfl⟩⟩
          · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
            rcases (Finset.mem_filter.mp h1).2 with h | ⟨_, e1⟩
            · exact hzero j1 x h
            · rcases (Finset.mem_filter.mp h2).2 with h | ⟨_, e2⟩
              · exact hzero j2 x h
              · exact hne (Sum.inr.inj (e1.symm.trans e2))
        rw [hpart]
        let g : Fin (u i).toNat → Upos := fun k => ⟨Sum.inl i, k⟩
        have him : Finset.univ.filter (fun x : Upos => x.1 = Sum.inl i) = Finset.univ.image g := by
          ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · rintro rfl; exact ⟨k, rfl⟩
          · rintro ⟨k', heq⟩; cases heq; rfl
        rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp; omega
      · have hzero : ∀ (j : J) (x : Upos), ¬ (x.1 = Sum.inl i ∧ (σ x).1 = Sum.inr j) := by
          intro j x ⟨hx, _⟩
          have hpos : 0 < (valT x.1).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
          rw [hx] at hpos; dsimp [valT] at hpos; omega
        have hpart : ∑ j : J, f0 (i, j) = (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inl i)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨j, h | h⟩; exact h.2; exact (hzero j x h).elim
            · intro hy1
              cases hx : x.1 with
              | inl i' =>
                have hnw : nw (locT (σ x).1) (locT x.1) := (Finset.mem_filter.mp (hσ_mem x)).2
                rw [hx, hy1] at hnw; exact (hnw_same_I i i' hnw).elim
              | inr j => exact ⟨j, Or.inl ⟨rfl, hy1⟩⟩
          · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
            rcases (Finset.mem_filter.mp h1).2 with ⟨e1, _⟩ | h
            · rcases (Finset.mem_filter.mp h2).2 with ⟨e2, _⟩ | h
              · exact hne (Sum.inr.inj (e1.symm.trans e2))
              · exact hzero j2 x h
            · exact hzero j1 x h
        rw [hpart]
        let eσ : Upos ≃ Uneg := Equiv.ofBijective σ hσ_bij
        have hbij_card : (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inl i)).card =
            (Finset.univ.filter (fun y : Uneg => y.1 = Sum.inl i)).card := by
          have him : Finset.univ.filter (fun y : Uneg => y.1 = Sum.inl i) =
              (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inl i)).image σ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hy; refine ⟨eσ.symm y, ?_, eσ.apply_symm_apply y⟩
              have heq : σ (eσ.symm y) = y := eσ.apply_symm_apply y
              rw [heq]; exact hy
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [him, Finset.card_image_of_injective _ hσ_inj]
        rw [hbij_card]
        let g : Fin (-u i).toNat → Uneg := fun k => ⟨Sum.inl i, k⟩
        have him : Finset.univ.filter (fun y : Uneg => y.1 = Sum.inl i) = Finset.univ.image g := by
          ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · rintro rfl; exact ⟨k, rfl⟩
          · rintro ⟨k', heq⟩; cases heq; rfl
        rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp; omega
    have hf0_col : ∀ j : J, ∑ i : I, f0 (i, j) = (v j).natAbs := by
      intro j
      by_cases hv0 : 0 ≤ v j
      · have hzero : ∀ (i : I) (x : Upos), ¬ (x.1 = Sum.inl i ∧ (σ x).1 = Sum.inr j) := by
          intro i x ⟨_, hy⟩
          have hpos : 0 < (-valT (σ x).1).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) (σ x).2.isLt
          rw [hy] at hpos; dsimp [valT] at hpos; omega
        have hpart : ∑ i : I, f0 (i, j) = (Finset.univ.filter (fun x : Upos => x.1 = Sum.inr j)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨i, h | h⟩; exact h.1; exact (hzero i x h).elim
            · intro hx1
              cases hy : (σ x).1 with
              | inr j' =>
                have hnw : nw (locT (σ x).1) (locT x.1) := (Finset.mem_filter.mp (hσ_mem x)).2
                rw [hx1, hy] at hnw; exact (hnw_same_J j' j hnw).elim
              | inl i => exact ⟨i, Or.inl ⟨hx1, rfl⟩⟩
          · intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
            rcases (Finset.mem_filter.mp h1).2 with ⟨_, e1⟩ | h
            · rcases (Finset.mem_filter.mp h2).2 with ⟨_, e2⟩ | h
              · exact hne (Sum.inl.inj (e1.symm.trans e2))
              · exact hzero i2 x h
            · exact hzero i1 x h
        rw [hpart]
        let g : Fin (v j).toNat → Upos := fun k => ⟨Sum.inr j, k⟩
        have him : Finset.univ.filter (fun x : Upos => x.1 = Sum.inr j) = Finset.univ.image g := by
          ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · rintro rfl; exact ⟨k, rfl⟩
          · rintro ⟨k', heq⟩; cases heq; rfl
        rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp; omega
      · have hzero : ∀ (i : I) (x : Upos), ¬ (x.1 = Sum.inr j ∧ (σ x).1 = Sum.inl i) := by
          intro i x ⟨hx, _⟩
          have hpos : 0 < (valT x.1).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
          rw [hx] at hpos; dsimp [valT] at hpos; omega
        have hpart : ∑ i : I, f0 (i, j) = (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inr j)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨i, h | h⟩; exact (hzero i x h).elim; exact h.2
            · intro hy1
              cases hx : x.1 with
              | inr j' =>
                have hnw : nw (locT (σ x).1) (locT x.1) := (Finset.mem_filter.mp (hσ_mem x)).2
                rw [hx, hy1] at hnw; exact (hnw_same_J j j' hnw).elim
              | inl i => exact ⟨i, Or.inr ⟨rfl, hy1⟩⟩
          · intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
            rcases (Finset.mem_filter.mp h1).2 with h | ⟨e1, _⟩
            · exact hzero i1 x h
            · rcases (Finset.mem_filter.mp h2).2 with h | ⟨e2, _⟩
              · exact hzero i2 x h
              · exact hne (Sum.inl.inj (e1.symm.trans e2))
        rw [hpart]
        let eσ : Upos ≃ Uneg := Equiv.ofBijective σ hσ_bij
        have hbij_card : (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inr j)).card =
            (Finset.univ.filter (fun y : Uneg => y.1 = Sum.inr j)).card := by
          have him : Finset.univ.filter (fun y : Uneg => y.1 = Sum.inr j) =
              (Finset.univ.filter (fun x : Upos => (σ x).1 = Sum.inr j)).image σ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hy; refine ⟨eσ.symm y, ?_, eσ.apply_symm_apply y⟩
              have heq : σ (eσ.symm y) = y := eσ.apply_symm_apply y
              rw [heq]; exact hy
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [him, Finset.card_image_of_injective _ hσ_inj]
        rw [hbij_card]
        let g : Fin (-v j).toNat → Uneg := fun k => ⟨Sum.inr j, k⟩
        have him : Finset.univ.filter (fun y : Uneg => y.1 = Sum.inr j) = Finset.univ.image g := by
          ext ⟨t, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · rintro rfl; exact ⟨k, rfl⟩
          · rintro ⟨k', heq⟩; cases heq; rfl
        rw [him, Finset.card_image_of_injective _ (fun k1 k2 h => by cases h; rfl)]; simp; omega
    have hXY : X m = Y n := by
      dsimp [X, Y]; rw [pref_full, pref_full]
      calc ∑ i : I, (u i).natAbs = ∑ i : I, ∑ j : J, f0 (i, j) := Finset.sum_congr rfl (fun i _ => (hf0_row i).symm)
        _ = ∑ j : J, ∑ i : I, f0 (i, j) := Finset.sum_comm
        _ = ∑ j : J, (v j).natAbs := Finset.sum_congr rfl (fun j _ => hf0_col j)
    exact ⟨huK, hvK, hXY, monotone_uncross a c ha1 ha2 hc1 hc2 u v f0 hf0_row hf0_col hf0_comp⟩
  · rintro ⟨huK, hvK, hXY, hcompat⟩
    have hXY' : (∑ i : I, (u i).natAbs) = ∑ j : J, (v j).natAbs := by
      dsimp [X, Y] at hXY; rw [pref_full, pref_full] at hXY; exact hXY
    let f : I → J → ℕ := fun i j => min (X (i.val + 1)) (Y (j.val + 1)) - max (X i.val) (Y j.val)
    have hf_row : ∀ i : I, ∑ j : J, f i j = (u i).natAbs := fun i => overlap_row_sum u v hXY' i
    have hf_col : ∀ j : J, ∑ i : I, f i j = (v j).natAbs := fun j => by
      have hsym := overlap_row_sum v u hXY'.symm j
      dsimp [f]
      have hcongr : ∀ i : I, min (X (i.val + 1)) (Y (j.val + 1)) - max (X i.val) (Y j.val) =
          min (Y (j.val + 1)) (X (i.val + 1)) - max (Y j.val) (X i.val) := fun i => by
        rw [min_comm, max_comm]
      simp_rw [hcongr]
      exact hsym
    have hf_comp : ∀ i j, 0 < f i j → compatible i j := fun i j hpos => hcompat i j (by dsimp [f] at hpos; omega)
    let sg : I → J → ℤ := fun i j => if u i < 0 then (f i j : ℤ) else -(f i j : ℤ)
    have hu_eq : ∀ i : I, u i = -∑ j : J, sg i j := by
      intro i
      by_cases hneg : u i < 0
      · have : ∑ j : J, sg i j = ∑ j : J, (f i j : ℤ) := Finset.sum_congr rfl (fun j _ => by dsimp [sg]; rw [if_pos hneg])
        rw [this]; have h1 : (∑ j : J, (f i j : ℤ)) = ((u i).natAbs : ℤ) := by exact_mod_cast hf_row i
        omega
      · have : ∑ j : J, sg i j = -∑ j : J, (f i j : ℤ) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; dsimp [sg]; rw [if_neg hneg]
        rw [this]; have h1 : (∑ j : J, (f i j : ℤ)) = ((u i).natAbs : ℤ) := by exact_mod_cast hf_row i
        omega
    have hv_eq : ∀ j : J, v j = ∑ i : I, sg i j := by
      intro j
      by_cases hpos : 0 < v j
      · have : ∑ i : I, sg i j = ∑ i : I, (f i j : ℤ) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hf0 : f i j = 0
          · dsimp [sg]; simp [hf0]
          · rcases hf_comp i j (Nat.pos_of_ne_zero hf0) with ⟨hu, _, _⟩ | ⟨hv, _, _⟩
            · dsimp [sg]; rw [if_pos hu]
            · omega
        rw [this]; have h1 : (∑ i : I, (f i j : ℤ)) = ((v j).natAbs : ℤ) := by exact_mod_cast hf_col j
        omega
      · have : ∑ i : I, sg i j = -∑ i : I, (f i j : ℤ) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
          by_cases hf0 : f i j = 0
          · dsimp [sg]; simp [hf0]
          · rcases hf_comp i j (Nat.pos_of_ne_zero hf0) with ⟨_, hv, _⟩ | ⟨_, hu, _⟩
            · omega
            · dsimp [sg]; rw [if_neg (by omega)]
        rw [this]; have h1 : (∑ i : I, (f i j : ℤ)) = ((v j).natAbs : ℤ) := by exact_mod_cast hf_col j
        omega
    rw [show realizes a c u v ↔ fits3 s b l w from Iff.rfl]
    apply (fits3_iff_charge s b l hs hb hl w).mpr
    refine ⟨?_, ?_⟩
    · have h1 := hsum_w_sub Finset.univ
      simp only [Finset.mem_univ, Finset.filter_true] at h1
      rw [h1, Fintype.sum_sum_type]
      dsimp [valT]
      have hsu : ∑ i : I, u i = -∑ i : I, ∑ j : J, sg i j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => hu_eq i)
      have hsv : ∑ j : J, v j = ∑ i : I, ∑ j : J, sg i j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => hv_eq j)
      linarith
    · intro U hU
      let p := b + l
      let D := s * p + b
      have hD : 0 < D := by dsimp [D, p]; nlinarith only [hs, hb, hl]
      let S := Finset.univ.filter (fun q : F => (q.1.val * p + b, q.2.val * p + b) ∈ U)
      let ch : F → ℤ := fun q =>
        (∑ δ ∈ Finset.range l, rowCh D U (q.2.val * p + b + δ)) +
        (∑ δ ∈ Finset.range l, colCh D U (q.1.val * p + b + δ))
      have hch_nn : ∀ q : F, 0 ≤ ch q := fun q =>
        (add_nonneg) (Finset.sum_nonneg fun δ _ => rowCh_nonneg D hD U _)
          (Finset.sum_nonneg fun δ _ => colCh_nonneg D hD U _)
      have hch_sum : (∑ t : I ⊕ J, ch (locT t)) ≤
          (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x) := by
        have hrow_sum : (∑ t : I ⊕ J, ∑ δ ∈ Finset.range l, rowCh D U ((locT t).2.val * p + b + δ)) ≤
            ∑ y ∈ Finset.range D, rowCh D U y := by
          let gR : (I ⊕ J) × ℕ → ℕ := fun z => (locT z.1).2.val * p + b + z.2
          have hgR_inj : Set.InjOn gR (((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l : Finset _) : Set _) := by
            rintro ⟨t1, d1⟩ h1 ⟨t2, d2⟩ h2 heq
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at h1 h2
            dsimp [gR] at heq
            have hp : p = b + l := rfl
            have he2 : (locT t1).2.val = (locT t2).2.val := by
              rcases lt_trichotomy (locT t1).2.val (locT t2).2.val with hlt | he | hgt
              · have hmul : ((locT t1).2.val + 1) * p ≤ (locT t2).2.val * p := Nat.mul_le_mul_right p hlt
                exfalso; nlinarith only [hmul, h1, h2, hb, hp, heq]
              · exact he
              · have hmul : ((locT t2).2.val + 1) * p ≤ (locT t1).2.val * p := Nat.mul_le_mul_right p hgt
                exfalso; nlinarith only [hmul, h1, h2, hb, hp, heq]
            have ht : t1 = t2 := hinj2 (Fin.ext he2)
            subst ht
            exact Prod.ext rfl (by omega)
          have hsub : ((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l).image gR ⊆ Finset.range D := by
            intro y hy; obtain ⟨⟨t, d⟩, htd, rfl⟩ := Finset.mem_image.mp hy
            simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at htd ⊢
            have hm1 : ((locT t).2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (locT t).2.isLt
            have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl
            dsimp [gR]; nlinarith only [hm1, htd, hp, hD']
          rw [← Finset.sum_product']
          calc ∑ z ∈ (Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l, rowCh D U (gR z)
              = ∑ y ∈ ((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l).image gR, rowCh D U y :=
                (Finset.sum_image hgR_inj).symm
            _ ≤ ∑ y ∈ Finset.range D, rowCh D U y :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => rowCh_nonneg D hD U y)
        have hcol_sum : (∑ t : I ⊕ J, ∑ δ ∈ Finset.range l, colCh D U ((locT t).1.val * p + b + δ)) ≤
            ∑ x ∈ Finset.range D, colCh D U x := by
          let gC : (I ⊕ J) × ℕ → ℕ := fun z => (locT z.1).1.val * p + b + z.2
          have hgC_inj : Set.InjOn gC (((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l : Finset _) : Set _) := by
            rintro ⟨t1, d1⟩ h1 ⟨t2, d2⟩ h2 heq
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at h1 h2
            dsimp [gC] at heq
            have hp : p = b + l := rfl
            have he1 : (locT t1).1.val = (locT t2).1.val := by
              rcases lt_trichotomy (locT t1).1.val (locT t2).1.val with hlt | he | hgt
              · have hmul : ((locT t1).1.val + 1) * p ≤ (locT t2).1.val * p := Nat.mul_le_mul_right p hlt
                exfalso; nlinarith only [hmul, h1, h2, hb, hp, heq]
              · exact he
              · have hmul : ((locT t2).1.val + 1) * p ≤ (locT t1).1.val * p := Nat.mul_le_mul_right p hgt
                exfalso; nlinarith only [hmul, h1, h2, hb, hp, heq]
            have ht : t1 = t2 := hinj1 (Fin.ext he1)
            subst ht
            exact Prod.ext rfl (by omega)
          have hsub : ((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l).image gC ⊆ Finset.range D := by
            intro x hx; obtain ⟨⟨t, d⟩, htd, rfl⟩ := Finset.mem_image.mp hx
            simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at htd ⊢
            have hm1 : ((locT t).1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p (locT t).1.isLt
            have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl
            dsimp [gC]; nlinarith only [hm1, htd, hp, hD']
          rw [← Finset.sum_product']
          calc ∑ z ∈ (Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l, colCh D U (gC z)
              = ∑ x ∈ ((Finset.univ : Finset (I ⊕ J)) ×ˢ Finset.range l).image gC, colCh D U x :=
                (Finset.sum_image hgC_inj).symm
            _ ≤ ∑ x ∈ Finset.range D, colCh D U x :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => colCh_nonneg D hD U x)
        have hsp : ∑ t : I ⊕ J, ch (locT t) =
            (∑ t : I ⊕ J, ∑ δ ∈ Finset.range l, rowCh D U ((locT t).2.val * p + b + δ)) +
            (∑ t : I ⊕ J, ∑ δ ∈ Finset.range l, colCh D U ((locT t).1.val * p + b + δ)) := by
          dsimp [ch]; rw [Finset.sum_add_distrib]
        linarith
      have hcross_l : ∀ q0 p0 : F, nw q0 p0 → p0 ∈ S → q0 ∉ S → 4 * (l : ℤ) ≤ ch p0 + ch q0 := by
        intro q0 p0 ⟨hx, hy⟩ hpS hqS
        have hp_in : ∀ δ < l, (p0.1.val * p + b + δ, p0.2.val * p + b + δ) ∈ U := fun δ hδ =>
          (hU.2 p0 δ hδ δ hδ).mpr (Finset.mem_filter.mp hpS).2
        have hq_out : ∀ δ < l, (q0.1.val * p + b + δ, q0.2.val * p + b + δ) ∉ U := fun δ hδ hm =>
          hqS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.2 q0 δ hδ δ hδ).mp hm⟩)
        have h1 : 2 * (l : ℤ) ≤ ∑ δ ∈ Finset.range l,
            (rowCh D U (p0.2.val * p + b + δ) + colCh D U (q0.1.val * p + b + δ)) := by
          calc 2 * (l : ℤ) = ∑ _δ ∈ Finset.range l, (2 : ℤ) := by simp; ring
            _ ≤ _ := Finset.sum_le_sum fun δ hδ => by
              rw [Finset.mem_range] at hδ
              have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl
              have hq1 : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
              have hp2 : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
              have hp1s : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
              have hq2s : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
              by_cases hc : (q0.1.val * p + b + δ, p0.2.val * p + b + δ) ∈ U
              · have hcol := colCh_ge_two D U (q0.1.val * p + b + δ) (p0.2.val * p + b + δ) (q0.2.val * p + b + δ)
                  (by nlinarith only [hp2, hp, hb, hl]) (by nlinarith only [hq2s, hδ, hp, hD']) hc (hq_out δ hδ)
                have hrow := rowCh_nonneg D hD U (p0.2.val * p + b + δ)
                linarith
              · have hrow := rowCh_ge_two D U (p0.2.val * p + b + δ) (q0.1.val * p + b + δ) (p0.1.val * p + b + δ)
                  (by nlinarith only [hq1, hp, hb, hl]) (by nlinarith only [hp1s, hδ, hp, hD']) hc (hp_in δ hδ)
                have hcol := colCh_nonneg D hD U (q0.1.val * p + b + δ)
                linarith
        have h2 : 2 * (l : ℤ) ≤ ∑ δ ∈ Finset.range l,
            (rowCh D U (q0.2.val * p + b + δ) + colCh D U (p0.1.val * p + b + δ)) := by
          calc 2 * (l : ℤ) = ∑ _δ ∈ Finset.range l, (2 : ℤ) := by simp; ring
            _ ≤ _ := Finset.sum_le_sum fun δ hδ => by
              rw [Finset.mem_range] at hδ
              have hp : p = b + l := rfl; have hD' : D = s * p + b := rfl
              have hq1 : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
              have hp2 : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
              have hp1s : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
              have hq2s : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
              by_cases hc : (p0.1.val * p + b + δ, q0.2.val * p + b + δ) ∈ U
              · have hrow := rowCh_ge_two D U (q0.2.val * p + b + δ) (q0.1.val * p + b + δ) (p0.1.val * p + b + δ)
                  (by nlinarith only [hq1, hp, hb, hl]) (by nlinarith only [hp1s, hδ, hp, hD']) (hq_out δ hδ) hc
                have hcol := colCh_nonneg D hD U (p0.1.val * p + b + δ)
                linarith
              · have hcol := colCh_ge_two D U (p0.1.val * p + b + δ) (p0.2.val * p + b + δ) (q0.2.val * p + b + δ)
                  (by nlinarith only [hp2, hp, hb, hl]) (by nlinarith only [hq2s, hδ, hp, hD']) (hp_in δ hδ) hc
                have hrow := rowCh_nonneg D hD U (q0.2.val * p + b + δ)
                linarith
        dsimp [ch]
        rw [Finset.sum_add_distrib] at h1 h2
        linarith
      have hterm_le : ∀ (i : I) (j : J),
          4 * (l : ℤ) * (sg i j * ((if c j ∈ S then (1 : ℤ) else 0) - (if a i ∈ S then 1 else 0))) ≤
          (f i j : ℤ) * (ch (a i) + ch (c j)) := by
        intro i j
        have hch_pos : 0 ≤ (f i j : ℤ) * (ch (a i) + ch (c j)) :=
          mul_nonneg (Int.natCast_nonneg _) (add_nonneg (hch_nn _) (hch_nn _))
        by_cases hf0 : f i j = 0
        · dsimp [sg]; simp [hf0]
        · rcases hf_comp i j (Nat.pos_of_ne_zero hf0) with ⟨hu, hv, hnw⟩ | ⟨hv, hu, hnw⟩
          · have hsg : sg i j = (f i j : ℤ) := by dsimp [sg]; rw [if_pos hu]
            rw [hsg]
            by_cases hcS : c j ∈ S <;> by_cases haS : a i ∈ S
            · simp [hcS, haS]; exact hch_pos
            · simp only [hcS, haS, ↓reduceIte, sub_zero, mul_one]
              have hcl := hcross_l (a i) (c j) hnw hcS haS
              have hnn : (0 : ℤ) ≤ (f i j : ℤ) := Int.natCast_nonneg _
              nlinarith only [hcl, hnn]
            · simp only [hcS, haS, ↓reduceIte, zero_sub, mul_neg, mul_one]
              have hnn : (0 : ℤ) ≤ 4 * (l : ℤ) * (f i j : ℤ) := by positivity
              linarith
            · simp [hcS, haS]; exact hch_pos
          · have hsg : sg i j = -(f i j : ℤ) := by dsimp [sg]; rw [if_neg (by omega)]
            rw [hsg]
            by_cases hcS : c j ∈ S <;> by_cases haS : a i ∈ S
            · simp [hcS, haS]; exact hch_pos
            · simp only [hcS, haS, ↓reduceIte, sub_zero, mul_one, mul_neg]
              have hnn : (0 : ℤ) ≤ 4 * (l : ℤ) * (f i j : ℤ) := by positivity
              linarith
            · simp only [hcS, haS, ↓reduceIte, zero_sub, mul_neg, neg_neg, mul_one]
              have hcl := hcross_l (c j) (a i) hnw haS hcS
              have hnn : (0 : ℤ) ≤ (f i j : ℤ) := Int.natCast_nonneg _
              nlinarith only [hcl, hnn]
            · simp [hcS, haS]; exact hch_pos
      have hS_decomp : ∑ h ∈ S, w h =
          ∑ i : I, ∑ j : J, sg i j * ((if c j ∈ S then (1 : ℤ) else 0) - (if a i ∈ S then 1 else 0)) := by
        rw [hsum_w_sub S, Finset.sum_filter, Fintype.sum_sum_type]
        have heq1 : (∑ i : I, if locT (Sum.inl i) ∈ S then valT (Sum.inl i) else 0) =
            ∑ i : I, if a i ∈ S then u i else 0 := Finset.sum_congr rfl fun i _ => by
              by_cases h : a i ∈ S <;> simp [locT, valT, h]
        have heq2 : (∑ j : J, if locT (Sum.inr j) ∈ S then valT (Sum.inr j) else 0) =
            ∑ j : J, if c j ∈ S then v j else 0 := Finset.sum_congr rfl fun j _ => by
              by_cases h : c j ∈ S <;> simp [locT, valT, h]
        rw [heq1, heq2]
        have h1 : (∑ i : I, if a i ∈ S then u i else 0) = -∑ i : I, ∑ j : J, sg i j * (if a i ∈ S then (1 : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_mul, hu_eq i]; by_cases haS : a i ∈ S <;> simp [haS]
        have h2 : (∑ j : J, if c j ∈ S then v j else 0) = ∑ i : I, ∑ j : J, sg i j * (if c j ∈ S then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_mul, hv_eq j]; by_cases hcS : c j ∈ S <;> simp [hcS]
        rw [h1, h2]
        have hsub : (∑ i : I, ∑ j : J, sg i j * (if c j ∈ S then (1 : ℤ) else 0)) -
            (∑ i : I, ∑ j : J, sg i j * (if a i ∈ S then (1 : ℤ) else 0)) =
            ∑ i : I, ∑ j : J, sg i j * ((if c j ∈ S then (1 : ℤ) else 0) - (if a i ∈ S then 1 else 0)) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        linarith
      have h4l_le : 4 * (l : ℤ) * (∑ h ∈ S, w h) ≤ (K : ℤ) * (∑ t : I ⊕ J, ch (locT t)) := by
        calc 4 * (l : ℤ) * (∑ h ∈ S, w h)
            = ∑ i : I, ∑ j : J, 4 * (l : ℤ) * (sg i j * ((if c j ∈ S then (1 : ℤ) else 0) - (if a i ∈ S then 1 else 0))) := by
              rw [hS_decomp, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          _ ≤ ∑ i : I, ∑ j : J, (f i j : ℤ) * (ch (a i) + ch (c j)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
          _ = (∑ i : I, ((u i).natAbs : ℤ) * ch (a i)) + (∑ j : J, ((v j).natAbs : ℤ) * ch (c j)) := by
              have hsp : (∑ i : I, ∑ j : J, (f i j : ℤ) * (ch (a i) + ch (c j))) =
                  (∑ i : I, ∑ j : J, (f i j : ℤ) * ch (a i)) + (∑ i : I, ∑ j : J, (f i j : ℤ) * ch (c j)) := by
                rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
              rw [hsp]
              congr 1
              · apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_mul]; have h1 : (∑ j : J, (f i j : ℤ)) = ((u i).natAbs : ℤ) := by exact_mod_cast hf_row i
                rw [h1]
              · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
                rw [← Finset.sum_mul]; have h1 : (∑ i : I, (f i j : ℤ)) = ((v j).natAbs : ℤ) := by exact_mod_cast hf_col j
                rw [h1]
          _ ≤ (∑ i : I, (K : ℤ) * ch (a i)) + (∑ j : J, (K : ℤ) * ch (c j)) := by
              apply add_le_add
              · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (huK i)) (hch_nn _)
              · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hvK j)) (hch_nn _)
          _ = (K : ℤ) * (∑ t : I ⊕ J, ch (locT t)) := by
              rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
              dsimp [locT]
      have hK_pos : (1 : ℤ) ≤ (K : ℤ) := by dsimp [K]; omega
      have h6K_le : 6 * (K : ℤ) ≤ 4 * (l : ℤ) := by dsimp [K]; omega
      have hch_tot_nn : 0 ≤ (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x) :=
        (add_nonneg) (Finset.sum_nonneg fun y _ => rowCh_nonneg D hD U y)
          (Finset.sum_nonneg fun x _ => colCh_nonneg D hD U x)
      by_cases hSpos : 0 ≤ ∑ h ∈ S, w h
      · have h1 : 6 * (K : ℤ) * (∑ h ∈ S, w h) ≤ (K : ℤ) * ((∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x)) := by
          nlinarith only [h4l_le, hch_sum, hK_pos, h6K_le, hSpos]
        nlinarith only [h1, hK_pos]
      · linarith

lemma main_2446_classical : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → 0 < n → 0 < b → 2 ≤ l →
  let s := m+n
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let K := 2*l/3
  let I := Fin m
  let J := Fin n
  let nw := fun (u v : F) => u.1 < v.1 ∧ v.2 < u.2
  let good := fun (a : I → F) (c : J → F) =>
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
  let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
    fits (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
  ∀ (a : I → F) (c : J → F), good a c → ∀ (u : I → ℤ) (v : J → ℤ),
    let X := fun (k : ℕ) => ∑ i : I, if i.val < k then (u i).natAbs else 0
    let Y := fun (k : ℕ) => ∑ j : J, if j.val < k then (v j).natAbs else 0
    let meet := fun (i : I) (j : J) =>
      max (X i.val) (Y j.val) < min (X (i.val+1)) (Y (j.val+1))
    let compatible := fun (i : I) (j : J) =>
      (u i < 0 ∧ 0 < v j ∧ nw (a i) (c j)) ∨
      (v j < 0 ∧ 0 < u i ∧ nw (c j) (a i))
    (realizes a c u v ↔ (∀ i, (u i).natAbs ≤ K) ∧ (∀ j, (v j).natAbs ≤ K) ∧
      X m = Y n ∧ ∀ i j, meet i j → compatible i j) ∧
    (Finset.univ.filter (fun e : I × J => meet e.1 e.2)).card < m+n) := by
  have hite : ∀ {α : Type} {P : Prop} (d1 d2 : Decidable P) (x y : α),
      @ite α P d1 x y = @ite α P d2 x y := fun d1 d2 _ _ => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim d1 d2)
  have hfilt : ∀ {α : Type} {P : α → Prop} (d1 d2 : DecidablePred P) (s : Finset α),
      @Finset.filter α P d1 s = @Finset.filter α P d2 s := fun d1 d2 s => by ext a; simp
  have hstep_c : ∀ u v : Fin 3,
      @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
      if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1 := fun u v => hite _ _ _ _
  have hite_F : ∀ {s : ℕ} (x y : Fin s × Fin s) (a : ℤ),
      @ite ℤ (x = y) (Classical.propDecidable _) a 0 = if x = y then a else 0 := fun _ _ _ => hite _ _ _ _
  have hite_lt : ∀ (x y a : ℕ),
      @ite ℕ (x < y) (Classical.propDecidable _) a 0 = if x < y then a else 0 := fun _ _ _ => hite _ _ _ _
  have hfilt_c : ∀ {α : Type} (Q : α → Prop) [DecidablePred Q] (s : Finset α),
      @Finset.filter α Q (fun _ => Classical.propDecidable _) s = s.filter Q := fun _ _ s => hfilt _ _ s
  intro m n b l hm hn hb hl
  dsimp only
  intro a c hgood u v
  have h := main_2446 m n b l hm hn hb hl a c hgood u v
  dsimp only at h ⊢
  simp only [hstep_c, hite_F, hite_lt, hfilt_c]
  simpa only [fits3, around3, hx3, vy3, step3] using h

end PEqualNP.Outside.L_lib_2446_aux

theorem PEqualNP.Outside.L_lib_2446 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → 0 < n → 0 < b → 2 ≤ l →
  let s := m+n
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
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
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let K := 2*l/3
  let I := Fin m
  let J := Fin n
  let nw := fun (u v : F) => u.1 < v.1 ∧ v.2 < u.2
  let good := fun (a : I → F) (c : J → F) =>
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
  let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
    fits (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
  ∀ (a : I → F) (c : J → F), good a c → ∀ (u : I → ℤ) (v : J → ℤ),
    let X := fun (k : ℕ) => ∑ i : I, if i.val < k then (u i).natAbs else 0
    let Y := fun (k : ℕ) => ∑ j : J, if j.val < k then (v j).natAbs else 0
    let meet := fun (i : I) (j : J) =>
      max (X i.val) (Y j.val) < min (X (i.val+1)) (Y (j.val+1))
    let compatible := fun (i : I) (j : J) =>
      (u i < 0 ∧ 0 < v j ∧ nw (a i) (c j)) ∨
      (v j < 0 ∧ 0 < u i ∧ nw (c j) (a i))
    (realizes a c u v ↔ (∀ i, (u i).natAbs ≤ K) ∧ (∀ j, (v j).natAbs ≤ K) ∧
      X m = Y n ∧ ∀ i j, meet i j → compatible i j) ∧
    (Finset.univ.filter (fun e : I × J => meet e.1 e.2)).card < m+n) :=
  PEqualNP.Outside.L_lib_2446_aux.main_2446_classical
