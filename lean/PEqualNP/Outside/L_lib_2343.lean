import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Basic

namespace PEqualNP.Outside.L_lib_2343_aux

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

lemma ite_congr_inst {α : Sort*} {p : Prop} (d1 d2 : Decidable p) (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  congr

def step3 (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

def hx3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f (x + i) y) (f (x + i + 1) y)

def vy3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, step3 (f x (y + i)) (f x (y + i + 1))

def around3 (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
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

def fits3 (s b l : ℕ) (w : Fin s × Fin s → ℤ) : Prop :=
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

set_option maxHeartbeats 600000 in
private lemma fits3_unit_transfer (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (q0 p0 : Fin s × Fin s) (hx : q0.1.val < p0.1.val) (hy : p0.2.val < q0.2.val) :
    fits3 s b l (fun h => if h = p0 then 1 else if h = q0 then -1 else 0) := by
  let p := b + l
  let D := s * p + b
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  have hne : q0 ≠ p0 := by intro h; rw [h] at hx; omega
  refine (fits3_iff_charge s b l hs hb hl _).mpr ⟨?_, ?_⟩
  · have hsum : (∑ h : Fin s × Fin s, (if h = p0 then (1 : ℤ) else if h = q0 then -1 else 0)) =
        (∑ h : Fin s × Fin s, if h = p0 then (1 : ℤ) else 0) +
        (∑ h : Fin s × Fin s, if h = q0 then (-1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hp : h = p0
      · subst hp; simp [hne.symm]
      · by_cases hq : h = q0
        · subst hq; simp [hne]
        · simp [hp, hq]
    rw [hsum]; simp
  · intro U hU
    let S := Finset.univ.filter (fun h : Fin s × Fin s => (h.1.val * p + b, h.2.val * p + b) ∈ U)
    have hch_nn : 0 ≤ (∑ y ∈ Finset.range D, rowCh D U y) + (∑ x ∈ Finset.range D, colCh D U x) := by
      exact add_nonneg (Finset.sum_nonneg fun y _ => rowCh_nonneg D hD U y)
        (Finset.sum_nonneg fun x _ => colCh_nonneg D hD U x)
    have hsumS : ∑ h ∈ S, (if h = p0 then (1 : ℤ) else if h = q0 then -1 else 0) =
        (if p0 ∈ S then (1 : ℤ) else 0) - (if q0 ∈ S then 1 else 0) := by
      have h1 : ∑ h ∈ S, (if h = p0 then (1 : ℤ) else if h = q0 then -1 else 0) =
          (∑ h ∈ S, if h = p0 then (1 : ℤ) else 0) - (∑ h ∈ S, if h = q0 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hp : h = p0
        · subst hp; simp [hne.symm]
        · by_cases hq : h = q0
          · subst hq; simp [hne]
          · simp [hp, hq]
      rw [h1]; simp
    rw [hsumS]
    by_cases hpS : p0 ∈ S
    · by_cases hqS : q0 ∈ S
      · simp only [hpS, hqS, ↓reduceIte, sub_self, mul_zero]; exact hch_nn
      · simp only [hpS, hqS, ↓reduceIte, sub_zero, mul_one]
        have hp_in : ∀ i < l, ∀ j < l, (p0.1.val * p + b + i, p0.2.val * p + b + j) ∈ U := fun i hi j hj =>
          (hU.2 p0 i hi j hj).mpr (Finset.mem_filter.mp hpS).2
        have hq_out : ∀ i < l, ∀ j < l, (q0.1.val * p + b + i, q0.2.val * p + b + j) ∉ U := fun i hi j hj hm =>
          hqS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.2 q0 i hi j hj).mp hm⟩)
        let Ry1 := Finset.Ico (p0.2.val * p + b) (p0.2.val * p + b + l)
        let Ry2 := Finset.Ico (q0.2.val * p + b) (q0.2.val * p + b + l)
        let Cx1 := Finset.Ico (q0.1.val * p + b) (q0.1.val * p + b + l)
        let Cx2 := Finset.Ico (p0.1.val * p + b) (p0.1.val * p + b + l)
        have hRy_disj : Disjoint Ry1 Ry2 := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [Ry1, Ry2, Finset.mem_Ico] at hy1 hy2
          have : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
          dsimp only [p] at this hy1 hy2; nlinarith
        have hCx_disj : Disjoint Cx1 Cx2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Cx1, Cx2, Finset.mem_Ico] at hx1 hx2
          have : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
          dsimp only [p] at this hx1 hx2; nlinarith
        have hRy_sub : Ry1 ∪ Ry2 ⊆ Finset.range D := by
          intro y hy
          simp only [Ry1, Ry2, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hy ⊢
          rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩
          · have : (p0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.2.isLt
            dsimp only [D, p] at this h2 ⊢; nlinarith
          · have : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
            dsimp only [D, p] at this h2 ⊢; nlinarith
        have hCx_sub : Cx1 ∪ Cx2 ⊆ Finset.range D := by
          intro x hx
          simp only [Cx1, Cx2, Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx ⊢
          rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩
          · have : (q0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.1.isLt
            dsimp only [D, p] at this h2 ⊢; nlinarith
          · have : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
            dsimp only [D, p] at this h2 ⊢; nlinarith
        have hRge : (∑ y ∈ Ry1, rowCh D U y) + (∑ y ∈ Ry2, rowCh D U y) ≤ ∑ y ∈ Finset.range D, rowCh D U y := by
          rw [← Finset.sum_union hRy_disj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hRy_sub (fun y _ _ => rowCh_nonneg D hD U y)
        have hCge : (∑ x ∈ Cx1, colCh D U x) + (∑ x ∈ Cx2, colCh D U x) ≤ ∑ x ∈ Finset.range D, colCh D U x := by
          rw [← Finset.sum_union hCx_disj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hCx_sub (fun x _ _ => colCh_nonneg D hD U x)
        have hIco : ∀ (g : ℕ → ℤ) (a : ℕ), ∑ t ∈ Finset.Ico a (a + l), g t = ∑ i ∈ Finset.range l, g (a + i) := by
          intro g a
          clear * -
          induction l with
          | zero => simp
          | succ k ih =>
            have h1 : a + (k + 1) = (a + k) + 1 := by omega
            rw [h1, Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
        have h1 : (2 * l : ℤ) ≤ (∑ y ∈ Ry1, rowCh D U y) + (∑ x ∈ Cx1, colCh D U x) := by
          rw [hIco, hIco, ← Finset.sum_add_distrib]
          calc (2 * l : ℤ) = ∑ _i ∈ Finset.range l, (2 : ℤ) := by simp; ring
            _ ≤ ∑ i ∈ Finset.range l, (rowCh D U (p0.2.val * p + b + i) + colCh D U (q0.1.val * p + b + i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              have hq1lt : q0.1.val * p + b + i < p0.1.val * p + b + i := by
                have : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
                dsimp only [p] at this ⊢; nlinarith
              have hp2lt : p0.2.val * p + b + i < q0.2.val * p + b + i := by
                have : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
                dsimp only [p] at this ⊢; nlinarith
              have hp1D : p0.1.val * p + b + i < D := by
                have : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
                dsimp only [D, p] at this ⊢; nlinarith
              have hq2D : q0.2.val * p + b + i < D := by
                have : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
                dsimp only [D, p] at this ⊢; nlinarith
              by_cases hc : (q0.1.val * p + b + i, p0.2.val * p + b + i) ∈ U
              · have hc2 := colCh_ge_two D U (q0.1.val * p + b + i) (p0.2.val * p + b + i)
                  (q0.2.val * p + b + i) hp2lt hq2D hc (hq_out i hi i hi)
                have hr0 := rowCh_nonneg D hD U (p0.2.val * p + b + i)
                linarith
              · have hr2 := rowCh_ge_two D U (p0.2.val * p + b + i) (q0.1.val * p + b + i)
                  (p0.1.val * p + b + i) hq1lt hp1D hc (hp_in i hi i hi)
                have hc0 := colCh_nonneg D hD U (q0.1.val * p + b + i)
                linarith
        have h2 : (2 * l : ℤ) ≤ (∑ y ∈ Ry2, rowCh D U y) + (∑ x ∈ Cx2, colCh D U x) := by
          rw [hIco, hIco, ← Finset.sum_add_distrib]
          calc (2 * l : ℤ) = ∑ _i ∈ Finset.range l, (2 : ℤ) := by simp; ring
            _ ≤ ∑ i ∈ Finset.range l, (rowCh D U (q0.2.val * p + b + i) + colCh D U (p0.1.val * p + b + i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              have hq1lt : q0.1.val * p + b + i < p0.1.val * p + b + i := by
                have : (q0.1.val + 1) * p ≤ p0.1.val * p := Nat.mul_le_mul_right p hx
                dsimp only [p] at this ⊢; nlinarith
              have hp2lt : p0.2.val * p + b + i < q0.2.val * p + b + i := by
                have : (p0.2.val + 1) * p ≤ q0.2.val * p := Nat.mul_le_mul_right p hy
                dsimp only [p] at this ⊢; nlinarith
              have hp1D : p0.1.val * p + b + i < D := by
                have : (p0.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p p0.1.isLt
                dsimp only [D, p] at this ⊢; nlinarith
              have hq2D : q0.2.val * p + b + i < D := by
                have : (q0.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q0.2.isLt
                dsimp only [D, p] at this ⊢; nlinarith
              by_cases hc : (p0.1.val * p + b + i, q0.2.val * p + b + i) ∈ U
              · have hr2 := rowCh_ge_two D U (q0.2.val * p + b + i) (q0.1.val * p + b + i)
                  (p0.1.val * p + b + i) hq1lt hp1D (hq_out i hi i hi) hc
                have hc0 := colCh_nonneg D hD U (p0.1.val * p + b + i)
                linarith
              · have hc2 := colCh_ge_two D U (p0.1.val * p + b + i) (p0.2.val * p + b + i)
                  (q0.2.val * p + b + i) hp2lt hq2D (hp_in i hi i hi) hc
                have hr0 := rowCh_nonneg D hD U (q0.2.val * p + b + i)
                linarith
        linarith
    · have hle0 : (if p0 ∈ S then (1 : ℤ) else 0) - (if q0 ∈ S then 1 else 0) ≤ 0 := by
        simp only [hpS, ↓reduceIte]; split_ifs <;> omega
      linarith

def answers3 (s b l : ℕ) (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (z : Fin s → ℤ) : Prop :=
  fits3 s b l (fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0)

private def deltaW {s : ℕ} (v u : Fin s) : Fin s → ℤ :=
  fun i => if i = v then 1 else if i = u then -1 else 0

private lemma answers3_deltaW_iff (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (u v : Fin s) (huv : u ≠ v) :
    answers3 s b l a (deltaW v u) ↔ (a.1 u).val < (a.1 v).val ∧ (a.2 v).val < (a.2 u).val := by
  unfold answers3
  have hw_eq : (fun h : Fin s × Fin s => if a.2 (a.1.symm h.1) = h.2 then deltaW v u (a.1.symm h.1) else 0) =
      (fun h : Fin s × Fin s => if h = (a.1 v, a.2 v) then (1 : ℤ) else if h = (a.1 u, a.2 u) then -1 else 0) := by
    funext h
    rcases h with ⟨x, y⟩
    by_cases hv : (x, y) = (a.1 v, a.2 v)
    · rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
      simp [deltaW]
    · by_cases hu : (x, y) = (a.1 u, a.2 u)
      · rcases Prod.mk.inj hu with ⟨rfl, rfl⟩
        simp [deltaW, huv, hv]
      · simp only [hv, hu, ↓reduceIte]
        by_cases h2 : a.2 (a.1.symm x) = y
        · simp only [h2, ↓reduceIte, deltaW]
          have hne1 : a.1.symm x ≠ v := by
            intro h; apply hv
            exact Prod.ext (by have := congrArg a.1 h; simpa using this) (by rw [← h2, h])
          have hne2 : a.1.symm x ≠ u := by
            intro h; apply hu
            exact Prod.ext (by have := congrArg a.1 h; simpa using this) (by rw [← h2, h])
          simp [hne1, hne2]
        · simp [h2]
  rw [hw_eq]
  constructor
  · intro hfits
    have hle := fits3_nw_le s b l hs hb hl _ hfits ((a.1 v).val + 1) (a.2 v).val
      (Nat.succ_le_of_lt (a.1 v).isLt) (le_of_lt (a.2 v).isLt)
    let S := Finset.univ.filter (fun h : Fin s × Fin s => h.1.val < (a.1 v).val + 1 ∧ (a.2 v).val ≤ h.2.val)
    have hpS : (a.1 v, a.2 v) ∈ S := by simp [S]
    have hpne : (a.1 u, a.2 u) ≠ (a.1 v, a.2 v) := by
      intro h; exact huv (a.1.injective (congrArg Prod.fst h))
    have hsum : ∑ h ∈ S, (if h = (a.1 v, a.2 v) then (1 : ℤ) else if h = (a.1 u, a.2 u) then -1 else 0) =
        (if (a.1 v, a.2 v) ∈ S then (1 : ℤ) else 0) - (if (a.1 u, a.2 u) ∈ S then 1 else 0) := by
      have h1 : ∑ h ∈ S, (if h = (a.1 v, a.2 v) then (1 : ℤ) else if h = (a.1 u, a.2 u) then -1 else 0) =
          (∑ h ∈ S, if h = (a.1 v, a.2 v) then (1 : ℤ) else 0) -
          (∑ h ∈ S, if h = (a.1 u, a.2 u) then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases h1 : h = (a.1 v, a.2 v)
        · subst h1; simp [hpne.symm]
        · by_cases h2 : h = (a.1 u, a.2 u) <;> simp [h1, h2] <;> omega
      rw [h1]; simp
    have hqS : (a.1 u, a.2 u) ∈ S := by
      change ∑ h ∈ S, _ ≤ 0 at hle
      rw [hsum] at hle
      simp only [hpS, ↓reduceIte] at hle
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hle
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
    have hne1 : (a.1 u).val ≠ (a.1 v).val := fun h => huv (a.1.injective (Fin.ext h))
    have hne2 : (a.2 v).val ≠ (a.2 u).val := fun h => huv (a.2.injective (Fin.ext h.symm))
    exact ⟨by omega, by omega⟩
  · rintro ⟨hx, hy⟩
    exact fits3_unit_transfer s b l hs hb hl (a.1 u, a.2 u) (a.1 v, a.2 v) hx hy

private lemma perm_eq_of_lt_iff {h : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin h))
    (hiff : ∀ i j : Fin h, (σ₁ i).val < (σ₁ j).val ↔ (σ₂ i).val < (σ₂ j).val) :
    σ₁ = σ₂ := by
  ext i
  have hcard : ∀ (σ : Equiv.Perm (Fin h)) (x : Fin h),
      (Finset.univ.filter (fun j : Fin h => (σ j).val < (σ x).val)).card = (σ x).val := by
    intro σ x
    have himg : (Finset.univ.filter (fun j : Fin h => (σ j).val < (σ x).val)).image σ =
        Finset.univ.filter (fun y : Fin h => y.val < (σ x).val) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hy; exact ⟨σ.symm y, by simpa using hy, σ.apply_symm_apply y⟩
    rw [← Finset.card_image_of_injective _ σ.injective, himg]
    have hbij : (Finset.univ.filter (fun y : Fin h => y.val < (σ x).val)).image Fin.val =
        Finset.range (σ x).val := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hn; exact ⟨⟨n, lt_trans hn (σ x).isLt⟩, hn, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  rw [← hcard σ₁ i, ← hcard σ₂ i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hiff j i

private def mkFx (s h : ℕ) (hh : 1 ≤ h) (hN : h * h + 2 * (h - 1) ≤ s)
    (π : Equiv.Perm (Fin h × Fin h)) (colOrd : Fin h → Equiv.Perm (Fin h))
    (i : Fin s) : Fin s :=
  if hi : i.val < h * h then
    let p0 : Fin h × Fin h := (⟨i.val / h, Nat.div_lt_of_lt_mul hi⟩, ⟨i.val % h, Nat.mod_lt _ (by omega)⟩)
    let cr := π p0
    ⟨(h - 1) + cr.1.val * (h + 1) + (colOrd cr.1 cr.2).val, by
      have hc : cr.1.val ≤ h - 1 := by omega
      have ho : (colOrd cr.1 cr.2).val ≤ h - 1 := by omega
      have hmul : cr.1.val * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ hc
      have hsq : (h - 1) * (h + 1) + 1 = h * h := by
        cases h with
        | zero => omega
        | succ m => simp; ring
      omega⟩
  else if hNm : i.val < h * h + (h - 1) then
    let k := i.val - h * h
    ⟨(h - 1) + k * (h + 1) + h, by
      have hk : k + 1 ≤ h - 1 := by omega
      have hmul : (k + 1) * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ hk
      have hsq : (h - 1) * (h + 1) + 1 = h * h := by
        cases h with
        | zero => omega
        | succ m => simp; ring
      nlinarith⟩
  else if hWm : i.val < h * h + 2 * (h - 1) then
    ⟨i.val - (h * h + (h - 1)), by omega⟩
  else
    i

private lemma mkFx_injective (s h : ℕ) (hh : 1 ≤ h) (hN : h * h + 2 * (h - 1) ≤ s)
    (π : Equiv.Perm (Fin h × Fin h)) (colOrd : Fin h → Equiv.Perm (Fin h)) :
    Function.Injective (mkFx s h hh hN π colOrd) := by
  intro i j hij
  have hv : (mkFx s h hh hN π colOrd i).val = (mkFx s h hh hN π colOrd j).val := congrArg Fin.val hij
  have hsq : (h - 1) * (h + 1) + 1 = h * h := by
    cases h with
    | zero => omega
    | succ m => simp; ring
  have hdata_lt : ∀ (c r : Fin h), (h - 1) + c.val * (h + 1) + (colOrd c r).val < h * h + 2 * (h - 1) := by
    intro c r
    have hmul : c.val * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    have ho := (colOrd c r).isLt
    omega
  have hnm_lt : ∀ k : ℕ, k < h - 1 → (h - 1) + k * (h + 1) + h < h * h + 2 * (h - 1) := by
    intro k hk
    have hmul : (k + 1) * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hval_eq : ∀ x : Fin s,
      (if hx1 : x.val < h * h then
        (h - 1) + (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).1.val * (h + 1) +
          (colOrd (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).1
                  (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).2).val
      else if x.val < h * h + (h - 1) then
        (h - 1) + (x.val - h * h) * (h + 1) + h
      else if x.val < h * h + 2 * (h - 1) then
        x.val - (h * h + (h - 1))
      else x.val) = (mkFx s h hh hN π colOrd x).val := by
    intro x; unfold mkFx; split_ifs <;> rfl
  rw [← hval_eq i, ← hval_eq j] at hv
  by_cases hi1 : i.val < h * h
  · simp only [hi1, ↓reduceDIte] at hv
    set pi : Fin h × Fin h := (⟨i.val / h, Nat.div_lt_of_lt_mul hi1⟩, ⟨i.val % h, Nat.mod_lt _ (by omega)⟩)
    have hlt_i := hdata_lt (π pi).1 (π pi).2
    by_cases hj1 : j.val < h * h
    · simp only [hj1, ↓reduceDIte] at hv
      set pj : Fin h × Fin h := (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)
      have hsub : (π pi).1.val * (h + 1) + (colOrd (π pi).1 (π pi).2).val =
          (π pj).1.val * (h + 1) + (colOrd (π pj).1 (π pj).2).val := by omega
      have ho1 : (colOrd (π pi).1 (π pi).2).val < h + 1 := Nat.lt_succ_of_lt (colOrd _ _).isLt
      have ho2 : (colOrd (π pj).1 (π pj).2).val < h + 1 := Nat.lt_succ_of_lt (colOrd _ _).isLt
      have hc_eq : (π pi).1 = (π pj).1 := by
        ext
        have hd1 := congrArg (· / (h + 1)) hsub
        rw [Nat.mul_comm _ (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1,
            Nat.mul_comm _ (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho2] at hd1
        omega
      have hr_eq : (π pi).2 = (π pj).2 := by
        have hcol : (colOrd (π pj).1 (π pi).2).val = (colOrd (π pj).1 (π pj).2).val := by
          rw [hc_eq] at hsub; exact Nat.add_left_cancel hsub
        exact (colOrd (π pj).1).injective (Fin.ext hcol)
      have hp_eq : pi = pj := π.injective (Prod.ext hc_eq hr_eq)
      have hdiv : i.val / h = j.val / h := congrArg (fun x => x.1.val) hp_eq
      have hmod : i.val % h = j.val % h := congrArg (fun x => x.2.val) hp_eq
      ext
      rw [← Nat.div_add_mod i.val h, ← Nat.div_add_mod j.val h, hdiv, hmod]
    · simp only [hj1, ↓reduceDIte] at hv
      by_cases hj2 : j.val < h * h + (h - 1)
      · simp only [hj2, ↓reduceIte] at hv
        have hsub : (π pi).1.val * (h + 1) + (colOrd (π pi).1 (π pi).2).val = (j.val - h * h) * (h + 1) + h := by omega
        have hm := congrArg (· % (h + 1)) hsub
        have ho1 : (colOrd (π pi).1 (π pi).2).val < h := (colOrd _ _).isLt
        rw [Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
        omega
      · simp only [hj2, ↓reduceIte] at hv
        by_cases hj3 : j.val < h * h + 2 * (h - 1)
        · simp only [hj3, ↓reduceIte] at hv; omega
        · simp only [hj3, ↓reduceIte] at hv; omega
  · simp only [hi1, ↓reduceDIte] at hv
    by_cases hi2 : i.val < h * h + (h - 1)
    · simp only [hi2, ↓reduceIte] at hv
      have hlt_i := hnm_lt (i.val - h * h) (by omega)
      by_cases hj1 : j.val < h * h
      · simp only [hj1, ↓reduceDIte] at hv
        set pj : Fin h × Fin h := (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)
        have hsub : (i.val - h * h) * (h + 1) + h = (π pj).1.val * (h + 1) + (colOrd (π pj).1 (π pj).2).val := by omega
        have hm := congrArg (· % (h + 1)) hsub
        have ho2 : (colOrd (π pj).1 (π pj).2).val < h := (colOrd _ _).isLt
        rw [Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
        omega
      · simp only [hj1, ↓reduceDIte] at hv
        by_cases hj2 : j.val < h * h + (h - 1)
        · simp only [hj2, ↓reduceIte] at hv
          have hsub : (i.val - h * h) * (h + 1) = (j.val - h * h) * (h + 1) := by omega
          have hk : i.val - h * h = j.val - h * h := Nat.eq_of_mul_eq_mul_right (by omega) hsub
          ext; omega
        · simp only [hj2, ↓reduceIte] at hv
          by_cases hj3 : j.val < h * h + 2 * (h - 1)
          · simp only [hj3, ↓reduceIte] at hv; omega
          · simp only [hj3, ↓reduceIte] at hv; omega
    · simp only [hi2, ↓reduceIte] at hv
      by_cases hi3 : i.val < h * h + 2 * (h - 1)
      · simp only [hi3, ↓reduceIte] at hv
        by_cases hj1 : j.val < h * h
        · simp only [hj1, ↓reduceDIte] at hv; omega
        · simp only [hj1, ↓reduceDIte] at hv
          by_cases hj2 : j.val < h * h + (h - 1)
          · simp only [hj2, ↓reduceIte] at hv; omega
          · simp only [hj2, ↓reduceIte] at hv
            by_cases hj3 : j.val < h * h + 2 * (h - 1)
            · simp only [hj3, ↓reduceIte] at hv; ext; omega
            · simp only [hj3, ↓reduceIte] at hv; omega
      · simp only [hi3, ↓reduceIte] at hv
        by_cases hj1 : j.val < h * h
        · simp only [hj1, ↓reduceDIte] at hv
          have := hdata_lt (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).1
            (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).2
          omega
        · simp only [hj1, ↓reduceDIte] at hv
          by_cases hj2 : j.val < h * h + (h - 1)
          · simp only [hj2, ↓reduceIte] at hv
            have := hnm_lt (j.val - h * h) (by omega); omega
          · simp only [hj2, ↓reduceIte] at hv
            by_cases hj3 : j.val < h * h + 2 * (h - 1)
            · simp only [hj3, ↓reduceIte] at hv; omega
            · simp only [hj3, ↓reduceIte] at hv; exact Fin.ext hv

private def mkFy (s h : ℕ) (hh : 1 ≤ h) (hN : h * h + 2 * (h - 1) ≤ s)
    (π : Equiv.Perm (Fin h × Fin h)) (rowOrd : Fin h → Equiv.Perm (Fin h))
    (i : Fin s) : Fin s :=
  if hi : i.val < h * h then
    let p0 : Fin h × Fin h := (⟨i.val / h, Nat.div_lt_of_lt_mul hi⟩, ⟨i.val % h, Nat.mod_lt _ (by omega)⟩)
    let cr := π p0
    ⟨cr.2.val * (h + 1) + (rowOrd cr.2 cr.1).val, by
      have hr : cr.2.val ≤ h - 1 := by omega
      have ho : (rowOrd cr.2 cr.1).val ≤ h - 1 := by omega
      have hmul : cr.2.val * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ hr
      have hsq : (h - 1) * (h + 1) + 1 = h * h := by
        cases h with
        | zero => omega
        | succ m => simp; ring
      omega⟩
  else if hNm : i.val < h * h + (h - 1) then
    let k := i.val - h * h
    ⟨h * h + (h - 1) + k, by omega⟩
  else if hWm : i.val < h * h + 2 * (h - 1) then
    let k := i.val - (h * h + (h - 1))
    ⟨k * (h + 1) + h, by
      have hk : k + 1 ≤ h - 1 := by omega
      have hmul : (k + 1) * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ hk
      have hsq : (h - 1) * (h + 1) + 1 = h * h := by
        cases h with
        | zero => omega
        | succ m => simp; ring
      nlinarith⟩
  else
    i

private lemma mkFy_injective (s h : ℕ) (hh : 1 ≤ h) (hN : h * h + 2 * (h - 1) ≤ s)
    (π : Equiv.Perm (Fin h × Fin h)) (rowOrd : Fin h → Equiv.Perm (Fin h)) :
    Function.Injective (mkFy s h hh hN π rowOrd) := by
  intro i j hij
  have hv : (mkFy s h hh hN π rowOrd i).val = (mkFy s h hh hN π rowOrd j).val := congrArg Fin.val hij
  have hsq : (h - 1) * (h + 1) + 1 = h * h := by
    cases h with
    | zero => omega
    | succ m => simp; ring
  have hdata_lt : ∀ (c r : Fin h), r.val * (h + 1) + (rowOrd r c).val < h * h + (h - 1) := by
    intro c r
    have hmul : r.val * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    have ho := (rowOrd r c).isLt
    omega
  have hwm_lt : ∀ k : ℕ, k < h - 1 → k * (h + 1) + h < h * h + (h - 1) := by
    intro k hk
    have hmul : (k + 1) * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hval_eq : ∀ x : Fin s,
      (if hx1 : x.val < h * h then
        (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).2.val * (h + 1) +
          (rowOrd (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).2
                  (π (⟨x.val / h, Nat.div_lt_of_lt_mul hx1⟩, ⟨x.val % h, Nat.mod_lt _ (by omega)⟩)).1).val
      else if x.val < h * h + (h - 1) then
        h * h + (h - 1) + (x.val - h * h)
      else if x.val < h * h + 2 * (h - 1) then
        (x.val - (h * h + (h - 1))) * (h + 1) + h
      else x.val) = (mkFy s h hh hN π rowOrd x).val := by
    intro x; unfold mkFy; split_ifs <;> rfl
  rw [← hval_eq i, ← hval_eq j] at hv
  by_cases hi1 : i.val < h * h
  · simp only [hi1, ↓reduceDIte] at hv
    set pi : Fin h × Fin h := (⟨i.val / h, Nat.div_lt_of_lt_mul hi1⟩, ⟨i.val % h, Nat.mod_lt _ (by omega)⟩)
    have hlt_i := hdata_lt (π pi).1 (π pi).2
    by_cases hj1 : j.val < h * h
    · simp only [hj1, ↓reduceDIte] at hv
      set pj : Fin h × Fin h := (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)
      have ho1 : (rowOrd (π pi).2 (π pi).1).val < h + 1 := Nat.lt_succ_of_lt (rowOrd _ _).isLt
      have ho2 : (rowOrd (π pj).2 (π pj).1).val < h + 1 := Nat.lt_succ_of_lt (rowOrd _ _).isLt
      have hr_eq : (π pi).2 = (π pj).2 := by
        ext
        have hd1 := congrArg (· / (h + 1)) hv
        rw [Nat.mul_comm _ (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho1,
            Nat.mul_comm _ (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho2] at hd1
        omega
      have hc_eq : (π pi).1 = (π pj).1 := by
        have hrow : (rowOrd (π pj).2 (π pi).1).val = (rowOrd (π pj).2 (π pj).1).val := by
          rw [hr_eq] at hv; exact Nat.add_left_cancel hv
        exact (rowOrd (π pj).2).injective (Fin.ext hrow)
      have hp_eq : pi = pj := π.injective (Prod.ext hc_eq hr_eq)
      have hdiv : i.val / h = j.val / h := congrArg (fun x => x.1.val) hp_eq
      have hmod : i.val % h = j.val % h := congrArg (fun x => x.2.val) hp_eq
      ext
      rw [← Nat.div_add_mod i.val h, ← Nat.div_add_mod j.val h, hdiv, hmod]
    · simp only [hj1, ↓reduceDIte] at hv
      by_cases hj2 : j.val < h * h + (h - 1)
      · simp only [hj2, ↓reduceIte] at hv; omega
      · simp only [hj2, ↓reduceIte] at hv
        by_cases hj3 : j.val < h * h + 2 * (h - 1)
        · simp only [hj3, ↓reduceIte] at hv
          have hm := congrArg (· % (h + 1)) hv
          have ho1 : (rowOrd (π pi).2 (π pi).1).val < h := (rowOrd _ _).isLt
          rw [Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
              Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
          omega
        · simp only [hj3, ↓reduceIte] at hv; omega
  · simp only [hi1, ↓reduceDIte] at hv
    by_cases hi2 : i.val < h * h + (h - 1)
    · simp only [hi2, ↓reduceIte] at hv
      by_cases hj1 : j.val < h * h
      · simp only [hj1, ↓reduceDIte] at hv
        have := hdata_lt (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).1
          (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).2
        omega
      · simp only [hj1, ↓reduceDIte] at hv
        by_cases hj2 : j.val < h * h + (h - 1)
        · simp only [hj2, ↓reduceIte] at hv; ext; omega
        · simp only [hj2, ↓reduceIte] at hv
          by_cases hj3 : j.val < h * h + 2 * (h - 1)
          · simp only [hj3, ↓reduceIte] at hv
            have := hwm_lt (j.val - (h * h + (h - 1))) (by omega); omega
          · simp only [hj3, ↓reduceIte] at hv; omega
    · simp only [hi2, ↓reduceIte] at hv
      by_cases hi3 : i.val < h * h + 2 * (h - 1)
      · simp only [hi3, ↓reduceIte] at hv
        have hlt_i := hwm_lt (i.val - (h * h + (h - 1))) (by omega)
        by_cases hj1 : j.val < h * h
        · simp only [hj1, ↓reduceDIte] at hv
          set pj : Fin h × Fin h := (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)
          have hm := congrArg (· % (h + 1)) hv
          have ho2 : (rowOrd (π pj).2 (π pj).1).val < h := (rowOrd _ _).isLt
          rw [Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
              Nat.mul_comm _ (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
          omega
        · simp only [hj1, ↓reduceDIte] at hv
          by_cases hj2 : j.val < h * h + (h - 1)
          · simp only [hj2, ↓reduceIte] at hv; omega
          · simp only [hj2, ↓reduceIte] at hv
            by_cases hj3 : j.val < h * h + 2 * (h - 1)
            · simp only [hj3, ↓reduceIte] at hv
              have hsub : (i.val - (h * h + (h - 1))) * (h + 1) = (j.val - (h * h + (h - 1))) * (h + 1) := by omega
              have hk : i.val - (h * h + (h - 1)) = j.val - (h * h + (h - 1)) := Nat.eq_of_mul_eq_mul_right (by omega) hsub
              ext; omega
            · simp only [hj3, ↓reduceIte] at hv; omega
      · simp only [hi3, ↓reduceIte] at hv
        by_cases hj1 : j.val < h * h
        · simp only [hj1, ↓reduceDIte] at hv
          have := hdata_lt (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).1
            (π (⟨j.val / h, Nat.div_lt_of_lt_mul hj1⟩, ⟨j.val % h, Nat.mod_lt _ (by omega)⟩)).2
          omega
        · simp only [hj1, ↓reduceDIte] at hv
          by_cases hj2 : j.val < h * h + (h - 1)
          · simp only [hj2, ↓reduceIte] at hv; omega
          · simp only [hj2, ↓reduceIte] at hv
            by_cases hj3 : j.val < h * h + 2 * (h - 1)
            · simp only [hj3, ↓reduceIte] at hv
              have := hwm_lt (j.val - (h * h + (h - 1))) (by omega); omega
            · simp only [hj3, ↓reduceIte] at hv; exact Fin.ext hv

private noncomputable def mkPlacement (s h : ℕ) (hh : 1 ≤ h) (hN : h * h + 2 * (h - 1) ≤ s)
    (θ : Equiv.Perm (Fin h × Fin h) × (Fin h → Equiv.Perm (Fin h)) × (Fin h → Equiv.Perm (Fin h))) :
    Equiv.Perm (Fin s) × Equiv.Perm (Fin s) :=
  (Equiv.ofBijective (mkFx s h hh hN θ.1 θ.2.1) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mkFx_injective s h hh hN θ.1 θ.2.1, rfl⟩),
   Equiv.ofBijective (mkFy s h hh hN θ.1 θ.2.2) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mkFy_injective s h hh hN θ.1 θ.2.2, rfl⟩))

lemma main_proof_2343 (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    [DecidableEq (Set (Fin s → ℤ))] :
    let J := Fin s
    let P := (Equiv.Perm J) × (Equiv.Perm J)
    let W := J → ℤ
    let relations := (Finset.univ : Finset P).image (fun a => ({z : W | answers3 s b l a z} : Set W))
    relations.card ≤ (Nat.factorial s) ^ 2 ∧ ∀ h : ℕ,
      1 ≤ h → h ^ 2 + 2 * (h - 1) ≤ s →
      Nat.factorial (h ^ 2) * (Nat.factorial h) ^ (2 * h) ≤ relations.card := by
  intro J P W relations
  constructor
  · calc relations.card
        ≤ (Finset.univ : Finset P).card := Finset.card_image_le
      _ = Fintype.card (Equiv.Perm J) * Fintype.card (Equiv.Perm J) := by
          rw [Finset.card_univ, Fintype.card_prod]
      _ = (Nat.factorial s) ^ 2 := by
          rw [Fintype.card_perm, Fintype.card_fin]; ring
  · intro h hh hbound
    have hN : h * h + 2 * (h - 1) ≤ s := by
      have : h ^ 2 = h * h := sq h
      omega
    let Param := Equiv.Perm (Fin h × Fin h) × (Fin h → Equiv.Perm (Fin h)) × (Fin h → Equiv.Perm (Fin h))
    let relOf : Param → Set W := fun θ => {z : W | answers3 s b l (mkPlacement s h hh hN θ) z}
    have hinj : Function.Injective relOf := by
      intro θ₁ θ₂ heq
      rcases θ₁ with ⟨π₁, col₁, row₁⟩
      rcases θ₂ with ⟨π₂, col₂, row₂⟩
      have hnw : ∀ u v : Fin s, u ≠ v →
          (((mkFx s h hh hN π₁ col₁ u).val < (mkFx s h hh hN π₁ col₁ v).val ∧
            (mkFy s h hh hN π₁ row₁ v).val < (mkFy s h hh hN π₁ row₁ u).val) ↔
           ((mkFx s h hh hN π₂ col₂ u).val < (mkFx s h hh hN π₂ col₂ v).val ∧
            (mkFy s h hh hN π₂ row₂ v).val < (mkFy s h hh hN π₂ row₂ u).val)) := by
        intro u v huv
        have hmem : answers3 s b l (mkPlacement s h hh hN (π₁, col₁, row₁)) (deltaW v u) ↔
            answers3 s b l (mkPlacement s h hh hN (π₂, col₂, row₂)) (deltaW v u) := by
          have h0 : deltaW v u ∈ relOf (π₁, col₁, row₁) ↔ deltaW v u ∈ relOf (π₂, col₂, row₂) := by rw [heq]
          exact h0
        rw [answers3_deltaW_iff s b l hs hb hl _ u v huv,
            answers3_deltaW_iff s b l hs hb hl _ u v huv] at hmem
        exact hmem
      have hsq : (h - 1) * (h + 1) + 1 = h * h := by
        cases h with
        | zero => omega
        | succ m => simp; ring
      let dataIdx : Fin h × Fin h → Fin s := fun p0 =>
        ⟨p0.1.val * h + p0.2.val, by
          have h1 : (p0.1.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h p0.1.isLt
          have h2 := p0.2.isLt
          nlinarith⟩
      have hdata_lt_hh : ∀ p0 : Fin h × Fin h, (dataIdx p0).val < h * h := fun p0 => by
        have h1 : (p0.1.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h p0.1.isLt
        have h2 := p0.2.isLt
        dsimp only [dataIdx]; nlinarith
      have hdata_p0 : ∀ p0 : Fin h × Fin h,
          ((⟨(dataIdx p0).val / h, Nat.div_lt_of_lt_mul (hdata_lt_hh p0)⟩ : Fin h),
           (⟨(dataIdx p0).val % h, Nat.mod_lt _ (by omega)⟩ : Fin h)) = p0 := by
        intro p0
        ext
        · dsimp only [dataIdx]
          rw [Nat.mul_comm p0.1.val h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p0.2.isLt, add_zero]
        · dsimp only [dataIdx]
          rw [Nat.mul_comm p0.1.val h, Nat.mul_add_mod, Nat.mod_eq_of_lt p0.2.isLt]
      have hfx_data : ∀ π col (p0 : Fin h × Fin h),
          (mkFx s h hh hN π col (dataIdx p0)).val =
            (h - 1) + (π p0).1.val * (h + 1) + (col (π p0).1 (π p0).2).val := by
        intro π col p0
        unfold mkFx
        rw [dif_pos (hdata_lt_hh p0)]
        dsimp only
        rw [hdata_p0 p0]
      have hfy_data : ∀ π row (p0 : Fin h × Fin h),
          (mkFy s h hh hN π row (dataIdx p0)).val =
            (π p0).2.val * (h + 1) + (row (π p0).2 (π p0).1).val := by
        intro π row p0
        unfold mkFy
        rw [dif_pos (hdata_lt_hh p0)]
        dsimp only
        rw [hdata_p0 p0]
      have hfy_data_lt : ∀ π row (p0 : Fin h × Fin h),
          (mkFy s h hh hN π row (dataIdx p0)).val < h * h + (h - 1) := by
        intro π row p0
        rw [hfy_data]
        have hmul : (π p0).2.val * (h + 1) ≤ (h - 1) * (h + 1) := Nat.mul_le_mul_right _ (by omega)
        have ho := (row (π p0).2 (π p0).1).isLt
        omega

      have hpi : π₁ = π₂ := by
        ext p0
        ·
          by_contra hne
          let k := min (π₁ p0).1.val (π₂ p0).1.val
          have hk : k < h - 1 := by
            have h1 := (π₁ p0).1.isLt
            have h2 := (π₂ p0).1.isLt
            omega
          let mn : Fin s := ⟨h * h + k, by omega⟩
          have hne_m : mn ≠ dataIdx p0 := by
            intro he
            have h1 : h * h + k = (dataIdx p0).val := congrArg Fin.val he
            have h2 := hdata_lt_hh p0
            omega
          have hfx_mn : ∀ π col, (mkFx s h hh hN π col mn).val = (h - 1) + k * (h + 1) + h := by
            intro π col; unfold mkFx
            rw [dif_neg (by dsimp only [mn]; omega), dif_pos (by dsimp only [mn]; omega)]
            simp [mn]
          have hfy_mn : ∀ π row, (mkFy s h hh hN π row mn).val = h * h + (h - 1) + k := by
            intro π row; unfold mkFy
            rw [dif_neg (by dsimp only [mn]; omega), dif_pos (by dsimp only [mn]; omega)]
            simp [mn]
          have hiff := hnw mn (dataIdx p0) hne_m
          rw [hfx_mn, hfx_mn, hfx_data, hfx_data, hfy_mn, hfy_mn] at hiff
          have hy1 : (mkFy s h hh hN π₁ row₁ (dataIdx p0)).val < h * h + (h - 1) + k :=
            lt_of_lt_of_le (hfy_data_lt π₁ row₁ p0) (Nat.le_add_right _ _)
          have hy2 : (mkFy s h hh hN π₂ row₂ (dataIdx p0)).val < h * h + (h - 1) + k :=
            lt_of_lt_of_le (hfy_data_lt π₂ row₂ p0) (Nat.le_add_right _ _)
          have ho1 := (col₁ (π₁ p0).1 (π₁ p0).2).isLt
          have ho2 := (col₂ (π₂ p0).1 (π₂ p0).2).isLt
          have hc1 : ((h - 1) + k * (h + 1) + h < (h - 1) + (π₁ p0).1.val * (h + 1) + (col₁ (π₁ p0).1 (π₁ p0).2).val) ↔
              k < (π₁ p0).1.val := by
            constructor
            · intro hlt; by_contra hge; push_neg at hge
              have : (π₁ p0).1.val * (h + 1) ≤ k * (h + 1) := Nat.mul_le_mul_right _ hge; omega
            · intro hlt
              have : (k + 1) * (h + 1) ≤ (π₁ p0).1.val * (h + 1) := Nat.mul_le_mul_right _ hlt; nlinarith
          have hc2 : ((h - 1) + k * (h + 1) + h < (h - 1) + (π₂ p0).1.val * (h + 1) + (col₂ (π₂ p0).1 (π₂ p0).2).val) ↔
              k < (π₂ p0).1.val := by
            constructor
            · intro hlt; by_contra hge; push_neg at hge
              have : (π₂ p0).1.val * (h + 1) ≤ k * (h + 1) := Nat.mul_le_mul_right _ hge; omega
            · intro hlt
              have : (k + 1) * (h + 1) ≤ (π₂ p0).1.val * (h + 1) := Nat.mul_le_mul_right _ hlt; nlinarith
          simp only [hy1, hy2, and_true, hc1, hc2] at hiff
          omega
        ·
          by_contra hne
          let k := min (π₁ p0).2.val (π₂ p0).2.val
          have hk : k < h - 1 := by
            have h1 := (π₁ p0).2.isLt
            have h2 := (π₂ p0).2.isLt
            omega
          let mw : Fin s := ⟨h * h + (h - 1) + k, by omega⟩
          have hne_m : mw ≠ dataIdx p0 := by
            intro he
            have h1 : h * h + (h - 1) + k = (dataIdx p0).val := congrArg Fin.val he
            have h2 := hdata_lt_hh p0
            omega
          have hfx_mw : ∀ π col, (mkFx s h hh hN π col mw).val = k := by
            intro π col; unfold mkFx
            rw [dif_neg (by dsimp only [mw]; omega), dif_neg (by dsimp only [mw]; omega),
                dif_pos (by dsimp only [mw]; omega)]
            simp [mw]
          have hfy_mw : ∀ π row, (mkFy s h hh hN π row mw).val = k * (h + 1) + h := by
            intro π row; unfold mkFy
            rw [dif_neg (by dsimp only [mw]; omega), dif_neg (by dsimp only [mw]; omega),
                dif_pos (by dsimp only [mw]; omega)]
            simp [mw]
          have hiff := hnw mw (dataIdx p0) hne_m
          rw [hfx_mw, hfx_mw, hfx_data, hfx_data, hfy_mw, hfy_mw, hfy_data, hfy_data] at hiff
          have hx1 : k < (h - 1) + (π₁ p0).1.val * (h + 1) + (col₁ (π₁ p0).1 (π₁ p0).2).val := by omega
          have hx2 : k < (h - 1) + (π₂ p0).1.val * (h + 1) + (col₂ (π₂ p0).1 (π₂ p0).2).val := by omega
          have ho1 := (row₁ (π₁ p0).2 (π₁ p0).1).isLt
          have ho2 := (row₂ (π₂ p0).2 (π₂ p0).1).isLt
          have hr1 : ((π₁ p0).2.val * (h + 1) + (row₁ (π₁ p0).2 (π₁ p0).1).val < k * (h + 1) + h) ↔
              (π₁ p0).2.val ≤ k := by
            constructor
            · intro hlt; by_contra hgt; push_neg at hgt
              have : (k + 1) * (h + 1) ≤ (π₁ p0).2.val * (h + 1) := Nat.mul_le_mul_right _ hgt; nlinarith
            · intro hle
              have : (π₁ p0).2.val * (h + 1) ≤ k * (h + 1) := Nat.mul_le_mul_right _ hle; omega
          have hr2 : ((π₂ p0).2.val * (h + 1) + (row₂ (π₂ p0).2 (π₂ p0).1).val < k * (h + 1) + h) ↔
              (π₂ p0).2.val ≤ k := by
            constructor
            · intro hlt; by_contra hgt; push_neg at hgt
              have : (k + 1) * (h + 1) ≤ (π₂ p0).2.val * (h + 1) := Nat.mul_le_mul_right _ hgt; nlinarith
            · intro hle
              have : (π₂ p0).2.val * (h + 1) ≤ k * (h + 1) := Nat.mul_le_mul_right _ hle; omega
          simp only [hx1, hx2, true_and, hr1, hr2] at hiff
          omega
      subst hpi

      have hcol : col₁ = col₂ := by
        funext c
        apply perm_eq_of_lt_iff
        have hlt_ord : ∀ r1 r2 : Fin h, r1.val < r2.val →
            ((col₁ c r2).val < (col₁ c r1).val ↔ (col₂ c r2).val < (col₂ c r1).val) := by
          intro r1 r2 hr12
          let d1 := dataIdx (π₁.symm (c, r1))
          let d2 := dataIdx (π₁.symm (c, r2))
          have hne_d : d2 ≠ d1 := by
            intro hd
            have h1 := hdata_p0 (π₁.symm (c, r1))
            have h2 := hdata_p0 (π₁.symm (c, r2))
            have hval : (dataIdx (π₁.symm (c, r2))).val = (dataIdx (π₁.symm (c, r1))).val := congrArg Fin.val hd
            have hp : π₁.symm (c, r2) = π₁.symm (c, r1) := by
              rw [← h2, ← h1]; simp [hval]
            have hcr := π₁.symm.injective hp
            have hr := congrArg (fun x => x.2.val) hcr
            dsimp only at hr
            omega
          have hiff := hnw d2 d1 hne_d
          dsimp only [d1, d2] at hiff
          rw [hfx_data, hfx_data, hfx_data, hfx_data, hfy_data, hfy_data, hfy_data, hfy_data,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hiff
          have hy_lt : ∀ row : Fin h → Equiv.Perm (Fin h),
              r1.val * (h + 1) + (row r1 c).val < r2.val * (h + 1) + (row r2 c).val := by
            intro row
            have hm : (r1.val + 1) * (h + 1) ≤ r2.val * (h + 1) := Nat.mul_le_mul_right _ hr12
            have ho := (row r1 c).isLt
            nlinarith
          simp only [hy_lt row₁, hy_lt row₂, and_true] at hiff
          have heq1 : ((h - 1) + c.val * (h + 1) + (col₁ c r2).val < (h - 1) + c.val * (h + 1) + (col₁ c r1).val) ↔
              (col₁ c r2).val < (col₁ c r1).val := by omega
          have heq2 : ((h - 1) + c.val * (h + 1) + (col₂ c r2).val < (h - 1) + c.val * (h + 1) + (col₂ c r1).val) ↔
              (col₂ c r2).val < (col₂ c r1).val := by omega
          rw [heq1, heq2] at hiff
          exact hiff
        intro r1 r2
        rcases lt_trichotomy r1.val r2.val with hlt | heq | hgt
        · have h1 := hlt_ord r1 r2 hlt
          have hne1 : (col₁ c r1).val ≠ (col₁ c r2).val := fun e => by
            have := (col₁ c).injective (Fin.ext e); omega
          have hne2 : (col₂ c r1).val ≠ (col₂ c r2).val := fun e => by
            have := (col₂ c).injective (Fin.ext e); omega
          omega
        · have : r1 = r2 := Fin.ext heq; subst this; simp
        · exact hlt_ord r2 r1 hgt

      have hrow : row₁ = row₂ := by
        funext r
        apply perm_eq_of_lt_iff
        have hlt_ord : ∀ c1 c2 : Fin h, c1.val < c2.val →
            ((row₁ r c2).val < (row₁ r c1).val ↔ (row₂ r c2).val < (row₂ r c1).val) := by
          intro c1 c2 hc12
          let d1 := dataIdx (π₁.symm (c1, r))
          let d2 := dataIdx (π₁.symm (c2, r))
          have hne_d : d1 ≠ d2 := by
            intro hd
            have h1 := hdata_p0 (π₁.symm (c1, r))
            have h2 := hdata_p0 (π₁.symm (c2, r))
            have hval : (dataIdx (π₁.symm (c1, r))).val = (dataIdx (π₁.symm (c2, r))).val := congrArg Fin.val hd
            have hp : π₁.symm (c1, r) = π₁.symm (c2, r) := by
              rw [← h1, ← h2]; simp [hval]
            have hcr := π₁.symm.injective hp
            have hc := congrArg (fun x => x.1.val) hcr
            dsimp only at hc
            omega
          have hiff := hnw d1 d2 hne_d
          dsimp only [d1, d2] at hiff
          rw [hfx_data, hfx_data, hfx_data, hfx_data, hfy_data, hfy_data, hfy_data, hfy_data,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hiff
          have hx_lt : ∀ col : Fin h → Equiv.Perm (Fin h),
              (h - 1) + c1.val * (h + 1) + (col c1 r).val < (h - 1) + c2.val * (h + 1) + (col c2 r).val := by
            intro col
            have hm : (c1.val + 1) * (h + 1) ≤ c2.val * (h + 1) := Nat.mul_le_mul_right _ hc12
            have ho := (col c1 r).isLt
            nlinarith
          simp only [hx_lt col₁, hx_lt col₂, true_and] at hiff
          have heq1 : (r.val * (h + 1) + (row₁ r c2).val < r.val * (h + 1) + (row₁ r c1).val) ↔
              (row₁ r c2).val < (row₁ r c1).val := by omega
          have heq2 : (r.val * (h + 1) + (row₂ r c2).val < r.val * (h + 1) + (row₂ r c1).val) ↔
              (row₂ r c2).val < (row₂ r c1).val := by omega
          rw [heq1, heq2] at hiff
          exact hiff
        intro c1 c2
        rcases lt_trichotomy c1.val c2.val with hlt | heq | hgt
        · have h1 := hlt_ord c1 c2 hlt
          have hne1 : (row₁ r c1).val ≠ (row₁ r c2).val := fun e => by
            have := (row₁ r).injective (Fin.ext e); omega
          have hne2 : (row₂ r c1).val ≠ (row₂ r c2).val := fun e => by
            have := (row₂ r).injective (Fin.ext e); omega
          omega
        · have : c1 = c2 := Fin.ext heq; subst this; simp
        · exact hlt_ord c2 c1 hgt
      subst hcol; subst hrow; rfl
    have hsub : (Finset.univ : Finset Param).image relOf ⊆ relations := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨θ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨mkPlacement s h hh hN θ, Finset.mem_univ _, rfl⟩
    have hcard_param : Fintype.card Param = Nat.factorial (h ^ 2) * (Nat.factorial h) ^ (2 * h) := by
      dsimp only [Param]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
      rw [show h ^ 2 = h * h from sq h, show 2 * h = h + h from by omega, pow_add]
    calc Nat.factorial (h ^ 2) * (Nat.factorial h) ^ (2 * h)
        = (Finset.univ : Finset Param).card := by rw [Finset.card_univ, hcard_param]
      _ = ((Finset.univ : Finset Param).image relOf).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ relations.card := Finset.card_le_card hsub

lemma ite_nat_cl (x y : ℕ) (a b : ℤ) :
    @ite ℤ (x = y) (Classical.propDecidable _) a b = if x = y then a else b := by
  congr

lemma ite_fin_cl {s : ℕ} (x y : Fin s) (a b : ℤ) :
    @ite ℤ (x = y) (Classical.propDecidable _) a b = if x = y then a else b := by
  congr

lemma image_card_congr {α β : Type*} {f1 f2 : Fintype α} {d1 d2 : DecidableEq β} {g1 g2 : α → β}
    (hg : g1 = g2) :
    (@Finset.image α β d1 g1 (@Finset.univ α f1)).card =
    (@Finset.image α β d2 g2 (@Finset.univ α f2)).card := by
  subst hg
  have hf : f1 = f2 := Subsingleton.elim f1 f2
  have hd : d1 = d2 := Subsingleton.elim d1 d2
  subst hf; subst hd; rfl

end PEqualNP.Outside.L_lib_2343_aux

theorem PEqualNP.Outside.L_lib_2343 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 2 ≤ s → 0 < b → 2 ≤ l →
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
  let J := Fin s
  let P := (Equiv.Perm J) × (Equiv.Perm J)
  let W := J → ℤ
  let answers := fun (a : P) (z : W) =>
    fits (fun h => if a.2 (a.1.symm h.1) = h.2 then z (a.1.symm h.1) else 0)
  let relations := (Finset.univ : Finset P).image (fun a => ({z : W | answers a z} : Set W))
  relations.card ≤ (Nat.factorial s)^2 ∧ ∀ h : ℕ,
    1 ≤ h → h^2 + 2*(h-1) ≤ s →
    Nat.factorial (h^2) * (Nat.factorial h)^(2*h) ≤ relations.card) := by
  dsimp only
  intro s b l hs hb hl
  have hres := @PEqualNP.Outside.L_lib_2343_aux.main_proof_2343 s b l hs hb hl (fun x y => Classical.propDecidable (x = y))
  dsimp only at hres
  have hans_eq : ∀ (a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (z : Fin s → ℤ),
      (∃ f : ℕ → ℕ → Fin 3,
        (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
          (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b → f x y ≠ f (x + 1) y) ∧
          (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b → f x y ≠ f x (y + 1))) ∧
        (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, x = 0 ∨ x = s * (b + l) + b ∨ y = 0 ∨ y = s * (b + l) + b →
          (f x y).val = (x + y) % 3) ∧
        ∀ i : Fin s × Fin s,
          (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + j) (i.2.val * (b + l) + b)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + j + 1) (i.2.val * (b + l) + b)).val) (Classical.propDecidable _) 1 (-1)) +
          (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + j)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)) -
          (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + j) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + j + 1) (i.2.val * (b + l) + b + l)).val) (Classical.propDecidable _) 1 (-1)) -
          (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + j)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)) =
          6 * @ite ℤ (a.2 (a.1.symm i.1) = i.2) (Classical.propDecidable _) (z (a.1.symm i.1)) 0) ↔
      PEqualNP.Outside.L_lib_2343_aux.answers3 s b l a z := by
    intro a z
    unfold PEqualNP.Outside.L_lib_2343_aux.answers3 PEqualNP.Outside.L_lib_2343_aux.fits3
      PEqualNP.Outside.L_lib_2343_aux.around3 PEqualNP.Outside.L_lib_2343_aux.hx3
      PEqualNP.Outside.L_lib_2343_aux.vy3 PEqualNP.Outside.L_lib_2343_aux.step3
    simp only [PEqualNP.Outside.L_lib_2343_aux.ite_nat_cl, PEqualNP.Outside.L_lib_2343_aux.ite_fin_cl]
  have hset_eq : (fun a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) =>
      ({z : Fin s → ℤ |
        ∃ f : ℕ → ℕ → Fin 3,
          (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
            (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b → f x y ≠ f (x + 1) y) ∧
            (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b → f x y ≠ f x (y + 1))) ∧
          (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, x = 0 ∨ x = s * (b + l) + b ∨ y = 0 ∨ y = s * (b + l) + b →
            (f x y).val = (x + y) % 3) ∧
          ∀ i : Fin s × Fin s,
            (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + j) (i.2.val * (b + l) + b)).val + 1) % 3 =
              (f (i.1.val * (b + l) + b + j + 1) (i.2.val * (b + l) + b)).val) (Classical.propDecidable _) 1 (-1)) +
            (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + j)).val + 1) % 3 =
              (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)) -
            (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b + j) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
              (f (i.1.val * (b + l) + b + j + 1) (i.2.val * (b + l) + b + l)).val) (Classical.propDecidable _) 1 (-1)) -
            (∑ j ∈ Finset.range l, @ite ℤ (((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + j)).val + 1) % 3 =
              (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + j + 1)).val) (Classical.propDecidable _) 1 (-1)) =
            6 * @ite ℤ (a.2 (a.1.symm i.1) = i.2) (Classical.propDecidable _) (z (a.1.symm i.1)) 0} : Set (Fin s → ℤ))) =
      (fun a : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) => ({z : Fin s → ℤ | PEqualNP.Outside.L_lib_2343_aux.answers3 s b l a z} : Set (Fin s → ℤ))) := by
    funext a; ext z; exact hans_eq a z
  refine ⟨(PEqualNP.Outside.L_lib_2343_aux.image_card_congr hset_eq).trans_le hres.1, fun h hh hb' => ?_⟩
  exact (hres.2 h hh hb').trans_eq (PEqualNP.Outside.L_lib_2343_aux.image_card_congr hset_eq).symm
