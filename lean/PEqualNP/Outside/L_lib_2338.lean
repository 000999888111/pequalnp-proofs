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

namespace PEqualNP.Outside.L_lib_2338_aux

namespace M2130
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
end M2130

namespace M2337
private lemma fin4_no_cover :
    ∀ f : Fin 4 → Fin 4, (∀ p, f p ≠ p) → ∃ p r : Fin 4, p ≠ r ∧ f p ≠ r ∧ f r ≠ p := by
  intro f hf
  by_contra h
  have hcov : ∀ p r : Fin 4, p ≠ r → f p = r ∨ f r = p := by
    intro p r hne
    by_cases h1 : f p = r
    · exact Or.inl h1
    · by_cases h2 : f r = p
      · exact Or.inr h2
      · exact (h ⟨p, r, hne, h1, h2⟩).elim
  have h01 := hcov 0 1 (by decide)
  have h02 := hcov 0 2 (by decide)
  have h03 := hcov 0 3 (by decide)
  have h12 := hcov 1 2 (by decide)
  have h13 := hcov 1 3 (by decide)
  have h23 := hcov 2 3 (by decide)
  rcases h01 with h1 | h1 <;> rcases h02 with h2 | h2 <;> rcases h03 with h3 | h3 <;>
    rcases h12 with h4 | h4 <;> rcases h13 with h5 | h5 <;> rcases h23 with h6 | h6 <;>
    simp_all

lemma forward_criterion (n K : Nat) (hn : 4 ≤ n) (R : Finset (Fin n))
    (m : Fin n → Nat)
    (N : Nat) (bound : Fin N → Fin N → Option Int)
    (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → Int)
    (hm_pos : ∀ i, 0 < m i)
    (hm_one : ∀ i, i ∉ R → m i = 1)
    (henc : ∀ z : Fin n → Int,
      ((∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)) ↔
      ∃ H : Fin N → Int,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) :
    K = 0 ∨ n < 2 * (K + 1) ∨ (Finset.univ \ R).card ≤ 3 := by
  by_contra hnot
  have hK_ne : K ≠ 0 := fun h => hnot (Or.inl h)
  have h2K_le : 2 * (K + 1) ≤ n := by
    by_contra h; exact hnot (Or.inr (Or.inl (by omega)))
  have hS_gt : 3 < (Finset.univ \ R).card := by
    by_contra h; exact hnot (Or.inr (Or.inr (by omega)))
  have hK_pos : 1 ≤ K := by omega
  let S : Finset (Fin n) := Finset.univ \ R
  have hS_ge4 : 4 ≤ S.card := by dsimp [S]; omega
  obtain ⟨T4, hT4_sub, hT4_card⟩ := Finset.exists_subset_card_eq hS_ge4
  have he4 : Fintype.card T4 = 4 := by simpa using hT4_card
  let e4 : Fin 4 ≃ T4 := (Fintype.equivFinOfCardEq he4).symm
  let a : Fin 4 → Fin n := fun r => (e4 r).val
  have ha_inj : Function.Injective a := fun r₁ r₂ h => e4.injective (Subtype.ext h)
  have ha_mem_T4 : ∀ r, a r ∈ T4 := fun r => (e4 r).property
  have ha_not_R : ∀ r, a r ∉ R := fun r => (Finset.mem_sdiff.mp (hT4_sub (ha_mem_T4 r))).2
  have ha_m1 : ∀ r, m (a r) = 1 := fun r => hm_one (a r) (ha_not_R r)
  let Rest : Finset (Fin n) := Finset.univ \ T4
  have hRest_card : Rest.card = n - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T4), Finset.card_univ, Fintype.card_fin, hT4_card]
  have hKm1_le1 : K - 1 ≤ Rest.card := by omega
  obtain ⟨Apos, hApos_sub, hApos_card⟩ := Finset.exists_subset_card_eq hKm1_le1
  have hKm1_le2 : K - 1 ≤ (Rest \ Apos).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hApos_sub, hApos_card]; omega
  obtain ⟨Aneg, hAneg_sub, hAneg_card⟩ := Finset.exists_subset_card_eq hKm1_le2
  have hAneg_sub_Rest : Aneg ⊆ Rest := Finset.Subset.trans hAneg_sub Finset.sdiff_subset
  have hApos_disj_Aneg : Disjoint Apos Aneg := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp (hAneg_sub hx')).2 hx
  have hApos_not_a : ∀ r, a r ∉ Apos := fun r h => (Finset.mem_sdiff.mp (hApos_sub h)).2 (ha_mem_T4 r)
  have hAneg_not_a : ∀ r, a r ∉ Aneg := fun r h => (Finset.mem_sdiff.mp (hAneg_sub_Rest h)).2 (ha_mem_T4 r)
  let bg : Fin n → Int := fun i => if i ∈ Apos then 1 else if i ∈ Aneg then -1 else 0
  let mkZ : (Fin 4 → Int) → (Fin n → Int) := fun x i =>
    if h : i ∈ T4 then x (e4.symm ⟨i, h⟩) else bg i
  have hmkZ_a : ∀ x r, mkZ x (a r) = x r := by
    intro x r
    dsimp [mkZ]
    rw [dif_pos (ha_mem_T4 r)]
    have : (⟨a r, ha_mem_T4 r⟩ : T4) = e4 r := rfl
    rw [this, Equiv.symm_apply_apply]
  have hmkZ_out : ∀ x i, i ∉ T4 → mkZ x i = bg i := by
    intro x i hi
    dsimp [mkZ]
    rw [dif_neg hi]
  have hbg_sum : ∑ i ∈ Rest, bg i = 0 := by
    have h1 : ∑ i ∈ Rest, bg i = ∑ i ∈ Apos, bg i + ∑ i ∈ Rest \ Apos, bg i :=
      (Finset.sum_sdiff hApos_sub).symm.trans (add_comm _ _)
    have h2 : ∑ i ∈ Rest \ Apos, bg i = ∑ i ∈ Aneg, bg i + ∑ i ∈ (Rest \ Apos) \ Aneg, bg i :=
      (Finset.sum_sdiff hAneg_sub).symm.trans (add_comm _ _)
    have hp : ∑ i ∈ Apos, bg i = (Apos.card : Int) := by
      have : ∑ i ∈ Apos, bg i = ∑ _i ∈ Apos, (1 : Int) := Finset.sum_congr rfl (fun i hi => by simp [bg, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hn' : ∑ i ∈ Aneg, bg i = -(Aneg.card : Int) := by
      have : ∑ i ∈ Aneg, bg i = ∑ _i ∈ Aneg, (-1 : Int) := Finset.sum_congr rfl (fun i hi => by
        have hnp : i ∉ Apos := Finset.disjoint_right.mp hApos_disj_Aneg hi
        simp [bg, hnp, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul]; ring
    have hz : ∑ i ∈ (Rest \ Apos) \ Aneg, bg i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h1' := Finset.mem_sdiff.mp hi
      have h2' := Finset.mem_sdiff.mp h1'.1
      simp [bg, h2'.2, h1'.2]
    rw [h1, h2, hp, hn', hz, hApos_card, hAneg_card]
    ring
  have hbg_pos : ∑ i ∈ Rest, max 0 (bg i) = ((K - 1 : Nat) : Int) := by
    have h1 : ∑ i ∈ Rest, max 0 (bg i) = ∑ i ∈ Apos, max 0 (bg i) + ∑ i ∈ Rest \ Apos, max 0 (bg i) :=
      (Finset.sum_sdiff hApos_sub).symm.trans (add_comm _ _)
    have hp : ∑ i ∈ Apos, max 0 (bg i) = (Apos.card : Int) := by
      have : ∑ i ∈ Apos, max 0 (bg i) = ∑ _i ∈ Apos, (1 : Int) :=
        Finset.sum_congr rfl (fun i hi => by simp [bg, hi])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrest0 : ∑ i ∈ Rest \ Apos, max 0 (bg i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnp : i ∉ Apos := (Finset.mem_sdiff.mp hi).2
      dsimp [bg]; rw [if_neg hnp]
      split_ifs <;> omega
    rw [h1, hp, hrest0, hApos_card, add_zero]
  have hsum_mkZ : ∀ x, ∑ i : Fin n, mkZ x i = ∑ r : Fin 4, x r := by
    intro x
    have hsplit : ∑ i : Fin n, mkZ x i = ∑ i ∈ T4, mkZ x i + ∑ i ∈ Rest, mkZ x i := by
      have := (Finset.sum_sdiff (Finset.subset_univ T4) (f := mkZ x)).symm
      rw [add_comm] at this
      exact this
    have hT4_sum : ∑ i ∈ T4, mkZ x i = ∑ r : Fin 4, x r := by
      refine Finset.sum_bij (fun i hi => e4.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have := e4.symm.injective h
        exact congrArg Subtype.val this
      · intro r _
        exact ⟨a r, ha_mem_T4 r, e4.symm_apply_apply r⟩
      · intro i hi
        dsimp [mkZ]; rw [dif_pos hi]
    have hRest_sum : ∑ i ∈ Rest, mkZ x i = 0 := by
      have : ∑ i ∈ Rest, mkZ x i = ∑ i ∈ Rest, bg i :=
        Finset.sum_congr rfl (fun i hi => hmkZ_out x i (Finset.mem_sdiff.mp hi).2)
      rw [this, hbg_sum]
    rw [hsplit, hT4_sum, hRest_sum, add_zero]
  have hpos_mkZ : ∀ x, ∑ i : Fin n, max 0 (mkZ x i) = ((K - 1 : Nat) : Int) + ∑ r : Fin 4, max 0 (x r) := by
    intro x
    have hsplit : ∑ i : Fin n, max 0 (mkZ x i) = ∑ i ∈ T4, max 0 (mkZ x i) + ∑ i ∈ Rest, max 0 (mkZ x i) := by
      have := (Finset.sum_sdiff (Finset.subset_univ T4) (f := fun i => max 0 (mkZ x i))).symm
      rw [add_comm] at this
      exact this
    have hT4_sum : ∑ i ∈ T4, max 0 (mkZ x i) = ∑ r : Fin 4, max 0 (x r) := by
      refine Finset.sum_bij (fun i hi => e4.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        exact congrArg Subtype.val (e4.symm.injective h)
      · intro r _
        exact ⟨a r, ha_mem_T4 r, e4.symm_apply_apply r⟩
      · intro i hi
        dsimp [mkZ]; rw [dif_pos hi]
    have hRest_sum : ∑ i ∈ Rest, max 0 (mkZ x i) = ((K - 1 : Nat) : Int) := by
      have : ∑ i ∈ Rest, max 0 (mkZ x i) = ∑ i ∈ Rest, max 0 (bg i) :=
        Finset.sum_congr rfl (fun i hi => by rw [hmkZ_out x i (Finset.mem_sdiff.mp hi).2])
      rw [this, hbg_pos]
    rw [hsplit, hT4_sum, hRest_sum, add_comm]
  have hok_mkZ : ∀ x : Fin 4 → Int,
      (∀ r, (x r).natAbs ≤ 1) → (∑ r, x r = 0) → (∑ r, max 0 (x r) ≤ 1) →
      ((∀ i, (mkZ x i).natAbs ≤ 1) ∧ (∑ i, mkZ x i) = 0 ∧ (∑ i, max 0 (mkZ x i)) ≤ (K : Int)) := by
    intro x hx1 hx0 hxp
    refine ⟨fun i => ?_, by rw [hsum_mkZ, hx0], by rw [hpos_mkZ]; omega⟩
    by_cases hi : i ∈ T4
    · dsimp [mkZ]; rw [dif_pos hi]; exact hx1 _
    · rw [hmkZ_out x i hi]; dsimp [bg]; split_ifs <;> decide
  let j0 : ∀ r : Fin 4, Fin (m (a r)) := fun r => ⟨0, hm_pos (a r)⟩
  let u : Fin 4 → Fin N := fun r => src (a r) (j0 r)
  let v : Fin 4 → Fin N := fun r => dst (a r) (j0 r)
  let c : Fin 4 → Int := fun r => shift (a r) (j0 r)
  let Feas : (Fin N → Int) → Prop := fun H =>
    (∀ x y w, bound x y = some w → H y - H x ≤ w) ∧
    ∀ i, i ∉ T4 → ∀ j, bg i = shift i j + H (dst i j) - H (src i j)
  have hFeas_mkZ : ∀ H : Fin N → Int, Feas H →
      let x := fun r : Fin 4 => c r + H (v r) - H (u r)
      (∀ r, (x r).natAbs ≤ 1) ∧ (∑ r, x r = 0) ∧ (∑ r, max 0 (x r) ≤ 1) := by
    intro H hF x
    have hok : (∀ i, (mkZ x i).natAbs ≤ 1) ∧ (∑ i, mkZ x i) = 0 ∧ (∑ i, max 0 (mkZ x i)) ≤ (K : Int) := by
      rw [henc (mkZ x)]
      refine ⟨H, hF.1, fun i j => ?_⟩
      by_cases hi : i ∈ T4
      · let r := e4.symm ⟨i, hi⟩
        have hia : a r = i := by simp [a, r]
        have heq_rhs : ∀ (i' : Fin n) (heq : a r = i') (j' : Fin (m i')),
            shift (a r) (j0 r) + H (dst (a r) (j0 r)) - H (src (a r) (j0 r)) =
            shift i' j' + H (dst i' j') - H (src i' j') := by
          intro i' heq j'; subst heq
          have hmi1 : m (a r) = 1 := hm_one (a r) (Finset.mem_sdiff.mp (hT4_sub (e4 r).property)).2
          have : j0 r = j' := Fin.ext (by have := j'.isLt; dsimp [j0]; omega)
          rw [this]
        dsimp [mkZ]; rw [dif_pos hi]
        exact heq_rhs i hia j
      · rw [hmkZ_out x i hi]
        exact hF.2 i hi j
    refine ⟨fun r => ?_, ?_, ?_⟩
    · have := hok.1 (a r); rwa [hmkZ_a] at this
    · have := hok.2.1; rwa [hsum_mkZ] at this
    · have := hok.2.2; rw [hpos_mkZ] at this; omega
  have hFeas_shift : ∀ (H : Fin N → Int) (t : Int), Feas H → Feas (fun w => H w + t) := by
    intro H t ⟨hb, hfr⟩
    refine ⟨fun x y w h => by linarith [hb x y w h], fun i hi j => by linarith [hfr i hi j]⟩
  have hFeas_min : ∀ H₁ H₂ : Fin N → Int, Feas H₁ → Feas H₂ → Feas (fun w => min (H₁ w) (H₂ w)) := by
    intro H₁ H₂ ⟨hb1, hfr1⟩ ⟨hb2, hfr2⟩
    refine ⟨fun x y w h => ?_, fun i hi j => ?_⟩
    · have h1 := hb1 x y w h; have h2 := hb2 x y w h
      simp only [min_def]; split_ifs <;> omega
    · have h1 := hfr1 i hi j; have h2 := hfr2 i hi j
      simp only [min_def]; split_ifs <;> omega
  have hFeas_max : ∀ H₁ H₂ : Fin N → Int, Feas H₁ → Feas H₂ → Feas (fun w => max (H₁ w) (H₂ w)) := by
    intro H₁ H₂ ⟨hb1, hfr1⟩ ⟨hb2, hfr2⟩
    refine ⟨fun x y w h => ?_, fun i hi j => ?_⟩
    · have h1 := hb1 x y w h; have h2 := hb2 x y w h
      simp only [max_def]; split_ifs <;> omega
    · have h1 := hfr1 i hi j; have h2 := hfr2 i hi j
      simp only [max_def]; split_ifs <;> omega
  have hH0_ex : ∃ H0 : Fin N → Int, Feas H0 ∧ ∀ r, c r + H0 (v r) - H0 (u r) = 0 := by
    have h0ok := hok_mkZ (fun _ => 0) (fun _ => by decide) (by simp) (by simp)
    obtain ⟨H0, hb0, hr0⟩ := (henc (mkZ (fun _ => 0))).mp h0ok
    refine ⟨H0, ⟨hb0, fun i hi j => by simpa [hmkZ_out _ i hi] using hr0 i j⟩, fun r => ?_⟩
    have := hr0 (a r) (j0 r)
    rw [hmkZ_a (fun _ => 0) r] at this
    dsimp [c, u, v]; linarith
  obtain ⟨H0, hH0_feas, hH0_zero⟩ := hH0_ex
  have hA_ex : ∀ p q : Fin 4, p ≠ q →
      ∃ A : Fin N → Int, (∀ w, A w = 0 ∨ A w = 1) ∧ Feas (fun w => H0 w + A w) ∧
        A (u p) = 0 ∧ A (v p) = 1 ∧ A (u q) = 1 ∧ A (v q) = 0 := by
    intro p q hpq
    let dip : Fin 4 → Int := fun r => if r = p then 1 else if r = q then -1 else 0
    have hdip_ok : (∀ r, (dip r).natAbs ≤ 1) ∧ ∑ r, dip r = 0 ∧ ∑ r, max 0 (dip r) ≤ 1 := by
      refine ⟨fun r => by dsimp [dip]; split_ifs <;> decide, ?_, ?_⟩
      · have h1 : ∑ r : Fin 4, dip r = dip p + (dip q + ∑ r ∈ (Finset.univ.erase p).erase q, dip r) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, dip r = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hne1 := (Finset.mem_erase.mp hr).1
          have hne2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [dip, hne1, hne2]
        rw [h1, hrest]; simp [dip, hpq.symm]
      · have h1 : ∑ r : Fin 4, max 0 (dip r) = max 0 (dip p) + ∑ r ∈ Finset.univ.erase p, max 0 (dip r) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
        have hrest : ∑ r ∈ Finset.univ.erase p, max 0 (dip r) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hne := (Finset.mem_erase.mp hr).1
          dsimp [dip]; rw [if_neg hne]; split_ifs <;> omega
        rw [h1, hrest]; simp [dip]
    obtain ⟨Hpq, hbpq, hrpq⟩ := (henc (mkZ dip)).mp (hok_mkZ dip hdip_ok.1 hdip_ok.2.1 hdip_ok.2.2)
    have hFpq : Feas Hpq := ⟨hbpq, fun i hi j => by simpa [hmkZ_out _ i hi] using hrpq i j⟩
    let d := Hpq (u p) - H0 (u p)
    let Hcl : Fin N → Int := fun w => max (min (Hpq w) (H0 w + (d + 1))) (H0 w + d)
    have hFcl : Feas Hcl :=
      hFeas_max _ _ (hFeas_min _ _ hFpq (hFeas_shift H0 (d + 1) hH0_feas)) (hFeas_shift H0 d hH0_feas)
    let A : Fin N → Int := fun w => Hcl w - (H0 w + d)
    have hA_bin : ∀ w, A w = 0 ∨ A w = 1 := by
      intro w; dsimp [A, Hcl]; simp only [min_def, max_def]; split_ifs <;> omega
    have hFA : Feas (fun w => H0 w + A w) := by
      have heq : (fun w => H0 w + A w) = (fun w => Hcl w + (-d)) := by funext w; dsimp [A]; ring
      rw [heq]; exact hFeas_shift Hcl (-d) hFcl
    have hdiff_r : ∀ r, c r + (H0 (v r) + A (v r)) - (H0 (u r) + A (u r)) = A (v r) - A (u r) := by
      intro r; linarith [hH0_zero r]
    have hAp_u : A (u p) = 0 := by
      dsimp [A, Hcl, d]; simp only [min_def, max_def]; split_ifs <;> omega
    have hvp_eq : Hpq (v p) = H0 (v p) + d + 1 := by
      have h1 := hrpq (a p) (j0 p); rw [hmkZ_a] at h1
      have hdip_p : dip p = 1 := by simp [dip]
      have h2 := hH0_zero p
      dsimp [d, u, v, c] at h1 h2 ⊢; linarith
    have hAp_v : A (v p) = 1 := by
      dsimp [A, Hcl]; rw [hvp_eq]; simp only [min_def, max_def]; split_ifs <;> omega
    have hA_other : ∀ r, r ≠ p → r ≠ q → A (v r) - A (u r) = 0 := by
      intro r hrp hrq
      have h1 := hrpq (a r) (j0 r); rw [hmkZ_a] at h1
      have hdip_r : dip r = 0 := by simp [dip, hrp, hrq]
      have h2 := hH0_zero r
      have heq_uv : Hpq (v r) - H0 (v r) = Hpq (u r) - H0 (u r) := by
        dsimp [u, v, c] at h1 h2 ⊢; linarith
      dsimp [A, Hcl]; simp only [min_def, max_def]; split_ifs <;> omega
    have hsumA : ∑ r : Fin 4, (A (v r) - A (u r)) = 0 := by
      have := (hFeas_mkZ _ hFA).2.1
      simpa [hdiff_r] using this
    have hAq_diff : A (v q) - A (u q) = -1 := by
      have h1 : ∑ r : Fin 4, (A (v r) - A (u r)) =
          (A (v p) - A (u p)) + ((A (v q) - A (u q)) +
            ∑ r ∈ (Finset.univ.erase p).erase q, (A (v r) - A (u r))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, (A (v r) - A (u r)) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        exact hA_other r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
      rw [h1, hrest, hAp_u, hAp_v] at hsumA; linarith
    have hAq_u : A (u q) = 1 := by
      rcases hA_bin (u q) with h1 | h1 <;> rcases hA_bin (v q) with h2 | h2 <;> omega
    have hAq_v : A (v q) = 0 := by omega
    exact ⟨A, hA_bin, hFA, hAp_u, hAp_v, hAq_u, hAq_v⟩
  have hX_ex : ∀ p : Fin 4, ∃ (X : Fin N → Int) (fp : Fin 4),
      fp ≠ p ∧ (∀ w, X w = 0 ∨ X w = 1) ∧ Feas (fun w => H0 w + X w) ∧
      X (u p) = 0 ∧ X (v p) = 1 ∧ (∀ q, q ≠ p → X (v q) = 0) ∧
      (∀ q, q ≠ p → q ≠ fp → X (u q) = 0) := by
    intro p
    have hpick : ∀ q : Fin 4, ∃ A : Fin N → Int, (∀ w, A w = 0 ∨ A w = 1) ∧ Feas (fun w => H0 w + A w) ∧
        (p ≠ q → A (u p) = 0 ∧ A (v p) = 1 ∧ A (u q) = 1 ∧ A (v q) = 0) := by
      intro q
      by_cases h : p = q
      · exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simpa using hH0_feas, fun hne => (hne h).elim⟩
      · obtain ⟨A, h1, h2, h3, h4, h5, h6⟩ := hA_ex p q h
        exact ⟨A, h1, h2, fun _ => ⟨h3, h4, h5, h6⟩⟩
    choose Afam hAbin hAfeas hAprop using hpick
    let others : Finset (Fin 4) := Finset.univ.erase p
    have hoth_ne : others.Nonempty := by
      by_cases hp0 : p = 0
      · exact ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_univ _⟩⟩
      · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hp0, Finset.mem_univ _⟩⟩
    have hmin_fam : ∀ (J : Finset (Fin 4)), J.Nonempty →
        ∃ X : Fin N → Int, (∀ w, X w = 0 ∨ X w = 1) ∧ Feas (fun w => H0 w + X w) ∧
          ∀ w, (∀ q ∈ J, X w ≤ Afam q w) ∧ ∃ q ∈ J, X w = Afam q w := by
      intro J hJ
      induction J using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty hJ).elim
      | @insert q s hq ih =>
        by_cases hs : s.Nonempty
        · obtain ⟨X, hXb, hXF, hXm⟩ := ih hs
          let Y : Fin N → Int := fun w => min (Afam q w) (X w)
          refine ⟨Y, fun w => ?_, ?_, fun w => ?_⟩
          · rcases hAbin q w with h1 | h1 <;> rcases hXb w with h2 | h2 <;>
              dsimp [Y] <;> simp only [min_def] <;> split_ifs <;> omega
          · have heq : (fun w => H0 w + Y w) = (fun w => min (H0 w + Afam q w) (H0 w + X w)) := by
              funext w; dsimp [Y]; simp only [min_def]; split_ifs <;> omega
            rw [heq]; exact hFeas_min _ _ (hAfeas q) hXF
          · constructor
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrs
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) ((hXm w).1 r hrs)
            · by_cases hle : Afam q w ≤ X w
              · exact ⟨q, Finset.mem_insert_self q s, min_eq_left hle⟩
              · obtain ⟨r, hrs, hrw⟩ := (hXm w).2
                exact ⟨r, Finset.mem_insert_of_mem hrs, by dsimp [Y]; rw [min_eq_right (by omega), hrw]⟩
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs0
          refine ⟨Afam q, hAbin q, hAfeas q, fun w => ⟨?_, ⟨q, Finset.mem_insert_self q ∅, rfl⟩⟩⟩
          intro r hr; rw [Finset.mem_singleton.mp hr]
    obtain ⟨X, hXb, hXF, hXm⟩ := hmin_fam others hoth_ne
    have hXp_u : X (u p) = 0 := by
      obtain ⟨q, hq, hXq⟩ := (hXm (u p)).2
      have hne : p ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
      rw [hXq]; exact (hAprop q hne).1
    have hXp_v : X (v p) = 1 := by
      obtain ⟨q, hq, hXq⟩ := (hXm (v p)).2
      have hne : p ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
      rw [hXq]; exact (hAprop q hne).2.1
    have hXq_v : ∀ q, q ≠ p → X (v q) = 0 := by
      intro q hqp
      have hq_mem : q ∈ others := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hle := (hXm (v q)).1 q hq_mem
      have hv0 := (hAprop q hqp.symm).2.2.2
      rcases hXb (v q) with h | h <;> omega
    have hdiff_r : ∀ r, c r + (H0 (v r) + X (v r)) - (H0 (u r) + X (u r)) = X (v r) - X (u r) := by
      intro r; linarith [hH0_zero r]
    have hsumX : ∑ r : Fin 4, (X (v r) - X (u r)) = 0 := by
      simpa [hdiff_r] using (hFeas_mkZ _ hXF).2.1
    have hsum_oth : ∑ q ∈ others, X (u q) = 1 := by
      have h1 : ∑ r : Fin 4, (X (v r) - X (u r)) =
          (X (v p) - X (u p)) + ∑ q ∈ others, (X (v q) - X (u q)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
      have h2 : ∑ q ∈ others, (X (v q) - X (u q)) = -(∑ q ∈ others, X (u q)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro q hq
        rw [hXq_v q (Finset.mem_erase.mp hq).1]; ring
      rw [h1, hXp_u, hXp_v, h2] at hsumX; linarith
    have hex_fp : ∃ fp ∈ others, X (u fp) = 1 := by
      by_contra hno
      push_neg at hno
      have hzero : ∑ q ∈ others, X (u q) = 0 := by
        apply Finset.sum_eq_zero; intro q hq
        rcases hXb (u q) with h | h
        · exact h
        · exact (hno q hq h).elim
      omega
    obtain ⟨fp, hfp_mem, hfp_one⟩ := hex_fp
    have hfp_ne : fp ≠ p := (Finset.mem_erase.mp hfp_mem).1
    have huniq : ∀ q, q ≠ p → q ≠ fp → X (u q) = 0 := by
      intro q hqp hqfp
      have hq_mem : q ∈ others := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
      have hsum_rest : ∑ r ∈ others.erase fp, X (u r) = 0 := by
        have := (Finset.add_sum_erase _ (fun r => X (u r)) hfp_mem).symm
        rw [hsum_oth, hfp_one] at this; linarith
      have hnn : ∀ r ∈ others.erase fp, 0 ≤ X (u r) := fun r _ => by
        rcases hXb (u r) with h | h <;> omega
      have hq_in : q ∈ others.erase fp := Finset.mem_erase.mpr ⟨hqfp, hq_mem⟩
      have hle_sum : X (u q) ≤ ∑ r ∈ others.erase fp, X (u r) :=
        Finset.single_le_sum hnn hq_in
      have hge0 : 0 ≤ X (u q) := hnn q hq_in
      omega
    exact ⟨X, fp, hfp_ne, hXb, hXF, hXp_u, hXp_v, hXq_v, huniq⟩
  choose Xfam f hf_ne hXb hXF hXp_u hXp_v hXq_v hX_uniq using hX_ex
  obtain ⟨p, r, hpr, hfp_r, hfr_p⟩ := fin4_no_cover f hf_ne
  let U : Fin N → Int := fun w => max (Xfam p w) (Xfam r w)
  have hFU : Feas (fun w => H0 w + U w) := by
    have heq : (fun w => H0 w + U w) = (fun w => max (H0 w + Xfam p w) (H0 w + Xfam r w)) := by
      funext w; dsimp [U]; simp only [max_def]; split_ifs <;> omega
    rw [heq]; exact hFeas_max _ _ (hXF p) (hXF r)
  have hUp_u : U (u p) = 0 := by
    dsimp [U]; rw [hXp_u p, hX_uniq r p hpr hfr_p.symm]; simp
  have hUp_v : U (v p) = 1 := by
    dsimp [U]; rw [hXp_v p, hXq_v r p hpr]; simp
  have hUr_u : U (u r) = 0 := by
    dsimp [U]; rw [hX_uniq p r hpr.symm hfp_r.symm, hXp_u r]; simp
  have hUr_v : U (v r) = 1 := by
    dsimp [U]; rw [hXq_v p r hpr.symm, hXp_v r]; simp
  have hdiff_q : ∀ q, c q + (H0 (v q) + U (v q)) - (H0 (u q) + U (u q)) = U (v q) - U (u q) := by
    intro q; linarith [hH0_zero q]
  have hposU : ∑ q : Fin 4, max 0 (U (v q) - U (u q)) ≤ 1 := by
    simpa [hdiff_q] using (hFeas_mkZ _ hFU).2.2
  have hsum2 : max 0 (U (v p) - U (u p)) + max 0 (U (v r) - U (u r)) ≤ ∑ q : Fin 4, max 0 (U (v q) - U (u q)) := by
    have hpair : ({p, r} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hle : ∑ q ∈ ({p, r} : Finset (Fin 4)), max 0 (U (v q) - U (u q)) ≤
        ∑ q : Fin 4, max 0 (U (v q) - U (u q)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair (fun q _ _ => le_max_left 0 _)
    rw [Finset.sum_pair hpr] at hle
    exact hle
  rw [hUp_u, hUp_v, hUr_u, hUr_v] at hsum2
  omega

private lemma six_chain_budget (x0 x1 x2 P M K : Int)
    (hx0 : x0.natAbs ≤ 1) (hx1 : x1.natAbs ≤ 1) (hx2 : x2.natAbs ≤ 1)
    (hbal : P - M = -(x0 + x1 + x2)) :
    P + max 0 x0 + max 0 x1 + max 0 x2 ≤ K ↔
      P ≤ K ∧ P + x0 ≤ K ∧ P + x1 ≤ K ∧ P + x2 ≤ K ∧
      M ≤ K ∧ M - x0 ≤ K ∧ M - x1 ≤ K ∧ M - x2 ≤ K := by
  have hx0' : -1 ≤ x0 ∧ x0 ≤ 1 := by omega
  have hx1' : -1 ≤ x1 ∧ x1 ≤ 1 := by omega
  have hx2' : -1 ≤ x2 ∧ x2 ≤ 1 := by omega
  simp only [max_def]
  split_ifs <;> omega

private lemma chain_mono_bound {L : Nat} (z : Fin L → Int) (h : Fin (L + 1) → Int)
    (hstep : ∀ k : Fin L, h k.castSucc ≤ h k.succ ∧ h k.castSucc + z k ≤ h k.succ) :
    ∑ k : Fin L, max 0 (z k) ≤ h (Fin.last L) - h 0 := by
  induction L with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun k => z k.castSucc) (fun k => h k.castSucc) (fun k => hstep k.castSucc)
    have hlast := hstep (Fin.last m)
    rw [Fin.sum_univ_castSucc]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [h2] at hlast
    rw [h0eq] at hprev
    have hm : max 0 (z (Fin.last m)) ≤ h (Fin.last (m + 1)) - h (Fin.last m).castSucc := by
      simp only [max_def]; split_ifs <;> omega
    linarith

private lemma prefix_sum_step {L : Nat} (f : Fin L → Int) (k : Fin L) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k.val + 1), f j) =
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k.val), f j) + f k := by
  have hsplit : Finset.univ.filter (fun j : Fin L => j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin L => j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnk : k ∉ Finset.univ.filter (fun j : Fin L => j.val < k.val) := by simp
  rw [hsplit, Finset.sum_insert hnk, add_comm]

private lemma sum_cycle_diff {n : Nat} (hn : 0 < n) (H : Fin n → Int) :
    ∑ i : Fin n, (H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ - H i) = 0 := by
  let σ : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        ext; simp only
        by_cases h : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + n - 1 = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.val + 1 = n := by omega
          rw [hi, Nat.mod_self]
          have : 0 + n - 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        ext; simp only
        by_cases h : i.val = 0
        · rw [h]
          have h1 : 0 + n - 1 < n := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : 0 + n - 1 + 1 = n := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (i.val + n - 1) % n = i.val - 1 := by
            have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i.val - 1 + 1 = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt] }
  rw [Finset.sum_sub_distrib]
  have hbij : ∑ i : Fin n, H (σ i) = ∑ i : Fin n, H i :=
    Fintype.sum_equiv σ (fun i => H (σ i)) H (fun _ => rfl)
  change (∑ i : Fin n, H (σ i)) - ∑ i : Fin n, H i = 0
  rw [hbij, sub_self]

private lemma cycle_prefix_diff {n : Nat} (hn : 0 < n) (z : Fin n → Int)
    (hsum : ∑ i : Fin n, z i = 0) (i : Fin n) :
    let H := fun k : Fin n => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), z j
    H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ - H i = z i := by
  intro H
  by_cases hlast : i.val + 1 = n
  · have hmod : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
    have h0 : H ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = 0 := by
      dsimp [H]
      have : Finset.univ.filter (fun j : Fin n => j.val < (i.val + 1) % n) = ∅ := by
        ext j; simp [hmod]
      rw [this, Finset.sum_empty]
    have huniv : Finset.univ = insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
    have htot : 0 = z i + H i := by
      rw [← hsum]; conv_lhs => rw [huniv]; exact Finset.sum_insert hni
    linarith
  · have hlt : i.val + 1 < n := by omega
    have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hsplit : Finset.univ.filter (fun j : Fin n => j.val < (i.val + 1) % n) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hmod]; omega
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
    dsimp [H]; rw [hsplit, Finset.sum_insert hni]; ring

lemma backward_fits7 (n K : Nat) (hn : 4 ≤ n) (R : Finset (Fin n))
    (hcrit : K = 0 ∨ n < 2 * (K + 1) ∨ (Finset.univ \ R).card ≤ 3) :
    ∃ m : Fin n → Nat, ((∀ i, 0 < m i) ∧
      ∃ (N : Nat) (bound : Fin N → Fin N → Option Int)
        (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → Int),
        ∀ z : Fin n → Int,
          ((∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)) ↔
          ∃ H : Fin N → Int,
            (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
            ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) ∧
      (∀ i, i ∉ R → m i = 1) ∧ ∀ i, m i ≤ 7 := by
  have hn_pos : 0 < n := by omega
  rcases hcrit with rfl | hsmall | hcard3
  · refine ⟨fun _ => 1, ⟨fun _ => Nat.zero_lt_one, 1, fun _ _ => some 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩,
      fun _ _ => rfl, fun _ => by dsimp; omega⟩
    intro z
    constructor
    · rintro ⟨hz1, hz0, hzp⟩
      refine ⟨fun _ => 0, fun _ _ c hc => by injection hc with h; subst h; simp, fun i _ => ?_⟩
      have hge0 : ∀ j : Fin n, 0 ≤ max 0 (z j) := fun j => le_max_left 0 _
      have hle0 : ∀ j : Fin n, max 0 (z j) ≤ 0 := fun j =>
        le_trans (Finset.single_le_sum (fun k _ => hge0 k) (Finset.mem_univ j)) (by simpa using hzp)
      have hz_le0 : ∀ j : Fin n, z j ≤ 0 := fun j => le_trans (le_max_right 0 _) (hle0 j)
      have hz_ge0 : ∀ j : Fin n, 0 ≤ z j := by
        intro j
        by_contra hlt
        have hsum_neg : ∑ k : Fin n, z k < 0 := by
          have := (Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)).symm
          have hrest : ∑ k ∈ Finset.univ.erase j, z k ≤ 0 :=
            Finset.sum_nonpos (fun k _ => hz_le0 k)
          omega
        omega
      have : z i = 0 := by linarith [hz_le0 i, hz_ge0 i]
      simpa using this
    · rintro ⟨H, _, hread⟩
      have hz0 : ∀ i, z i = 0 := fun i => by simpa using hread i 0
      refine ⟨fun i => by rw [hz0 i]; decide, by simp [hz0], by simp [hz0]⟩
  · let succN : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    let bound : Fin n → Fin n → Option Int := fun u v =>
      if v = succN u ∨ u = succN v then some 1 else none
    refine ⟨fun _ => 1, ⟨fun _ => Nat.zero_lt_one, n, bound, fun i _ => i, fun i _ => succN i, fun _ _ => 0, ?_⟩,
      fun _ _ => rfl, fun _ => by dsimp; omega⟩
    intro z
    constructor
    · rintro ⟨hz1, hz0, _⟩
      let H : Fin n → Int := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), z j
      refine ⟨H, ?_, fun i _ => ?_⟩
      · intro u v c hc
        dsimp [bound] at hc
        by_cases h : v = succN u ∨ u = succN v
        · rw [if_pos h] at hc
          injection hc with hceq; subst hceq
          rcases h with rfl | rfl
          · have hd : H (succN u) - H u = z u := cycle_prefix_diff hn_pos z hz0 u
            have hb := hz1 u; omega
          · have hd : H (succN v) - H v = z v := cycle_prefix_diff hn_pos z hz0 v
            have hb := hz1 v; omega
        · rw [if_neg h] at hc; cases hc
      · have hd : H (succN i) - H i = z i := cycle_prefix_diff hn_pos z hz0 i
        linarith
    · rintro ⟨H, hbd, hread⟩
      have hz_eq : ∀ i, z i = H (succN i) - H i := fun i => by simpa using hread i 0
      have hz1 : ∀ i, (z i).natAbs ≤ 1 := by
        intro i
        have h1 : H (succN i) - H i ≤ 1 := hbd i (succN i) 1 (by simp [bound])
        have h2 : H i - H (succN i) ≤ 1 := hbd (succN i) i 1 (by simp [bound])
        rw [hz_eq i]; omega
      have hz0 : ∑ i : Fin n, z i = 0 := by
        have : ∑ i : Fin n, z i = ∑ i : Fin n, (H (succN i) - H i) := Finset.sum_congr rfl (fun i _ => hz_eq i)
        rw [this]; exact sum_cycle_diff hn_pos H
      have hzp : ∑ i : Fin n, max 0 (z i) ≤ (K : Int) := by
        have h2 : ∑ i : Fin n, (max 0 (z i) + max 0 (-z i)) ≤ (n : Int) := by
          calc ∑ i : Fin n, (max 0 (z i) + max 0 (-z i))
              ≤ ∑ _i : Fin n, (1 : Int) := by
                apply Finset.sum_le_sum; intro i _
                have := hz1 i; simp only [max_def]; split_ifs <;> omega
            _ = (n : Int) := by simp
        have hdiff : ∑ i : Fin n, (max 0 (z i) - max 0 (-z i)) = 0 := by
          have : ∑ i : Fin n, (max 0 (z i) - max 0 (-z i)) = ∑ i : Fin n, z i := by
            apply Finset.sum_congr rfl; intro i _; simp only [max_def]; split_ifs <;> omega
          rw [this, hz0]
        rw [Finset.sum_add_distrib] at h2
        rw [Finset.sum_sub_distrib] at hdiff
        omega
      exact ⟨hz1, hz0, hzp⟩
  · let S : Finset (Fin n) := Finset.univ \ R
    have hS_le3 : S.card ≤ 3 := hcard3
    have hcomp_card : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hcomp_ge : 3 - S.card ≤ (Finset.univ \ S).card := by omega
    obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hcomp_ge
    have hdisj_SP : Disjoint S Pad := by
      rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_sdiff.mp (hPad_sub hx')).2 hx
    let T3 : Finset (Fin n) := S ∪ Pad
    have hT3_card : T3.card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj_SP, hPad_card]; omega
    have hS_sub_T3 : S ⊆ T3 := Finset.subset_union_left
    let Rest : Finset (Fin n) := Finset.univ \ T3
    let L : Nat := n - 3
    have hL_pos : 1 ≤ L := by omega
    have hRest_card : Rest.card = L := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T3), Finset.card_univ, Fintype.card_fin, hT3_card]
    let eT3 : Fin 3 ≃ T3 := (Fintype.equivFinOfCardEq (by simpa using hT3_card)).symm
    let eRest : Fin L ≃ Rest := (Fintype.equivFinOfCardEq (by simpa using hRest_card)).symm
    let perm : Fin n ≃ Fin n :=
      { toFun := fun k =>
          if h : k.val < 3 then (eT3 ⟨k.val, h⟩).val
          else (eRest ⟨k.val - 3, by omega⟩).val
        invFun := fun i =>
          if h : i ∈ T3 then ⟨(eT3.symm ⟨i, h⟩).val, by omega⟩
          else ⟨3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val, by
            have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).isLt; omega⟩
        left_inv := fun k => by
          apply Fin.ext; dsimp only
          by_cases h : k.val < 3
          · simp only [h, ↓reduceDIte]
            have hm : (eT3 ⟨k.val, h⟩).val ∈ T3 := (eT3 ⟨k.val, h⟩).property
            simp only [hm, ↓reduceDIte]
            exact congrArg Fin.val (eT3.symm_apply_apply ⟨k.val, h⟩)
          · simp only [h, ↓reduceDIte]
            have hnr : (eRest ⟨k.val - 3, by omega⟩).val ∉ T3 :=
              (Finset.mem_sdiff.mp (eRest ⟨k.val - 3, by omega⟩).property).2
            simp only [hnr, ↓reduceDIte]
            have hval : (eRest.symm ⟨(eRest ⟨k.val - 3, by omega⟩).val,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnr⟩⟩).val = k.val - 3 :=
              congrArg Fin.val (eRest.symm_apply_apply ⟨k.val - 3, by omega⟩)
            omega
        right_inv := fun i => by
          dsimp only
          by_cases h : i ∈ T3
          · rw [dif_pos h]
            have hlt : (eT3.symm ⟨i, h⟩).val < 3 := (eT3.symm ⟨i, h⟩).isLt
            rw [dif_pos hlt]
            exact congrArg Subtype.val (eT3.apply_symm_apply ⟨i, h⟩)
          · rw [dif_neg h]
            have hge : ¬ (3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val < 3) := by omega
            rw [dif_neg hge]
            have hfin : (⟨3 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).val - 3, by
                have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).isLt; omega⟩ : Fin L) =
                eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩ := by
              apply Fin.ext; simp
            rw [hfin]
            exact congrArg Subtype.val (eRest.apply_symm_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩) }
    have hperm_T3 : ∀ k : Fin n, perm k ∈ T3 ↔ k.val < 3 := by
      intro k
      dsimp [perm]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => (eT3 ⟨k.val, h⟩).property⟩
      · exact ⟨fun hm => ((Finset.mem_sdiff.mp (eRest ⟨k.val - 3, by omega⟩).property).2 hm).elim, fun hlt => (h hlt).elim⟩
    let m : Fin n → Nat := fun i => if i ∈ T3 then 1 else 7
    let V := Fin n ⊕ (Fin 6 × (Fin (L + 1) ⊕ Fin L))
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let succN : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    let startC : Fin 6 → Fin n := fun c =>
      if c = 0 then ⟨1, by omega⟩
      else if c = 1 then ⟨2, by omega⟩
      else if c = 2 then ⟨3, by omega⟩
      else if c = 3 then ⟨0, by omega⟩
      else if c = 4 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    let endC1 : Fin 6 → Fin n := fun c =>
      if c = 0 then ⟨0, by omega⟩
      else if c = 1 then ⟨1, by omega⟩
      else if c = 2 then ⟨2, by omega⟩
      else if c = 3 then ⟨1, by omega⟩
      else if c = 4 then ⟨2, by omega⟩
      else ⟨3, by omega⟩
    let boundV : V → V → Option Int := fun u v =>
      match u, v with
      | Sum.inl k1, Sum.inl k2 => if k2 = succN k1 ∨ k1 = succN k2 then some 1 else none
      | Sum.inr (c, Sum.inl j), Sum.inl k => if j = 0 ∧ k = startC c then some 0 else none
      | Sum.inl k, Sum.inr (c, Sum.inl j) =>
          if j = Fin.last L ∧ (k = endC1 c ∨ (c = 0 ∧ k = ⟨1, by omega⟩) ∨ (c = 3 ∧ k = ⟨0, by omega⟩)) then some (K : Int) else none
      | Sum.inr (c1, Sum.inl j1), Sum.inr (c2, Sum.inl j2) =>
          if c1 = c2 ∧ j1.val = j2.val + 1 then some 0 else none
      | Sum.inr (c1, Sum.inl j1), Sum.inr (c2, Sum.inr j2) =>
          if c1 = c2 ∧ j1.val = j2.val + 1 then some 0 else none
      | _, _ => none
    let bound : Fin (Fintype.card V) → Fin (Fintype.card V) → Option Int :=
      fun u v => boundV (eV.symm u) (eV.symm v)
    let srcV : (i : Fin n) → Fin (m i) → V := fun i j =>
      if h : i ∈ T3 then Sum.inl (perm.symm i)
      else
        if hj : j.val = 0 then Sum.inl (perm.symm i)
        else
          let c : Fin 6 := ⟨j.val - 1, by
            have h1 : j.val < m i := j.isLt
            have h2 : m i = 7 := by dsimp [m]; rw [if_neg h]
            omega⟩
          let idx : Fin L := ⟨(perm.symm i).val - 3, by
            have hge : ¬ (perm.symm i).val < 3 := by
              intro hlt; have hm := (hperm_T3 (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
            have := (perm.symm i).isLt; omega⟩
          if c.val < 3 then Sum.inr (c, Sum.inl idx.castSucc)
          else Sum.inr (c, Sum.inr idx)
    let dstV : (i : Fin n) → Fin (m i) → V := fun i j =>
      if h : i ∈ T3 then Sum.inl (succN (perm.symm i))
      else
        if hj : j.val = 0 then Sum.inl (succN (perm.symm i))
        else
          let c : Fin 6 := ⟨j.val - 1, by
            have h1 : j.val < m i := j.isLt
            have h2 : m i = 7 := by dsimp [m]; rw [if_neg h]
            omega⟩
          let idx : Fin L := ⟨(perm.symm i).val - 3, by
            have hge : ¬ (perm.symm i).val < 3 := by
              intro hlt; have hm := (hperm_T3 (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
            have := (perm.symm i).isLt; omega⟩
          if c.val < 3 then Sum.inr (c, Sum.inr idx)
          else Sum.inr (c, Sum.inl idx.castSucc)
    let src : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (srcV i j)
    let dst : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (dstV i j)
    refine ⟨m, ⟨fun i => by dsimp [m]; split_ifs <;> omega, Fintype.card V, bound, src, dst, fun _ _ => 0, ?_⟩,
      fun i hi => by
        have hS : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        dsimp [m]; rw [if_pos (hS_sub_T3 hS)],
      fun i => by dsimp [m]; split_ifs <;> omega⟩
    intro z
    let zP : Fin n → Int := fun k => z (perm k)
    let zRest : Fin L → Int := fun idx => zP ⟨3 + idx.val, by omega⟩
    have hzP_sum : ∑ k : Fin n, zP k = ∑ i : Fin n, z i :=
      Fintype.sum_equiv perm zP z (fun _ => rfl)
    have hzP_pos : ∑ k : Fin n, max 0 (zP k) = ∑ i : Fin n, max 0 (z i) :=
      Fintype.sum_equiv perm (fun k => max 0 (zP k)) (fun i => max 0 (z i)) (fun _ => rfl)
    have hsplit3 : ∀ f : Fin n → Int,
        ∑ k : Fin n, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
          ∑ idx : Fin L, f ⟨3 + idx.val, by omega⟩ := by
      intro f
      let A3 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 3)
      let B3 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => 3 ≤ k.val)
      have hdisj : Disjoint A3 B3 := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      have hunion : Finset.univ = A3 ∪ B3 := by
        ext k; simp only [A3, B3, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
      have hA3_eq : A3 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext k; simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hsumA3 : ∑ k ∈ A3, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
        rw [hA3_eq, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        ring
      have hsumB3 : ∑ k ∈ B3, f k = ∑ idx : Fin L, f ⟨3 + idx.val, by omega⟩ := by
        refine Finset.sum_bij (fun k hk => ⟨k.val - 3, by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 h
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          have hv : k1.val - 3 = k2.val - 3 := congrArg Fin.val h
          ext; omega
        · intro idx _
          refine ⟨⟨3 + idx.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
          ext; simp
        · intro k hk
          have h1 := (Finset.mem_filter.mp hk).2
          congr 1; ext; simp; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj, hsumA3, hsumB3]
    constructor
    · rintro ⟨hz1, hz0, hzp⟩
      have hzP0 : ∑ k : Fin n, zP k = 0 := by rw [hzP_sum, hz0]
      let HC : Fin n → Int := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), zP j
      have hHC_step : ∀ k : Fin n, HC (succN k) - HC k = zP k := fun k => cycle_prefix_diff hn_pos zP hzP0 k
      let P := ∑ idx : Fin L, max 0 (zRest idx)
      let M := ∑ idx : Fin L, max 0 (-zRest idx)
      have hbal : P - M = -(zP ⟨0, by omega⟩ + zP ⟨1, by omega⟩ + zP ⟨2, by omega⟩) := by
        have h1 : P - M = ∑ idx : Fin L, zRest idx := by
          dsimp [P, M]; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro idx _; simp only [max_def]; split_ifs <;> omega
        have h2 := hsplit3 zP; rw [hzP0] at h2
        dsimp [zRest] at h1; linarith
      have hpos_tot : P + max 0 (zP ⟨0, by omega⟩) + max 0 (zP ⟨1, by omega⟩) + max 0 (zP ⟨2, by omega⟩) ≤ (K : Int) := by
        have h2 := hsplit3 (fun k => max 0 (zP k))
        rw [hzP_pos] at h2
        dsimp [P, zRest]; linarith
      have h8 := (six_chain_budget (zP ⟨0, by omega⟩) (zP ⟨1, by omega⟩) (zP ⟨2, by omega⟩) P M (K : Int)
        (hz1 _) (hz1 _) (hz1 _) hbal).mp hpos_tot
      let HV : V → Int := fun v =>
        match v with
        | Sum.inl k => HC k
        | Sum.inr (c, Sum.inl j) =>
            HC (startC c) + ∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < j.val),
              if c.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)
        | Sum.inr (c, Sum.inr idx) =>
            (HC (startC c) + ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < idx.val),
              if c.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) +
            (if c.val < 3 then zRest idx else -zRest idx)
      refine ⟨fun w => HV (eV.symm w), ?_, ?_⟩
      · intro u v w hbd
        dsimp only at hbd ⊢
        dsimp [bound] at hbd
        generalize eV.symm u = uV at hbd ⊢
        generalize eV.symm v = vV at hbd ⊢
        rcases uV with k1 | ⟨c1, j1 | idx1⟩ <;> rcases vV with k2 | ⟨c2, j2 | idx2⟩
        · dsimp [boundV] at hbd
          by_cases h : k2 = succN k1 ∨ k1 = succN k2
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            rcases h with rfl | rfl
            · have hd := hHC_step k1; have hb := hz1 (perm k1); dsimp [HV, zP] at hd ⊢; omega
            · have hd := hHC_step k2; have hb := hz1 (perm k2); dsimp [HV, zP] at hd ⊢; omega
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : j2 = Fin.last L ∧ (k1 = endC1 c2 ∨ (c2 = 0 ∧ k1 = ⟨1, by omega⟩) ∨ (c2 = 3 ∧ k1 = ⟨0, by omega⟩))
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨hjL, hk⟩ := h
            have hfull : (∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < j2.val),
                if c2.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) =
                if c2.val < 3 then P else M := by
              have hfilt : Finset.univ.filter (fun idx : Fin L => idx.val < j2.val) = Finset.univ := by
                ext idx; simp [hjL, Fin.last]
              rw [hfilt]
              by_cases hc3 : c2.val < 3
              · rw [if_pos hc3]; simp [P, hc3]
              · rw [if_neg hc3]; simp [M, hc3]
            dsimp [HV]; rw [hfull]
            have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have hs2 : succN ⟨2, by omega⟩ = ⟨3, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
            have h01 : HC ⟨1, by omega⟩ - HC ⟨0, by omega⟩ = zP ⟨0, by omega⟩ := by rw [← hs0]; exact hHC_step ⟨0, by omega⟩
            have h12 : HC ⟨2, by omega⟩ - HC ⟨1, by omega⟩ = zP ⟨1, by omega⟩ := by rw [← hs1]; exact hHC_step ⟨1, by omega⟩
            have h23 : HC ⟨3, by omega⟩ - HC ⟨2, by omega⟩ = zP ⟨2, by omega⟩ := by rw [← hs2]; exact hHC_step ⟨2, by omega⟩
            have hc_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 ∨ c2 = 4 ∨ c2 = 5 := by
              fin_cases c2 <;> simp
            rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl
            · have hlt : (0 : Fin 6).val < 3 := by decide
              have hsc : startC 0 = ⟨1, by omega⟩ := rfl
              have hec : endC1 0 = ⟨0, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨_, rfl⟩ | ⟨h3, _⟩
              · linarith [h8.2.1, h01]
              · linarith [h8.1]
              · exact (by decide : ¬ ((0 : Fin 6) = 3)) h3 |>.elim
            · have hlt : (1 : Fin 6).val < 3 := by decide
              have hsc : startC 1 = ⟨2, by omega⟩ := rfl
              have hec : endC1 1 = ⟨1, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.1, h12]
              · exact (by decide : ¬ ((1 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((1 : Fin 6) = 3)) h3 |>.elim
            · have hlt : (2 : Fin 6).val < 3 := by decide
              have hsc : startC 2 = ⟨3, by omega⟩ := rfl
              have hec : endC1 2 = ⟨2, by omega⟩ := rfl
              rw [if_pos hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.1, h23]
              · exact (by decide : ¬ ((2 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((2 : Fin 6) = 3)) h3 |>.elim
            · have hlt : ¬ ((3 : Fin 6).val < 3) := by decide
              have hsc : startC 3 = ⟨0, by omega⟩ := rfl
              have hec : endC1 3 = ⟨1, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨_, rfl⟩
              · linarith [h8.2.2.2.2.2.1, h01]
              · exact (by decide : ¬ ((3 : Fin 6) = 0)) h0 |>.elim
              · linarith [h8.2.2.2.2.1]
            · have hlt : ¬ ((4 : Fin 6).val < 3) := by decide
              have hsc : startC 4 = ⟨1, by omega⟩ := rfl
              have hec : endC1 4 = ⟨2, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.2.2.2.1, h12]
              · exact (by decide : ¬ ((4 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((4 : Fin 6) = 3)) h3 |>.elim
            · have hlt : ¬ ((5 : Fin 6).val < 3) := by decide
              have hsc : startC 5 = ⟨2, by omega⟩ := rfl
              have hec : endC1 5 = ⟨3, by omega⟩ := rfl
              rw [if_neg hlt, hsc]; rw [hec] at hk
              rcases hk with rfl | ⟨h0, _⟩ | ⟨h3, _⟩
              · linarith [h8.2.2.2.2.2.2.2, h23]
              · exact (by decide : ¬ ((5 : Fin 6) = 0)) h0 |>.elim
              · exact (by decide : ¬ ((5 : Fin 6) = 3)) h3 |>.elim
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : j1 = 0 ∧ k2 = startC c1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨hj0, rfl⟩ := h
            dsimp [HV]; subst hj0
            have hemp : Finset.univ.filter (fun idx : Fin L => idx.val < (0 : Fin (L + 1)).val) = ∅ := by ext idx; simp
            rw [hemp]; simp
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : c1 = c2 ∧ j1.val = j2.val + 1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨rfl, hj12⟩ := h
            dsimp [HV]
            let idx : Fin L := ⟨j2.val, by omega⟩
            have hstep := prefix_sum_step (fun j : Fin L => if c1.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) idx
            have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val),
                if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) =
                (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j2.val),
                  if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) +
                (if c1.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) := by
              rw [hj12]; exact hstep
            have hnn : 0 ≤ (if c1.val < 3 then max 0 (zRest idx) else max 0 (-zRest idx)) := by
              split_ifs <;> exact le_max_left 0 _
            linarith
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd
          by_cases h : c1 = c2 ∧ j1.val = idx2.val + 1
          · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
            obtain ⟨rfl, hj12⟩ := h
            dsimp [HV]
            have hstep := prefix_sum_step (fun j : Fin L => if c1.val < 3 then max 0 (zRest j) else max 0 (-zRest j)) idx2
            have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val),
                if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) =
                (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx2.val),
                  if c1.val < 3 then max 0 (zRest x) else max 0 (-zRest x)) +
                (if c1.val < 3 then max 0 (zRest idx2) else max 0 (-zRest idx2)) := by
              rw [hj12]; exact hstep
            have hle : (if c1.val < 3 then zRest idx2 else -zRest idx2) ≤
                (if c1.val < 3 then max 0 (zRest idx2) else max 0 (-zRest idx2)) := by
              split_ifs <;> exact le_max_right 0 _
            linarith
          · rw [if_neg h] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
        · dsimp [boundV] at hbd; cases hbd
      · intro i j
        dsimp [src, dst]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero_add]
        by_cases hi : i ∈ T3
        · dsimp [srcV, dstV]; rw [dif_pos hi, dif_pos hi]
          dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
        · dsimp [srcV, dstV]; rw [dif_neg hi, dif_neg hi]
          by_cases hj : j.val = 0
          · rw [dif_pos hj, dif_pos hj]
            dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
          · rw [dif_neg hj, dif_neg hj]
            have hge3 : 3 ≤ (perm.symm i).val := by
              by_contra hlt; push_neg at hlt
              have hm := (hperm_T3 (perm.symm i)).mpr hlt
              rw [perm.apply_symm_apply] at hm; exact hi hm
            let idx : Fin L := ⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩
            have hzR : zRest idx = z i := by
              dsimp [zRest, zP, idx]
              have heq : (⟨3 + ((perm.symm i).val - 3), by omega⟩ : Fin n) = perm.symm i := by ext; simp; omega
              rw [heq, perm.apply_symm_apply]
            split_ifs with hc3 <;> dsimp [HV] <;> simp only [Fin.val_castSucc, hc3, ↓reduceIte] <;> linarith [hzR]
    · rintro ⟨H, hbd, hread⟩
      let HV : V → Int := fun v => H (eV v)
      have hbdV : ∀ u v w, boundV u v = some w → HV v - HV u ≤ w := fun u v w h => by
        have := hbd (eV u) (eV v) w (by dsimp [bound]; simpa using h)
        exact this
      have hcycle_eq : ∀ k : Fin n, zP k = HV (Sum.inl (succN k)) - HV (Sum.inl k) := by
        intro k
        let i := perm k
        have h0 : 0 < m i := by dsimp [m]; split_ifs <;> omega
        have hr := hread i ⟨0, h0⟩
        dsimp [src, dst, srcV, dstV] at hr
        simp only [ite_self] at hr
        simpa [HV, zP, i, perm.symm_apply_apply] using hr
      have hzP1 : ∀ k : Fin n, (zP k).natAbs ≤ 1 := by
        intro k
        have h1 : HV (Sum.inl (succN k)) - HV (Sum.inl k) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
        have h2 : HV (Sum.inl k) - HV (Sum.inl (succN k)) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
        rw [hcycle_eq k]; omega
      have hz1 : ∀ i, (z i).natAbs ≤ 1 := fun i => by simpa [zP] using hzP1 (perm.symm i)
      have hzP0 : ∑ k : Fin n, zP k = 0 := by
        have : ∑ k : Fin n, zP k = ∑ k : Fin n, (HV (Sum.inl (succN k)) - HV (Sum.inl k)) :=
          Finset.sum_congr rfl (fun k _ => hcycle_eq k)
        rw [this]; exact sum_cycle_diff hn_pos (fun k => HV (Sum.inl k))
      have hz0 : ∑ i : Fin n, z i = 0 := by rw [← hzP_sum, hzP0]
      have hchain_read : ∀ (c : Fin 6) (idx : Fin L),
          (if c.val < 3 then zRest idx else -zRest idx) =
          HV (Sum.inr (c, Sum.inr idx)) - HV (Sum.inr (c, Sum.inl idx.castSucc)) := by
        intro c idx
        let k : Fin n := ⟨3 + idx.val, by omega⟩
        let i := perm k
        have hni : i ∉ T3 := by
          intro hm; have hlt := (hperm_T3 k).mp hm; dsimp [k] at hlt; omega
        have hm7 : m i = 7 := by dsimp [m]; rw [if_neg hni]
        let j : Fin (m i) := ⟨c.val + 1, by rw [hm7]; omega⟩
        have hr := hread i j
        dsimp [src, dst, srcV, dstV] at hr
        rw [dif_neg hni, dif_neg hni, dif_neg (by dsimp [j]; omega), dif_neg (by dsimp [j]; omega)] at hr
        have hc_eq : (⟨j.val - 1, by have h1 : j.val < m i := j.isLt; omega⟩ : Fin 6) = c := by
          apply Fin.ext; dsimp [j]
        have hjm : j.val - 1 = c.val := by dsimp [j]
        have hps : (perm.symm i).val = 3 + idx.val := by
          dsimp [i]; rw [perm.symm_apply_apply]
        have hidx_eq : (⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩ : Fin L) = idx := by
          apply Fin.ext; dsimp only; omega
        have hcs_eq : (⟨(perm.symm i).val - 3, by have := (perm.symm i).isLt; omega⟩ : Fin (L + 1)) = idx.castSucc := by
          apply Fin.ext; dsimp [Fin.castSucc]; omega
        simp only [hc_eq, hjm, Fin.eta, hidx_eq, hcs_eq, zero_add] at hr
        have hzi : z i = zRest idx := rfl
        rw [hzi] at hr
        by_cases hc3 : c.val < 3
        · simp only [hc3, ↓reduceIte] at hr ⊢; exact hr
        · simp only [hc3, ↓reduceIte] at hr ⊢; linarith
      have hchain_lb : ∀ c : Fin 6,
          (∑ idx : Fin L, max 0 (if c.val < 3 then zRest idx else -zRest idx)) ≤
          HV (Sum.inr (c, Sum.inl (Fin.last L))) - HV (Sum.inl (startC c)) := by
        intro c
        have hmono := chain_mono_bound (fun idx : Fin L => if c.val < 3 then zRest idx else -zRest idx)
          (fun j : Fin (L + 1) => HV (Sum.inr (c, Sum.inl j))) (fun idx => by
            have h1 : HV (Sum.inr (c, Sum.inl idx.castSucc)) - HV (Sum.inr (c, Sum.inl idx.succ)) ≤ 0 :=
              hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
            have h2 : HV (Sum.inr (c, Sum.inr idx)) - HV (Sum.inr (c, Sum.inl idx.succ)) ≤ 0 :=
              hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
            have h3 := hchain_read c idx
            exact ⟨by linarith, by linarith⟩)
        have hstart : HV (Sum.inl (startC c)) - HV (Sum.inr (c, Sum.inl 0)) ≤ 0 :=
          hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos ⟨rfl, rfl⟩])
        linarith
      let P := ∑ idx : Fin L, max 0 (zRest idx)
      let M := ∑ idx : Fin L, max 0 (-zRest idx)
      have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have hs2 : succN ⟨2, by omega⟩ = ⟨3, by omega⟩ := by ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
      have h01 : HV (Sum.inl ⟨1, by omega⟩) - HV (Sum.inl ⟨0, by omega⟩) = zP ⟨0, by omega⟩ := by
        rw [← hs0]; exact (hcycle_eq ⟨0, by omega⟩).symm
      have h12 : HV (Sum.inl ⟨2, by omega⟩) - HV (Sum.inl ⟨1, by omega⟩) = zP ⟨1, by omega⟩ := by
        rw [← hs1]; exact (hcycle_eq ⟨1, by omega⟩).symm
      have h23 : HV (Sum.inl ⟨3, by omega⟩) - HV (Sum.inl ⟨2, by omega⟩) = zP ⟨2, by omega⟩ := by
        rw [← hs2]; exact (hcycle_eq ⟨2, by omega⟩).symm
      have hsc0 : startC 0 = ⟨1, by omega⟩ := by simp [startC]
      have hsc1 : startC 1 = ⟨2, by omega⟩ := by simp [startC]
      have hsc2 : startC 2 = ⟨3, by omega⟩ := by simp [startC]
      have hsc3 : startC 3 = ⟨0, by omega⟩ := by simp [startC]
      have hsc4 : startC 4 = ⟨1, by omega⟩ := by simp [startC]
      have hsc5 : startC 5 = ⟨2, by omega⟩ := by simp [startC]
      have hP_le : P ≤ (K : Int) := by
        have h1 := hchain_lb 0; rw [hsc0] at h1
        have h2 : HV (Sum.inr (0, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx0 : P + zP ⟨0, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 0; rw [hsc0] at h1
        have h2 : HV (Sum.inr (0, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨0, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx1 : P + zP ⟨1, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 1; rw [hsc1] at h1
        have h2 : HV (Sum.inr (1, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hPx2 : P + zP ⟨2, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 2; rw [hsc2] at h1
        have h2 : HV (Sum.inr (2, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨2, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        dsimp [P] at h1 ⊢; linarith
      have hM_le : M ≤ (K : Int) := by
        have h1 := hchain_lb 3; rw [hsc3] at h1
        have h2 : HV (Sum.inr (3, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨0, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩])
        have h3lt : ¬ ((3 : Fin 6).val < 3) := by decide
        simp only [h3lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx0 : M - zP ⟨0, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 3; rw [hsc3] at h1
        have h2 : HV (Sum.inr (3, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h3lt : ¬ ((3 : Fin 6).val < 3) := by decide
        simp only [h3lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx1 : M - zP ⟨1, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 4; rw [hsc4] at h1
        have h2 : HV (Sum.inr (4, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨2, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h4lt : ¬ ((4 : Fin 6).val < 3) := by decide
        simp only [h4lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hMx2 : M - zP ⟨2, by omega⟩ ≤ (K : Int) := by
        have h1 := hchain_lb 5; rw [hsc5] at h1
        have h2 : HV (Sum.inr (5, Sum.inl (Fin.last L))) - HV (Sum.inl ⟨3, by omega⟩) ≤ (K : Int) :=
          hbdV _ _ (K : Int) (by dsimp [boundV, endC1]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
        have h5lt : ¬ ((5 : Fin 6).val < 3) := by decide
        simp only [h5lt, ↓reduceIte] at h1; dsimp [M]; linarith
      have hbal : P - M = -(zP ⟨0, by omega⟩ + zP ⟨1, by omega⟩ + zP ⟨2, by omega⟩) := by
        have h1 : P - M = ∑ idx : Fin L, zRest idx := by
          dsimp [P, M]; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro idx _; simp only [max_def]; split_ifs <;> omega
        have h2 := hsplit3 zP; rw [hzP0] at h2
        dsimp [zRest] at h1; linarith
      have hpos_tot := (six_chain_budget (zP ⟨0, by omega⟩) (zP ⟨1, by omega⟩) (zP ⟨2, by omega⟩) P M (K : Int)
        (hzP1 _) (hzP1 _) (hzP1 _) hbal).mpr ⟨hP_le, hPx0, hPx1, hPx2, hM_le, hMx0, hMx1, hMx2⟩
      have hzp : ∑ i : Fin n, max 0 (z i) ≤ (K : Int) := by
        rw [← hzP_pos, hsplit3 (fun k => max 0 (zP k))]
        dsimp [P, zRest] at hpos_tot; linarith
      exact ⟨hz1, hz0, hzp⟩
end M2337

private lemma sum_range_lt_last (D : Nat) (hD : 1 ≤ D) (f : Nat → Int) :
    (∑ x ∈ Finset.range D, if x + 1 < D then f x else 0) = ∑ x ∈ Finset.range (D - 1), f x := by
  have hD' : Finset.range D = Finset.range ((D - 1) + 1) := by congr 1; omega
  rw [hD', Finset.sum_range_succ, if_neg (by omega), add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  rw [if_pos (by omega)]

private lemma telescope_int (m : Nat) (g : Nat → Int) :
    g m - g 0 = ∑ x ∈ Finset.range m, (g (x + 1) - g x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma row_charge_eq (D : Nat) (hD : 1 ≤ D) (P : Nat → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.range D, if x + 1 < D then (if P x ↔ P (x + 1) then (0 : Int) else 1) else 0) +
      (if P (D - 1) then (1 : Int) else 0) - (if P 0 then (1 : Int) else 0) =
    ∑ x ∈ Finset.range (D - 1), if ¬ P x ∧ P (x + 1) then (2 : Int) else 0 := by
  rw [sum_range_lt_last D hD]
  have htel := telescope_int (D - 1) (fun x => if P x then (1 : Int) else 0)
  have hsub : (if P (D - 1) then (1 : Int) else 0) - (if P 0 then (1 : Int) else 0) =
      ∑ x ∈ Finset.range (D - 1), ((if P (x + 1) then (1 : Int) else 0) - (if P x then (1 : Int) else 0)) := htel
  have hlin : (∑ x ∈ Finset.range (D - 1), if P x ↔ P (x + 1) then (0 : Int) else 1) +
      (if P (D - 1) then (1 : Int) else 0) - (if P 0 then (1 : Int) else 0) =
      (∑ x ∈ Finset.range (D - 1), if P x ↔ P (x + 1) then (0 : Int) else 1) +
      ((if P (D - 1) then (1 : Int) else 0) - (if P 0 then (1 : Int) else 0)) := by ring
  rw [hlin, hsub, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h1 : P x <;> by_cases h2 : P (x + 1) <;> simp [h1, h2]

private lemma col_charge_eq (D : Nat) (hD : 1 ≤ D) (Q : Nat → Prop) [DecidablePred Q] :
    (∑ y ∈ Finset.range D, if y + 1 < D then (if Q y ↔ Q (y + 1) then (0 : Int) else 1) else 0) +
      (if Q 0 then (1 : Int) else 0) - (if Q (D - 1) then (1 : Int) else 0) =
    ∑ y ∈ Finset.range (D - 1), if Q y ∧ ¬ Q (y + 1) then (2 : Int) else 0 := by
  rw [sum_range_lt_last D hD]
  have htel := telescope_int (D - 1) (fun y => if Q y then (1 : Int) else 0)
  have hsub : (if Q 0 then (1 : Int) else 0) - (if Q (D - 1) then (1 : Int) else 0) =
      ∑ y ∈ Finset.range (D - 1), ((if Q y then (1 : Int) else 0) - (if Q (y + 1) then (1 : Int) else 0)) := by
    have : -(∑ y ∈ Finset.range (D - 1), ((if Q (y + 1) then (1 : Int) else 0) - (if Q y then (1 : Int) else 0))) =
        ∑ y ∈ Finset.range (D - 1), ((if Q y then (1 : Int) else 0) - (if Q (y + 1) then (1 : Int) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    linarith
  have hlin : (∑ y ∈ Finset.range (D - 1), if Q y ↔ Q (y + 1) then (0 : Int) else 1) +
      (if Q 0 then (1 : Int) else 0) - (if Q (D - 1) then (1 : Int) else 0) =
      (∑ y ∈ Finset.range (D - 1), if Q y ↔ Q (y + 1) then (0 : Int) else 1) +
      ((if Q 0 then (1 : Int) else 0) - (if Q (D - 1) then (1 : Int) else 0)) := by ring
  rw [hlin, hsub, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h1 : Q y <;> by_cases h2 : Q (y + 1) <;> simp [h1, h2]

private lemma exists_step_01 (P : Nat → Prop) [DecidablePred P] :
    ∀ d x1, ¬ P x1 → P (x1 + d) → ∃ x, x1 ≤ x ∧ x < x1 + d ∧ ¬ P x ∧ P (x + 1) := by
  intro d
  induction d with
  | zero => intro x1 h0 h1; exact (h0 h1).elim
  | succ k ih =>
    intro x1 h0 h1
    by_cases hm : P (x1 + 1)
    · exact ⟨x1, le_refl _, by omega, h0, hm⟩
    · have h1' : P ((x1 + 1) + k) := by
        have : (x1 + 1) + k = x1 + (k + 1) := by omega
        rw [this]; exact h1
      obtain ⟨x, hx1, hx2, hnx, hpx⟩ := ih (x1 + 1) hm h1'
      exact ⟨x, by omega, by omega, hnx, hpx⟩

private lemma exists_step_10 (Q : Nat → Prop) [DecidablePred Q] :
    ∀ d y1, Q y1 → ¬ Q (y1 + d) → ∃ y, y1 ≤ y ∧ y < y1 + d ∧ Q y ∧ ¬ Q (y + 1) := by
  intro d
  induction d with
  | zero => intro y1 h0 h1; exact (h1 h0).elim
  | succ k ih =>
    intro y1 h0 h1
    by_cases hm : Q (y1 + 1)
    · have h1' : ¬ Q ((y1 + 1) + k) := by
        have : (y1 + 1) + k = y1 + (k + 1) := by omega
        rw [this]; exact h1
      obtain ⟨y, hy1, hy2, hqy, hnqy⟩ := ih (y1 + 1) hm h1'
      exact ⟨y, by omega, by omega, hqy, hnqy⟩
    · exact ⟨y1, le_refl _, by omega, h0, hm⟩

private lemma two_le_hRow_of_pair (D : Nat) (P : Nat → Prop) [DecidablePred P]
    (x1 x2 : Nat) (h12 : x1 < x2) (hx2 : x2 < D) (h0 : ¬ P x1) (h1 : P x2) :
    (2 : Int) ≤ ∑ x ∈ Finset.range (D - 1), if ¬ P x ∧ P (x + 1) then (2 : Int) else 0 := by
  have h1' : P (x1 + (x2 - x1)) := by
    have : x1 + (x2 - x1) = x2 := by omega
    rw [this]; exact h1
  obtain ⟨x, _, hlt, hnx, hpx⟩ := exists_step_01 P (x2 - x1) x1 h0 h1'
  have hxmem : x ∈ Finset.range (D - 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun x => if ¬ P x ∧ P (x + 1) then (2 : Int) else 0)
    (fun i _ => by split_ifs <;> omega) hxmem
  rw [if_pos ⟨hnx, hpx⟩] at hle
  exact hle

private lemma two_le_vCol_of_pair (D : Nat) (Q : Nat → Prop) [DecidablePred Q]
    (y1 y2 : Nat) (h12 : y1 < y2) (hy2 : y2 < D) (h0 : Q y1) (h1 : ¬ Q y2) :
    (2 : Int) ≤ ∑ y ∈ Finset.range (D - 1), if Q y ∧ ¬ Q (y + 1) then (2 : Int) else 0 := by
  have h1' : ¬ Q (y1 + (y2 - y1)) := by
    have : y1 + (y2 - y1) = y2 := by omega
    rw [this]; exact h1
  obtain ⟨y, _, hlt, hqy, hnqy⟩ := exists_step_10 Q (y2 - y1) y1 h0 h1'
  have hymem : y ∈ Finset.range (D - 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun y => if Q y ∧ ¬ Q (y + 1) then (2 : Int) else 0)
    (fun i _ => by split_ifs <;> omega) hymem
  rw [if_pos ⟨hqy, hnqy⟩] at hle
  exact hle

set_option maxHeartbeats 800000 in
private lemma sparse_mesh_profile_iff (k b : Nat) (hk : 2 ≤ k) (hb : 0 < b) :
    let s := 4 * k
    let l := 2
    let p := b + l
    let D := s * p + b
    let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
    let C := Nat → Nat → Fin 3
    let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))
    let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x = 0 ∨ x = D ∨ y = 0 ∨ y = D →
      (f x y).val = (x + y) % 3
    let step := fun (a c : Fin 3) => if (a.val + 1) % 3 = c.val then (1 : Int) else -1
    let hx := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range l, step (f (x + i) y) (f (x + i + 1) y)
    let vy := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range l, step (f x (y + i)) (f x (y + i + 1))
    let around := fun (f : C) (x y : Nat) =>
      hx f x y + vy f (x + l) y - hx f x (y + l) - vy f x y
    let F := Fin s × Fin s
    let fits := fun (w : F → Int) => ∃ f : C, legal f ∧ rim f ∧
      ∀ i : F, around f (i.1.val * p + b) (i.2.val * p + b) = 6 * w i
    let profile := fun (z : Fin (2 * k) → Int) (h : F) =>
      if h.1.val < k - 1 ∧ h.2.val = 3 * k + h.1.val then (-1 : Int)
      else if h.2.val < k - 1 ∧ h.1.val = 3 * k + h.2.val then 1
      else if h.1.val = h.2.val then
        ∑ i : Fin (2 * k), if h.1.val = k + i.val then z i else 0
      else 0
    ∀ z : Fin (2 * k) → Int,
      fits (profile z) ↔
        (∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ ((k - 1 : Nat) : Int) := by
  intro s l p D mesh C legal rim step hx vy around F fits profile z
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hl : 2 ≤ l := le_refl 2
  have hp : 3 ≤ p := by dsimp [p, l]; omega
  have hD_pos : 1 ≤ D := by dsimp [D, s, p, l]; nlinarith
  let rim0 : C := fun x y => ⟨(x + y) % 3, Nat.mod_lt _ (by decide)⟩
  have hrim0_valid : ∀ i < D, rim0 i 0 ≠ rim0 (i + 1) 0 ∧ rim0 i D ≠ rim0 (i + 1) D ∧
      rim0 0 i ≠ rim0 0 (i + 1) ∧ rim0 D i ≠ rim0 D (i + 1) := by
    intro i _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [rim0] at hv; omega)
  have hdx_rim0 : ∀ x y, step (rim0 x y) (rim0 (x + 1) y) = 1 := by
    intro x y; dsimp [step, rim0]; rw [if_pos (by omega)]
  have hdy_rim0 : ∀ x y, step (rim0 x y) (rim0 x (y + 1)) = 1 := by
    intro x y; dsimp [step, rim0]; rw [if_pos (by omega)]
  have hmain := M2130.main_proof s b l hs hb hl rim0 hrim0_valid
  obtain ⟨pick, hpick_spec, hreal_iff⟩ := hmain
  let loc : F → Nat × Nat := fun a => (a.1.val * p + b, a.2.val * p + b)
  let cells : Finset (Nat × Nat) := (Finset.range D) ×ˢ (Finset.range D)
  let region : Finset (Nat × Nat) → Prop := fun U =>
    U ⊆ cells ∧ ∀ a : F, ∀ x < l, ∀ y < l, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
  let holes : Finset (Nat × Nat) → Finset F := fun U => Finset.univ.filter (fun a : F => loc a ∈ U)
  let crossed : Finset (Nat × Nat) → Nat × Nat → Nat × Nat → Int := fun U v w =>
    if (v ∈ U ↔ w ∈ U) then (0 : Int) else 1
  let boundary : Finset (Nat × Nat) → Int := fun U => ∑ v ∈ cells,
    ((if v.1 + 1 < D then crossed U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossed U v (v.1, v.2 + 1) else 0))
  let charge : Finset (Nat × Nat) → Int := fun U => boundary U + ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then step (rim0 i 0) (rim0 (i + 1) 0) else 0) +
     (if (D - 1, i) ∈ U then step (rim0 D i) (rim0 D (i + 1)) else 0) -
     (if (i, D - 1) ∈ U then step (rim0 i D) (rim0 (i + 1) D) else 0) -
     (if (0, i) ∈ U then step (rim0 0 i) (rim0 0 (i + 1)) else 0))
  let hRow : Finset (Nat × Nat) → Nat → Int := fun U y =>
    ∑ x ∈ Finset.range (D - 1), if (x, y) ∉ U ∧ (x + 1, y) ∈ U then (2 : Int) else 0
  let vCol : Finset (Nat × Nat) → Nat → Int := fun U x =>
    ∑ y ∈ Finset.range (D - 1), if (x, y) ∈ U ∧ (x, y + 1) ∉ U then (2 : Int) else 0
  have hcharge_eq : ∀ U : Finset (Nat × Nat),
      charge U = (∑ y ∈ Finset.range D, hRow U y) + (∑ x ∈ Finset.range D, vCol U x) := by
    intro U
    have hbd_split : boundary U =
        (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range D, if x + 1 < D then crossed U (x, y) (x + 1, y) else 0) +
        (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, if y + 1 < D then crossed U (x, y) (x, y + 1) else 0) := by
      dsimp [boundary, cells]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_product_right]
      · rw [Finset.sum_product]
    have hrim_split : (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then step (rim0 i 0) (rim0 (i + 1) 0) else 0) +
         (if (D - 1, i) ∈ U then step (rim0 D i) (rim0 D (i + 1)) else 0) -
         (if (i, D - 1) ∈ U then step (rim0 i D) (rim0 (i + 1) D) else 0) -
         (if (0, i) ∈ U then step (rim0 0 i) (rim0 0 (i + 1)) else 0))) =
        (∑ y ∈ Finset.range D, ((if (D - 1, y) ∈ U then (1 : Int) else 0) - (if (0, y) ∈ U then (1 : Int) else 0))) +
        (∑ x ∈ Finset.range D, ((if (x, 0) ∈ U then (1 : Int) else 0) - (if (x, D - 1) ∈ U then (1 : Int) else 0))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hdx_rim0, hdy_rim0]
      ring
    dsimp only [charge]
    rw [hbd_split, hrim_split]
    have h1 : (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range D, if x + 1 < D then crossed U (x, y) (x + 1, y) else 0) +
        (∑ y ∈ Finset.range D, ((if (D - 1, y) ∈ U then (1 : Int) else 0) - (if (0, y) ∈ U then (1 : Int) else 0))) =
        ∑ y ∈ Finset.range D, hRow U y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      have hr := row_charge_eq D hD_pos (fun x => (x, y) ∈ U)
      dsimp [hRow, crossed]
      linarith
    have h2 : (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, if y + 1 < D then crossed U (x, y) (x, y + 1) else 0) +
        (∑ x ∈ Finset.range D, ((if (x, 0) ∈ U then (1 : Int) else 0) - (if (x, D - 1) ∈ U then (1 : Int) else 0))) =
        ∑ x ∈ Finset.range D, vCol U x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hc := col_charge_eq D hD_pos (fun y => (x, y) ∈ U)
      dsimp [vCol, crossed]
      linarith
    linarith
  have haround_eq : ∀ f : C, ∀ x y : Nat,
      around f x y = ∑ i ∈ Finset.range l,
        (step (f (x + i) y) (f (x + i + 1) y) + step (f (x + l) (y + i)) (f (x + l) (y + i + 1)) -
         step (f (x + i) (y + l)) (f (x + i + 1) (y + l)) - step (f x (y + i)) (f x (y + i + 1))) := by
    intro f x y
    dsimp [around, hx, vy]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfits_iff : fits (profile z) ↔
      (6 * ∑ a : F, profile z a) = 0 ∧
      ∀ U : Finset (Nat × Nat), region U → 6 * (∑ a ∈ holes U, profile z a) ≤ charge U := by
    have hrim_equiv : ∀ f : C, rim f ↔
        ∀ i ≤ D, f i 0 = rim0 i 0 ∧ f i D = rim0 i D ∧ f 0 i = rim0 0 i ∧ f D i = rim0 D i := by
      intro f
      constructor
      · intro hr i hi
        refine ⟨Fin.ext (hr i hi 0 (Nat.zero_le D) (Or.inr (Or.inr (Or.inl rfl)))),
          Fin.ext (hr i hi D (le_refl D) (Or.inr (Or.inr (Or.inr rfl)))),
          Fin.ext (hr 0 (Nat.zero_le D) i hi (Or.inl rfl)),
          Fin.ext (hr D (le_refl D) i hi (Or.inr (Or.inl rfl)))⟩
      · intro hr x hxD y hyD hbd
        rcases hbd with rfl | rfl | rfl | rfl
        · exact congrArg Fin.val (hr y hyD).2.2.1
        · exact congrArg Fin.val (hr y hyD).2.2.2
        · exact congrArg Fin.val (hr x hxD).1
        · exact congrArg Fin.val (hr x hxD).2.1
    have hstep_c : ∀ u v : Fin 3,
        @ite Int ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) = step u v := by
      intro u v; by_cases h : (u.val + 1) % 3 = v.val <;> simp [step, h]
    have hch_c : ∀ U : Finset (Nat × Nat),
        (∑ v ∈ Finset.range (s * (b + l) + b) ×ˢ Finset.range (s * (b + l) + b),
          ((@ite Int (v.1 + 1 < s * (b + l) + b) (Classical.propDecidable _)
              (@ite Int (v ∈ U ↔ (v.1 + 1, v.2) ∈ U) (Classical.propDecidable _) 0 1) 0) +
           (@ite Int (v.2 + 1 < s * (b + l) + b) (Classical.propDecidable _)
              (@ite Int (v ∈ U ↔ (v.1, v.2 + 1) ∈ U) (Classical.propDecidable _) 0 1) 0))) +
        ∑ i ∈ Finset.range (s * (b + l) + b),
          ((@ite Int ((i, 0) ∈ U) (Classical.propDecidable _)
              (@ite Int (((rim0 i 0).val + 1) % 3 = (rim0 (i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) 0) +
           (@ite Int ((s * (b + l) + b - 1, i) ∈ U) (Classical.propDecidable _)
              (@ite Int (((rim0 (s * (b + l) + b) i).val + 1) % 3 = (rim0 (s * (b + l) + b) (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0) -
           (@ite Int ((i, s * (b + l) + b - 1) ∈ U) (Classical.propDecidable _)
              (@ite Int (((rim0 i (s * (b + l) + b)).val + 1) % 3 = (rim0 (i + 1) (s * (b + l) + b)).val) (Classical.propDecidable _) 1 (-1)) 0) -
           (@ite Int ((0, i) ∈ U) (Classical.propDecidable _)
              (@ite Int (((rim0 0 i).val + 1) % 3 = (rim0 0 (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0)) =
        charge U := by
      intro U
      dsimp only [charge, boundary, crossed, cells, D, p]
      congr 1
      · apply Finset.sum_congr rfl; intro v _
        congr 1
        · by_cases h1 : v.1 + 1 < s * (b + l) + b <;> by_cases h2 : v ∈ U ↔ (v.1 + 1, v.2) ∈ U <;> simp [h1, h2]
        · by_cases h1 : v.2 + 1 < s * (b + l) + b <;> by_cases h2 : v ∈ U ↔ (v.1, v.2 + 1) ∈ U <;> simp [h1, h2]
      · apply Finset.sum_congr rfl; intro i _
        simp only [hstep_c]
    have hreal_fits : fits (profile z) ↔
        (6 * ∑ a : F, profile z a) =
          (∑ i ∈ Finset.range D, (step (rim0 (0 + i) 0) (rim0 (0 + i + 1) 0) +
            step (rim0 (0 + D) (0 + i)) (rim0 (0 + D) (0 + i + 1)) -
            step (rim0 (0 + i) (0 + D)) (rim0 (0 + i + 1) (0 + D)) -
            step (rim0 0 (0 + i)) (rim0 0 (0 + i + 1)))) ∧
        ∀ S : Finset F, 6 * (∑ a ∈ S, profile z a) ≤ charge (pick S) := by
      have h1 := hreal_iff (profile z)
      dsimp only at h1
      simp only [hch_c] at h1
      simp only [hstep_c] at h1
      constructor
      · rintro ⟨f, hleg, hrim, har⟩
        exact h1.mp ⟨f, hleg, (hrim_equiv f).mp hrim, fun a => by rw [← haround_eq]; exact har a⟩
      · intro hcond
        obtain ⟨f, hleg, hrim, har⟩ := h1.mpr hcond
        exact ⟨f, hleg, (hrim_equiv f).mpr hrim, fun a => by rw [haround_eq]; exact har a⟩
    have haround_rim0 : (∑ i ∈ Finset.range D, (step (rim0 (0 + i) 0) (rim0 (0 + i + 1) 0) +
        step (rim0 (0 + D) (0 + i)) (rim0 (0 + D) (0 + i + 1)) -
        step (rim0 (0 + i) (0 + D)) (rim0 (0 + i + 1) (0 + D)) -
        step (rim0 0 (0 + i)) (rim0 0 (0 + i + 1)))) = 0 := by
      apply Finset.sum_eq_zero; intro i _; simp only [hdx_rim0, hdy_rim0]; ring
    rw [hreal_fits, haround_rim0]
    constructor
    · rintro ⟨hsum0, hpick_le⟩
      refine ⟨hsum0, fun U hU => ?_⟩
      have hspec := hpick_spec (holes U)
      dsimp only at hspec
      simp only [hch_c] at hspec
      have hheq : @Finset.filter F (fun a => (a.1.val * (b + l) + b, a.2.val * (b + l) + b) ∈ U)
          (fun _ => Classical.propDecidable _) Finset.univ = holes U := by
        ext a; simp only [holes, loc, p, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans (hpick_le (holes U)) (hspec.2.2 U hU hheq)
    · rintro ⟨hsum0, hU_le⟩
      refine ⟨hsum0, fun S => ?_⟩
      have hspec := hpick_spec S
      dsimp only at hspec
      have hle := hU_le (pick S) hspec.1
      have hheq : holes (pick S) = S := by
        have h1 : holes (pick S) = @Finset.filter F (fun a => (a.1.val * (b + l) + b, a.2.val * (b + l) + b) ∈ pick S)
            (fun _ => Classical.propDecidable _) Finset.univ := by
          ext a; simp only [holes, loc, p, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1.trans hspec.2.1
      rwa [hheq] at hle
  let hNeg : Fin (k - 1) → F := fun t => (⟨t.val, by dsimp [s]; omega⟩, ⟨3 * k + t.val, by dsimp [s]; omega⟩)
  let hPos : Fin (k - 1) → F := fun t => (⟨3 * k + t.val, by dsimp [s]; omega⟩, ⟨t.val, by dsimp [s]; omega⟩)
  let hDiag : Fin (2 * k) → F := fun i => (⟨k + i.val, by dsimp [s]; omega⟩, ⟨k + i.val, by dsimp [s]; omega⟩)
  have hprof_Neg : ∀ t : Fin (k - 1), profile z (hNeg t) = -1 := by
    intro t; dsimp [profile, hNeg]; rw [if_pos ⟨t.isLt, rfl⟩]
  have hprof_Pos : ∀ t : Fin (k - 1), profile z (hPos t) = 1 := by
    intro t; dsimp [profile, hPos]
    rw [if_neg (by omega), if_pos ⟨t.isLt, rfl⟩]
  have hprof_Diag : ∀ i : Fin (2 * k), profile z (hDiag i) = z i := by
    intro i; dsimp [profile, hDiag]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [if_neg (by intro heq; apply hji; apply Fin.ext; omega)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let SNeg : Finset F := Finset.univ.image hNeg
  let SPos : Finset F := Finset.univ.image hPos
  let SDiag : Finset F := Finset.univ.image hDiag
  have hNeg_inj : Function.Injective hNeg := by
    intro t1 t2 heq; apply Fin.ext; exact congrArg (fun a : F => a.1.val) heq
  have hPos_inj : Function.Injective hPos := by
    intro t1 t2 heq; apply Fin.ext; exact congrArg (fun a : F => a.2.val) heq
  have hDiag_inj : Function.Injective hDiag := by
    intro i1 i2 heq; apply Fin.ext; have := congrArg (fun a : F => a.1.val) heq; dsimp [hDiag] at this; omega
  have hprof_other : ∀ a : F, a ∉ SNeg → a ∉ SPos → a ∉ SDiag → profile z a = 0 := by
    intro a hn hp' hd
    dsimp [profile]
    by_cases c1 : a.1.val < k - 1 ∧ a.2.val = 3 * k + a.1.val
    · exfalso; apply hn; exact Finset.mem_image.mpr ⟨⟨a.1.val, c1.1⟩, Finset.mem_univ _, by
        apply Prod.ext <;> apply Fin.ext <;> dsimp [hNeg] <;> omega⟩
    · rw [if_neg c1]
      by_cases c2 : a.2.val < k - 1 ∧ a.1.val = 3 * k + a.2.val
      · exfalso; apply hp'; exact Finset.mem_image.mpr ⟨⟨a.2.val, c2.1⟩, Finset.mem_univ _, by
          apply Prod.ext <;> apply Fin.ext <;> dsimp [hPos] <;> omega⟩
      · rw [if_neg c2]
        by_cases c3 : a.1.val = a.2.val
        · rw [if_pos c3]
          apply Finset.sum_eq_zero; intro i _
          by_cases c4 : a.1.val = k + i.val
          · exfalso; apply hd; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
              apply Prod.ext <;> apply Fin.ext <;> dsimp [hDiag] <;> omega⟩
          · rw [if_neg c4]
        · rw [if_neg c3]
  have hdisj_NP : Disjoint SNeg SPos := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp ha2
    have := congrArg (fun u : F => u.1.val) heq; dsimp [hNeg, hPos] at this; omega
  have hdisj_ND : Disjoint SNeg SDiag := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp ha2
    have := congrArg (fun u : F => u.1.val) heq; dsimp [hNeg, hDiag] at this; omega
  have hdisj_PD : Disjoint SPos SDiag := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp ha1
    obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp ha2
    have := congrArg (fun u : F => u.1.val) heq; dsimp [hPos, hDiag] at this; omega
  have hsum_profile_sub : ∀ S : Finset F,
      ∑ a ∈ S, profile z a =
        ((Finset.univ.filter (fun t : Fin (k - 1) => hPos t ∈ S)).card : Int) -
        ((Finset.univ.filter (fun t : Fin (k - 1) => hNeg t ∈ S)).card : Int) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), z i := by
    intro S
    have hsplit : ∑ a ∈ S, profile z a =
        (∑ a ∈ S ∩ SPos, profile z a) + (∑ a ∈ S ∩ SNeg, profile z a) + (∑ a ∈ S ∩ SDiag, profile z a) := by
      have hsub : ∑ a ∈ S, profile z a = ∑ a ∈ S ∩ (SPos ∪ SNeg ∪ SDiag), profile z a := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro a ha hna
        have hnot : a ∉ SPos ∪ SNeg ∪ SDiag := fun hmem => hna (Finset.mem_inter.mpr ⟨ha, hmem⟩)
        simp only [Finset.mem_union, not_or] at hnot
        exact hprof_other a hnot.1.2 hnot.1.1 hnot.2
      rw [hsub]
      have hdist : S ∩ (SPos ∪ SNeg ∪ SDiag) = (S ∩ SPos) ∪ (S ∩ SNeg) ∪ (S ∩ SDiag) := by
        rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
      rw [hdist]
      have hd1 : Disjoint (S ∩ SPos) (S ∩ SNeg) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_NP.symm
      have hd2 : Disjoint ((S ∩ SPos) ∪ (S ∩ SNeg)) (S ∩ SDiag) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_PD,
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_ND⟩
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hsplit]
    have hP_eq : ∑ a ∈ S ∩ SPos, profile z a =
        ((Finset.univ.filter (fun t : Fin (k - 1) => hPos t ∈ S)).card : Int) := by
      have him : S ∩ SPos = (Finset.univ.filter (fun t : Fin (k - 1) => hPos t ∈ S)).image hPos := by
        ext a; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SPos]
        constructor
        · rintro ⟨haS, t, rfl⟩; exact ⟨t, haS, rfl⟩
        · rintro ⟨t, htS, rfl⟩; exact ⟨htS, t, rfl⟩
      rw [him, Finset.sum_image (fun x _ y _ h => hPos_inj h)]
      simp [hprof_Pos]
    have hN_eq : ∑ a ∈ S ∩ SNeg, profile z a =
        -((Finset.univ.filter (fun t : Fin (k - 1) => hNeg t ∈ S)).card : Int) := by
      have him : S ∩ SNeg = (Finset.univ.filter (fun t : Fin (k - 1) => hNeg t ∈ S)).image hNeg := by
        ext a; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SNeg]
        constructor
        · rintro ⟨haS, t, rfl⟩; exact ⟨t, haS, rfl⟩
        · rintro ⟨t, htS, rfl⟩; exact ⟨htS, t, rfl⟩
      rw [him, Finset.sum_image (fun x _ y _ h => hNeg_inj h)]
      simp [hprof_Neg]
    have hD_eq : ∑ a ∈ S ∩ SDiag, profile z a =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), z i := by
      have him : S ∩ SDiag = (Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S)).image hDiag := by
        ext a; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, SDiag]
        constructor
        · rintro ⟨haS, i, rfl⟩; exact ⟨i, haS, rfl⟩
        · rintro ⟨i, hiS, rfl⟩; exact ⟨hiS, i, rfl⟩
      rw [him, Finset.sum_image (fun x _ y _ h => hDiag_inj h)]
      apply Finset.sum_congr rfl; intro i _; exact hprof_Diag i
    rw [hP_eq, hN_eq, hD_eq]
    ring
  have hsum_profile_univ : ∑ a : F, profile z a = ∑ i : Fin (2 * k), z i := by
    have h := hsum_profile_sub Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true] at h
    rw [h]
    ring
  rw [hfits_iff]
  constructor
  · rintro ⟨hsum0, hU_le⟩
    have hz0 : ∑ i : Fin (2 * k), z i = 0 := by rw [hsum_profile_univ] at hsum0; omega
    have hz1 : ∀ i : Fin (2 * k), (z i).natAbs ≤ 1 := by
      intro i
      let a := hDiag i
      have ha1_lt : (loc a).1 + 2 < D := by
        have := a.1.isLt; dsimp [loc, D, p, l] at *; nlinarith only [this, hb]
      have ha2_lt : (loc a).2 + 2 < D := by
        have := a.2.isLt; dsimp [loc, D, p, l] at *; nlinarith only [this, hb]
      have ha1_pos : 1 ≤ (loc a).1 := by dsimp [loc]; omega
      have ha2_pos : 1 ≤ (loc a).2 := by dsimp [loc]; omega
      let U1 : Finset (Nat × Nat) := cells.filter (fun c =>
        (loc a).1 ≤ c.1 ∧ c.1 ≤ (loc a).1 + 1 ∧ (loc a).2 ≤ c.2 ∧ c.2 ≤ (loc a).2 + 1)
      have hU1_mem : ∀ c : Nat × Nat, c ∈ U1 ↔
          (loc a).1 ≤ c.1 ∧ c.1 ≤ (loc a).1 + 1 ∧ (loc a).2 ≤ c.2 ∧ c.2 ≤ (loc a).2 + 1 := by
        intro c
        simp only [U1, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
      have hU1_reg : region U1 := by
        refine ⟨Finset.filter_subset _ _, fun a' x hx y hy => ?_⟩
        rw [hU1_mem, hU1_mem]
        have h1_iff : ((loc a).1 ≤ (loc a').1 + x ∧ (loc a').1 + x ≤ (loc a).1 + 1) ↔ a'.1.val = a.1.val := by
          dsimp [loc, p, l] at hx ⊢
          rcases lt_trichotomy a'.1.val a.1.val with hlt | heq | hgt
          · constructor
            · rintro ⟨h1, _⟩; nlinarith only [hlt, hx, hb, h1]
            · omega
          · rw [heq]; constructor <;> omega
          · constructor
            · rintro ⟨_, h2⟩; nlinarith only [hgt, hx, hb, h2]
            · omega
        have h2_iff : ((loc a).2 ≤ (loc a').2 + y ∧ (loc a').2 + y ≤ (loc a).2 + 1) ↔ a'.2.val = a.2.val := by
          dsimp [loc, p, l] at hy ⊢
          rcases lt_trichotomy a'.2.val a.2.val with hlt | heq | hgt
          · constructor
            · rintro ⟨h1, _⟩; nlinarith only [hlt, hy, hb, h1]
            · omega
          · rw [heq]; constructor <;> omega
          · constructor
            · rintro ⟨_, h2⟩; nlinarith only [hgt, hy, hb, h2]
            · omega
        have h1_0 : ((loc a).1 ≤ (loc a').1 ∧ (loc a').1 ≤ (loc a).1 + 1) ↔ a'.1.val = a.1.val := by
          dsimp [loc, p, l]
          rcases lt_trichotomy a'.1.val a.1.val with hlt | heq | hgt
          · constructor
            · rintro ⟨h1, _⟩; nlinarith only [hlt, hb, h1]
            · omega
          · rw [heq]; constructor <;> omega
          · constructor
            · rintro ⟨_, h2⟩; nlinarith only [hgt, hb, h2]
            · omega
        have h2_0 : ((loc a).2 ≤ (loc a').2 ∧ (loc a').2 ≤ (loc a).2 + 1) ↔ a'.2.val = a.2.val := by
          dsimp [loc, p, l]
          rcases lt_trichotomy a'.2.val a.2.val with hlt | heq | hgt
          · constructor
            · rintro ⟨h1, _⟩; nlinarith only [hlt, hb, h1]
            · omega
          · rw [heq]; constructor <;> omega
          · constructor
            · rintro ⟨_, h2⟩; nlinarith only [hgt, hb, h2]
            · omega
        dsimp only
        have hL : ((loc a).1 ≤ (loc a').1 + x ∧ (loc a').1 + x ≤ (loc a).1 + 1 ∧
            (loc a).2 ≤ (loc a').2 + y ∧ (loc a').2 + y ≤ (loc a).2 + 1) ↔
            a'.1.val = a.1.val ∧ a'.2.val = a.2.val := by
          constructor
          · rintro ⟨c1, c2, c3, c4⟩; exact ⟨h1_iff.mp ⟨c1, c2⟩, h2_iff.mp ⟨c3, c4⟩⟩
          · rintro ⟨e1, e2⟩; obtain ⟨c1, c2⟩ := h1_iff.mpr e1; obtain ⟨c3, c4⟩ := h2_iff.mpr e2; exact ⟨c1, c2, c3, c4⟩
        have hR : ((loc a).1 ≤ (loc a').1 ∧ (loc a').1 ≤ (loc a).1 + 1 ∧
            (loc a).2 ≤ (loc a').2 ∧ (loc a').2 ≤ (loc a).2 + 1) ↔
            a'.1.val = a.1.val ∧ a'.2.val = a.2.val := by
          constructor
          · rintro ⟨c1, c2, c3, c4⟩; exact ⟨h1_0.mp ⟨c1, c2⟩, h2_0.mp ⟨c3, c4⟩⟩
          · rintro ⟨e1, e2⟩; obtain ⟨c1, c2⟩ := h1_0.mpr e1; obtain ⟨c3, c4⟩ := h2_0.mpr e2; exact ⟨c1, c2, c3, c4⟩
        exact hL.trans hR.symm
      have hU1_holes : holes U1 = {a} := by
        ext a'
        simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hU1_mem]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          dsimp [loc, p, l] at h1 h2 h3 h4
          apply Prod.ext <;> apply Fin.ext
          · rcases lt_trichotomy a'.1.val a.1.val with hlt | heq | hgt
            · exfalso; nlinarith only [hlt, hb, h1]
            · exact heq
            · exfalso; nlinarith only [hgt, hb, h2]
          · rcases lt_trichotomy a'.2.val a.2.val with hlt | heq | hgt
            · exfalso; nlinarith only [hlt, hb, h3]
            · exact heq
            · exfalso; nlinarith only [hgt, hb, h4]
        · rintro rfl; omega
      have hU1_ch : charge U1 ≤ 8 := by
        rw [hcharge_eq]
        have hh : ∑ y ∈ Finset.range D, hRow U1 y ≤ 4 := by
          have hsub : ∑ y ∈ Finset.range D, hRow U1 y =
              ∑ y ∈ ({(loc a).2, (loc a).2 + 1} : Finset Nat), hRow U1 y := by
            symm
            apply Finset.sum_subset
            · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rw [Finset.mem_range]; rcases hy with rfl | rfl <;> omega
            · intro y _ hy
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
              dsimp [hRow]; apply Finset.sum_eq_zero; intro x _
              rw [if_neg]; intro ⟨_, hmem⟩; rw [hU1_mem] at hmem; omega
          rw [hsub, Finset.sum_pair (by omega)]
          have hrow_le : ∀ y, hRow U1 y ≤ 2 := by
            intro y; dsimp [hRow]
            have h1 : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U1 ∧ (x + 1, y) ∈ U1 then (2 : Int) else 0) ≤
                ∑ x ∈ ({(loc a).1 - 1} : Finset Nat), (2 : Int) := by
              have hsubx : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U1 ∧ (x + 1, y) ∈ U1 then (2 : Int) else 0) =
                  ∑ x ∈ ({(loc a).1 - 1} : Finset Nat), (if (x, y) ∉ U1 ∧ (x + 1, y) ∈ U1 then (2 : Int) else 0) := by
                symm; apply Finset.sum_subset
                · intro x hx; rw [Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
                · intro x _ hx; rw [Finset.mem_singleton] at hx
                  rw [if_neg]; intro ⟨hn, hp1⟩; rw [hU1_mem] at hn hp1; apply hn; omega
              rw [hsubx]; apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
            simpa using h1
          linarith [hrow_le (loc a).2, hrow_le ((loc a).2 + 1)]
        have hv : ∑ x ∈ Finset.range D, vCol U1 x ≤ 4 := by
          have hsub : ∑ x ∈ Finset.range D, vCol U1 x =
              ∑ x ∈ ({(loc a).1, (loc a).1 + 1} : Finset Nat), vCol U1 x := by
            symm
            apply Finset.sum_subset
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              dsimp [vCol]; apply Finset.sum_eq_zero; intro y _
              rw [if_neg]; intro ⟨hmem, _⟩; rw [hU1_mem] at hmem; omega
          rw [hsub, Finset.sum_pair (by omega)]
          have hcol_le : ∀ x, vCol U1 x ≤ 2 := by
            intro x; dsimp [vCol]
            have h1 : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U1 ∧ (x, y + 1) ∉ U1 then (2 : Int) else 0) ≤
                ∑ y ∈ ({(loc a).2 + 1} : Finset Nat), (2 : Int) := by
              have hsuby : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U1 ∧ (x, y + 1) ∉ U1 then (2 : Int) else 0) =
                  ∑ y ∈ ({(loc a).2 + 1} : Finset Nat), (if (x, y) ∈ U1 ∧ (x, y + 1) ∉ U1 then (2 : Int) else 0) := by
                symm; apply Finset.sum_subset
                · intro y hy; rw [Finset.mem_singleton] at hy; rw [Finset.mem_range]; omega
                · intro y _ hy; rw [Finset.mem_singleton] at hy
                  rw [if_neg]; intro ⟨hm1, hnp⟩; rw [hU1_mem] at hm1 hnp; apply hnp; omega
              rw [hsuby]; apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
            simpa using h1
          linarith [hcol_le (loc a).1, hcol_le ((loc a).1 + 1)]
        linarith
      have hzi_le : z i ≤ 1 := by
        have hle := hU_le U1 hU1_reg
        rw [hU1_holes, Finset.sum_singleton, hprof_Diag] at hle
        omega
      let U2 : Finset (Nat × Nat) := cells \ U1
      have hU2_reg : region U2 := by
        refine ⟨Finset.sdiff_subset, fun a' x hx y hy => ?_⟩
        have h1 : ((loc a').1 + x, (loc a').2 + y) ∈ cells := by
          have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
          simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l] at hx hy ⊢
          exact ⟨by nlinarith only [h1lt, hx, hb], by nlinarith only [h2lt, hy, hb]⟩
        have h2 : loc a' ∈ cells := by
          have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
          simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l]
          exact ⟨by nlinarith only [h1lt, hb], by nlinarith only [h2lt, hb]⟩
        simp only [U2, Finset.mem_sdiff, h1, h2, true_and]
        exact not_congr (hU1_reg.2 a' x hx y hy)
      have hU2_holes : holes U2 = Finset.univ.erase a := by
        ext a'
        have h2 : loc a' ∈ cells := by
          have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
          simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l]
          exact ⟨by nlinarith only [h1lt, hb], by nlinarith only [h2lt, hb]⟩
        simp only [holes, U2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, h2, Finset.mem_erase]
        have hiff : loc a' ∈ U1 ↔ a' = a := by
          have := Finset.ext_iff.mp hU1_holes a'
          simpa [holes] using this
        rw [hiff]
        simp
      have hU2_ch : charge U2 ≤ 8 := by
        rw [hcharge_eq]
        have hU2_mem : ∀ x < D, ∀ y < D, (x, y) ∈ U2 ↔ (x, y) ∉ U1 := by
          intro x hxD y hyD
          have hc : (x, y) ∈ cells := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hxD, Finset.mem_range.mpr hyD⟩
          simp [U2, hc]
        have hh : ∑ y ∈ Finset.range D, hRow U2 y ≤ 4 := by
          have hsub : ∑ y ∈ Finset.range D, hRow U2 y =
              ∑ y ∈ ({(loc a).2, (loc a).2 + 1} : Finset Nat), hRow U2 y := by
            symm; apply Finset.sum_subset
            · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rw [Finset.mem_range]; rcases hy with rfl | rfl <;> omega
            · intro y hyD hy
              rw [Finset.mem_range] at hyD
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
              dsimp [hRow]; apply Finset.sum_eq_zero; intro x hxD
              rw [Finset.mem_range] at hxD
              rw [if_neg]; intro ⟨hn, _⟩
              rw [hU2_mem x (by omega) y hyD, not_not, hU1_mem] at hn; omega
          rw [hsub, Finset.sum_pair (by omega)]
          have hrow_le : ∀ y < D, hRow U2 y ≤ 2 := by
            intro y hyD; dsimp [hRow]
            have h1 : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U2 ∧ (x + 1, y) ∈ U2 then (2 : Int) else 0) ≤
                ∑ x ∈ ({(loc a).1 + 1} : Finset Nat), (2 : Int) := by
              have hsubx : ∑ x ∈ Finset.range (D - 1), (if (x, y) ∉ U2 ∧ (x + 1, y) ∈ U2 then (2 : Int) else 0) =
                  ∑ x ∈ ({(loc a).1 + 1} : Finset Nat), (if (x, y) ∉ U2 ∧ (x + 1, y) ∈ U2 then (2 : Int) else 0) := by
                symm; apply Finset.sum_subset
                · intro x hx; rw [Finset.mem_singleton] at hx; rw [Finset.mem_range]; omega
                · intro x hxD hx; rw [Finset.mem_range] at hxD; rw [Finset.mem_singleton] at hx
                  rw [if_neg]; intro ⟨hn, hp1⟩
                  rw [hU2_mem x (by omega) y hyD, not_not, hU1_mem] at hn
                  rw [hU2_mem (x + 1) (by omega) y hyD, hU1_mem] at hp1
                  apply hp1; omega
              rw [hsubx]; apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
            simpa using h1
          linarith [hrow_le (loc a).2 (by omega), hrow_le ((loc a).2 + 1) (by omega)]
        have hv : ∑ x ∈ Finset.range D, vCol U2 x ≤ 4 := by
          have hsub : ∑ x ∈ Finset.range D, vCol U2 x =
              ∑ x ∈ ({(loc a).1, (loc a).1 + 1} : Finset Nat), vCol U2 x := by
            symm; apply Finset.sum_subset
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
            · intro x hxD hx
              rw [Finset.mem_range] at hxD
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              dsimp [vCol]; apply Finset.sum_eq_zero; intro y hyD
              rw [Finset.mem_range] at hyD
              rw [if_neg]; intro ⟨_, hnp⟩
              rw [hU2_mem x hxD (y + 1) (by omega), not_not, hU1_mem] at hnp; omega
          rw [hsub, Finset.sum_pair (by omega)]
          have hcol_le : ∀ x < D, vCol U2 x ≤ 2 := by
            intro x hxD; dsimp [vCol]
            have h1 : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U2 ∧ (x, y + 1) ∉ U2 then (2 : Int) else 0) ≤
                ∑ y ∈ ({(loc a).2 - 1} : Finset Nat), (2 : Int) := by
              have hsuby : ∑ y ∈ Finset.range (D - 1), (if (x, y) ∈ U2 ∧ (x, y + 1) ∉ U2 then (2 : Int) else 0) =
                  ∑ y ∈ ({(loc a).2 - 1} : Finset Nat), (if (x, y) ∈ U2 ∧ (x, y + 1) ∉ U2 then (2 : Int) else 0) := by
                symm; apply Finset.sum_subset
                · intro y hy; rw [Finset.mem_singleton] at hy; rw [Finset.mem_range]; omega
                · intro y hyD hy; rw [Finset.mem_range] at hyD; rw [Finset.mem_singleton] at hy
                  rw [if_neg]; intro ⟨hm1, hnp⟩
                  rw [hU2_mem x hxD y (by omega), hU1_mem] at hm1
                  rw [hU2_mem x hxD (y + 1) (by omega), not_not, hU1_mem] at hnp
                  apply hm1; omega
              rw [hsuby]; apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
            simpa using h1
          linarith [hcol_le (loc a).1 (by omega), hcol_le ((loc a).1 + 1) (by omega)]
        linarith
      have hzi_ge : -1 ≤ z i := by
        have hle := hU_le U2 hU2_reg
        rw [hU2_holes] at hle
        have her := Finset.add_sum_erase Finset.univ (profile z) (Finset.mem_univ a)
        rw [hsum_profile_univ, hz0, hprof_Diag] at her
        linarith
      omega
    have hzp : ∑ i : Fin (2 * k), max 0 (z i) ≤ ((k - 1 : Nat) : Int) := by
      let A : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => z i = 1)
      have hpos_card : ∑ i : Fin (2 * k), max 0 (z i) = (A.card : Int) := by
        have : ∑ i : Fin (2 * k), max 0 (z i) = ∑ i : Fin (2 * k), if z i = 1 then (1 : Int) else 0 := by
          apply Finset.sum_congr rfl; intro i _; have := hz1 i; simp only [max_def]; split_ifs <;> omega
        rw [this]; simp [A]
      rw [hpos_card]
      by_cases hA : A.Nonempty
      · obtain ⟨i0, hi0⟩ := hA
        let UA : Finset (Nat × Nat) := cells.filter (fun c =>
          ∃ i ∈ A, c.1 ≤ (k + i.val) * p + b + 1 ∧ (k + i.val) * p + b ≤ c.2)
        have hUA_reg : region UA := by
          refine ⟨Finset.filter_subset _ _, fun a' x hx y hy => ?_⟩
          have h1 : ((loc a').1 + x, (loc a').2 + y) ∈ cells := by
            have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
            simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l] at hx hy ⊢
            exact ⟨by nlinarith only [h1lt, hx, hb], by nlinarith only [h2lt, hy, hb]⟩
          have h2 : loc a' ∈ cells := by
            have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
            simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l]
            exact ⟨by nlinarith only [h1lt, hb], by nlinarith only [h2lt, hb]⟩
          simp only [UA, Finset.mem_filter, h1, h2, true_and, loc]
          constructor
          · rintro ⟨i, hiA, hle1, hle2⟩
            have hle1' : a'.1.val ≤ k + i.val := by
              by_contra hgt; dsimp [p, l] at hle1; nlinarith only [hgt, hb, hle1]
            have hle2' : k + i.val ≤ a'.2.val := by
              by_contra hlt; dsimp [p, l] at hle2 hy; nlinarith only [hlt, hb, hy, hle2]
            exact ⟨i, hiA, by dsimp [p, l]; nlinarith only [hle1', hb], by dsimp [p, l]; nlinarith only [hle2', hb]⟩
          · rintro ⟨i, hiA, hle1, hle2⟩
            have hle1' : a'.1.val ≤ k + i.val := by
              by_contra hgt; dsimp [p, l] at hle1; nlinarith only [hgt, hb, hle1]
            have hle2' : k + i.val ≤ a'.2.val := by
              by_contra hlt; dsimp [p, l] at hle2; nlinarith only [hlt, hb, hle2]
            exact ⟨i, hiA, by dsimp [p, l] at hx ⊢; nlinarith only [hle1', hx, hb], by dsimp [p, l]; nlinarith only [hle2', hb]⟩
        have hUA_ch : charge UA = 0 := by
          rw [hcharge_eq]
          have hh : ∑ y ∈ Finset.range D, hRow UA y = 0 := by
            apply Finset.sum_eq_zero; intro y hyD; rw [Finset.mem_range] at hyD
            dsimp [hRow]; apply Finset.sum_eq_zero; intro x hxD; rw [Finset.mem_range] at hxD
            rw [if_neg]; intro ⟨hn, hp1⟩
            apply hn
            simp only [UA, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range] at hp1 ⊢
            obtain ⟨_, i, hiA, h1, h2⟩ := hp1
            exact ⟨⟨by omega, hyD⟩, i, hiA, by omega, h2⟩
          have hv : ∑ x ∈ Finset.range D, vCol UA x = 0 := by
            apply Finset.sum_eq_zero; intro x hxD; rw [Finset.mem_range] at hxD
            dsimp [vCol]; apply Finset.sum_eq_zero; intro y hyD; rw [Finset.mem_range] at hyD
            rw [if_neg]; intro ⟨hm1, hnp⟩
            apply hnp
            simp only [UA, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range] at hm1 ⊢
            obtain ⟨_, i, hiA, h1, h2⟩ := hm1
            exact ⟨⟨hxD, by omega⟩, i, hiA, h1, by omega⟩
          rw [hh, hv]; ring
        have hUA_hole_iff : ∀ a' : F, a' ∈ holes UA ↔ ∃ i ∈ A, a'.1.val ≤ k + i.val ∧ k + i.val ≤ a'.2.val := by
          intro a'
          have h2 : loc a' ∈ cells := by
            have h1lt := a'.1.isLt; have h2lt := a'.2.isLt
            simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, l]
            exact ⟨by nlinarith only [h1lt, hb], by nlinarith only [h2lt, hb]⟩
          simp only [holes, UA, Finset.mem_filter, Finset.mem_univ, true_and, h2, loc]
          constructor
          · rintro ⟨i, hiA, h1, h2'⟩
            have ha1 : a'.1.val ≤ k + i.val := by
              by_contra hgt; dsimp [p, l] at h1; nlinarith only [hgt, hb, h1]
            have ha2 : k + i.val ≤ a'.2.val := by
              by_contra hlt; dsimp [p, l] at h2'; nlinarith only [hlt, hb, h2']
            exact ⟨i, hiA, ha1, ha2⟩
          · rintro ⟨i, hiA, h1, h2'⟩
            exact ⟨i, hiA, by dsimp [p, l]; nlinarith only [h1, hb], by dsimp [p, l]; nlinarith only [h2', hb]⟩
        have hUA_sum : ∑ a' ∈ holes UA, profile z a' = (A.card : Int) - ((k - 1 : Nat) : Int) := by
          rw [hsum_profile_sub]
          have hP0 : Finset.univ.filter (fun t : Fin (k - 1) => hPos t ∈ holes UA) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hUA_hole_iff, hPos]
            rintro ⟨i, _, h1, _⟩; have := i.isLt; omega
          have hNall : Finset.univ.filter (fun t : Fin (k - 1) => hNeg t ∈ holes UA) = Finset.univ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hUA_hole_iff, hNeg]
            exact ⟨i0, hi0, by have := t.isLt; omega, by have := i0.isLt; omega⟩
          have hDA : Finset.univ.filter (fun j : Fin (2 * k) => hDiag j ∈ holes UA) = A := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hUA_hole_iff, hDiag]
            constructor
            · rintro ⟨i, hiA, h1, h2'⟩; have : j = i := Fin.ext (by omega); rwa [this]
            · intro hjA; exact ⟨j, hjA, le_refl _, le_refl _⟩
          rw [hP0, hNall, hDA, Finset.card_empty, Finset.card_univ, Fintype.card_fin]
          have hsumA : ∑ i ∈ A, z i = (A.card : Int) := by
            have : ∑ i ∈ A, z i = ∑ _i ∈ A, (1 : Int) :=
              Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
            rw [this]; simp
          rw [hsumA]; omega
        have hle := hU_le UA hUA_reg
        rw [hUA_ch, hUA_sum] at hle
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        rw [hA, Finset.card_empty]
        omega
    exact ⟨hz1, hz0, hzp⟩
  · rintro ⟨hz1, hz0, hzp⟩
    refine ⟨by rw [hsum_profile_univ, hz0]; ring, fun U hU => ?_⟩
    let S := holes U
    let PS : Finset (Fin (k - 1)) := Finset.univ.filter (fun t => hPos t ∈ S)
    let NS : Finset (Fin (k - 1)) := Finset.univ.filter (fun t => hNeg t ∈ S)
    let Nout : Finset (Fin (k - 1)) := Finset.univ.filter (fun t => hNeg t ∉ S)
    let AS : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => hDiag i ∈ S ∧ z i = 1)
    let BS : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => hDiag i ∈ S ∧ z i = -1)
    let Bout : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => hDiag i ∉ S ∧ z i = -1)
    let Ap : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => z i = 1)
    let Bm : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => z i = -1)
    have hM_eq : (Ap.card : Int) = (Bm.card : Int) := by
      have hdecomp : ∑ i : Fin (2 * k), z i = (Ap.card : Int) - (Bm.card : Int) := by
        have : ∑ i : Fin (2 * k), z i = ∑ i : Fin (2 * k), ((if z i = 1 then (1 : Int) else 0) - (if z i = -1 then (1 : Int) else 0)) := by
          apply Finset.sum_congr rfl; intro i _; have := hz1 i; split_ifs <;> omega
        rw [this, Finset.sum_sub_distrib]; simp [Ap, Bm]
      omega
    have hM_le : (Ap.card : Int) ≤ ((k - 1 : Nat) : Int) := by
      have : ∑ i : Fin (2 * k), max 0 (z i) = (Ap.card : Int) := by
        have h1 : ∑ i : Fin (2 * k), max 0 (z i) = ∑ i : Fin (2 * k), if z i = 1 then (1 : Int) else 0 := by
          apply Finset.sum_congr rfl; intro i _; have := hz1 i; simp only [max_def]; split_ifs <;> omega
        rw [h1]; simp [Ap]
      linarith
    have hAS_le : AS.card ≤ Ap.card :=
      Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
    have hBm_split : BS.card + Bout.card = Bm.card := by
      have hd : Disjoint BS Bout := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      have hu : BS ∪ Bout = Bm := by
        ext i; simp only [BS, Bout, Bm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hN_split : NS.card + Nout.card = k - 1 := by
      have hd : Disjoint NS Nout := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : NS ∪ Nout = Finset.univ := by
        ext t; simp only [NS, Nout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    have hPS_le : PS.card ≤ k - 1 := by
      calc PS.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_le_univ _
        _ = k - 1 := Fintype.card_fin _
    have hNout_le : Nout.card ≤ k - 1 := by omega
    have hW_eq : ∑ a ∈ S, profile z a =
        (PS.card : Int) + (AS.card : Int) + (Bout.card : Int) + (Nout.card : Int) -
        ((k - 1 : Nat) : Int) - (Ap.card : Int) := by
      rw [hsum_profile_sub S]
      have hdiag_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), z i =
          (AS.card : Int) - (BS.card : Int) := by
        have : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), z i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S),
              ((if z i = 1 then (1 : Int) else 0) - (if z i = -1 then (1 : Int) else 0)) := by
          apply Finset.sum_congr rfl; intro i _; have := hz1 i; split_ifs <;> omega
        rw [this, Finset.sum_sub_distrib]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), (if z i = 1 then (1 : Int) else 0) =
            (AS.card : Int) := by
          rw [Finset.sum_boole]; congr 2; ext i; simp [AS]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => hDiag i ∈ S), (if z i = -1 then (1 : Int) else 0) =
            (BS.card : Int) := by
          rw [Finset.sum_boole]; congr 2; ext i; simp [BS]
        rw [h1, h2]
      rw [hdiag_sum]
      change (PS.card : Int) - (NS.card : Int) + ((AS.card : Int) - (BS.card : Int)) = _
      omega
    let rInd : Fin s → Fin 2 → Int := fun j δ => if 2 ≤ hRow U (j.val * p + b + δ.val) then 1 else 0
    let cInd : Fin s → Fin 2 → Int := fun i δ => if 2 ≤ vCol U (i.val * p + b + δ.val) then 1 else 0
    let score : F → Int := fun a => cInd a.1 0 + cInd a.1 1 + rInd a.2 0 + rInd a.2 1
    have hscore_bounds : ∀ a : F, 0 ≤ score a ∧ score a ≤ 4 := by
      intro a; dsimp [score, cInd, rInd]; split_ifs <;> omega
    have hcross : ∀ u v : F, u ∈ S → v ∉ S → v.1.val < u.1.val → u.2.val < v.2.val →
        4 ≤ score u + score v := by
      intro u v hu hv h1 h2
      have hpair : ∀ δ : Fin 2, 1 ≤ cInd u.1 δ + rInd v.2 δ ∧ 1 ≤ rInd u.2 δ + cInd v.1 δ := by
        intro δ
        have hu_in : ((loc u).1 + δ.val, (loc u).2 + δ.val) ∈ U :=
          (hU.2 u δ.val δ.isLt δ.val δ.isLt).mpr (Finset.mem_filter.mp hu).2
        have hv_out : ((loc v).1 + δ.val, (loc v).2 + δ.val) ∉ U := by
          intro hm; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU.2 v δ.val δ.isLt δ.val δ.isLt).mp hm⟩)
        let xu := (loc u).1 + δ.val
        let yu := (loc u).2 + δ.val
        let xv := (loc v).1 + δ.val
        let yv := (loc v).2 + δ.val
        have hxu_lt : xu < D := by
          have hu1 := u.1.isLt; have hd := δ.isLt; dsimp [xu, loc, D, p, l] at *; nlinarith only [hu1, hd, hb]
        have hyv_lt : yv < D := by
          have hv2 := v.2.isLt; have hd := δ.isLt; dsimp [yv, loc, D, p, l] at *; nlinarith only [hv2, hd, hb]
        have hxv_lt : xv < xu := by dsimp [xv, xu, loc, p, l]; nlinarith only [h1, hb]
        have hyu_lt : yu < yv := by dsimp [yu, yv, loc, p, l]; nlinarith only [h2, hb]
        constructor
        · by_cases hm : (xu, yv) ∈ U
          · have hr : 2 ≤ hRow U yv := two_le_hRow_of_pair D (fun x => (x, yv) ∈ U) xv xu hxv_lt hxu_lt hv_out hm
            dsimp [cInd, rInd]; rw [if_pos hr]; split_ifs <;> omega
          · have hc : 2 ≤ vCol U xu := two_le_vCol_of_pair D (fun y => (xu, y) ∈ U) yu yv hyu_lt hyv_lt hu_in hm
            dsimp [cInd, rInd]; rw [if_pos hc]; split_ifs <;> omega
        · by_cases hm : (xv, yu) ∈ U
          · have hc : 2 ≤ vCol U xv := two_le_vCol_of_pair D (fun y => (xv, y) ∈ U) yu yv hyu_lt hyv_lt hm hv_out
            dsimp [cInd, rInd]; rw [if_pos hc]; split_ifs <;> omega
          · have hr : 2 ≤ hRow U yu := two_le_hRow_of_pair D (fun x => (x, yu) ∈ U) xv xu hxv_lt hxu_lt hm hu_in
            dsimp [cInd, rInd]; rw [if_pos hr]; split_ifs <;> omega
      have h0 := hpair 0; have h1' := hpair 1
      dsimp [score]; omega
    let T1 : Finset F := PS.image hPos
    let T2 : Finset F := AS.image hDiag
    let T3 : Finset F := Bout.image hDiag
    let T4 : Finset F := Nout.image hNeg
    have hT_disj12 : Disjoint T1 T2 := Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _)) hdisj_PD
    have hT_disj13 : Disjoint T1 T3 := Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _)) hdisj_PD
    have hT_disj14 : Disjoint T1 T4 := Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _)) hdisj_NP.symm
    have hT_disj23 : Disjoint T2 T3 := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp ha2
      have h12 := hDiag_inj heq; subst h12
      have := (Finset.mem_filter.mp hi1).2.2
      have := (Finset.mem_filter.mp hi2).2.2
      omega
    have hT_disj24 : Disjoint T2 T4 := Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _)) hdisj_ND.symm
    have hT_disj34 : Disjoint T3 T4 := Disjoint.mono (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _)) hdisj_ND.symm
    let T : Finset F := T1 ∪ T2 ∪ T3 ∪ T4
    have hT_col_inj : ∀ u ∈ T, ∀ v ∈ T, u.1 = v.1 → u = v := by
      intro u hu v hv heq
      have hmem_case : ∀ w ∈ T, (∃ t, w = hPos t) ∨ (∃ i, w = hDiag i) ∨ (∃ t, w = hNeg t) := by
        intro w hw; simp only [T, Finset.mem_union, T1, T2, T3, T4, Finset.mem_image] at hw
        rcases hw with ((⟨t, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨t, _, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, rfl⟩)
      have hv1 := congrArg Fin.val heq
      rcases hmem_case u hu with ⟨t1, rfl⟩ | ⟨i1, rfl⟩ | ⟨t1, rfl⟩ <;>
        rcases hmem_case v hv with ⟨t2, rfl⟩ | ⟨i2, rfl⟩ | ⟨t2, rfl⟩
      · have : t1 = t2 := Fin.ext (by dsimp [hPos] at hv1; omega); rw [this]
      · dsimp [hPos, hDiag] at hv1; have := i2.isLt; omega
      · dsimp [hPos, hNeg] at hv1; have := t2.isLt; omega
      · dsimp [hPos, hDiag] at hv1; have := i1.isLt; omega
      · have : i1 = i2 := Fin.ext (by dsimp [hDiag] at hv1; omega); rw [this]
      · dsimp [hDiag, hNeg] at hv1; have := t2.isLt; omega
      · dsimp [hNeg, hPos] at hv1; have := t1.isLt; omega
      · dsimp [hNeg, hDiag] at hv1; have := t1.isLt; omega
      · have : t1 = t2 := Fin.ext (by dsimp [hNeg] at hv1; omega); rw [this]
    have hT_row_inj : ∀ u ∈ T, ∀ v ∈ T, u.2 = v.2 → u = v := by
      intro u hu v hv heq
      have hmem_case : ∀ w ∈ T, (∃ t, w = hPos t) ∨ (∃ i, w = hDiag i) ∨ (∃ t, w = hNeg t) := by
        intro w hw; simp only [T, Finset.mem_union, T1, T2, T3, T4, Finset.mem_image] at hw
        rcases hw with ((⟨t, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨t, _, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, rfl⟩)
      have hv2 := congrArg Fin.val heq
      rcases hmem_case u hu with ⟨t1, rfl⟩ | ⟨i1, rfl⟩ | ⟨t1, rfl⟩ <;>
        rcases hmem_case v hv with ⟨t2, rfl⟩ | ⟨i2, rfl⟩ | ⟨t2, rfl⟩
      · have : t1 = t2 := Fin.ext (by dsimp [hPos] at hv2; omega); rw [this]
      · dsimp [hPos, hDiag] at hv2; have := t1.isLt; omega
      · dsimp [hPos, hNeg] at hv2; have := t1.isLt; omega
      · dsimp [hPos, hDiag] at hv2; have := t2.isLt; omega
      · have : i1 = i2 := Fin.ext (by dsimp [hDiag] at hv2; omega); rw [this]
      · dsimp [hDiag, hNeg] at hv2; have := i1.isLt; omega
      · dsimp [hNeg, hPos] at hv2; have := t2.isLt; omega
      · dsimp [hNeg, hDiag] at hv2; have := i2.isLt; omega
      · have : t1 = t2 := Fin.ext (by dsimp [hNeg] at hv2; omega); rw [this]
    have hcharge_T : 2 * ∑ a ∈ T, score a ≤ charge U := by
      rw [hcharge_eq]
      have hcol_le : ∑ a ∈ T, (2 * cInd a.1 0 + 2 * cInd a.1 1) ≤ ∑ x ∈ Finset.range D, vCol U x := by
        let fCol : F × Fin 2 → Nat := fun q => q.1.1.val * p + b + q.2.val
        have hfCol_inj : Set.InjOn fCol ((T ×ˢ (Finset.univ : Finset (Fin 2)) : Finset (F × Fin 2)) : Set (F × Fin 2)) := by
          rintro ⟨u1, d1⟩ h1 ⟨u2, d2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
          dsimp [fCol] at heq
          have hd1 := d1.isLt; have hd2 := d2.isLt
          have h12 : u1.1 = u2.1 := Fin.ext (by
            dsimp [p, l] at heq ⊢
            rcases lt_trichotomy u1.1.val u2.1.val with hlt | he | hgt
            · exfalso; nlinarith only [hlt, hd1, hd2, hb, heq]
            · exact he
            · exfalso; nlinarith only [hgt, hd1, hd2, hb, heq])
          have hu12 : u1 = u2 := hT_col_inj u1 h1 u2 h2 h12
          subst hu12
          have hd12 : d1 = d2 := Fin.ext (by omega)
          rw [hd12]
        have hsub_rng : (T ×ˢ (Finset.univ : Finset (Fin 2))).image fCol ⊆ Finset.range D := by
          intro x hx
          obtain ⟨⟨u, d⟩, _, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range]
          have hu1 := u.1.isLt; have hd := d.isLt; dsimp [fCol, D, p, l] at *; nlinarith only [hu1, hd, hb]
        have hsum_img : ∑ q ∈ T ×ˢ (Finset.univ : Finset (Fin 2)), vCol U (fCol q) ≤ ∑ x ∈ Finset.range D, vCol U x := by
          rw [← Finset.sum_image hfCol_inj]
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub_rng
          intro x _ _; dsimp [vCol]; exact Finset.sum_nonneg (fun y _ => by split_ifs <;> omega)
        have hsum_prod : ∑ a ∈ T, (2 * cInd a.1 0 + 2 * cInd a.1 1) ≤
            ∑ q ∈ T ×ˢ (Finset.univ : Finset (Fin 2)), vCol U (fCol q) := by
          rw [Finset.sum_product]
          apply Finset.sum_le_sum; intro u _
          rw [Fin.sum_univ_two]
          have h0 : 2 * cInd u.1 0 ≤ vCol U (fCol (u, 0)) := by
            dsimp [cInd, fCol]; split_ifs with h
            · linarith
            · exact Finset.sum_nonneg (fun y _ => by split_ifs <;> omega)
          have h1 : 2 * cInd u.1 1 ≤ vCol U (fCol (u, 1)) := by
            dsimp [cInd, fCol]; split_ifs with h
            · linarith
            · exact Finset.sum_nonneg (fun y _ => by split_ifs <;> omega)
          linarith
        exact le_trans hsum_prod hsum_img
      have hrow_le : ∑ a ∈ T, (2 * rInd a.2 0 + 2 * rInd a.2 1) ≤ ∑ y ∈ Finset.range D, hRow U y := by
        let fRow : F × Fin 2 → Nat := fun q => q.1.2.val * p + b + q.2.val
        have hfRow_inj : Set.InjOn fRow ((T ×ˢ (Finset.univ : Finset (Fin 2)) : Finset (F × Fin 2)) : Set (F × Fin 2)) := by
          rintro ⟨u1, d1⟩ h1 ⟨u2, d2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
          dsimp [fRow] at heq
          have hd1 := d1.isLt; have hd2 := d2.isLt
          have h12 : u1.2 = u2.2 := Fin.ext (by
            dsimp [p, l] at heq ⊢
            rcases lt_trichotomy u1.2.val u2.2.val with hlt | he | hgt
            · exfalso; nlinarith only [hlt, hd1, hd2, hb, heq]
            · exact he
            · exfalso; nlinarith only [hgt, hd1, hd2, hb, heq])
          have hu12 : u1 = u2 := hT_row_inj u1 h1 u2 h2 h12
          subst hu12
          have hd12 : d1 = d2 := Fin.ext (by omega)
          rw [hd12]
        have hsub_rng : (T ×ˢ (Finset.univ : Finset (Fin 2))).image fRow ⊆ Finset.range D := by
          intro y hy
          obtain ⟨⟨u, d⟩, _, rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_range]
          have hu2 := u.2.isLt; have hd := d.isLt; dsimp [fRow, D, p, l] at *; nlinarith only [hu2, hd, hb]
        have hsum_img : ∑ q ∈ T ×ˢ (Finset.univ : Finset (Fin 2)), hRow U (fRow q) ≤ ∑ y ∈ Finset.range D, hRow U y := by
          rw [← Finset.sum_image hfRow_inj]
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub_rng
          intro y _ _; dsimp [hRow]; exact Finset.sum_nonneg (fun x _ => by split_ifs <;> omega)
        have hsum_prod : ∑ a ∈ T, (2 * rInd a.2 0 + 2 * rInd a.2 1) ≤
            ∑ q ∈ T ×ˢ (Finset.univ : Finset (Fin 2)), hRow U (fRow q) := by
          rw [Finset.sum_product]
          apply Finset.sum_le_sum; intro u _
          rw [Fin.sum_univ_two]
          have h0 : 2 * rInd u.2 0 ≤ hRow U (fRow (u, 0)) := by
            dsimp [rInd, fRow]; split_ifs with h
            · linarith
            · exact Finset.sum_nonneg (fun x _ => by split_ifs <;> omega)
          have h1 : 2 * rInd u.2 1 ≤ hRow U (fRow (u, 1)) := by
            dsimp [rInd, fRow]; split_ifs with h
            · linarith
            · exact Finset.sum_nonneg (fun x _ => by split_ifs <;> omega)
          linarith
        exact le_trans hsum_prod hsum_img
      have htot : 2 * ∑ a ∈ T, score a =
          (∑ a ∈ T, (2 * cInd a.1 0 + 2 * cInd a.1 1)) + (∑ a ∈ T, (2 * rInd a.2 0 + 2 * rInd a.2 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; dsimp [score]; ring
      linarith
    have hsumT_split : ∑ a ∈ T, score a =
        (∑ a ∈ T1, score a) + (∑ a ∈ T2, score a) + (∑ a ∈ T3, score a) + (∑ a ∈ T4, score a) := by
      have hd12 : Disjoint T1 T2 := hT_disj12
      have hd123 : Disjoint (T1 ∪ T2) T3 := Finset.disjoint_union_left.mpr ⟨hT_disj13, hT_disj23⟩
      have hd1234 : Disjoint (T1 ∪ T2 ∪ T3) T4 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hT_disj14, hT_disj24⟩, hT_disj34⟩
      dsimp [T]
      rw [Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
    have hT1_card : T1.card = PS.card := Finset.card_image_of_injective _ hPos_inj
    have hT2_card : T2.card = AS.card := Finset.card_image_of_injective _ hDiag_inj
    have hT3_card : T3.card = Bout.card := Finset.card_image_of_injective _ hDiag_inj
    have hT4_card : T4.card = Nout.card := Finset.card_image_of_injective _ hNeg_inj
    have hmin_T1 : ∃ pi : Int, 0 ≤ pi ∧ pi ≤ 4 ∧
        ((T1.card : Int) * pi ≤ ∑ a ∈ T1, score a) ∧
        (T1.Nonempty → ∃ u ∈ T1, score u = pi) ∧ (¬ T1.Nonempty → pi = 4) := by
      by_cases h1 : T1.Nonempty
      · obtain ⟨u, hu, hmin⟩ := M2130.exists_min_int T1 h1 score
        refine ⟨score u, (hscore_bounds u).1, (hscore_bounds u).2, ?_, fun _ => ⟨u, hu, rfl⟩, fun hn => (hn h1).elim⟩
        have hle : ∑ _a ∈ T1, score u ≤ ∑ a ∈ T1, score a := Finset.sum_le_sum (fun a ha => hmin a ha)
        simpa using hle
      · have h1e : T1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
        exact ⟨4, by omega, le_refl _, by simp [h1e], fun hne => (h1 hne).elim, fun _ => rfl⟩
    have hmin_T4 : ∃ mu : Int, 0 ≤ mu ∧ mu ≤ 4 ∧
        ((T4.card : Int) * mu ≤ ∑ a ∈ T4, score a) ∧
        (T4.Nonempty → ∃ v ∈ T4, score v = mu) ∧ (¬ T4.Nonempty → mu = 4) := by
      by_cases h4 : T4.Nonempty
      · obtain ⟨v, hv, hmin⟩ := M2130.exists_min_int T4 h4 score
        refine ⟨score v, (hscore_bounds v).1, (hscore_bounds v).2, ?_, fun _ => ⟨v, hv, rfl⟩, fun hn => (hn h4).elim⟩
        have hle : ∑ _a ∈ T4, score v ≤ ∑ a ∈ T4, score a := Finset.sum_le_sum (fun a ha => hmin a ha)
        simpa using hle
      · have h4e : T4 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h4
        exact ⟨4, by omega, le_refl _, by simp [h4e], fun hne => (h4 hne).elim, fun _ => rfl⟩
    obtain ⟨pi, hpi0, hpi4, hpi_sum, hpi_wit, hpi_emp⟩ := hmin_T1
    obtain ⟨mu, hmu0, hmu4, hmu_sum, hmu_wit, hmu_emp⟩ := hmin_T4
    have hpimu : 4 ≤ pi + mu := by
      by_cases h1 : T1.Nonempty
      · by_cases h4 : T4.Nonempty
        · obtain ⟨u, hu, hsu⟩ := hpi_wit h1
          obtain ⟨v, hv, hsv⟩ := hmu_wit h4
          obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨t4, ht4, rfl⟩ := Finset.mem_image.mp hv
          have hc := hcross (hPos t1) (hNeg t4) (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht4).2
            (by dsimp [hPos, hNeg]; have := t4.isLt; omega) (by dsimp [hPos, hNeg]; have := t1.isLt; omega)
          linarith
        · have hmu4' := hmu_emp h4; omega
      · have hpi4' := hpi_emp h1; omega
    have hT2_lb : (T2.card : Int) * (4 - mu) ≤ ∑ a ∈ T2, score a := by
      by_cases h4 : T4.Nonempty
      · obtain ⟨v, hv, hsv⟩ := hmu_wit h4
        obtain ⟨t4, ht4, rfl⟩ := Finset.mem_image.mp hv
        have hle : ∑ _a ∈ T2, (4 - mu) ≤ ∑ a ∈ T2, score a := by
          apply Finset.sum_le_sum; intro u hu
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          have hc := hcross (hDiag i) (hNeg t4) (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp ht4).2
            (by dsimp [hDiag, hNeg]; have := t4.isLt; omega) (by dsimp [hDiag, hNeg]; have := i.isLt; omega)
          linarith
        rw [Finset.sum_const, nsmul_eq_mul] at hle; exact hle
      · have hnn : 0 ≤ ∑ a ∈ T2, score a := Finset.sum_nonneg (fun a _ => (hscore_bounds a).1)
        rw [hmu_emp h4]; simpa using hnn
    have hT3_lb : (T3.card : Int) * (4 - pi) ≤ ∑ a ∈ T3, score a := by
      by_cases h1 : T1.Nonempty
      · obtain ⟨u, hu, hsu⟩ := hpi_wit h1
        obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hu
        have hle : ∑ _a ∈ T3, (4 - pi) ≤ ∑ a ∈ T3, score a := by
          apply Finset.sum_le_sum; intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          have hc := hcross (hPos t1) (hDiag i) (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp hi).2.1
            (by dsimp [hPos, hDiag]; have := i.isLt; omega) (by dsimp [hPos, hDiag]; have := t1.isLt; omega)
          linarith
        rw [Finset.sum_const, nsmul_eq_mul] at hle; exact hle
      · have hnn : 0 ≤ ∑ a ∈ T3, score a := Finset.sum_nonneg (fun a _ => (hscore_bounds a).1)
        rw [hpi_emp h1]; simpa using hnn
    have hW_le_charge : 8 * (∑ a ∈ S, profile z a) ≤ charge U := by
      let W : Int := ∑ a ∈ S, profile z a
      have hW_def : W = (PS.card : Int) + (AS.card : Int) + (Bout.card : Int) + (Nout.card : Int) -
          ((k - 1 : Nat) : Int) - (Ap.card : Int) := hW_eq
      have hsum_lb : (PS.card : Int) * pi + (AS.card : Int) * (4 - mu) +
          (Bout.card : Int) * (4 - pi) + (Nout.card : Int) * mu ≤ ∑ a ∈ T, score a := by
        rw [hsumT_split, ← hT1_card, ← hT2_card, ← hT3_card, ← hT4_card]
        linarith
      have hdecomp : (PS.card : Int) * pi + (AS.card : Int) * (4 - mu) +
          (Bout.card : Int) * (4 - pi) + (Nout.card : Int) * mu =
          (4 - mu) * ((AS.card : Int) + (PS.card : Int)) +
          (4 - pi) * ((Bout.card : Int) + (Nout.card : Int)) +
          (pi + mu - 4) * ((PS.card : Int) + (Nout.card : Int)) := by ring
      have h1 : W ≤ (AS.card : Int) + (PS.card : Int) := by omega
      have h2 : W ≤ (Bout.card : Int) + (Nout.card : Int) := by omega
      have h3 : W ≤ (PS.card : Int) + (Nout.card : Int) := by omega
      have h4W : 4 * W ≤ ∑ a ∈ T, score a := by
        nlinarith only [hsum_lb, hdecomp, h1, h2, h3, hpi4, hmu4, hpimu]
      linarith
    have hch_nn : 0 ≤ charge U := by
      rw [hcharge_eq]
      have h1 : 0 ≤ ∑ y ∈ Finset.range D, hRow U y :=
        Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun x _ => by split_ifs <;> omega))
      have h2 : 0 ≤ ∑ x ∈ Finset.range D, vCol U x :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by split_ifs <;> omega))
      linarith
    by_cases hW0 : 0 ≤ ∑ a ∈ S, profile z a <;> linarith

private lemma two_chosen_enc (n K : Nat) (hn : 4 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    let m : Fin n → Nat := fun i => if i = a ∨ i = b then 1 else 2
    (∀ i, 0 < m i) ∧
    ∃ (N : Nat) (bound : Fin N → Fin N → Option Int)
      (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → Int),
      ∀ z : Fin n → Int,
        ((∀ i, (z i).natAbs ≤ 1) ∧ (∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (K : Int)) ↔
        ∃ H : Fin N → Int,
          (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i j, z i = shift i j + H (dst i j) - H (src i j) := by
  intro m
  have hn_pos : 0 < n := by omega
  let T2 : Finset (Fin n) := {a, b}
  have hT2_card : T2.card = 2 := Finset.card_pair hab
  let Rest : Finset (Fin n) := Finset.univ \ T2
  let L : Nat := n - 2
  have hL_pos : 1 ≤ L := by omega
  have hRest_card : Rest.card = L := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T2), Finset.card_univ, Fintype.card_fin, hT2_card]
  let eRest : Fin L ≃ Rest := (Fintype.equivFinOfCardEq (by simpa using hRest_card)).symm
  let perm : Fin n ≃ Fin n :=
    { toFun := fun k =>
        if k.val = 0 then a
        else if k.val = 1 then b
        else (eRest ⟨k.val - 2, by omega⟩).val
      invFun := fun i =>
        if ha : i = a then ⟨0, by omega⟩
        else if hb' : i = b then ⟨1, by omega⟩
        else ⟨2 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
          simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).val, by
          have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
            simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).isLt; omega⟩
      left_inv := fun k => by
        apply Fin.ext; dsimp only
        by_cases h0 : k.val = 0
        · simp [h0]
        · by_cases h1 : k.val = 1
          · simp [h0, h1, hab.symm]
          · simp only [h0, h1, ↓reduceIte]
            have hnr : (eRest ⟨k.val - 2, by omega⟩).val ∉ T2 :=
              (Finset.mem_sdiff.mp (eRest ⟨k.val - 2, by omega⟩).property).2
            have hna : (eRest ⟨k.val - 2, by omega⟩).val ≠ a := fun h =>
              hnr (by simp [T2, h])
            have hnb : (eRest ⟨k.val - 2, by omega⟩).val ≠ b := fun h =>
              hnr (by simp [T2, h])
            simp only [hna, hnb, ↓reduceDIte]
            have hval : (eRest.symm ⟨(eRest ⟨k.val - 2, by omega⟩).val,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnr⟩⟩).val = k.val - 2 :=
              congrArg Fin.val (eRest.symm_apply_apply ⟨k.val - 2, by omega⟩)
            omega
      right_inv := fun i => by
        dsimp only
        by_cases ha : i = a
        · simp [ha]
        · by_cases hb' : i = b
          · subst hb'
            simp [ha]
          · simp only [ha, hb', ↓reduceDIte]
            have hne0 : 2 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
              simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).val ≠ 0 := by omega
            have hne1 : 2 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
              simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).val ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceIte]
            have hfin : (⟨2 + (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
                simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).val - 2, by
                have := (eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
                  simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩).isLt; omega⟩ : Fin L) =
                eRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by
                  simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb'⟩⟩⟩ := by
              apply Fin.ext; simp
            rw [hfin]
            exact congrArg Subtype.val (eRest.apply_symm_apply _) }
  have hperm0 : perm ⟨0, by omega⟩ = a := rfl
  have hperm1 : perm ⟨1, by omega⟩ = b := rfl
  have hperm_ab : ∀ k : Fin n, (perm k = a ∨ perm k = b) ↔ k.val < 2 := by
    intro k; dsimp [perm]
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases h1 : k.val = 1
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte]
        have hnr := (Finset.mem_sdiff.mp (eRest ⟨k.val - 2, by omega⟩).property).2
        simp only [T2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnr
        constructor
        · rintro (h | h); exact (hnr.1 h).elim; exact (hnr.2 h).elim
        · omega
  let V := Fin n ⊕ (Fin (L + 1) ⊕ Fin L)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let succN : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩
  let boundV : V → V → Option Int := fun u v =>
    match u, v with
    | Sum.inl k1, Sum.inl k2 => if k2 = succN k1 ∨ k1 = succN k2 then some 1 else none
    | Sum.inr (Sum.inl j), Sum.inl k => if j = 0 ∧ (k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩) then some 0 else none
    | Sum.inl k, Sum.inr (Sum.inl j) => if j = Fin.last L ∧ (k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩) then some (K : Int) else none
    | Sum.inr (Sum.inl j1), Sum.inr (Sum.inl j2) => if j1.val = j2.val + 1 then some 0 else none
    | Sum.inr (Sum.inl j1), Sum.inr (Sum.inr idx) => if j1.val = idx.val + 1 then some 0 else none
    | _, _ => none
  let bound : Fin (Fintype.card V) → Fin (Fintype.card V) → Option Int :=
    fun u v => boundV (eV.symm u) (eV.symm v)
  let srcV : (i : Fin n) → Fin (m i) → V := fun i j =>
    if h : i = a ∨ i = b then Sum.inl (perm.symm i)
    else if j.val = 0 then Sum.inl (perm.symm i)
    else
      let idx : Fin L := ⟨(perm.symm i).val - 2, by
        have hge : ¬ (perm.symm i).val < 2 := by
          intro hlt; have hm := (hperm_ab (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
        have := (perm.symm i).isLt; omega⟩
      Sum.inr (Sum.inl idx.castSucc)
  let dstV : (i : Fin n) → Fin (m i) → V := fun i j =>
    if h : i = a ∨ i = b then Sum.inl (succN (perm.symm i))
    else if j.val = 0 then Sum.inl (succN (perm.symm i))
    else
      let idx : Fin L := ⟨(perm.symm i).val - 2, by
        have hge : ¬ (perm.symm i).val < 2 := by
          intro hlt; have hm := (hperm_ab (perm.symm i)).mpr hlt; rw [perm.apply_symm_apply] at hm; exact h hm
        have := (perm.symm i).isLt; omega⟩
      Sum.inr (Sum.inr idx)
  let src : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (srcV i j)
  let dst : (i : Fin n) → Fin (m i) → Fin (Fintype.card V) := fun i j => eV (dstV i j)
  refine ⟨fun i => by dsimp [m]; split_ifs <;> omega, Fintype.card V, bound, src, dst, fun _ _ => 0, ?_⟩
  intro z
  let zP : Fin n → Int := fun k => z (perm k)
  let zRest : Fin L → Int := fun idx => zP ⟨2 + idx.val, by omega⟩
  have hzP_sum : ∑ k : Fin n, zP k = ∑ i : Fin n, z i := Equiv.sum_comp perm z
  have hzP_pos : ∑ k : Fin n, max 0 (zP k) = ∑ i : Fin n, max 0 (z i) := Equiv.sum_comp perm (fun i => max 0 (z i))
  have hsplit2 : ∀ f : Fin n → Int,
      ∑ k : Fin n, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ idx : Fin L, f ⟨2 + idx.val, by omega⟩ := by
    intro f
    let S2 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsplit : ∑ k : Fin n, f k = (∑ k ∈ S2, f k) + ∑ k ∈ Finset.univ \ S2, f k :=
      (Finset.sum_add_sum_compl S2 f).symm
    have hS2_sum : ∑ k ∈ S2, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
      dsimp [S2]; rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have hcomp_sum : ∑ k ∈ Finset.univ \ S2, f k = ∑ idx : Fin L, f ⟨2 + idx.val, by omega⟩ := by
      symm
      apply Finset.sum_nbij (fun idx : Fin L => (⟨2 + idx.val, by omega⟩ : Fin n))
      · intro idx _
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      · intro i1 _ i2 _ heq; apply Fin.ext; have := congrArg Fin.val heq; simp at this; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_sdiff] at hk
        have hk2 : 2 ≤ k.val := by
          by_contra hlt
          have : k ∈ S2 := by
            simp only [S2, Finset.mem_insert, Finset.mem_singleton]
            have : k.val = 0 ∨ k.val = 1 := by omega
            rcases this with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          exact hk.2 this
        exact ⟨⟨k.val - 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext (by simp; omega)⟩
      · intro _ _; rfl
    rw [hsplit, hS2_sum, hcomp_sum]
  constructor
  · rintro ⟨hz1, hz0, hzp⟩
    let HC : Fin n → Int := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), zP j
    have hHC_step : ∀ k : Fin n, HC (succN k) - HC k = zP k := by
      intro k
      by_cases hlast : k.val + 1 < n
      · have hsucc : (succN k).val = k.val + 1 := Nat.mod_eq_of_lt hlast
        have hsub : Finset.univ.filter (fun j : Fin n => j.val < (succN k).val) =
            insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : k ∉ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by simp
        dsimp [HC]; rw [hsub, Finset.sum_insert hnot]; ring
      · have hkv : k.val = n - 1 := by have := k.isLt; omega
        have hsucc0 : (succN k).val = 0 := by dsimp [succN]; rw [show k.val + 1 = n by omega, Nat.mod_self]
        have hemp : Finset.univ.filter (fun j : Fin n => j.val < (succN k).val) = ∅ := by
          ext j; simp [hsucc0]
        have herase : Finset.univ.filter (fun j : Fin n => j.val < k.val) = Finset.univ.erase k := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
          have := j.isLt; constructor <;> omega
        dsimp [HC]; rw [hemp, Finset.sum_empty, herase]
        have htot := Finset.add_sum_erase Finset.univ zP (Finset.mem_univ k)
        rw [hzP_sum, hz0] at htot; linarith
    have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by apply Fin.ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
    have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by apply Fin.ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
    have h01 : HC ⟨1, by omega⟩ - HC ⟨0, by omega⟩ = zP ⟨0, by omega⟩ := by rw [← hs0]; exact hHC_step ⟨0, by omega⟩
    have h12 : HC ⟨2, by omega⟩ - HC ⟨1, by omega⟩ = zP ⟨1, by omega⟩ := by rw [← hs1]; exact hHC_step ⟨1, by omega⟩
    have htot_pos : max 0 (zP ⟨0, by omega⟩) + max 0 (zP ⟨1, by omega⟩) + ∑ idx : Fin L, max 0 (zRest idx) ≤ (K : Int) := by
      have := hsplit2 (fun k => max 0 (zP k))
      rw [hzP_pos] at this
      dsimp [zRest]; linarith
    let baseH : Int := max (HC ⟨1, by omega⟩) (HC ⟨2, by omega⟩)
    let HV : V → Int := fun v =>
      match v with
      | Sum.inl k => HC k
      | Sum.inr (Sum.inl j) => baseH + ∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < j.val), max 0 (zRest idx)
      | Sum.inr (Sum.inr idx) =>
          (baseH + ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < idx.val), max 0 (zRest j)) + zRest idx
    refine ⟨fun w => HV (eV.symm w), ?_, ?_⟩
    · intro u v w hbd
      dsimp only at hbd ⊢
      dsimp [bound] at hbd
      generalize eV.symm u = uV at hbd ⊢
      generalize eV.symm v = vV at hbd ⊢
      rcases uV with k1 | (j1 | idx1) <;> rcases vV with k2 | (j2 | idx2)
      · dsimp [boundV] at hbd
        by_cases h : k2 = succN k1 ∨ k1 = succN k2
        · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
          rcases h with rfl | rfl
          · have hd := hHC_step k1; have hb := hz1 (perm k1); dsimp [HV, zP] at hd ⊢; omega
          · have hd := hHC_step k2; have hb := hz1 (perm k2); dsimp [HV, zP] at hd ⊢; omega
        · rw [if_neg h] at hbd; cases hbd
      · dsimp [boundV] at hbd
        by_cases h : j2 = Fin.last L ∧ (k1 = ⟨0, by omega⟩ ∨ k1 = ⟨1, by omega⟩)
        · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
          obtain ⟨hjL, hk1⟩ := h
          have hfilt : Finset.univ.filter (fun idx : Fin L => idx.val < j2.val) = Finset.univ := by
            ext idx; simp [hjL, Fin.last]
          dsimp [HV]; rw [hfilt]
          have hmagic : baseH - min (HC ⟨0, by omega⟩) (HC ⟨1, by omega⟩) =
              max 0 (zP ⟨0, by omega⟩) + max 0 (zP ⟨1, by omega⟩) := by
            dsimp [baseH]; simp only [max_def, min_def]; split_ifs <;> omega
          rcases hk1 with rfl | rfl
          · have : min (HC ⟨0, by omega⟩) (HC ⟨1, by omega⟩) ≤ HC ⟨0, by omega⟩ := min_le_left _ _
            linarith
          · have : min (HC ⟨0, by omega⟩) (HC ⟨1, by omega⟩) ≤ HC ⟨1, by omega⟩ := min_le_right _ _
            linarith
        · rw [if_neg h] at hbd; cases hbd
      · dsimp [boundV] at hbd; cases hbd
      · dsimp [boundV] at hbd
        by_cases h : j1 = 0 ∧ (k2 = ⟨1, by omega⟩ ∨ k2 = ⟨2, by omega⟩)
        · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
          obtain ⟨rfl, hk2⟩ := h
          dsimp [HV]
          simp only [Fin.val_zero, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
          rcases hk2 with rfl | rfl
          · have : HC ⟨1, by omega⟩ ≤ baseH := le_max_left _ _; linarith
          · have : HC ⟨2, by omega⟩ ≤ baseH := le_max_right _ _; linarith
        · rw [if_neg h] at hbd; cases hbd
      · dsimp [boundV] at hbd
        by_cases h : j1.val = j2.val + 1
        · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
          dsimp [HV]
          let idx : Fin L := ⟨j2.val, by omega⟩
          have hstep : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx.val + 1), max 0 (zRest x)) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx.val), max 0 (zRest x)) + max 0 (zRest idx) := by
            have heq : Finset.univ.filter (fun x : Fin L => x.val < idx.val + 1) =
                insert idx (Finset.univ.filter (fun x : Fin L => x.val < idx.val)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [heq, Finset.sum_insert (by simp)]; ring
          have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val), max 0 (zRest x)) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j2.val), max 0 (zRest x)) + max 0 (zRest idx) := by
            rw [h]; exact hstep
          have hnn : 0 ≤ max 0 (zRest idx) := le_max_left 0 _
          linarith
        · rw [if_neg h] at hbd; cases hbd
      · dsimp [boundV] at hbd
        by_cases h : j1.val = idx2.val + 1
        · rw [if_pos h] at hbd; injection hbd with hweq; subst hweq
          dsimp [HV]
          have hstep : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx2.val + 1), max 0 (zRest x)) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx2.val), max 0 (zRest x)) + max 0 (zRest idx2) := by
            have heq : Finset.univ.filter (fun x : Fin L => x.val < idx2.val + 1) =
                insert idx2 (Finset.univ.filter (fun x : Fin L => x.val < idx2.val)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
            rw [heq, Finset.sum_insert (by simp)]; ring
          have hsub : (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < j1.val), max 0 (zRest x)) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < idx2.val), max 0 (zRest x)) + max 0 (zRest idx2) := by
            rw [h]; exact hstep
          have hle : zRest idx2 ≤ max 0 (zRest idx2) := le_max_right 0 _
          linarith
        · rw [if_neg h] at hbd; cases hbd
      · dsimp [boundV] at hbd; cases hbd
      · dsimp [boundV] at hbd; cases hbd
      · dsimp [boundV] at hbd; cases hbd
    · intro i j
      dsimp [src, dst]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero_add]
      by_cases hi : i = a ∨ i = b
      · dsimp [srcV, dstV]; rw [dif_pos hi, dif_pos hi]
        dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
      · dsimp [srcV, dstV]; rw [dif_neg hi, dif_neg hi]
        by_cases hj : j.val = 0
        · rw [if_pos hj, if_pos hj]
          dsimp [HV]; rw [hHC_step (perm.symm i)]; dsimp [zP]; rw [perm.apply_symm_apply]
        · rw [if_neg hj, if_neg hj]
          have hge2 : 2 ≤ (perm.symm i).val := by
            by_contra hlt; have hm := (hperm_ab (perm.symm i)).mpr (by omega)
            rw [perm.apply_symm_apply] at hm; exact hi hm
          let idx : Fin L := ⟨(perm.symm i).val - 2, by have := (perm.symm i).isLt; omega⟩
          have hzR : zRest idx = z i := by
            dsimp [zRest, zP, idx]
            have heq : (⟨2 + ((perm.symm i).val - 2), by omega⟩ : Fin n) = perm.symm i := by apply Fin.ext; simp; omega
            rw [heq, perm.apply_symm_apply]
          dsimp [HV]; linarith
  · rintro ⟨H, hbd, hread⟩
    let HV : V → Int := fun v => H (eV v)
    have hbdV : ∀ u v w, boundV u v = some w → HV v - HV u ≤ w := fun u v w h =>
      hbd (eV u) (eV v) w (by dsimp [bound]; simpa using h)
    have hcycle_eq : ∀ k : Fin n, zP k = HV (Sum.inl (succN k)) - HV (Sum.inl k) := by
      intro k
      let i := perm k
      have h0 : 0 < m i := by dsimp [m]; split_ifs <;> omega
      have hr := hread i ⟨0, h0⟩
      dsimp [src, dst, srcV, dstV] at hr
      simp only [ite_self] at hr
      simpa [HV, zP, i, perm.symm_apply_apply] using hr
    have hzP1 : ∀ k : Fin n, (zP k).natAbs ≤ 1 := by
      intro k
      have h1 : HV (Sum.inl (succN k)) - HV (Sum.inl k) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
      have h2 : HV (Sum.inl k) - HV (Sum.inl (succN k)) ≤ 1 := hbdV _ _ 1 (by simp [boundV])
      rw [hcycle_eq k]; omega
    have hz1 : ∀ i, (z i).natAbs ≤ 1 := fun i => by simpa [zP] using hzP1 (perm.symm i)
    have hzP0 : ∑ k : Fin n, zP k = 0 := by
      have : ∑ k : Fin n, zP k = ∑ k : Fin n, (HV (Sum.inl (succN k)) - HV (Sum.inl k)) :=
        Finset.sum_congr rfl (fun k _ => hcycle_eq k)
      rw [this]
      have hrot : ∑ k : Fin n, HV (Sum.inl (succN k)) = ∑ k : Fin n, HV (Sum.inl k) := by
        let e : Fin n ≃ Fin n :=
          { toFun := succN
            invFun := fun k => ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
            left_inv := fun k => by
              apply Fin.ext; dsimp [succN]; have hklt := k.isLt
              by_cases h1 : k.val + 1 < n
              · rw [Nat.mod_eq_of_lt h1, show k.val + 1 + n - 1 = k.val + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
              · rw [show k.val + 1 = n by omega, Nat.mod_self, show 0 + n - 1 = n - 1 by omega,
                  Nat.mod_eq_of_lt (by omega)]; omega
            right_inv := fun k => by
              apply Fin.ext; dsimp [succN]; have hklt := k.isLt
              by_cases h0 : k.val = 0
              · rw [h0]
                have h1 : (0 + n - 1) % n = n - 1 := by
                  rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
                rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
              · have h1 : (k.val + n - 1) % n = k.val - 1 := by
                  rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt] }
        exact Equiv.sum_comp e (fun k => HV (Sum.inl k))
      rw [Finset.sum_sub_distrib, hrot, sub_self]
    have hz0 : ∑ i : Fin n, z i = 0 := by rw [← hzP_sum, hzP0]
    have hchain_read : ∀ idx : Fin L, zRest idx = HV (Sum.inr (Sum.inr idx)) - HV (Sum.inr (Sum.inl idx.castSucc)) := by
      intro idx
      let k : Fin n := ⟨2 + idx.val, by omega⟩
      let i := perm k
      have hni : ¬ (i = a ∨ i = b) := by
        intro hm; have hlt := (hperm_ab k).mp hm; dsimp [k] at hlt; omega
      have hm2 : m i = 2 := by dsimp [m]; rw [if_neg hni]
      let j : Fin (m i) := ⟨1, by rw [hm2]; omega⟩
      have hr := hread i j
      dsimp [src, dst, srcV, dstV] at hr
      rw [dif_neg hni, dif_neg hni, if_neg (by dsimp [j]; omega), if_neg (by dsimp [j]; omega)] at hr
      have hps : (perm.symm i).val = 2 + idx.val := by dsimp [i]; rw [perm.symm_apply_apply]
      have hidx_eq : (⟨(perm.symm i).val - 2, by have := (perm.symm i).isLt; omega⟩ : Fin L) = idx := by
        apply Fin.ext; dsimp only; omega
      have hcs_eq : (⟨(perm.symm i).val - 2, by have := (perm.symm i).isLt; omega⟩ : Fin (L + 1)) = idx.castSucc := by
        apply Fin.ext; dsimp [Fin.castSucc]; omega
      simp only [hidx_eq, hcs_eq, zero_add] at hr
      exact hr
    have hchain_lb : (∑ idx : Fin L, max 0 (zRest idx)) ≤
        HV (Sum.inr (Sum.inl (Fin.last L))) - HV (Sum.inr (Sum.inl 0)) := by
      have hstep_lb : ∀ idx : Fin L, max 0 (zRest idx) ≤
          HV (Sum.inr (Sum.inl idx.succ)) - HV (Sum.inr (Sum.inl idx.castSucc)) := by
        intro idx
        have h1 : HV (Sum.inr (Sum.inl idx.castSucc)) - HV (Sum.inr (Sum.inl idx.succ)) ≤ 0 :=
          hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos rfl])
        have h2 : HV (Sum.inr (Sum.inr idx)) - HV (Sum.inr (Sum.inl idx.succ)) ≤ 0 :=
          hbdV _ _ 0 (by dsimp [boundV]; rw [if_pos rfl])
        have h3 := hchain_read idx
        simp only [max_def]; split_ifs <;> linarith
      have hsum_le : (∑ idx : Fin L, max 0 (zRest idx)) ≤
          ∑ idx : Fin L, (HV (Sum.inr (Sum.inl idx.succ)) - HV (Sum.inr (Sum.inl idx.castSucc))) :=
        Finset.sum_le_sum (fun idx _ => hstep_lb idx)
      have htel : ∑ idx : Fin L, (HV (Sum.inr (Sum.inl idx.succ)) - HV (Sum.inr (Sum.inl idx.castSucc))) =
          HV (Sum.inr (Sum.inl (Fin.last L))) - HV (Sum.inr (Sum.inl 0)) := by
        have haux : ∀ r : Nat, ∀ hr : r ≤ L,
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin L => idx.val < r),
              (HV (Sum.inr (Sum.inl idx.succ)) - HV (Sum.inr (Sum.inl idx.castSucc))) =
            HV (Sum.inr (Sum.inl ⟨r, by omega⟩)) - HV (Sum.inr (Sum.inl 0)) := by
          intro r; induction r with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            let idxm : Fin L := ⟨m, by omega⟩
            have heq : Finset.univ.filter (fun idx : Fin L => idx.val < m + 1) =
                insert idxm (Finset.univ.filter (fun idx : Fin L => idx.val < m)) := by
              ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxm]; omega
            rw [heq, Finset.sum_insert (by simp [idxm]), ih (by omega)]
            have h1 : idxm.succ = ⟨m + 1, by omega⟩ := rfl
            have h2 : idxm.castSucc = ⟨m, by omega⟩ := rfl
            rw [h1, h2]; ring
        have hL := haux L (le_refl L)
        have hall : Finset.univ.filter (fun idx : Fin L => idx.val < L) = Finset.univ := by
          ext idx; simp [idx.isLt]
        rw [hall] at hL
        exact hL
      linarith
    have hs0 : succN ⟨0, by omega⟩ = ⟨1, by omega⟩ := by apply Fin.ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
    have hs1 : succN ⟨1, by omega⟩ = ⟨2, by omega⟩ := by apply Fin.ext; dsimp [succN]; exact Nat.mod_eq_of_lt (by omega)
    have h01 : zP ⟨0, by omega⟩ = HV (Sum.inl ⟨1, by omega⟩) - HV (Sum.inl ⟨0, by omega⟩) := by rw [← hs0]; exact hcycle_eq ⟨0, by omega⟩
    have h12 : zP ⟨1, by omega⟩ = HV (Sum.inl ⟨2, by omega⟩) - HV (Sum.inl ⟨1, by omega⟩) := by rw [← hs1]; exact hcycle_eq ⟨1, by omega⟩
    have hst1 : HV (Sum.inl ⟨1, by omega⟩) - HV (Sum.inr (Sum.inl 0)) ≤ 0 :=
      hbdV _ _ 0 (by dsimp [boundV])
    have hst2 : HV (Sum.inl ⟨2, by omega⟩) - HV (Sum.inr (Sum.inl 0)) ≤ 0 :=
      hbdV _ _ 0 (by dsimp [boundV])
    have hen0 : HV (Sum.inr (Sum.inl (Fin.last L))) - HV (Sum.inl ⟨0, by omega⟩) ≤ (K : Int) :=
      hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inl rfl⟩])
    have hen1 : HV (Sum.inr (Sum.inl (Fin.last L))) - HV (Sum.inl ⟨1, by omega⟩) ≤ (K : Int) :=
      hbdV _ _ (K : Int) (by dsimp [boundV]; rw [if_pos ⟨rfl, Or.inr rfl⟩])
    have hpos01 : max 0 (zP ⟨0, by omega⟩) + max 0 (zP ⟨1, by omega⟩) ≤
        HV (Sum.inr (Sum.inl 0)) - HV (Sum.inr (Sum.inl (Fin.last L))) + (K : Int) := by
      rw [h01, h12]; simp only [max_def]; split_ifs <;> omega
    have hzp : ∑ i : Fin n, max 0 (z i) ≤ (K : Int) := by
      rw [← hzP_pos, hsplit2 (fun k => max 0 (zP k))]
      dsimp [zRest] at hchain_lb
      linarith
    exact ⟨hz1, hz0, hzp⟩

lemma main_2338 (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) :
    let s := 4*k
    let l := 2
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
    let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
      if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
      else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
      else if h.1.val = h.2.val then
        ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
      else 0
    let I := Fin (2*k)
    let enc := fun m : I → Nat => (∀ i, 0 < m i) ∧
      ∃ (N : Nat) (bound : Fin N → Fin N → Option ℤ)
        (src dst : (i : I) → Fin (m i) → Fin N) (shift : (i : I) → Fin (m i) → ℤ),
        ∀ z, fits (profile z) ↔ ∃ H : Fin N → ℤ,
          (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
    let repeated := fun (m : I → Nat) => (Finset.univ.filter (fun i => 1 < m i)).card
    (∃ m, enc m ∧ repeated m = 2*k-3) ∧
      (∀ m, enc m → 2*k-3 ≤ repeated m ∧ 4*k-3 ≤ ∑ i, m i) ∧
      ∀ a b : I, a ≠ b → enc (fun i => if i = a ∨ i = b then 1 else 2) := by
  intro s l p D mesh C legal rim step hx vy around F V fits profile I enc repeated
  have hprof := sparse_mesh_profile_iff k b hk hb
  have hn4 : 4 ≤ 2 * k := by omega
  have hlb : ∀ m : I → Nat, enc m → 2 * k - 3 ≤ repeated m ∧ 4 * k - 3 ≤ ∑ i, m i := by
    intro m hm
    obtain ⟨hm_pos, N, bound, src, dst, shift, henc⟩ := hm
    let R : Finset I := Finset.univ.filter (fun i => 1 < m i)
    have hm1 : ∀ i, i ∉ R → m i = 1 := by
      intro i hi
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := hm_pos i; omega
    have hcrit := M2337.forward_criterion (2 * k) (k - 1) hn4 R m N bound src dst shift hm_pos hm1
      (fun z => (hprof z).symm.trans (henc z))
    have hcard3 : (Finset.univ \ R).card ≤ 3 := by
      rcases hcrit with h0 | hlt | h3
      · omega
      · omega
      · exact h3
    have hR_lb : 2 * k - 3 ≤ R.card := by
      have h1 : (Finset.univ \ R).card = 2 * k - R.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_lb : 4 * k - 3 ≤ ∑ i : I, m i := by
      have hstep : ∑ i : I, (if i ∈ R then (2 : Nat) else 1) ≤ ∑ i : I, m i := by
        apply Finset.sum_le_sum; intro i _
        by_cases hi : i ∈ R
        · rw [if_pos hi]; have := (Finset.mem_filter.mp hi).2; omega
        · rw [if_neg hi]; exact hm_pos i
      have hval : ∑ i : I, (if i ∈ R then (2 : Nat) else 1) = 2 * k + R.card := by
        have : ∑ i : I, (if i ∈ R then (2 : Nat) else 1) = ∑ i : I, (1 + if i ∈ R then (1 : Nat) else 0) := by
          apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Finset.sum_boole]
        simp
      omega
    exact ⟨hR_lb, hsum_lb⟩
  refine ⟨?_, hlb, ?_⟩
  · let R : Finset I := Finset.univ.filter (fun i : I => 3 ≤ i.val)
    let f3 : Fin 3 → I := fun j => ⟨j.val, by omega⟩
    have hf3_inj : Function.Injective f3 := fun j1 j2 h => Fin.ext (by simpa [f3] using congrArg Fin.val h)
    have hcomp_eq : Finset.univ \ R = (Finset.univ : Finset (Fin 3)).image f3 := by
      ext i; simp only [R, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f3]
      constructor
      · intro hge3; exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; dsimp only; have := j.isLt; omega
    have hc3 : (Finset.univ \ R).card = 3 := by
      rw [hcomp_eq, Finset.card_image_of_injective _ hf3_inj]; simp
    obtain ⟨m, ⟨hm_pos, N, bound, src, dst, shift, henc⟩, hm1, _⟩ :=
      M2337.backward_fits7 (2 * k) (k - 1) hn4 R (Or.inr (Or.inr (le_of_eq hc3)))
    have hm_enc : enc m := ⟨hm_pos, N, bound, src, dst, shift, fun z => (hprof z).trans (henc z)⟩
    have hge := (hlb m hm_enc).1
    have hle : repeated m ≤ 2 * k - 3 := by
      have hsub : Finset.univ.filter (fun i : I => 1 < m i) ⊆ R := by
        intro i hi
        by_contra hnr
        have h1 := hm1 i hnr
        have hlt := (Finset.mem_filter.mp hi).2
        omega
      have hR_card : R.card = 2 * k - 3 := by
        have hsd : (Finset.univ \ R).card = 2 * k - R.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
        have hRle : R.card ≤ 2 * k := by
          calc R.card ≤ (Finset.univ : Finset I).card := Finset.card_le_univ _
            _ = 2 * k := Fintype.card_fin _
        omega
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hR_card)
    exact ⟨m, hm_enc, by omega⟩
  · intro a b hab
    obtain ⟨hm_pos, N, bound, src, dst, shift, henc⟩ := two_chosen_enc (2 * k) (k - 1) hn4 a b hab
    exact ⟨hm_pos, N, bound, src, dst, shift, fun z => (hprof z).trans (henc z)⟩

lemma main_2338_classical : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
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
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let I := Fin (2*k)
  let enc := fun m : I → Nat => (∀ i, 0 < m i) ∧
    ∃ (N : Nat) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : I) → Fin (m i) → Fin N) (shift : (i : I) → Fin (m i) → ℤ),
      ∀ z, fits (profile z) ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  let repeated := fun (m : I → Nat) => (Finset.univ.filter (fun i => 1 < m i)).card
  (∃ m, enc m ∧ repeated m = 2*k-3) ∧
    (∀ m, enc m → 2*k-3 ≤ repeated m ∧ 4*k-3 ≤ ∑ i, m i) ∧
    ∀ a b : I, a ≠ b → enc (fun i => if i = a ∨ i = b then 1 else 2)) := by
  have hite : ∀ {α : Type} {P : Prop} (d1 d2 : Decidable P) (x y : α),
      @ite α P d1 x y = @ite α P d2 x y := fun d1 d2 _ _ => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim d1 d2)
  have hfilt : ∀ {α : Type} {P : α → Prop} (d1 d2 : DecidablePred P) (s : Finset α),
      @Finset.filter α P d1 s = @Finset.filter α P d2 s := fun d1 d2 s => by ext a; simp
  have hstep_c : ∀ u v : Fin 3,
      @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
      if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1 := fun u v => hite _ _ _ _
  have hprof_c : ∀ (k : ℕ) (z : Fin (2 * k) → ℤ) (x : Fin (4 * k) × Fin (4 * k)),
      (@ite ℤ (x.1.val < k - 1 ∧ x.2.val = 3 * k + x.1.val) (Classical.propDecidable _) (-1)
        (@ite ℤ (x.2.val < k - 1 ∧ x.1.val = 3 * k + x.2.val) (Classical.propDecidable _) 1
          (@ite ℤ (x.1.val = x.2.val) (Classical.propDecidable _)
            (∑ i : Fin (2 * k), @ite ℤ (x.1.val = k + i.val) (Classical.propDecidable _) (z i) 0) 0))) =
      (if x.1.val < k - 1 ∧ x.2.val = 3 * k + x.1.val then (-1 : ℤ)
       else if x.2.val < k - 1 ∧ x.1.val = 3 * k + x.2.val then 1
       else if x.1.val = x.2.val then
         ∑ i : Fin (2 * k), if x.1.val = k + i.val then z i else 0
       else 0) := by
    intro k z x
    rw [hite _ inferInstance]; congr 1
    rw [hite _ inferInstance]; congr 1
    rw [hite _ inferInstance]; congr 1
    apply Finset.sum_congr rfl; intro i _; exact hite _ _ _ _
  have hrep_c : ∀ (k : ℕ) (m : Fin (2 * k) → Nat),
      @Finset.filter (Fin (2 * k)) (fun i => 1 < m i) (fun _ => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun i : Fin (2 * k) => 1 < m i) := fun k m => hfilt _ _ _
  have hm_c : ∀ (k : ℕ) (a b : Fin (2 * k)),
      (fun i : Fin (2 * k) => @ite Nat (i = a ∨ i = b) (Classical.propDecidable _) 1 2) =
      (fun i : Fin (2 * k) => if i = a ∨ i = b then 1 else 2) := fun k a b => funext (fun i => hite _ _ _ _)
  intro k b hk hb
  have h := main_2338 k b hk hb
  rcases h with ⟨hc1, hc2, hc3⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only at hc1 ⊢; simp only [hstep_c, hprof_c, hrep_c]; exact hc1
  · dsimp only at hc2 ⊢; simp only [hstep_c, hprof_c, hrep_c]; exact hc2
  · intro a b hab
    rw [hm_c k a b]
    have h3 := hc3 a b hab
    dsimp only at h3 ⊢
    simp only [hstep_c, hprof_c]
    exact h3

end PEqualNP.Outside.L_lib_2338_aux

theorem PEqualNP.Outside.L_lib_2338 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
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
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let I := Fin (2*k)
  let enc := fun m : I → Nat => (∀ i, 0 < m i) ∧
    ∃ (N : Nat) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : I) → Fin (m i) → Fin N) (shift : (i : I) → Fin (m i) → ℤ),
      ∀ z, fits (profile z) ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  let repeated := fun (m : I → Nat) => (Finset.univ.filter (fun i => 1 < m i)).card
  (∃ m, enc m ∧ repeated m = 2*k-3) ∧
    (∀ m, enc m → 2*k-3 ≤ repeated m ∧ 4*k-3 ≤ ∑ i, m i) ∧
    ∀ a b : I, a ≠ b → enc (fun i => if i = a ∨ i = b then 1 else 2)) :=
  PEqualNP.Outside.L_lib_2338_aux.main_2338_classical
