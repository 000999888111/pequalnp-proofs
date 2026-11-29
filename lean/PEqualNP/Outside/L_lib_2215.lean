import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2215.B30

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

end PEqualNP.Outside.L_lib_2215.B30

namespace PEqualNP.Outside.L_lib_2215.B84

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

end PEqualNP.Outside.L_lib_2215.B84

namespace PEqualNP.Outside.L_lib_2215
open Finset

def cr (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ := if (v ∈ U ↔ w ∈ U) then 0 else 1

def bd (N : ℕ) (U : Finset (ℕ × ℕ)) : ℤ :=
  ∑ v ∈ range N ×ˢ range N,
    ((if v.1 + 1 < N then cr U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < N then cr U v (v.1, v.2 + 1) else 0))

def sg (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  ∑ i ∈ range N,
    ((if (i, 0) ∈ U then sign 0 i else 0) + (if (N - 1, i) ∈ U then sign 1 i else 0) +
     (if (i, N - 1) ∈ U then sign 2 i else 0) + (if (0, i) ∈ U then sign 3 i else 0))

def ch (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ := bd N U + sg N sign U

def tot (N : ℕ) (sign : Fin 4 → ℕ → ℤ) : ℤ :=
  ∑ i ∈ range N, (sign 0 i + sign 1 i + sign 2 i + sign 3 i)

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem cr_split (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X] (v w : ℕ × ℕ)
    (h : v ∈ U → w ∈ U → (X v ↔ X w)) :
    cr (U.filter X) v w + cr (U.filter (fun v => ¬ X v)) v w ≤ cr U v w := by
  unfold cr
  simp only [mem_filter]
  by_cases h1 : v ∈ U <;> by_cases h2 : w ∈ U <;> by_cases h3 : X v <;> by_cases h4 : X w <;>
    simp [h1, h2, h3, h4] at h ⊢

theorem cr_union (U C : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X] (v w : ℕ × ℕ)
    (hv : v ∈ C) (hw : w ∈ C) (h : v ∉ U → w ∉ U → (X v ↔ X w)) :
    cr (U ∪ C.filter X) v w + cr (U ∪ C.filter (fun v => ¬ X v)) v w ≤ cr U v w := by
  unfold cr
  simp only [mem_union, mem_filter]
  by_cases h1 : v ∈ U <;> by_cases h2 : w ∈ U <;> by_cases h3 : X v <;> by_cases h4 : X w <;>
    simp [h1, h2, h3, h4, hv, hw] at h ⊢

theorem sgterm_split (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X] (v : ℕ × ℕ) (s : ℤ) :
    (if v ∈ U.filter X then s else 0) + (if v ∈ U.filter (fun v => ¬ X v) then s else 0) =
      if v ∈ U then s else 0 := by
  simp only [mem_filter]
  by_cases h1 : v ∈ U <;> by_cases h2 : X v <;> simp [h1, h2]

theorem sgterm_union (U C : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X] (v : ℕ × ℕ)
    (hv : v ∈ C) (s : ℤ) :
    (if v ∈ U ∪ C.filter X then s else 0) + (if v ∈ U ∪ C.filter (fun v => ¬ X v) then s else 0) =
      (if v ∈ U then s else 0) + s := by
  simp only [mem_union, mem_filter]
  by_cases h1 : v ∈ U <;> by_cases h2 : X v <;> simp [h1, h2, hv]

theorem F1 (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X]
    (hh : ∀ x y, (x, y) ∈ U → (x + 1, y) ∈ U → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, (x, y) ∈ U → (x, y + 1) ∈ U → (X (x, y) ↔ X (x, y + 1))) :
    ch N sign (U.filter X) + ch N sign (U.filter (fun v => ¬ X v)) ≤ ch N sign U := by
  have hb : bd N (U.filter X) + bd N (U.filter (fun v => ¬ X v)) ≤ bd N U := by
    unfold bd
    rw [← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ -
    have a1 := cr_split U X (x, y) (x + 1, y) (hh x y)
    have a2 := cr_split U X (x, y) (x, y + 1) (hv x y)
    dsimp only
    split_ifs <;> linarith
  have hs : sg N sign (U.filter X) + sg N sign (U.filter (fun v => ¬ X v)) = sg N sign U := by
    unfold sg
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have e1 := sgterm_split U X (i, 0) (sign 0 i)
    have e2 := sgterm_split U X (N - 1, i) (sign 1 i)
    have e3 := sgterm_split U X (i, N - 1) (sign 2 i)
    have e4 := sgterm_split U X (0, i) (sign 3 i)
    linarith
  unfold ch
  linarith

theorem F2 (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X]
    (hh : ∀ x y, x + 1 < N → y < N → (x, y) ∉ U → (x + 1, y) ∉ U → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, x < N → y + 1 < N → (x, y) ∉ U → (x, y + 1) ∉ U → (X (x, y) ↔ X (x, y + 1))) :
    ch N sign (U ∪ (range N ×ˢ range N).filter X) +
      ch N sign (U ∪ (range N ×ˢ range N).filter (fun v => ¬ X v)) ≤ ch N sign U + tot N sign := by
  have hb : bd N (U ∪ (range N ×ˢ range N).filter X) +
      bd N (U ∪ (range N ×ˢ range N).filter (fun v => ¬ X v)) ≤ bd N U := by
    unfold bd
    rw [← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ hxy
    have hx : x < N := mem_range.1 (mem_product.1 hxy).1
    have hy : y < N := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < N <;> by_cases c2 : y + 1 < N <;> simp only [c1, c2, ↓reduceIte]
    · have a1 := cr_union U (range N ×ˢ range N) X (x, y) (x + 1, y) hxy
        (mem_product.2 ⟨mem_range.2 c1, mem_range.2 hy⟩) (hh x y c1 hy)
      have a2 := cr_union U (range N ×ˢ range N) X (x, y) (x, y + 1) hxy
        (mem_product.2 ⟨mem_range.2 hx, mem_range.2 c2⟩) (hv x y hx c2)
      linarith
    · have a1 := cr_union U (range N ×ˢ range N) X (x, y) (x + 1, y) hxy
        (mem_product.2 ⟨mem_range.2 c1, mem_range.2 hy⟩) (hh x y c1 hy)
      linarith
    · have a2 := cr_union U (range N ×ˢ range N) X (x, y) (x, y + 1) hxy
        (mem_product.2 ⟨mem_range.2 hx, mem_range.2 c2⟩) (hv x y hx c2)
      linarith
    · norm_num
  have hs : sg N sign (U ∪ (range N ×ˢ range N).filter X) +
      sg N sign (U ∪ (range N ×ˢ range N).filter (fun v => ¬ X v)) = sg N sign U + tot N sign := by
    unfold sg tot
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : i < N := mem_range.1 hi
    have h0 : 0 < N := by omega
    have hN : N - 1 < N := by omega
    have e1 := sgterm_union U (range N ×ˢ range N) X (i, 0)
      (mem_product.2 ⟨mem_range.2 hi', mem_range.2 h0⟩) (sign 0 i)
    have e2 := sgterm_union U (range N ×ˢ range N) X (N - 1, i)
      (mem_product.2 ⟨mem_range.2 hN, mem_range.2 hi'⟩) (sign 1 i)
    have e3 := sgterm_union U (range N ×ˢ range N) X (i, N - 1)
      (mem_product.2 ⟨mem_range.2 hi', mem_range.2 hN⟩) (sign 2 i)
    have e4 := sgterm_union U (range N ×ˢ range N) X (0, i)
      (mem_product.2 ⟨mem_range.2 h0, mem_range.2 hi'⟩) (sign 3 i)
    linarith
  unfold ch
  linarith

theorem tele (N : ℕ) (g : ℕ → ℤ) :
    ∑ x ∈ range N, (if x + 1 < N then g (x + 1) - g x else 0) = g (N - 1) - g 0 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [sum_range_succ, if_neg (by omega), add_zero]
    have : ∀ x ∈ range M, (if x + 1 < M + 1 then g (x + 1) - g x else 0) = g (x + 1) - g x :=
      fun x hx => if_pos (by have := mem_range.1 hx; omega)
    rw [sum_congr rfl this, sum_range_sub]
    rfl

theorem pot (N : ℕ) (U U' : Finset (ℕ × ℕ)) (φ ψ : ℕ → ℕ → ℤ)
    (hh : ∀ x y, x + 1 < N → y < N →
      φ (x + 1) y - φ x y ≤ cr U (x, y) (x + 1, y) - cr U' (x, y) (x + 1, y))
    (hv : ∀ x y, x < N → y + 1 < N →
      ψ x (y + 1) - ψ x y ≤ cr U (x, y) (x, y + 1) - cr U' (x, y) (x, y + 1))
    (hφ : ∀ y, y < N → φ 0 y ≤ φ (N - 1) y) (hψ : ∀ x, x < N → ψ x 0 ≤ ψ x (N - 1)) :
    bd N U' ≤ bd N U := by
  have key : ∑ v ∈ range N ×ˢ range N,
      ((if v.1 + 1 < N then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) +
       (if v.2 + 1 < N then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0)) ≤ bd N U - bd N U' := by
    unfold bd
    rw [← sum_sub_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ hxy
    have hx : x < N := mem_range.1 (mem_product.1 hxy).1
    have hy : y < N := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < N <;> by_cases c2 : y + 1 < N <;> simp only [c1, c2, ↓reduceIte]
    · linarith [hh x y c1 hy, hv x y hx c2]
    · linarith [hh x y c1 hy]
    · linarith [hv x y hx c2]
    · norm_num
  have h1 : ∑ v ∈ range N ×ˢ range N, (if v.1 + 1 < N then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) =
      ∑ y ∈ range N, (φ (N - 1) y - φ 0 y) := by
    rw [sum_product_right]
    apply sum_congr rfl
    intro y _
    exact tele N (fun x => φ x y)
  have h2 : ∑ v ∈ range N ×ˢ range N, (if v.2 + 1 < N then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0) =
      ∑ x ∈ range N, (ψ x (N - 1) - ψ x 0) := by
    rw [sum_product]
    apply sum_congr rfl
    intro x _
    exact tele N (fun y => ψ x y)
  have k2 : 0 ≤ ∑ v ∈ range N ×ˢ range N,
      ((if v.1 + 1 < N then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) +
       (if v.2 + 1 < N then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0)) := by
    rw [sum_add_distrib, h1, h2]
    apply add_nonneg <;> apply sum_nonneg
    · intro y hy; linarith [hφ y (mem_range.1 hy)]
    · intro x hx; linarith [hψ x (mem_range.1 hx)]
  linarith

theorem sg_congr (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (h : ∀ x y, (x = 0 ∨ y = 0 ∨ x = N - 1 ∨ y = N - 1) → ((x, y) ∈ U' ↔ (x, y) ∈ U)) :
    sg N sign U' = sg N sign U := by
  unfold sg
  apply sum_congr rfl
  intro i _
  simp only [h i 0 (Or.inr (Or.inl rfl)), h (N - 1) i (Or.inr (Or.inr (Or.inl rfl))),
    h i (N - 1) (Or.inr (Or.inr (Or.inr rfl))), h 0 i (Or.inl rfl)]

theorem comp (N : ℕ) (sign : Fin 4 → ℕ → ℤ) (V : Finset (ℕ × ℕ)) :
    ch N sign ((range N ×ˢ range N) \ V) = ch N (fun e i => - sign e i) V + tot N sign := by
  have hb : bd N ((range N ×ˢ range N) \ V) = bd N V := by
    unfold bd
    apply sum_congr rfl
    rintro ⟨x, y⟩ hxy
    have hx : x < N := mem_range.1 (mem_product.1 hxy).1
    have hy : y < N := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < N <;> by_cases c2 : y + 1 < N <;>
      simp only [c1, c2, ↓reduceIte, cr, mem_sdiff, mem_product, mem_range, hx, hy, true_and,
        and_self, not_iff_not]
  have hs : sg N sign ((range N ×ˢ range N) \ V) = sg N (fun e i => - sign e i) V + tot N sign := by
    unfold sg tot
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : i < N := mem_range.1 hi
    have h0 : 0 < N := by omega
    have hN : N - 1 < N := by omega
    simp only [mem_sdiff, mem_product, mem_range, hi', h0, hN, true_and, and_self]
    by_cases h1 : (i, 0) ∈ V <;> by_cases h2 : (N - 1, i) ∈ V <;> by_cases h3 : (i, N - 1) ∈ V <;>
      by_cases h4 : (0, i) ∈ V <;> simp [h1, h2, h3, h4] <;> ring
  unfold ch
  linarith

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

def H0 (l x y : ℕ) : Prop := 1 ≤ x ∧ x ≤ l ∧ 1 ≤ y ∧ y ≤ l
def H1 (l x y : ℕ) : Prop := l + 2 ≤ x ∧ x ≤ 2 * l + 1 ∧ 1 ≤ y ∧ y ≤ l
def H2 (l x y : ℕ) : Prop := l + 2 ≤ x ∧ x ≤ 2 * l + 1 ∧ l + 2 ≤ y ∧ y ≤ 2 * l + 1
def H3 (l x y : ℕ) : Prop := 1 ≤ x ∧ x ≤ l ∧ l + 2 ≤ y ∧ y ≤ 2 * l + 1

def R02 (l : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y, ((x, y) ∈ U ∧ ¬ H1 l x y ∧ ¬ H3 l x y ∧ x < 2 * l + 3 ∧ y < 2 * l + 3) ∨
    ((x, y) ∉ U ∧ ¬ H0 l x y ∧ ¬ H2 l x y)

def Alt1 (l : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∃ U0 U2 : Finset (ℕ × ℕ), U0 ⊆ U ∧ U2 ⊆ U ∧
    (∀ x y, H0 l x y → (x, y) ∈ U0) ∧ (∀ x y, H2 l x y → (x, y) ∉ U0) ∧
    (∀ x y, H2 l x y → (x, y) ∈ U2) ∧ (∀ x y, H0 l x y → (x, y) ∉ U2) ∧
    ch (2 * l + 3) sign U0 + ch (2 * l + 3) sign U2 ≤ ch (2 * l + 3) sign U

def Alt2 (l : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∃ W1 W3 : Finset (ℕ × ℕ), U ⊆ W1 ∧ U ⊆ W3 ∧
    (∀ x y, (x, y) ∈ W1 → x < 2 * l + 3 ∧ y < 2 * l + 3) ∧
    (∀ x y, (x, y) ∈ W3 → x < 2 * l + 3 ∧ y < 2 * l + 3) ∧
    (∀ x y, H1 l x y → (x, y) ∈ W1) ∧ (∀ x y, H3 l x y → (x, y) ∉ W1) ∧
    (∀ x y, H3 l x y → (x, y) ∈ W3) ∧ (∀ x y, H1 l x y → (x, y) ∉ W3) ∧
    ch (2 * l + 3) sign W1 + ch (2 * l + 3) sign W3 ≤
      ch (2 * l + 3) sign U + tot (2 * l + 3) sign

theorem alt1_of (l : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (X : ℕ × ℕ → Prop) [DecidablePred X] (P : ℕ → ℕ → Prop)
    (hsub : U' ⊆ U) (hch : ch (2 * l + 3) sign U' ≤ ch (2 * l + 3) sign U)
    (hP : ∀ x y, (x, y) ∈ U' → P x y)
    (h0 : ∀ x y, H0 l x y → (x, y) ∈ U') (h2 : ∀ x y, H2 l x y → (x, y) ∈ U')
    (hX0 : ∀ x y, H0 l x y → X (x, y)) (hX2 : ∀ x y, H2 l x y → ¬ X (x, y))
    (hh : ∀ x y, P x y → P (x + 1) y → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, P x y → P x (y + 1) → (X (x, y) ↔ X (x, y + 1))) : Alt1 l sign U := by
  refine ⟨U'.filter X, U'.filter (fun v => ¬ X v), (filter_subset _ _).trans hsub,
    (filter_subset _ _).trans hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact mem_filter.2 ⟨h0 x y h, hX0 x y h⟩
  · intro x y h hm; exact hX2 x y h (mem_filter.1 hm).2
  · intro x y h; exact mem_filter.2 ⟨h2 x y h, hX2 x y h⟩
  · intro x y h hm; exact (mem_filter.1 hm).2 (hX0 x y h)
  · exact (F1 _ sign U' X (fun x y a b => hh x y (hP _ _ a) (hP _ _ b))
      (fun x y a b => hv x y (hP _ _ a) (hP _ _ b))).trans hch

theorem alt2_of (l : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (X : ℕ × ℕ → Prop) [DecidablePred X] (P : ℕ → ℕ → Prop)
    (hsub : U ⊆ U') (hch : ch (2 * l + 3) sign U' ≤ ch (2 * l + 3) sign U)
    (hb : ∀ x y, (x, y) ∈ U' → x < 2 * l + 3 ∧ y < 2 * l + 3)
    (hP : ∀ x y, (x, y) ∉ U' → P x y)
    (h1 : ∀ x y, H1 l x y → (x, y) ∉ U') (h3 : ∀ x y, H3 l x y → (x, y) ∉ U')
    (hX1 : ∀ x y, H1 l x y → X (x, y)) (hX3 : ∀ x y, H3 l x y → ¬ X (x, y))
    (hh : ∀ x y, x + 1 < 2 * l + 3 → y < 2 * l + 3 → P x y → P (x + 1) y →
      (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, x < 2 * l + 3 → y + 1 < 2 * l + 3 → P x y → P x (y + 1) →
      (X (x, y) ↔ X (x, y + 1))) : Alt2 l sign U := by
  refine ⟨U' ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter X,
    U' ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (fun v => ¬ X v),
    hsub.trans subset_union_left, hsub.trans subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases mem_union.1 h with h | h
    · exact hb x y h
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    rcases mem_union.1 h with h | h
    · exact hb x y h
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    refine mem_union.2 (Or.inr (mem_filter.2 ⟨?_, hX1 x y h⟩))
    simp only [H1] at h
    simp only [mem_product, mem_range]; omega
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · exact h3 x y h hm
    · exact hX3 x y h (mem_filter.1 hm).2
  · intro x y h
    refine mem_union.2 (Or.inr (mem_filter.2 ⟨?_, hX3 x y h⟩))
    simp only [H3] at h
    simp only [mem_product, mem_range]; omega
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · exact h1 x y h hm
    · exact (mem_filter.1 hm).2 (hX1 x y h)
  · have := F2 (2 * l + 3) sign U' X (fun x y a b c d => hh x y a b (hP _ _ c) (hP _ _ d))
      (fun x y a b c d => hv x y a b (hP _ _ c) (hP _ _ d))
    linarith

theorem caseG (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hc : (l + 1, l + 1) ∉ U) (hMl : (0, l + 1) ∉ U) (hMr : (2 * l + 2, l + 1) ∉ U) :
    Alt1 l sign U := by
  apply alt1_of l sign U U (fun v => v.2 ≤ l ∨ (v.2 = l + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ l))
    (fun x y => ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ (x = l + 1 ∧ y = l + 1) ∧ ¬ (x = 0 ∧ y = l + 1) ∧
      ¬ (x = 2 * l + 2 ∧ y = l + 1) ∧ x < 2 * l + 3 ∧ y < 2 * l + 3) (Subset.refl _) le_rfl
  · intro x y h
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact ⟨a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hc h, by rintro ⟨rfl, rfl⟩; exact hMl h,
        by rintro ⟨rfl, rfl⟩; exact hMr h, a.2.2.1, a.2.2.2⟩
    · exact absurd h h'
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact h'
    · exact absurd h a.1
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact h'
    · exact absurd h a.2
  · intro x y h; simp only [H0] at h; dsimp only; omega
  · intro x y h; simp only [H2] at h; dsimp only; omega
  · intro x y; simp only [H1, H3]; omega
  · intro x y; simp only [H1, H3]; omega

theorem caseG' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hc : (l + 1, l + 1) ∉ U) (hMb : (l + 1, 0) ∉ U) (hMt : (l + 1, 2 * l + 2) ∉ U) :
    Alt1 l sign U := by
  apply alt1_of l sign U U (fun v => v.1 ≤ l ∨ (v.1 = l + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ l))
    (fun x y => ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ (x = l + 1 ∧ y = l + 1) ∧ ¬ (x = l + 1 ∧ y = 0) ∧
      ¬ (x = l + 1 ∧ y = 2 * l + 2) ∧ x < 2 * l + 3 ∧ y < 2 * l + 3) (Subset.refl _) le_rfl
  · intro x y h
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact ⟨a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hc h, by rintro ⟨rfl, rfl⟩; exact hMb h,
        by rintro ⟨rfl, rfl⟩; exact hMt h, a.2.2.1, a.2.2.2⟩
    · exact absurd h h'
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact h'
    · exact absurd h a.1
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact h'
    · exact absurd h a.2
  · intro x y h; simp only [H0] at h; dsimp only; omega
  · intro x y h; simp only [H2] at h; dsimp only; omega
  · intro x y; simp only [H1, H3]; omega
  · intro x y; simp only [H1, H3]; omega

theorem caseD (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hc : (l + 1, l + 1) ∈ U) (hMb : (l + 1, 0) ∈ U) (hMt : (l + 1, 2 * l + 2) ∈ U) :
    Alt2 l sign U := by
  apply alt2_of l sign U U (fun v => l + 2 ≤ v.1 ∨ (v.1 = l + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ l))
    (fun x y => ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = l + 1) ∧ ¬ (x = l + 1 ∧ y = 0) ∧
      ¬ (x = l + 1 ∧ y = 2 * l + 2)) (Subset.refl _) le_rfl
  · intro x y h
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact ⟨a.2.2.1, a.2.2.2⟩
    · exact absurd h h'
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' h
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hc, by rintro ⟨rfl, rfl⟩; exact h hMb,
        by rintro ⟨rfl, rfl⟩; exact h hMt⟩
  · intro x y h hm
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact a.1 h
    · exact h' hm
  · intro x y h hm
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact a.2.1 h
    · exact h' hm
  · intro x y h; simp only [H1] at h; dsimp only; omega
  · intro x y h; simp only [H3] at h; dsimp only; omega
  · intro x y _ _; simp only [H0, H2]; omega
  · intro x y _ _; simp only [H0, H2]; omega

theorem caseD' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hc : (l + 1, l + 1) ∈ U) (hMr : (2 * l + 2, l + 1) ∈ U) (hMl : (0, l + 1) ∈ U) :
    Alt2 l sign U := by
  apply alt2_of l sign U U (fun v => v.2 ≤ l ∨ (v.2 = l + 1 ∧ l + 2 ≤ v.1 ∧ v.1 ≤ 2 * l + 1))
    (fun x y => ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = l + 1) ∧
      ¬ (x = 2 * l + 2 ∧ y = l + 1) ∧ ¬ (x = 0 ∧ y = l + 1)) (Subset.refl _) le_rfl
  · intro x y h
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact ⟨a.2.2.1, a.2.2.2⟩
    · exact absurd h h'
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' h
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hc, by rintro ⟨rfl, rfl⟩; exact h hMr,
        by rintro ⟨rfl, rfl⟩; exact h hMl⟩
  · intro x y h hm
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact a.1 h
    · exact h' hm
  · intro x y h hm
    rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
    · exact a.2.1 h
    · exact h' hm
  · intro x y h; simp only [H1] at h; dsimp only; omega
  · intro x y h; simp only [H3] at h; dsimp only; omega
  · intro x y _ _; simp only [H0, H2]; omega
  · intro x y _ _; simp only [H0, H2]; omega

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

abbrev Zb (l : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = l + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ l + 1) ∨ (v.2 = l + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ l + 1)
abbrev Zb' (l : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = l + 1 ∧ l + 1 ≤ v.2 ∧ v.2 ≤ 2 * l + 1) ∨ (v.2 = l + 1 ∧ l + 1 ≤ v.1 ∧ v.1 ≤ 2 * l + 1)
abbrev Za (l : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = l + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ l + 1) ∨ (v.2 = l + 1 ∧ l + 1 ≤ v.1 ∧ v.1 ≤ 2 * l + 1)
abbrev Za' (l : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = l + 1 ∧ l + 1 ≤ v.2 ∧ v.2 ≤ 2 * l + 1) ∨ (v.2 = l + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ l + 1)

theorem modB (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMb : (l + 1, 0) ∉ U) (hMl : (0, l + 1) ∉ U) :
    ch (2 * l + 3) sign (U.filter (fun v => ¬ Zb l v)) ≤ ch (2 * l + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ (x = l + 1 ∧ y = 0) ∧
      ¬ (x = 0 ∧ y = l + 1)) ∨ ((x, y) ∉ U ∧ ¬ H0 l x y ∧ ¬ H2 l x y) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | h
    · exact Or.inl ⟨h, a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hMb h,
        by rintro ⟨rfl, rfl⟩; exact hMl h⟩
    · exact Or.inr h
  simp only [H0, H1, H2, H3] at d
  have hs : sg (2 * l + 3) sign (U.filter (fun v => ¬ Zb l v)) = sg (2 * l + 3) sign U := by
    refine sg_congr _ sign U _ ?_
    intro x y h
    simp only [mem_filter]; simp only [Zb]
    constructor
    · exact fun h => h.1
    · intro h'; refine ⟨h', ?_⟩; omega
  have hb : bd (2 * l + 3) (U.filter (fun v => ¬ Zb l v)) ≤ bd (2 * l + 3) U := by
    apply pot (2 * l + 3) U _
      (fun x y => if y = l + 1 ∧ x ≤ l + 1 then ind ((x, y) ∈ U)
        else if x = l + 1 ∧ 1 ≤ y ∧ y ≤ l then - ind ((x, y) ∈ U) else 0)
      (fun x y => if x = l + 1 ∧ y ≤ l + 1 then ind ((x, y) ∈ U)
        else if y = l + 1 ∧ 1 ≤ x ∧ x ≤ l then - ind ((x, y) ∈ U) else 0)
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d (x + 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_filter] <;> simp only [ind, Zb, ha, hb, true_and, false_and, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d x (y + 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_filter] <;> simp only [ind, Zb, ha, hb, true_and, false_and, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro y hy
      rcases d 0 y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d (2 * l + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (2 * l + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modB' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMr : (2 * l + 2, l + 1) ∉ U) (hMt : (l + 1, 2 * l + 2) ∉ U) :
    ch (2 * l + 3) sign (U.filter (fun v => ¬ Zb' l v)) ≤ ch (2 * l + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ (x = 2 * l + 2 ∧ y = l + 1) ∧
      ¬ (x = l + 1 ∧ y = 2 * l + 2)) ∨ ((x, y) ∉ U ∧ ¬ H0 l x y ∧ ¬ H2 l x y) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | h
    · exact Or.inl ⟨h, a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hMr h,
        by rintro ⟨rfl, rfl⟩; exact hMt h⟩
    · exact Or.inr h
  simp only [H0, H1, H2, H3] at d
  have hs : sg (2 * l + 3) sign (U.filter (fun v => ¬ Zb' l v)) = sg (2 * l + 3) sign U := by
    refine sg_congr _ sign U _ ?_
    intro x y h
    simp only [mem_filter]; simp only [Zb']
    constructor
    · exact fun h => h.1
    · intro h'; refine ⟨h', ?_⟩; omega
  have hb : bd (2 * l + 3) (U.filter (fun v => ¬ Zb' l v)) ≤ bd (2 * l + 3) U := by
    apply pot (2 * l + 3) U _
      (fun x y => if y = l + 1 ∧ l + 1 ≤ x then - ind ((x, y) ∈ U)
        else if x = l + 1 ∧ l + 2 ≤ y ∧ y ≤ 2 * l + 1 then ind ((x, y) ∈ U) else 0)
      (fun x y => if x = l + 1 ∧ l + 1 ≤ y then - ind ((x, y) ∈ U)
        else if y = l + 1 ∧ l + 2 ≤ x ∧ x ≤ 2 * l + 1 then ind ((x, y) ∈ U) else 0)
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d (x + 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_filter] <;> simp only [ind, Zb', ha, hb, true_and, false_and, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d x (y + 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_filter] <;> simp only [ind, Zb', ha, hb, true_and, false_and, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro y hy
      rcases d 0 y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d (2 * l + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (2 * l + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modA (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMb : (l + 1, 0) ∈ U) (hMr : (2 * l + 2, l + 1) ∈ U) :
    ch (2 * l + 3) sign (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za l)) ≤
      ch (2 * l + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 l x y ∧ ¬ H3 l x y) ∨
      ((x, y) ∉ U ∧ ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = 0) ∧
        ¬ (x = 2 * l + 2 ∧ y = l + 1)) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | ⟨h, a⟩
    · exact Or.inl ⟨h, a.1, a.2.1⟩
    · exact Or.inr ⟨h, a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hMb,
        by rintro ⟨rfl, rfl⟩; exact h hMr⟩
  simp only [H0, H1, H2, H3] at d
  have hs : sg (2 * l + 3) sign (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za l)) =
      sg (2 * l + 3) sign U := by
    refine sg_congr _ sign U _ ?_
    intro x y h
    simp only [mem_union, mem_filter, mem_product, mem_range]; simp only [Za]
    constructor
    · rintro (h' | h')
      · exact h'
      · exfalso; omega
    · exact fun h' => Or.inl h'
  have hb : bd (2 * l + 3) (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za l)) ≤
      bd (2 * l + 3) U := by
    apply pot (2 * l + 3) U _
      (fun x y => if y = l + 1 ∧ l + 1 ≤ x then - ind ((x, y) ∉ U)
        else if x = l + 1 ∧ 1 ≤ y ∧ y ≤ l then ind ((x, y) ∉ U) else 0)
      (fun x y => if x = l + 1 ∧ y ≤ l + 1 then ind ((x, y) ∉ U)
        else if y = l + 1 ∧ l + 2 ≤ x ∧ x ≤ 2 * l + 1 then - ind ((x, y) ∉ U) else 0)
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d (x + 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_union, mem_filter, mem_product, mem_range] <;> simp only [ind, Za, ha, hb, true_and,
          false_and, true_or, false_or, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d x (y + 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_union, mem_filter, mem_product, mem_range] <;> simp only [ind, Za, ha, hb, true_and,
          false_and, true_or, false_or, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro y hy
      rcases d 0 y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d (2 * l + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (2 * l + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modA' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMt : (l + 1, 2 * l + 2) ∈ U) (hMl : (0, l + 1) ∈ U) :
    ch (2 * l + 3) sign (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za' l)) ≤
      ch (2 * l + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 l x y ∧ ¬ H3 l x y) ∨
      ((x, y) ∉ U ∧ ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = 2 * l + 2) ∧
        ¬ (x = 0 ∧ y = l + 1)) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | ⟨h, a⟩
    · exact Or.inl ⟨h, a.1, a.2.1⟩
    · exact Or.inr ⟨h, a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hMt,
        by rintro ⟨rfl, rfl⟩; exact h hMl⟩
  simp only [H0, H1, H2, H3] at d
  have hs : sg (2 * l + 3) sign (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za' l)) =
      sg (2 * l + 3) sign U := by
    refine sg_congr _ sign U _ ?_
    intro x y h
    simp only [mem_union, mem_filter, mem_product, mem_range]; simp only [Za']
    constructor
    · rintro (h' | h')
      · exact h'
      · exfalso; omega
    · exact fun h' => Or.inl h'
  have hb : bd (2 * l + 3) (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za' l)) ≤
      bd (2 * l + 3) U := by
    apply pot (2 * l + 3) U _
      (fun x y => if y = l + 1 ∧ x ≤ l + 1 then ind ((x, y) ∉ U)
        else if x = l + 1 ∧ l + 2 ≤ y ∧ y ≤ 2 * l + 1 then - ind ((x, y) ∉ U) else 0)
      (fun x y => if x = l + 1 ∧ l + 1 ≤ y then - ind ((x, y) ∉ U)
        else if y = l + 1 ∧ 1 ≤ x ∧ x ≤ l then ind ((x, y) ∉ U) else 0)
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d (x + 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_union, mem_filter, mem_product, mem_range] <;> simp only [ind, Za', ha, hb, true_and,
          false_and, true_or, false_or, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro x y hx hy
      rcases d x y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;> rcases d x (y + 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [cr, mem_union, mem_filter, mem_product, mem_range] <;> simp only [ind, Za', ha, hb, true_and,
          false_and, true_or, false_or, iff_true, true_iff,
          iff_false, false_iff, iff_self, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          not_not] <;> (try split_ifs) <;> omega
    · intro y hy
      rcases d 0 y with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d (2 * l + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (2 * l + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

theorem caseB (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMb : (l + 1, 0) ∉ U) (hMl : (0, l + 1) ∉ U) : Alt1 l sign U := by
  apply alt1_of l sign U (U.filter (fun v => ¬ Zb l v)) (fun v => v.1 ≤ l ∧ v.2 ≤ l)
    (fun x y => ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ Zb l (x, y) ∧ ¬ (x = l + 1 ∧ y = 0) ∧
      ¬ (x = 0 ∧ y = l + 1) ∧ x < 2 * l + 3 ∧ y < 2 * l + 3) (filter_subset _ _)
    (modB l hl sign U hR hMb hMl)
  · intro x y h
    have h' := mem_filter.1 h
    rcases hR x y with ⟨_, a⟩ | ⟨h'', _⟩
    · exact ⟨a.1, a.2.1, h'.2, by rintro ⟨rfl, rfl⟩; exact hMb h'.1,
        by rintro ⟨rfl, rfl⟩; exact hMl h'.1, a.2.2.1, a.2.2.2⟩
    · exact absurd h'.1 h''
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · refine mem_filter.2 ⟨h', ?_⟩
      simp only [H0] at h; simp only [Zb]; omega
    · exact absurd h a.1
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · refine mem_filter.2 ⟨h', ?_⟩
      simp only [H2] at h; simp only [Zb]; omega
    · exact absurd h a.2
  · intro x y h; simp only [H0] at h; dsimp only; omega
  · intro x y h; simp only [H2] at h; dsimp only; omega
  · intro x y; simp only [H1, H3, Zb]; omega
  · intro x y; simp only [H1, H3, Zb]; omega

theorem caseB' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMr : (2 * l + 2, l + 1) ∉ U) (hMt : (l + 1, 2 * l + 2) ∉ U) : Alt1 l sign U := by
  apply alt1_of l sign U (U.filter (fun v => ¬ Zb' l v)) (fun v => ¬ (l + 2 ≤ v.1 ∧ l + 2 ≤ v.2))
    (fun x y => ¬ H1 l x y ∧ ¬ H3 l x y ∧ ¬ Zb' l (x, y) ∧ ¬ (x = 2 * l + 2 ∧ y = l + 1) ∧
      ¬ (x = l + 1 ∧ y = 2 * l + 2) ∧ x < 2 * l + 3 ∧ y < 2 * l + 3) (filter_subset _ _)
    (modB' l hl sign U hR hMr hMt)
  · intro x y h
    have h' := mem_filter.1 h
    rcases hR x y with ⟨_, a⟩ | ⟨h'', _⟩
    · exact ⟨a.1, a.2.1, h'.2, by rintro ⟨rfl, rfl⟩; exact hMr h'.1,
        by rintro ⟨rfl, rfl⟩; exact hMt h'.1, a.2.2.1, a.2.2.2⟩
    · exact absurd h'.1 h''
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · refine mem_filter.2 ⟨h', ?_⟩
      simp only [H0] at h; simp only [Zb']; omega
    · exact absurd h a.1
  · intro x y h
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · refine mem_filter.2 ⟨h', ?_⟩
      simp only [H2] at h; simp only [Zb']; omega
    · exact absurd h a.2
  · intro x y h; simp only [H0] at h; dsimp only; omega
  · intro x y h; simp only [H2] at h; dsimp only; omega
  · intro x y; simp only [H1, H3, Zb']; omega
  · intro x y; simp only [H1, H3, Zb']; omega

theorem caseA (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMb : (l + 1, 0) ∈ U) (hMr : (2 * l + 2, l + 1) ∈ U) : Alt2 l sign U := by
  apply alt2_of l sign U (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za l))
    (fun v => l + 2 ≤ v.1 ∧ v.2 ≤ l)
    (fun x y => ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = 0) ∧
      ¬ (x = 2 * l + 2 ∧ y = l + 1) ∧ ¬ (x < 2 * l + 3 ∧ y < 2 * l + 3 ∧ Za l (x, y))) subset_union_left
    (modA l hl sign U hR hMb hMr)
  · intro x y h
    rcases mem_union.1 h with h | h
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact ⟨a.2.2.1, a.2.2.2⟩
      · exact absurd h h'
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    have h1 : (x, y) ∉ U := fun h' => h (mem_union.2 (Or.inl h'))
    have h2 : (x, y) ∉ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za l) :=
      fun h' => h (mem_union.2 (Or.inr h'))
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' h1
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h1 hMb, by rintro ⟨rfl, rfl⟩; exact h1 hMr,
        fun hz => h2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hz.1, mem_range.2 hz.2.1⟩, hz.2.2⟩)⟩
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact a.1 h
      · exact h' hm
    · have := (mem_filter.1 hm).2
      simp only [H1] at h; simp only [Za] at this; omega
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact a.2.1 h
      · exact h' hm
    · have := (mem_filter.1 hm).2
      simp only [H3] at h; simp only [Za] at this; omega
  · intro x y h; simp only [H1] at h; dsimp only; omega
  · intro x y h; simp only [H3] at h; dsimp only; omega
  · intro x y hx hy; simp only [H0, H2, Za]; omega
  · intro x y hx hy; simp only [H0, H2, Za]; omega

theorem caseA' (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U)
    (hMt : (l + 1, 2 * l + 2) ∈ U) (hMl : (0, l + 1) ∈ U) : Alt2 l sign U := by
  apply alt2_of l sign U (U ∪ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za' l))
    (fun v => ¬ (v.1 ≤ l ∧ l + 2 ≤ v.2))
    (fun x y => ¬ H0 l x y ∧ ¬ H2 l x y ∧ ¬ (x = l + 1 ∧ y = 2 * l + 2) ∧
      ¬ (x = 0 ∧ y = l + 1) ∧ ¬ (x < 2 * l + 3 ∧ y < 2 * l + 3 ∧ Za' l (x, y))) subset_union_left
    (modA' l hl sign U hR hMt hMl)
  · intro x y h
    rcases mem_union.1 h with h | h
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact ⟨a.2.2.1, a.2.2.2⟩
      · exact absurd h h'
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    have h1 : (x, y) ∉ U := fun h' => h (mem_union.2 (Or.inl h'))
    have h2 : (x, y) ∉ (range (2 * l + 3) ×ˢ range (2 * l + 3)).filter (Za' l) :=
      fun h' => h (mem_union.2 (Or.inr h'))
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' h1
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h1 hMt, by rintro ⟨rfl, rfl⟩; exact h1 hMl,
        fun hz => h2 (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hz.1, mem_range.2 hz.2.1⟩, hz.2.2⟩)⟩
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact a.1 h
      · exact h' hm
    · have := (mem_filter.1 hm).2
      simp only [H1] at h; simp only [Za'] at this; omega
  · intro x y h hm
    rcases mem_union.1 hm with hm | hm
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact a.2.1 h
      · exact h' hm
    · have := (mem_filter.1 hm).2
      simp only [H3] at h; simp only [Za'] at this; omega
  · intro x y h; simp only [H1] at h; dsimp only; omega
  · intro x y h; simp only [H3] at h; dsimp only; omega
  · intro x y hx hy; simp only [H0, H2, Za']; omega
  · intro x y hx hy; simp only [H0, H2, Za']; omega

theorem dich02 (l : ℕ) (hl : 1 ≤ l) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 l U) :
    Alt1 l sign U ∨ Alt2 l sign U := by
  by_cases hb : (l + 1, 0) ∈ U <;> by_cases hr : (2 * l + 2, l + 1) ∈ U <;>
    by_cases ht : (l + 1, 2 * l + 2) ∈ U <;> by_cases hl' : (0, l + 1) ∈ U <;>
    by_cases hc : (l + 1, l + 1) ∈ U <;>
    first
    | exact Or.inr (caseA l hl sign U hR hb hr)
    | exact Or.inr (caseA' l hl sign U hR ht hl')
    | exact Or.inl (caseB l hl sign U hR hb hl')
    | exact Or.inl (caseB' l hl sign U hR hr ht)
    | exact Or.inl (caseG l hl sign U hR hc hl' hr)
    | exact Or.inl (caseG' l hl sign U hR hc hb ht)
    | exact Or.inr (caseD l hl sign U hR hc hb ht)
    | exact Or.inr (caseD' l hl sign U hR hc hr hl')

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

def Hn (l i j x y : ℕ) : Prop :=
  i * (l + 1) + 1 ≤ x ∧ x < i * (l + 1) + 1 + l ∧ j * (l + 1) + 1 ≤ y ∧ y < j * (l + 1) + 1 + l

def Reg (l : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ)) : Prop :=
  (∀ x y, (x, y) ∈ U → x < 2 * l + 3 ∧ y < 2 * l + 3) ∧
  ∀ (a : Fin 2 × Fin 2) (x y : ℕ), Hn l a.1.val a.2.val x y → ((x, y) ∈ U ↔ a ∈ S)

theorem reg_mk (l : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ))
    (hb : ∀ x y, (x, y) ∈ U → x < 2 * l + 3 ∧ y < 2 * l + 3)
    (h : ∀ x y, (H0 l x y → ((x, y) ∈ U ↔ ((0, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H1 l x y → ((x, y) ∈ U ↔ ((1, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H2 l x y → ((x, y) ∈ U ↔ ((1, 1) : Fin 2 × Fin 2) ∈ S)) ∧
      (H3 l x y → ((x, y) ∈ U ↔ ((0, 1) : Fin 2 × Fin 2) ∈ S))) : Reg l S U := by
  refine ⟨hb, ?_⟩
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ x y hH
  simp only [Hn] at hH
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact (h x y).1 (by simp only [H0]; omega)
  · exact (h x y).2.2.2 (by simp only [H3]; omega)
  · exact (h x y).2.1 (by simp only [H1]; omega)
  · exact (h x y).2.2.1 (by simp only [H2]; omega)

theorem reg_el (l : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ)) (hR : Reg l S U) (x y : ℕ) :
    (H0 l x y → ((x, y) ∈ U ↔ ((0, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H1 l x y → ((x, y) ∈ U ↔ ((1, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H2 l x y → ((x, y) ∈ U ↔ ((1, 1) : Fin 2 × Fin 2) ∈ S)) ∧
      (H3 l x y → ((x, y) ∈ U ↔ ((0, 1) : Fin 2 × Fin 2) ∈ S)) := by
  refine ⟨fun h => hR.2 (0, 0) x y ?_, fun h => hR.2 (1, 0) x y ?_, fun h => hR.2 (1, 1) x y ?_,
    fun h => hR.2 (0, 1) x y ?_⟩
  · show Hn l 0 0 x y; simp only [H0] at h; simp only [Hn]; omega
  · show Hn l 1 0 x y; simp only [H1] at h; simp only [Hn]; omega
  · show Hn l 1 1 x y; simp only [H2] at h; simp only [Hn]; omega
  · show Hn l 0 1 x y; simp only [H3] at h; simp only [Hn]; omega

theorem inC (l x y : ℕ) (hx : x < 2 * l + 3) (hy : y < 2 * l + 3) :
    (x, y) ∈ range (2 * l + 3) ×ˢ range (2 * l + 3) :=
  mem_product.2 ⟨mem_range.2 hx, mem_range.2 hy⟩

theorem inC0 (l x y : ℕ) (h : H0 l x y) : (x, y) ∈ range (2 * l + 3) ×ˢ range (2 * l + 3) := by
  simp only [H0] at h; exact inC l x y (by omega) (by omega)
theorem inC1 (l x y : ℕ) (h : H1 l x y) : (x, y) ∈ range (2 * l + 3) ×ˢ range (2 * l + 3) := by
  simp only [H1] at h; exact inC l x y (by omega) (by omega)
theorem inC2 (l x y : ℕ) (h : H2 l x y) : (x, y) ∈ range (2 * l + 3) ×ˢ range (2 * l + 3) := by
  simp only [H2] at h; exact inC l x y (by omega) (by omega)
theorem inC3 (l x y : ℕ) (h : H3 l x y) : (x, y) ∈ range (2 * l + 3) ×ˢ range (2 * l + 3) := by
  simp only [H3] at h; exact inC l x y (by omega) (by omega)

theorem bC (l : ℕ) (W : Finset (ℕ × ℕ)) (x y : ℕ)
    (h : (x, y) ∈ (range (2 * l + 3) ×ˢ range (2 * l + 3)) \ W) : x < 2 * l + 3 ∧ y < 2 * l + 3 := by
  have := mem_product.1 (mem_sdiff.1 h).1
  exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩

theorem tot_neg (N : ℕ) (sign : Fin 4 → ℕ → ℤ) : tot N (fun e i => - sign e i) = - tot N sign := by
  unfold tot
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _; ring

theorem coarse (l : ℕ) (hl : 2 ≤ l) (sign : Fin 4 → ℕ → ℤ) (A : Finset (Fin 2 × Fin 2) → ℤ)
    (hex : ∀ S, ∃ U, Reg l S U ∧ ch (2 * l + 3) sign U = A S)
    (hmin : ∀ S V, Reg l S V → A S ≤ ch (2 * l + 3) sign V) :
    (A {(0, 0)} + A {(1, 1)} ≤ A {(0, 0), (1, 1)} ∨
      A {(0, 0), (1, 0), (1, 1)} + A {(0, 0), (1, 1), (0, 1)} ≤
        A {(0, 0), (1, 1)} + tot (2 * l + 3) sign) ∧
    (A {(1, 0)} + A {(0, 1)} ≤ A {(1, 0), (0, 1)} ∨
      A {(0, 0), (1, 0), (0, 1)} + A {(1, 0), (1, 1), (0, 1)} ≤
        A {(1, 0), (0, 1)} + tot (2 * l + 3) sign) := by
  constructor
  · obtain ⟨U, hU, hUA⟩ := hex {(0, 0), (1, 1)}
    have eU := reg_el l _ U hU
    have in0 : ∀ x y, H0 l x y → (x, y) ∈ U := fun x y h => ((eU x y).1 h).2 (by decide)
    have out1 : ∀ x y, H1 l x y → (x, y) ∉ U :=
      fun x y h hm => absurd (((eU x y).2.1 h).1 hm) (by decide)
    have in2 : ∀ x y, H2 l x y → (x, y) ∈ U := fun x y h => ((eU x y).2.2.1 h).2 (by decide)
    have out3 : ∀ x y, H3 l x y → (x, y) ∉ U :=
      fun x y h hm => absurd (((eU x y).2.2.2 h).1 hm) (by decide)
    have hR : R02 l U := by
      intro x y
      by_cases h : (x, y) ∈ U
      · exact Or.inl ⟨h, fun h1 => out1 x y h1 h, fun h3 => out3 x y h3 h, hU.1 x y h⟩
      · exact Or.inr ⟨h, fun h0 => h (in0 x y h0), fun h2 => h (in2 x y h2)⟩
    rcases dich02 l (by omega) sign U hR with
      ⟨U0, U2, hs0, hs2, h00, h02, h22, h20, hle⟩ | ⟨W1, W3, hs1, hs3, hb1, hb3, h11, h13, h33, h31, hle⟩
    · left
      have r0 : Reg l {(0, 0)} U0 := by
        refine reg_mk l _ U0 (fun x y h => hU.1 x y (hs0 h)) (fun x y => ⟨fun h => ?_, fun h => ?_,
          fun h => ?_, fun h => ?_⟩)
        · exact iff_of_true (h00 x y h) (by decide)
        · exact iff_of_false (fun hm => out1 x y h (hs0 hm)) (by decide)
        · exact iff_of_false (h02 x y h) (by decide)
        · exact iff_of_false (fun hm => out3 x y h (hs0 hm)) (by decide)
      have r2 : Reg l {(1, 1)} U2 := by
        refine reg_mk l _ U2 (fun x y h => hU.1 x y (hs2 h)) (fun x y => ⟨fun h => ?_, fun h => ?_,
          fun h => ?_, fun h => ?_⟩)
        · exact iff_of_false (h20 x y h) (by decide)
        · exact iff_of_false (fun hm => out1 x y h (hs2 hm)) (by decide)
        · exact iff_of_true (h22 x y h) (by decide)
        · exact iff_of_false (fun hm => out3 x y h (hs2 hm)) (by decide)
      have := hmin _ _ r0
      have := hmin _ _ r2
      linarith
    · right
      have r1 : Reg l {(0, 0), (1, 0), (1, 1)} W1 := by
        refine reg_mk l _ W1 hb1 (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_true (hs1 (in0 x y h)) (by decide)
        · exact iff_of_true (h11 x y h) (by decide)
        · exact iff_of_true (hs1 (in2 x y h)) (by decide)
        · exact iff_of_false (h13 x y h) (by decide)
      have r3 : Reg l {(0, 0), (1, 1), (0, 1)} W3 := by
        refine reg_mk l _ W3 hb3 (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_true (hs3 (in0 x y h)) (by decide)
        · exact iff_of_false (h31 x y h) (by decide)
        · exact iff_of_true (hs3 (in2 x y h)) (by decide)
        · exact iff_of_true (h33 x y h) (by decide)
      have := hmin _ _ r1
      have := hmin _ _ r3
      linarith
  · obtain ⟨U, hU, hUA⟩ := hex {(1, 0), (0, 1)}
    have eU := reg_el l _ U hU
    have out0 : ∀ x y, H0 l x y → (x, y) ∉ U :=
      fun x y h hm => absurd (((eU x y).1 h).1 hm) (by decide)
    have in1 : ∀ x y, H1 l x y → (x, y) ∈ U := fun x y h => ((eU x y).2.1 h).2 (by decide)
    have out2 : ∀ x y, H2 l x y → (x, y) ∉ U :=
      fun x y h hm => absurd (((eU x y).2.2.1 h).1 hm) (by decide)
    have in3 : ∀ x y, H3 l x y → (x, y) ∈ U := fun x y h => ((eU x y).2.2.2 h).2 (by decide)
    have hUC : U ⊆ range (2 * l + 3) ×ˢ range (2 * l + 3) := by
      rintro ⟨x, y⟩ h
      exact inC l x y (hU.1 x y h).1 (hU.1 x y h).2
    have hVV : (range (2 * l + 3) ×ˢ range (2 * l + 3)) \
        ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ U) = U := Finset.sdiff_sdiff_eq_self hUC
    have hcV := comp (2 * l + 3) sign ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ U)
    rw [hVV] at hcV
    have hR : R02 l ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ U) := by
      intro x y
      by_cases h : (x, y) ∈ (range (2 * l + 3) ×ˢ range (2 * l + 3)) \ U
      · exact Or.inl ⟨h, fun h1 => (mem_sdiff.1 h).2 (in1 x y h1),
          fun h3 => (mem_sdiff.1 h).2 (in3 x y h3), bC l U x y h⟩
      · exact Or.inr ⟨h, fun h0 => h (mem_sdiff.2 ⟨inC0 l x y h0, out0 x y h0⟩),
          fun h2 => h (mem_sdiff.2 ⟨inC2 l x y h2, out2 x y h2⟩)⟩
    rcases dich02 l (by omega) (fun e i => - sign e i) _ hR with
      ⟨V0, V2, hs0, hs2, h00, h02, h22, h20, hle⟩ | ⟨W1, W3, hs1, hs3, hb1, hb3, h11, h13, h33, h31, hle⟩
    · right
      have c0 := comp (2 * l + 3) sign V0
      have c2 := comp (2 * l + 3) sign V2
      have r0 : Reg l {(1, 0), (1, 1), (0, 1)} ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ V0) := by
        refine reg_mk l _ _ (bC l V0) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h00 x y h)) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC1 l x y h,
            fun hm => (mem_sdiff.1 (hs0 hm)).2 (in1 x y h)⟩) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC2 l x y h, h02 x y h⟩) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC3 l x y h,
            fun hm => (mem_sdiff.1 (hs0 hm)).2 (in3 x y h)⟩) (by decide)
      have r2 : Reg l {(0, 0), (1, 0), (0, 1)} ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ V2) := by
        refine reg_mk l _ _ (bC l V2) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_true (mem_sdiff.2 ⟨inC0 l x y h, h20 x y h⟩) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC1 l x y h,
            fun hm => (mem_sdiff.1 (hs2 hm)).2 (in1 x y h)⟩) (by decide)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h22 x y h)) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC3 l x y h,
            fun hm => (mem_sdiff.1 (hs2 hm)).2 (in3 x y h)⟩) (by decide)
      have := hmin _ _ r0
      have := hmin _ _ r2
      linarith
    · left
      have c1 := comp (2 * l + 3) sign W1
      have c3 := comp (2 * l + 3) sign W3
      have tn := tot_neg (2 * l + 3) sign
      have r1 : Reg l {(0, 1)} ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ W1) := by
        refine reg_mk l _ _ (bC l W1) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
            (hs1 (mem_sdiff.2 ⟨inC0 l x y h, out0 x y h⟩))) (by decide)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h11 x y h)) (by decide)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
            (hs1 (mem_sdiff.2 ⟨inC2 l x y h, out2 x y h⟩))) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC3 l x y h, h13 x y h⟩) (by decide)
      have r3 : Reg l {(1, 0)} ((range (2 * l + 3) ×ˢ range (2 * l + 3)) \ W3) := by
        refine reg_mk l _ _ (bC l W3) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
            (hs3 (mem_sdiff.2 ⟨inC0 l x y h, out0 x y h⟩))) (by decide)
        · exact iff_of_true (mem_sdiff.2 ⟨inC1 l x y h, h31 x y h⟩) (by decide)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
            (hs3 (mem_sdiff.2 ⟨inC2 l x y h, out2 x y h⟩))) (by decide)
        · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h33 x y h)) (by decide)
      have := hmin _ _ r1
      have := hmin _ _ r3
      linarith

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

noncomputable def stp (u v : Fin 3) : ℤ :=
  @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1)
noncomputable def ddx (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x + 1) y)
noncomputable def ddy (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y + 1))
noncomputable def arnd (f : ℕ → ℕ → Fin 3) (x y len : ℕ) : ℤ :=
  ∑ i ∈ range len, (ddx f (x + i) y + ddy f (x + len) (y + i) - ddx f (x + i) (y + len) - ddy f x (y + i))
noncomputable def rst (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  @ite ℤ (e = 0) (Classical.propDecidable _) (ddx f i 0)
    (@ite ℤ (e = 1) (Classical.propDecidable _) (ddy f d i)
      (@ite ℤ (e = 2) (Classical.propDecidable _) (-(ddx f i d)) (-(ddy f 0 i))))

def legalK (l k : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ k * (2 * (l + 1) + 1), ∀ y ≤ k * (2 * (l + 1) + 1),
    (x % (k * (l + 1)) ≤ k ∨ y % (k * (l + 1)) ≤ k) →
    (x < k * (2 * (l + 1) + 1) → ((x + 1) % (k * (l + 1)) ≤ k ∨ y % (k * (l + 1)) ≤ k) →
      f x y ≠ f (x + 1) y) ∧
    (y < k * (2 * (l + 1) + 1) → (x % (k * (l + 1)) ≤ k ∨ (y + 1) % (k * (l + 1)) ≤ k) →
      f x y ≠ f x (y + 1))

def Wit (l k : ℕ) (rim f : ℕ → ℕ → Fin 3) : Prop :=
  legalK l k f ∧ f 0 0 = rim 0 0 ∧
    ∀ (e : Fin 4) (i : ℕ), i < k * (2 * (l + 1) + 1) →
      rst f (k * (2 * (l + 1) + 1)) e i = rst rim (2 * (l + 1) + 1) e (i / k)

theorem fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by revert e; decide

theorem rst0 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rst f d 0 i = ddx f i 0 := by
  unfold rst; exact if_pos rfl
theorem rst1 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rst f d 1 i = ddy f d i := by
  unfold rst; exact (if_neg (by decide)).trans (if_pos rfl)
theorem rst2 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rst f d 2 i = -(ddx f i d) := by
  unfold rst; exact (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
theorem rst3 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rst f d 3 i = -(ddy f 0 i) := by
  unfold rst
  exact (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_neg (by decide)))

theorem stp_pm (u v : Fin 3) : stp u v = 1 ∨ stp u v = -1 := by
  unfold stp; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rst_pm (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) : rst f d e i = 1 ∨ rst f d e i = -1 := by
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [rst0]; exact stp_pm _ _
  · rw [rst1]; exact stp_pm _ _
  · rw [rst2]; unfold ddx; rcases stp_pm (f i d) (f (i + 1) d) with h | h <;> rw [h] <;> simp
  · rw [rst3]; unfold ddy; rcases stp_pm (f 0 i) (f 0 (i + 1)) with h | h <;> rw [h] <;> simp

theorem stp_inj (u v v' : Fin 3) (h1 : u ≠ v) (h2 : u ≠ v') (h : stp u v = stp u v') : v = v' := by
  unfold stp at h
  have hu := u.isLt
  have hv := v.isLt
  have hv' := v'.isLt
  have n1 : u.val ≠ v.val := fun e => h1 (Fin.ext e)
  have n2 : u.val ≠ v'.val := fun e => h2 (Fin.ext e)
  apply Fin.ext
  split_ifs at h with a b b
  all_goals first | omega | (norm_num at h)

theorem pins_of (d : ℕ) (f g : ℕ → ℕ → Fin 3)
    (pf : ∀ i < d, f i 0 ≠ f (i + 1) 0 ∧ f i d ≠ f (i + 1) d ∧ f 0 i ≠ f 0 (i + 1) ∧ f d i ≠ f d (i + 1))
    (pg : ∀ i < d, g i 0 ≠ g (i + 1) 0 ∧ g i d ≠ g (i + 1) d ∧ g 0 i ≠ g 0 (i + 1) ∧ g d i ≠ g d (i + 1))
    (h0 : f 0 0 = g 0 0) (hs : ∀ (e : Fin 4) (i : ℕ), i < d → rst f d e i = rst g d e i) :
    ∀ i ≤ d, f i 0 = g i 0 ∧ f i d = g i d ∧ f 0 i = g 0 i ∧ f d i = g d i := by
  have hb : ∀ i, i ≤ d → f i 0 = g i 0 := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have e := ih (by omega)
      have s := hs 0 n (by omega)
      rw [rst0, rst0] at s
      unfold ddx at s
      rw [e] at s
      exact stp_inj _ _ _ (by rw [← e]; exact (pf n (by omega)).1) (pg n (by omega)).1 s
  have hl : ∀ i, i ≤ d → f 0 i = g 0 i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have e := ih (by omega)
      have s := hs 3 n (by omega)
      rw [rst3, rst3] at s
      have s := neg_inj.1 s
      unfold ddy at s
      rw [e] at s
      exact stp_inj _ _ _ (by rw [← e]; exact (pf n (by omega)).2.2.1) (pg n (by omega)).2.2.1 s
  have hr : ∀ i, i ≤ d → f d i = g d i := by
    intro i
    induction i with
    | zero => intro _; exact hb d le_rfl
    | succ n ih =>
      intro hn
      have e := ih (by omega)
      have s := hs 1 n (by omega)
      rw [rst1, rst1] at s
      unfold ddy at s
      rw [e] at s
      exact stp_inj _ _ _ (by rw [← e]; exact (pf n (by omega)).2.2.2) (pg n (by omega)).2.2.2 s
  have ht : ∀ i, i ≤ d → f i d = g i d := by
    intro i
    induction i with
    | zero => intro _; exact hl d le_rfl
    | succ n ih =>
      intro hn
      have e := ih (by omega)
      have s := hs 2 n (by omega)
      rw [rst2, rst2] at s
      have s := neg_inj.1 s
      unfold ddx at s
      rw [e] at s
      exact stp_inj _ _ _ (by rw [← e]; exact (pf n (by omega)).2.1) (pg n (by omega)).2.1 s
  exact fun i hi => ⟨hb i hi, ht i hi, hl i hi, hr i hi⟩

theorem rst_congr (d : ℕ) (f g : ℕ → ℕ → Fin 3)
    (hp : ∀ i ≤ d, f i 0 = g i 0 ∧ f i d = g i d ∧ f 0 i = g 0 i ∧ f d i = g d i)
    (e : Fin 4) (i : ℕ) (hi : i < d) : rst f d e i = rst g d e i := by
  have a := hp i (by omega)
  have b := hp (i + 1) (by omega)
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [rst0, rst0]; unfold ddx; rw [a.1, b.1]
  · rw [rst1, rst1]; unfold ddy; rw [a.2.2.2, b.2.2.2]
  · rw [rst2, rst2]; unfold ddx; rw [a.2.1, b.2.1]
  · rw [rst3, rst3]; unfold ddy; rw [a.2.2.1, b.2.2.1]

theorem dmod (l k : ℕ) (hl : 1 ≤ l) (hk : 0 < k) : (k * (2 * (l + 1) + 1)) % (k * (l + 1)) = k := by
  have : k * (2 * (l + 1) + 1) = k + (k * (l + 1)) * 2 := by ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]

theorem boundary_proper (l k : ℕ) (hl : 1 ≤ l) (hk : 0 < k) (f : ℕ → ℕ → Fin 3) (hf : legalK l k f) :
    ∀ i < k * (2 * (l + 1) + 1), f i 0 ≠ f (i + 1) 0 ∧
      f i (k * (2 * (l + 1) + 1)) ≠ f (i + 1) (k * (2 * (l + 1) + 1)) ∧
      f 0 i ≠ f 0 (i + 1) ∧ f (k * (2 * (l + 1) + 1)) i ≠ f (k * (2 * (l + 1) + 1)) (i + 1) := by
  have z0 : 0 % (k * (l + 1)) ≤ k := by simp
  have md : (k * (2 * (l + 1) + 1)) % (k * (l + 1)) ≤ k := by rw [dmod l k hl hk]
  intro i hi
  exact ⟨(hf i hi.le 0 (Nat.zero_le _) (Or.inr z0)).1 hi (Or.inr z0),
    (hf i hi.le _ le_rfl (Or.inr md)).1 hi (Or.inr md),
    (hf 0 (Nat.zero_le _) i hi.le (Or.inl z0)).2 hi (Or.inl z0),
    (hf _ le_rfl i hi.le (Or.inl md)).2 hi (Or.inl md)⟩

theorem arnd_rst (g : ℕ → ℕ → Fin 3) (n : ℕ) :
    arnd g 0 0 n = ∑ i ∈ range n, (rst g n 0 i + rst g n 1 i + rst g n 2 i + rst g n 3 i) := by
  unfold arnd
  apply sum_congr rfl
  intro i _
  rw [rst0, rst1, rst2, rst3]
  simp only [zero_add]
  ring

theorem arnd_scale (k N : ℕ) (hk : 0 < k) (rim f0 : ℕ → ℕ → Fin 3)
    (hst : ∀ (e : Fin 4) (i : ℕ), i < k * N → rst f0 (k * N) e i = rst rim N e (i / k)) :
    arnd f0 0 0 (k * N) = (k : ℤ) * arnd rim 0 0 N := by
  rw [arnd_rst, arnd_rst,
    ← B84.sum_range_mul_div k N hk (fun j => rst rim N 0 j + rst rim N 1 j + rst rim N 2 j + rst rim N 3 j)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.1 hi
  rw [hst 0 i this, hst 1 i this, hst 2 i this, hst 3 i this]

noncomputable def chM (D : ℕ) (f0 : ℕ → ℕ → Fin 3) (U : Finset (ℕ × ℕ)) : ℤ :=
  (∑ v ∈ range D ×ˢ range D,
    ((@ite ℤ (v.1 + 1 < D) (Classical.propDecidable _)
        (@ite ℤ (v ∈ U ↔ (v.1 + 1, v.2) ∈ U) (Classical.propDecidable _) 0 1) 0) +
     (@ite ℤ (v.2 + 1 < D) (Classical.propDecidable _)
        (@ite ℤ (v ∈ U ↔ (v.1, v.2 + 1) ∈ U) (Classical.propDecidable _) 0 1) 0))) +
  ∑ i ∈ range D,
    ((@ite ℤ ((i, 0) ∈ U) (Classical.propDecidable _) (ddx f0 i 0) 0) +
     (@ite ℤ ((D - 1, i) ∈ U) (Classical.propDecidable _) (ddy f0 D i) 0) -
     (@ite ℤ ((i, D - 1) ∈ U) (Classical.propDecidable _) (ddx f0 i D) 0) -
     (@ite ℤ ((0, i) ∈ U) (Classical.propDecidable _) (ddy f0 0 i) 0))

theorem chM_eq (N k : ℕ) (sign : Fin 4 → ℕ → ℤ) (f0 : ℕ → ℕ → Fin 3)
    (hst : ∀ (e : Fin 4) (i : ℕ), i < k * N → rst f0 (k * N) e i = sign e (i / k))
    (W : Finset (ℕ × ℕ)) : chM (k * N) f0 W = B84.chargeStd N k sign W := by
  unfold chM B84.chargeStd
  dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    · rw [B84.ite_congr_inst _ (inferInstance)]
      congr 1
      rw [B84.ite_congr_inst _ (inferInstance)]
      exact B84.crossedStd_eq W v (v.1 + 1, v.2)
    · rw [B84.ite_congr_inst _ (inferInstance)]
      congr 1
      rw [B84.ite_congr_inst _ (inferInstance)]
      exact B84.crossedStd_eq W v (v.1, v.2 + 1)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have s0 := hst 0 i hi'
    have s1 := hst 1 i hi'
    have s2 := hst 2 i hi'
    have s3 := hst 3 i hi'
    rw [rst0] at s0
    rw [rst1] at s1
    rw [rst2] at s2
    rw [rst3] at s3
    rw [← s0, ← s1, ← s2, ← s3]
    by_cases h1 : (i, 0) ∈ W <;> by_cases h2 : (k * N - 1, i) ∈ W <;>
      by_cases h3 : (i, k * N - 1) ∈ W <;> by_cases h4 : (0, i) ∈ W <;>
      simp [h1, h2, h3, h4] <;> ring

def regK (l k : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ range (k * (2 * (l + 1) + 1)) ×ˢ range (k * (2 * (l + 1) + 1)) ∧
  ∀ a : Fin 2 × Fin 2, ∀ x < k * l, ∀ y < k * l,
    (k * (a.1.val * (l + 1) + 1) + x, k * (a.2.val * (l + 1) + 1) + y) ∈ U ↔
      (k * (a.1.val * (l + 1) + 1), k * (a.2.val * (l + 1) + 1)) ∈ U

def holK (l k : ℕ) (U : Finset (ℕ × ℕ)) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter (fun a : Fin 2 × Fin 2 =>
    (k * (a.1.val * (l + 1) + 1), k * (a.2.val * (l + 1) + 1)) ∈ U)

def Scal (l k : ℕ) (sign : Fin 4 → ℕ → ℤ) (A : Finset (Fin 2 × Fin 2) → ℤ) : Prop :=
  ∀ S : Finset (Fin 2 × Fin 2), ∃ U, regK l k U ∧ holK l k U = S ∧
    B84.chargeStd (2 * (l + 1) + 1) k sign U = (k : ℤ) * A S ∧
    ∀ V, regK l k V → holK l k V = S → (k : ℤ) * A S ≤ B84.chargeStd (2 * (l + 1) + 1) k sign V

theorem scal_exists (l : ℕ) (hl : 2 ≤ l) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, sign dir i = 1 ∨ sign dir i = -1) :
    ∃ A : Finset (Fin 2 × Fin 2) → ℤ, ∀ k, 0 < k → Scal l k sign A := by
  obtain ⟨A, hA⟩ := B84.main_proof 2 1 l le_rfl one_pos hl sign (fun dir i _ => hsign dir i)
  refine ⟨A, fun k hk => ?_⟩
  have h := hA k hk
  simp only [Nat.add_comm 1 l] at h
  unfold Scal regK holK
  exact h

theorem hol_eq (l k : ℕ) (U : Finset (ℕ × ℕ)) :
    @Finset.filter (Fin 2 × Fin 2)
      (fun a => (k * (a.1.val * (l + 1) + 1), k * (a.2.val * (l + 1) + 1)) ∈ U)
      (fun _ => Classical.propDecidable _) Finset.univ = holK l k U :=
  B84.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

theorem reg1_to (l : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ))
    (h : regK l 1 U ∧ holK l 1 U = S) : Reg l S U := by
  obtain ⟨⟨hsub, hreg⟩, hhol⟩ := h
  simp only [one_mul] at hsub hreg
  refine ⟨fun x y hm => ?_, fun a x y hH => ?_⟩
  · have := hsub hm
    simp only [mem_product, mem_range] at this
    omega
  · unfold Hn at hH
    have key := hreg a (x - (a.1.val * (l + 1) + 1)) (by omega) (y - (a.2.val * (l + 1) + 1)) (by omega)
    have ex : a.1.val * (l + 1) + 1 + (x - (a.1.val * (l + 1) + 1)) = x := by omega
    have ey : a.2.val * (l + 1) + 1 + (y - (a.2.val * (l + 1) + 1)) = y := by omega
    rw [ex, ey] at key
    rw [key, ← hhol]
    simp only [holK, one_mul, mem_filter, mem_univ, true_and]

theorem reg1_from (l : ℕ) (hl : 1 ≤ l) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ))
    (h : Reg l S U) : regK l 1 U ∧ holK l 1 U = S := by
  obtain ⟨hb, hR⟩ := h
  have hloc : ∀ a : Fin 2 × Fin 2,
      ((a.1.val * (l + 1) + 1, a.2.val * (l + 1) + 1) ∈ U ↔ a ∈ S) :=
    fun a => hR a _ _ (by unfold Hn; omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ hm
    have := hb x y hm
    simp only [one_mul, mem_product, mem_range]
    omega
  · intro a x hx y hy
    simp only [one_mul] at hx hy ⊢
    rw [hloc a]
    exact hR a _ _ (by unfold Hn; omega)
  · ext a
    simp only [holK, one_mul, mem_filter, mem_univ, true_and]
    exact hloc a

theorem chstd_one (l : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) :
    B84.chargeStd (2 * (l + 1) + 1) 1 sign U = ch (2 * l + 3) sign U := by
  have e : 2 * (l + 1) + 1 = 2 * l + 3 := by ring
  rw [e]
  unfold B84.chargeStd ch bd sg cr
  simp only [one_mul, Nat.div_one, B84.crossedStd_eq]

theorem coarse' (l : ℕ) (hl : 2 ≤ l) (sign : Fin 4 → ℕ → ℤ) (A : Finset (Fin 2 × Fin 2) → ℤ)
    (h1 : Scal l 1 sign A) :
    (A {(0, 0)} + A {(1, 1)} ≤ A {(0, 0), (1, 1)} ∨
      A {(0, 0), (1, 0), (1, 1)} + A {(0, 0), (1, 1), (0, 1)} ≤
        A {(0, 0), (1, 1)} + tot (2 * l + 3) sign) ∧
    (A {(1, 0)} + A {(0, 1)} ≤ A {(1, 0), (0, 1)} ∨
      A {(0, 0), (1, 0), (0, 1)} + A {(1, 0), (1, 1), (0, 1)} ≤
        A {(1, 0), (0, 1)} + tot (2 * l + 3) sign) := by
  apply coarse l hl sign A
  · intro S
    obtain ⟨U, hr, hh, hc, _⟩ := h1 S
    refine ⟨U, reg1_to l S U ⟨hr, hh⟩, ?_⟩
    rw [← chstd_one, hc]; simp
  · intro S V hV
    obtain ⟨U, _, _, _, hm⟩ := h1 S
    have h := reg1_from l (by omega) S V hV
    have := hm V h.1 h.2
    rw [chstd_one] at this
    simpa using this

def regM (D p b ll : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ range D ×ˢ range D ∧
  ∀ a : Fin 2 × Fin 2, ∀ x < ll, ∀ y < ll,
    (a.1.val * p + b + x, a.2.val * p + b + y) ∈ U ↔ (a.1.val * p + b, a.2.val * p + b) ∈ U

noncomputable def holM (p b : ℕ) (U : Finset (ℕ × ℕ)) : Finset (Fin 2 × Fin 2) :=
  @Finset.filter (Fin 2 × Fin 2) (fun a => (a.1.val * p + b, a.2.val * p + b) ∈ U)
    (fun _ => Classical.propDecidable _) Finset.univ

def legM (p D b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ D, ∀ y ≤ D, (x % p ≤ b ∨ y % p ≤ b) →
    (x < D → ((x + 1) % p ≤ b ∨ y % p ≤ b) → f x y ≠ f (x + 1) y) ∧
    (y < D → (x % p ≤ b ∨ (y + 1) % p ≤ b) → f x y ≠ f x (y + 1))

set_option maxHeartbeats 1600000 in
theorem M30 (k l : ℕ) (hk : 0 < k) (h2 : 2 ≤ k * l) (f0 : ℕ → ℕ → Fin 3)
    (hp : ∀ i < 2 * (k + k * l) + k, f0 i 0 ≠ f0 (i + 1) 0 ∧
      f0 i (2 * (k + k * l) + k) ≠ f0 (i + 1) (2 * (k + k * l) + k) ∧
      f0 0 i ≠ f0 0 (i + 1) ∧ f0 (2 * (k + k * l) + k) i ≠ f0 (2 * (k + k * l) + k) (i + 1)) :
    ∃ pick : Finset (Fin 2 × Fin 2) → Finset (ℕ × ℕ),
      (∀ S, regM (2 * (k + k * l) + k) (k + k * l) k (k * l) (pick S) ∧
        holM (k + k * l) k (pick S) = S ∧
        ∀ U, regM (2 * (k + k * l) + k) (k + k * l) k (k * l) U → holM (k + k * l) k U = S →
          chM (2 * (k + k * l) + k) f0 (pick S) ≤ chM (2 * (k + k * l) + k) f0 U) ∧
      ∀ z' : Fin 2 × Fin 2 → ℤ,
        (∃ f : ℕ → ℕ → Fin 3, legM (k + k * l) (2 * (k + k * l) + k) k f ∧
          (∀ i ≤ 2 * (k + k * l) + k, f i 0 = f0 i 0 ∧
            f i (2 * (k + k * l) + k) = f0 i (2 * (k + k * l) + k) ∧
            f 0 i = f0 0 i ∧ f (2 * (k + k * l) + k) i = f0 (2 * (k + k * l) + k) i) ∧
          ∀ a' : Fin 2 × Fin 2,
            arnd f (a'.1.val * (k + k * l) + k) (a'.2.val * (k + k * l) + k) (k * l) = 6 * z' a') ↔
        ((6 * ∑ a', z' a') = arnd f0 0 0 (2 * (k + k * l) + k) ∧
          ∀ S : Finset (Fin 2 × Fin 2),
            6 * (∑ a' ∈ S, z' a') ≤ chM (2 * (k + k * l) + k) f0 (pick S)) :=
  B30.main_proof 2 k (k * l) le_rfl hk h2 f0 hp

theorem regM_K (l k : ℕ) (U : Finset (ℕ × ℕ)) :
    regM (k * (2 * (l + 1) + 1)) (k * (l + 1)) k (k * l) U ↔ regK l k U := by
  have en : ∀ n : ℕ, n * (k * (l + 1)) + k = k * (n * (l + 1) + 1) := by intro n; ring
  unfold regM regK
  simp only [en]

theorem holM_K (l k : ℕ) (U : Finset (ℕ × ℕ)) : holM (k * (l + 1)) k U = holK l k U := by
  have en : ∀ n : ℕ, n * (k * (l + 1)) + k = k * (n * (l + 1) + 1) := by intro n; ring
  unfold holM holK
  exact B84.filter_univ_eq _ _ _ _ _ _ (fun a => by rw [en, en])

theorem fine (l k : ℕ) (hl : 2 ≤ l) (hk : 0 < k) (rim : ℕ → ℕ → Fin 3)
    (A : Finset (Fin 2 × Fin 2) → ℤ)
    (hA : Scal l k (fun e j => rst rim (2 * (l + 1) + 1) e j) A)
    (f0 : ℕ → ℕ → Fin 3) (h0 : Wit l k rim f0) (z' : Fin 2 × Fin 2 → ℤ) :
    (∃ f, Wit l k rim f ∧ ∀ a' : Fin 2 × Fin 2,
      arnd f (k * (a'.1.val * (l + 1) + 1)) (k * (a'.2.val * (l + 1) + 1)) (k * l) = 6 * z' a') ↔
    (6 * ∑ a', z' a' = (k : ℤ) * arnd rim 0 0 (2 * (l + 1) + 1) ∧
      ∀ S : Finset (Fin 2 × Fin 2), 6 * ∑ a' ∈ S, z' a' ≤ (k : ℤ) * A S) := by
  have h2 : 2 ≤ k * l := by nlinarith
  have eD : 2 * (k + k * l) + k = k * (2 * (l + 1) + 1) := by ring
  have e3 : k + k * l = k * (l + 1) := by ring
  have en : ∀ n : ℕ, n * (k * (l + 1)) + k = k * (n * (l + 1) + 1) := by intro n; ring
  have p0 := boundary_proper l k (by omega) hk f0 h0.1
  have M := M30 k l hk h2 f0 (by rw [eD]; exact p0)
  rw [eD, e3] at M
  obtain ⟨pick, hpick, hreal⟩ := M
  have hst0 : ∀ (e : Fin 4) (i : ℕ), i < k * (2 * (l + 1) + 1) →
      rst f0 (k * (2 * (l + 1) + 1)) e i = (fun e j => rst rim (2 * (l + 1) + 1) e j) e (i / k) :=
    h0.2.2
  have hch : ∀ W, chM (k * (2 * (l + 1) + 1)) f0 W =
      B84.chargeStd (2 * (l + 1) + 1) k (fun e j => rst rim (2 * (l + 1) + 1) e j) W :=
    chM_eq _ k _ f0 hst0
  have hpk : ∀ S, chM (k * (2 * (l + 1) + 1)) f0 (pick S) = (k : ℤ) * A S := by
    intro S
    obtain ⟨hreg, hhol, hmin⟩ := hpick S
    obtain ⟨U, hUr, hUh, hUc, hUm⟩ := hA S
    apply le_antisymm
    · have := hmin U ((regM_K l k U).2 hUr) ((holM_K l k U).trans hUh)
      rw [hch U, hUc] at this
      exact this
    · rw [hch]
      exact hUm (pick S) ((regM_K l k _).1 hreg) ((holM_K l k _).symm.trans hhol)
  have hT := arnd_scale k (2 * (l + 1) + 1) hk rim f0 h0.2.2
  constructor
  · rintro ⟨f, hW, har⟩
    have pf := boundary_proper l k (by omega) hk f hW.1
    have hpin := pins_of (k * (2 * (l + 1) + 1)) f f0 pf p0 (hW.2.1.trans h0.2.1.symm)
      (fun e i hi => (hW.2.2 e i hi).trans (h0.2.2 e i hi).symm)
    have := (hreal z').1 ⟨f, hW.1, hpin, fun a' => by rw [en, en]; exact har a'⟩
    refine ⟨?_, fun S => ?_⟩
    · rw [← hT]; exact this.1
    · rw [← hpk S]; exact this.2 S
  · rintro ⟨hs, hc⟩
    obtain ⟨f, hleg, hpin, har⟩ := (hreal z').2
      ⟨hs.trans hT.symm, fun S => (hc S).trans_eq (hpk S).symm⟩
    refine ⟨f, ⟨hleg, (hpin 0 (Nat.zero_le _)).1.trans h0.2.1, fun e i hi => ?_⟩, fun a' => ?_⟩
    · rw [rst_congr _ f f0 hpin e i hi]
      exact h0.2.2 e i hi
    · have := har a'
      rw [en, en] at this
      exact this

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

noncomputable def lx (l : ℕ) (a : Fin 4) : ℕ :=
  @ite ℕ (a = 1 ∨ a = 2) (Classical.propDecidable _) (l + 1 + 1) 1
noncomputable def ly (l : ℕ) (a : Fin 4) : ℕ :=
  @ite ℕ (a = 2 ∨ a = 3) (Classical.propDecidable _) (l + 1 + 1) 1

def real (l k : ℕ) (rim : ℕ → ℕ → Fin 3) (z : Fin 4 → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → Fin 3, legalK l k f ∧ f 0 0 = rim 0 0 ∧
    (∀ (e : Fin 4) (i : ℕ), i < k * (2 * (l + 1) + 1) →
      rst f (k * (2 * (l + 1) + 1)) e i = rst rim (2 * (l + 1) + 1) e (i / k)) ∧
    ∀ a : Fin 4, arnd f (k * lx l a) (k * ly l a) (k * l) = 6 * z a

noncomputable def obs (z : Fin 4 → ℤ) (a : Fin 4) (pair : Bool) : ℤ :=
  @ite ℤ (pair = true) (Classical.propDecidable _) (z a + z (a + 1)) (z a)

def missed' (l k : ℕ) (rim : ℕ → ℕ → Fin 3) : Prop :=
  ∃ z : Fin 4 → ℤ, (6 * ∑ a, z a) = (k : ℤ) * arnd rim 0 0 (2 * (l + 1) + 1) ∧
    (∀ (a : Fin 4) (pair : Bool), ∃ u v, real l k rim u ∧ real l k rim v ∧
      obs u a pair ≤ obs z a pair ∧ obs z a pair ≤ obs v a pair) ∧ ¬ real l k rim z

def ix (a' : Fin 2 × Fin 2) : Fin 4 :=
  if a'.1 = 0 then (if a'.2 = 0 then 0 else 3) else (if a'.2 = 0 then 1 else 2)
def jx (a : Fin 4) : Fin 2 × Fin 2 :=
  if a = 0 then (0, 0) else if a = 1 then (1, 0) else if a = 2 then (1, 1) else (0, 1)

theorem ix_jx : ∀ a : Fin 4, ix (jx a) = a := by decide

theorem lxy (l : ℕ) : ∀ a' : Fin 2 × Fin 2,
    lx l (ix a') = a'.1.val * (l + 1) + 1 ∧ ly l (ix a') = a'.2.val * (l + 1) + 1 := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> (constructor <;> simp [lx, ly, ix])

theorem sum_ix (w : Fin 4 → ℤ) : ∑ a' : Fin 2 × Fin 2, w (ix a') = w 0 + w 1 + w 2 + w 3 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, ix]
  ring

theorem sum4 (w : Fin 4 → ℤ) : ∑ a, w a = w 0 + w 1 + w 2 + w 3 := by
  simp [Fin.sum_univ_four]

theorem S_cases : ∀ S : Finset (Fin 2 × Fin 2),
    S = ∅ ∨ S = {(0, 0)} ∨ S = {(1, 0)} ∨ S = {(1, 1)} ∨ S = {(0, 1)} ∨
    S = {(0, 0), (1, 0)} ∨ S = {(1, 0), (1, 1)} ∨ S = {(1, 1), (0, 1)} ∨ S = {(0, 0), (0, 1)} ∨
    S = {(0, 0), (1, 1)} ∨ S = {(1, 0), (0, 1)} ∨
    S = {(0, 0), (1, 0), (1, 1)} ∨ S = {(1, 0), (1, 1), (0, 1)} ∨ S = {(0, 0), (1, 1), (0, 1)} ∨
    S = {(0, 0), (1, 0), (0, 1)} ∨ S = {(0, 0), (1, 0), (1, 1), (0, 1)} := by decide

def CutAll (B : Finset (Fin 2 × Fin 2) → ℤ) (w : Fin 4 → ℤ) : Prop :=
  ∀ S : Finset (Fin 2 × Fin 2), 6 * ∑ a' ∈ S, w (ix a') ≤ B S

def CutX (B : Finset (Fin 2 × Fin 2) → ℤ) (w : Fin 4 → ℤ) : Prop :=
  0 ≤ B ∅ ∧ 6 * w 0 ≤ B {(0, 0)} ∧ 6 * w 1 ≤ B {(1, 0)} ∧ 6 * w 2 ≤ B {(1, 1)} ∧
  6 * w 3 ≤ B {(0, 1)} ∧ 6 * (w 0 + w 1) ≤ B {(0, 0), (1, 0)} ∧
  6 * (w 1 + w 2) ≤ B {(1, 0), (1, 1)} ∧ 6 * (w 2 + w 3) ≤ B {(1, 1), (0, 1)} ∧
  6 * (w 0 + w 3) ≤ B {(0, 0), (0, 1)} ∧ 6 * (w 0 + w 2) ≤ B {(0, 0), (1, 1)} ∧
  6 * (w 1 + w 3) ≤ B {(1, 0), (0, 1)} ∧ 6 * (w 0 + (w 1 + w 2)) ≤ B {(0, 0), (1, 0), (1, 1)} ∧
  6 * (w 1 + (w 2 + w 3)) ≤ B {(1, 0), (1, 1), (0, 1)} ∧
  6 * (w 0 + (w 2 + w 3)) ≤ B {(0, 0), (1, 1), (0, 1)} ∧
  6 * (w 0 + (w 1 + w 3)) ≤ B {(0, 0), (1, 0), (0, 1)} ∧
  6 * (w 0 + (w 1 + (w 2 + w 3))) ≤ B {(0, 0), (1, 0), (1, 1), (0, 1)}

theorem cut_expand (B : Finset (Fin 2 × Fin 2) → ℤ) (w : Fin 4 → ℤ) : CutAll B w ↔ CutX B w := by
  have e0 : ∑ a' ∈ (∅ : Finset (Fin 2 × Fin 2)), w (ix a') = 0 := sum_empty
  have e1 : ∀ a : Fin 2 × Fin 2, ∑ a' ∈ ({a} : Finset (Fin 2 × Fin 2)), w (ix a') = w (ix a) :=
    fun a => sum_singleton _ _
  have e2 : ∀ a b : Fin 2 × Fin 2, a ≠ b →
      ∑ a' ∈ ({a, b} : Finset (Fin 2 × Fin 2)), w (ix a') = w (ix a) + w (ix b) := by
    intro a b h
    rw [sum_insert (by simpa using h), sum_singleton]
  have e3 : ∀ a b c : Fin 2 × Fin 2, a ≠ b → a ≠ c → b ≠ c →
      ∑ a' ∈ ({a, b, c} : Finset (Fin 2 × Fin 2)), w (ix a') = w (ix a) + (w (ix b) + w (ix c)) := by
    intro a b c h1 h2 h3
    rw [sum_insert (by simp [h1, h2]), e2 b c h3]
  have e4 : ∀ a b c d : Fin 2 × Fin 2, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∑ a' ∈ ({a, b, c, d} : Finset (Fin 2 × Fin 2)), w (ix a') =
        w (ix a) + (w (ix b) + (w (ix c) + w (ix d))) := by
    intro a b c d h1 h2 h3 h4 h5 h6
    rw [sum_insert (by simp [h1, h2, h3]), e3 b c d h4 h5 h6]
  have i00 : ix (0, 0) = 0 := rfl
  have i10 : ix (1, 0) = 1 := rfl
  have i11 : ix (1, 1) = 2 := rfl
  have i01 : ix (0, 1) = 3 := rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h ∅; rw [e0] at this; linarith
    · have := h {(0, 0)}; rw [e1, i00] at this; exact this
    · have := h {(1, 0)}; rw [e1, i10] at this; exact this
    · have := h {(1, 1)}; rw [e1, i11] at this; exact this
    · have := h {(0, 1)}; rw [e1, i01] at this; exact this
    · have := h {(0, 0), (1, 0)}; rw [e2 _ _ (by decide), i00, i10] at this; exact this
    · have := h {(1, 0), (1, 1)}; rw [e2 _ _ (by decide), i10, i11] at this; exact this
    · have := h {(1, 1), (0, 1)}; rw [e2 _ _ (by decide), i11, i01] at this; exact this
    · have := h {(0, 0), (0, 1)}; rw [e2 _ _ (by decide), i00, i01] at this; exact this
    · have := h {(0, 0), (1, 1)}; rw [e2 _ _ (by decide), i00, i11] at this; exact this
    · have := h {(1, 0), (0, 1)}; rw [e2 _ _ (by decide), i10, i01] at this; exact this
    · have := h {(0, 0), (1, 0), (1, 1)}
      rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i10, i11] at this; exact this
    · have := h {(1, 0), (1, 1), (0, 1)}
      rw [e3 _ _ _ (by decide) (by decide) (by decide), i10, i11, i01] at this; exact this
    · have := h {(0, 0), (1, 1), (0, 1)}
      rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i11, i01] at this; exact this
    · have := h {(0, 0), (1, 0), (0, 1)}
      rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i10, i01] at this; exact this
    · have := h {(0, 0), (1, 0), (1, 1), (0, 1)}
      rw [e4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        i00, i10, i11, i01] at this
      exact this
  · rintro ⟨c0, s0, s1, s2, s3, p01, p12, p23, p03, d02, d13, t012, t123, t023, t013, full⟩ S
    rcases S_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · rw [e0]; linarith
    · rw [e1, i00]; exact s0
    · rw [e1, i10]; exact s1
    · rw [e1, i11]; exact s2
    · rw [e1, i01]; exact s3
    · rw [e2 _ _ (by decide), i00, i10]; exact p01
    · rw [e2 _ _ (by decide), i10, i11]; exact p12
    · rw [e2 _ _ (by decide), i11, i01]; exact p23
    · rw [e2 _ _ (by decide), i00, i01]; exact p03
    · rw [e2 _ _ (by decide), i00, i11]; exact d02
    · rw [e2 _ _ (by decide), i10, i01]; exact d13
    · rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i10, i11]; exact t012
    · rw [e3 _ _ _ (by decide) (by decide) (by decide), i10, i11, i01]; exact t123
    · rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i11, i01]; exact t023
    · rw [e3 _ _ _ (by decide) (by decide) (by decide), i00, i10, i01]; exact t013
    · rw [e4 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        i00, i10, i11, i01]
      exact full

theorem obs_false (w : Fin 4 → ℤ) (a : Fin 4) : obs w a false = w a := by simp [obs]
theorem obs_true (w : Fin 4 → ℤ) (a : Fin 4) : obs w a true = w a + w (a + 1) := by simp [obs]

theorem cuts_arith (B : Finset (Fin 2 × Fin 2) → ℤ) (T : ℤ) (z : Fin 4 → ℤ)
    (hz : 6 * (z 0 + z 1 + z 2 + z 3) = T)
    (hd02 : B {(0, 0)} + B {(1, 1)} ≤ B {(0, 0), (1, 1)} ∨
      B {(0, 0), (1, 0), (1, 1)} + B {(0, 0), (1, 1), (0, 1)} ≤ B {(0, 0), (1, 1)} + T)
    (hd13 : B {(1, 0)} + B {(0, 1)} ≤ B {(1, 0), (0, 1)} ∨
      B {(0, 0), (1, 0), (0, 1)} + B {(1, 0), (1, 1), (0, 1)} ≤ B {(1, 0), (0, 1)} + T)
    (hw : ∀ (a : Fin 4) (pair : Bool), ∃ u v : Fin 4 → ℤ,
      (6 * (u 0 + u 1 + u 2 + u 3) = T ∧ CutAll B u) ∧
      (6 * (v 0 + v 1 + v 2 + v 3) = T ∧ CutAll B v) ∧
      obs u a pair ≤ obs z a pair ∧ obs z a pair ≤ obs v a pair) : CutAll B z := by
  have f01 : (0 : Fin 4) + 1 = 1 := rfl
  have f12 : (1 : Fin 4) + 1 = 2 := rfl
  have f23 : (2 : Fin 4) + 1 = 3 := rfl
  have f30 : (3 : Fin 4) + 1 = 0 := rfl
  rw [cut_expand]
  obtain ⟨u0, v0, ⟨su0, cu0⟩, ⟨sv0, cv0⟩, lo0, hi0⟩ := hw 0 false
  obtain ⟨u1, v1, ⟨su1, cu1⟩, ⟨sv1, cv1⟩, lo1, hi1⟩ := hw 1 false
  obtain ⟨u2, v2, ⟨su2, cu2⟩, ⟨sv2, cv2⟩, lo2, hi2⟩ := hw 2 false
  obtain ⟨u3, v3, ⟨su3, cu3⟩, ⟨sv3, cv3⟩, lo3, hi3⟩ := hw 3 false
  obtain ⟨u4, v4, ⟨su4, cu4⟩, ⟨sv4, cv4⟩, lo4, hi4⟩ := hw 0 true
  obtain ⟨u5, v5, ⟨su5, cu5⟩, ⟨sv5, cv5⟩, lo5, hi5⟩ := hw 1 true
  obtain ⟨u6, v6, ⟨su6, cu6⟩, ⟨sv6, cv6⟩, lo6, hi6⟩ := hw 2 true
  obtain ⟨u7, v7, ⟨su7, cu7⟩, ⟨sv7, cv7⟩, lo7, hi7⟩ := hw 3 true
  rw [obs_false, obs_false] at lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3
  rw [obs_true, obs_true] at hi4 hi5 hi6 hi7
  rw [f01] at hi4
  rw [f12] at hi5
  rw [f23] at hi6
  rw [f30] at hi7
  rw [cut_expand] at cu0 cu1 cu2 cu3 cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7
  obtain ⟨a_e, -, -, -, -, -, -, -, -, -, -, -, a123, -, -, a_f⟩ := cu0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, b023, -, -⟩ := cu1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, c013, -⟩ := cu2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, d012, -, -, -, -⟩ := cu3
  obtain ⟨-, vs0, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := cv0
  obtain ⟨-, -, vs1, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := cv1
  obtain ⟨-, -, -, vs2, -, -, -, -, -, -, -, -, -, -, -, -⟩ := cv2
  obtain ⟨-, -, -, -, vs3, -, -, -, -, -, -, -, -, -, -, -⟩ := cv3
  obtain ⟨-, -, -, -, -, vp01, -, -, -, -, -, -, -, -, -, -⟩ := cv4
  obtain ⟨-, -, -, -, -, -, vp12, -, -, -, -, -, -, -, -, -⟩ := cv5
  obtain ⟨-, -, -, -, -, -, -, vp23, -, -, -, -, -, -, -, -⟩ := cv6
  obtain ⟨-, -, -, -, -, -, -, -, vp03, -, -, -, -, -, -, -⟩ := cv7
  have z0 : 6 * z 0 ≤ B {(0, 0)} := by linarith
  have z1 : 6 * z 1 ≤ B {(1, 0)} := by linarith
  have z2 : 6 * z 2 ≤ B {(1, 1)} := by linarith
  have z3 : 6 * z 3 ≤ B {(0, 1)} := by linarith
  have t123 : 6 * (z 1 + (z 2 + z 3)) ≤ B {(1, 0), (1, 1), (0, 1)} := by linarith
  have t023 : 6 * (z 0 + (z 2 + z 3)) ≤ B {(0, 0), (1, 1), (0, 1)} := by linarith
  have t013 : 6 * (z 0 + (z 1 + z 3)) ≤ B {(0, 0), (1, 0), (0, 1)} := by linarith
  have t012 : 6 * (z 0 + (z 1 + z 2)) ≤ B {(0, 0), (1, 0), (1, 1)} := by linarith
  refine ⟨a_e, z0, z1, z2, z3, by linarith, by linarith, by linarith, by linarith, ?_, ?_,
    t012, t123, t023, t013, by linarith⟩
  · rcases hd02 with h | h <;> linarith
  · rcases hd13 with h | h <;> linarith

theorem no_missed' (l k : ℕ) (hl : 2 ≤ l) (hk : 0 < k) (rim : ℕ → ℕ → Fin 3) :
    ¬ missed' l k rim := by
  rintro ⟨z, hsum, hobs, hnot⟩
  apply hnot
  obtain ⟨A, hA⟩ := scal_exists l hl (fun e j => rst rim (2 * (l + 1) + 1) e j)
    (fun e j => rst_pm _ _ _ _)
  have hco := coarse' l hl _ A (hA 1 one_pos)
  have htot : tot (2 * l + 3) (fun e j => rst rim (2 * (l + 1) + 1) e j) =
      arnd rim 0 0 (2 * (l + 1) + 1) := by
    rw [arnd_rst, show 2 * l + 3 = 2 * (l + 1) + 1 by ring]
    rfl
  rw [htot] at hco
  obtain ⟨u0, _, ⟨f0, hf0l, hf00, hf0s, _⟩, _, _, _⟩ := hobs 0 false
  have W0 : Wit l k rim f0 := ⟨hf0l, hf00, hf0s⟩
  have key := fun z' => fine l k hl hk rim A (hA k hk) f0 W0 z'
  have toP : ∀ w, real l k rim w →
      (6 * (w 0 + w 1 + w 2 + w 3) = (k : ℤ) * arnd rim 0 0 (2 * (l + 1) + 1) ∧
        CutAll (fun S => (k : ℤ) * A S) w) := by
    rintro w ⟨f, h1, h2, h3, h4⟩
    have := (key (fun a' => w (ix a'))).1 ⟨f, ⟨h1, h2, h3⟩, fun a' => by
      rw [← (lxy l a').1, ← (lxy l a').2]; exact h4 (ix a')⟩
    rw [sum_ix] at this
    exact this
  have hz4 : 6 * (z 0 + z 1 + z 2 + z 3) = (k : ℤ) * arnd rim 0 0 (2 * (l + 1) + 1) := by
    rw [← sum4]; exact hsum
  have hk' : (0 : ℤ) ≤ k := by positivity
  have cz : CutAll (fun S => (k : ℤ) * A S) z := by
    apply cuts_arith (fun S => (k : ℤ) * A S) ((k : ℤ) * arnd rim 0 0 (2 * (l + 1) + 1)) z hz4
    · rcases hco.1 with h | h
      · left
        have := mul_le_mul_of_nonneg_left h hk'
        rw [mul_add] at this
        exact this
      · right
        have := mul_le_mul_of_nonneg_left h hk'
        rw [mul_add, mul_add] at this
        exact this
    · rcases hco.2 with h | h
      · left
        have := mul_le_mul_of_nonneg_left h hk'
        rw [mul_add] at this
        exact this
      · right
        have := mul_le_mul_of_nonneg_left h hk'
        rw [mul_add, mul_add] at this
        exact this
    · intro a pair
      obtain ⟨u, v, hu, hv, h1, h2⟩ := hobs a pair
      exact ⟨u, v, toP u hu, toP v hv, h1, h2⟩
  obtain ⟨f, hW, har⟩ := (key (fun a' => z (ix a'))).2 ⟨by rw [sum_ix]; exact hz4, cz⟩
  refine ⟨f, hW.1, hW.2.1, hW.2.2, fun a => ?_⟩
  have := har (jx a)
  rw [← (lxy l (jx a)).1, ← (lxy l (jx a)).2] at this
  simp only [ix_jx] at this
  exact this

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

def properN (l : ℕ) (rim : ℕ → ℕ → Fin 3) : Prop :=
  ∀ i < 2 * (l + 1) + 1, rim i 0 ≠ rim (i + 1) 0 ∧
    rim i (2 * (l + 1) + 1) ≠ rim (i + 1) (2 * (l + 1) + 1) ∧
    rim 0 i ≠ rim 0 (i + 1) ∧ rim (2 * (l + 1) + 1) i ≠ rim (2 * (l + 1) + 1) (i + 1)

noncomputable def cnt (l : ℕ) (r : ℕ → ℕ → Fin 3) (e : Fin 4) (a : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun t => rst r (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) = 1)
    (fun _ => Classical.propDecidable _) (range l)).card

theorem mem_filter_g {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem cnt_zero (l : ℕ) (r : ℕ → ℕ → Fin 3) (e : Fin 4) (a : ℕ) :
    cnt l r e a = 0 ↔ ∀ t < l, rst r (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) ≠ 1 := by
  unfold cnt
  rw [Finset.card_eq_zero]
  constructor
  · intro h t ht hE
    have hm : t ∈ (∅ : Finset ℕ) := by
      rw [← h]; exact mem_filter_g.2 ⟨mem_range.2 ht, hE⟩
    simp at hm
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    have := mem_filter_g.1 ht
    exact h t (mem_range.1 this.1) this.2

theorem cnt_full (l : ℕ) (r : ℕ → ℕ → Fin 3) (e : Fin 4) (a : ℕ) :
    cnt l r e a = l ↔ ∀ t < l, rst r (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) = 1 := by
  have key := @Finset.card_filter_eq_iff ℕ (range l)
    (fun t => rst r (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) = 1) (fun _ => Classical.propDecidable _)
  rw [Finset.card_range] at key
  unfold cnt
  rw [key]
  constructor
  · intro h t ht; exact h t (mem_range.2 ht)
  · intro h t ht; exact h t (mem_range.1 ht)

def line (rim : ℕ → ℕ → Fin 3) (D : ℕ) (e : Fin 4) (i : ℕ) : Fin 3 :=
  if e = 0 then rim i 0 else if e = 1 then rim D i else if e = 2 then rim i D else rim 0 i

def sgn (e : Fin 4) : ℤ := if e = 0 ∨ e = 1 then 1 else -1

theorem sgn_pm (e : Fin 4) : sgn e = 1 ∨ sgn e = -1 := by
  unfold sgn; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rst_line (rim : ℕ → ℕ → Fin 3) (D : ℕ) (e : Fin 4) (i : ℕ) :
    rst rim D e i = sgn e * stp (line rim D e i) (line rim D e (i + 1)) := by
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · rw [rst0]; simp [sgn, line, ddx]
  · rw [rst1]; simp [sgn, line, ddy]
  · rw [rst2]; simp [sgn, line, ddx]
  · rw [rst3]; simp [sgn, line, ddy]

theorem proper_line (l : ℕ) (rim : ℕ → ℕ → Fin 3) (h : properN l rim) (e : Fin 4) (i : ℕ)
    (hi : i < 2 * (l + 1) + 1) :
    line rim (2 * (l + 1) + 1) e i ≠ line rim (2 * (l + 1) + 1) e (i + 1) := by
  rcases fin4_cases e with rfl | rfl | rfl | rfl
  · simpa [line] using (h i hi).1
  · simpa [line] using (h i hi).2.2.2
  · simpa [line] using (h i hi).2.1
  · simpa [line] using (h i hi).2.2.1

theorem proper_of_line (l : ℕ) (r : ℕ → ℕ → Fin 3)
    (H : ∀ (e : Fin 4) (i : ℕ), i < 2 * (l + 1) + 1 →
      line r (2 * (l + 1) + 1) e i ≠ line r (2 * (l + 1) + 1) e (i + 1)) : properN l r := by
  intro i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [line] using H 0 i hi
  · simpa [line] using H 2 i hi
  · simpa [line] using H 3 i hi
  · simpa [line] using H 1 i hi

theorem pm_a (σ x : ℤ) (hσ : σ = 1 ∨ σ = -1) (hx : x = 1 ∨ x = -1) (h : σ * x ≠ 1) : x = -σ := by
  rcases hσ with rfl | rfl <;> rcases hx with rfl | rfl <;> simp at h ⊢

theorem pm_b (σ x : ℤ) (hσ : σ = 1 ∨ σ = -1) (hx : x = 1 ∨ x = -1) (h : σ * x = 1) : x = σ := by
  rcases hσ with rfl | rfl <;> rcases hx with rfl | rfl <;> simp at h ⊢

theorem stp_one (u v : Fin 3) (h : stp u v = 1) : v.val = (u.val + 1) % 3 := by
  unfold stp at h
  split_ifs at h with c
  all_goals first | omega | (norm_num at h)

theorem stp_neg (u v : Fin 3) (hne : u ≠ v) (h : stp u v = -1) : v.val = (u.val + 2) % 3 := by
  unfold stp at h
  have hu := u.isLt
  have hv := v.isLt
  have n1 : u.val ≠ v.val := fun e => hne (Fin.ext e)
  split_ifs at h with c
  all_goals first | omega | (norm_num at h)

theorem per3 (G : ℕ → Fin 3) (n : ℕ)
    (h : (∀ t < n, stp (G t) (G (t + 1)) = 1) ∨ (∀ t < n, stp (G t) (G (t + 1)) = -1))
    (hne : ∀ t < n, G t ≠ G (t + 1)) (t : ℕ) (ht : t + 3 ≤ n) : G (t + 3) = G t := by
  have h0 := (G t).isLt
  apply Fin.ext
  rcases h with h | h
  · have a : (G (t + 1)).val = ((G t).val + 1) % 3 := stp_one _ _ (h t (by omega))
    have b : (G (t + 2)).val = ((G (t + 1)).val + 1) % 3 := stp_one _ _ (h (t + 1) (by omega))
    have c : (G (t + 3)).val = ((G (t + 2)).val + 1) % 3 := stp_one _ _ (h (t + 2) (by omega))
    omega
  · have a : (G (t + 1)).val = ((G t).val + 2) % 3 :=
      stp_neg _ _ (hne t (by omega)) (h t (by omega))
    have b : (G (t + 2)).val = ((G (t + 1)).val + 2) % 3 :=
      stp_neg _ _ (hne (t + 1) (by omega)) (h (t + 1) (by omega))
    have c : (G (t + 3)).val = ((G (t + 2)).val + 2) % 3 :=
      stp_neg _ _ (hne (t + 2) (by omega)) (h (t + 2) (by omega))
    omega

theorem per (G : ℕ → Fin 3) (n : ℕ)
    (h : (∀ t < n, stp (G t) (G (t + 1)) = 1) ∨ (∀ t < n, stp (G t) (G (t + 1)) = -1))
    (hne : ∀ t < n, G t ≠ G (t + 1)) : ∀ m t, t + 3 * m ≤ n → G (t + 3 * m) = G t := by
  intro m
  induction m with
  | zero => intro t _; rfl
  | succ m ih =>
    intro t ht
    have e : t + 3 * (m + 1) = (t + 3 * m) + 3 := by ring
    rw [e, per3 G n h hne (t + 3 * m) (by omega)]
    exact ih t (by omega)

theorem run_uniform (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e : Fin 4) (a : ℕ)
    (h : cnt l rim e a = 0 ∨ cnt l rim e a = l) :
    (∀ t < l, stp (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t))
      (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t + 1)) = 1) ∨
    (∀ t < l, stp (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t))
      (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t + 1)) = -1) := by
  rcases h with h | h
  · have H : ∀ t < l, stp (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t))
        (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t + 1)) = - sgn e :=
      fun t ht => pm_a _ _ (sgn_pm e) (stp_pm _ _)
        (by rw [← rst_line]; exact (cnt_zero l rim e a).1 h t ht)
    rcases sgn_pm e with hs | hs
    · right; intro t ht; rw [H t ht, hs]
    · left; intro t ht; rw [H t ht, hs]; norm_num
  · have H : ∀ t < l, stp (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t))
        (line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t + 1)) = sgn e :=
      fun t ht => pm_b _ _ (sgn_pm e) (stp_pm _ _)
        (by rw [← rst_line]; exact (cnt_full l rim e a).1 h t ht)
    rcases sgn_pm e with hs | hs
    · left; intro t ht; rw [H t ht, hs]
    · right; intro t ht; rw [H t ht, hs]

theorem run_per (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e : Fin 4) (a s m : ℕ)
    (hprop : properN l rim) (ha : a < 2) (h : cnt l rim e a = 0 ∨ cnt l rim e a = l)
    (hl : l = s + 3 * m) (x y : ℕ) (hx : x = a * (l + 1) + 1 + l) (hy : y = a * (l + 1) + 1 + s) :
    line rim (2 * (l + 1) + 1) e x = line rim (2 * (l + 1) + 1) e y := by
  have hu := run_uniform l rim e a h
  have hne : ∀ t < l, line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) ≠
      line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t + 1) := by
    intro t ht
    apply proper_line l rim hprop e
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have := per (fun t => line rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t)) l hu hne m s (by omega)
  subst hx hy
  rw [hl] at this ⊢
  exact this

def nu (l s x : ℕ) : ℕ :=
  if x ≤ s + 1 then x else if x ≤ 2 * (s + 1) then x + (l - s) else x + 2 * (l - s)

def kap (l s i : ℕ) : ℕ :=
  if i ≤ s then i else if i = s + 1 then l + 1 else if i ≤ 2 * s + 1 then i + (l - s) else 2 * l + 2

def rU (l s : ℕ) (rim : ℕ → ℕ → Fin 3) : ℕ → ℕ → Fin 3 := fun x y => rim (nu l s x) (nu l s y)

theorem line_rU (l s : ℕ) (rim : ℕ → ℕ → Fin 3) (hs : s ≤ l) (e : Fin 4) (i : ℕ) :
    line (rU l s rim) (2 * (s + 1) + 1) e i = line rim (2 * (l + 1) + 1) e (nu l s i) := by
  have n0 : nu l s 0 = 0 := by unfold nu; simp
  have nD : nu l s (2 * (s + 1) + 1) = 2 * (l + 1) + 1 := by unfold nu; split_ifs <;> omega
  rcases fin4_cases e with rfl | rfl | rfl | rfl <;> simp [line, rU, n0, nD]

theorem build_unmixed (l : ℕ) (hl : 2 ≤ l) (rim : ℕ → ℕ → Fin 3) (hprop : properN l rim)
    (hun : ∀ (e : Fin 4) (a : ℕ), a < 2 → cnt l rim e a = 0 ∨ cnt l rim e a = l)
    (s : ℕ) (hs : s = 2 + (l + 1) % 3) :
    ∃ r : ℕ → ℕ → Fin 3, properN s r ∧ r 0 0 = rim 0 0 ∧
      (∀ (e : Fin 4) (j : ℕ), j ≤ 2 →
        rst r (2 * (s + 1) + 1) e (j * (s + 1)) = rst rim (2 * (l + 1) + 1) e (j * (l + 1))) ∧
      (∀ (e : Fin 4) (a : ℕ), a < 2 →
        (cnt s r e a = 0 ↔ cnt l rim e a = 0) ∧ (cnt s r e a = s ↔ cnt l rim e a = l)) := by
  have hsl : s ≤ l := by omega
  obtain ⟨m, hm⟩ : ∃ m, l = s + 3 * m := ⟨(l - s) / 3, by omega⟩
  have hnk : ∀ i, i < 2 * (s + 1) + 1 → nu l s (i + 1) = kap l s i + 1 := by
    intro i hi; unfold nu kap; split_ifs <;> omega
  have hkD : ∀ i, i < 2 * (s + 1) + 1 → kap l s i < 2 * (l + 1) + 1 := by
    intro i hi; unfold kap; split_ifs <;> omega
  have hL : ∀ (e : Fin 4) (i : ℕ), i < 2 * (s + 1) + 1 →
      line rim (2 * (l + 1) + 1) e (nu l s i) = line rim (2 * (l + 1) + 1) e (kap l s i) := by
    intro e i hi
    by_cases h1 : i = s + 1
    · exact (run_per l rim e 0 s m hprop (by omega) (hun e 0 (by omega)) hm _ _
        (by unfold kap; split_ifs <;> omega) (by unfold nu; split_ifs <;> omega)).symm
    · by_cases h2 : i = 2 * s + 2
      · exact (run_per l rim e 1 s m hprop (by omega) (hun e 1 (by omega)) hm _ _
          (by unfold kap; split_ifs <;> omega) (by unfold nu; split_ifs <;> omega)).symm
      · have : nu l s i = kap l s i := by unfold nu kap; split_ifs <;> omega
        rw [this]
  have hrst : ∀ (e : Fin 4) (i : ℕ), i < 2 * (s + 1) + 1 →
      rst (rU l s rim) (2 * (s + 1) + 1) e i = rst rim (2 * (l + 1) + 1) e (kap l s i) := by
    intro e i hi
    rw [rst_line, rst_line, line_rU l s rim hsl, line_rU l s rim hsl, hnk i hi, hL e i hi]
  have hrun : ∀ (a t : ℕ), a < 2 → t < s → kap l s (a * (s + 1) + 1 + t) = a * (l + 1) + 1 + t := by
    intro a t ha ht
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> unfold kap <;> split_ifs <;> omega
  have hrr : ∀ (e : Fin 4) (a t : ℕ), a < 2 → t < s →
      rst (rU l s rim) (2 * (s + 1) + 1) e (a * (s + 1) + 1 + t) =
        rst rim (2 * (l + 1) + 1) e (a * (l + 1) + 1 + t) := by
    intro e a t ha ht
    rw [hrst e _ (by have : a = 0 ∨ a = 1 := by omega
                     rcases this with rfl | rfl <;> omega), hrun a t ha ht]
  refine ⟨rU l s rim, ?_, ?_, ?_, ?_⟩
  · apply proper_of_line
    intro e i hi
    rw [line_rU l s rim hsl, line_rU l s rim hsl, hnk i hi, hL e i hi]
    exact proper_line l rim hprop e _ (hkD i hi)
  · show rim (nu l s 0) (nu l s 0) = rim 0 0
    have n0 : nu l s 0 = 0 := by unfold nu; simp
    rw [n0]
  · intro e j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rw [hrst e _ (by rcases hj' with rfl | rfl | rfl <;> omega)]
    congr 1
    rcases hj' with rfl | rfl | rfl <;> unfold kap <;> split_ifs <;> omega
  · intro e a ha
    have h0s : 0 < s := by omega
    constructor
    · rw [cnt_zero, cnt_zero]
      constructor
      · intro h
        rcases hun e a ha with h' | h'
        · exact (cnt_zero l rim e a).1 h'
        · exfalso
          have := (cnt_full l rim e a).1 h' 0 (by omega)
          exact h 0 h0s (by rw [hrr e a 0 ha h0s]; exact this)
      · intro h t ht
        rw [hrr e a t ha ht]
        exact h t (by omega)
    · rw [cnt_full, cnt_full]
      constructor
      · intro h
        rcases hun e a ha with h' | h'
        · exfalso
          have := (cnt_zero l rim e a).1 h' 0 (by omega)
          exact this (by rw [← hrr e a 0 ha h0s]; exact h 0 h0s)
        · exact (cnt_full l rim e a).1 h'
      · intro h t ht
        rw [hrr e a t ha ht]
        exact h t (by omega)

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215
open Finset

def colZ (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩

theorem stp_up (n : ℤ) : stp (colZ n) (colZ (n + 1)) = 1 := by
  unfold stp
  rw [if_pos]
  show ((n % 3).toNat + 1) % 3 = ((n + 1) % 3).toNat
  omega

theorem stp_dn (n : ℤ) : stp (colZ n) (colZ (n - 1)) = -1 := by
  unfold stp
  rw [if_neg]
  show ¬ ((n % 3).toNat + 1) % 3 = ((n - 1) % 3).toNat
  omega

theorem stp_colZ (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : stp (colZ n) (colZ (n + σ)) = σ := by
  rcases hσ with rfl | rfl
  · exact stp_up n
  · have := stp_dn n
    rwa [sub_eq_add_neg] at this

theorem stp_colZ_sub (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : stp (colZ n) (colZ (n - σ)) = -σ := by
  rcases hσ with rfl | rfl
  · exact stp_dn n
  · rw [sub_neg_eq_add, neg_neg]; exact stp_up n

theorem colZ_ne_add (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : colZ n ≠ colZ (n + σ) := by
  intro h
  have h' : (n % 3).toNat = ((n + σ) % 3).toNat := congrArg Fin.val h
  rcases hσ with rfl | rfl <;> omega

theorem colZ_ne_sub (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : colZ n ≠ colZ (n - σ) := by
  intro h
  have h' : (n % 3).toNat = ((n - σ) % 3).toNat := congrArg Fin.val h
  rcases hσ with rfl | rfl <;> omega

theorem colZ_congr (n m : ℤ) (h : (n - m) % 3 = 0) : colZ n = colZ m := by
  apply Fin.ext
  show (n % 3).toNat = (m % 3).toNat
  omega

theorem colZ_val (c : Fin 3) : colZ (c.val : ℤ) = c := by
  apply Fin.ext
  show ((c.val : ℤ) % 3).toNat = c.val
  have := c.isLt
  omega

noncomputable def hg (σ : Fin 4 → ℕ → ℤ) (e : Fin 4) (i : ℕ) : ℤ := ∑ j ∈ range i, σ e j

noncomputable def rM (c0 : ℤ) (σ : Fin 4 → ℕ → ℤ) : ℕ → ℕ → Fin 3 := fun x y =>
  if y = 0 then colZ (c0 + hg σ 0 x)
  else if x = 0 then colZ (c0 - hg σ 3 y)
  else if x = 11 then colZ (c0 + hg σ 0 11 + hg σ 1 y)
  else colZ (c0 - hg σ 3 11 - hg σ 2 x)

theorem rM_spec (c0 : ℤ) (σ : Fin 4 → ℕ → ℤ)
    (hσ : ∀ (e : Fin 4) (i : ℕ), i < 11 → σ e i = 1 ∨ σ e i = -1)
    (hcl : (hg σ 0 11 + hg σ 1 11 + hg σ 2 11 + hg σ 3 11) % 3 = 0) :
    (∀ (e : Fin 4) (i : ℕ), i < 11 → rst (rM c0 σ) 11 e i = σ e i) ∧
    (∀ i < 11, rM c0 σ i 0 ≠ rM c0 σ (i + 1) 0 ∧ rM c0 σ i 11 ≠ rM c0 σ (i + 1) 11 ∧
      rM c0 σ 0 i ≠ rM c0 σ 0 (i + 1) ∧ rM c0 σ 11 i ≠ rM c0 σ 11 (i + 1)) ∧
    rM c0 σ 0 0 = colZ c0 := by
  have h00 : ∀ e : Fin 4, hg σ e 0 = 0 := fun e => by simp [hg]
  have hstep : ∀ (e : Fin 4) (i : ℕ), hg σ e (i + 1) = hg σ e i + σ e i :=
    fun e i => by unfold hg; rw [sum_range_succ]
  have lB : ∀ i, rM c0 σ i 0 = colZ (c0 + hg σ 0 i) := fun i => by simp [rM]
  have lL : ∀ i, rM c0 σ 0 i = colZ (c0 - hg σ 3 i) := by
    intro i
    by_cases h : i = 0
    · subst h; simp [rM, h00]
    · simp [rM, h]
  have lR : ∀ i, rM c0 σ 11 i = colZ (c0 + hg σ 0 11 + hg σ 1 i) := by
    intro i
    by_cases h : i = 0
    · subst h; simp [rM, h00]
    · simp [rM, h]
  have lT : ∀ i, i ≤ 11 → rM c0 σ i 11 = colZ (c0 - hg σ 3 11 - hg σ 2 i) := by
    intro i hi
    by_cases h : i = 0
    · subst h; simp [rM, h00]
    · by_cases h' : i = 11
      · subst h'
        rw [lR 11]
        apply colZ_congr
        omega
      · simp [rM, h, h']
  refine ⟨fun e i hi => ?_, fun i hi => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases fin4_cases e with rfl | rfl | rfl | rfl
    · rw [rst0]; unfold ddx
      rw [lB, lB, hstep 0 i, ← add_assoc]
      exact stp_colZ _ _ (hσ 0 i hi)
    · rw [rst1]; unfold ddy
      rw [lR, lR, hstep 1 i, ← add_assoc]
      exact stp_colZ _ _ (hσ 1 i hi)
    · rw [rst2]; unfold ddx
      rw [lT i (by omega), lT (i + 1) (by omega), hstep 2 i, ← sub_sub, stp_colZ_sub _ _ (hσ 2 i hi), neg_neg]
    · rw [rst3]; unfold ddy
      rw [lL, lL, hstep 3 i, ← sub_sub, stp_colZ_sub _ _ (hσ 3 i hi), neg_neg]
  · rw [lB, lB, hstep 0 i, ← add_assoc]; exact colZ_ne_add _ _ (hσ 0 i hi)
  · rw [lT i (by omega), lT (i + 1) (by omega), hstep 2 i, ← sub_sub]; exact colZ_ne_sub _ _ (hσ 2 i hi)
  · rw [lL, lL, hstep 3 i, ← sub_sub]; exact colZ_ne_sub _ _ (hσ 3 i hi)
  · rw [lR, lR, hstep 1 i, ← add_assoc]; exact colZ_ne_add _ _ (hσ 1 i hi)
  · rw [lB, h00, add_zero]

noncomputable def wb (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e : Fin 4) (a t : ℕ) : ℤ :=
  if cnt l rim e a = 0 then -1 else if cnt l rim e a = l then 1 else if t = 0 then 1 else -1

noncomputable def sb (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e : Fin 4) (i : ℕ) : ℤ :=
  if i = 0 then rst rim (2 * (l + 1) + 1) e 0
  else if i = 5 then rst rim (2 * (l + 1) + 1) e (l + 1)
  else if i = 10 then rst rim (2 * (l + 1) + 1) e (2 * (l + 1))
  else if i < 5 then wb l rim e 0 (i - 1) else wb l rim e 1 (i - 6)

def dl (e0 : Fin 4) (a0 c : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  (if e = e0 ∧ i = a0 * 5 + 2 ∧ 2 ≤ c then 2 else 0) +
    (if e = e0 ∧ i = a0 * 5 + 3 ∧ 3 ≤ c then 2 else 0)

noncomputable def sm (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e0 : Fin 4) (a0 c : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  sb l rim e i + dl e0 a0 c e i

theorem sb_run (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e : Fin 4) (a t : ℕ) (ha : a < 2) (ht : t < 4) :
    sb l rim e (a * 5 + 1 + t) = wb l rim e a t := by
  have : a = 0 ∨ a = 1 := by omega
  unfold sb
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rcases this with rfl | rfl
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]; congr 1; omega

theorem dl_run (e0 : Fin 4) (a0 c : ℕ) (e : Fin 4) (a t : ℕ) (ha : a < 2) (ha0 : a0 < 2) (ht : t < 4) :
    dl e0 a0 c e (a * 5 + 1 + t) =
      if e = e0 ∧ a = a0 ∧ ((t = 1 ∧ 2 ≤ c) ∨ (t = 2 ∧ 3 ≤ c)) then 2 else 0 := by
  unfold dl
  by_cases he : e = e0 <;> by_cases haa : a = a0 <;>
    simp only [he, haa, true_and, false_and, ↓reduceIte, add_zero] <;>
    (try split_ifs) <;> omega

theorem dl_junc (e0 : Fin 4) (a0 c : ℕ) (e : Fin 4) (i : ℕ) (ha0 : a0 < 2)
    (hi : i = 0 ∨ i = 5 ∨ i = 10) : dl e0 a0 c e i = 0 := by
  unfold dl
  rw [if_neg (by rintro ⟨_, h, _⟩; omega), if_neg (by rintro ⟨_, h, _⟩; omega)]
  rfl

theorem sm_run (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e0 : Fin 4) (a0 c : ℕ) (e : Fin 4) (a t : ℕ)
    (ha : a < 2) (ha0 : a0 < 2) (ht : t < 4) :
    sm l rim e0 a0 c e (a * 5 + 1 + t) = wb l rim e a t +
      (if e = e0 ∧ a = a0 ∧ ((t = 1 ∧ 2 ≤ c) ∨ (t = 2 ∧ 3 ≤ c)) then 2 else 0) := by
  unfold sm
  rw [sb_run l rim e a t ha ht, dl_run e0 a0 c e a t ha ha0 ht]

theorem hg_sm (l : ℕ) (rim : ℕ → ℕ → Fin 3) (e0 : Fin 4) (a0 c : ℕ) (ha0 : a0 < 2) (e : Fin 4) :
    hg (sm l rim e0 a0 c) e 11 = hg (sb l rim) e 11 +
      (if e = e0 then ((if 2 ≤ c then 2 else 0) + (if 3 ≤ c then 2 else 0) : ℤ) else 0) := by
  unfold hg sm
  rw [sum_add_distrib]
  congr 1
  unfold dl
  rw [sum_add_distrib]
  by_cases he : e = e0
  · have s1 : ∀ (i0 : ℕ) (P : Prop) [Decidable P], i0 < 11 →
        ∑ x ∈ range 11, (if e = e0 ∧ x = i0 ∧ P then (2 : ℤ) else 0) = if P then 2 else 0 := by
      intro i0 P _ hi0
      by_cases hP : P
      · simp only [he, hP, true_and, and_true, ↓reduceIte]
        rw [Finset.sum_ite_eq' (range 11) i0 (fun _ => (2 : ℤ))]
        simp [hi0]
      · simp [hP]
    rw [s1 _ _ (by omega), s1 _ _ (by omega), if_pos he]
  · simp [he]

theorem build_mixed (l : ℕ) (hl : 2 ≤ l) (rim : ℕ → ℕ → Fin 3) (e0 : Fin 4) (a0 : ℕ) (ha0 : a0 < 2)
    (hmix : cnt l rim e0 a0 ≠ 0 ∧ cnt l rim e0 a0 ≠ l) :
    ∃ r : ℕ → ℕ → Fin 3, properN 4 r ∧ r 0 0 = rim 0 0 ∧
      (∀ (e : Fin 4) (j : ℕ), j ≤ 2 →
        rst r (2 * (4 + 1) + 1) e (j * (4 + 1)) = rst rim (2 * (l + 1) + 1) e (j * (l + 1))) ∧
      (∀ (e : Fin 4) (a : ℕ), a < 2 →
        (cnt 4 r e a = 0 ↔ cnt l rim e a = 0) ∧ (cnt 4 r e a = 4 ↔ cnt l rim e a = l)) := by

  obtain ⟨c, hc1, hc3, hcl⟩ : ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧
      (hg (sm l rim e0 a0 c) 0 11 + hg (sm l rim e0 a0 c) 1 11 + hg (sm l rim e0 a0 c) 2 11 +
        hg (sm l rim e0 a0 c) 3 11) % 3 = 0 := by
    have key : ∀ c : ℕ, hg (sm l rim e0 a0 c) 0 11 + hg (sm l rim e0 a0 c) 1 11 +
        hg (sm l rim e0 a0 c) 2 11 + hg (sm l rim e0 a0 c) 3 11 =
        (hg (sb l rim) 0 11 + hg (sb l rim) 1 11 + hg (sb l rim) 2 11 + hg (sb l rim) 3 11) +
          ((if 2 ≤ c then 2 else 0) + (if 3 ≤ c then 2 else 0) : ℤ) := by
      intro c
      rw [hg_sm l rim e0 a0 c ha0 0, hg_sm l rim e0 a0 c ha0 1, hg_sm l rim e0 a0 c ha0 2,
        hg_sm l rim e0 a0 c ha0 3]
      rcases fin4_cases e0 with rfl | rfl | rfl | rfl <;> simp <;> ring
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    norm_num at k1 k2 k3
    have : (hg (sb l rim) 0 11 + hg (sb l rim) 1 11 + hg (sb l rim) 2 11 + hg (sb l rim) 3 11) % 3 = 0 ∨
        (hg (sb l rim) 0 11 + hg (sb l rim) 1 11 + hg (sb l rim) 2 11 + hg (sb l rim) 3 11 + 2) % 3 = 0 ∨
        (hg (sb l rim) 0 11 + hg (sb l rim) 1 11 + hg (sb l rim) 2 11 + hg (sb l rim) 3 11 + 4) % 3 = 0 := by
      omega
    rcases this with h | h | h
    · exact ⟨1, le_rfl, by norm_num, by rw [k1]; exact h⟩
    · exact ⟨2, by norm_num, by norm_num, by rw [k2]; exact h⟩
    · exact ⟨3, by norm_num, le_rfl, by rw [k3]; omega⟩

  have run0 : ∀ (e : Fin 4) (a t : ℕ), a < 2 → t < 4 → cnt l rim e a = 0 →
      sm l rim e0 a0 c e (a * 5 + 1 + t) = -1 := by
    intro e a t ha ht h
    rw [sm_run l rim e0 a0 c e a t ha ha0 ht, if_neg (by rintro ⟨rfl, rfl, _⟩; exact hmix.1 h)]
    unfold wb; rw [if_pos h]; rfl
  have runl : ∀ (e : Fin 4) (a t : ℕ), a < 2 → t < 4 → cnt l rim e a = l →
      sm l rim e0 a0 c e (a * 5 + 1 + t) = 1 := by
    intro e a t ha ht h
    rw [sm_run l rim e0 a0 c e a t ha ha0 ht, if_neg (by rintro ⟨rfl, rfl, _⟩; exact hmix.2 h)]
    unfold wb; rw [if_neg (by omega), if_pos h]; rfl
  have runm : ∀ (e : Fin 4) (a t : ℕ), a < 2 → t < 4 → cnt l rim e a ≠ 0 → cnt l rim e a ≠ l →
      (sm l rim e0 a0 c e (a * 5 + 1 + t) = 1 ∨ sm l rim e0 a0 c e (a * 5 + 1 + t) = -1) ∧
      (t = 0 → sm l rim e0 a0 c e (a * 5 + 1 + t) = 1) ∧
      (t = 3 → sm l rim e0 a0 c e (a * 5 + 1 + t) = -1) := by
    intro e a t ha ht h1 h2
    rw [sm_run l rim e0 a0 c e a t ha ha0 ht]
    unfold wb
    rw [if_neg h1, if_neg h2]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with x y <;> first | omega | (left; rfl) | (right; rfl) | (left; norm_num) | (right; norm_num)
    · intro h; subst h
      rw [if_pos rfl, if_neg (by rintro ⟨_, _, h | h⟩ <;> omega)]; rfl
    · intro h; subst h
      rw [if_neg (by omega), if_neg (by rintro ⟨_, _, h | h⟩ <;> omega)]; rfl
  have hpm : ∀ (e : Fin 4) (i : ℕ), i < 11 →
      sm l rim e0 a0 c e i = 1 ∨ sm l rim e0 a0 c e i = -1 := by
    intro e i hi
    have hcase : i = 0 ∨ i = 5 ∨ i = 10 ∨ (1 ≤ i ∧ i ≤ 4) ∨ (6 ≤ i ∧ i ≤ 9) := by omega
    have hrun : ∀ a t : ℕ, a < 2 → t < 4 →
        sm l rim e0 a0 c e (a * 5 + 1 + t) = 1 ∨ sm l rim e0 a0 c e (a * 5 + 1 + t) = -1 := by
      intro a t ha ht
      by_cases h1 : cnt l rim e a = 0
      · exact Or.inr (run0 e a t ha ht h1)
      · by_cases h2 : cnt l rim e a = l
        · exact Or.inl (runl e a t ha ht h2)
        · exact (runm e a t ha ht h1 h2).1
    rcases hcase with h | h | h | h | h
    · unfold sm; rw [dl_junc e0 a0 c e i ha0 (by omega), add_zero]
      unfold sb; rw [if_pos h]; exact rst_pm _ _ _ _
    · unfold sm; rw [dl_junc e0 a0 c e i ha0 (by omega), add_zero]
      unfold sb; rw [if_neg (by omega), if_pos h]; exact rst_pm _ _ _ _
    · unfold sm; rw [dl_junc e0 a0 c e i ha0 (by omega), add_zero]
      unfold sb; rw [if_neg (by omega), if_neg (by omega), if_pos h]; exact rst_pm _ _ _ _
    · have := hrun 0 (i - 1) (by omega) (by omega)
      rwa [show 0 * 5 + 1 + (i - 1) = i by omega] at this
    · have := hrun 1 (i - 6) (by omega) (by omega)
      rwa [show 1 * 5 + 1 + (i - 6) = i by omega] at this
  obtain ⟨hr, hp, h0⟩ := rM_spec ((rim 0 0).val : ℤ) (sm l rim e0 a0 c) hpm hcl
  refine ⟨rM ((rim 0 0).val : ℤ) (sm l rim e0 a0 c), hp, by rw [h0]; exact colZ_val _, ?_, ?_⟩
  · intro e j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have e11 : ∀ i, rst (rM ((rim 0 0).val : ℤ) (sm l rim e0 a0 c)) (2 * (4 + 1) + 1) e i =
        rst (rM ((rim 0 0).val : ℤ) (sm l rim e0 a0 c)) 11 e i := fun i => rfl
    rw [e11, hr e _ (by rcases hj' with rfl | rfl | rfl <;> omega)]
    unfold sm
    rw [dl_junc e0 a0 c e _ ha0 (by rcases hj' with rfl | rfl | rfl <;> omega), add_zero]
    unfold sb
    rcases hj' with rfl | rfl | rfl
    · rw [if_pos (by norm_num)]; simp
    · rw [if_neg (by norm_num), if_pos (by norm_num)]; simp
    · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
  · intro e a ha
    have conv : ∀ t, t < 4 → rst (rM ((rim 0 0).val : ℤ) (sm l rim e0 a0 c)) (2 * (4 + 1) + 1) e
        (a * (4 + 1) + 1 + t) = sm l rim e0 a0 c e (a * 5 + 1 + t) := by
      intro t ht
      have : a = 0 ∨ a = 1 := by omega
      exact hr e (a * 5 + 1 + t) (by rcases this with rfl | rfl <;> omega)
    constructor
    · rw [cnt_zero]
      constructor
      · intro h
        by_contra h1
        by_cases h2 : cnt l rim e a = l
        · have := h 0 (by norm_num)
          rw [conv 0 (by norm_num), runl e a 0 ha (by norm_num) h2] at this
          exact this rfl
        · have := h 0 (by norm_num)
          rw [conv 0 (by norm_num), (runm e a 0 ha (by norm_num) h1 h2).2.1 rfl] at this
          exact this rfl
      · intro h t ht
        rw [conv t ht, run0 e a t ha ht h]
        norm_num
    · rw [cnt_full]
      constructor
      · intro h
        by_contra h2
        by_cases h1 : cnt l rim e a = 0
        · have := h 3 (by norm_num)
          rw [conv 3 (by norm_num), run0 e a 3 ha (by norm_num) h1] at this
          norm_num at this
        · have := h 3 (by norm_num)
          rw [conv 3 (by norm_num), (runm e a 3 ha (by norm_num) h1 h2).2.2 rfl] at this
          norm_num at this
      · intro h t ht
        rw [conv t ht, runl e a t ha ht h]

end PEqualNP.Outside.L_lib_2215

namespace PEqualNP.Outside.L_lib_2215

theorem cnt_le (l : ℕ) (r : ℕ → ℕ → Fin 3) (e : Fin 4) (a : ℕ) : cnt l r e a ≤ l := by
  unfold cnt
  exact (@Finset.card_filter_le ℕ (Finset.range l) _ (fun _ => Classical.propDecidable _)).trans_eq
    (Finset.card_range l)

end PEqualNP.Outside.L_lib_2215

theorem PEqualNP.Outside.L_lib_2215 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let F := Fin 4
  let C := Nat → Nat → Fin 3
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let rimSteps := fun (f : C) (d : Nat) (e : Fin 4) (i : Nat) =>
    if e = 0 then dx f i 0 else if e = 1 then dy f d i
    else if e = 2 then -(dx f i d) else -(dy f 0 i)
  let D := fun l : Nat => 2*(l+1)+1
  let proper := fun (l : Nat) (rim : C) => ∀ i < D l,
    rim i 0 ≠ rim (i+1) 0 ∧ rim i (D l) ≠ rim (i+1) (D l) ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim (D l) i ≠ rim (D l) (i+1)
  let realises := fun (l k : Nat) (rim : C) (z : F → Int) =>
    let p := l+1
    let loc := fun a : F => ((if a = 1 ∨ a = 2 then p+1 else 1), (if a = 2 ∨ a = 3 then p+1 else 1))
    let d := k*D l
    let mesh := fun (x y : Nat) => x % (k*p) ≤ k ∨ y % (k*p) ≤ k
    ∃ f : C, (∀ x ≤ d, ∀ y ≤ d, mesh x y →
      (x < d → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < d → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
      f 0 0 = rim 0 0 ∧ (∀ e i, i < d → rimSteps f d e i = rimSteps rim (D l) e (i/k)) ∧
      ∀ a : F, around f (k*(loc a).1) (k*(loc a).2) (k*l) = 6*z a
  let obs := fun (z : F → Int) (a : F) (pair : Bool) =>
    if pair then z a + z (a+1) else z a
  let missed := fun (l k : Nat) (rim : C) => ∃ z : F → Int,
    (6*∑ a, z a) = (k : Int)*around rim 0 0 (D l) ∧
    (∀ a pair, ∃ u v, realises l k rim u ∧ realises l k rim v ∧
      obs u a pair ≤ obs z a pair ∧ obs z a pair ≤ obs v a pair) ∧ ¬realises l k rim z
  let count := fun (l : Nat) (r : C) (e : F) (a : Nat) =>
    ((Finset.range l).filter (fun t => rimSteps r (D l) e (a*(l+1)+1+t) = 1)).card
  ∀ l : Nat, 2 ≤ l → ∀ rim : C, proper l rim →
    let mixed := ∃ e a, a < 2 ∧ 0 < count l rim e a ∧ count l rim e a < l
    let short := if mixed then 4 else 2 + (l+1) % 3
    ∃ r : C, proper short r ∧ r 0 0 = rim 0 0 ∧
      (∀ e (j : Nat), j ≤ 2 → rimSteps r (D short) e (j*(short+1)) = rimSteps rim (D l) e (j*(l+1))) ∧
      (∀ e (a : Nat), a < 2 →
        (count short r e a = 0 ↔ count l rim e a = 0) ∧
        (count short r e a = short ↔ count l rim e a = l)) ∧
      ((∃ k : Nat, 0 < k ∧ missed l k rim) ↔ missed short 3 r)) := by
  intro F C step dx dy around rimSteps D proper realises obs missed count l hl rim hprop mixed short
  have nm1 : ¬ ∃ k : ℕ, 0 < k ∧ missed l k rim :=
    fun ⟨k, hk, hm⟩ => PEqualNP.Outside.L_lib_2215.no_missed' l k hl hk rim hm
  by_cases hm : mixed
  · have hs : short = 4 := if_pos hm
    obtain ⟨e0, a0, ha0, h1, h2⟩ := hm
    have h1' : 0 < PEqualNP.Outside.L_lib_2215.cnt l rim e0 a0 := h1
    have h2' : PEqualNP.Outside.L_lib_2215.cnt l rim e0 a0 < l := h2
    obtain ⟨r, p1, p2, p3, p4⟩ := PEqualNP.Outside.L_lib_2215.build_mixed l hl rim e0 a0 ha0
      ⟨by omega, by omega⟩
    have nm2 : ¬ missed short 3 r :=
      fun h => PEqualNP.Outside.L_lib_2215.no_missed' short 3 (by rw [hs]; norm_num) (by norm_num) r h
    refine ⟨r, ?_, p2, ?_, ?_, ⟨fun h => absurd h nm1, fun h => absurd h nm2⟩⟩
    · rw [hs]; exact p1
    · rw [hs]; exact p3
    · rw [hs]; exact p4
  · have hs : short = 2 + (l + 1) % 3 := if_neg hm
    have hun : ∀ (e : Fin 4) (a : ℕ), a < 2 →
        PEqualNP.Outside.L_lib_2215.cnt l rim e a = 0 ∨ PEqualNP.Outside.L_lib_2215.cnt l rim e a = l := by
      intro e a ha
      by_contra hc
      push Not at hc
      have := PEqualNP.Outside.L_lib_2215.cnt_le l rim e a
      exact hm ⟨e, a, ha, Nat.pos_of_ne_zero hc.1, lt_of_le_of_ne this hc.2⟩
    obtain ⟨r, p1, p2, p3, p4⟩ :=
      PEqualNP.Outside.L_lib_2215.build_unmixed l hl rim hprop hun short hs
    have nm2 : ¬ missed short 3 r :=
      fun h => PEqualNP.Outside.L_lib_2215.no_missed' short 3 (by rw [hs]; omega) (by norm_num) r h
    exact ⟨r, p1, p2, p3, p4, ⟨fun h => absurd h nm1, fun h => absurd h nm2⟩⟩

