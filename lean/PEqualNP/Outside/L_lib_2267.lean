import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2267.B30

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

lemma sum_cellCirc_green (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hx hy : ℕ → ℕ → ℤ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range M) ×ˢ (Finset.range N)) :
    (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      ((∑ i ∈ Finset.range M,
        ((if (i, 0) ∈ U then hx i 0 else 0) - (if (i, N - 1) ∈ U then hx i N else 0))) +
       ∑ j ∈ Finset.range N,
        ((if (M - 1, j) ∈ U then hy M j else 0) - (if (0, j) ∈ U then hy 0 j else 0))) +
      (∑ v ∈ (Finset.range M) ×ˢ (Finset.range N),
        ((if v.1 + 1 < M then
            (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then hy (v.1 + 1) v.2
             else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -hy (v.1 + 1) v.2
             else 0)
          else 0) +
         (if v.2 + 1 < N then
            (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -hx v.1 (v.2 + 1)
             else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then hx v.1 (v.2 + 1)
             else 0)
          else 0))) := by
  classical
  let cells := (Finset.range M) ×ˢ (Finset.range N)
  have hsumU : (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      ∑ v ∈ cells, if v ∈ U then cellCirc hx hy v.1 v.2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv => ⟨hU hv, hv⟩, fun h => h.2⟩
  rw [hsumU]
  have hprod : ∀ g : ℕ → ℕ → ℤ, (∑ v ∈ cells, g v.1 v.2) =
      ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range N, g x y :=
    fun g => Finset.sum_product (Finset.range M) (Finset.range N) (fun v : ℕ × ℕ => g v.1 v.2)
  have hX : ∀ x ∈ Finset.range M,
      (∑ y ∈ Finset.range N, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      (if (x, 0) ∈ U then hx x 0 else 0) - (if (x, N - 1) ∈ U then hx x N else 0) +
      (∑ y ∈ Finset.range N, if y + 1 < N then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0) := by
    intro x hx_mem; clear hx_mem
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    clear hU hsumU hN cells hprod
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
  have hY : ∀ y ∈ Finset.range N,
      (∑ x ∈ Finset.range M, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      (if (M - 1, y) ∈ U then hy M y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
      (∑ x ∈ Finset.range M, if x + 1 < M then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0) := by
    intro y hy_mem; clear hy_mem
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    clear hU hsumU hM cells hprod hX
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
  rw [Finset.sum_comm (s := Finset.range M) (t := Finset.range N)
      (f := fun x y => if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0)]
  have hsumX : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range N, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      ∑ x ∈ Finset.range M, ((if (x, 0) ∈ U then hx x 0 else 0) - (if (x, N - 1) ∈ U then hx x N else 0) +
        ∑ y ∈ Finset.range N, if y + 1 < N then
          (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
           else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
           else 0) else 0) :=
    Finset.sum_congr rfl hX
  have hsumY : (∑ y ∈ Finset.range N, ∑ x ∈ Finset.range M, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      ∑ y ∈ Finset.range N, ((if (M - 1, y) ∈ U then hy M y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
        ∑ x ∈ Finset.range M, if x + 1 < M then
          (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
           else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
           else 0) else 0) :=
    Finset.sum_congr rfl hY
  rw [hsumX, hsumY]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range N) (t := Finset.range M)
      (f := fun y x => if x + 1 < M then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  rw [← hprod (fun x y => if y + 1 < N then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0),
      ← hprod (fun x y => if x + 1 < M then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  ring
lemma sum_range_extend {M D : ℕ} (h : M ≤ D) (g : ℕ → ℤ) (hg : ∀ i, M ≤ i → g i = 0) :
    ∑ i ∈ Finset.range D, g i = ∑ i ∈ Finset.range M, g i := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro i _ hi
  exact hg i (by simpa using hi)

lemma sum_cellCirc_green' (M N D : ℕ) (hM : 0 < M) (hN : 0 < N) (hMD : M ≤ D) (hND : N ≤ D) (hx hy : ℕ → ℕ → ℤ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range M) ×ˢ (Finset.range N)) :
    (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then hx i 0 else 0) + (if (M - 1, i) ∈ U then hy M i else 0) -
         (if (i, N - 1) ∈ U then hx i N else 0) - (if (0, i) ∈ U then hy 0 i else 0))) +
      (∑ v ∈ (Finset.range M) ×ˢ (Finset.range N),
        ((if v.1 + 1 < M then
            (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then hy (v.1 + 1) v.2
             else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -hy (v.1 + 1) v.2
             else 0)
          else 0) +
         (if v.2 + 1 < N then
            (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -hx v.1 (v.2 + 1)
             else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then hx v.1 (v.2 + 1)
             else 0)
          else 0))) := by
  rw [sum_cellCirc_green M N hM hN hx hy U hU]
  congr 1
  have out1 : ∀ i j, M ≤ i → (i, j) ∉ U := fun i j hi h => by
    have := Finset.mem_range.1 (Finset.mem_product.1 (hU h)).1; dsimp at this; omega
  have out2 : ∀ i j, N ≤ j → (i, j) ∉ U := fun i j hi h => by
    have := Finset.mem_range.1 (Finset.mem_product.1 (hU h)).2; dsimp at this; omega
  have e1 := sum_range_extend hMD (fun i => (if (i, 0) ∈ U then hx i 0 else 0) - (if (i, N - 1) ∈ U then hx i N else 0))
    (fun i hi => by simp [out1 i _ hi])
  have e2 := sum_range_extend hND (fun i => (if (M - 1, i) ∈ U then hy M i else 0) - (if (0, i) ∈ U then hy 0 i else 0))
    (fun i hi => by simp [out2 _ i hi])
  rw [← e1, ← e2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

def inM (p1 p2 p3 p4 q1 q2 q3 q4 x y : ℕ) : Prop :=
  (x ≤ p1 ∨ (p2 ≤ x ∧ x ≤ p3) ∨ p4 ≤ x) ∨ (y ≤ q1 ∨ (q2 ≤ y ∧ y ≤ q3) ∨ q4 ≤ y)

set_option maxHeartbeats 3200000 in
theorem core (p1 p2 p3 p4 M q1 q2 q3 q4 N : ℕ)
    (hp1 : 0 < p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 < p3) (hp4 : p3 + 2 ≤ p4) (hpM : p4 < M)
    (hq1 : 0 < q1) (hq2 : q1 + 2 ≤ q2) (hq3 : q2 < q3) (hq4 : q3 + 2 ≤ q4) (hqN : q4 < N)
    (loc : Fin 2 × Fin 2 → ℕ × ℕ) (lx ly : Fin 2 × Fin 2 → ℕ)
    (hgeo : ∀ a : Fin 2 × Fin 2,
      ((a.1 = 0 ∧ (loc a).1 = p1 ∧ lx a = p2 - p1) ∨ (a.1 = 1 ∧ (loc a).1 = p3 ∧ lx a = p4 - p3)) ∧
      ((a.2 = 0 ∧ (loc a).2 = q1 ∧ ly a = q2 - q1) ∨ (a.2 = 1 ∧ (loc a).2 = q3 ∧ ly a = q4 - q3))) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let D := M + N
    let C := ℕ → ℕ → Fin 3
    let F := Fin 2 × Fin 2
    let mesh := fun (x y : ℕ) => inM p1 p2 p3 p4 q1 q2 q3 q4 x y
    let legal := fun (f : C) => ∀ x ≤ M, ∀ y ≤ N, mesh x y →
      (x < M → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < N → mesh x (y + 1) → f x y ≠ f x (y + 1))
    let step := fun (u v : Fin 3) => if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1
    let dx := fun (f : C) x y => step (f x y) (f (x + 1) y)
    let dy := fun (f : C) x y => step (f x y) (f x (y + 1))
    let around := fun (f : C) (x y a b : ℕ) =>
      (∑ i ∈ Finset.range a, (dx f (x + i) y - dx f (x + i) (y + b))) +
      ∑ j ∈ Finset.range b, (dy f (x + a) (y + j) - dy f x (y + j))
    let cells := (Finset.range M) ×ˢ (Finset.range N)
    let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
      ∀ x < lx a, ∀ y < ly a, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
    let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
    let crossed := fun (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) =>
      if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1
    let boundary := fun U : Finset (ℕ × ℕ) => ∑ v ∈ cells,
      ((if v.1 + 1 < M then crossed U v (v.1 + 1, v.2) else 0) +
       (if v.2 + 1 < N then crossed U v (v.1, v.2 + 1) else 0))
    ∀ rim : C, (∀ i < M, rim i 0 ≠ rim (i + 1) 0 ∧ rim i N ≠ rim (i + 1) N) →
      (∀ i < N, rim 0 i ≠ rim 0 (i + 1) ∧ rim M i ≠ rim M (i + 1)) →
    let rimT := fun U : Finset (ℕ × ℕ) => ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (M - 1, i) ∈ U then dy rim M i else 0) -
       (if (i, N - 1) ∈ U then dx rim i N else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    let charge := fun U : Finset (ℕ × ℕ) => boundary U + rimT U
    let realizes := fun z : F → ℤ => ∃ f : C, legal f ∧
      (∀ i ≤ M, f i 0 = rim i 0 ∧ f i N = rim i N) ∧ (∀ i ≤ N, f 0 i = rim 0 i ∧ f M i = rim M i) ∧
      ∀ a : F, around f (loc a).1 (loc a).2 (lx a) (ly a) = 6 * z a
    ∀ z, realizes z ↔ (6 * ∑ a, z a) = around rim 0 0 M N ∧
        ∀ U, region U → 6 * (∑ a ∈ holes U, z a) ≤ charge U := by
  classical
  intro D C F mesh legal step dx dy around cells region holes crossed boundary rim hrimx hrimy rimT charge realizes
  have hstep_eq : step = step3 := by
    funext u v; dsimp only [step, step3]; by_cases h : (u.val + 1) % 3 = v.val <;> simp [h]
  have hholes_iff : ∀ (U : Finset (ℕ × ℕ)) (a : F), a ∈ holes U ↔ loc a ∈ U := fun U a => by
    dsimp only [holes]
    rw [@Finset.mem_filter _ (fun a => loc a ∈ U) (fun a => Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  have hM_pos : 0 < M := by omega
  have hN_pos : 0 < N := by omega
  have hMD : M ≤ D := by dsimp only [D]; omega
  have hND : N ≤ D := by dsimp only [D]; omega
  have hFc : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  let holeBox : F → Finset (ℕ × ℕ) := fun a =>
    ((Finset.range (lx a)) ×ˢ (Finset.range (ly a))).image (fun q => ((loc a).1 + q.1, (loc a).2 + q.2))
  have hbox_mem_iff : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a ↔
      ((a.1 = 0 ∧ p1 ≤ v.1 ∧ v.1 < p2) ∨ (a.1 = 1 ∧ p3 ≤ v.1 ∧ v.1 < p4)) ∧
      ((a.2 = 0 ∧ q1 ≤ v.2 ∧ v.2 < q2) ∨ (a.2 = 1 ∧ q3 ≤ v.2 ∧ v.2 < q4)) := by
    intro a ⟨vx, vy⟩
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    obtain ⟨gx, gy⟩ := hgeo a
    constructor
    · rintro ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, e1, e2⟩
      dsimp only at hqx hqy e1 e2
      constructor
      · rcases gx with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩
        · left; exact ⟨g0, by omega, by omega⟩
        · right; exact ⟨g0, by omega, by omega⟩
      · rcases gy with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩
        · left; exact ⟨g0, by omega, by omega⟩
        · right; exact ⟨g0, by omega, by omega⟩
    · rintro ⟨hx, hy⟩
      refine ⟨(vx - (loc a).1, vy - (loc a).2), ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;>
        rcases gx with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;> rcases gy with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩ <;>
        simp only [g0, k0, true_and, zero_ne_one, one_ne_zero, false_and, or_false, false_or] at hx hy <;> omega
  have hbox_rng : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a →
      0 < v.1 ∧ v.1 + 1 < M ∧ 0 < v.2 ∧ v.2 + 1 < N := by
    intro a v hv
    obtain ⟨h1, h2⟩ := (hbox_mem_iff a v).1 hv
    omega
  have hbox_sub : ∀ a : F, holeBox a ⊆ cells := by
    intro a v hv
    have := hbox_rng a v hv
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hbox_disj : ∀ a1 a2 : F, a1 ≠ a2 → Disjoint (holeBox a1) (holeBox a2) := by
    intro a1 a2 hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [hbox_mem_iff] at h1 h2
    apply hne
    obtain ⟨x1, y1⟩ := h1; obtain ⟨x2, y2⟩ := h2
    apply Prod.ext
    · rcases x1 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ <;> rcases x2 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ <;>
        first | exact e1.trans e2.symm | (exfalso; omega)
    · rcases y1 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ <;> rcases y2 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ <;>
        first | exact e1.trans e2.symm | (exfalso; omega)
  have hlxy : ∀ a : F, 2 ≤ lx a ∧ 2 ≤ ly a := by
    intro a; obtain ⟨gx, gy⟩ := hgeo a; omega
  have hloc_mem : ∀ a : F, loc a ∈ holeBox a := fun a =>
    Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (by have := hlxy a; omega), Finset.mem_range.2 (by have := hlxy a; omega)⟩,
      by simp⟩
  let isHoleCell : ℕ × ℕ → Prop := fun v =>
    ((p1 ≤ v.1 ∧ v.1 < p2) ∨ (p3 ≤ v.1 ∧ v.1 < p4)) ∧ ((q1 ≤ v.2 ∧ v.2 < q2) ∨ (q3 ≤ v.2 ∧ v.2 < q4))
  have hcell_hole_iff : ∀ v ∈ cells, isHoleCell v ↔ ∃ a : F, v ∈ holeBox a := by
    intro v _
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨(0, 0), (hbox_mem_iff _ v).2 ⟨Or.inl ⟨rfl, h1⟩, Or.inl ⟨rfl, h2⟩⟩⟩
      · exact ⟨(0, 1), (hbox_mem_iff _ v).2 ⟨Or.inl ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩⟩
      · exact ⟨(1, 0), (hbox_mem_iff _ v).2 ⟨Or.inr ⟨rfl, h1⟩, Or.inl ⟨rfl, h2⟩⟩⟩
      · exact ⟨(1, 1), (hbox_mem_iff _ v).2 ⟨Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := (hbox_mem_iff a v).1 ha
      exact ⟨h1.imp And.right And.right, h2.imp And.right And.right⟩
  have hsolid_mesh : ∀ v ∈ cells, ¬isHoleCell v →
      mesh v.1 v.2 ∧ mesh (v.1 + 1) v.2 ∧ mesh v.1 (v.2 + 1) ∧ mesh (v.1 + 1) (v.2 + 1) := by
    intro ⟨vx, vy⟩ _ hsol
    dsimp only [isHoleCell] at hsol
    dsimp only [mesh, inM]
    omega
  have hbox_sum : ∀ (hx hy : ℕ → ℕ → ℤ) (a : F),
      (∑ v ∈ holeBox a, cellCirc hx hy v.1 v.2) =
      (∑ i ∈ Finset.range (lx a), (hx ((loc a).1 + i) (loc a).2 - hx ((loc a).1 + i) ((loc a).2 + ly a))) +
      ∑ j ∈ Finset.range (ly a), (hy ((loc a).1 + lx a) ((loc a).2 + j) - hy (loc a).1 ((loc a).2 + j)) := by
    intro hx hy a
    have hinj : Set.InjOn (fun q : ℕ × ℕ => ((loc a).1 + q.1, (loc a).2 + q.2))
        (((Finset.range (lx a)) ×ˢ (Finset.range (ly a)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product, sum_cellCirc_rect]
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
  intro z
  constructor
  · rintro ⟨f, hleg, hrim_fx, hrim_fy, hwind⟩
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
    have hdx_rim0 : ∀ i < M, dx f i 0 = dx rim i 0 := fun i hi => by
      dsimp only [dx]; rw [(hrim_fx i (by omega)).1, (hrim_fx (i + 1) (by omega)).1]
    have hdx_rimD : ∀ i < M, dx f i N = dx rim i N := fun i hi => by
      dsimp only [dx]; rw [(hrim_fx i (by omega)).2, (hrim_fx (i + 1) (by omega)).2]
    have hdy_rim0 : ∀ i < N, dy f 0 i = dy rim 0 i := fun i hi => by
      dsimp only [dy]; rw [(hrim_fy i (by omega)).1, (hrim_fy (i + 1) (by omega)).1]
    have hdy_rimD : ∀ i < N, dy f M i = dy rim M i := fun i hi => by
      dsimp only [dy]; rw [(hrim_fy i (by omega)).2, (hrim_fy (i + 1) (by omega)).2]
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
      have h3 : (∑ v ∈ cells, cellCirc (dx f) (dy f) v.1 v.2) = around rim 0 0 M N := by
        rw [Finset.sum_product]
        have := sum_cellCirc_rect (dx f) (dy f) 0 0 M N
        simp only [Nat.zero_add] at this
        rw [this]
        dsimp only [around]
        simp only [Nat.zero_add]
        congr 1
        · exact Finset.sum_congr rfl (fun i hi => by rw [hdx_rim0 i (Finset.mem_range.1 hi), hdx_rimD i (Finset.mem_range.1 hi)])
        · exact Finset.sum_congr rfl (fun i hi => by rw [hdy_rim0 i (Finset.mem_range.1 hi), hdy_rimD i (Finset.mem_range.1 hi)])
      rw [← h1, h3]
    · intro U hregU
      have h1 := hregion_part U hregU (fun v => cellCirc (dx f) (dy f) v.1 v.2) hsol0
      have h2 : (∑ a ∈ holes U, ∑ v ∈ holeBox a, cellCirc (dx f) (dy f) v.1 v.2) = 6 * ∑ a ∈ holes U, z a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hbox_sum]
        exact hwind a
      rw [h2] at h1
      rw [← h1, sum_cellCirc_green' M N D hM_pos hN_pos hMD hND (dx f) (dy f) U hregU.1]
      have hrim_eq : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (M - 1, i) ∈ U then dy f M i else 0) -
           (if (i, N - 1) ∈ U then dx f i N else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) =
          (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (M - 1, i) ∈ U then dy rim M i else 0) -
           (if (i, N - 1) ∈ U then dx rim i N else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have memU : ∀ q : ℕ × ℕ, q ∈ U → q.1 < M ∧ q.2 < N := fun q hq =>
          ⟨Finset.mem_range.1 (Finset.mem_product.1 (hregU.1 hq)).1, Finset.mem_range.1 (Finset.mem_product.1 (hregU.1 hq)).2⟩
        have c1 : (if (i, 0) ∈ U then dx f i 0 else 0) = (if (i, 0) ∈ U then dx rim i 0 else 0) := by
          by_cases h : (i, 0) ∈ U
          · rw [if_pos h, if_pos h, hdx_rim0 i (memU _ h).1]
          · rw [if_neg h, if_neg h]
        have c2 : (if (M - 1, i) ∈ U then dy f M i else 0) = (if (M - 1, i) ∈ U then dy rim M i else 0) := by
          by_cases h : (M - 1, i) ∈ U
          · rw [if_pos h, if_pos h, hdy_rimD i (memU _ h).2]
          · rw [if_neg h, if_neg h]
        have c3 : (if (i, N - 1) ∈ U then dx f i N else 0) = (if (i, N - 1) ∈ U then dx rim i N else 0) := by
          by_cases h : (i, N - 1) ∈ U
          · rw [if_pos h, if_pos h, hdx_rimD i (memU _ h).1]
          · rw [if_neg h, if_neg h]
        have c4 : (if (0, i) ∈ U then dy f 0 i else 0) = (if (0, i) ∈ U then dy rim 0 i else 0) := by
          by_cases h : (0, i) ∈ U
          · rw [if_pos h, if_pos h, hdy_rim0 i (memU _ h).2]
          · rw [if_neg h, if_neg h]
        rw [c1, c2, c3, c4]
      have hstep_le : ∀ u v : Fin 3, step u v ≤ 1 ∧ -step u v ≤ 1 := fun u v => by
        dsimp only [step]; split_ifs <;> omega
      have hbd_le : (∑ v ∈ cells,
          ((if v.1 + 1 < M then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < N then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0))) ≤ boundary U := by
        apply Finset.sum_le_sum
        intro v _
        have hA : (if v.1 + 1 < M then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) ≤ (if v.1 + 1 < M then crossed U v (v.1 + 1, v.2) else 0) := by
          by_cases hlt : v.1 + 1 < M
          · simp only [hlt, ↓reduceIte, crossed]
            by_cases h1 : v ∈ U <;> by_cases h2 : (v.1 + 1, v.2) ∈ U
            · simp [h1, h2]
            · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, iff_false, not_true_eq_false]
              exact (hstep_le _ _).1
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, false_iff, not_true_eq_false]
              exact (hstep_le _ _).2
            · simp [h1, h2]
          · simp only [hlt, ↓reduceIte]; exact le_refl 0
        have hB : (if v.2 + 1 < N then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0) ≤ (if v.2 + 1 < N then crossed U v (v.1, v.2 + 1) else 0) := by
          by_cases hlt : v.2 + 1 < N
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
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (M - 1, i) ∈ U then dy f M i else 0) -
           (if (i, N - 1) ∈ U then dx f i N else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) +
          (∑ v ∈ cells,
            ((if v.1 + 1 < M then
                (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
                 else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
                 else 0)
              else 0) +
             (if v.2 + 1 < N then
                (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
                 else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
                 else 0)
              else 0))) ≤ boundary U +
          (∑ i ∈ Finset.range D,
            ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (M - 1, i) ∈ U then dy rim M i else 0) -
             (if (i, N - 1) ∈ U then dx rim i N else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        linarith only [hrim_eq, hbd_le]
      dsimp only [charge, rimT]
      convert hfin
  · rintro ⟨htot, hcuts⟩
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
      else Sum.inl (0, 0)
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
    let E_h : Finset (ℕ × ℕ) := cells.filter (fun v => v.1 + 1 < M ∧ proj v ≠ proj (v.1 + 1, v.2))
    let E_v : Finset (ℕ × ℕ) := cells.filter (fun v => v.2 + 1 < N ∧ proj v ≠ proj (v.1, v.2 + 1))
    let cap : V → V → ℕ := fun u w =>
      (E_h.filter (fun v => proj v = u ∧ proj (v.1 + 1, v.2) = w)).card +
      (E_v.filter (fun v => proj v = u ∧ proj (v.1, v.2 + 1) = w)).card
    have hhole_interior := hbox_rng
    have hcap_le1 : ∀ u w : V, cap u w ≤ 1 ∧ ¬(0 < cap u w ∧ 0 < cap w u) := by
      have hno_hole_adj : ∀ a1 a2 : F, a1 ≠ a2 →
          ∀ v1 ∈ holeBox a1, ∀ v2 ∈ holeBox a2,
            v2 ≠ (v1.1 + 1, v1.2) ∧ v2 ≠ (v1.1, v1.2 + 1) := by
        intro a1 a2 hne v1 h1 v2 h2
        rw [hbox_mem_iff] at h1 h2
        obtain ⟨x1, y1⟩ := h1; obtain ⟨x2, y2⟩ := h2
        have key : ¬ ((v2.1 = v1.1 + 1 ∧ v2.2 = v1.2) ∨ (v2.1 = v1.1 ∧ v2.2 = v1.2 + 1)) := by
          intro hk
          apply hne
          apply Prod.ext
          · rcases x1 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ <;> rcases x2 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ <;>
              first | exact e1.trans e2.symm | (exfalso; omega)
          · rcases y1 with ⟨e1, _, _⟩ | ⟨e1, _, _⟩ <;> rcases y2 with ⟨e2, _, _⟩ | ⟨e2, _, _⟩ <;>
              first | exact e1.trans e2.symm | (exfalso; omega)
        exact ⟨fun h => key (Or.inl (by rw [h]; exact ⟨rfl, rfl⟩)),
          fun h => key (Or.inr (by rw [h]; exact ⟨rfl, rfl⟩))⟩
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
          (loc a).1 ≤ v.1 ∧ v.1 < (loc a).1 + lx a ∧ (loc a).2 ≤ v.2 ∧ v.2 < (loc a).2 + ly a := by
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
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (M - 1, i) ∈ U then dy rim M i else 0) -
       (if (i, N - 1) ∈ U then dx rim i N else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    have hrim_add : ∀ W : Finset V, rimTerm (Uof W) = ∑ u ∈ W, rimTerm (cellsOf u) := by
      intro W
      have h1 : ∀ (q : ℕ × ℕ) (val : ℤ),
          (if q ∈ Uof W then val else 0) = ∑ u ∈ W, if q ∈ cellsOf u then val else 0 := by
        intro q val
        by_cases hq : q ∈ cells
        swap
        · rw [if_neg (fun h => hq (by
            rw [Finset.mem_biUnion] at h; obtain ⟨u, _, hu⟩ := h; exact hcellsOf_sub u hu))]
          symm; apply Finset.sum_eq_zero
          intro u _; rw [if_neg (fun h => hq (hcellsOf_sub u h))]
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
      rw [h1 (i, 0) (dx rim i 0), h1 (M - 1, i) (dy rim M i), h1 (i, N - 1) (dx rim i N), h1 (0, i) (dy rim 0 i)]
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
      apply Finset.sum_bij (fun u _ => match u with | Sum.inl a => a | Sum.inr _ => (0, 0))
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
      have hrim_all : rimTerm cells = around rim 0 0 M N := by
        dsimp only [rimTerm, around]
        have mc : ∀ i j, ((i, j) ∈ cells ↔ i < M ∧ j < N) := fun i j => by
          simp [cells, Finset.mem_product]
        have e1 := sum_range_extend hMD (fun i => (if (i, 0) ∈ cells then dx rim i 0 else 0) - (if (i, N - 1) ∈ cells then dx rim i N else 0))
          (fun i hi => by simp [mc, Nat.not_lt.2 hi])
        have e2 := sum_range_extend hND (fun i => (if (M - 1, i) ∈ cells then dy rim M i else 0) - (if (0, i) ∈ cells then dy rim 0 i else 0))
          (fun i hi => by simp [mc, Nat.not_lt.2 hi])
        have e3 : ∑ i ∈ Finset.range M, ((if (i, 0) ∈ cells then dx rim i 0 else 0) - (if (i, N - 1) ∈ cells then dx rim i N else 0)) =
            ∑ i ∈ Finset.range M, (dx rim (0 + i) 0 - dx rim (0 + i) (0 + N)) := by
          apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
          rw [if_pos ((mc _ _).2 ⟨hi, hN_pos⟩), if_pos ((mc _ _).2 ⟨hi, by omega⟩), Nat.zero_add, Nat.zero_add]
        have e4 : ∑ i ∈ Finset.range N, ((if (M - 1, i) ∈ cells then dy rim M i else 0) - (if (0, i) ∈ cells then dy rim 0 i else 0)) =
            ∑ i ∈ Finset.range N, (dy rim (0 + M) (0 + i) - dy rim 0 (0 + i)) := by
          apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
          rw [if_pos ((mc _ _).2 ⟨by omega, hi⟩), if_pos ((mc _ _).2 ⟨hM_pos, hi⟩), Nat.zero_add, Nat.zero_add]
        rw [← e3, ← e4, ← e1, ← e2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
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
        by_cases hlt : v.1 + 1 < M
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
        by_cases hlt : v.2 + 1 < N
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
          have hnot1 : (M - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
          have hnot2 : (i, N - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
          have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
          simp [hnot0, hnot1, hnot2, hnot3]
        have hbd_ev : Even (boundary (holeBox a)) := by
          have hones := sum_cellCirc_green' M N D hM_pos hN_pos hMD hND (fun _ _ => 1) (fun _ _ => 1) (holeBox a) (hbox_sub a)
          have hzero_l : (∑ v ∈ holeBox a, cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
            apply Finset.sum_eq_zero; intro v _; simp [cellCirc]
          have hzero_r : (∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ holeBox a then (1 : ℤ) else 0) + (if (M - 1, i) ∈ holeBox a then 1 else 0) -
               (if (i, N - 1) ∈ holeBox a then 1 else 0) - (if (0, i) ∈ holeBox a then 1 else 0))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hnot0 : (i, 0) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.1; omega
            have hnot1 : (M - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
            have hnot2 : (i, N - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
            have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
            simp [hnot0, hnot1, hnot2, hnot3]
          rw [hzero_l, hzero_r, zero_add] at hones
          have hsum_ev : Even (boundary (holeBox a) +
              (∑ v ∈ cells,
                ((if v.1 + 1 < M then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0)
                  else 0) +
                 (if v.2 + 1 < N then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0)
                  else 0)))) := by
            dsimp only [boundary]
            rw [← Finset.sum_add_distrib]
            apply Finset.even_sum
            intro v _
            have hA : Even ((if v.1 + 1 < M then crossed (holeBox a) v (v.1 + 1, v.2) else 0) +
                (if v.1 + 1 < M then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.1 + 1 < M
              · by_cases h1 : v ∈ holeBox a <;> by_cases h2 : (v.1 + 1, v.2) ∈ holeBox a <;>
                  (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
              · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
            have hB : Even ((if v.2 + 1 < N then crossed (holeBox a) v (v.1, v.2 + 1) else 0) +
                (if v.2 + 1 < N then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.2 + 1 < N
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
        have hones := sum_cellCirc_green' M N D hM_pos hN_pos hMD hND (fun _ _ => 1) (fun _ _ => 1) {c.val}
          (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 c.property).1)
        have hzero_l : (∑ v ∈ ({c.val} : Finset (ℕ × ℕ)), cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
          simp [cellCirc]
        rw [hzero_l] at hones
        have hrim_par : Even (rimTerm {c.val} -
            ∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0) +
               (if (M - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
               (if (i, N - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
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
          have e2 : Even ((if (M - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then dy rim M i else 0) -
              (if (M - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dy]; rcases hstep_odd (rim M i) (rim M (i + 1)) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e3 : Even ((if (i, N - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then dx rim i N else 0) -
              (if (i, N - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dx]; rcases hstep_odd (rim i N) (rim (i + 1) N) with h | h <;> rw [h]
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
              ((if v.1 + 1 < M then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0)
                else 0) +
               (if v.2 + 1 < N then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0)
                else 0)))) := by
          dsimp only [boundary]
          rw [← Finset.sum_add_distrib]
          apply Finset.even_sum
          intro v _
          have hA : Even ((if v.1 + 1 < M then crossed {c.val} v (v.1 + 1, v.2) else 0) +
              (if v.1 + 1 < M then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.1 + 1 < M
            · by_cases h1 : v ∈ ({c.val} : Finset (ℕ × ℕ)) <;> by_cases h2 : (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) <;>
                (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
            · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
          have hB : Even ((if v.2 + 1 < N then crossed {c.val} v (v.1, v.2 + 1) else 0) +
              (if v.2 + 1 < N then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.2 + 1 < N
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
            have hr : rimT (Uof Wᶜ) = rimTerm (Uof Wᶜ) := by
              dsimp only [rimT, rimTerm]
              apply Finset.sum_congr rfl; intro i _
              congr 1
              · congr 1
                · congr 1 <;> congr
                · congr
              · congr
            rw [← hr]
            exact hct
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
      else if x = M then dy rim M y
      else if hlt : x < M ∧ y < N then
        if proj (x - 1, y) = proj (x, y) then 0
        else sgn (proj (x - 1, y)) (proj (x, y))
      else 0
    let hx : ℕ → ℕ → ℤ := fun x y =>
      if y = 0 then dx rim x 0
      else if y = N then dx rim x N
      else if hlt : x < M ∧ y < N then
        if proj (x, y - 1) = proj (x, y) then 0
        else -sgn (proj (x, y - 1)) (proj (x, y))
      else 0
    have hcirc_node : ∀ u : V, ∑ v ∈ cellsOf u, cellCirc hx hy v.1 v.2 =
        match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0 := by
      intro u
      rw [sum_cellCirc_green' M N D hM_pos hN_pos hMD hND hx hy (cellsOf u) (hcellsOf_sub u)]
      have hrim_u : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ cellsOf u then hx i 0 else 0) + (if (M - 1, i) ∈ cellsOf u then hy M i else 0) -
           (if (i, N - 1) ∈ cellsOf u then hx i N else 0) - (if (0, i) ∈ cellsOf u then hy 0 i else 0))) =
          rimTerm (cellsOf u) := by
        dsimp only [rimTerm]
        apply Finset.sum_congr rfl; intro i _
        have h1 : hx i 0 = dx rim i 0 := by simp [hx]
        have h2 : hx i N = dx rim i N := by simp [hx, Nat.ne_of_gt hN_pos]
        have h3 : hy 0 i = dy rim 0 i := by simp [hy]
        have h4 : hy M i = dy rim M i := by simp [hy, Nat.ne_of_gt hM_pos]
        rw [h1, h2, h3, h4]
      have hbd_u : (∑ v ∈ cells,
          ((if v.1 + 1 < M then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < N then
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
        have hpart_h : (∑ v ∈ cells, if v.1 + 1 < M then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0) else 0) =
            (∑ v ∈ E_h, if proj v = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) -
            (∑ v ∈ E_h, if proj (v.1 + 1, v.2) = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_h, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.1 + 1 < M
          · have hv2 : (v.1 + 1, v.2) ∈ cells :=
              Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, (Finset.mem_product.1 hv).2⟩
            have hy_val : hy (v.1 + 1) v.2 =
                if proj v = proj (v.1 + 1, v.2) then 0 else sgn (proj v) (proj (v.1 + 1, v.2)) := by
              dsimp only [hy]
              have hne0 : v.1 + 1 ≠ 0 := by omega
              have hneD : v.1 + 1 ≠ M := by omega
              have hyD : v.2 < N := Finset.mem_range.1 (Finset.mem_product.1 hv).2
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
        have hpart_v : (∑ v ∈ cells, if v.2 + 1 < N then
              (if v ∈ cellsOf u ∧ (v.1, v.2 + 1) ∉ cellsOf u then -hx v.1 (v.2 + 1)
               else if v ∉ cellsOf u ∧ (v.1, v.2 + 1) ∈ cellsOf u then hx v.1 (v.2 + 1)
               else 0) else 0) =
            (∑ v ∈ E_v, if proj v = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) -
            (∑ v ∈ E_v, if proj (v.1, v.2 + 1) = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_v, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.2 + 1 < N
          · have hv2 : (v.1, v.2 + 1) ∈ cells :=
              Finset.mem_product.2 ⟨(Finset.mem_product.1 hv).1, Finset.mem_range.2 hlt⟩
            have hx_val : hx v.1 (v.2 + 1) =
                if proj v = proj (v.1, v.2 + 1) then 0 else -sgn (proj v) (proj (v.1, v.2 + 1)) := by
              dsimp only [hx]
              have hne0 : v.2 + 1 ≠ 0 := by omega
              have hneD : v.2 + 1 ≠ N := by omega
              have hxD : v.1 < M := Finset.mem_range.1 (Finset.mem_product.1 hv).1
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
    have hcirc_solid : ∀ x < M, ∀ y < N, ¬isHoleCell (x, y) → cellCirc hx hy x y = 0 := by
      intro x hxD y hyD hsol
      have hc : (x, y) ∈ solidCells := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 hyD⟩, hsol⟩
      have h := hcirc_node (Sum.inr ⟨(x, y), hc⟩)
      simpa [cellsOf] using h
    have hcirc_hole : ∀ a : F,
        (∑ i ∈ Finset.range (lx a), (hx ((loc a).1 + i) (loc a).2 - hx ((loc a).1 + i) ((loc a).2 + ly a))) +
        ∑ j ∈ Finset.range (ly a), (hy ((loc a).1 + lx a) ((loc a).2 + j) - hy (loc a).1 ((loc a).2 + j)) = 6 * z a := by
      intro a
      rw [← hbox_sum hx hy a]
      exact hcirc_node (Sum.inl a)
    have hx_pm1 : ∀ x < M, ∀ y ≤ N, mesh x y → mesh (x + 1) y → hx x y = 1 ∨ hx x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hx]
      by_cases hy0 : y = 0
      · rw [if_pos hy0]; dsimp only [dx, step]; split_ifs <;> simp
      · rw [if_neg hy0]
        by_cases hyD' : y = N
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
              dsimp only [mesh, inM] at hm1 hm2
              dsimp only at h1 h2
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
    have hy_pm1 : ∀ x ≤ M, ∀ y < N, mesh x y → mesh x (y + 1) → hy x y = 1 ∨ hy x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hy]
      by_cases hx0 : x = 0
      · rw [if_pos hx0]; dsimp only [dy, step]; split_ifs <;> simp
      · rw [if_neg hx0]
        by_cases hxD' : x = M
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
              dsimp only [mesh, inM] at hm1 hm2
              dsimp only at h1 h2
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
    let bandx : ℕ → Prop := fun x => x ≤ p1 ∨ (p2 ≤ x ∧ x ≤ p3) ∨ p4 ≤ x
    let bandy : ℕ → Prop := fun y => y ≤ q1 ∨ (q2 ≤ y ∧ y ≤ q3) ∨ q4 ≤ y
    let x0f : ℕ → ℕ := fun x => if x < p2 then p1 else p3
    let Hvert : ℕ → ℕ → ℤ := fun x y =>
      ((rim 0 0).val : ℤ) + (∑ i ∈ Finset.range x, hx i 0) + (∑ j ∈ Finset.range y, hy x j)
    let H : ℕ → ℕ → ℤ := fun x y =>
      if bandx x then Hvert x y
      else Hvert (x0f x) y + ∑ i ∈ Finset.range (x - x0f x), hx (x0f x + i) y
    have hHvert_col : ∀ x y, x < M → y ≤ N → (x < p1 ∨ (p2 ≤ x ∧ x < p3) ∨ p4 ≤ x) →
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
    have hstrip : ∀ x0 l y, ((x0 = p1 ∧ x0 + l = p2) ∨ (x0 = p3 ∧ x0 + l = p4)) → y ≤ N → bandy y →
        ∃ T : ℤ, (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) = 6 * T := by
      intro x0 l y hx0 hyN hby
      dsimp only [bandy] at hby
      let Rset : Finset (ℕ × ℕ) := (Finset.range l ×ˢ Finset.range y).image (fun q => (x0 + q.1, q.2))
      have hRm : ∀ u v, ((u, v) ∈ Rset ↔ x0 ≤ u ∧ u < x0 + l ∧ v < y) := by
        intro u v
        simp only [Rset, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, e1, e2⟩
          dsimp only at hi hj e1 e2
          omega
        · rintro ⟨h1, h2, h3⟩
          exact ⟨(u - x0, v), ⟨by dsimp only; omega, h3⟩, by dsimp only; omega, rfl⟩
      have hR_sum : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) =
          ∑ v ∈ Rset, cellCirc hx hy v.1 v.2 := by
        have hinj : Set.InjOn (fun q : ℕ × ℕ => (x0 + q.1, q.2))
            (((Finset.range l) ×ˢ (Finset.range y) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
      have hR_reg : region Rset := by
        refine ⟨fun v hv => ?_, fun a qx hqx qy hqy => ?_⟩
        · obtain ⟨u, v⟩ := v
          have := (hRm u v).1 hv
          exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_range.2 (by dsimp only; omega)⟩
        · obtain ⟨gx, gy⟩ := hgeo a
          have e : loc a = ((loc a).1, (loc a).2) := rfl
          rw [e, hRm, hRm]
          dsimp only
          omega
      rw [hR_sum, hregion_part Rset hR_reg (fun v => cellCirc hx hy v.1 v.2)
        (fun v hv hsol => hcirc_solid v.1 (Finset.mem_range.1 (Finset.mem_product.1 hv).1)
          v.2 (Finset.mem_range.1 (Finset.mem_product.1 hv).2) hsol)]
      refine ⟨∑ a ∈ holes Rset, z a, ?_⟩
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [hbox_sum hx hy a, hcirc_hole a]
    have hH_dx : ∀ x < M, ∀ y ≤ N, mesh x y → mesh (x + 1) y →
        (H (x + 1) y - H x y) % 3 = (hx x y) % 3 := by
      intro x hxD y hyD hm1 hm2
      by_cases hb : bandx x
      · by_cases hb' : bandx (x + 1)
        · dsimp only [H]; rw [if_pos hb', if_pos hb, hHvert_col x y hxD hyD (by dsimp only [bandx] at hb hb'; omega)]
        · have hx0 : x0f (x + 1) = x := by
            dsimp only [x0f]; dsimp only [bandx] at hb hb'; split_ifs <;> omega
          dsimp only [H]
          rw [if_neg hb', if_pos hb, hx0]
          have h1 : x + 1 - x = 1 := by omega
          rw [h1, Finset.sum_range_one, Nat.add_zero]
          ring_nf
      · by_cases hb' : bandx (x + 1)
        · let x0 := x0f x
          have hx0 : (x0 = p1 ∧ x + 1 = p2) ∨ (x0 = p3 ∧ x + 1 = p4) := by
            dsimp only [x0, x0f]; dsimp only [bandx] at hb hb'; split_ifs <;> omega
          obtain ⟨l, hl⟩ : ∃ l, x + 1 = x0 + (l + 1) := ⟨x - x0, by omega⟩
          have hby : bandy y := by
            dsimp only [mesh, inM] at hm1; rcases hm1 with h | h
            · exact (hb h).elim
            · exact h
          obtain ⟨T, hT⟩ := hstrip x0 (l + 1) y (by omega) hyD hby
          have hrect := sum_cellCirc_rect hx hy x0 0 (l + 1) y
          simp only [Nat.zero_add] at hrect
          have hsub : x - x0 = l := by omega
          have hdiff_H : H (x + 1) y - H x y = hx x y + 6 * T := by
            dsimp only [H]
            rw [if_pos hb', if_neg hb]
            change Hvert (x + 1) y - (Hvert x0 y + ∑ i ∈ Finset.range (x - x0), hx (x0 + i) y) = _
            rw [← hT, hrect, hsub, hl]
            dsimp only [Hvert]
            have hsum_split : (∑ i ∈ Finset.range (x0 + (l + 1)), hx i 0) =
                (∑ i ∈ Finset.range x0, hx i 0) + (∑ i ∈ Finset.range (l + 1), hx (x0 + i) 0) :=
              Finset.sum_range_add (fun i => hx i 0) x0 (l + 1)
            have hsum_l : (∑ i ∈ Finset.range (l + 1), hx (x0 + i) y) =
                (∑ i ∈ Finset.range l, hx (x0 + i) y) + hx x y := by
              rw [Finset.sum_range_succ, show x0 + l = x by omega]
            rw [hsum_split]
            simp only [Finset.sum_sub_distrib]
            rw [hsum_l]
            ring
          rw [hdiff_H]
          omega
        · have hx0 : x0f (x + 1) = x0f x := by
            dsimp only [x0f]; dsimp only [bandx] at hb hb'; split_ifs <;> omega
          have hx_ge : x0f x ≤ x := by
            dsimp only [x0f]; dsimp only [bandx] at hb hb'; split_ifs <;> omega
          dsimp only [H]
          rw [if_neg hb', if_neg hb, hx0]
          have hsub : x + 1 - x0f x = (x - x0f x) + 1 := by omega
          rw [hsub, Finset.sum_range_succ]
          have hadd : x0f x + (x - x0f x) = x := by omega
          rw [hadd]
          ring_nf
    have hH_dy : ∀ x ≤ M, ∀ y < N, mesh x y → mesh x (y + 1) →
        H x (y + 1) - H x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      by_cases hb : bandx x
      · dsimp only [H]; rw [if_pos hb, if_pos hb]
        dsimp only [Hvert]; rw [Finset.sum_range_succ]; ring
      · have hy1 : bandy y := by
          dsimp only [mesh, inM] at hm1; rcases hm1 with h | h
          · exact (hb h).elim
          · exact h
        have hy2 : bandy (y + 1) := by
          dsimp only [mesh, inM] at hm2; rcases hm2 with h | h
          · exact (hb h).elim
          · exact h
        have hx_gt : x0f x < x := by
          dsimp only [x0f]; dsimp only [bandx] at hb; split_ifs <;> omega
        have hrect := sum_cellCirc_rect hx hy (x0f x) y (x - x0f x) 1
        simp only [Finset.sum_range_one, Nat.add_zero] at hrect
        have hzero : (∑ i ∈ Finset.range (x - x0f x), cellCirc hx hy (x0f x + i) y) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [Finset.mem_range] at hi
          exact hcirc_solid (x0f x + i) (by omega) y hyD (fun h => by
            dsimp only [isHoleCell] at h; dsimp only [bandy] at hy1 hy2; omega)
        rw [hzero] at hrect
        have hx0_add : x0f x + (x - x0f x) = x := by omega
        rw [hx0_add] at hrect
        dsimp only [H]
        rw [if_neg hb, if_neg hb]
        dsimp only [Hvert]
        rw [Finset.sum_range_succ]
        simp only [Finset.sum_sub_distrib] at hrect
        omega
    let f : C := fun x y => ⟨((H x y % 3).toNat), by
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      have : H x y % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    have hf_val : ∀ x y, ((f x y).val : ℤ) = H x y % 3 := fun x y => by
      dsimp only [f]
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      omega
    have hf_dx : ∀ x < M, ∀ y ≤ N, mesh x y → mesh (x + 1) y →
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
    have hf_dy : ∀ x ≤ M, ∀ y < N, mesh x y → mesh x (y + 1) →
        f x y ≠ f x (y + 1) ∧ dy f x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      have hpm := hy_pm1 x hxD y hyD hm1 hm2
      have hd := hH_dy x hxD y hyD hm1 hm2
      have hmod : (((f x y).val : ℤ) + hy x y) % 3 = ((f x (y + 1)).val : ℤ) := by
        rw [hf_val, hf_val]; omega
      dsimp only [dy]; rw [hstep_eq]
      exact step3_of_mod hpm hmod
    have hmesh_x : ∀ i, mesh i 0 ∧ mesh i N := fun i =>
      ⟨Or.inr (by omega), Or.inr (by omega)⟩
    have hmesh_y : ∀ i, mesh 0 i ∧ mesh M i := fun i =>
      ⟨Or.inl (by omega), Or.inl (by omega)⟩
    have hf00 : f 0 0 = rim 0 0 := by
      ext
      have h0 : H 0 0 = ((rim 0 0).val : ℤ) := by
        dsimp only [H]; rw [if_pos (by dsimp only [bandx]; omega)]; simp [Hvert]
      have h1 := hf_val 0 0
      rw [h0] at h1
      have hlt := (rim 0 0).isLt
      omega
    have stepx : ∀ k y, k < M → y ≤ N → mesh k y → mesh (k + 1) y → hx k y = dx rim k y →
        rim k y ≠ rim (k + 1) y → f k y = rim k y → f (k + 1) y = rim (k + 1) y := by
      intro k y hkM hyN hm1 hm2 hxe hne_r hk
      have hstep := hf_dx k hkM y hyN hm1 hm2
      rw [hxe] at hstep
      have hne_f : rim k y ≠ f (k + 1) y := by rw [← hk]; exact hstep.1
      have hseq : step3 (rim k y) (f (k + 1) y) = step3 (rim k y) (rim (k + 1) y) := by
        dsimp only [dx] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
      exact fin3_eq_of_step hne_f hne_r hseq
    have stepy : ∀ x k, x ≤ M → k < N → mesh x k → mesh x (k + 1) → hy x k = dy rim x k →
        rim x k ≠ rim x (k + 1) → f x k = rim x k → f x (k + 1) = rim x (k + 1) := by
      intro x k hxM hkN hm1 hm2 hye hne_r hk
      have hstep := hf_dy x hxM k hkN hm1 hm2
      rw [hye] at hstep
      have hne_f : rim x k ≠ f x (k + 1) := by rw [← hk]; exact hstep.1
      have hseq : step3 (rim x k) (f x (k + 1)) = step3 (rim x k) (rim x (k + 1)) := by
        dsimp only [dy] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
      exact fin3_eq_of_step hne_f hne_r hseq
    have hbot : ∀ i ≤ M, f i 0 = rim i 0 := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih => exact stepx k 0 (by omega) (Nat.zero_le _) (hmesh_x k).1 (hmesh_x (k + 1)).1 (by simp [hx]) (hrimx k (by omega)).1 (ih (by omega))
    have hleft : ∀ i ≤ N, f 0 i = rim 0 i := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih => exact stepy 0 k (Nat.zero_le _) (by omega) (hmesh_y k).1 (hmesh_y (k + 1)).1 (by simp [hy]) (hrimy k (by omega)).1 (ih (by omega))
    have htop : ∀ i ≤ M, f i N = rim i N := by
      intro i hi
      induction i with
      | zero => exact hleft N (le_refl N)
      | succ k ih => exact stepx k N (by omega) (le_refl N) (hmesh_x k).2 (hmesh_x (k + 1)).2 (by simp [hx, Nat.ne_of_gt hN_pos]) (hrimx k (by omega)).2 (ih (by omega))
    have hright : ∀ i ≤ N, f M i = rim M i := by
      intro i hi
      induction i with
      | zero => exact hbot M (le_refl M)
      | succ k ih => exact stepy M k (le_refl M) (by omega) (hmesh_y k).2 (hmesh_y (k + 1)).2 (by simp [hy, Nat.ne_of_gt hM_pos]) (hrimy k (by omega)).2 (ih (by omega))
    refine ⟨f, fun x hxD y hyD hm => ⟨fun hlt hm2 => (hf_dx x hlt y hyD hm hm2).1,
      fun hlt hm2 => (hf_dy x hxD y hlt hm hm2).1⟩,
      fun i hi => ⟨hbot i hi, htop i hi⟩, fun i hi => ⟨hleft i hi, hright i hi⟩, ?_⟩
    intro a
    rw [← hcirc_hole a]
    dsimp only [around]
    obtain ⟨gx, gy⟩ := hgeo a
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have e1 := (hf_dx ((loc a).1 + i) (by omega) (loc a).2 (by omega)
        (Or.inr (by omega)) (Or.inr (by omega))).2
      have e3 := (hf_dx ((loc a).1 + i) (by omega) ((loc a).2 + ly a) (by omega)
        (Or.inr (by omega)) (Or.inr (by omega))).2
      rw [e1, e3]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have e2 := (hf_dy ((loc a).1 + lx a) (by omega) ((loc a).2 + i) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))).2
      have e4 := (hf_dy (loc a).1 (by omega) ((loc a).2 + i) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))).2
      rw [e2, e4]

end PEqualNP.Outside.L_lib_2267.B30

namespace PEqualNP.Outside.L_lib_2267
open Finset
open scoped Classical

noncomputable def cr (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ := if (v ∈ U ↔ w ∈ U) then 0 else 1
noncomputable def bd (W H : ℕ) (U : Finset (ℕ × ℕ)) : ℤ :=
  ∑ v ∈ range W ×ˢ range H, ((if v.1 + 1 < W then cr U v (v.1 + 1, v.2) else 0) +
    (if v.2 + 1 < H then cr U v (v.1, v.2 + 1) else 0))

noncomputable def sg (W H : ℕ) (s : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  (∑ i ∈ range W, ((if (i, 0) ∈ U then s 0 i else 0) + (if (i, H - 1) ∈ U then s 2 i else 0))) +
  ∑ j ∈ range H, ((if (W - 1, j) ∈ U then s 1 j else 0) + (if (0, j) ∈ U then s 3 j else 0))
noncomputable def ch (W H : ℕ) (s : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ := bd W H U + sg W H s U
def tot (W H : ℕ) (s : Fin 4 → ℕ → ℤ) : ℤ :=
  (∑ i ∈ range W, (s 0 i + s 2 i)) + ∑ j ∈ range H, (s 1 j + s 3 j)

def off (p : ℕ) (i : Fin 2) : ℕ := if i = 0 then 1 else p + 2
def wid (p q : ℕ) (i : Fin 2) : ℕ := if i = 0 then p else q

def Rg (k w0 w1 h0 h1 : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ range (k * (w0 + w1 + 3)) ×ˢ range (k * (h0 + h1 + 3)) ∧
  ∀ (a : Fin 2 × Fin 2) (x y : ℕ), k * off w0 a.1 ≤ x → x < k * (off w0 a.1 + wid w0 w1 a.1) →
    k * off h0 a.2 ≤ y → y < k * (off h0 a.2 + wid h0 h1 a.2) → ((x, y) ∈ U ↔ a ∈ S)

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

lemma last_div (N k : ℕ) (hN : 0 < N) (hk : 0 < k) : (k*N-1)/k = N-1 := by
    have h1 : k * N - 1 = k * (N - 1) + (k - 1) := by
      have h2 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]

lemma lift_charge (W H k : ℕ) (hw : 0<W) (hh : 0<H) (hk : 0<k)
    (sign : Fin 4 → ℕ → ℤ) (U U0 : Finset (ℕ × ℕ))
    (hmemU : ∀ x y, x < k*W → y < k*H → ((x,y) ∈ U ↔ (x/k,y/k) ∈ U0)) :
    ch (k*W) (k*H) (fun e i => sign e (i/k)) U = (k:ℤ)*ch W H sign U0 := by
  have hhoriz :
      (∑ v ∈ (Finset.range (k * W)) ×ˢ (Finset.range (k * H)),
        if v.1 + 1 < k * W then crossedStd U v (v.1 + 1, v.2) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range W) ×ˢ (Finset.range H),
        if v.1 + 1 < W then crossedStd U0 v (v.1 + 1, v.2) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    rw [sum_range_mul k W]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqN : q < W := Finset.mem_range.mp hq
    rw [Finset.mul_sum]
    have hinner : ∀ dx ∈ Finset.range k,
        (∑ y ∈ Finset.range (k * H),
          if k * q + dx + 1 < k * W then crossedStd U (k * q + dx, y) (k * q + dx + 1, y) else 0) =
        if dx = k - 1 then
          (k : ℤ) * ∑ r ∈ Finset.range H, if q + 1 < W then crossedStd U0 (q, r) (q + 1, r) else 0
        else 0 := by
      intro dx hdx
      have hdxk : dx < k := Finset.mem_range.mp hdx
      by_cases hlast : dx = k - 1
      · rw [ite_eq_left hlast]
        rw [sum_range_mul k H, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r < H := Finset.mem_range.mp hr
        have hstep : ∀ dy ∈ Finset.range k,
            (if k * q + dx + 1 < k * W then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx + 1, k * r + dy) else 0) =
            (if q + 1 < W then crossedStd U0 (q, r) (q + 1, r) else 0) := by
          intro dy hdy
          have hdyk : dy < k := Finset.mem_range.mp hdy
          have hadd : k * q + dx + 1 = k * (q + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * q + dx + 1 < k * W ↔ q + 1 < W := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hq1 : q + 1 < W
          · have hlt1 : k * q + dx + 1 < k * W := hlt_iff.mpr hq1
            rw [ite_eq_left hlt1, ite_eq_left hq1]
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
          · rw [ite_eq_right (mt hlt_iff.mp hq1), ite_eq_right hq1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [ite_eq_right hlast]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyD : y < k * H := Finset.mem_range.mp hy
        have hlt1 : k * q + dx + 1 < k * W := by
          have h1 : k * (q + 1) ≤ k * W := Nat.mul_le_mul_left k hqN
          have h2 : k * (q + 1) = k * q + k := by rw [mul_add, mul_one]
          omega
        rw [ite_eq_left hlt1]
        unfold crossedStd
        have hm1 : (k * q + dx, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          rw [hmemU _ _ (by nlinarith) hyD, Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
        have hm2 : (k * q + dx + 1, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          have hdx1 : dx + 1 < k := by omega
          rw [hmemU _ _ hlt1 hyD, show k * q + dx + 1 = k * q + (dx + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdx1, add_zero]
        by_cases h1 : (q, y / k) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hvert :
      (∑ v ∈ (Finset.range (k * W)) ×ˢ (Finset.range (k * H)),
        if v.2 + 1 < k * H then crossedStd U v (v.1, v.2 + 1) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range W) ×ˢ (Finset.range H),
        if v.2 + 1 < H then crossedStd U0 v (v.1, v.2 + 1) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm,
        show (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H,
            if y + 1 < H then crossedStd U0 (x, y) (x, y + 1) else 0) =
          (∑ y ∈ Finset.range H, ∑ x ∈ Finset.range W,
            if y + 1 < H then crossedStd U0 (x, y) (x, y + 1) else 0) from Finset.sum_comm,
        Finset.mul_sum, sum_range_mul k H]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r < H := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    have hinner : ∀ dy ∈ Finset.range k,
        (∑ x ∈ Finset.range (k * W),
          if k * r + dy + 1 < k * H then crossedStd U (x, k * r + dy) (x, k * r + dy + 1) else 0) =
        if dy = k - 1 then
          (k : ℤ) * ∑ q ∈ Finset.range W, if r + 1 < H then crossedStd U0 (q, r) (q, r + 1) else 0
        else 0 := by
      intro dy hdy
      have hdyk : dy < k := Finset.mem_range.mp hdy
      by_cases hlast : dy = k - 1
      · rw [ite_eq_left hlast]
        rw [sum_range_mul k W, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqN : q < W := Finset.mem_range.mp hq
        have hstep : ∀ dx ∈ Finset.range k,
            (if k * r + dy + 1 < k * H then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx, k * r + dy + 1) else 0) =
            (if r + 1 < H then crossedStd U0 (q, r) (q, r + 1) else 0) := by
          intro dx hdx
          have hdxk : dx < k := Finset.mem_range.mp hdx
          have hadd : k * r + dy + 1 = k * (r + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * r + dy + 1 < k * H ↔ r + 1 < H := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hr1 : r + 1 < H
          · have hlt1 : k * r + dy + 1 < k * H := hlt_iff.mpr hr1
            rw [ite_eq_left hlt1, ite_eq_left hr1]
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
          · rw [ite_eq_right (mt hlt_iff.mp hr1), ite_eq_right hr1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [ite_eq_right hlast]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxD : x < k * W := Finset.mem_range.mp hx
        have hlt1 : k * r + dy + 1 < k * H := by
          have h1 : k * (r + 1) ≤ k * H := Nat.mul_le_mul_left k hrN
          have h2 : k * (r + 1) = k * r + k := by rw [mul_add, mul_one]
          omega
        rw [ite_eq_left hlt1]
        unfold crossedStd
        have hm1 : (x, k * r + dy) ∈ U ↔ (x / k, r) ∈ U0 := by
          rw [hmemU _ _ hxD (by nlinarith), Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
        have hm2 : (x, k * r + dy + 1) ∈ U ↔ (x / k, r) ∈ U0 := by
          have hdy1 : dy + 1 < k := by omega
          rw [hmemU _ _ hxD hlt1, show k * r + dy + 1 = k * r + (dy + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdy1, add_zero]
        by_cases h1 : (x / k, r) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]

  have hbd : bd (k*W) (k*H) U = (k:ℤ)*bd W H U0 := by
    unfold bd cr
    simp_rw [crossedStd_eq, sum_add_distrib]
    rw [hhoriz, hvert, mul_add]
  have hx := sum_range_mul_div k W hk (fun i => (if (i,0) ∈ U0 then sign 0 i else 0) +
    (if (i,H-1) ∈ U0 then sign 2 i else 0))
  have hy := sum_range_mul_div k H hk (fun i => (if (W-1,i) ∈ U0 then sign 1 i else 0) +
    (if (0,i) ∈ U0 then sign 3 i else 0))
  unfold ch sg
  rw [hbd, mul_add, mul_add, ← hx, ← hy]
  congr 1
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i hi <;>
    have hi' := mem_range.mp hi <;>
    have hW := Nat.mul_pos hk hw <;> have hH := Nat.mul_pos hk hh <;>
    simp [hmemU, hi', hW, hH, Nat.sub_lt hW Nat.zero_lt_one, Nat.sub_lt hH Nat.zero_lt_one,
      last_div W k hw hk, last_div H k hh hk]

lemma hole_end (p q : ℕ) (i : Fin 2) : off p i + wid p q i ≤ p+q+3 := by
  unfold off wid
  split <;> omega

theorem scale_lift (k w0 w1 h0 h1 : ℕ) (hk : 0 < k) (s : Fin 4 → ℕ → ℤ) (S : Finset (Fin 2 × Fin 2))
    (U : Finset (ℕ × ℕ)) (hU : Rg 1 w0 w1 h0 h1 S U) :
    ∃ V, Rg k w0 w1 h0 h1 S V ∧
      ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (fun e i => s e (i / k)) V =
        (k : ℤ) * ch (w0 + w1 + 3) (h0 + h1 + 3) s U := by
  let V := ((range (k*(w0+w1+3))) ×ˢ range (k*(h0+h1+3))).filter
    (fun v => (v.1/k,v.2/k) ∈ U)
  have hm : ∀ x y, x < k*(w0+w1+3) → y < k*(h0+h1+3) →
      ((x,y) ∈ V ↔ (x/k,y/k) ∈ U) := by
    intro x y hx hy
    simp [V,hx,hy]
  refine ⟨V, ⟨filter_subset _ _, ?_⟩, lift_charge _ _ k (by omega) (by omega) hk s V U hm⟩
  intro a x y hx hX hy hY
  rw [hm _ _ (hX.trans_le (Nat.mul_le_mul_left k (hole_end _ _ _)))
    (hY.trans_le (Nat.mul_le_mul_left k (hole_end _ _ _)))]
  apply hU.2
  all_goals simp only [one_mul]
  · exact (Nat.le_div_iff_mul_le hk).2 (by simpa [Nat.mul_comm] using hx)
  · exact (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Nat.mul_comm] using hX)
  · exact (Nat.le_div_iff_mul_le hk).2 (by simpa [Nat.mul_comm] using hy)
  · exact (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Nat.mul_comm] using hY)

def signedLine (N : ℕ) (l r : ℤ) (f : ℕ → Bool) : ℤ :=
  (if f 0 then l else 0) +
  (∑ i ∈ range (N-1), if f i = f (i+1) then (0:ℤ) else 1) +
  (if f (N-1) then r else 0)

lemma signed_shift (N : ℕ) (l r : ℤ) (f : ℕ → Bool)
    (hl : l=1 ∨ l= -1) (hr : r=1 ∨ r= -1) :
    signedLine N l r f + (if l= -1 then 1 else 0) + (if r= -1 then 1 else 0) =
    lineCost N (extBit l) (extBit r) f := by
  have L := rim_add_const (f 0) l hl
  have R := rim_add_const (f (N-1)) r hr
  unfold signedLine lineCost
  simp only [eq_comm (a := extBit l) (b := f 0)]
  linarith

lemma signed_sample (N k d : ℕ) (hN : 0<N) (hk : 0<k) (hd : d<k)
    (l r : ℤ) (hl : l=1 ∨ l= -1) (hr : r=1 ∨ r= -1) (f : ℕ → Bool) :
    signedLine N l r (fun q => f (k*q+d)) ≤ signedLine (k*N) l r f := by
  have h := lineCost_subsample N k d hN hk hd (extBit l) (extBit r) f
  rw [← signed_shift _ _ _ _ hl hr, ← signed_shift _ _ _ _ hl hr] at h
  linarith

lemma rows_cols (W H : ℕ) (s : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) :
    ch W H s U =
      (∑ y ∈ range H, signedLine W (s 3 y) (s 1 y) (fun x => decide ((x,y) ∈ U))) +
      (∑ x ∈ range W, signedLine H (s 0 x) (s 2 x) (fun y => decide ((x,y) ∈ U))) := by
  have edges :
      bd W H U =
      (∑ y ∈ range H, ∑ x ∈ range (W-1), crossedStd U (x,y) (x+1,y)) +
      (∑ x ∈ range W, ∑ y ∈ range (H-1), crossedStd U (x,y) (x,y+1)) := by
    unfold bd cr
    simp_rw [crossedStd_eq]
    rw [sum_add_distrib, sum_product, sum_product]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl
      intro y _
      exact sum_range_if_succ_lt _ _
    · apply sum_congr rfl
      intro x _
      exact sum_range_if_succ_lt _ _
  unfold ch sg signedLine
  rw [edges]
  simp only [sum_add_distrib, decide_eq_true_eq, crossedStd]
  ring

theorem scale_min (k w0 w1 h0 h1 : ℕ) (hk : 0 < k) (s : Fin 4 → ℕ → ℤ)
    (hs : ∀ e i, s e i = 1 ∨ s e i = -1) (S : Finset (Fin 2 × Fin 2)) (c : ℤ)
    (hc : ∀ U, Rg 1 w0 w1 h0 h1 S U → c ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) s U)
    (V : Finset (ℕ × ℕ)) (hV : Rg k w0 w1 h0 h1 S V) :
    (k : ℤ) * c ≤ ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (fun e i => s e (i / k)) V := by
  let W := w0+w1+3
  let H := h0+h1+3
  let R := fun y => signedLine (k*W) (s 3 (y/k)) (s 1 (y/k)) (fun x => decide ((x,y) ∈ V))
  let C := fun x => signedLine (k*H) (s 0 (x/k)) (s 2 (x/k)) (fun y => decide ((x,y) ∈ V))
  have single (d : ℕ) (hd : d<k) :
      c ≤ (∑ y ∈ range H, R (k*y+d)) + ∑ x ∈ range W, C (k*x+d) := by
    let U := (range W ×ˢ range H).filter (fun v => (k*v.1+d,k*v.2+d) ∈ V)
    have hm (x y : ℕ) : (x,y) ∈ U ↔ (k*x+d,k*y+d) ∈ V := by
      constructor
      · intro h
        exact (mem_filter.mp h).2
      · intro h
        have hv := hV.1 h
        obtain ⟨hx,hy⟩ := mem_product.mp hv
        have hx' : k*x+d < k*W := mem_range.mp hx
        have hy' : k*y+d < k*H := mem_range.mp hy
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hk).mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx')),
          mem_range.mpr ((Nat.mul_lt_mul_left hk).mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hy'))⟩,h⟩
    have rg : Rg 1 w0 w1 h0 h1 S U := by
      refine ⟨by simpa only [one_mul] using (filter_subset _ _ : U ⊆ range W ×ˢ range H), ?_⟩
      intro a x y hx hX hy hY
      simp only [one_mul] at hx hX hy hY
      rw [hm]
      apply hV.2
      · exact (Nat.mul_le_mul_left k hx).trans (by omega)
      · have := Nat.mul_le_mul_left k hX
        rw [Nat.mul_succ] at this
        omega
      · exact (Nat.mul_le_mul_left k hy).trans (by omega)
      · have := Nat.mul_le_mul_left k hY
        rw [Nat.mul_succ] at this
        omega
    have h := hc U rg
    change c ≤ ch W H s U at h
    rw [rows_cols] at h
    apply h.trans
    simp_rw [hm]
    apply add_le_add
    · apply sum_le_sum
      intro y _
      simpa only [R,Nat.mul_add_div hk,Nat.div_eq_of_lt hd,add_zero] using
        signed_sample W k d (by dsimp [W]; omega) hk hd _ _ (hs 3 y) (hs 1 y)
          (fun x => decide ((x,k*y+d) ∈ V))
    · apply sum_le_sum
      intro x _
      simpa only [C,Nat.mul_add_div hk,Nat.div_eq_of_lt hd,add_zero] using
        signed_sample H k d (by dsimp [H]; omega) hk hd _ _ (hs 0 x) (hs 2 x)
          (fun y => decide ((k*x+d,y) ∈ V))
  have allD := sum_le_sum (s := range k) (fun d hd => single d (mem_range.mp hd))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_comm,
    ← sum_range_mul k H R] at allD
  rw [sum_comm (s := range k) (t := range W), ← sum_range_mul k W C] at allD
  rw [rows_cols]
  exact allD

end PEqualNP.Outside.L_lib_2267

namespace PEqualNP.Outside.L_lib_2267
open Finset
open scoped Classical

noncomputable section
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

theorem F1 (W H : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X]
    (hh : ∀ x y, (x, y) ∈ U → (x + 1, y) ∈ U → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, (x, y) ∈ U → (x, y + 1) ∈ U → (X (x, y) ↔ X (x, y + 1))) :
    ch W H sign (U.filter X) + ch W H sign (U.filter (fun v => ¬ X v)) ≤ ch W H sign U := by
  have hb : bd W H (U.filter X) + bd W H (U.filter (fun v => ¬ X v)) ≤ bd W H U := by
    unfold bd
    rw [← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ -
    have a1 := cr_split U X (x, y) (x + 1, y) (hh x y)
    have a2 := cr_split U X (x, y) (x, y + 1) (hv x y)
    dsimp only
    split_ifs <;> linarith
  have hs : sg W H sign (U.filter X) + sg W H sign (U.filter (fun v => ¬ X v)) = sg W H sign U := by
    unfold sg
    rw [add_add_add_comm]
    congr 1 <;> simp only [← sum_add_distrib] <;> apply sum_congr rfl <;> intro i hi
    · have hi' := mem_range.mp hi
      have e0 := sgterm_split U X (i, 0) (sign 0 i)
      have e2 := sgterm_split U X (i, H - 1) (sign 2 i)
      linarith
    · have hi' := mem_range.mp hi
      have e1 := sgterm_split U X (W - 1, i) (sign 1 i)
      have e3 := sgterm_split U X (0, i) (sign 3 i)
      linarith
  unfold ch
  linarith

theorem F2 (W H : ℕ) (hw : 0 < W) (hhgt : 0 < H) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (X : ℕ × ℕ → Prop) [DecidablePred X]
    (hh : ∀ x y, x + 1 < W → y < H → (x, y) ∉ U → (x + 1, y) ∉ U → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, x < W → y + 1 < H → (x, y) ∉ U → (x, y + 1) ∉ U → (X (x, y) ↔ X (x, y + 1))) :
    ch W H sign (U ∪ (range W ×ˢ range H).filter X) +
      ch W H sign (U ∪ (range W ×ˢ range H).filter (fun v => ¬ X v)) ≤ ch W H sign U + tot W H sign := by
  have hb : bd W H (U ∪ (range W ×ˢ range H).filter X) +
      bd W H (U ∪ (range W ×ˢ range H).filter (fun v => ¬ X v)) ≤ bd W H U := by
    unfold bd
    rw [← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ hxy
    have hx : x < W := mem_range.1 (mem_product.1 hxy).1
    have hy : y < H := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < W <;> by_cases c2 : y + 1 < H <;> simp only [c1, c2, ↓reduceIte]
    · have a1 := cr_union U (range W ×ˢ range H) X (x, y) (x + 1, y) hxy
        (mem_product.2 ⟨mem_range.2 c1, mem_range.2 hy⟩) (hh x y c1 hy)
      have a2 := cr_union U (range W ×ˢ range H) X (x, y) (x, y + 1) hxy
        (mem_product.2 ⟨mem_range.2 hx, mem_range.2 c2⟩) (hv x y hx c2)
      linarith
    · have a1 := cr_union U (range W ×ˢ range H) X (x, y) (x + 1, y) hxy
        (mem_product.2 ⟨mem_range.2 c1, mem_range.2 hy⟩) (hh x y c1 hy)
      linarith
    · have a2 := cr_union U (range W ×ˢ range H) X (x, y) (x, y + 1) hxy
        (mem_product.2 ⟨mem_range.2 hx, mem_range.2 c2⟩) (hv x y hx c2)
      linarith
    · norm_num
  have hs : sg W H sign (U ∪ (range W ×ˢ range H).filter X) +
      sg W H sign (U ∪ (range W ×ˢ range H).filter (fun v => ¬ X v)) = sg W H sign U + tot W H sign := by
    unfold sg tot
    rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    congr 1 <;> simp only [← sum_add_distrib] <;> apply sum_congr rfl <;> intro i hi
    · have hi' := mem_range.mp hi
      have e0 := sgterm_union U (range W ×ˢ range H) X (i, 0) (by simp only [mem_product, mem_range]; omega) (sign 0 i)
      have e2 := sgterm_union U (range W ×ˢ range H) X (i, H - 1) (by simp only [mem_product, mem_range]; omega) (sign 2 i)
      linarith
    · have hi' := mem_range.mp hi
      have e1 := sgterm_union U (range W ×ˢ range H) X (W - 1, i) (by simp only [mem_product, mem_range]; omega) (sign 1 i)
      have e3 := sgterm_union U (range W ×ˢ range H) X (0, i) (by simp only [mem_product, mem_range]; omega) (sign 3 i)
      linarith
  unfold ch
  linarith

theorem comp (W H : ℕ) (hw : 0 < W) (hhgt : 0 < H) (sign : Fin 4 → ℕ → ℤ) (V : Finset (ℕ × ℕ)) :
    ch W H sign ((range W ×ˢ range H) \ V) = ch W H (fun e i => - sign e i) V + tot W H sign := by
  have hb : bd W H ((range W ×ˢ range H) \ V) = bd W H V := by
    unfold bd
    apply sum_congr rfl
    rintro ⟨x, y⟩ hxy
    have hx : x < W := mem_range.1 (mem_product.1 hxy).1
    have hy : y < H := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < W <;> by_cases c2 : y + 1 < H <;>
      simp only [c1, c2, ↓reduceIte, cr, mem_sdiff, mem_product, mem_range, hx, hy, true_and,
        and_self, not_iff_not]
  have hs : sg W H sign ((range W ×ˢ range H) \ V) = sg W H (fun e i => - sign e i) V + tot W H sign := by
    unfold sg tot
    conv_rhs => rw [add_add_add_comm]
    congr 1 <;> simp only [← sum_add_distrib] <;> apply sum_congr rfl <;> intro i hi
    · have hi' := mem_range.mp hi
      have hw' : W-1 < W := by omega
      have hh' : H-1 < H := by omega
      simp only [mem_sdiff, mem_product, mem_range, hi', hw, hhgt, hw', hh', and_self, true_and]
      split_ifs <;> omega
    · have hi' := mem_range.mp hi
      have hw' : W-1 < W := by omega
      have hh' : H-1 < H := by omega
      simp only [mem_sdiff, mem_product, mem_range, hi', hw, hhgt, hw', hh', and_self, true_and]
      split_ifs <;> omega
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

theorem pot (W H : ℕ) (U U' : Finset (ℕ × ℕ)) (φ ψ : ℕ → ℕ → ℤ)
    (hh : ∀ x y, x + 1 < W → y < H →
      φ (x + 1) y - φ x y ≤ cr U (x, y) (x + 1, y) - cr U' (x, y) (x + 1, y))
    (hv : ∀ x y, x < W → y + 1 < H →
      ψ x (y + 1) - ψ x y ≤ cr U (x, y) (x, y + 1) - cr U' (x, y) (x, y + 1))
    (hφ : ∀ y, y < H → φ 0 y ≤ φ (W - 1) y) (hψ : ∀ x, x < W → ψ x 0 ≤ ψ x (H - 1)) :
    bd W H U' ≤ bd W H U := by
  have key : ∑ v ∈ range W ×ˢ range H,
      ((if v.1 + 1 < W then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) +
       (if v.2 + 1 < H then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0)) ≤ bd W H U - bd W H U' := by
    unfold bd
    rw [← sum_sub_distrib]
    apply sum_le_sum
    rintro ⟨x, y⟩ hxy
    have hx : x < W := mem_range.1 (mem_product.1 hxy).1
    have hy : y < H := mem_range.1 (mem_product.1 hxy).2
    dsimp only
    by_cases c1 : x + 1 < W <;> by_cases c2 : y + 1 < H <;> simp only [c1, c2, ↓reduceIte]
    · linarith [hh x y c1 hy, hv x y hx c2]
    · linarith [hh x y c1 hy]
    · linarith [hv x y hx c2]
    · norm_num
  have h1 : ∑ v ∈ range W ×ˢ range H, (if v.1 + 1 < W then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) =
      ∑ y ∈ range H, (φ (W - 1) y - φ 0 y) := by
    rw [sum_product_right]
    apply sum_congr rfl
    intro y _
    exact tele W (fun x => φ x y)
  have h2 : ∑ v ∈ range W ×ˢ range H, (if v.2 + 1 < H then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0) =
      ∑ x ∈ range W, (ψ x (H - 1) - ψ x 0) := by
    rw [sum_product]
    apply sum_congr rfl
    intro x _
    exact tele H (fun y => ψ x y)
  have k2 : 0 ≤ ∑ v ∈ range W ×ˢ range H,
      ((if v.1 + 1 < W then φ (v.1 + 1) v.2 - φ v.1 v.2 else 0) +
       (if v.2 + 1 < H then ψ v.1 (v.2 + 1) - ψ v.1 v.2 else 0)) := by
    rw [sum_add_distrib, h1, h2]
    apply add_nonneg <;> apply sum_nonneg
    · intro y hy; linarith [hφ y (mem_range.1 hy)]
    · intro x hx; linarith [hψ x (mem_range.1 hx)]
  linarith

theorem sg_congr (W H : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (h : ∀ x y, (x = 0 ∨ y = 0 ∨ x = W - 1 ∨ y = H - 1) → ((x, y) ∈ U' ↔ (x, y) ∈ U)) :
    sg W H sign U' = sg W H sign U := by
  unfold sg
  congr 1 <;> apply sum_congr rfl <;> intro i _
  · simp only [h i 0 (by tauto), h i (H-1) (by tauto)]
  · simp only [h (W-1) i (by tauto), h 0 i (by tauto)]

def H0 (w0 w1 h0 h1 x y : ℕ) : Prop := 1 ≤ x ∧ x ≤ w0 ∧ 1 ≤ y ∧ y ≤ h0
def H1 (w0 w1 h0 h1 x y : ℕ) : Prop := w0 + 2 ≤ x ∧ x ≤ w0 + w1 + 1 ∧ 1 ≤ y ∧ y ≤ h0
def H2 (w0 w1 h0 h1 x y : ℕ) : Prop := w0 + 2 ≤ x ∧ x ≤ w0 + w1 + 1 ∧ h0 + 2 ≤ y ∧ y ≤ h0 + h1 + 1
def H3 (w0 w1 h0 h1 x y : ℕ) : Prop := 1 ≤ x ∧ x ≤ w0 ∧ h0 + 2 ≤ y ∧ y ≤ h0 + h1 + 1

def R02 (w0 w1 h0 h1 : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y, ((x, y) ∈ U ∧ ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) ∨
    ((x, y) ∉ U ∧ ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y)

def Alt1 (w0 w1 h0 h1 : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∃ U0 U2 : Finset (ℕ × ℕ), U0 ⊆ U ∧ U2 ⊆ U ∧
    (∀ x y, H0 w0 w1 h0 h1 x y → (x, y) ∈ U0) ∧ (∀ x y, H2 w0 w1 h0 h1 x y → (x, y) ∉ U0) ∧
    (∀ x y, H2 w0 w1 h0 h1 x y → (x, y) ∈ U2) ∧ (∀ x y, H0 w0 w1 h0 h1 x y → (x, y) ∉ U2) ∧
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign U0 + ch (w0 + w1 + 3) (h0 + h1 + 3) sign U2 ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) sign U

def Alt2 (w0 w1 h0 h1 : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∃ W1 W3 : Finset (ℕ × ℕ), U ⊆ W1 ∧ U ⊆ W3 ∧
    (∀ x y, (x, y) ∈ W1 → x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) ∧
    (∀ x y, (x, y) ∈ W3 → x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) ∧
    (∀ x y, H1 w0 w1 h0 h1 x y → (x, y) ∈ W1) ∧ (∀ x y, H3 w0 w1 h0 h1 x y → (x, y) ∉ W1) ∧
    (∀ x y, H3 w0 w1 h0 h1 x y → (x, y) ∈ W3) ∧ (∀ x y, H1 w0 w1 h0 h1 x y → (x, y) ∉ W3) ∧
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign W1 + ch (w0 + w1 + 3) (h0 + h1 + 3) sign W3 ≤
      ch (w0 + w1 + 3) (h0 + h1 + 3) sign U + tot (w0 + w1 + 3) (h0 + h1 + 3) sign

theorem alt1_of (w0 w1 h0 h1 : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (X : ℕ × ℕ → Prop) [DecidablePred X] (P : ℕ → ℕ → Prop)
    (hsub : U' ⊆ U) (hch : ch (w0 + w1 + 3) (h0 + h1 + 3) sign U' ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) sign U)
    (hP : ∀ x y, (x, y) ∈ U' → P x y)
    (hin0 : ∀ x y, H0 w0 w1 h0 h1 x y → (x, y) ∈ U') (h2 : ∀ x y, H2 w0 w1 h0 h1 x y → (x, y) ∈ U')
    (hX0 : ∀ x y, H0 w0 w1 h0 h1 x y → X (x, y)) (hX2 : ∀ x y, H2 w0 w1 h0 h1 x y → ¬ X (x, y))
    (hh : ∀ x y, P x y → P (x + 1) y → (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, P x y → P x (y + 1) → (X (x, y) ↔ X (x, y + 1))) : Alt1 w0 w1 h0 h1 sign U := by
  refine ⟨U'.filter X, U'.filter (fun v => ¬ X v), (filter_subset _ _).trans hsub,
    (filter_subset _ _).trans hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact mem_filter.2 ⟨hin0 x y h, hX0 x y h⟩
  · intro x y h hm; exact hX2 x y h (mem_filter.1 hm).2
  · intro x y h; exact mem_filter.2 ⟨h2 x y h, hX2 x y h⟩
  · intro x y h hm; exact (mem_filter.1 hm).2 (hX0 x y h)
  · exact (F1 _ _ sign U' X (fun x y a b => hh x y (hP _ _ a) (hP _ _ b))
      (fun x y a b => hv x y (hP _ _ a) (hP _ _ b))).trans hch

theorem alt2_of (w0 w1 h0 h1 : ℕ) (sign : Fin 4 → ℕ → ℤ) (U U' : Finset (ℕ × ℕ))
    (X : ℕ × ℕ → Prop) [DecidablePred X] (P : ℕ → ℕ → Prop)
    (hsub : U ⊆ U') (hch : ch (w0 + w1 + 3) (h0 + h1 + 3) sign U' ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) sign U)
    (hb : ∀ x y, (x, y) ∈ U' → x < w0 + w1 + 3 ∧ y < h0 + h1 + 3)
    (hP : ∀ x y, (x, y) ∉ U' → P x y)
    (hout1 : ∀ x y, H1 w0 w1 h0 h1 x y → (x, y) ∉ U') (h3 : ∀ x y, H3 w0 w1 h0 h1 x y → (x, y) ∉ U')
    (hX1 : ∀ x y, H1 w0 w1 h0 h1 x y → X (x, y)) (hX3 : ∀ x y, H3 w0 w1 h0 h1 x y → ¬ X (x, y))
    (hh : ∀ x y, x + 1 < w0 + w1 + 3 → y < h0 + h1 + 3 → P x y → P (x + 1) y →
      (X (x, y) ↔ X (x + 1, y)))
    (hv : ∀ x y, x < w0 + w1 + 3 → y + 1 < h0 + h1 + 3 → P x y → P x (y + 1) →
      (X (x, y) ↔ X (x, y + 1))) : Alt2 w0 w1 h0 h1 sign U := by
  refine ⟨U' ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter X,
    U' ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (fun v => ¬ X v),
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
    · exact hout1 x y h hm
    · exact (mem_filter.1 hm).2 (hX1 x y h)
  · have := F2 (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) sign U' X (fun x y a b c d => hh x y a b (hP _ _ c) (hP _ _ d))
      (fun x y a b c d => hv x y a b (hP _ _ c) (hP _ _ d))
    linarith

theorem caseG (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hc : (w0 + 1, h0 + 1) ∉ U) (hMl : (0, h0 + 1) ∉ U) (hMr : (w0 + w1 + 2, h0 + 1) ∉ U) :
    Alt1 w0 w1 h0 h1 sign U := by
  apply alt1_of w0 w1 h0 h1 sign U U (fun v => v.2 ≤ h0 ∨ (v.2 = h0 + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ w0))
    (fun x y => ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + 1) ∧ ¬ (x = 0 ∧ y = h0 + 1) ∧
      ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1) ∧ x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) (Subset.refl _) le_rfl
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

theorem caseG' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hc : (w0 + 1, h0 + 1) ∉ U) (hMb : (w0 + 1, 0) ∉ U) (hMt : (w0 + 1, h0 + h1 + 2) ∉ U) :
    Alt1 w0 w1 h0 h1 sign U := by
  apply alt1_of w0 w1 h0 h1 sign U U (fun v => v.1 ≤ w0 ∨ (v.1 = w0 + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ h0))
    (fun x y => ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + 1) ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
      ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2) ∧ x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) (Subset.refl _) le_rfl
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

theorem caseD (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hc : (w0 + 1, h0 + 1) ∈ U) (hMb : (w0 + 1, 0) ∈ U) (hMt : (w0 + 1, h0 + h1 + 2) ∈ U) :
    Alt2 w0 w1 h0 h1 sign U := by
  apply alt2_of w0 w1 h0 h1 sign U U (fun v => w0 + 2 ≤ v.1 ∨ (v.1 = w0 + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ h0))
    (fun x y => ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + 1) ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
      ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2)) (Subset.refl _) le_rfl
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

theorem caseD' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hc : (w0 + 1, h0 + 1) ∈ U) (hMr : (w0 + w1 + 2, h0 + 1) ∈ U) (hMl : (0, h0 + 1) ∈ U) :
    Alt2 w0 w1 h0 h1 sign U := by
  apply alt2_of w0 w1 h0 h1 sign U U (fun v => v.2 ≤ h0 ∨ (v.2 = h0 + 1 ∧ w0 + 2 ≤ v.1 ∧ v.1 ≤ w0 + w1 + 1))
    (fun x y => ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + 1) ∧
      ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1) ∧ ¬ (x = 0 ∧ y = h0 + 1)) (Subset.refl _) le_rfl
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

abbrev Zb (w0 w1 h0 h1 : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = w0 + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ h0 + 1) ∨ (v.2 = h0 + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ w0 + 1)
abbrev Zb' (w0 w1 h0 h1 : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = w0 + 1 ∧ h0 + 1 ≤ v.2 ∧ v.2 ≤ h0 + h1 + 1) ∨ (v.2 = h0 + 1 ∧ w0 + 1 ≤ v.1 ∧ v.1 ≤ w0 + w1 + 1)
abbrev Za (w0 w1 h0 h1 : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = w0 + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ h0 + 1) ∨ (v.2 = h0 + 1 ∧ w0 + 1 ≤ v.1 ∧ v.1 ≤ w0 + w1 + 1)
abbrev Za' (w0 w1 h0 h1 : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = w0 + 1 ∧ h0 + 1 ≤ v.2 ∧ v.2 ≤ h0 + h1 + 1) ∨ (v.2 = h0 + 1 ∧ 1 ≤ v.1 ∧ v.1 ≤ w0 + 1)

theorem modB (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMb : (w0 + 1, 0) ∉ U) (hMl : (0, h0 + 1) ∉ U) :
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign (U.filter (fun v => ¬ Zb w0 w1 h0 h1 v)) ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
      ¬ (x = 0 ∧ y = h0 + 1)) ∨ ((x, y) ∉ U ∧ ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | h
    · exact Or.inl ⟨h, a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hMb h,
        by rintro ⟨rfl, rfl⟩; exact hMl h⟩
    · exact Or.inr h
  simp only [H0, H1, H2, H3] at d
  have hs : sg (w0 + w1 + 3) (h0 + h1 + 3) sign (U.filter (fun v => ¬ Zb w0 w1 h0 h1 v)) = sg (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
    refine sg_congr _ _ sign U _ ?_
    intro x y h
    simp only [mem_filter]; simp only [Zb]
    constructor
    · exact fun h => h.1
    · intro h'; refine ⟨h', ?_⟩; omega
  have hb : bd (w0 + w1 + 3) (h0 + h1 + 3) (U.filter (fun v => ¬ Zb w0 w1 h0 h1 v)) ≤ bd (w0 + w1 + 3) (h0 + h1 + 3) U := by
    apply pot (w0 + w1 + 3) (h0 + h1 + 3) U _
      (fun x y => if y = h0 + 1 ∧ x ≤ w0 + 1 then ind ((x, y) ∈ U)
        else if x = w0 + 1 ∧ 1 ≤ y ∧ y ≤ h0 then - ind ((x, y) ∈ U) else 0)
      (fun x y => if x = w0 + 1 ∧ y ≤ h0 + 1 then ind ((x, y) ∈ U)
        else if y = h0 + 1 ∧ 1 ≤ x ∧ x ≤ w0 then - ind ((x, y) ∈ U) else 0)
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
        rcases d (w0 + w1 + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (h0 + h1 + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modB' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMr : (w0 + w1 + 2, h0 + 1) ∉ U) (hMt : (w0 + 1, h0 + h1 + 2) ∉ U) :
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign (U.filter (fun v => ¬ Zb' w0 w1 h0 h1 v)) ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1) ∧
      ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2)) ∨ ((x, y) ∉ U ∧ ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | h
    · exact Or.inl ⟨h, a.1, a.2.1, by rintro ⟨rfl, rfl⟩; exact hMr h,
        by rintro ⟨rfl, rfl⟩; exact hMt h⟩
    · exact Or.inr h
  simp only [H0, H1, H2, H3] at d
  have hs : sg (w0 + w1 + 3) (h0 + h1 + 3) sign (U.filter (fun v => ¬ Zb' w0 w1 h0 h1 v)) = sg (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
    refine sg_congr _ _ sign U _ ?_
    intro x y h
    simp only [mem_filter]; simp only [Zb']
    constructor
    · exact fun h => h.1
    · intro h'; refine ⟨h', ?_⟩; omega
  have hb : bd (w0 + w1 + 3) (h0 + h1 + 3) (U.filter (fun v => ¬ Zb' w0 w1 h0 h1 v)) ≤ bd (w0 + w1 + 3) (h0 + h1 + 3) U := by
    apply pot (w0 + w1 + 3) (h0 + h1 + 3) U _
      (fun x y => if y = h0 + 1 ∧ w0 + 1 ≤ x then - ind ((x, y) ∈ U)
        else if x = w0 + 1 ∧ h0 + 2 ≤ y ∧ y ≤ h0 + h1 + 1 then ind ((x, y) ∈ U) else 0)
      (fun x y => if x = w0 + 1 ∧ h0 + 1 ≤ y then - ind ((x, y) ∈ U)
        else if y = h0 + 1 ∧ w0 + 2 ≤ x ∧ x ≤ w0 + w1 + 1 then ind ((x, y) ∈ U) else 0)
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
        rcases d (w0 + w1 + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (h0 + h1 + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, ↓reduceIte] <;> (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modA (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMb : (w0 + 1, 0) ∈ U) (hMr : (w0 + w1 + 2, h0 + 1) ∈ U) :
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za w0 w1 h0 h1)) ≤
      ch (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y) ∨
      ((x, y) ∉ U ∧ ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
        ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1)) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | ⟨h, a⟩
    · exact Or.inl ⟨h, a.1, a.2.1⟩
    · exact Or.inr ⟨h, a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hMb,
        by rintro ⟨rfl, rfl⟩; exact h hMr⟩
  simp only [H0, H1, H2, H3] at d
  have hs : sg (w0 + w1 + 3) (h0 + h1 + 3) sign (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za w0 w1 h0 h1)) =
      sg (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
    refine sg_congr _ _ sign U _ ?_
    intro x y h
    simp only [mem_union, mem_filter, mem_product, mem_range]; simp only [Za]
    constructor
    · rintro (h' | h')
      · exact h'
      · exfalso; omega
    · exact fun h' => Or.inl h'
  have hb : bd (w0 + w1 + 3) (h0 + h1 + 3) (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za w0 w1 h0 h1)) ≤
      bd (w0 + w1 + 3) (h0 + h1 + 3) U := by
    apply pot (w0 + w1 + 3) (h0 + h1 + 3) U _
      (fun x y => if y = h0 + 1 ∧ w0 + 1 ≤ x then - ind ((x, y) ∉ U)
        else if x = w0 + 1 ∧ 1 ≤ y ∧ y ≤ h0 then ind ((x, y) ∉ U) else 0)
      (fun x y => if x = w0 + 1 ∧ y ≤ h0 + 1 then ind ((x, y) ∉ U)
        else if y = h0 + 1 ∧ w0 + 2 ≤ x ∧ x ≤ w0 + w1 + 1 then - ind ((x, y) ∉ U) else 0)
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
        rcases d (w0 + w1 + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (h0 + h1 + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem modA' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMt : (w0 + 1, h0 + h1 + 2) ∈ U) (hMl : (0, h0 + 1) ∈ U) :
    ch (w0 + w1 + 3) (h0 + h1 + 3) sign (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za' w0 w1 h0 h1)) ≤
      ch (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
  have d : ∀ x y, ((x, y) ∈ U ∧ ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y) ∨
      ((x, y) ∉ U ∧ ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2) ∧
        ¬ (x = 0 ∧ y = h0 + 1)) := by
    intro x y
    rcases hR x y with ⟨h, a⟩ | ⟨h, a⟩
    · exact Or.inl ⟨h, a.1, a.2.1⟩
    · exact Or.inr ⟨h, a.1, a.2, by rintro ⟨rfl, rfl⟩; exact h hMt,
        by rintro ⟨rfl, rfl⟩; exact h hMl⟩
  simp only [H0, H1, H2, H3] at d
  have hs : sg (w0 + w1 + 3) (h0 + h1 + 3) sign (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za' w0 w1 h0 h1)) =
      sg (w0 + w1 + 3) (h0 + h1 + 3) sign U := by
    refine sg_congr _ _ sign U _ ?_
    intro x y h
    simp only [mem_union, mem_filter, mem_product, mem_range]; simp only [Za']
    constructor
    · rintro (h' | h')
      · exact h'
      · exfalso; omega
    · exact fun h' => Or.inl h'
  have hb : bd (w0 + w1 + 3) (h0 + h1 + 3) (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za' w0 w1 h0 h1)) ≤
      bd (w0 + w1 + 3) (h0 + h1 + 3) U := by
    apply pot (w0 + w1 + 3) (h0 + h1 + 3) U _
      (fun x y => if y = h0 + 1 ∧ x ≤ w0 + 1 then ind ((x, y) ∉ U)
        else if x = w0 + 1 ∧ h0 + 2 ≤ y ∧ y ≤ h0 + h1 + 1 then - ind ((x, y) ∉ U) else 0)
      (fun x y => if x = w0 + 1 ∧ h0 + 1 ≤ y then - ind ((x, y) ∉ U)
        else if y = h0 + 1 ∧ 1 ≤ x ∧ x ≤ w0 then ind ((x, y) ∉ U) else 0)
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
        rcases d (w0 + w1 + 3 - 1) y with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
    · intro x hx
      rcases d x 0 with ⟨ha, ta⟩ | ⟨ha, ta⟩ <;>
        rcases d x (h0 + h1 + 3 - 1) with ⟨hb, tb⟩ | ⟨hb, tb⟩ <;>
        simp only [ind, ha, hb, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
        (try split_ifs) <;> (first | omega | simp_all)
  unfold ch
  linarith

theorem caseB (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMb : (w0 + 1, 0) ∉ U) (hMl : (0, h0 + 1) ∉ U) : Alt1 w0 w1 h0 h1 sign U := by
  apply alt1_of w0 w1 h0 h1 sign U (U.filter (fun v => ¬ Zb w0 w1 h0 h1 v)) (fun v => v.1 ≤ w0 ∧ v.2 ≤ h0)
    (fun x y => ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ Zb w0 w1 h0 h1 (x, y) ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
      ¬ (x = 0 ∧ y = h0 + 1) ∧ x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) (filter_subset _ _)
    (modB w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hMb hMl)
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

theorem caseB' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMr : (w0 + w1 + 2, h0 + 1) ∉ U) (hMt : (w0 + 1, h0 + h1 + 2) ∉ U) : Alt1 w0 w1 h0 h1 sign U := by
  apply alt1_of w0 w1 h0 h1 sign U (U.filter (fun v => ¬ Zb' w0 w1 h0 h1 v)) (fun v => ¬ (w0 + 2 ≤ v.1 ∧ h0 + 2 ≤ v.2))
    (fun x y => ¬ H1 w0 w1 h0 h1 x y ∧ ¬ H3 w0 w1 h0 h1 x y ∧ ¬ Zb' w0 w1 h0 h1 (x, y) ∧ ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1) ∧
      ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2) ∧ x < w0 + w1 + 3 ∧ y < h0 + h1 + 3) (filter_subset _ _)
    (modB' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hMr hMt)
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

theorem caseA (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMb : (w0 + 1, 0) ∈ U) (hMr : (w0 + w1 + 2, h0 + 1) ∈ U) : Alt2 w0 w1 h0 h1 sign U := by
  apply alt2_of w0 w1 h0 h1 sign U (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za w0 w1 h0 h1))
    (fun v => w0 + 2 ≤ v.1 ∧ v.2 ≤ h0)
    (fun x y => ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = 0) ∧
      ¬ (x = w0 + w1 + 2 ∧ y = h0 + 1) ∧ ¬ (x < w0 + w1 + 3 ∧ y < h0 + h1 + 3 ∧ Za w0 w1 h0 h1 (x, y))) subset_union_left
    (modA w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hMb hMr)
  · intro x y h
    rcases mem_union.1 h with h | h
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact ⟨a.2.2.1, a.2.2.2⟩
      · exact absurd h h'
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    have hmU : (x, y) ∉ U := fun h' => h (mem_union.2 (Or.inl h'))
    have h2 : (x, y) ∉ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za w0 w1 h0 h1) :=
      fun h' => h (mem_union.2 (Or.inr h'))
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' hmU
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact hmU hMb, by rintro ⟨rfl, rfl⟩; exact hmU hMr,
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

theorem caseA' (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U)
    (hMt : (w0 + 1, h0 + h1 + 2) ∈ U) (hMl : (0, h0 + 1) ∈ U) : Alt2 w0 w1 h0 h1 sign U := by
  apply alt2_of w0 w1 h0 h1 sign U (U ∪ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za' w0 w1 h0 h1))
    (fun v => ¬ (v.1 ≤ w0 ∧ h0 + 2 ≤ v.2))
    (fun x y => ¬ H0 w0 w1 h0 h1 x y ∧ ¬ H2 w0 w1 h0 h1 x y ∧ ¬ (x = w0 + 1 ∧ y = h0 + h1 + 2) ∧
      ¬ (x = 0 ∧ y = h0 + 1) ∧ ¬ (x < w0 + w1 + 3 ∧ y < h0 + h1 + 3 ∧ Za' w0 w1 h0 h1 (x, y))) subset_union_left
    (modA' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hMt hMl)
  · intro x y h
    rcases mem_union.1 h with h | h
    · rcases hR x y with ⟨_, a⟩ | ⟨h', _⟩
      · exact ⟨a.2.2.1, a.2.2.2⟩
      · exact absurd h h'
    · have := mem_product.1 (mem_filter.1 h).1
      exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩
  · intro x y h
    have hmU : (x, y) ∉ U := fun h' => h (mem_union.2 (Or.inl h'))
    have h2 : (x, y) ∉ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)).filter (Za' w0 w1 h0 h1) :=
      fun h' => h (mem_union.2 (Or.inr h'))
    rcases hR x y with ⟨h', _⟩ | ⟨_, a⟩
    · exact absurd h' hmU
    · exact ⟨a.1, a.2, by rintro ⟨rfl, rfl⟩; exact hmU hMt, by rintro ⟨rfl, rfl⟩; exact hmU hMl,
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

theorem dich02 (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hR : R02 w0 w1 h0 h1 U) :
    Alt1 w0 w1 h0 h1 sign U ∨ Alt2 w0 w1 h0 h1 sign U := by
  by_cases hb : (w0 + 1, 0) ∈ U <;> by_cases hr : (w0 + w1 + 2, h0 + 1) ∈ U <;>
    by_cases ht : (w0 + 1, h0 + h1 + 2) ∈ U <;> by_cases hl' : (0, h0 + 1) ∈ U <;>
    by_cases hc : (w0 + 1, h0 + 1) ∈ U <;>
    first
    | exact Or.inr (caseA w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hb hr)
    | exact Or.inr (caseA' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR ht hl')
    | exact Or.inl (caseB w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hb hl')
    | exact Or.inl (caseB' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hr ht)
    | exact Or.inl (caseG w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hc hl' hr)
    | exact Or.inl (caseG' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hc hb ht)
    | exact Or.inr (caseD w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hc hb ht)
    | exact Or.inr (caseD' w0 w1 h0 h1 hw0 hw1 hh0 hh1 sign U hR hc hr hl')

theorem inC (w0 w1 h0 h1 x y : ℕ) (hx : x < w0 + w1 + 3) (hy : y < h0 + h1 + 3) :
    (x, y) ∈ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) :=
  mem_product.2 ⟨mem_range.2 hx, mem_range.2 hy⟩

theorem inC0 (w0 w1 h0 h1 x y : ℕ) (h : H0 w0 w1 h0 h1 x y) : (x, y) ∈ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) := by
  simp only [H0] at h; exact inC w0 w1 h0 h1 x y (by omega) (by omega)
theorem inC1 (w0 w1 h0 h1 x y : ℕ) (h : H1 w0 w1 h0 h1 x y) : (x, y) ∈ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) := by
  simp only [H1] at h; exact inC w0 w1 h0 h1 x y (by omega) (by omega)
theorem inC2 (w0 w1 h0 h1 x y : ℕ) (h : H2 w0 w1 h0 h1 x y) : (x, y) ∈ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) := by
  simp only [H2] at h; exact inC w0 w1 h0 h1 x y (by omega) (by omega)
theorem inC3 (w0 w1 h0 h1 x y : ℕ) (h : H3 w0 w1 h0 h1 x y) : (x, y) ∈ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) := by
  simp only [H3] at h; exact inC w0 w1 h0 h1 x y (by omega) (by omega)

theorem bC (w0 w1 h0 h1 : ℕ) (W : Finset (ℕ × ℕ)) (x y : ℕ)
    (h : (x, y) ∈ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ W) : x < w0 + w1 + 3 ∧ y < h0 + h1 + 3 := by
  have := mem_product.1 (mem_sdiff.1 h).1
  exact ⟨mem_range.1 this.1, mem_range.1 this.2⟩

theorem tot_neg (W H : ℕ) (s : Fin 4 → ℕ → ℤ) : tot W H (fun e i => -s e i) = -tot W H s := by
  simp only [tot, neg_add_rev, sum_add_distrib, sum_neg_distrib]
  ring

theorem reg_mk (w0 w1 h0 h1 : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ))
    (hb : ∀ x y, (x, y) ∈ U → x < w0 + w1 + 3 ∧ y < h0 + h1 + 3)
    (h : ∀ x y, (H0 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((0, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H1 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((1, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H2 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((1, 1) : Fin 2 × Fin 2) ∈ S)) ∧
      (H3 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((0, 1) : Fin 2 × Fin 2) ∈ S))) : Rg 1 w0 w1 h0 h1 S U := by
  constructor
  · rintro ⟨x,y⟩ hU
    simpa using hb x y hU
  · rintro ⟨i,j⟩ x y
    fin_cases i <;> fin_cases j <;> simp [off, wid] <;> intro hx hx' hy hy'
    all_goals first
      | exact (h x y).1 (by unfold H0; omega)
      | exact (h x y).2.1 (by unfold H1; omega)
      | exact (h x y).2.2.1 (by unfold H2; omega)
      | exact (h x y).2.2.2 (by unfold H3; omega)

theorem reg_el (w0 w1 h0 h1 : ℕ) (S : Finset (Fin 2 × Fin 2)) (U : Finset (ℕ × ℕ)) (hR : Rg 1 w0 w1 h0 h1 S U) (x y : ℕ) :
    (H0 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((0, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H1 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((1, 0) : Fin 2 × Fin 2) ∈ S)) ∧
      (H2 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((1, 1) : Fin 2 × Fin 2) ∈ S)) ∧
      (H3 w0 w1 h0 h1 x y → ((x, y) ∈ U ↔ ((0, 1) : Fin 2 × Fin 2) ∈ S)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    unfold H0 at h
    apply hR.2 (0,0) <;> simp [off,wid] <;> omega
  · intro h
    unfold H1 at h
    apply hR.2 (1,0) <;> simp [off,wid] <;> omega
  · intro h
    unfold H2 at h
    apply hR.2 (1,1) <;> simp [off,wid] <;> omega
  · intro h
    unfold H3 at h
    apply hR.2 (0,1) <;> simp [off,wid] <;> omega
theorem diag02 (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1)
    (s : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hU : Rg 1 w0 w1 h0 h1 {(0,0),(1,1)} U) :
    (∃ A B, Rg 1 w0 w1 h0 h1 {(0,0)} A ∧ Rg 1 w0 w1 h0 h1 {(1,1)} B ∧
      ch (w0+w1+3) (h0+h1+3) s A + ch (w0+w1+3) (h0+h1+3) s B ≤ ch (w0+w1+3) (h0+h1+3) s U) ∨
    (∃ A B, Rg 1 w0 w1 h0 h1 {(0,0),(1,0),(1,1)} A ∧ Rg 1 w0 w1 h0 h1 {(0,0),(1,1),(0,1)} B ∧
      ch (w0+w1+3) (h0+h1+3) s A + ch (w0+w1+3) (h0+h1+3) s B ≤
        ch (w0+w1+3) (h0+h1+3) s U + tot (w0+w1+3) (h0+h1+3) s) := by
  have bounds (x y : ℕ) (hm : (x,y) ∈ U) : x < w0+w1+3 ∧ y < h0+h1+3 := by
    simpa using hU.1 hm
  have eU := reg_el w0 w1 h0 h1 _ U hU
  have in0 : ∀ x y, H0 w0 w1 h0 h1 x y → (x, y) ∈ U := fun x y h => ((eU x y).1 h).2 (by decide)
  have out1 : ∀ x y, H1 w0 w1 h0 h1 x y → (x, y) ∉ U :=
    fun x y h hm => absurd (((eU x y).2.1 h).1 hm) (by decide)
  have in2 : ∀ x y, H2 w0 w1 h0 h1 x y → (x, y) ∈ U := fun x y h => ((eU x y).2.2.1 h).2 (by decide)
  have out3 : ∀ x y, H3 w0 w1 h0 h1 x y → (x, y) ∉ U :=
    fun x y h hm => absurd (((eU x y).2.2.2 h).1 hm) (by decide)
  have hR : R02 w0 w1 h0 h1 U := by
    intro x y
    by_cases h : (x, y) ∈ U
    · exact Or.inl ⟨h, fun h1 => out1 x y h1 h, fun h3 => out3 x y h3 h, bounds x y h⟩
    · exact Or.inr ⟨h, fun h0 => h (in0 x y h0), fun h2 => h (in2 x y h2)⟩
  rcases dich02 w0 w1 h0 h1 hw0 hw1 hh0 hh1 s U hR with
    ⟨U0, U2, hs0, hs2, h00, h02, h22, h20, hle⟩ | ⟨W1, W3, hs1, hs3, hb1, hb3, h11, h13, h33, h31, hle⟩
  · left
    have r0 : Rg 1 w0 w1 h0 h1 {(0, 0)} U0 := by
      refine reg_mk w0 w1 h0 h1 _ U0 (fun x y h => bounds x y (hs0 h)) (fun x y => ⟨fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_⟩)
      · exact iff_of_true (h00 x y h) (by decide)
      · exact iff_of_false (fun hm => out1 x y h (hs0 hm)) (by decide)
      · exact iff_of_false (h02 x y h) (by decide)
      · exact iff_of_false (fun hm => out3 x y h (hs0 hm)) (by decide)
    have r2 : Rg 1 w0 w1 h0 h1 {(1, 1)} U2 := by
      refine reg_mk w0 w1 h0 h1 _ U2 (fun x y h => bounds x y (hs2 h)) (fun x y => ⟨fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_⟩)
      · exact iff_of_false (h20 x y h) (by decide)
      · exact iff_of_false (fun hm => out1 x y h (hs2 hm)) (by decide)
      · exact iff_of_true (h22 x y h) (by decide)
      · exact iff_of_false (fun hm => out3 x y h (hs2 hm)) (by decide)
    exact ⟨U0, U2, r0, r2, by linarith⟩
  · right
    have r1 : Rg 1 w0 w1 h0 h1 {(0, 0), (1, 0), (1, 1)} W1 := by
      refine reg_mk w0 w1 h0 h1 _ W1 hb1 (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_true (hs1 (in0 x y h)) (by decide)
      · exact iff_of_true (h11 x y h) (by decide)
      · exact iff_of_true (hs1 (in2 x y h)) (by decide)
      · exact iff_of_false (h13 x y h) (by decide)
    have r3 : Rg 1 w0 w1 h0 h1 {(0, 0), (1, 1), (0, 1)} W3 := by
      refine reg_mk w0 w1 h0 h1 _ W3 hb3 (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_true (hs3 (in0 x y h)) (by decide)
      · exact iff_of_false (h31 x y h) (by decide)
      · exact iff_of_true (hs3 (in2 x y h)) (by decide)
      · exact iff_of_true (h33 x y h) (by decide)
    exact ⟨W1, W3, r1, r3, by linarith⟩

theorem diag13 (w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1)
    (s : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hU : Rg 1 w0 w1 h0 h1 {(1,0),(0,1)} U) :
    (∃ A B, Rg 1 w0 w1 h0 h1 {(1,0)} A ∧ Rg 1 w0 w1 h0 h1 {(0,1)} B ∧
      ch (w0+w1+3) (h0+h1+3) s A + ch (w0+w1+3) (h0+h1+3) s B ≤ ch (w0+w1+3) (h0+h1+3) s U) ∨
    (∃ A B, Rg 1 w0 w1 h0 h1 {(0,0),(1,0),(0,1)} A ∧ Rg 1 w0 w1 h0 h1 {(1,0),(1,1),(0,1)} B ∧
      ch (w0+w1+3) (h0+h1+3) s A + ch (w0+w1+3) (h0+h1+3) s B ≤
        ch (w0+w1+3) (h0+h1+3) s U + tot (w0+w1+3) (h0+h1+3) s) := by
  have bounds (x y : ℕ) (hm : (x,y) ∈ U) : x < w0+w1+3 ∧ y < h0+h1+3 := by
    simpa using hU.1 hm
  have eU := reg_el w0 w1 h0 h1 _ U hU
  have out0 : ∀ x y, H0 w0 w1 h0 h1 x y → (x, y) ∉ U :=
    fun x y h hm => absurd (((eU x y).1 h).1 hm) (by decide)
  have in1 : ∀ x y, H1 w0 w1 h0 h1 x y → (x, y) ∈ U := fun x y h => ((eU x y).2.1 h).2 (by decide)
  have out2 : ∀ x y, H2 w0 w1 h0 h1 x y → (x, y) ∉ U :=
    fun x y h hm => absurd (((eU x y).2.2.1 h).1 hm) (by decide)
  have in3 : ∀ x y, H3 w0 w1 h0 h1 x y → (x, y) ∈ U := fun x y h => ((eU x y).2.2.2 h).2 (by decide)
  have hUC : U ⊆ range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3) := by
    rintro ⟨x, y⟩ h
    exact inC w0 w1 h0 h1 x y (bounds x y h).1 (bounds x y h).2
  have hVV : (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \
      ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ U) = U := Finset.sdiff_sdiff_eq_self hUC
  have hcV := comp (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) s ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ U)
  rw [hVV] at hcV
  have hR : R02 w0 w1 h0 h1 ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ U) := by
    intro x y
    by_cases h : (x, y) ∈ (range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ U
    · exact Or.inl ⟨h, fun h1 => (mem_sdiff.1 h).2 (in1 x y h1),
        fun h3 => (mem_sdiff.1 h).2 (in3 x y h3), bC w0 w1 h0 h1 U x y h⟩
    · exact Or.inr ⟨h, fun hz => h (mem_sdiff.2 ⟨inC0 w0 w1 h0 h1 x y hz, out0 x y hz⟩),
        fun h2 => h (mem_sdiff.2 ⟨inC2 w0 w1 h0 h1 x y h2, out2 x y h2⟩)⟩
  rcases dich02 w0 w1 h0 h1 hw0 hw1 hh0 hh1 (fun e i => - s e i) _ hR with
    ⟨V0, V2, hs0, hs2, h00, h02, h22, h20, hle⟩ | ⟨W1, W3, hs1, hs3, hb1, hb3, h11, h13, h33, h31, hle⟩
  · right
    have c0 := comp (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) s V0
    have c2 := comp (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) s V2
    have r0 : Rg 1 w0 w1 h0 h1 {(1, 0), (1, 1), (0, 1)} ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ V0) := by
      refine reg_mk w0 w1 h0 h1 _ _ (bC w0 w1 h0 h1 V0) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h00 x y h)) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC1 w0 w1 h0 h1 x y h,
          fun hm => (mem_sdiff.1 (hs0 hm)).2 (in1 x y h)⟩) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC2 w0 w1 h0 h1 x y h, h02 x y h⟩) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC3 w0 w1 h0 h1 x y h,
          fun hm => (mem_sdiff.1 (hs0 hm)).2 (in3 x y h)⟩) (by decide)
    have r2 : Rg 1 w0 w1 h0 h1 {(0, 0), (1, 0), (0, 1)} ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ V2) := by
      refine reg_mk w0 w1 h0 h1 _ _ (bC w0 w1 h0 h1 V2) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_true (mem_sdiff.2 ⟨inC0 w0 w1 h0 h1 x y h, h20 x y h⟩) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC1 w0 w1 h0 h1 x y h,
          fun hm => (mem_sdiff.1 (hs2 hm)).2 (in1 x y h)⟩) (by decide)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h22 x y h)) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC3 w0 w1 h0 h1 x y h,
          fun hm => (mem_sdiff.1 (hs2 hm)).2 (in3 x y h)⟩) (by decide)
    exact ⟨_, _, r2, r0, by linarith⟩
  · left
    have c1 := comp (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) s W1
    have c3 := comp (w0 + w1 + 3) (h0 + h1 + 3) (by omega) (by omega) s W3
    have tn := tot_neg (w0 + w1 + 3) (h0 + h1 + 3) s
    have r1 : Rg 1 w0 w1 h0 h1 {(0, 1)} ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ W1) := by
      refine reg_mk w0 w1 h0 h1 _ _ (bC w0 w1 h0 h1 W1) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
          (hs1 (mem_sdiff.2 ⟨inC0 w0 w1 h0 h1 x y h, out0 x y h⟩))) (by decide)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h11 x y h)) (by decide)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
          (hs1 (mem_sdiff.2 ⟨inC2 w0 w1 h0 h1 x y h, out2 x y h⟩))) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC3 w0 w1 h0 h1 x y h, h13 x y h⟩) (by decide)
    have r3 : Rg 1 w0 w1 h0 h1 {(1, 0)} ((range (w0 + w1 + 3) ×ˢ range (h0 + h1 + 3)) \ W3) := by
      refine reg_mk w0 w1 h0 h1 _ _ (bC w0 w1 h0 h1 W3) (fun x y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
          (hs3 (mem_sdiff.2 ⟨inC0 w0 w1 h0 h1 x y h, out0 x y h⟩))) (by decide)
      · exact iff_of_true (mem_sdiff.2 ⟨inC1 w0 w1 h0 h1 x y h, h31 x y h⟩) (by decide)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2
          (hs3 (mem_sdiff.2 ⟨inC2 w0 w1 h0 h1 x y h, out2 x y h⟩))) (by decide)
      · exact iff_of_false (fun hm => (mem_sdiff.1 hm).2 (h33 x y h)) (by decide)
    exact ⟨_, _, r3, r1, by linarith⟩

end
end PEqualNP.Outside.L_lib_2267

namespace PEqualNP.Outside.L_lib_2267
open Finset
open scoped Classical

noncomputable def stp (u v : Fin 3) : ℤ :=
  @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1)
noncomputable def ddx (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x + 1) y)
noncomputable def ddy (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y + 1))
noncomputable def arnd (f : ℕ → ℕ → Fin 3) (x y a b : ℕ) : ℤ :=
  (∑ i ∈ range a, (ddx f (x + i) y - ddx f (x + i) (y + b))) +
  ∑ j ∈ range b, (ddy f (x + a) (y + j) - ddy f x (y + j))

noncomputable def rs (f : ℕ → ℕ → Fin 3) (M N : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  if e = 0 then ddx f i 0 else if e = 1 then ddy f M i else if e = 2 then -ddx f i N else -ddy f 0 i

theorem rs0 (f : ℕ → ℕ → Fin 3) (M N i : ℕ) : rs f M N 0 i = ddx f i 0 := by simp [rs]
theorem rs1 (f : ℕ → ℕ → Fin 3) (M N i : ℕ) : rs f M N 1 i = ddy f M i := by simp [rs]
theorem rs2 (f : ℕ → ℕ → Fin 3) (M N i : ℕ) : rs f M N 2 i = -ddx f i N := by simp [rs]
theorem rs3 (f : ℕ → ℕ → Fin 3) (M N i : ℕ) : rs f M N 3 i = -ddy f 0 i := by simp [rs]

theorem stp_pm (u v : Fin 3) : stp u v = 1 ∨ stp u v = -1 := by
  unfold stp; split_ifs <;> simp

theorem rs_pm (f : ℕ → ℕ → Fin 3) (M N : ℕ) (e : Fin 4) (i : ℕ) : rs f M N e i = 1 ∨ rs f M N e i = -1 := by
  unfold rs ddx ddy
  have p := stp_pm
  split_ifs
  · exact p _ _
  · exact p _ _
  · rcases p (f i N) (f (i + 1) N) with h | h <;> simp [h]
  · rcases p (f 0 i) (f 0 (i + 1)) with h | h <;> simp [h]

theorem tot_rs (f : ℕ → ℕ → Fin 3) (M N : ℕ) : tot M N (rs f M N) = arnd f 0 0 M N := by
  unfold tot arnd
  congr 1
  · exact sum_congr rfl fun i _ => by rw [rs0, rs2, Nat.zero_add, Nat.zero_add]; ring
  · exact sum_congr rfl fun i _ => by rw [rs1, rs3, Nat.zero_add, Nat.zero_add]; ring

theorem ch_congr (M N : ℕ) (s t : Fin 4 → ℕ → ℤ)
    (h0 : ∀ i < M, s 0 i = t 0 i) (h2 : ∀ i < M, s 2 i = t 2 i)
    (h1 : ∀ i < N, s 1 i = t 1 i) (h3 : ∀ i < N, s 3 i = t 3 i) (U : Finset (ℕ × ℕ)) :
    ch M N s U = ch M N t U := by
  unfold ch sg
  congr 2
  · exact sum_congr rfl fun i hi => by rw [h0 i (mem_range.1 hi), h2 i (mem_range.1 hi)]
  · exact sum_congr rfl fun i hi => by rw [h1 i (mem_range.1 hi), h3 i (mem_range.1 hi)]

theorem sum_div (k n : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ range (k * n), g (i / k) = (k : ℤ) * ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl (g := fun _ => g n)]
    · simp
    · intro i hi
      rw [mem_range] at hi
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero]

theorem arnd_scale (k W H : ℕ) (hk : 0 < k) (rim f : ℕ → ℕ → Fin 3)
    (hx : ∀ i < k * W, ddx f i 0 = ddx rim (i / k) 0 ∧ ddx f i (k * H) = ddx rim (i / k) H)
    (hy : ∀ j < k * H, ddy f 0 j = ddy rim 0 (j / k) ∧ ddy f (k * W) j = ddy rim W (j / k)) :
    arnd f 0 0 (k * W) (k * H) = (k : ℤ) * arnd rim 0 0 W H := by
  unfold arnd
  rw [mul_add, ← sum_div k W hk, ← sum_div k H hk]
  congr 1
  · exact sum_congr rfl fun i hi => by
      simp only [Nat.zero_add]; rw [(hx i (mem_range.1 hi)).1, (hx i (mem_range.1 hi)).2]
  · exact sum_congr rfl fun i hi => by
      simp only [Nat.zero_add]; rw [(hy i (mem_range.1 hi)).1, (hy i (mem_range.1 hi)).2]

def msh (k w0 w1 h0 h1 x y : ℕ) : Prop :=
  B30.inM k (k * (w0 + 1)) (k * (w0 + 2)) (k * (w0 + w1 + 2)) k (k * (h0 + 1)) (k * (h0 + 2)) (k * (h0 + h1 + 2)) x y

def Leg (k w0 w1 h0 h1 : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ k * (w0 + w1 + 3), ∀ y ≤ k * (h0 + h1 + 3), msh k w0 w1 h0 h1 x y →
    (x < k * (w0 + w1 + 3) → msh k w0 w1 h0 h1 (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < k * (h0 + h1 + 3) → msh k w0 w1 h0 h1 x (y + 1) → f x y ≠ f x (y + 1))

def Circ (k w0 w1 h0 h1 : ℕ) (f : ℕ → ℕ → Fin 3) (z : Fin 2 × Fin 2 → ℤ) : Prop :=
  ∀ a : Fin 2 × Fin 2, arnd f (k * off w0 a.1) (k * off h0 a.2) (k * wid w0 w1 a.1) (k * wid h0 h1 a.2) = 6 * z a

theorem fin2c (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

theorem chEq (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (f0 : ℕ → ℕ → Fin 3) (U : Finset (ℕ × ℕ)) (hU : U ⊆ range M ×ˢ range N) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (∑ x ∈ range M ×ˢ range N,
      ((if x.1 + 1 < M then if x ∈ U ↔ (x.1 + 1, x.2) ∈ U then (0 : ℤ) else 1 else 0) +
        if x.2 + 1 < N then if x ∈ U ↔ (x.1, x.2 + 1) ∈ U then (0 : ℤ) else 1 else 0)) +
    ∑ x ∈ range (M + N),
      ((((if (x, 0) ∈ U then ddx f0 x 0 else 0) + if (M - 1, x) ∈ U then ddy f0 M x else 0) -
        if (x, N - 1) ∈ U then ddx f0 x N else 0) - if (0, x) ∈ U then ddy f0 0 x else 0) =
    ch M N (rs f0 M N) U := by
  have ic : ∀ (p : Prop) (d1 d2 : Decidable p) (a b : ℤ), @ite ℤ p d1 a b = @ite ℤ p d2 a b := by
    intro p d1 d2 a b; congr
  have mU : ∀ i j, (i, j) ∈ U → i < M ∧ j < N := fun i j h =>
    ⟨mem_range.1 (mem_product.1 (hU h)).1, mem_range.1 (mem_product.1 (hU h)).2⟩
  unfold ch
  congr 1
  · unfold bd cr
    refine sum_congr rfl fun v _ => ?_
    congr 1
    · by_cases h : v.1 + 1 < M
      · rw [if_pos h, if_pos h]; exact ic _ _ _ _ _
      · rw [if_neg h, if_neg h]
    · by_cases h : v.2 + 1 < N
      · rw [if_pos h, if_pos h]; exact ic _ _ _ _ _
      · rw [if_neg h, if_neg h]
  · unfold sg
    rw [← B30.sum_range_extend (show M ≤ M + N by omega)
        (fun i => (if (i, 0) ∈ U then rs f0 M N 0 i else 0) + (if (i, N - 1) ∈ U then rs f0 M N 2 i else 0))
        (fun i hi => by
          have a : ∀ j, (i, j) ∉ U := fun j h => by have := mU i j h; omega
          simp [a]),
      ← B30.sum_range_extend (show N ≤ M + N by omega)
        (fun i => (if (M - 1, i) ∈ U then rs f0 M N 1 i else 0) + (if (0, i) ∈ U then rs f0 M N 3 i else 0))
        (fun i hi => by
          have a : ∀ j, (j, i) ∉ U := fun j h => by have := mU j i h; omega
          simp [a]),
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [rs0, rs1, rs2, rs3]
    by_cases a1 : (i, 0) ∈ U <;> by_cases a2 : (M - 1, i) ∈ U <;> by_cases a3 : (i, N - 1) ∈ U <;>
      by_cases a4 : (0, i) ∈ U <;> simp [a1, a2, a3, a4] <;> ring

theorem core2 (k w0 w1 h0 h1 : ℕ) (hk : 0 < k) (hw0 : 2 ≤ w0) (hw1 : 2 ≤ w1) (hh0 : 2 ≤ h0) (hh1 : 2 ≤ h1)
    (f0 : ℕ → ℕ → Fin 3)
    (hx : ∀ i < k * (w0 + w1 + 3), f0 i 0 ≠ f0 (i + 1) 0 ∧ f0 i (k * (h0 + h1 + 3)) ≠ f0 (i + 1) (k * (h0 + h1 + 3)))
    (hy : ∀ i < k * (h0 + h1 + 3), f0 0 i ≠ f0 0 (i + 1) ∧ f0 (k * (w0 + w1 + 3)) i ≠ f0 (k * (w0 + w1 + 3)) (i + 1))
    (z : Fin 2 × Fin 2 → ℤ) :
    (∃ f, Leg k w0 w1 h0 h1 f ∧
      (∀ i ≤ k * (w0 + w1 + 3), f i 0 = f0 i 0 ∧ f i (k * (h0 + h1 + 3)) = f0 i (k * (h0 + h1 + 3))) ∧
      (∀ i ≤ k * (h0 + h1 + 3), f 0 i = f0 0 i ∧ f (k * (w0 + w1 + 3)) i = f0 (k * (w0 + w1 + 3)) i) ∧
      Circ k w0 w1 h0 h1 f z) ↔
    (6 * ∑ a, z a = arnd f0 0 0 (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) ∧
      ∀ S U, Rg k w0 w1 h0 h1 S U → 6 * ∑ a ∈ S, z a ≤
        ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (rs f0 (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3))) U) := by
  have e1 : ∀ n, k * (n + 1) = k * n + k := fun n => by ring
  have e2 : ∀ n, k * (n + 2) = k * n + 2 * k := fun n => by ring
  have e3 : ∀ n, k * (n + 3) = k * n + 3 * k := fun n => by ring
  have ea : ∀ m n, k * (m + n) = k * m + k * n := fun m n => by ring
  have kw0 : 2 ≤ k * w0 := by nlinarith
  have kw1 : 2 ≤ k * w1 := by nlinarith
  have kh0 : 2 ≤ k * h0 := by nlinarith
  have kh1 : 2 ≤ k * h1 := by nlinarith
  have posX : ∀ i : Fin 2, 0 < k * wid w0 w1 i := by
    intro i; rcases fin2c i with h | h <;> subst h <;> simp [wid] <;> omega
  have posY : ∀ i : Fin 2, 0 < k * wid h0 h1 i := by
    intro i; rcases fin2c i with h | h <;> subst h <;> simp [wid] <;> omega
  have geo : ∀ (p q : ℕ) (i : Fin 2),
      (i = 0 ∧ k * off p i = k ∧ k * wid p q i = k * (p + 1) - k) ∨
      (i = 1 ∧ k * off p i = k * (p + 2) ∧ k * wid p q i = k * (p + q + 2) - k * (p + 2)) := by
    intro p q i
    rcases fin2c i with h | h <;> subst h
    · left; simp [off, wid]; rw [e1]; omega
    · right; simp [off, wid]; rw [e2, e2, ea]; omega
  have C := B30.core k (k * (w0 + 1)) (k * (w0 + 2)) (k * (w0 + w1 + 2)) (k * (w0 + w1 + 3))
    k (k * (h0 + 1)) (k * (h0 + 2)) (k * (h0 + h1 + 2)) (k * (h0 + h1 + 3))
    hk (by rw [e1]; omega) (by rw [e1, e2]; omega) (by rw [e2, e2, ea]; omega) (by rw [e2, e3]; omega)
    hk (by rw [e1]; omega) (by rw [e1, e2]; omega) (by rw [e2, e2, ea]; omega) (by rw [e2, e3]; omega)
    (fun a => (k * off w0 a.1, k * off h0 a.2)) (fun a => k * wid w0 w1 a.1) (fun a => k * wid h0 h1 a.2)
    (fun a => ⟨geo w0 w1 a.1, geo h0 h1 a.2⟩)
    f0 hx hy z
  refine Iff.trans C ?_
  refine and_congr Iff.rfl ?_
  have hM : 0 < k * (w0 + w1 + 3) := by rw [e3]; omega
  have hN : 0 < k * (h0 + h1 + 3) := by rw [e3]; omega
  have hreg : ∀ S U, Rg k w0 w1 h0 h1 S U ↔
      ((U ⊆ range (k * (w0 + w1 + 3)) ×ˢ range (k * (h0 + h1 + 3)) ∧
        ∀ (a : Fin 2 × Fin 2), ∀ x < k * wid w0 w1 a.1, ∀ y < k * wid h0 h1 a.2,
          ((k * off w0 a.1 + x, k * off h0 a.2 + y) ∈ U ↔ (k * off w0 a.1, k * off h0 a.2) ∈ U)) ∧
        ∀ a : Fin 2 × Fin 2, ((k * off w0 a.1, k * off h0 a.2) ∈ U ↔ a ∈ S)) := by
    intro S U
    constructor
    · rintro ⟨g1, g2⟩
      have g3 : ∀ (a : Fin 2 × Fin 2), ∀ x < k * wid w0 w1 a.1, ∀ y < k * wid h0 h1 a.2,
          ((k * off w0 a.1 + x, k * off h0 a.2 + y) ∈ U ↔ a ∈ S) := fun a x hx y hy =>
        g2 a _ _ (by omega) (by rw [ea]; omega) (by omega) (by rw [ea]; omega)
      have g4 : ∀ a : Fin 2 × Fin 2, ((k * off w0 a.1, k * off h0 a.2) ∈ U ↔ a ∈ S) := fun a => by
        have := g3 a 0 (posX _) 0 (posY _); simpa using this
      exact ⟨⟨g1, fun a x hx y hy => (g3 a x hx y hy).trans (g4 a).symm⟩, g4⟩
    · rintro ⟨⟨g1, g2⟩, g3⟩
      refine ⟨g1, fun a x y l1 l2 l3 l4 => ?_⟩
      rw [ea] at l2 l4
      have := g2 a (x - k * off w0 a.1) (by omega) (y - k * off h0 a.2) (by omega)
      rw [show k * off w0 a.1 + (x - k * off w0 a.1) = x by omega,
        show k * off h0 a.2 + (y - k * off h0 a.2) = y by omega] at this
      exact this.trans (g3 a)
  have mfc : ∀ (U : Finset (ℕ × ℕ)) (a : Fin 2 × Fin 2),
      a ∈ @Finset.filter _ (fun a : Fin 2 × Fin 2 => (k * off w0 a.1, k * off h0 a.2) ∈ U)
        (fun _ => Classical.propDecidable _) univ ↔ (k * off w0 a.1, k * off h0 a.2) ∈ U := fun U a => by
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]; simp
  constructor
  · intro h S U hU
    obtain ⟨g1, g2⟩ := (hreg S U).1 hU
    have hh := le_of_le_of_eq (h U g1) (chEq _ _ hM hN f0 U g1.1)
    refine le_trans (le_of_eq ?_) hh
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext a; exact (g2 a).symm.trans (mfc U a).symm
  · intro h U hU
    refine le_of_le_of_eq ?_ (chEq _ _ hM hN f0 U hU.1).symm
    refine h _ U ((hreg _ U).2 ⟨hU, fun a => ?_⟩)
    exact (mfc U a).symm

theorem min_ex (w0 w1 h0 h1 : ℕ) (s : Fin 4 → ℕ → ℤ) (S : Finset (Fin 2 × Fin 2)) :
    ∃ U, Rg 1 w0 w1 h0 h1 S U ∧ ∀ V, Rg 1 w0 w1 h0 h1 S V →
      ch (w0 + w1 + 3) (h0 + h1 + 3) s U ≤ ch (w0 + w1 + 3) (h0 + h1 + 3) s V := by
  let cells := range (1 * (w0 + w1 + 3)) ×ˢ range (1 * (h0 + h1 + 3))
  let cand := cells.powerset.filter (fun U => Rg 1 w0 w1 h0 h1 S U)
  have hne : cand.Nonempty := by
    refine ⟨cells.filter (fun v => ∃ a ∈ S, off w0 a.1 ≤ v.1 ∧ v.1 < off w0 a.1 + wid w0 w1 a.1 ∧
      off h0 a.2 ≤ v.2 ∧ v.2 < off h0 a.2 + wid h0 h1 a.2), mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), filter_subset _ _, ?_⟩⟩
    intro a x y l1 l2 l3 l4
    simp only [one_mul] at l1 l2 l3 l4
    have inj : ∀ (p q : ℕ) (i j : Fin 2) (t : ℕ), off p i ≤ t → t < off p i + wid p q i → off p j ≤ t →
        t < off p j + wid p q j → i = j := by
      intro p q i j t
      rcases fin2c i with h | h <;> rcases fin2c j with h' | h' <;> subst h <;> subst h' <;>
        simp [off, wid] <;> omega
    have rg : ∀ (p q : ℕ) (i : Fin 2), off p i + wid p q i ≤ p + q + 3 := by
      intro p q i
      rcases fin2c i with h | h <;> subst h <;> simp [off, wid] <;> omega
    rw [mem_filter]
    constructor
    · rintro ⟨_, b, hb, m1, m2, m3, m4⟩
      have : a = b := Prod.ext (inj w0 w1 _ _ x l1 l2 m1 m2) (inj h0 h1 _ _ y l3 l4 m3 m4)
      rw [this]; exact hb
    · intro ha
      have r1 := rg w0 w1 a.1
      have r2 := rg h0 h1 a.2
      exact ⟨mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩, a, ha, l1, l2, l3, l4⟩
  obtain ⟨U, hU, hmin⟩ := exists_min_image cand (ch (w0 + w1 + 3) (h0 + h1 + 3) s) hne
  refine ⟨U, (mem_filter.1 hU).2, fun V hV => hmin V (mem_filter.2 ⟨mem_powerset.2 hV.1, hV⟩)⟩

theorem cuts_base (k w0 w1 h0 h1 : ℕ) (hk : 0 < k) (s : Fin 4 → ℕ → ℤ)
    (hs : ∀ e i, s e i = 1 ∨ s e i = -1) (z : Fin 2 × Fin 2 → ℤ) :
    (∀ S U, Rg k w0 w1 h0 h1 S U → 6 * ∑ a ∈ S, z a ≤
      ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (fun e i => s e (i / k)) U) ↔
    ∀ S U, Rg 1 w0 w1 h0 h1 S U → 6 * ∑ a ∈ S, z a ≤ (k : ℤ) * ch (w0 + w1 + 3) (h0 + h1 + 3) s U := by
  constructor
  · intro h S U hU
    obtain ⟨V, hV, e⟩ := scale_lift k w0 w1 h0 h1 hk s S U hU
    rw [← e]; exact h S V hV
  · intro h S V hV
    obtain ⟨U, hU, hmin⟩ := min_ex w0 w1 h0 h1 s S
    exact (h S U hU).trans (scale_min k w0 w1 h0 h1 hk s hs S _ hmin V hV)

theorem drop_diag (k w0 w1 h0 h1 : ℕ) (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hh0 : 1 ≤ h0) (hh1 : 1 ≤ h1)
    (s : Fin 4 → ℕ → ℤ) (z : Fin 2 × Fin 2 → ℤ)
    (ht : 6 * ∑ a, z a = (k : ℤ) * tot (w0 + w1 + 3) (h0 + h1 + 3) s)
    (h : ∀ S U, Rg 1 w0 w1 h0 h1 S U → S ≠ {(0, 0), (1, 1)} → S ≠ {(1, 0), (0, 1)} →
      6 * ∑ a ∈ S, z a ≤ (k : ℤ) * ch (w0 + w1 + 3) (h0 + h1 + 3) s U) :
    ∀ S U, Rg 1 w0 w1 h0 h1 S U → 6 * ∑ a ∈ S, z a ≤ (k : ℤ) * ch (w0 + w1 + 3) (h0 + h1 + 3) s U := by
  have hk : (0 : ℤ) ≤ k := by positivity
  have tsum : ∑ a, z a = z (0, 0) + z (0, 1) + (z (1, 0) + z (1, 1)) := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]
  rw [tsum] at ht
  intro S U hU
  by_cases h02 : S = {(0, 0), (1, 1)}
  · subst h02
    rcases diag02 w0 w1 h0 h1 hw0 hw1 hh0 hh1 s U hU with ⟨A, B, hA, hB, hle⟩ | ⟨A, B, hA, hB, hle⟩
    · have a1 := h _ A hA (by decide) (by decide)
      have a2 := h _ B hB (by decide) (by decide)
      have := mul_le_mul_of_nonneg_left hle hk
      rw [mul_add] at this
      simp at a1 a2 ⊢
      linarith
    · have a1 := h _ A hA (by decide) (by decide)
      have a2 := h _ B hB (by decide) (by decide)
      have := mul_le_mul_of_nonneg_left hle hk
      rw [mul_add, mul_add] at this
      simp at a1 a2 ⊢
      linarith
  · by_cases h13 : S = {(1, 0), (0, 1)}
    · subst h13
      rcases diag13 w0 w1 h0 h1 hw0 hw1 hh0 hh1 s U hU with ⟨A, B, hA, hB, hle⟩ | ⟨A, B, hA, hB, hle⟩
      · have a1 := h _ A hA (by decide) (by decide)
        have a2 := h _ B hB (by decide) (by decide)
        have := mul_le_mul_of_nonneg_left hle hk
        rw [mul_add] at this
        simp at a1 a2 ⊢
        linarith
      · have a1 := h _ A hA (by decide) (by decide)
        have a2 := h _ B hB (by decide) (by decide)
        have := mul_le_mul_of_nonneg_left hle hk
        rw [mul_add, mul_add] at this
        simp at a1 a2 ⊢
        linarith
    · exact h S U hU h02 h13

def colZ (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩

theorem stp_colZ (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : stp (colZ n) (colZ (n + σ)) = σ := by
  unfold stp colZ
  rcases hσ with rfl | rfl
  · rw [if_pos]; dsimp only; omega
  · rw [if_neg]; dsimp only; omega

theorem colZ_ne (n σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : colZ n ≠ colZ (n + σ) := by
  intro h
  have := congrArg Fin.val h
  unfold colZ at this
  dsimp only at this
  rcases hσ with rfl | rfl <;> omega

theorem colZ_congr (n m : ℤ) (h : (n - m) % 3 = 0) : colZ n = colZ m := by
  unfold colZ; ext; dsimp only; omega

theorem colZ_val (c : Fin 3) : colZ (c.val : ℤ) = c := by
  unfold colZ; ext; dsimp only; have := c.isLt; omega

theorem rim_ex (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (c : Fin 3) (b t l r : ℕ → ℤ)
    (hb : ∀ i, b i = 1 ∨ b i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hl : ∀ i, l i = 1 ∨ l i = -1) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (hc : ((∑ i ∈ range M, b i + ∑ j ∈ range N, r j) - (∑ j ∈ range N, l j + ∑ i ∈ range M, t i)) % 3 = 0) :
    ∃ f : ℕ → ℕ → Fin 3, f 0 0 = c ∧
      (∀ i < M, ddx f i 0 = b i ∧ ddx f i N = t i) ∧ (∀ j < N, ddy f 0 j = l j ∧ ddy f M j = r j) ∧
      (∀ i < M, f i 0 ≠ f (i + 1) 0 ∧ f i N ≠ f (i + 1) N) ∧
      (∀ j < N, f 0 j ≠ f 0 (j + 1) ∧ f M j ≠ f M (j + 1)) := by
  let f : ℕ → ℕ → Fin 3 := fun x y =>
    if y = 0 then colZ (c.val + ∑ i ∈ range x, b i)
    else if x = 0 then colZ (c.val + ∑ j ∈ range y, l j)
    else if y = N then colZ (c.val + ∑ j ∈ range N, l j + ∑ i ∈ range x, t i)
    else colZ (c.val + ∑ i ∈ range M, b i + ∑ j ∈ range y, r j)
  have f1 : ∀ x, f x 0 = colZ (c.val + ∑ i ∈ range x, b i) := fun x => by simp [f]
  have f2 : ∀ y, f 0 y = colZ (c.val + ∑ j ∈ range y, l j) := fun y => by
    by_cases hy : y = 0
    · subst hy; simp [f]
    · simp [f, hy]
  have f3 : ∀ x, f x N = colZ (c.val + ∑ j ∈ range N, l j + ∑ i ∈ range x, t i) := fun x => by
    by_cases hx : x = 0
    · subst hx; rw [f2]; simp
    · simp [f, hx, hN.ne']
  have f4 : ∀ y, y ≤ N → f M y = colZ (c.val + ∑ i ∈ range M, b i + ∑ j ∈ range y, r j) := fun y hy => by
    by_cases h0 : y = 0
    · subst h0; rw [f1]; simp
    · by_cases h1 : y = N
      · subst h1; rw [f3]; apply colZ_congr; omega
      · simp [f, h0, h1, hM.ne']
  refine ⟨f, by rw [f1]; simp [colZ_val], fun i hi => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩,
    fun i hi => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · unfold ddx; rw [f1, f1, sum_range_succ, ← add_assoc]; exact stp_colZ _ _ (hb i)
  · unfold ddx; rw [f3, f3, sum_range_succ, ← add_assoc]; exact stp_colZ _ _ (ht i)
  · unfold ddy; rw [f2, f2, sum_range_succ, ← add_assoc]; exact stp_colZ _ _ (hl j)
  · unfold ddy; rw [f4 j hj.le, f4 (j + 1) hj, sum_range_succ, ← add_assoc]; exact stp_colZ _ _ (hr j)
  · rw [f1, f1, sum_range_succ, ← add_assoc]; exact colZ_ne _ _ (hb i)
  · rw [f3, f3, sum_range_succ, ← add_assoc]; exact colZ_ne _ _ (ht i)
  · rw [f2, f2, sum_range_succ, ← add_assoc]; exact colZ_ne _ _ (hl j)
  · rw [f4 j hj.le, f4 (j + 1) hj, sum_range_succ, ← add_assoc]; exact colZ_ne _ _ (hr j)

def Pin (k W H : ℕ) (rim f : ℕ → ℕ → Fin 3) : Prop :=
  f 0 0 = rim 0 0 ∧
  (∀ i < k * W, ddx f i 0 = ddx rim (i / k) 0 ∧ ddx f i (k * H) = ddx rim (i / k) H) ∧
  (∀ j < k * H, ddy f 0 j = ddy rim 0 (j / k) ∧ ddy f (k * W) j = ddy rim W (j / k))

theorem main2 (k w0 w1 h0 h1 : ℕ) (hk : 0 < k) (hw0 : 2 ≤ w0) (hw1 : 2 ≤ w1) (hh0 : 2 ≤ h0) (hh1 : 2 ≤ h1)
    (rim : ℕ → ℕ → Fin 3) (z : Fin 2 × Fin 2 → ℤ) :
    (∃ f, Leg k w0 w1 h0 h1 f ∧ Pin k (w0 + w1 + 3) (h0 + h1 + 3) rim f ∧ Circ k w0 w1 h0 h1 f z) ↔
    (6 * ∑ a, z a = (k : ℤ) * arnd rim 0 0 (w0 + w1 + 3) (h0 + h1 + 3) ∧
      ∀ S U, Rg 1 w0 w1 h0 h1 S U → S ≠ {(0, 0), (1, 1)} → S ≠ {(1, 0), (0, 1)} →
        6 * ∑ a ∈ S, z a ≤ (k : ℤ) *
          ch (w0 + w1 + 3) (h0 + h1 + 3) (rs rim (w0 + w1 + 3) (h0 + h1 + 3)) U) := by
  have e3 : ∀ n, k * (n + 3) = k * n + 3 * k := fun n => by ring
  have hM : 0 < k * (w0 + w1 + 3) := by rw [e3]; omega
  have hN : 0 < k * (h0 + h1 + 3) := by rw [e3]; omega
  have chf : ∀ f, Pin k (w0 + w1 + 3) (h0 + h1 + 3) rim f → ∀ U,
      ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (rs f (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3))) U =
      ch (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) (fun e i => rs rim (w0 + w1 + 3) (h0 + h1 + 3) e (i / k)) U := by
    intro f hf U
    apply ch_congr
    · intro i hi; simp only [rs0]; exact (hf.2.1 i hi).1
    · intro i hi; simp only [rs2]; rw [(hf.2.1 i hi).2]
    · intro i hi; simp only [rs1]; exact (hf.2.2 i hi).2
    · intro i hi; simp only [rs3]; rw [(hf.2.2 i hi).1]
  have cb := cuts_base k w0 w1 h0 h1 hk (rs rim (w0 + w1 + 3) (h0 + h1 + 3)) (rs_pm _ _ _) z
  constructor
  · rintro ⟨f, hL, hP, hC⟩
    have mx : ∀ i, msh k w0 w1 h0 h1 i 0 ∧ msh k w0 w1 h0 h1 i (k * (h0 + h1 + 3)) := fun i =>
      ⟨Or.inr (Or.inl (Nat.zero_le _)), Or.inr (Or.inr (Or.inr (Nat.mul_le_mul_left _ (by omega))))⟩
    have my : ∀ i, msh k w0 w1 h0 h1 0 i ∧ msh k w0 w1 h0 h1 (k * (w0 + w1 + 3)) i := fun i =>
      ⟨Or.inl (Or.inl (Nat.zero_le _)), Or.inl (Or.inr (Or.inr (Nat.mul_le_mul_left _ (by omega))))⟩
    have C := (core2 k w0 w1 h0 h1 hk hw0 hw1 hh0 hh1 f
      (fun i hi => ⟨(hL i hi.le 0 (Nat.zero_le _) (mx i).1).1 hi (mx (i + 1)).1,
        (hL i hi.le _ le_rfl (mx i).2).1 hi (mx (i + 1)).2⟩)
      (fun i hi => ⟨(hL 0 (Nat.zero_le _) i hi.le (my i).1).2 hi (my (i + 1)).1,
        (hL _ le_rfl i hi.le (my i).2).2 hi (my (i + 1)).2⟩) z).1
      ⟨f, hL, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, hC⟩
    refine ⟨C.1.trans (arnd_scale k _ _ hk rim f hP.2.1 hP.2.2), fun S U hU _ _ => ?_⟩
    refine cb.1 (fun S U hU => ?_) S U hU
    rw [← chf f hP]; exact C.2 S U hU
  · rintro ⟨ht, hcut⟩
    have pm : ∀ a b : Fin 3, stp a b = 1 ∨ stp a b = -1 := stp_pm
    obtain ⟨f0, g0, gx, gy, nx, ny⟩ := rim_ex (k * (w0 + w1 + 3)) (k * (h0 + h1 + 3)) hM hN (rim 0 0)
      (fun i => ddx rim (i / k) 0) (fun i => ddx rim (i / k) (h0 + h1 + 3))
      (fun i => ddy rim 0 (i / k)) (fun i => ddy rim (w0 + w1 + 3) (i / k))
      (fun _ => pm _ _) (fun _ => pm _ _) (fun _ => pm _ _) (fun _ => pm _ _) (by
        rw [sum_div k _ hk (fun i => ddx rim i 0), sum_div k _ hk (fun i => ddx rim i (h0 + h1 + 3)),
          sum_div k _ hk (fun i => ddy rim 0 i), sum_div k _ hk (fun i => ddy rim (w0 + w1 + 3) i)]
        unfold arnd at ht
        simp only [Nat.zero_add, sum_sub_distrib] at ht
        rw [mul_add, mul_sub, mul_sub] at ht
        omega)
    have hP : Pin k (w0 + w1 + 3) (h0 + h1 + 3) rim f0 := ⟨g0, gx, gy⟩
    obtain ⟨f, hL, hfx, hfy, hC⟩ := (core2 k w0 w1 h0 h1 hk hw0 hw1 hh0 hh1 f0 nx ny z).2
      ⟨ht.trans (arnd_scale k _ _ hk rim f0 gx gy).symm, fun S U hU => by
        rw [chf f0 hP]
        exact cb.2 (drop_diag k w0 w1 h0 h1 (by omega) (by omega) (by omega) (by omega) _ z
          (by rw [tot_rs]; exact ht) hcut) S U hU⟩
    refine ⟨f, hL, ⟨(hfx 0 (Nat.zero_le _)).1.trans g0, fun i hi => ?_, fun j hj => ?_⟩, hC⟩
    · have a := hfx i hi.le; have b := hfx (i + 1) hi
      unfold ddx at gx ⊢
      rw [a.1, a.2, b.1, b.2]; exact gx i hi
    · have a := hfy j hj.le; have b := hfy (j + 1) hj
      unfold ddy at gy ⊢
      rw [a.1, a.2, b.1, b.2]; exact gy j hj

end PEqualNP.Outside.L_lib_2267

namespace PEqualNP.Outside.L_lib_2267

def jx (a : Fin 4) : Fin 2 × Fin 2 := if a = 0 then (0, 0) else if a = 1 then (1, 0) else if a = 2 then (1, 1) else (0, 1)
def ix (a : Fin 2 × Fin 2) : Fin 4 := if a = (0, 0) then 0 else if a = (1, 0) then 1 else if a = (1, 1) then 2 else 3
theorem ix_jx : ∀ a, ix (jx a) = a := by decide
theorem jx_ix : ∀ a, jx (ix a) = a := by decide
def eqv : Fin 4 ≃ Fin 2 × Fin 2 := ⟨jx, ix, ix_jx, jx_ix⟩

theorem fin4c : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
theorem im02 : ∀ T : Finset (Fin 4), T.image jx = {(0, 0), (1, 1)} ↔ T = {0, 2} := by decide
theorem im13 : ∀ T : Finset (Fin 4), T.image jx = {(1, 0), (0, 1)} ↔ T = {1, 3} := by decide
theorem selR (p q : ℕ) (a : Fin 4) : @ite ℕ (a = 1 ∨ a = 2) (Classical.propDecidable _) p q =
    if (jx a).1 = 0 then q else p := by
  rcases fin4c a with e | e | e | e <;> subst e <;> simp [jx]
theorem selU (p q : ℕ) (a : Fin 4) : @ite ℕ (a = 2 ∨ a = 3) (Classical.propDecidable _) p q =
    if (jx a).2 = 0 then q else p := by
  rcases fin4c a with e | e | e | e <;> subst e <;> simp [jx]
theorem insEq (a b : Fin 4) : @insert (Fin 4) (Finset (Fin 4))
    (@Finset.instInsert (Fin 4) fun a b => Classical.propDecidable (a = b)) a {b} = {a, b} := by
  ext t
  rw [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b))]
  simp

theorem ic (p : Prop) (d1 d2 : Decidable p) (a b : ℤ) : @ite ℤ p d1 a b = @ite ℤ p d2 a b := by congr

theorem chEq2 (W H : ℕ) (f0 : ℕ → ℕ → Fin 3) (U : Finset (ℕ × ℕ)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (∑ x ∈ Finset.range W ×ˢ Finset.range H,
      ((if x.1 + 1 < W then if x ∈ U ↔ (x.1 + 1, x.2) ∈ U then (0 : ℤ) else 1 else 0) +
        if x.2 + 1 < H then if x ∈ U ↔ (x.1, x.2 + 1) ∈ U then (0 : ℤ) else 1 else 0)) +
    (∑ i ∈ Finset.range W, ((if (i, 0) ∈ U then ddx f0 i 0 else 0) - (if (i, H - 1) ∈ U then ddx f0 i H else 0))) +
    (∑ j ∈ Finset.range H, ((if (W - 1, j) ∈ U then ddy f0 W j else 0) - (if (0, j) ∈ U then ddy f0 0 j else 0))) =
    ch W H (rs f0 W H) U := by
  unfold ch sg
  rw [add_assoc]
  congr 1
  · unfold bd cr
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    · by_cases h : v.1 + 1 < W
      · rw [if_pos h, if_pos h]; exact ic _ _ _ _ _
      · rw [if_neg h, if_neg h]
    · by_cases h : v.2 + 1 < H
      · rw [if_pos h, if_pos h]; exact ic _ _ _ _ _
      · rw [if_neg h, if_neg h]
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rs0, rs2]
      by_cases a1 : (i, 0) ∈ U <;> by_cases a2 : (i, H - 1) ∈ U <;> simp [a1, a2] <;> ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rs1, rs3]
      by_cases a1 : (W - 1, i) ∈ U <;> by_cases a2 : (0, i) ∈ U <;> simp [a1, a2] <;> ring

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let F := Fin 4
  let C := Nat → Nat → Fin 3
  ∀ w₀ w₁ h₀ h₁ k : Nat, 2 ≤ w₀ → 2 ≤ w₁ → 2 ≤ h₀ → 2 ≤ h₁ → 0 < k →
    let W := w₀+w₁+3
    let H := h₀+h₁+3
    let right := fun a : F => a = 1 ∨ a = 2
    let upper := fun a : F => a = 2 ∨ a = 3
    let x₀ := fun a : F => if right a then w₀+2 else 1
    let y₀ := fun a : F => if upper a then h₀+2 else 1
    let w := fun a : F => if right a then w₁ else w₀
    let h := fun a : F => if upper a then h₁ else h₀
    let step := fun (u v : Fin 3) => if (u.val+1)%3 = v.val then (1 : Int) else -1
    let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
    let dy := fun (f : C) x y => step (f x y) (f x (y+1))
    let around := fun (f : C) x y a b =>
      (∑ i ∈ Finset.range a, (dx f (x+i) y - dx f (x+i) (y+b))) +
      ∑ j ∈ Finset.range b, (dy f (x+a) (y+j) - dy f x (y+j))
    ∀ rim : C,
      (∀ i < W, rim i 0 ≠ rim (i+1) 0 ∧ rim i H ≠ rim (i+1) H) →
      (∀ j < H, rim 0 j ≠ rim 0 (j+1) ∧ rim W j ≠ rim W (j+1)) →
      let band := fun i a b : Nat => i ≤ k ∨ (k*(a+1) ≤ i ∧ i ≤ k*(a+2)) ∨ k*(a+b+2) ≤ i
      let mesh := fun x y => band x w₀ w₁ ∨ band y h₀ h₁
      let physical := fun z : F → Int => ∃ f : C,
        (∀ x ≤ k*W, ∀ y ≤ k*H, mesh x y →
          (x < k*W → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < k*H → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        f 0 0 = rim 0 0 ∧
        (∀ i < k*W, dx f i 0 = dx rim (i/k) 0 ∧ dx f i (k*H) = dx rim (i/k) H) ∧
        (∀ j < k*H, dy f 0 j = dy rim 0 (j/k) ∧ dy f (k*W) j = dy rim W (j/k)) ∧
        ∀ a : F, around f (k*x₀ a) (k*y₀ a) (k*w a) (k*h a) = 6*z a
      let cells := Finset.range W ×ˢ Finset.range H
      let valid := fun U : Finset (Nat × Nat) => U ⊆ cells ∧ ∀ a : F,
        ∀ i < w a, ∀ j < h a, ((x₀ a+i,y₀ a+j) ∈ U ↔ (x₀ a,y₀ a) ∈ U)
      let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => (x₀ a,y₀ a) ∈ U)
      let cut := fun (U : Finset (Nat × Nat)) v t => if (v ∈ U ↔ t ∈ U) then (0 : Int) else 1
      let charge := fun U : Finset (Nat × Nat) => (∑ v ∈ cells,
        ((if v.1+1 < W then cut U v (v.1+1,v.2) else 0) +
        (if v.2+1 < H then cut U v (v.1,v.2+1) else 0))) +
        (∑ i ∈ Finset.range W, ((if (i,0) ∈ U then dx rim i 0 else 0) -
                                (if (i,H-1) ∈ U then dx rim i H else 0))) +
        ∑ j ∈ Finset.range H, ((if (W-1,j) ∈ U then dy rim W j else 0) -
                              (if (0,j) ∈ U then dy rim 0 j else 0))
      ∀ z : F → Int, physical z ↔
        6*(∑ a, z a) = (k : Int)*around rim 0 0 W H ∧
        ∀ U, valid U → holes U ≠ {0,2} → holes U ≠ {1,3} →
          6*(∑ a ∈ holes U, z a) ≤ (k : Int)*charge U) := by
  intro F C w₀ w₁ h₀ h₁ k hw0 hw1 hh0 hh1 hk W H right upper x₀ y₀ w h step dx dy around rim _ _ band mesh
    physical cells valid holes cut charge z
  have g : ∀ a : F, x₀ a = off w₀ (jx a).1 ∧ y₀ a = off h₀ (jx a).2 ∧ w a = wid w₀ w₁ (jx a).1 ∧
      h a = wid h₀ h₁ (jx a).2 := by
    intro a
    exact ⟨selR _ _ a, selU _ _ a, selR _ _ a, selU _ _ a⟩
  have key := main2 k w₀ w₁ h₀ h₁ hk hw0 hw1 hh0 hh1 rim (fun a => z (ix a))
  have hphys : physical z ↔ ∃ f, Leg k w₀ w₁ h₀ h₁ f ∧ Pin k (w₀ + w₁ + 3) (h₀ + h₁ + 3) rim f ∧
      Circ k w₀ w₁ h₀ h₁ f (fun a => z (ix a)) := by
    constructor
    · rintro ⟨f, p1, p2, p3, p4, p5⟩
      refine ⟨f, p1, ⟨p2, p3, p4⟩, fun a => ?_⟩
      have q := p5 (ix a)
      obtain ⟨e1, e2, e3, e4⟩ := g (ix a)
      rw [e1, e2, e3, e4, jx_ix] at q
      exact q
    · rintro ⟨f, p1, ⟨p2, p3, p4⟩, p5⟩
      refine ⟨f, p1, p2, p3, p4, fun a => ?_⟩
      have q := p5 (jx a)
      obtain ⟨e1, e2, e3, e4⟩ := g a
      rw [e1, e2, e3, e4]
      dsimp only at q
      rw [ix_jx] at q
      exact q
  have hsum : ∑ a, z (ix a) = ∑ a, z a := Equiv.sum_comp eqv.symm z
  have hch : ∀ U, charge U = ch (w₀ + w₁ + 3) (h₀ + h₁ + 3) (rs rim (w₀ + w₁ + 3) (h₀ + h₁ + 3)) U :=
    fun U => chEq2 _ _ rim U
  have hmem : ∀ U a, a ∈ holes U ↔ (x₀ a, y₀ a) ∈ U := fun U a => by
    dsimp only [holes]
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    simp
  have hSsum : ∀ (T : Finset F), ∑ a ∈ T.image jx, z (ix a) = ∑ a ∈ T, z a := by
    intro T
    rw [Finset.sum_image (fun a _ b _ e => by rw [← ix_jx a, e, ix_jx])]
    exact Finset.sum_congr rfl fun a _ => by rw [ix_jx]
  have hjm : ∀ (T : Finset F) (a : Fin 2 × Fin 2), a ∈ T.image jx ↔ ix a ∈ T := by
    intro T a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, e⟩; rw [← e, ix_jx]; exact hb
    · intro hb; exact ⟨ix a, hb, jx_ix a⟩
  have wpos : ∀ a, 0 < w a ∧ 0 < h a := by
    intro a
    obtain ⟨_, _, e3, e4⟩ := g a
    rw [e3, e4]
    unfold wid
    constructor <;> split_ifs <;> omega
  have hval : ∀ U, valid U → Rg 1 w₀ w₁ h₀ h₁ ((holes U).image jx) U := by
    rintro U ⟨v1, v2⟩
    refine ⟨by rw [one_mul, one_mul]; exact v1, fun a x y l1 l2 l3 l4 => ?_⟩
    simp only [one_mul] at l1 l2 l3 l4
    obtain ⟨e1, e2, e3, e4⟩ := g (ix a)
    rw [jx_ix] at e1 e2 e3 e4
    have q := v2 (ix a) (x - x₀ (ix a)) (by omega) (y - y₀ (ix a)) (by omega)
    rw [show x₀ (ix a) + (x - x₀ (ix a)) = x by omega, show y₀ (ix a) + (y - y₀ (ix a)) = y by omega] at q
    rw [hjm, hmem]; exact q
  have hval' : ∀ S U, Rg 1 w₀ w₁ h₀ h₁ S U → valid U ∧ (holes U).image jx = S := by
    rintro S U ⟨r1, r2⟩
    have r3 : ∀ a : F, ∀ i < w a, ∀ j < h a, ((x₀ a + i, y₀ a + j) ∈ U ↔ jx a ∈ S) := by
      intro a i hi j hj
      obtain ⟨e1, e2, e3, e4⟩ := g a
      exact r2 (jx a) _ _ (by omega) (by omega) (by omega) (by omega)
    have r4 : ∀ a : F, ((x₀ a, y₀ a) ∈ U ↔ jx a ∈ S) := fun a => by
      have := r3 a 0 (wpos a).1 0 (wpos a).2
      simpa using this
    refine ⟨⟨by rw [one_mul, one_mul] at r1; exact r1, fun a i hi j hj => (r3 a i hi j hj).trans (r4 a).symm⟩, ?_⟩
    ext a
    rw [hjm, hmem, r4, jx_ix]
  rw [hphys, key, hsum]
  refine and_congr Iff.rfl ⟨fun c U hU n1 n2 => ?_, fun c S U hU n1 n2 => ?_⟩
  · have := c _ U (hval U hU) (fun e => n1 (((im02 _).1 e).trans (insEq 0 2).symm)) (fun e => n2 (((im13 _).1 e).trans (insEq 1 3).symm))
    rw [hSsum] at this
    rw [hch]; exact this
  · obtain ⟨v, e⟩ := hval' S U hU
    subst e
    have := c U v (fun e => n1 ((im02 _).2 (e.trans (insEq 0 2)))) (fun e => n2 ((im13 _).2 (e.trans (insEq 1 3))))
    rw [hch] at this
    rw [hSsum]; exact this

end PEqualNP.Outside.L_lib_2267

theorem PEqualNP.Outside.L_lib_2267 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let F := Fin 4
  let C := Nat → Nat → Fin 3
  ∀ w₀ w₁ h₀ h₁ k : Nat, 2 ≤ w₀ → 2 ≤ w₁ → 2 ≤ h₀ → 2 ≤ h₁ → 0 < k →
    let W := w₀+w₁+3
    let H := h₀+h₁+3
    let right := fun a : F => a = 1 ∨ a = 2
    let upper := fun a : F => a = 2 ∨ a = 3
    let x₀ := fun a : F => if right a then w₀+2 else 1
    let y₀ := fun a : F => if upper a then h₀+2 else 1
    let w := fun a : F => if right a then w₁ else w₀
    let h := fun a : F => if upper a then h₁ else h₀
    let step := fun (u v : Fin 3) => if (u.val+1)%3 = v.val then (1 : Int) else -1
    let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
    let dy := fun (f : C) x y => step (f x y) (f x (y+1))
    let around := fun (f : C) x y a b =>
      (∑ i ∈ Finset.range a, (dx f (x+i) y - dx f (x+i) (y+b))) +
      ∑ j ∈ Finset.range b, (dy f (x+a) (y+j) - dy f x (y+j))
    ∀ rim : C,
      (∀ i < W, rim i 0 ≠ rim (i+1) 0 ∧ rim i H ≠ rim (i+1) H) →
      (∀ j < H, rim 0 j ≠ rim 0 (j+1) ∧ rim W j ≠ rim W (j+1)) →
      let band := fun i a b : Nat => i ≤ k ∨ (k*(a+1) ≤ i ∧ i ≤ k*(a+2)) ∨ k*(a+b+2) ≤ i
      let mesh := fun x y => band x w₀ w₁ ∨ band y h₀ h₁
      let physical := fun z : F → Int => ∃ f : C,
        (∀ x ≤ k*W, ∀ y ≤ k*H, mesh x y →
          (x < k*W → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < k*H → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        f 0 0 = rim 0 0 ∧
        (∀ i < k*W, dx f i 0 = dx rim (i/k) 0 ∧ dx f i (k*H) = dx rim (i/k) H) ∧
        (∀ j < k*H, dy f 0 j = dy rim 0 (j/k) ∧ dy f (k*W) j = dy rim W (j/k)) ∧
        ∀ a : F, around f (k*x₀ a) (k*y₀ a) (k*w a) (k*h a) = 6*z a
      let cells := Finset.range W ×ˢ Finset.range H
      let valid := fun U : Finset (Nat × Nat) => U ⊆ cells ∧ ∀ a : F,
        ∀ i < w a, ∀ j < h a, ((x₀ a+i,y₀ a+j) ∈ U ↔ (x₀ a,y₀ a) ∈ U)
      let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => (x₀ a,y₀ a) ∈ U)
      let cut := fun (U : Finset (Nat × Nat)) v t => if (v ∈ U ↔ t ∈ U) then (0 : Int) else 1
      let charge := fun U : Finset (Nat × Nat) => (∑ v ∈ cells,
        ((if v.1+1 < W then cut U v (v.1+1,v.2) else 0) +
        (if v.2+1 < H then cut U v (v.1,v.2+1) else 0))) +
        (∑ i ∈ Finset.range W, ((if (i,0) ∈ U then dx rim i 0 else 0) -
                                (if (i,H-1) ∈ U then dx rim i H else 0))) +
        ∑ j ∈ Finset.range H, ((if (W-1,j) ∈ U then dy rim W j else 0) -
                              (if (0,j) ∈ U then dy rim 0 j else 0))
      ∀ z : F → Int, physical z ↔
        6*(∑ a, z a) = (k : Int)*around rim 0 0 W H ∧
        ∀ U, valid U → holes U ≠ {0,2} → holes U ≠ {1,3} →
          6*(∑ a ∈ holes U, z a) ≤ (k : Int)*charge U) := by
  exact PEqualNP.Outside.L_lib_2267.main
