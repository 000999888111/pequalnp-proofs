import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_lib_7667

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

noncomputable def andCount (gs : List Gate) : ℕ :=
  (gs.filter (fun g => @decide (g.op = GateOp.and) (Classical.propDecidable _))).length

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wiresFrom (gs ++ [g]) w =
      wiresFrom gs w ++ [g.op.eval (g.inputs.map fun i => (wiresFrom gs w).getD i false)] := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wiresFrom]
  | append_singleton gs g ih =>
    rw [wiresFrom_snoc, List.length_append, ih]
    simp
    omega

theorem getD_snoc_ne (l : List Bool) (a : Bool) (i : ℕ) (h : i ≠ l.length) :
    (l ++ [a]).getD i false = l.getD i false := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq (l : List Bool) (a : Bool) :
    (l ++ [a]).getD l.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (i : ℕ) (h : (List.ofFn f).getD i false = true) :
    ∃ hi : i < n, f ⟨i, hi⟩ = true := by
  by_cases hi : i < n
  · refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)] at h
    simpa using h
  · rw [List.getD_eq_default _ _ (by simpa using hi)] at h
    exact absurd h (by simp)

theorem getD_ofFn_false {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n)
    (h : (List.ofFn f).getD i false = false) : f ⟨i, hi⟩ = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)] at h
  simpa using h

theorem andCount_snoc_and (gs : List Gate) (g : Gate) (h : g.op = GateOp.and) :
    andCount (gs ++ [g]) = andCount gs + 1 := by
  simp [andCount, List.filter_append, h]

theorem andCount_snoc_le (gs : List Gate) (g : Gate) :
    andCount gs ≤ andCount (gs ++ [g]) := by
  simp [andCount, List.filter_append]

theorem andCount_snoc_or (gs : List Gate) (g : Gate) (h : g.op = GateOp.or) :
    andCount (gs ++ [g]) = andCount gs := by
  simp [andCount, List.filter_append, h]

theorem key (n : ℕ) (gs : List Gate) :
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∀ (O : Finset ℕ) (S : Finset (Fin n → Bool)),
      (∀ x ∈ S, ∀ i ∈ O, (wiresFrom gs (List.ofFn x)).getD i false = false) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ i ∈ O, (wiresFrom gs (List.ofFn (fun j => x j || y j))).getD i false = true) →
      S.card ≤ 2 ^ andCount gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ O S ha hb
    have h1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hne
      obtain ⟨i, hiO, hi⟩ := hb x hx y hy hne
      have hax := ha x hx i hiO
      have hay := ha y hy i hiO
      simp only [wiresFrom, List.foldl_nil] at hi hax hay
      obtain ⟨hin, hv⟩ := getD_ofFn _ i hi
      have h1 := getD_ofFn_false x i hin hax
      have h2 := getD_ofFn_false y i hin hay
      simp [h1, h2] at hv
    simpa [andCount] using h1
  | append_singleton gs g ih =>
    intro hmono O S ha hb
    have hmono' : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
        g.inputs.length ≤ 2 := fun g' hg' => hmono g' (by simp [hg'])
    have hg := hmono g (by simp)
    have ih' := ih hmono'

    have hlen : ∀ w : List Bool, w.length = n →
        (wiresFrom gs w).length = n + gs.length := by
      intro w hw
      rw [wiresFrom_length, hw]
    have hne : ∀ (x : Fin n → Bool) (i : ℕ), i ≠ n + gs.length →
        (wiresFrom (gs ++ [g]) (List.ofFn x)).getD i false =
          (wiresFrom gs (List.ofFn x)).getD i false := by
      intro x i hi
      rw [wiresFrom_snoc]
      exact getD_snoc_ne _ _ _ (by rw [hlen _ (by simp)]; exact hi)
    have heq : ∀ (x : Fin n → Bool),
        (wiresFrom (gs ++ [g]) (List.ofFn x)).getD (n + gs.length) false =
          g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn x)).getD i false) := by
      intro x
      rw [wiresFrom_snoc]
      have := getD_snoc_eq (wiresFrom gs (List.ofFn x))
        (g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn x)).getD i false))
      rwa [hlen _ (by simp)] at this
    by_cases hm : n + gs.length ∈ O
    · have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hg.1
      rcases hop with hop | hop
      ·
        rw [andCount_snoc_and gs g hop, pow_succ]
        have hfalse : ∀ x ∈ S, ∃ a ∈ g.inputs,
            (wiresFrom gs (List.ofFn x)).getD a false = false := by
          intro x hx
          have h := ha x hx _ hm
          rw [heq x, hop] at h
          simpa [GateOp.eval] using h
        have hsub : S ⊆ g.inputs.toFinset.biUnion (fun a =>
            S.filter (fun x => (wiresFrom gs (List.ofFn x)).getD a false = false)) := by
          intro x hx
          obtain ⟨a, haI, hav⟩ := hfalse x hx
          simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
          exact ⟨a, haI, hx, hav⟩
        have hpart : ∀ a ∈ g.inputs.toFinset,
            (S.filter (fun x => (wiresFrom gs (List.ofFn x)).getD a false = false)).card
              ≤ 2 ^ andCount gs := by
          intro a haI
          rw [List.mem_toFinset] at haI
          apply ih' (insert a (O.erase (n + gs.length)))
          · intro x hx i hi
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · exact hx.2
            · rw [Finset.mem_erase] at hi
              rw [← hne x i hi.1]
              exact ha x hx.1 i hi.2
          · intro x hx y hy hxy
            rw [Finset.mem_filter] at hx hy
            obtain ⟨i, hiO, hi⟩ := hb x hx.1 y hy.1 hxy
            by_cases him : i = n + gs.length
            · subst him
              rw [heq, hop] at hi
              refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
              have hall : ∀ b ∈ g.inputs,
                  (wiresFrom gs (List.ofFn (fun j => x j || y j))).getD b false = true := by
                simpa [GateOp.eval] using hi
              exact hall a haI
            · refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨him, hiO⟩), ?_⟩
              rw [← hne _ i him]
              exact hi
        calc S.card
            ≤ (g.inputs.toFinset.biUnion (fun a =>
                S.filter (fun x => (wiresFrom gs (List.ofFn x)).getD a false = false))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ a ∈ g.inputs.toFinset,
                (S.filter (fun x => (wiresFrom gs (List.ofFn x)).getD a false = false)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ g.inputs.toFinset, 2 ^ andCount gs := Finset.sum_le_sum hpart
          _ = g.inputs.toFinset.card * 2 ^ andCount gs := by simp
          _ ≤ 2 * 2 ^ andCount gs :=
              Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _) hg.2)
          _ = 2 ^ andCount gs * 2 := Nat.mul_comm _ _
      ·
        rw [andCount_snoc_or gs g hop]
        apply ih' (O.erase (n + gs.length) ∪ g.inputs.toFinset)
        · intro x hx i hi
          rw [Finset.mem_union] at hi
          rcases hi with hi | hi
          · rw [Finset.mem_erase] at hi
            rw [← hne x i hi.1]
            exact ha x hx i hi.2
          · rw [List.mem_toFinset] at hi
            have h := ha x hx _ hm
            rw [heq x, hop] at h
            have hall : ∀ b ∈ g.inputs,
                (wiresFrom gs (List.ofFn x)).getD b false = false := by
              simpa [GateOp.eval] using h
            exact hall i hi
        · intro x hx y hy hxy
          obtain ⟨i, hiO, hi⟩ := hb x hx y hy hxy
          by_cases him : i = n + gs.length
          · subst him
            rw [heq, hop] at hi
            have hex : ∃ b ∈ g.inputs,
                (wiresFrom gs (List.ofFn (fun j => x j || y j))).getD b false = true := by
              simpa [GateOp.eval] using hi
            obtain ⟨b, hbI, hbv⟩ := hex
            exact ⟨b, Finset.mem_union_right _ (List.mem_toFinset.mpr hbI), hbv⟩
          · refine ⟨i, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨him, hiO⟩), ?_⟩
            rw [← hne _ i him]
            exact hi
    ·
      refine le_trans (ih' O S ?_ ?_) (Nat.pow_le_pow_right (by norm_num) (andCount_snoc_le gs g))
      · intro x hx i hi
        have him : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [← hne x i him]
        exact ha x hx i hi
      · intro x hx y hy hxy
        obtain ⟨i, hiO, hi⟩ := hb x hx y hy hxy
        have him : i ≠ n + gs.length := fun h => hm (h ▸ hiO)
        refine ⟨i, hiO, ?_⟩
        rw [← hne _ i him]
        exact hi

end PEqualNP.Outside.L_lib_7667

theorem PEqualNP.Outside.L_lib_7667 : (∀ (n : ℕ) (S : Finset (Fin n → Bool)) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C → (∀ x ∈ S, C.eval (List.ofFn x) = false) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → C.eval (List.ofFn (fun i => x i || y i)) = true) → S.card ≤ 2 ^ (C.gates.filter (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.and) (Classical.propDecidable _))).length) := by
  intro n S C hmono ha hb
  have h := PEqualNP.Outside.L_lib_7667.key n C.gates hmono {C.output} S
    (by
      intro x hx i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact ha x hx)
    (by
      intro x hx y hy hxy
      exact ⟨C.output, Finset.mem_singleton_self _, hb x hx y hy hxy⟩)
  exact h
