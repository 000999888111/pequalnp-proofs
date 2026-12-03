import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137913_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

private def IsMIS {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) ∧ (∀ u : Fin n, u ∉ I → ∃ v ∈ I, G.Adj u v)

private def Fits {n : ℕ} (G : SimpleGraph (Fin n)) (C : AndCountCircuit n) : Prop :=
  ∀ I : Finset (Fin n), IsMIS G I →
    C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true

private lemma mis_apart {n : ℕ} {G : SimpleGraph (Fin n)} {I J : Finset (Fin n)}
    (hI : IsMIS G I) (hJ : IsMIS G J) (hne : I ≠ J) :
    ∃ v ∈ J, v ∉ I := by
  by_contra hsub
  push_neg at hsub
  apply hne
  apply Finset.Subset.antisymm
  · intro u hu
    by_contra huJ
    obtain ⟨v, hvJ, hadj⟩ := hJ.2 u huJ
    exact hI.1 u hu v (hsub v hvJ) hadj
  · exact hsub

private lemma sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v w : Fin k → Bool) (h : ∀ j, j < i → v j = w j) :
    sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [← h j hji]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hji, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hji, by rw [h j hji]; exact hv⟩

private lemma sideTrue_iff {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v : Fin k → Bool) :
    sideTrue U B F i v = true ↔ ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ v j = true) := by
  unfold sideTrue
  exact decide_eq_true_iff

private lemma sideTrue_mono {n k : ℕ} (U U' B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v w : Fin k → Bool) (hU : U ⊆ U') (h : ∀ j, j < i → v j = true → w j = true)
    (hs : sideTrue U B F i v = true) : sideTrue U' B F i w = true := by
  rw [sideTrue_iff] at hs ⊢
  rcases hs with ⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩
  · exact Or.inl ⟨x, hx, hU hxU⟩
  · exact Or.inr ⟨j, hj, hji, h j hji hv⟩

private lemma fuel_succ {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d : ℕ, ∀ i : Fin C.size, i.val < d →
      gateValFuel C U (d + 1) i = gateValFuel C U d i := by
  intro d
  induction d with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ d ih =>
    intro i hi
    show (sideTrue U (C.leftVars i) (C.leftGates i) i (gateValFuel C U (d + 1)) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (gateValFuel C U (d + 1))) =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (gateValFuel C U d) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (gateValFuel C U d))
    have hc : ∀ j : Fin C.size, j < i → gateValFuel C U (d + 1) j = gateValFuel C U d j := by
      intro j hji
      exact ih j (by have : j.val < i.val := hji; omega)
    rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hc,
      sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hc]

private lemma gateVal_rec {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) :=
  (fuel_succ C U C.size i i.isLt).symm

private lemma eval_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    C.eval U = true ↔ ((∃ v ∈ C.outVars, v ∈ U) ∨ ∃ j ∈ C.outGates, C.gateVal U j = true) := by
  unfold AndCountCircuit.eval
  exact decide_eq_true_iff

private lemma gateVal_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (i : Fin C.size) (h : C.gateVal U i = true) : C.gateVal U' i = true := by
  have key : ∀ d : ℕ, ∀ i : Fin C.size, gateValFuel C U d i = true → gateValFuel C U' d i = true := by
    intro d
    induction d with
    | zero => intro i hi; simp [gateValFuel] at hi
    | succ d ih =>
      intro i hi
      simp only [gateValFuel, Bool.and_eq_true] at hi ⊢
      exact ⟨sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) hi.1,
        sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) hi.2⟩
  exact key C.size i h

private lemma eval_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (h : C.eval U = true) : C.eval U' = true := by
  rw [eval_iff] at h ⊢
  rcases h with ⟨v, hv, hvU⟩ | ⟨j, hj, hg⟩
  · exact Or.inl ⟨v, hv, hU hvU⟩
  · exact Or.inr ⟨j, hj, gateVal_mono C hU j hg⟩

private def sv {n : ℕ} (C : AndCountCircuit n) (X : Finset (Fin n)) (i : Fin C.size) (s : Bool) : Bool :=
  sideTrue X (cond s (C.rightVars i) (C.leftVars i)) (cond s (C.rightGates i) (C.leftGates i)) i
    (C.gateVal X)

private lemma gate_false_iff {n : ℕ} (C : AndCountCircuit n) (X : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal X i = false ↔ (sv C X i false = false ∨ sv C X i true = false) := by
  rw [gateVal_rec, Bool.and_eq_false_iff]
  rfl

private lemma sv_merge {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n)) (i : Fin C.size)
    (s : Bool) (hX : sv C X i s = false) (hY : sv C Y i s = false)
    (ih : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
      C.gateVal (X ∪ Y) j = false) : sv C (X ∪ Y) i s = false := by
  rw [← Bool.not_eq_true] at hX hY ⊢
  unfold sv at hX hY ⊢
  rw [sideTrue_iff] at hX hY ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact hX (Or.inl ⟨x, hx, h⟩)
    · exact hY (Or.inl ⟨x, hx, h⟩)
  · have h1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hX (Or.inr ⟨j, hj, hji, hh⟩)
    have h2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hY (Or.inr ⟨j, hj, hji, hh⟩)
    rw [ih j hji h1 h2] at hv
    exact Bool.noConfusion hv

private lemma merge_eval_gen {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n))
    (f : Fin C.size → Bool)
    (hfX : ∀ i : Fin C.size, C.gateVal X i = false → sv C X i (f i) = false)
    (hfY : ∀ i : Fin C.size, C.gateVal Y i = false → sv C Y i (f i) = false)
    (h1 : C.eval X = false) (h2 : C.eval Y = false) : C.eval (X ∪ Y) = false := by
  have hgate : ∀ m : ℕ, ∀ i : Fin C.size, i.val < m →
      C.gateVal X i = false → C.gateVal Y i = false → C.gateVal (X ∪ Y) i = false := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi hX hY
      have ih' : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
          C.gateVal (X ∪ Y) j = false := by
        intro j hji; exact ih j (by have : j.val < i.val := hji; omega)
      have hm := sv_merge C X Y i (f i) (hfX i hX) (hfY i hY) ih'
      rw [gate_false_iff]
      cases hfi : f i with
      | false => rw [hfi] at hm; exact Or.inl hm
      | true => rw [hfi] at hm; exact Or.inr hm
  rw [← Bool.not_eq_true, eval_iff] at h1 h2 ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact h1 (Or.inl ⟨x, hx, h⟩)
    · exact h2 (Or.inl ⟨x, hx, h⟩)
  · have g1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h1 (Or.inr ⟨j, hj, hh⟩)
    have g2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h2 (Or.inr ⟨j, hj, hh⟩)
    rw [hgate (j.val + 1) j (Nat.lt_succ_self _) g1 g2] at hv
    exact Bool.noConfusion hv

private lemma eval_union_mis_true {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) {I J : Finset (Fin n)} (hI : IsMIS G I) (hJ : IsMIS G J) (hne : I ≠ J) :
    C.eval (I ∪ J) = true := by
  obtain ⟨v, hvJ, hvI⟩ := mis_apart hI hJ hne
  exact eval_mono C (Finset.insert_subset (Finset.mem_union_right _ hvJ) Finset.subset_union_left)
    ((hfit I hI).2 v hvI)

private lemma mis_code_bound {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) (S : Finset (Finset (Fin n))) (hS : ∀ I ∈ S, IsMIS G I)
    (F : Finset (Fin C.size)) (fixed : Fin C.size → Bool)
    (hfix : ∀ I ∈ S, ∀ i ∈ F, C.gateVal I i = false → sv C I i (fixed i) = false) :
    S.card ≤ 2 ^ (Finset.univ \ F).card := by
  classical
  let codeFn : {I // I ∈ S} → ({i : Fin C.size // i ∈ Finset.univ \ F} → Bool) :=
    fun I i => sv C I.1 i.1 false
  have hinj : Function.Injective codeFn := by
    intro ⟨I, hI⟩ ⟨J, hJ⟩ heq
    apply Subtype.ext
    by_contra hne
    let f : Fin C.size → Bool := fun i => if i ∈ F then fixed i else sv C I i false
    have hfI : ∀ i : Fin C.size, C.gateVal I i = false → sv C I i (f i) = false := by
      intro i hi
      by_cases hiF : i ∈ F
      · simp only [f, ite_eq_left hiF]
        exact hfix I hI i hiF hi
      · simp only [f, ite_eq_right hiF]
        cases hb : sv C I i false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hi
          rcases hi with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have hfJ : ∀ i : Fin C.size, C.gateVal J i = false → sv C J i (f i) = false := by
      intro i hi
      by_cases hiF : i ∈ F
      · simp only [f, ite_eq_left hiF]
        exact hfix J hJ i hiF hi
      · simp only [f, ite_eq_right hiF]
        have hiNF : i ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiF⟩
        have hEq := congrFun heq ⟨i, hiNF⟩
        change sv C I i false = sv C J i false at hEq
        rw [hEq]
        cases hb : sv C J i false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hi
          rcases hi with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have h0 := merge_eval_gen C I J f hfI hfJ (hfit I (hS I hI)).1 (hfit J (hS J hJ)).1
    have h1 := eval_union_mis_true hfit (hS I hI) (hS J hJ) hne
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hcard := Fintype.card_le_of_injective codeFn hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hcard
  exact hcard

private lemma familyBound {n : ℕ} {G : SimpleGraph (Fin n)} {C : AndCountCircuit n}
    (hfit : Fits G C) (S : Finset (Finset (Fin n))) (hS : ∀ I ∈ S, IsMIS G I) :
    S.card ≤ 2 ^ C.size := by
  have h := mis_code_bound hfit S hS ∅ (fun _ => false) (by simp)
  simpa using h

private def adjacency (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

private def adjDecision : DecidableRel adjacency := fun a b => by
  unfold adjacency
  infer_instance

private def graph : SimpleGraph (Fin 8) where
  Adj := adjacency
  symm := by
    letI : DecidableRel adjacency := adjDecision
    constructor
    decide
  loopless := by
    letI : DecidableRel adjacency := adjDecision
    constructor
    decide

private def family : Finset (Finset (Fin 8)) := {{0, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 2, 5}, {1, 4, 5}, {2, 6}, {3, 6}, {0, 7}}

private theorem members : ∀ I ∈ family, IsMIS graph I := by
  intro I hI
  letI : DecidableRel graph.Adj := adjDecision
  simp only [family, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold IsMIS
  all_goals decide

private theorem refutes (C : AndCountCircuit 8) (hs : C.size ≤ 3)
    (hf : Fits graph C) : False := by
  have bound := familyBound hf family members
  have card : family.card = 9 := by decide
  have upper : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hs
  rw [card] at bound
  omega

end PEqualNP.Outside.L_meta_137913_aux

open PEqualNP.Outside.L_meta_137913_aux in
theorem PEqualNP.Outside.L_meta_137913 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, hs, hf⟩
  exact refutes C hs hf
