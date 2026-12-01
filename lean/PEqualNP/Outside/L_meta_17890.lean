import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17890

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def complete : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.or,[2,3]⟩, ⟨.and,[4,5]⟩], 6⟩

private def well (E : Finset (Fin 2 × Fin 2)) (C : Circuit) : Prop :=
  TopForm.IsAO2 4 C ∧ ∀ x : Fin 4 → Bool, circuitFun 4 C x =
    decide (∃ p l : Fin 2, (p,l) ∈ E ∧ x (Fin.castAdd 2 p) = true ∧ x (Fin.natAdd 2 l) = true)

private def inputBit (x : Fin 4 → Bool) (i : ℕ) : Bool := (List.ofFn x).getD i false

private theorem appendLast {α : Type} (s : List α) (x d : α) :
    (s ++ [x]).getD s.length d = x := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]

private theorem binaryInputs {g : Gate} (h : g.inputs.length = 2) :
    ∃ a b : ℕ, g.inputs = [a,b] := by
  rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;> simp_all

private def secondSupport (a b i : ℕ) : Finset ℕ := if i = 4 then {a,b} else {i}

private theorem secondSupport_card (a b i j : ℕ) :
    ((secondSupport a b i) ∪ (secondSupport a b j)).card ≤ 3 := by
  by_cases hi : i = 4 <;> by_cases hj : j = 4 <;>
    simp [secondSupport, hi, hj, Finset.union_singleton] <;>
    first | exact Finset.card_le_three | exact Finset.card_le_two.trans (by decide)

private theorem outputSupport (C : Circuit) (hC : TopForm.IsAO2 4 C) (h : C.size < 3) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧
      ∀ x y : Fin 4 → Bool, (∀ i ∈ S, inputBit x i = inputBit y i) →
        circuitFun 4 C x = circuitFun 4 C y := by
  have len (g : Gate) (hg : g ∈ C.gates) : g.inputs.length = 2 := hC.2.2 g hg
  rcases hs : C.gates with _ | ⟨g, _ | ⟨g',tail⟩⟩
  · refine ⟨{C.output},by simp,?_⟩
    intro x y hxy
    simpa [circuitFun, Circuit.eval, Circuit.wires, hs, inputBit] using hxy C.output (by simp)
  · obtain ⟨a,b,hab⟩ := binaryInputs (len g (by simp [hs]))
    let v (x : Fin 4 → Bool) := g.op.eval [inputBit x a, inputBit x b]
    have aux (x : Fin 4 → Bool) : C.wires (List.ofFn x) = List.ofFn x ++ [v x] := by
      simp [Circuit.wires,hs,hab,v,inputBit]
    by_cases oh : C.output = 4
    · refine ⟨{a,b},Finset.card_le_two.trans (by decide),?_⟩
      intro x y he
      unfold circuitFun Circuit.eval
      rw [aux,aux,oh]
      have last (z : Fin 4 → Bool) : (List.ofFn z ++ [v z]).getD 4 false = v z := by
        simpa only [List.length_ofFn] using appendLast (List.ofFn z) (v z) false
      rw [last,last]
      simp [v,he a (by simp),he b (by simp)]
    · refine ⟨{C.output},by simp,?_⟩
      intro x y he
      have ret (z : Fin 4 → Bool) : circuitFun 4 C z = inputBit z C.output := by
        unfold circuitFun Circuit.eval inputBit
        rw [aux]
        by_cases ho : C.output < 4
        · rw [List.getD_append _ _ _ _ (by simpa using ho)]
        · have hg : 5 ≤ C.output := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hg)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rw [ret, ret]
      exact he _ (by simp)
  · have ht : tail = [] := by
      rw [Circuit.size,hs] at h
      rcases tail with _ | ⟨g'',tail⟩ <;> (simp at h ⊢ <;> omega)
    subst tail
    obtain ⟨a,b,hab⟩ := binaryInputs (len g (by simp [hs]))
    obtain ⟨i,j,hij⟩ := binaryInputs (len g' (by simp [hs]))
    let v (x : Fin 4 → Bool) := g.op.eval [inputBit x a, inputBit x b]
    let r (x : Fin 4 → Bool) (i : ℕ) := (List.ofFn x ++ [v x]).getD i false
    have rget (x : Fin 4 → Bool) (k : ℕ) : r x k = if k = 4 then v x else inputBit x k := by
      unfold r inputBit
      by_cases hk : k < 4
      · rw [ite_eq_right (by omega), List.getD_append _ _ _ _ (by simpa using hk)]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        by_cases h4 : k = 4
        · simp [h4]
        · have hg : k - 4 ≥ 1 := by omega
          rw [ite_eq_right (by exact h4)]
          simp only [List.length_ofFn]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show [v x].length ≤ k - 4 by simpa using hg)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.ofFn x).length ≤ k by simp; omega)]
    have req (k : ℕ) (x y : Fin 4 → Bool)
        (he : ∀ t ∈ secondSupport a b k, inputBit x t = inputBit y t) : r x k = r y k := by
      by_cases hk : k = 4
      · simp [rget, hk, v, he a (by simp [secondSupport,hk]), he b (by simp [secondSupport,hk])]
      · simp [rget, hk, he k (by simp [secondSupport,hk])]
    let w (x : Fin 4 → Bool) := g'.op.eval [r x i,r x j]
    have aux (x : Fin 4 → Bool) : C.wires (List.ofFn x) = (List.ofFn x ++ [v x]) ++ [w x] := by
      simp [Circuit.wires,hs,hab,hij,v,w,r,inputBit]
    by_cases ho : C.output = 5
    · refine ⟨secondSupport a b i ∪ secondSupport a b j, secondSupport_card _ _ _ _, ?_⟩
      intro x y he
      have hi := req i x y (by intro t ht; exact he _ (Finset.mem_union_left _ ht))
      have hj := req j x y (by intro t ht; exact he _ (Finset.mem_union_right _ ht))
      unfold circuitFun Circuit.eval
      rw [aux,aux,ho]
      have last (z : Fin 4 → Bool) : ((List.ofFn z ++ [v z]) ++ [w z]).getD 5 false = w z := by
        simpa only [List.length_append,List.length_ofFn,List.length_singleton] using
          appendLast (List.ofFn z ++ [v z]) (w z) false
      rw [last,last]
      simp [w,hi,hj]
    · refine ⟨secondSupport a b C.output, ?_, ?_⟩
      · by_cases he : C.output = 4 <;> simp [secondSupport,he]
        exact Finset.card_le_two.trans (by decide)
      intro x y he
      have ret (z : Fin 4 → Bool) : circuitFun 4 C z = r z C.output := by
        unfold circuitFun Circuit.eval r
        rw [aux]
        by_cases hi : C.output < 5
        · rw [List.getD_append _ _ _ _ (by simpa using hi)]
        · have hg : 6 ≤ C.output := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hg)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rw [ret,ret]
      exact req _ _ _ he

private def few : Finset (Fin 2 × Fin 2) := Finset.univ.erase (0,0)

private def value (E : Finset (Fin 2 × Fin 2)) (x : Fin 4 → Bool) : Bool :=
  decide (∃ p l : Fin 2, (p,l) ∈ E ∧ x (Fin.castAdd 2 p) = true ∧ x (Fin.natAdd 2 l) = true)

private theorem complete_correct : well Finset.univ complete := by
  refine ⟨by decide,?_⟩
  intro x
  change complete.eval (List.ofFn x) = value Finset.univ x
  have ha : ∀ z : Fin 4 → Bool, z = ![z 0,z 1,z 2,z 3] := by
    intro z; funext i; fin_cases i <;> rfl
  rw [ha x]
  cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> cases (x 3) <;> decide

private def partner (k : Fin 4) : Fin 4 := ![3,2,1,0] k

private def pair (k : Fin 4) (i : Fin 4) : Bool := decide (i = k ∨ i = partner k)

private def single (k : Fin 4) (i : Fin 4) : Bool := decide (i = partner k)

private theorem pivotal : ∀ k : Fin 4, value few (pair k) = true ∧ value few (single k) = false := by
  decide

private theorem away (k : Fin 4) (i : ℕ) (ne : i ≠ k.val) :
    inputBit (pair k) i = inputBit (single k) i := by
  by_cases hi : i < 4
  · unfold inputBit
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_ofFn,List.getElem_ofFn]
    have hne : (⟨i,hi⟩ : Fin 4) ≠ k := fun he => ne (congrArg Fin.val he)
    simp [pair,single,hne]
  · unfold inputBit
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]

private theorem few_lower (C : Circuit) (h : well few C) : 3 ≤ C.size := by
  by_contra! hs
  obtain ⟨S,hS,agree⟩ := outputSupport C h.1 hs
  have hex : ∃ k : Fin 4, k.val ∉ S := by
    by_contra! hall
    have sub : Finset.range 4 ⊆ S := by
      intro i hi
      exact hall ⟨i,Finset.mem_range.mp hi⟩
    have hb := Finset.card_le_card sub
    simp at hb
    omega
  obtain ⟨k,hk⟩ := hex
  have he := agree (pair k) (single k) (by
    intro i hi
    exact away k i (by rintro rfl; exact hk hi))
  rw [h.2,h.2] at he
  change value few (pair k) = value few (single k) at he
  rw [(pivotal k).1, (pivotal k).2] at he
  contradiction

theorem refutation : ¬ (∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Fin x1 × Fin x2) (x5 : PEqualNP.CircuitLowerBounds.Circuit), x4 ∈ x3 → (fun (x7 : Finset (Fin x1 × Fin x2)) (x8 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x8 ∧ ∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x8 x9 = Decidable.decide (∃ (x10 : Fin x1) (x11 : Fin x2), (x10, x11) ∈ x7 ∧ x9 (Fin.castAdd x2 x10) = Bool.true ∧ x9 (Fin.natAdd x1 x11) = Bool.true)) x3 x5 → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), x8.size < x5.size ∧ (fun (x9 : Finset (Fin x1 × Fin x2)) (x10 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x10 ∧ ∀ (x11 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x10 x11 = Decidable.decide (∃ (x12 : Fin x1) (x13 : Fin x2), (x12, x13) ∈ x9 ∧ x11 (Fin.castAdd x2 x12) = Bool.true ∧ x11 (Fin.natAdd x1 x13) = Bool.true)) (x3.erase x4) x8) := by
  intro h
  obtain ⟨C, hs, haveC⟩ := h 2 2 Finset.univ (0,0) complete (by simp) complete_correct
  have hl := few_lower C haveC
  change C.size < 3 at hs
  omega

end PEqualNP.Outside.L_meta_17890

theorem PEqualNP.Outside.L_meta_17890 : ¬ (∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : Fin x1 × Fin x2) (x5 : PEqualNP.CircuitLowerBounds.Circuit), x4 ∈ x3 → (fun (x7 : Finset (Fin x1 × Fin x2)) (x8 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x8 ∧ ∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x8 x9 = Decidable.decide (∃ (x10 : Fin x1) (x11 : Fin x2), (x10, x11) ∈ x7 ∧ x9 (Fin.castAdd x2 x10) = Bool.true ∧ x9 (Fin.natAdd x1 x11) = Bool.true)) x3 x5 → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), x8.size < x5.size ∧ (fun (x9 : Finset (Fin x1 × Fin x2)) (x10 : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.TopForm.IsAO2 (x1 + x2) x10 ∧ ∀ (x11 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x10 x11 = Decidable.decide (∃ (x12 : Fin x1) (x13 : Fin x2), (x12, x13) ∈ x9 ∧ x11 (Fin.castAdd x2 x12) = Bool.true ∧ x11 (Fin.natAdd x1 x13) = Bool.true)) (x3.erase x4) x8) :=
  PEqualNP.Outside.L_meta_17890.refutation
