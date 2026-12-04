import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138185_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

lemma replaceEarlier {n k : Nat} (U B : Finset (Fin n)) (G : Finset (Fin k))
    (i : Fin k) {f g : Fin k → Bool} (h : ∀ j, j < i → f j = g j) :
    sideTrue U B G i f = sideTrue U B G i g := by
  unfold sideTrue
  congr 1
  apply propext
  constructor
  · rintro (hb | ⟨j,hj,hi,hv⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨j,hj,hi,(h j hi).symm.trans hv⟩
  · rintro (hb | ⟨j,hj,hi,hv⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨j,hj,hi,(h j hi).trans hv⟩

lemma stableValue {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) (d e : Nat) (hd : i.val < d) (he : i.val < e) :
    C.gateValFuel U d i = C.gateValFuel U e i := by
  cases d with
  | zero => omega
  | succ d =>
    cases e with
    | zero => omega
    | succ e =>
      simp only [gateValFuel]
      apply congrArg₂ Bool.and
      all_goals
        apply replaceEarlier
        intro j hj
        have hji : j.val < i.val := hj
        exact stableValue C U j d e (by omega) (by omega)
termination_by i.val

lemma gateStep {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h := stableValue C U i C.size (C.size+1) i.isLt (by omega)
  exact h

def code {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

lemma sideCovered {n k : Nat} {U V W : Finset (Fin n)} (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V)
    (B : Finset (Fin n)) (G : Finset (Fin k)) (i : Fin k) {w u v : Fin k → Bool}
    (earlier : ∀ j, j < i → w j = true → u j = true ∨ v j = true)
    (h : sideTrue W B G i w = true) :
    sideTrue U B G i u = true ∨ sideTrue V B G i v = true := by
  simp only [sideTrue,decide_eq_true_eq] at h ⊢
  rcases h with ⟨x,hx,hW⟩ | ⟨j,hj,hji,hw⟩
  · rcases inc x hW with hU | hV
    · exact Or.inl (Or.inl ⟨x,hx,hU⟩)
    · exact Or.inr (Or.inl ⟨x,hx,hV⟩)
  · rcases earlier j hji hw with hU | hV
    · exact Or.inl (Or.inr ⟨j,hj,hji,hU⟩)
    · exact Or.inr (Or.inr ⟨j,hj,hji,hV⟩)

lemma gateCovered {n : Nat} (C : AndCountCircuit n) {U V W : Finset (Fin n)}
    (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V) (same : code C U = code C V)
    (i : Fin C.size) (on : C.gateVal W i = true) : C.gateVal U i = true ∨ C.gateVal V i = true := by
  rw [gateStep] at on
  rw [gateStep C U i, gateStep C V i]
  simp only [Bool.and_eq_true] at on ⊢
  have prev : ∀ j, j < i → C.gateVal W j = true → C.gateVal U j = true ∨ C.gateVal V j = true := by
    intro j hji hj
    exact gateCovered C inc same j hj
  have left := sideCovered inc _ _ i prev on.1
  have eqLeft := congrFun same i
  change sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) = sideTrue V (C.leftVars i) (C.leftGates i) i (C.gateVal V) at eqLeft
  have hu := left.elim id (fun h => eqLeft.trans h)
  have hv := eqLeft.symm.trans hu
  exact (sideCovered inc _ _ i prev on.2).elim (fun h => Or.inl ⟨hu,h⟩) (fun h => Or.inr ⟨hv,h⟩)
termination_by i.val

lemma outputCovered {n : Nat} (C : AndCountCircuit n) {U V W : Finset (Fin n)}
    (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V) (same : code C U = code C V)
    (on : C.eval W = true) : C.eval U = true ∨ C.eval V = true := by
  simp only [eval,decide_eq_true_eq] at on ⊢
  rcases on with ⟨x,hx,hW⟩ | ⟨j,hj,hw⟩
  · rcases inc x hW with h | h
    · exact Or.inl (Or.inl ⟨x,hx,h⟩)
    · exact Or.inr (Or.inl ⟨x,hx,h⟩)
  · rcases gateCovered C inc same j hw with h | h
    · exact Or.inl (Or.inr ⟨j,hj,h⟩)
    · exact Or.inr (Or.inr ⟨j,hj,h⟩)

lemma injectOnBoundary {n : Nat} (C : AndCountCircuit n) (sets : Finset (Finset (Fin n)))
    (edge : ∀ S ∈ sets, C.eval S = false ∧ ∀ v : Fin n, v ∉ S → C.eval (insert v S) = true) :
    sets.card ≤ 2^C.size := by
  let f : sets → (Fin C.size → Bool) := fun s => code C s.val
  have incl {U V : sets} (same : f U = f V) : V.val ⊆ U.val := by
    intro v hv
    by_contra missing
    have inc : ∀ x ∈ insert v U.val, x ∈ U.val ∨ x ∈ V.val := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact Or.inr hv
      · exact Or.inl h
    rcases outputCovered C inc same ((edge U.val U.property).2 v missing) with a | b
    · rw [(edge U.val U.property).1] at a
      contradiction
    · rw [(edge V.val V.property).1] at b
      contradiction
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (Finset.Subset.antisymm (incl h.symm) (incl h))
  simpa using Fintype.card_le_of_injective f inj

def adjacent (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5)

def family : Finset (Finset (Fin 8)) := {{0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {2, 3, 4}, {0, 3, 5}, {3, 4, 5}, {0, 1, 6}, {1, 2, 7}, {1, 6, 7}}

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma maximal : ∀ I ∈ family, (∀ a ∈ I, ∀ b ∈ I, ¬ adjacent a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adjacent u a) := by
  unfold adjacent
  decide +kernel

end PEqualNP.Outside.L_meta_138185_aux

open PEqualNP.Outside.L_meta_138185_aux in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_138185 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, correct⟩
  have bound := injectOnBoundary C family (fun I hi => correct I (maximal I hi))
  have count : family.card = 9 := by decide +kernel
  have power : 2^C.size ≤ 2^3 := Nat.pow_le_pow_right (by decide) small
  rw [count] at bound
  omega
