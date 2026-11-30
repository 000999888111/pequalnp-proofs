import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25905

namespace Batch
namespace GateBridge

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

variable {α : Type*}

private def Scheduled (n : Nat) (F : α → (Fin n → Bool) → Bool) (k : Nat) (S : Set α) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack n ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x

private theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem start {n : Nat} {F : α → (Fin n → Bool) → Bool}
    (input : Fin n → α) (h : ∀ i x, F (input i) x = x i) :
    Scheduled n F 0 (Set.range input) := by
  refine ⟨[], rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [FanInTwo]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = F (input i) x
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, h i x]

private theorem restrict {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S T : Set α}
    (h : Scheduled n F k S) (hsub : T ⊆ S) : Scheduled n F k T := by
  obtain ⟨gs, hs, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hr, hf, fun a ha => hw a (hsub ha)⟩

private theorem realizeDeps {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x)
    (deps : List α) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < n + k) ∧
      ∀ x : Fin n → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => F a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

private theorem push {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    (h : Scheduled n F k S) (op : GateOp) (deps : List α) (out : α)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, F out x = op.eval (deps.map fun a => F a x)) :
    Scheduled n F (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin n → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = n + k := by
    rw [wireLength]
    simpa using congrArg (n + ·) hgs
  have hsnoc (x : Fin n → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x]
    rw [hvalues x, hval x]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨n + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

end GateBridge

namespace Build049

open PEqualNP.CircuitLowerBounds

variable {n : Nat}
private abbrev Sig (n : Nat) := (Fin n → Bool) → Bool

private def Build (A B : Set (Sig n)) (b : Nat) : Prop :=
  True ∧ (∀ {m S}, GateBridge.Scheduled n id m S → A ⊆ S →
    ∃ c ≤ b, GateBridge.Scheduled n id (m + c) (S ∪ B))

private theorem Build.run {A B : Set (Sig n)} {b m S} (H : Build A B b)
    (HS : GateBridge.Scheduled n id m S) (hA : A ⊆ S) :
    ∃ c ≤ b, GateBridge.Scheduled n id (m + c) (S ∪ B) := H.2 HS hA

private theorem idle {A B : Set (Sig n)} (h : B ⊆ A) : Build A B 0 := by
  refine ⟨trivial, ?_⟩
  intro m S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

private theorem relax {A B C D : Set (Sig n)} {b d : Nat}
    (H : Build A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : Build C D d := by
  refine ⟨trivial, ?_⟩
  intro m S HS hC
  obtain ⟨c, hc, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, GateBridge.restrict HS' (Set.union_subset_union le_rfl hB)⟩

private theorem seq {A B C : Set (Sig n)} {b c : Nat}
    (H : Build A B b) (J : Build (A ∪ B) C c) : Build A (B ∪ C) (b + c) := by
  refine ⟨trivial, ?_⟩
  intro m S HS hA
  obtain ⟨d, hd, K⟩ := H.run HS hA
  obtain ⟨e, he, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {A : Set (Sig n)} (op : GateOp) (deps : List (Sig n))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig n)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) : Build A {f} 1 := by
  refine ⟨trivial, ?_⟩
  intro m S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := GateBridge.push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact GateBridge.restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

private def an (f g : Sig n) : Sig n := fun x => f x && g x
private def or (f g : Sig n) : Sig n := fun x => f x || g x
private def nt (f : Sig n) : Sig n := fun x => !f x

private theorem andG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {an f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) _ (by simp [GateOp.eval, an])

private theorem orG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {or f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) _ (by simp [GateOp.eval, or])

private theorem notG {A : Set (Sig n)} {f : Sig n} (hf : f ∈ A) : Build A {nt f} 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) _ (by simp [GateOp.eval, nt])

private theorem constG {A : Set (Sig n)} (b : Bool) : Build A {fun _ => b} 1 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) _ (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) _ (by intro; rfl)

private theorem muxG {A : Set (Sig n)} {sw nsw t f : Sig n}
    (hsw : sw ∈ A) (hnsw : nsw ∈ A) (ht : t ∈ A) (hf : f ∈ A)
    (hneg : ∀ x, nsw x = !(sw x)) :
    Build A {fun x => if sw x then t x else f x} 3 := by
  have he : (fun x => if sw x then t x else f x) = or (an sw t) (an nsw f) := by
    funext x
    simp only [or, an, hneg x]
    cases sw x <;> cases t x <;> cases f x <;> rfl
  rw [he]
  have h1 := andG hsw ht
  have h2 := andG (A := A ∪ {an sw t}) (Or.inl hnsw) (Or.inl hf)
  have h3 := orG (A := A ∪ ({an sw t} ∪ {an nsw f}))
    (f := an sw t) (g := an nsw f) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact relax (seq (seq h1 h2) h3) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl

private theorem listBuild {α : Type*} {A : Set (Sig n)} (xs : List α)
    (F : α → Sig n) (c : Nat) (H : ∀ a ∈ xs, Build A {F a} c) :
    Build A {f | ∃ a ∈ xs, f = F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

private theorem finG {k : Nat} {A : Set (Sig n)} (F : Fin k → Sig n) (c : Nat)
    (H : ∀ i, Build A {F i} c) : Build A (Set.range F) (k * c) := by
  have h := listBuild (List.finRange k) F c (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, List.mem_finRange i, rfl⟩

private theorem ltStepG {A : Set (Sig n)} {xm ym prev : Sig n}
    (hx : xm ∈ A) (hy : ym ∈ A) (hp : prev ∈ A) :
    Build A {fun v => (!(xm v) && ym v) || ((!(xm v) || ym v) && prev v)} 5 := by
  have h1 := notG hx
  have h2 := andG (A := A ∪ {nt xm}) (Or.inr rfl) (Or.inl hy)
  have h3 := orG (A := A ∪ ({nt xm} ∪ {an (nt xm) ym}))
    (Or.inr (Or.inl rfl)) (Or.inl hy)
  have h4 := andG (A := A ∪ (({nt xm} ∪ {an (nt xm) ym}) ∪ {or (nt xm) ym}))
    (Or.inr (Or.inr rfl)) (Or.inl hp)
  have h5 := orG (A := A ∪ ((({nt xm} ∪ {an (nt xm) ym}) ∪ {or (nt xm) ym}) ∪ {an (or (nt xm) ym) prev}))
    (Or.inr (Or.inl (Or.inl (Or.inr rfl)))) (Or.inr (Or.inr rfl))
  exact relax (seq (seq (seq (seq h1 h2) h3) h4) h5) le_rfl
    (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl

private def bitsVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => bitsVal f m + if f m then 2 ^ m else 0

private theorem bitsVal_lt (f : Nat → Bool) : ∀ m, bitsVal f m < 2 ^ m
  | 0 => by simp [bitsVal]
  | m + 1 => by
    have ih := bitsVal_lt f m
    simp only [bitsVal, Nat.pow_succ]
    cases f m <;> simp <;> omega

private theorem bitsVal_testBit (f : Nat → Bool) : ∀ m i, i < m → (bitsVal f m).testBit i = f i
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    simp only [bitsVal]
    have hlt := bitsVal_lt f m
    by_cases him : i = m
    · subst him
      cases hfm : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
    · have him' : i < m := by omega
      cases hfm : f m
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitsVal_testBit f m i him'
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt him']
        exact bitsVal_testBit f m i him'

private theorem bitsVal_lt_step (f g : Nat → Bool) (m : Nat) :
    decide (bitsVal f (m + 1) < bitsVal g (m + 1)) =
      ((!(f m) && g m) || ((!(f m) || g m) && decide (bitsVal f m < bitsVal g m))) := by
  have hf := bitsVal_lt f m
  have hg := bitsVal_lt g m
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [bitsVal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  cases f m <;> cases g m <;> simp <;> omega

private theorem ltWordG {A : Set (Sig n)} (f g : Nat → Sig n) (m : Nat)
    (hf : ∀ i < m, f i ∈ A) (hg : ∀ i < m, g i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun v => decide (bitsVal (fun i => f i v) m < bitsVal (fun i => g i v) m)} (5 * m) := by
  induction m with
  | zero =>
    have he : (fun v : Fin n → Bool => decide (bitsVal (fun i => f i v) 0 < bitsVal (fun i => g i v) 0)) =
        (fun _ => false) := by
      funext v
      rfl
    rw [he]
    exact relax (idle (Set.singleton_subset_iff.mpr hfalse)) le_rfl le_rfl (by omega)
  | succ m ih =>
    have hprev := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
    let prev : Sig n := fun v => decide (bitsVal (fun i => f i v) m < bitsVal (fun i => g i v) m)
    have hstep : Build (A ∪ {prev})
        {fun v => (!(f m v) && g m v) || ((!(f m v) || g m v) && prev v)} 5 :=
      ltStepG (Or.inl (hf m (by omega))) (Or.inl (hg m (by omega))) (Or.inr rfl)
    have he : (fun v => (!(f m v) && g m v) || ((!(f m v) || g m v) && prev v)) =
        (fun v => decide (bitsVal (fun i => f i v) (m + 1) < bitsVal (fun i => g i v) (m + 1))) := by
      funext v
      exact (bitsVal_lt_step (fun i => f i v) (fun i => g i v) m).symm
    rw [he] at hstep
    refine relax (seq hprev hstep) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) ?_
    omega

end Build049

namespace Bitonic

private def bitonicMerge (off : Nat) : Nat → Bool → List (Nat × Nat × Bool)
  | 0, _ => []
  | k + 1, asc =>
    let h := 2 ^ k
    let stage := (List.range h).map (fun i => (off + i, off + h + i, asc))
    stage ++ bitonicMerge off k asc ++ bitonicMerge (off + h) k asc

private def bitonicSort (off : Nat) : Nat → Bool → List (Nat × Nat × Bool)
  | 0, _ => []
  | k + 1, asc =>
    let h := 2 ^ k
    bitonicSort off k true ++ bitonicSort (off + h) k false ++ bitonicMerge off (k + 1) asc

private theorem bitonicMerge_length (off : Nat) : ∀ k asc,
    2 * (bitonicMerge off k asc).length = k * 2 ^ k
  | 0, _ => by simp [bitonicMerge]
  | k + 1, asc => by
    simp only [bitonicMerge, List.length_append, List.length_map, List.length_range]
    have h1 := bitonicMerge_length off k asc
    have h2 := bitonicMerge_length (off + 2 ^ k) k asc
    have he : (k + 1) * 2 ^ (k + 1) = 2 * 2 ^ k + 2 * (k * 2 ^ k) := by
      rw [Nat.pow_succ, Nat.succ_mul]
      rw [← Nat.mul_assoc k (2 ^ k) 2, Nat.mul_comm (k * 2 ^ k) 2, Nat.mul_comm (2 ^ k) 2, Nat.add_comm]
    omega

private theorem bitonicSort_length (off : Nat) : ∀ k asc,
    4 * (bitonicSort off k asc).length = k * (k + 1) * 2 ^ k
  | 0, _ => by simp [bitonicSort]
  | k + 1, asc => by
    simp only [bitonicSort, List.length_append]
    have h1 := bitonicSort_length off k true
    have h2 := bitonicSort_length (off + 2 ^ k) k false
    have hm := bitonicMerge_length off (k + 1) asc
    have he : (k + 1) * (k + 1 + 1) * 2 ^ (k + 1) =
        2 * (k * (k + 1) * 2 ^ k) + 2 * ((k + 1) * 2 ^ (k + 1)) := by
      rw [Nat.pow_succ]
      have e1 : k * (k + 1) * 2 ^ k = (k + 1) * k * 2 ^ k := by rw [Nat.mul_comm k (k + 1)]
      have e2 : (k + 1) * (k + 2) * (2 ^ k * 2) =
          (k + 1) * k * (2 ^ k * 2) + (k + 1) * 2 * (2 ^ k * 2) := by
        rw [Nat.mul_add (k + 1) k 2, Nat.add_mul]
      rw [e2]
      have e3 : 2 * (k * (k + 1) * 2 ^ k) = (k + 1) * k * (2 ^ k * 2) := by
        rw [e1, Nat.mul_comm 2, Nat.mul_assoc]
      have e4 : 2 * ((k + 1) * (2 ^ k * 2)) = (k + 1) * 2 * (2 ^ k * 2) := by
        rw [← Nat.mul_assoc 2 (k + 1), Nat.mul_comm 2 (k + 1)]
      omega
    omega

private theorem bitonicMerge_mem (off : Nat) : ∀ k asc c,
    c ∈ bitonicMerge off k asc → off ≤ c.1 ∧ c.1 < c.2.1 ∧ c.2.1 < off + 2 ^ k
  | 0, _, c, hc => by simp [bitonicMerge] at hc
  | k + 1, asc, c, hc => by
    simp only [bitonicMerge, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨i, hi, rfl⟩ | hc) | hc
    · dsimp only
      rw [Nat.pow_succ]
      omega
    · have h := bitonicMerge_mem off k asc c hc
      rw [Nat.pow_succ]
      omega
    · have h := bitonicMerge_mem (off + 2 ^ k) k asc c hc
      rw [Nat.pow_succ]
      omega

private theorem bitonicSort_mem (off : Nat) : ∀ k asc c,
    c ∈ bitonicSort off k asc → off ≤ c.1 ∧ c.1 < c.2.1 ∧ c.2.1 < off + 2 ^ k
  | 0, _, c, hc => by simp [bitonicSort] at hc
  | k + 1, asc, c, hc => by
    simp only [bitonicSort, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · have h := bitonicSort_mem off k true c hc
      rw [Nat.pow_succ]
      omega
    · have h := bitonicSort_mem (off + 2 ^ k) k false c hc
      rw [Nat.pow_succ]
      omega
    · exact bitonicMerge_mem off (k + 1) asc c hc

private def swapBit (k1 k2 : Nat) (asc : Bool) : Bool :=
  if asc then decide (k2 < k1) else decide (k1 < k2)

private def applySwap {α : Type*} (u v : Nat) (sw : Bool) (st : Nat → α) : Nat → α :=
  fun idx =>
    if sw then
      if idx = u then st v else if idx = v then st u else st idx
    else st idx

private theorem applySwap_invol {α : Type*} (u v : Nat) (sw : Bool) (st : Nat → α) :
    applySwap u v sw (applySwap u v sw st) = st := by
  funext idx
  simp only [applySwap]
  cases sw with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    by_cases h1 : idx = u
    · subst h1
      by_cases huv : idx = v
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    · by_cases h2 : idx = v
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem applySwap_comp {α β : Type*} (u v : Nat) (sw : Bool) (f : α → β) (st : Nat → α) :
    applySwap u v sw (fun idx => f (st idx)) = fun idx => f (applySwap u v sw st idx) := by
  funext idx
  simp only [applySwap]
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : idx = u
  · simp [h1]
  · by_cases h2 : idx = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private def runNet {α : Type*} (key : α → Nat) : List (Nat × Nat × Bool) → (Nat → α) → (Nat → α)
  | [], st => st
  | (u, v, asc) :: rest, st =>
    let sw := swapBit (key (st u)) (key (st v)) asc
    runNet key rest (applySwap u v sw st)

private theorem runNet_append {α : Type*} (key : α → Nat) (n1 n2 : List (Nat × Nat × Bool)) (st : Nat → α) :
    runNet key (n1 ++ n2) st = runNet key n2 (runNet key n1 st) := by
  induction n1 generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    simp only [List.cons_append, runNet]
    exact ih _

private def netSwaps {α : Type*} (key : α → Nat) : List (Nat × Nat × Bool) → (Nat → α) → List (Nat × Nat × Bool)
  | [], _ => []
  | (u, v, asc) :: rest, st =>
    let sw := swapBit (key (st u)) (key (st v)) asc
    (u, v, sw) :: netSwaps key rest (applySwap u v sw st)

private def replaySwaps {β : Type*} : List (Nat × Nat × Bool) → (Nat → β) → (Nat → β)
  | [], st => st
  | (u, v, sw) :: rest, st => replaySwaps rest (applySwap u v sw st)

private theorem replaySwaps_append {β : Type*} (s1 s2 : List (Nat × Nat × Bool)) (st : Nat → β) :
    replaySwaps (s1 ++ s2) st = replaySwaps s2 (replaySwaps s1 st) := by
  induction s1 generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, sw⟩
    simp only [List.cons_append, replaySwaps]
    exact ih _

private theorem replaySwaps_comp {α β : Type*} (sws : List (Nat × Nat × Bool)) (f : α → β) (st : Nat → α) :
    replaySwaps sws (fun idx => f (st idx)) = fun idx => f (replaySwaps sws st idx) := by
  induction sws generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, sw⟩
    simp only [replaySwaps]
    rw [applySwap_comp]
    exact ih _

private theorem replaySwaps_reverse_cancel {β : Type*} (sws : List (Nat × Nat × Bool)) (st : Nat → β) :
    replaySwaps sws.reverse (replaySwaps sws st) = st := by
  induction sws generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, sw⟩
    simp only [List.reverse_cons, replaySwaps, replaySwaps_append]
    rw [ih, applySwap_invol]

private theorem runNet_eq_replay {α : Type*} (key : α → Nat) (net : List (Nat × Nat × Bool)) (st : Nat → α) :
    runNet key net st = replaySwaps (netSwaps key net st) st := by
  induction net generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    simp only [runNet, netSwaps, replaySwaps]
    exact ih _

private theorem runNet_unchanged {α : Type*} (key : α → Nat) (net : List (Nat × Nat × Bool))
    (st : Nat → α) (idx : Nat) (h : ∀ c ∈ net, idx ≠ c.1 ∧ idx ≠ c.2.1) :
    runNet key net st idx = st idx := by
  induction net generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    have hc := h (u, v, asc) List.mem_cons_self
    simp only [runNet]
    rw [ih _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    simp only [applySwap]
    cases swapBit (key (st u)) (key (st v)) asc
    · rfl
    · simp only [↓reduceIte, hc.1, hc.2]

private theorem runNet_mono_map {α : Type*} (key : α → Nat) (f : Nat → Bool)
    (hf : ∀ x y, x ≤ y → f x = true → f y = true)
    (net : List (Nat × Nat × Bool)) (st : Nat → α) :
    (fun idx => f (key (runNet key net st idx))) =
      runNet (fun b : Bool => b.toNat) net (fun idx => f (key (st idx))) := by
  induction net generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    simp only [runNet]
    rw [ih]
    congr 1
    funext idx
    simp only [applySwap, swapBit]
    have hpair :
        (f (key (if (if asc then decide (key (st v) < key (st u)) else decide (key (st u) < key (st v)))
          then st v else st u)) =
         if (if asc then decide ((f (key (st v))).toNat < (f (key (st u))).toNat)
             else decide ((f (key (st u))).toNat < (f (key (st v))).toNat))
          then f (key (st v)) else f (key (st u))) ∧
        (f (key (if (if asc then decide (key (st v) < key (st u)) else decide (key (st u) < key (st v)))
          then st u else st v)) =
         if (if asc then decide ((f (key (st v))).toNat < (f (key (st u))).toNat)
             else decide ((f (key (st u))).toNat < (f (key (st v))).toNat))
          then f (key (st u)) else f (key (st v))) := by
      cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hlt : key (st u) < key (st v)
        · have hle : key (st u) ≤ key (st v) := Nat.le_of_lt hlt
          simp only [hlt, decide_true, ↓reduceIte]
          cases hfu : f (key (st u)) <;> cases hfv : f (key (st v))
          · simp
          · simp
          · exact absurd (hf _ _ hle hfu) (by rw [hfv]; decide +kernel)
          · simp
        · have hle : key (st v) ≤ key (st u) := Nat.le_of_not_lt hlt
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hfu : f (key (st u)) <;> cases hfv : f (key (st v))
          · simp
          · exact absurd (hf _ _ hle hfv) (by rw [hfu]; decide +kernel)
          · simp
          · simp
      · by_cases hlt : key (st v) < key (st u)
        · have hle : key (st v) ≤ key (st u) := Nat.le_of_lt hlt
          simp only [hlt, decide_true, ↓reduceIte]
          cases hfu : f (key (st u)) <;> cases hfv : f (key (st v))
          · simp
          · exact absurd (hf _ _ hle hfv) (by rw [hfu]; decide +kernel)
          · simp
          · simp
        · have hle : key (st u) ≤ key (st v) := Nat.le_of_not_lt hlt
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hfu : f (key (st u)) <;> cases hfv : f (key (st v))
          · simp
          · simp
          · exact absurd (hf _ _ hle hfu) (by rw [hfv]; decide +kernel)
          · simp
    by_cases h1 : idx = u
    · subst h1
      have hl := hpair.1
      by_cases hs1 : (if asc then decide (key (st v) < key (st idx)) else decide (key (st idx) < key (st v))) = true <;>
        by_cases hs2 : (if asc then decide ((f (key (st v))).toNat < (f (key (st idx))).toNat)
          else decide ((f (key (st idx))).toNat < (f (key (st v))).toNat)) = true <;>
        simp only [hs1, hs2, ↓reduceIte] at hl ⊢ <;> exact hl
    · by_cases h2 : idx = v
      · subst h2
        have hr := hpair.2
        by_cases hs1 : (if asc then decide (key (st idx) < key (st u)) else decide (key (st u) < key (st idx))) = true <;>
          by_cases hs2 : (if asc then decide ((f (key (st idx))).toNat < (f (key (st u))).toNat)
            else decide ((f (key (st u))).toNat < (f (key (st idx))).toNat)) = true <;>
          simp only [hs1, hs2, h1, ↓reduceIte] at hr ⊢ <;> exact hr
      · by_cases hs1 : (if asc then decide (key (st v) < key (st u)) else decide (key (st u) < key (st v))) = true <;>
          by_cases hs2 : (if asc then decide ((f (key (st v))).toNat < (f (key (st u))).toNat)
            else decide ((f (key (st u))).toNat < (f (key (st v))).toNat)) = true <;>
          simp only [hs1, hs2, h1, h2, Bool.false_eq_true, ↓reduceIte]

private def IsBitonic (off len : Nat) (g : Nat → Bool) : Prop :=
  ∃ s e, s ≤ e ∧ e ≤ len ∧
    ((∀ i < len, g (off + i) = true ↔ s ≤ i ∧ i < e) ∨
     (∀ i < len, g (off + i) = false ↔ s ≤ i ∧ i < e))

private def IsSortedBool (off len : Nat) (asc : Bool) (g : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < len →
    if asc then (g (off + i) = true → g (off + j) = true)
    else (g (off + j) = true → g (off + i) = true)

private theorem runNet_bool_const (net : List (Nat × Nat × Bool)) (off len : Nat) (v : Bool)
    (g : Nat → Bool)
    (hnet : ∀ c ∈ net, off ≤ c.1 ∧ c.1 < off + len ∧ off ≤ c.2.1 ∧ c.2.1 < off + len)
    (hg : ∀ i < len, g (off + i) = v) :
    ∀ i < len, runNet (fun b : Bool => b.toNat) net g (off + i) = v := by
  induction net generalizing g with
  | nil => exact hg
  | cons c rest ih =>
    rcases c with ⟨x, y, asc⟩
    have hc := hnet (x, y, asc) List.mem_cons_self
    dsimp only at hc
    simp only [runNet]
    apply ih _ (fun c' hc' => hnet c' (List.mem_cons_of_mem _ hc'))
    intro i hi
    simp only [applySwap]
    have hx : g x = v := by
      have e : off + (x - off) = x := by omega
      rw [← e]; exact hg (x - off) (by omega)
    have hy : g y = v := by
      have e : off + (y - off) = y := by omega
      rw [← e]; exact hg (y - off) (by omega)
    cases swapBit (g x).toNat (g y).toNat asc
    · exact hg i hi
    · simp only [↓reduceIte]
      by_cases h1 : off + i = x
      · simp [h1, hy]
      · by_cases h2 : off + i = y
        · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact hx
        · simp [h1, h2, hg i hi]

private theorem stage_eval (off h : Nat) (asc : Bool) (g : Nat → Bool) :
    ∀ m ≤ h, ∀ idx,
      let stage := (List.range m).map (fun i => (off + i, off + h + i, asc))
      runNet (fun b : Bool => b.toNat) stage g idx =
        if off ≤ idx ∧ idx < off + m then
          if asc then g idx && g (idx + h) else g idx || g (idx + h)
        else if off + h ≤ idx ∧ idx < off + h + m then
          if asc then g (idx - h) || g idx else g (idx - h) && g idx
        else g idx := by
  intro m
  induction m with
  | zero =>
    intro _ idx
    dsimp only
    simp only [List.range_zero, List.map_nil, runNet, Nat.add_zero]
    simp only [show ¬ (off ≤ idx ∧ idx < off) by omega,
      show ¬ (off + h ≤ idx ∧ idx < off + h) by omega, ↓reduceIte]
  | succ m ih =>
    intro hm idx
    dsimp only
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, runNet_append]
    simp only [runNet, applySwap, swapBit]
    have h1 := ih (by omega) (off + m)
    have h2 := ih (by omega) (off + h + m)
    have h3 := ih (by omega) idx
    have h1' : runNet (fun b : Bool => b.toNat) ((List.range m).map (fun i => (off + i, off + h + i, asc))) g (off + m) = g (off + m) := by
      rw [h1]; simp only [show ¬ (off ≤ off + m ∧ off + m < off + m) by omega,
        show ¬ (off + h ≤ off + m ∧ off + m < off + h + m) by omega, ↓reduceIte]
    have h2' : runNet (fun b : Bool => b.toNat) ((List.range m).map (fun i => (off + i, off + h + i, asc))) g (off + h + m) = g (off + h + m) := by
      rw [h2]; simp only [show ¬ (off ≤ off + h + m ∧ off + h + m < off + m) by omega,
        show ¬ (off + h ≤ off + h + m ∧ off + h + m < off + h + m) by omega, ↓reduceIte]
    rw [h1', h2']
    by_cases hidx1 : idx = off + m
    · subst hidx1
      rw [h1']
      have e1 : off + m + h = off + h + m := by omega
      have hc1 : off ≤ off + m ∧ off + m < off + (m + 1) := by omega
      simp only [hc1, ↓reduceIte, e1]
      cases asc <;> cases g (off + m) <;> cases g (off + h + m) <;> rfl
    · by_cases hidx2 : idx = off + h + m
      · subst hidx2
        rw [h2']
        have e1 : off + h + m - h = off + m := by omega
        have hc1 : ¬ (off ≤ off + h + m ∧ off + h + m < off + (m + 1)) := by omega
        have hc2 : off + h ≤ off + h + m ∧ off + h + m < off + h + (m + 1) := by omega
        have hne : off + h + m ≠ off + m := by omega
        simp only [hc1, hc2, hne, ↓reduceIte, e1]
        cases asc <;> cases g (off + m) <;> cases g (off + h + m) <;> rfl
      · have hne1 : ¬ (idx = off + m) := hidx1
        have hne2 : ¬ (idx = off + h + m) := hidx2
        have heq : (if (if asc then decide ((g (off + h + m)).toNat < (g (off + m)).toNat)
            else decide ((g (off + m)).toNat < (g (off + h + m)).toNat)) then
            if idx = off + m then g (off + h + m) else if idx = off + h + m then g (off + m)
            else runNet (fun b : Bool => b.toNat) ((List.range m).map (fun i => (off + i, off + h + i, asc))) g idx
          else runNet (fun b : Bool => b.toNat) ((List.range m).map (fun i => (off + i, off + h + i, asc))) g idx) =
          runNet (fun b : Bool => b.toNat) ((List.range m).map (fun i => (off + i, off + h + i, asc))) g idx := by
          cases (if asc then decide ((g (off + h + m)).toNat < (g (off + m)).toNat)
            else decide ((g (off + m)).toNat < (g (off + h + m)).toNat)) <;> simp [hne1, hne2]
        rw [heq, h3]
        by_cases c1 : off ≤ idx ∧ idx < off + m
        · have c1' : off ≤ idx ∧ idx < off + (m + 1) := by omega
          simp only [c1, c1', and_self, ↓reduceIte]
        · by_cases c2 : off + h ≤ idx ∧ idx < off + h + m
          · have c1' : ¬ (off ≤ idx ∧ idx < off + (m + 1)) := by omega
            have c2' : off + h ≤ idx ∧ idx < off + h + (m + 1) := by omega
            simp only [c1, c2, c1', c2', and_self, ↓reduceIte]
          · have c1' : ¬ (off ≤ idx ∧ idx < off + (m + 1)) := by omega
            have c2' : ¬ (off + h ≤ idx ∧ idx < off + h + (m + 1)) := by omega
            simp only [c1, c2, c1', c2', and_self, ↓reduceIte]

private theorem bitonic_split_true (off h : Nat) (g : Nat → Bool) (hb : IsBitonic off (2 * h) g) :
    let lo : Nat → Bool := fun idx => g idx && g (idx + h)
    let hi : Nat → Bool := fun idx => g (idx - h) || g idx
    IsBitonic off h lo ∧ IsBitonic (off + h) h hi ∧
      ((∀ i < h, lo (off + i) = false) ∨ (∀ i < h, hi (off + h + i) = true)) := by
  intro lo hi
  rcases hb with ⟨s, e, hse, he2h, htr | hfa⟩
  · by_cases hlen : e - s ≤ h
    · have hlo_all : ∀ i < h, lo (off + i) = false := by
        intro i hi_lt
        dsimp only [lo]
        cases h1 : g (off + i) with
        | false => rfl
        | true =>
          have hi1 := (htr i (by omega)).mp h1
          cases h2 : g (off + i + h) with
          | false => rfl
          | true =>
            have e1 : off + i + h = off + (h + i) := by omega
            rw [e1] at h2
            have hi2 := (htr (h + i) (by omega)).mp h2
            omega
      refine ⟨⟨0, 0, Nat.le_refl 0, Nat.zero_le h, Or.inl (fun i hi_lt => by rw [hlo_all i hi_lt]; simp)⟩,
        ?_, Or.inl hlo_all⟩
      have hhi_iff : ∀ i < h, hi (off + h + i) = true ↔ (s ≤ i ∧ i < e) ∨ (s ≤ h + i ∧ h + i < e) := by
        intro i hi_lt
        dsimp only [hi]
        have e1 : off + h + i - h = off + i := by omega
        have e2 : off + h + i = off + (h + i) := by omega
        rw [e1, e2, Bool.or_eq_true, htr i (by omega), htr (h + i) (by omega)]
      by_cases heh : e ≤ h
      · exact ⟨s, e, hse, heh, Or.inl (fun i hi_lt => by rw [hhi_iff i hi_lt]; omega)⟩
      · by_cases hhs : h ≤ s
        · exact ⟨s - h, e - h, by omega, by omega, Or.inl (fun i hi_lt => by rw [hhi_iff i hi_lt]; omega)⟩
        · refine ⟨e - h, s, by omega, by omega, Or.inr (fun i hi_lt => ?_)⟩
          have h1 := hhi_iff i hi_lt
          cases hval : hi (off + h + i) with
          | false =>
            have hnt : ¬ ((s ≤ i ∧ i < e) ∨ (s ≤ h + i ∧ h + i < e)) := fun hp => by
              have := h1.mpr hp; rw [hval] at this; cases this
            constructor
            · intro _; omega
            · intro _; rfl
          | true =>
            have ht := h1.mp hval
            constructor
            · intro hc; cases hc
            · intro hr; omega
    · have hhi_all : ∀ i < h, hi (off + h + i) = true := by
        intro i hi_lt
        dsimp only [hi]
        have e1 : off + h + i - h = off + i := by omega
        have e2 : off + h + i = off + (h + i) := by omega
        rw [e1, e2, Bool.or_eq_true, htr i (by omega), htr (h + i) (by omega)]
        omega
      refine ⟨⟨s, e - h, by omega, by omega, Or.inl (fun i hi_lt => ?_)⟩,
        ⟨0, h, Nat.zero_le h, Nat.le_refl h, Or.inl (fun i hi_lt => by rw [hhi_all i hi_lt]; simp [hi_lt])⟩,
        Or.inr hhi_all⟩
      dsimp only [lo]
      have e1 : off + i + h = off + (h + i) := by omega
      rw [e1, Bool.and_eq_true, htr i (by omega), htr (h + i) (by omega)]
      omega
  · by_cases hlen : e - s ≤ h
    · have hhi_all : ∀ i < h, hi (off + h + i) = true := by
        intro i hi_lt
        dsimp only [hi]
        have e1 : off + h + i - h = off + i := by omega
        have e2 : off + h + i = off + (h + i) := by omega
        rw [e1, e2]
        cases h1 : g (off + i) with
        | true => rfl
        | false =>
          have hi1 := (hfa i (by omega)).mp h1
          cases h2 : g (off + (h + i)) with
          | true => rfl
          | false =>
            have hi2 := (hfa (h + i) (by omega)).mp h2
            omega
      refine ⟨?_, ⟨0, h, Nat.zero_le h, Nat.le_refl h, Or.inl (fun i hi_lt => by rw [hhi_all i hi_lt]; simp [hi_lt])⟩,
        Or.inr hhi_all⟩
      have hlo_iff : ∀ i < h, lo (off + i) = false ↔ (s ≤ i ∧ i < e) ∨ (s ≤ h + i ∧ h + i < e) := by
        intro i hi_lt
        dsimp only [lo]
        have e1 : off + i + h = off + (h + i) := by omega
        rw [e1, Bool.and_eq_false_iff, hfa i (by omega), hfa (h + i) (by omega)]
      by_cases heh : e ≤ h
      · exact ⟨s, e, hse, heh, Or.inr (fun i hi_lt => by rw [hlo_iff i hi_lt]; omega)⟩
      · by_cases hhs : h ≤ s
        · exact ⟨s - h, e - h, by omega, by omega, Or.inr (fun i hi_lt => by rw [hlo_iff i hi_lt]; omega)⟩
        · refine ⟨e - h, s, by omega, by omega, Or.inl (fun i hi_lt => ?_)⟩
          have h1 := hlo_iff i hi_lt
          cases hval : lo (off + i) with
          | true =>
            have hnf : ¬ ((s ≤ i ∧ i < e) ∨ (s ≤ h + i ∧ h + i < e)) := fun hp => by
              have := h1.mpr hp; rw [hval] at this; cases this
            constructor
            · intro _; omega
            · intro _; rfl
          | false =>
            have hf := h1.mp hval
            constructor
            · intro hc; cases hc
            · intro hr; omega
    · have hlo_all : ∀ i < h, lo (off + i) = false := by
        intro i hi_lt
        dsimp only [lo]
        have e1 : off + i + h = off + (h + i) := by omega
        rw [e1, Bool.and_eq_false_iff, hfa i (by omega), hfa (h + i) (by omega)]
        omega
      refine ⟨⟨0, 0, Nat.le_refl 0, Nat.zero_le h, Or.inl (fun i hi_lt => by rw [hlo_all i hi_lt]; simp)⟩,
        ⟨s, e - h, by omega, by omega, Or.inr (fun i hi_lt => ?_)⟩,
        Or.inl hlo_all⟩
      dsimp only [hi]
      have e1 : off + h + i - h = off + i := by omega
      have e2 : off + h + i = off + (h + i) := by omega
      rw [e1, e2, Bool.or_eq_false_iff, hfa i (by omega), hfa (h + i) (by omega)]
      omega

private theorem bitonicMerge_sorted (off : Nat) : ∀ k asc (g : Nat → Bool),
    IsBitonic off (2 ^ k) g →
    IsSortedBool off (2 ^ k) asc (runNet (fun b : Bool => b.toNat) (bitonicMerge off k asc) g)
  | 0, asc, g, _ => by
    intro i j hij hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    cases asc <;> exact fun h => h
  | k + 1, asc, g, hb => by
    let h := 2 ^ k
    have h2 : 2 ^ (k + 1) = 2 * h := by dsimp [h]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2] at hb ⊢
    simp only [bitonicMerge, runNet_append]
    let stage := (List.range h).map (fun i => (off + i, off + h + i, asc))
    let g1 := runNet (fun b : Bool => b.toNat) stage g
    let g2 := runNet (fun b : Bool => b.toNat) (bitonicMerge off k asc) g1
    let g3 := runNet (fun b : Bool => b.toNat) (bitonicMerge (off + h) k asc) g2
    change IsSortedBool off (2 * h) asc g3
    have hstage := stage_eval off h asc g h (Nat.le_refl h)
    have hg1_L : ∀ i < h, g1 (off + i) = if asc then g (off + i) && g (off + i + h) else g (off + i) || g (off + i + h) := by
      intro i hi_lt
      have hs := hstage (off + i)
      dsimp only at hs
      have hc1 : off ≤ off + i ∧ off + i < off + h := by omega
      simp only [hc1, and_self, ↓reduceIte] at hs
      exact hs
    have hg1_R : ∀ i < h, g1 (off + h + i) = if asc then g (off + h + i - h) || g (off + h + i) else g (off + h + i - h) && g (off + h + i) := by
      intro i hi_lt
      have hs := hstage (off + h + i)
      dsimp only at hs
      have hc1 : ¬ (off ≤ off + h + i ∧ off + h + i < off + h) := by omega
      have hc2 : off + h ≤ off + h + i ∧ off + h + i < off + h + h := by omega
      simp only [hc1, hc2, and_self, ↓reduceIte] at hs
      exact hs
    have hsp := bitonic_split_true off h g hb
    have hleft_bit : IsBitonic off h g1 := by
      cases asc with
      | true =>
        rcases hsp.1 with ⟨s, e, h1, h2', h3⟩
        refine ⟨s, e, h1, h2', ?_⟩
        rcases h3 with h3 | h3
        · left
          intro i hi_lt
          rw [hg1_L i hi_lt]
          exact h3 i hi_lt
        · right
          intro i hi_lt
          rw [hg1_L i hi_lt]
          exact h3 i hi_lt
      | false =>
        rcases hsp.2.1 with ⟨s, e, h1, h2', h3⟩
        refine ⟨s, e, h1, h2', ?_⟩
        rcases h3 with h3 | h3
        · left
          intro i hi_lt
          have e1 : off + h + i - h = off + i := by omega
          have e2 : off + h + i = off + i + h := by omega
          have h3' := h3 i hi_lt
          dsimp only at h3'
          rw [e1, e2] at h3'
          rw [hg1_L i hi_lt]
          exact h3'
        · right
          intro i hi_lt
          have e1 : off + h + i - h = off + i := by omega
          have e2 : off + h + i = off + i + h := by omega
          have h3' := h3 i hi_lt
          dsimp only at h3'
          rw [e1, e2] at h3'
          rw [hg1_L i hi_lt]
          exact h3'
    have hright_bit : IsBitonic (off + h) h g2 := by
      have hg2_eq : ∀ i < h, g2 (off + h + i) = g1 (off + h + i) := by
        intro i hi_lt
        apply runNet_unchanged
        intro c hc
        have hm := bitonicMerge_mem off k asc c hc
        dsimp only [h] at hi_lt ⊢
        omega
      cases asc with
      | true =>
        rcases hsp.2.1 with ⟨s, e, h1, h2', h3⟩
        refine ⟨s, e, h1, h2', ?_⟩
        rcases h3 with h3 | h3
        · left
          intro i hi_lt
          rw [hg2_eq i hi_lt, hg1_R i hi_lt]
          exact h3 i hi_lt
        · right
          intro i hi_lt
          rw [hg2_eq i hi_lt, hg1_R i hi_lt]
          exact h3 i hi_lt
      | false =>
        rcases hsp.1 with ⟨s, e, h1, h2', h3⟩
        refine ⟨s, e, h1, h2', ?_⟩
        rcases h3 with h3 | h3
        · left
          intro i hi_lt
          have e1 : off + h + i - h = off + i := by omega
          have e2 : off + h + i = off + i + h := by omega
          rw [hg2_eq i hi_lt, hg1_R i hi_lt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [e1, e2]
          exact h3 i hi_lt
        · right
          intro i hi_lt
          have e1 : off + h + i - h = off + i := by omega
          have e2 : off + h + i = off + i + h := by omega
          rw [hg2_eq i hi_lt, hg1_R i hi_lt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [e1, e2]
          exact h3 i hi_lt
    have hsL : IsSortedBool off h asc g2 := bitonicMerge_sorted off k asc g1 hleft_bit
    have hsR : IsSortedBool (off + h) h asc g3 := bitonicMerge_sorted (off + h) k asc g2 hright_bit
    have hg3_left : ∀ i < h, g3 (off + i) = g2 (off + i) := by
      intro i hi_lt
      apply runNet_unchanged
      intro c hc
      have hm := bitonicMerge_mem (off + h) k asc c hc
      dsimp only [h] at hi_lt ⊢
      omega
    have hnetL : ∀ c ∈ bitonicMerge off k asc, off ≤ c.1 ∧ c.1 < off + h ∧ off ≤ c.2.1 ∧ c.2.1 < off + h := by
      intro c hc; have hm := bitonicMerge_mem off k asc c hc; dsimp [h]; omega
    have hnetR : ∀ c ∈ bitonicMerge (off + h) k asc,
        off + h ≤ c.1 ∧ c.1 < off + h + h ∧ off + h ≤ c.2.1 ∧ c.2.1 < off + h + h := by
      intro c hc; have hm := bitonicMerge_mem (off + h) k asc c hc; dsimp [h]; omega
    intro i j hij hj
    by_cases hjh : j < h
    · rw [hg3_left i (by omega), hg3_left j hjh]
      exact hsL i j hij hjh
    · by_cases hih : h ≤ i
      · have ei : off + i = off + h + (i - h) := by omega
        have ej : off + j = off + h + (j - h) := by omega
        rw [ei, ej]
        exact hsR (i - h) (j - h) (by omega) (by omega)
      · have hi_lt : i < h := by omega
        have hj_lt : j - h < h := by omega
        have ej : off + j = off + h + (j - h) := by omega
        rw [hg3_left i hi_lt, ej]
        cases asc with
        | true =>
          simp only [↓reduceIte]
          rcases hsp.2.2 with hlo | hhi
          · have hg1L : ∀ x < h, g1 (off + x) = false := by
              intro x hx
              rw [hg1_L x hx]
              exact hlo x hx
            have hg2i : g2 (off + i) = false :=
              runNet_bool_const (bitonicMerge off k true) off h false g1 hnetL hg1L i hi_lt
            intro ht; rw [hg2i] at ht; cases ht
          · have hg2R : ∀ x < h, g2 (off + h + x) = true := by
              intro x hx
              have heq : g2 (off + h + x) = g1 (off + h + x) := by
                apply runNet_unchanged; intro c hc; have hm := bitonicMerge_mem off k true c hc; dsimp [h] at hx ⊢; omega
              rw [heq, hg1_R x hx]
              exact hhi x hx
            intro _
            exact runNet_bool_const (bitonicMerge (off + h) k true) (off + h) h true g2 hnetR hg2R (j - h) hj_lt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hsp.2.2 with hlo | hhi
          · have hg2R : ∀ x < h, g2 (off + h + x) = false := by
              intro x hx
              have heq : g2 (off + h + x) = g1 (off + h + x) := by
                apply runNet_unchanged; intro c hc; have hm := bitonicMerge_mem off k false c hc; dsimp [h] at hx ⊢; omega
              rw [heq, hg1_R x hx]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have e1 : off + h + x - h = off + x := by omega
              have e2 : off + h + x = off + x + h := by omega
              rw [e1, e2]
              exact hlo x hx
            have hg3j : g3 (off + h + (j - h)) = false :=
              runNet_bool_const (bitonicMerge (off + h) k false) (off + h) h false g2 hnetR hg2R (j - h) hj_lt
            intro ht; rw [hg3j] at ht; cases ht
          · have hg1L : ∀ x < h, g1 (off + x) = true := by
              intro x hx
              rw [hg1_L x hx]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have e1 : off + h + x - h = off + x := by omega
              have e2 : off + h + x = off + x + h := by omega
              have hhi' := hhi x hx
              dsimp only at hhi'
              rw [e1, e2] at hhi'
              exact hhi'
            intro _
            exact runNet_bool_const (bitonicMerge off k false) off h true g1 hnetL hg1L i hi_lt

private theorem sorted_asc_desc_bitonic (off h : Nat) (g : Nat → Bool)
    (hL : IsSortedBool off h true g) (hR : IsSortedBool (off + h) h false g) :
    IsBitonic off (2 * h) g := by
  have hexL : ∃ s ≤ h, ∀ i < h, g (off + i) = true ↔ s ≤ i := by
    have hgenL : ∀ n, IsSortedBool off n true g → ∃ s ≤ n, ∀ i < n, g (off + i) = true ↔ s ≤ i := by
      intro n
      induction n with
      | zero => intro _; exact ⟨0, Nat.le_refl 0, fun i hi => by omega⟩
      | succ m ih =>
        intro hLm
        rcases ih (fun i j hij hj => hLm i j hij (by omega)) with ⟨s, hsm, hs⟩
        cases hgm : g (off + m) with
        | false =>
          refine ⟨m + 1, Nat.le_refl _, fun i hi => ?_⟩
          constructor
          · intro ht
            by_cases him : i = m
            · subst him; rw [hgm] at ht; cases ht
            · have hgt := hLm i m (by omega) (by omega)
              simp only [↓reduceIte] at hgt
              have := hgt ht; rw [hgm] at this; cases this
          · intro hc; omega
        | true =>
          refine ⟨s, by omega, fun i hi => ?_⟩
          by_cases him : i = m
          · subst i; rw [hgm]; simp [show s ≤ m from hsm]
          · exact hs i (by omega)
    exact hgenL h hL
  have hexR : ∃ e ≤ h, ∀ i < h, g (off + h + i) = true ↔ i < e := by
    have hgen : ∀ n (g' : Nat → Bool), IsSortedBool 0 n false g' →
        ∃ e ≤ n, ∀ i < n, g' i = true ↔ i < e := by
      intro n g'
      induction n with
      | zero => intro _; exact ⟨0, Nat.le_refl 0, fun i hi => by omega⟩
      | succ m ih =>
        intro hg'
        rcases ih (fun i j hij hj => hg' i j hij (by omega)) with ⟨e, hem, he⟩
        cases hgm : g' m with
        | false =>
          refine ⟨e, by omega, fun i hi => ?_⟩
          by_cases him : i = m
          · subst i; rw [hgm]; simp [show ¬ m < e by omega]
          · exact he i (by omega)
        | true =>
          refine ⟨m + 1, Nat.le_refl _, fun i hi => ?_⟩
          constructor
          · intro _; omega
          · intro _
            have := hg' i m (by omega) (by omega)
            simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at this
            exact this hgm
    have hR' : IsSortedBool 0 h false (fun i => g (off + h + i)) := by
      intro i j hij hj
      simpa only [Nat.zero_add] using hR i j hij hj
    exact hgen h (fun i => g (off + h + i)) hR'
  rcases hexL with ⟨s, hsh, hs⟩
  rcases hexR with ⟨e, heh, he⟩
  refine ⟨s, h + e, by omega, by omega, Or.inl (fun i hi => ?_)⟩
  by_cases hih : i < h
  · rw [hs i hih]
    omega
  · have e1 : off + i = off + h + (i - h) := by omega
    rw [e1, he (i - h) (by omega)]
    omega

private theorem bitonicSort_sorted_bool (off : Nat) : ∀ k asc (g : Nat → Bool),
    IsSortedBool off (2 ^ k) asc (runNet (fun b : Bool => b.toNat) (bitonicSort off k asc) g)
  | 0, asc, g => by
    intro i j hij hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    cases asc <;> exact fun h => h
  | k + 1, asc, g => by
    let h := 2 ^ k
    simp only [bitonicSort, runNet_append]
    let g1 := runNet (fun b : Bool => b.toNat) (bitonicSort off k true) g
    let g2 := runNet (fun b : Bool => b.toNat) (bitonicSort (off + h) k false) g1
    have hsL : IsSortedBool off h true g1 := bitonicSort_sorted_bool off k true g
    have hsR : IsSortedBool (off + h) h false g2 := bitonicSort_sorted_bool (off + h) k false g1
    have hg2L : IsSortedBool off h true g2 := by
      intro i j hij hj
      have e1 : g2 (off + i) = g1 (off + i) := by
        apply runNet_unchanged; intro c hc; have hm := bitonicSort_mem (off + h) k false c hc; dsimp [h] at hij hj ⊢; omega
      have e2 : g2 (off + j) = g1 (off + j) := by
        apply runNet_unchanged; intro c hc; have hm := bitonicSort_mem (off + h) k false c hc; dsimp [h] at hj ⊢; omega
      rw [e1, e2]
      exact hsL i j hij hj
    have hbit : IsBitonic off (2 ^ (k + 1)) g2 := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact sorted_asc_desc_bitonic off h g2 hg2L hsR
    exact bitonicMerge_sorted off (k + 1) asc g2 hbit

private theorem bitonicSort_sorted {α : Type*} (key : α → Nat) (p : Nat) (st : Nat → α) :
    ∀ i j, i ≤ j → j < 2 ^ p →
      key (runNet key (bitonicSort 0 p true) st i) ≤ key (runNet key (bitonicSort 0 p true) st j) := by
  intro i j hij hj
  let T := key (runNet key (bitonicSort 0 p true) st i)
  let f : Nat → Bool := fun x => decide (T ≤ x)
  have hf : ∀ x y, x ≤ y → f x = true → f y = true := by
    intro x y hxy hx
    simp only [f, decide_eq_true_eq] at hx ⊢
    omega
  have hs := bitonicSort_sorted_bool 0 p true (fun idx => f (key (st idx))) i j hij hj
  simp only [Nat.zero_add, ↓reduceIte] at hs
  rw [← runNet_mono_map key f hf] at hs
  have hiT : f (key (runNet key (bitonicSort 0 p true) st i)) = true := by
    simp [f, T]
  have hjT := hs hiT
  simp only [f, decide_eq_true_eq] at hjT
  exact hjT

end Bitonic

namespace Lookup049

open Build049 Bitonic
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private structure Rec (a b : Nat) where
  keyBit : Nat → Bool
  valBit : Fin b → Bool

private def recKey {a b : Nat} (r : Rec a b) : Nat :=
  bitsVal r.keyBit (a + 2)

private def netCircuit {n a b : Nat} {A : Set (Sig n)} (N : Nat)
    (net : List (Nat × Nat × Bool))
    (hnet : ∀ c ∈ net, c.1 < N ∧ c.2.1 < N)
    (st0 : (Fin n → Bool) → Nat → Rec a b)
    (hK : ∀ idx < N, ∀ j < a + 2, (fun v => (st0 v idx).keyBit j) ∈ A)
    (hV : ∀ idx < N, ∀ j : Fin b, (fun v => (st0 v idx).valBit j) ∈ A)
    (hfalse : (fun _ => false) ∈ A) :
    Build A
      ({f | ∃ idx < N, ∃ j < a + 2, f = fun v => (runNet recKey net (st0 v) idx).keyBit j} ∪
       {f | ∃ idx < N, ∃ j : Fin b, f = fun v => (runNet recKey net (st0 v) idx).valBit j} ∪
       {f | ∃ t < net.length,
         f = (fun v => ((netSwaps recKey net (st0 v)).getD t (0, 0, false)).2.2) ∨
         f = (fun v => !(((netSwaps recKey net (st0 v)).getD t (0, 0, false)).2.2))})
      (net.length * (11 * a + 6 * b + 23)) := by
  induction net generalizing st0 A with
  | nil =>
    refine relax (idle ?_) le_rfl le_rfl (by simp)
    rintro f ((⟨idx, hidx, j, hj, rfl⟩ | ⟨idx, hidx, j, rfl⟩) | ⟨t, ht, _⟩)
    · exact hK idx hidx j hj
    · exact hV idx hidx j
    · simp at ht
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    have hc := hnet (u, v, asc) List.mem_cons_self
    let swSig : Sig n := fun x =>
      swapBit (recKey (st0 x u)) (recKey (st0 x v)) asc
    have Hsw : Build A {swSig} (5 * (a + 2)) := by
      cases asc with
      | true =>
        exact ltWordG (fun j x => (st0 x v).keyBit j) (fun j x => (st0 x u).keyBit j) (a + 2)
          (fun j hj => hK v hc.2 j hj) (fun j hj => hK u hc.1 j hj) hfalse
      | false =>
        exact ltWordG (fun j x => (st0 x u).keyBit j) (fun j x => (st0 x v).keyBit j) (a + 2)
          (fun j hj => hK u hc.1 j hj) (fun j hj => hK v hc.2 j hj) hfalse
    let nswSig : Sig n := nt swSig
    have Hnsw : Build (A ∪ {swSig}) {nswSig} 1 := notG (Or.inr rfl)
    let st1 : (Fin n → Bool) → Nat → Rec a b := fun x => applySwap u v (swSig x) (st0 x)
    let A1 := A ∪ ({swSig} ∪ {nswSig})
    have hsw1 : swSig ∈ A1 := Or.inr (Or.inl rfl)
    have hnsw1 : nswSig ∈ A1 := Or.inr (Or.inr rfl)
    let K1 : Fin (a + 2) → Sig n := fun j x => (st1 x u).keyBit j.val
    let K2 : Fin (a + 2) → Sig n := fun j x => (st1 x v).keyBit j.val
    let V1 : Fin b → Sig n := fun j x => (st1 x u).valBit j
    let V2 : Fin b → Sig n := fun j x => (st1 x v).valBit j
    have HK1 : Build A1 (Set.range K1) ((a + 2) * 3) := finG K1 3 fun j => by
      have he : K1 j = fun x => if swSig x then (st0 x v).keyBit j.val else (st0 x u).keyBit j.val := by
        funext x
        simp only [K1, st1, applySwap]
        cases swSig x <;> simp
      rw [he]
      exact muxG hsw1 hnsw1 (Or.inl (hK v hc.2 j.val j.isLt)) (Or.inl (hK u hc.1 j.val j.isLt)) (fun _ => rfl)
    have HK2 : Build (A1 ∪ Set.range K1) (Set.range K2) ((a + 2) * 3) := finG K2 3 fun j => by
      have he : K2 j = fun x => if swSig x then (st0 x u).keyBit j.val else (st0 x v).keyBit j.val := by
        funext x
        simp only [K2, st1, applySwap]
        by_cases huv : v = u
        · subst huv; cases swSig x <;> simp
        · cases swSig x <;> simp [huv]
      rw [he]
      exact muxG (Or.inl hsw1) (Or.inl hnsw1) (Or.inl (Or.inl (hK u hc.1 j.val j.isLt)))
        (Or.inl (Or.inl (hK v hc.2 j.val j.isLt))) (fun _ => rfl)
    have HV1 : Build (A1 ∪ (Set.range K1 ∪ Set.range K2)) (Set.range V1) (b * 3) := finG V1 3 fun j => by
      have he : V1 j = fun x => if swSig x then (st0 x v).valBit j else (st0 x u).valBit j := by
        funext x
        simp only [V1, st1, applySwap]
        cases swSig x <;> simp
      rw [he]
      exact muxG (Or.inl hsw1) (Or.inl hnsw1) (Or.inl (Or.inl (hV v hc.2 j)))
        (Or.inl (Or.inl (hV u hc.1 j))) (fun _ => rfl)
    have HV2 : Build (A1 ∪ ((Set.range K1 ∪ Set.range K2) ∪ Set.range V1)) (Set.range V2) (b * 3) := finG V2 3 fun j => by
      have he : V2 j = fun x => if swSig x then (st0 x u).valBit j else (st0 x v).valBit j := by
        funext x
        simp only [V2, st1, applySwap]
        by_cases huv : v = u
        · subst huv; cases swSig x <;> simp
        · cases swSig x <;> simp [huv]
      rw [he]
      exact muxG (Or.inl hsw1) (Or.inl hnsw1) (Or.inl (Or.inl (hV u hc.1 j)))
        (Or.inl (Or.inl (hV v hc.2 j))) (fun _ => rfl)
    let B1 := ({swSig} ∪ {nswSig}) ∪ (((Set.range K1 ∪ Set.range K2) ∪ Set.range V1) ∪ Set.range V2)
    have Hstep : Build A B1 (11 * a + 6 * b + 23) := by
      have H0 := seq Hsw Hnsw
      have H1 := seq (seq (seq HK1 HK2) HV1) HV2
      have H01 := seq H0 H1
      exact relax H01 le_rfl le_rfl (by omega)
    have hK1 : ∀ idx < N, ∀ j < a + 2, (fun x => (st1 x idx).keyBit j) ∈ A ∪ B1 := by
      intro idx hidx j hj
      by_cases hu : idx = u
      · subst hu; exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨⟨j, hj⟩, rfl⟩))))
      · by_cases hv : idx = v
        · subst hv; exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨⟨j, hj⟩, rfl⟩))))
        · have he : (fun x => (st1 x idx).keyBit j) = (fun x => (st0 x idx).keyBit j) := by
            funext x; simp only [st1, applySwap]; cases swSig x <;> simp [hu, hv]
          rw [he]; exact Or.inl (hK idx hidx j hj)
    have hV1 : ∀ idx < N, ∀ j : Fin b, (fun x => (st1 x idx).valBit j) ∈ A ∪ B1 := by
      intro idx hidx j
      by_cases hu : idx = u
      · subst hu; exact Or.inr (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))
      · by_cases hv : idx = v
        · subst hv; exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
        · have he : (fun x => (st1 x idx).valBit j) = (fun x => (st0 x idx).valBit j) := by
            funext x; simp only [st1, applySwap]; cases swSig x <;> simp [hu, hv]
          rw [he]; exact Or.inl (hV idx hidx j)
    have Hrest := ih (fun c' hc' => hnet c' (List.mem_cons_of_mem _ hc')) st1 hK1 hV1 (Or.inl hfalse)
    have Htot := seq Hstep Hrest
    refine relax Htot le_rfl ?_ ?_
    · rintro f ((⟨idx, hidx, j, hj, rfl⟩ | ⟨idx, hidx, j, rfl⟩) | ⟨t, ht, hft⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨idx, hidx, j, hj, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨idx, hidx, j, rfl⟩))
      · cases t with
        | zero =>
          rcases hft with rfl | rfl
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr rfl))
        | succ t =>
          simp only [List.length_cons] at ht
          exact Or.inr (Or.inr ⟨t, by omega, hft⟩)
    · simp only [List.length_cons]
      rw [Nat.succ_mul rest.length, Nat.add_comm]

private def scanStep {n b : Nat} (N : Nat)
    (st : (Fin n → Bool) → Nat → Rec a b) : Nat → (Fin n → Bool) → (Fin b → Bool) × (Nat → Fin b → Bool)
  | 0, _ => (fun _ => false, fun _ _ => false)
  | t + 1, x =>
    let prev := scanStep N st t x
    let isTab := !((st x t).keyBit (a + 1)) && !((st x t).keyBit 0)
    let cur' := fun j => if isTab then (st x t).valBit j else prev.1 j
    (cur', fun idx => if idx = t then cur' else prev.2 idx)

private theorem scanCircuit {n a b : Nat} {A : Set (Sig n)} (N : Nat)
    (st : (Fin n → Bool) → Nat → Rec a b)
    (hK : ∀ idx < N, ∀ j < a + 2, (fun v => (st v idx).keyBit j) ∈ A)
    (hV : ∀ idx < N, ∀ j : Fin b, (fun v => (st v idx).valBit j) ∈ A)
    (hfalse : (fun _ => false) ∈ A) :
    ∀ m ≤ N,
      Build A
        ({f | ∃ j : Fin b, f = fun v => (scanStep N st m v).1 j} ∪
         {f | ∃ idx < m, ∃ j : Fin b, f = fun v => (scanStep N st m v).2 idx j})
        (m * (3 * b + 4)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine relax (idle ?_) le_rfl le_rfl (by simp)
    rintro f (⟨j, rfl⟩ | ⟨idx, hidx, _⟩)
    · exact hfalse
    · omega
  | succ m ih =>
    intro hm
    have Hprev := ih (by omega)
    let Bprev :=
      {f | ∃ j : Fin b, f = fun v => (scanStep N st m v).1 j} ∪
      {f | ∃ idx < m, ∃ j : Fin b, f = fun v => (scanStep N st m v).2 idx j}
    let A1 := A ∪ Bprev
    let dSig : Sig n := fun v => (st v m).keyBit (a + 1)
    let tSig : Sig n := fun v => (st v m).keyBit 0
    have hd : dSig ∈ A1 := Or.inl (hK m (by omega) (a + 1) (by omega))
    have ht : tSig ∈ A1 := Or.inl (hK m (by omega) 0 (by omega))
    have Hnd : Build A1 {nt dSig} 1 := notG hd
    have Hnt : Build (A1 ∪ {nt dSig}) {nt tSig} 1 := notG (Or.inl ht)
    let isTab : Sig n := an (nt dSig) (nt tSig)
    have HisTab : Build (A1 ∪ ({nt dSig} ∪ {nt tSig})) {isTab} 1 :=
      andG (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    let nisTab : Sig n := nt isTab
    have HnisTab : Build (A1 ∪ (({nt dSig} ∪ {nt tSig}) ∪ {isTab})) {nisTab} 1 :=
      notG (Or.inr (Or.inr rfl))
    let curF : Fin b → Sig n := fun j v => (scanStep N st (m + 1) v).1 j
    let A2 := A1 ∪ ((({nt dSig} ∪ {nt tSig}) ∪ {isTab}) ∪ {nisTab})
    have Hcur : Build A2 (Set.range curF) (b * 3) := finG curF 3 fun j => by
      have he : curF j = fun v => if isTab v then (st v m).valBit j else (scanStep N st m v).1 j := rfl
      rw [he]
      exact muxG (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
        (Or.inl (Or.inl (hV m (by omega) j)))
        (Or.inl (Or.inr (Or.inl ⟨j, rfl⟩)))
        (fun _ => rfl)
    have Hstep := seq (seq (seq (seq Hnd Hnt) HisTab) HnisTab) Hcur
    have Htot := seq Hprev Hstep
    refine relax Htot le_rfl ?_ ?_
    · rintro f (⟨j, rfl⟩ | ⟨idx, hidx, j, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · by_cases hjm : idx = m
        · subst hjm
          exact Or.inr (Or.inr ⟨j, by funext v; simp [curF, scanStep]⟩)
        · exact Or.inl (Or.inr ⟨idx, by omega, j, by funext v; simp [scanStep, hjm]⟩)
    · rw [Nat.succ_mul m]
      omega

private theorem replayCircuit {n b : Nat} {A : Set (Sig n)} (N : Nat)
    (sws : (Fin n → Bool) → List (Nat × Nat × Bool))
    (L : Nat) (hL : ∀ v, (sws v).length = L)
    (hidx_fixed : ∀ t < L, ∃ u v, u < N ∧ v < N ∧
      ∀ x, ((sws x).getD t (0, 0, false)).1 = u ∧ ((sws x).getD t (0, 0, false)).2.1 = v)
    (hsw_mem : ∀ t < L,
      (fun x => ((sws x).getD t (0, 0, false)).2.2) ∈ A ∧
      (fun x => !(((sws x).getD t (0, 0, false)).2.2)) ∈ A)
    (ans0 : (Fin n → Bool) → Nat → Fin b → Bool)
    (hA0 : ∀ idx < N, ∀ j : Fin b, (fun x => ans0 x idx j) ∈ A) :
    Build A {f | ∃ idx < N, ∃ j : Fin b, f = fun x => replaySwaps (sws x) (ans0 x) idx j} (L * (6 * b)) := by
  induction L generalizing sws ans0 A with
  | zero =>
    refine relax (idle ?_) le_rfl le_rfl (by simp)
    rintro f ⟨idx, hidx, j, rfl⟩
    have he : (fun x => replaySwaps (sws x) (ans0 x) idx j) = (fun x => ans0 x idx j) := by
      funext x
      have hnil : sws x = [] := List.eq_nil_of_length_eq_zero (hL x)
      rw [hnil]
      rfl
    rw [he]
    exact hA0 idx hidx j
  | succ L ih =>
    rcases hidx_fixed 0 (Nat.zero_lt_succ L) with ⟨u, v, hu, hv, huv⟩
    let swSig : Sig n := fun x => ((sws x).getD 0 (0, 0, false)).2.2
    let nswSig : Sig n := fun x => !(((sws x).getD 0 (0, 0, false)).2.2)
    have hsw0 := hsw_mem 0 (Nat.zero_lt_succ L)
    let ans1 : (Fin n → Bool) → Nat → Fin b → Bool := fun x => applySwap u v (swSig x) (ans0 x)
    let V1 : Fin b → Sig n := fun j x => ans1 x u j
    let V2 : Fin b → Sig n := fun j x => ans1 x v j
    have HV1 : Build A (Set.range V1) (b * 3) := finG V1 3 fun j => by
      have he : V1 j = fun x => if swSig x then ans0 x v j else ans0 x u j := by
        funext x; simp only [V1, ans1, applySwap]; cases swSig x <;> simp
      rw [he]
      exact muxG hsw0.1 hsw0.2 (hA0 v hv j) (hA0 u hu j) (fun _ => rfl)
    have HV2 : Build (A ∪ Set.range V1) (Set.range V2) (b * 3) := finG V2 3 fun j => by
      have he : V2 j = fun x => if swSig x then ans0 x u j else ans0 x v j := by
        funext x
        simp only [V2, ans1, applySwap]
        by_cases hvu : v = u
        · subst hvu; cases swSig x <;> simp
        · cases swSig x <;> simp [hvu]
      rw [he]
      exact muxG (Or.inl hsw0.1) (Or.inl hsw0.2) (Or.inl (hA0 u hu j)) (Or.inl (hA0 v hv j)) (fun _ => rfl)
    have Hstep := seq HV1 HV2
    let sws' : (Fin n → Bool) → List (Nat × Nat × Bool) := fun x => (sws x).tail
    have hL' : ∀ x, (sws' x).length = L := by
      intro x; simp [sws', List.length_tail, hL x]
    have hget_tail : ∀ t < L, ∀ x, (sws' x).getD t (0, 0, false) = (sws x).getD (t + 1) (0, 0, false) := by
      intro t ht x
      cases hs : sws x with
      | nil => have := hL x; rw [hs] at this; simp at this
      | cons c cs => simp [sws', hs]
    have hidx' : ∀ t < L, ∃ u' v', u' < N ∧ v' < N ∧
        ∀ x, ((sws' x).getD t (0, 0, false)).1 = u' ∧ ((sws' x).getD t (0, 0, false)).2.1 = v' := by
      intro t ht
      rcases hidx_fixed (t + 1) (by omega) with ⟨u', v', hu', hv', hEq⟩
      refine ⟨u', v', hu', hv', fun x => ?_⟩
      rw [hget_tail t ht x]
      exact hEq x
    have hsw' : ∀ t < L,
        (fun x => ((sws' x).getD t (0, 0, false)).2.2) ∈ A ∪ (Set.range V1 ∪ Set.range V2) ∧
        (fun x => !(((sws' x).getD t (0, 0, false)).2.2)) ∈ A ∪ (Set.range V1 ∪ Set.range V2) := by
      intro t ht
      have h1 := hsw_mem (t + 1) (by omega)
      have e1 : (fun x => ((sws' x).getD t (0, 0, false)).2.2) = (fun x => ((sws x).getD (t + 1) (0, 0, false)).2.2) := by
        funext x; rw [hget_tail t ht x]
      have e2 : (fun x => !(((sws' x).getD t (0, 0, false)).2.2)) = (fun x => !(((sws x).getD (t + 1) (0, 0, false)).2.2)) := by
        funext x; rw [hget_tail t ht x]
      rw [e1, e2]
      exact ⟨Or.inl h1.1, Or.inl h1.2⟩
    have hA1 : ∀ idx < N, ∀ j : Fin b, (fun x => ans1 x idx j) ∈ A ∪ (Set.range V1 ∪ Set.range V2) := by
      intro idx hidx j
      by_cases h1 : idx = u
      · subst h1; exact Or.inr (Or.inl ⟨j, rfl⟩)
      · by_cases h2 : idx = v
        · subst h2; exact Or.inr (Or.inr ⟨j, rfl⟩)
        · have he : (fun x => ans1 x idx j) = (fun x => ans0 x idx j) := by
            funext x; simp only [ans1, applySwap]; cases swSig x <;> simp [h1, h2]
          rw [he]; exact Or.inl (hA0 idx hidx j)
    have Hrest := ih sws' hL' hidx' hsw' ans1 hA1
    refine relax (seq Hstep Hrest) le_rfl ?_ ?_
    · rintro f ⟨idx, hidx, j, rfl⟩
      right
      refine ⟨idx, hidx, j, ?_⟩
      funext x
      cases hs : sws x with
      | nil => have := hL x; rw [hs] at this; simp at this
      | cons c cs =>
        have h0 := huv x
        rw [hs] at h0
        simp only [List.getD_cons_zero] at h0
        rcases c with ⟨cu, cv, csw⟩
        dsimp only at h0
        rcases h0 with ⟨rfl, rfl⟩
        have he_sw : swSig x = csw := by simp [swSig, hs]
        simp only [replaySwaps, sws', hs, List.tail_cons, ans1, he_sw]
    · rw [Nat.succ_mul L]
      omega

private theorem log2_bound (a q : Nat) :
    let M := 2 ^ a + q
    let p := if M ≤ 1 then 0 else Nat.log2 (M - 1) + 1
    M ≤ 2 ^ p ∧ 2 ^ p ≤ 2 * M ∧ p ≤ a + Nat.log2 (q + 1) + 1 := by
  intro M p
  have hMpos : 1 ≤ M := by
    have := Nat.two_pow_pos a
    dsimp [M]
    omega
  by_cases hM1 : M ≤ 1
  · have hp : p = 0 := by simp [p, hM1]
    rw [hp]
    simp only [Nat.pow_zero]
    omega
  · have hp : p = Nat.log2 (M - 1) + 1 := by simp [p, hM1]
    rw [hp]
    have hm_ne : M - 1 ≠ 0 := by omega
    have hlt := Nat.lt_log2_self (n := M - 1)
    have hle := Nat.log2_self_le hm_ne
    have h1 : M ≤ 2 ^ (Nat.log2 (M - 1) + 1) := by omega
    have h2 : 2 ^ (Nat.log2 (M - 1) + 1) ≤ 2 * M := by
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have h3 : Nat.log2 (M - 1) ≤ a + Nat.log2 (q + 1) := by
      have hqlt : q + 1 < 2 ^ (Nat.log2 (q + 1) + 1) := Nat.lt_log2_self
      have hMlt : M - 1 < 2 ^ (a + Nat.log2 (q + 1) + 1) := by
        have hmul : 2 ^ a * (q + 1) ≤ 2 ^ a * (2 ^ (Nat.log2 (q + 1) + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hqlt)
        have hpow : 2 ^ a * 2 ^ (Nat.log2 (q + 1) + 1) = 2 ^ (a + Nat.log2 (q + 1) + 1) := by
          rw [← Nat.pow_add, Nat.add_assoc]
        have h2p : 1 ≤ 2 ^ a := Nat.two_pow_pos a
        have hqle : q ≤ 2 ^ a * q := Nat.le_mul_of_pos_left q h2p
        have hsum : M - 1 < 2 ^ a * (q + 1) := by
          dsimp [M]
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hstep : 2 ^ a * (q + 1) < 2 ^ a * 2 ^ (Nat.log2 (q + 1) + 1) :=
          Nat.mul_lt_mul_of_pos_left hqlt (Nat.two_pow_pos a)
        omega
      by_contra hgt
      have hge : a + Nat.log2 (q + 1) + 1 ≤ Nat.log2 (M - 1) := by omega
      have hpow_le := Nat.pow_le_pow_right Nat.zero_lt_two hge
      omega
    exact ⟨h1, h2, by omega⟩

private theorem netSwaps_length {α : Type*} (key : α → Nat) (net : List (Nat × Nat × Bool)) (st : Nat → α) :
    (netSwaps key net st).length = net.length := by
  induction net generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    simp [netSwaps, ih]

private theorem netSwaps_getD_uv {α : Type*} (key : α → Nat) (net : List (Nat × Nat × Bool)) (st : Nat → α) :
    ∀ t < net.length,
      ((netSwaps key net st).getD t (0, 0, false)).1 = (net.getD t (0, 0, false)).1 ∧
      ((netSwaps key net st).getD t (0, 0, false)).2.1 = (net.getD t (0, 0, false)).2.1 := by
  induction net generalizing st with
  | nil => intro t ht; simp at ht
  | cons c rest ih =>
    rcases c with ⟨u, v, asc⟩
    intro t ht
    cases t with
    | zero => simp [netSwaps]
    | succ t =>
      simp only [List.length_cons] at ht
      simpa [netSwaps] using ih _ t (by omega)

private theorem scanStep_answer {a b : Nat} (N : Nat) (st : Nat → Rec a b)
    (table : Fin (2 ^ a) → Fin b → Bool)
    (hsorted : ∀ i j, i ≤ j → j < N → recKey (st i) ≤ recKey (st j))
    (htab_real : ∀ i < N, (st i).keyBit (a + 1) = false → (st i).keyBit 0 = false →
      ∃ addr : Fin (2 ^ a), recKey (st i) = 2 * addr.val ∧ (st i).valBit = table addr)
    (htab_exists : ∀ addr : Fin (2 ^ a), ∃ i < N,
      (st i).keyBit (a + 1) = false ∧ (st i).keyBit 0 = false ∧ recKey (st i) = 2 * addr.val) :
    ∀ m ≤ N,
      (∀ t < m, (st t).keyBit (a + 1) = false → (st t).keyBit 0 = true →
        ∀ addr : Fin (2 ^ a), recKey (st t) = 2 * addr.val + 1 →
          (scanStep N (fun _ : Fin 0 → Bool => st) m (fun i => i.elim0)).2 t = table addr) ∧
      (∀ t < m, (st t).keyBit (a + 1) = false → (st t).keyBit 0 = false →
        ∃ addr : Fin (2 ^ a),
          (∀ j < m, (st j).keyBit (a + 1) = false → (st j).keyBit 0 = false → recKey (st j) ≤ 2 * addr.val) ∧
          (∃ j < m, (st j).keyBit (a + 1) = false ∧ (st j).keyBit 0 = false ∧ recKey (st j) = 2 * addr.val) ∧
          (scanStep N (fun _ : Fin 0 → Bool => st) m (fun i => i.elim0)).1 = table addr) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun t ht => by omega, fun t ht => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨ih_ans, ih_cur⟩
    constructor
    · intro t ht hd0 ht1 addr hkey
      simp only [scanStep]
      by_cases htm : t = m
      · subst t
        simp only [↓reduceIte, ht1, Bool.not_true, Bool.and_false, Bool.false_eq_true]
        rcases htab_exists addr with ⟨i0, hi0N, hi0d, hi0t, hi0k⟩
        have hi0_lt : i0 < m := by
          by_contra hge
          have hle := hsorted m i0 (by omega) hi0N
          omega
        rcases ih_cur i0 hi0_lt hi0d hi0t with ⟨addr', hmax, ⟨j0, hj0m, _, _, hj0k⟩, hcur_eq⟩
        have hle1 : 2 * addr.val ≤ 2 * addr'.val := by
          have := hmax i0 hi0_lt hi0d hi0t
          omega
        have hle2 : 2 * addr'.val ≤ 2 * addr.val + 1 := by
          have := hsorted j0 m (by omega) (by omega)
          omega
        have haddr_eq : addr' = addr := Fin.ext (by omega)
        rw [hcur_eq, haddr_eq]
      · simp only [htm, ↓reduceIte]
        exact ih_ans t (by omega) hd0 ht1 addr hkey
    · intro t ht hd0 ht0
      simp only [scanStep]
      by_cases hmtab : (st m).keyBit (a + 1) = false ∧ (st m).keyBit 0 = false
      · simp only [hmtab.1, hmtab.2, Bool.not_false, Bool.and_self, ↓reduceIte]
        rcases htab_real m (by omega) hmtab.1 hmtab.2 with ⟨addr, hkey, hval⟩
        refine ⟨addr, ?_, ⟨m, by omega, hmtab.1, hmtab.2, hkey⟩, hval⟩
        intro j hj _ _
        have hle := hsorted j m (by omega) (by omega)
        omega
      · have hnot : (!((st m).keyBit (a + 1)) && !((st m).keyBit 0)) = false := by
          cases h1 : (st m).keyBit (a + 1) <;> cases h2 : (st m).keyBit 0
          · exact absurd ⟨h1, h2⟩ hmtab
          · rfl
          · rfl
          · rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte]
        have htm : t < m := by
          by_contra hge
          have hteq : t = m := by omega
          subst hteq
          exact hmtab ⟨hd0, ht0⟩
        rcases ih_cur t htm hd0 ht0 with ⟨addr, hmax, ⟨j0, hj0, hj0d, hj0t, hj0k⟩, hcur_eq⟩
        refine ⟨addr, ?_, ⟨j0, by omega, hj0d, hj0t, hj0k⟩, hcur_eq⟩
        intro j hj hjd hjt
        by_cases hjm : j = m
        · subst hjm; exact absurd ⟨hjd, hjt⟩ hmtab
        · exact hmax j (by omega) hjd hjt

private theorem keyBits_val (a : Nat) (dummy tag : Bool) (addr : Nat) (haddr : addr < 2 ^ a) :
    let kb : Nat → Bool := fun j =>
      if j = 0 then tag else if j = a + 1 then dummy else addr.testBit (j - 1)
    bitsVal kb (a + 2) = (if dummy then 2 ^ (a + 1) else 0) + 2 * addr + (if tag then 1 else 0) := by
  intro kb
  have hmid : ∀ m ≤ a, bitsVal kb (m + 1) = (if tag then 1 else 0) + 2 * (addr % 2 ^ m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [bitsVal, kb, Nat.mod_one]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      change (bitsVal kb (m + 1) + if kb (m + 1) then 2 ^ (m + 1) else 0) = _
      have hbit : kb (m + 1) = addr.testBit m := by
        simp only [kb, show m + 1 ≠ 0 by omega, show m + 1 ≠ a + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [hih, hbit]
      have hmod : addr % 2 ^ (m + 1) = addr % 2 ^ m + if addr.testBit m then 2 ^ m else 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_mod_two_pow]
        have hltm : addr % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
        by_cases hj : j < m
        · have hj1 : j < m + 1 := by omega
          simp only [hj1, decide_true, Bool.true_and]
          cases addr.testBit m with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and]
          | true =>
            simp only [↓reduceIte]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj, Nat.testBit_mod_two_pow]
            simp [hj]
        · by_cases hjm : j = m
          · subst hjm
            simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
            cases hbm : addr.testBit j with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact (Nat.testBit_lt_two_pow hltm).symm
            | true =>
              simp only [↓reduceIte]
              rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hltm]
              rfl
          · have hge : m + 1 ≤ j := by omega
            have hnf : ¬ j < m + 1 := by omega
            simp only [hnf, decide_false, Bool.false_and]
            have hlt2 : addr % 2 ^ m + (if addr.testBit m then 2 ^ m else 0) < 2 ^ (m + 1) := by
              rw [Nat.pow_succ]; cases addr.testBit m <;> simp <;> omega
            exact (Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hge))).symm
      rw [hmod, Nat.mul_add]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      cases addr.testBit m <;> simp <;> omega
  change (bitsVal kb (a + 1) + if kb (a + 1) then 2 ^ (a + 1) else 0) = _
  have h1 := hmid a (Nat.le_refl a)
  rw [Nat.mod_eq_of_lt haddr] at h1
  rw [h1]
  have htop : kb (a + 1) = dummy := by simp [kb]
  rw [htop]
  omega

private theorem list_ofFn_flatten_getD {m k : Nat} (f : Fin m → Fin k → Bool)
    (j : Fin m) (i : Fin k) :
    ((List.ofFn (fun r : Fin m => List.ofFn (f r))).flatten).getD (j.val * k + i.val) false = f j i := by
  have hgen : ∀ (l : List (List Bool)), (∀ s ∈ l, s.length = k) →
      ∀ (r : Nat) (hr : r < l.length) (c : Nat) (hc : c < k),
        l.flatten.getD (r * k + c) false = (l[r]'hr).getD c false := by
    intro l
    induction l with
    | nil => intro _ r hr; simp at hr
    | cons hd tl ih =>
      intro hlen r hr c hc
      have hhd : hd.length = k := hlen hd List.mem_cons_self
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
        rw [List.getD_append _ _ _ _ (by omega)]
      | succ r =>
        simp only [List.length_cons] at hr
        simp only [List.flatten_cons, List.getElem_cons_succ]
        have hge : hd.length ≤ (r + 1) * k + c := by rw [hhd, Nat.succ_mul]; omega
        rw [List.getD_append_right _ _ _ _ hge]
        have hsub : (r + 1) * k + c - hd.length = r * k + c := by rw [hhd, Nat.succ_mul]; omega
        rw [hsub]
        exact ih (fun s hs => hlen s (List.mem_cons_of_mem hd hs)) r (by omega) c hc
  have hlen : ∀ s ∈ List.ofFn (fun r : Fin m => List.ofFn (f r)), s.length = k := by
    intro s hs
    rw [List.mem_ofFn] at hs
    rcases hs with ⟨r, rfl⟩
    simp
  have h1 := hgen (List.ofFn (fun r : Fin m => List.ofFn (f r))) hlen j.val (by simp) i.val i.isLt
  rw [h1, List.getElem_ofFn, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem list_ofFn_flatten_length {m k : Nat} (f : Fin m → Fin k → Bool) :
    ((List.ofFn (fun r : Fin m => List.ofFn (f r))).flatten).length = m * k := by
  have hgen : ∀ (l : List (List Bool)), (∀ s ∈ l, s.length = k) → l.flatten.length = l.length * k := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hlen
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        hlen hd List.mem_cons_self, ih (fun s hs => hlen s (List.mem_cons_of_mem hd hs)), Nat.succ_mul]
      omega
  have h1 := hgen (List.ofFn (fun r : Fin m => List.ofFn (f r))) (by
    intro s hs; rw [List.mem_ofFn] at hs; rcases hs with ⟨r, rfl⟩; simp)
  simpa using h1

private theorem solve_049 (a b q : Nat) :
    let words := 2 ^ a
    let I := words * b + q * a
    ∃ (C : Circuit) (outBit : Fin q → Fin b → Fin (I + C.size)),
      FanInTwo C ∧ ReadsBack I C ∧ C.output < I + C.size ∧
      C.size ≤ 128 * (words + q) * (a + b + Nat.log2 (q + 1) + 3) ^ 3 ∧
      ∀ (table : Fin words → Fin b → Bool) (address : Fin q → Fin words),
        let x := (List.ofFn (fun j : Fin words => List.ofFn (table j))).flatten ++
          (List.ofFn (fun j : Fin q =>
            List.ofFn (fun i : Fin a => (address j).val.testBit i.val))).flatten
        ∀ (j : Fin q) (i : Fin b),
          (C.wires x).getD (outBit j i).val false = table (address j) i := by
  intro words I
  let M := words + q
  let p := if M ≤ 1 then 0 else Nat.log2 (M - 1) + 1
  have hp_bd := log2_bound a q
  have hMN : M ≤ 2 ^ p := hp_bd.1
  have hN2M : 2 ^ p ≤ 2 * M := hp_bd.2.1
  have hp_le : p ≤ a + Nat.log2 (q + 1) + 1 := hp_bd.2.2
  let N := 2 ^ p
  let net := bitonicSort 0 p true
  have hnet_mem : ∀ c ∈ net, c.1 < N ∧ c.2.1 < N := by
    intro c hc
    have hm := bitonicSort_mem 0 p true c hc
    omega
  let inputs : Set (Sig I) := Set.range (fun idx : Fin I => fun v => v idx)
  let base : Set (Sig I) := inputs ∪ {fun _ => false, fun _ => true}
  have Hconst : Build inputs {fun _ => false, fun _ => true} 2 := by
    simpa only [Set.singleton_union] using
      (seq (constG (A := inputs) false) (constG (A := inputs ∪ {fun _ => false}) true))
  have hbase_c : ∀ c : Bool, (fun _ : Fin I → Bool => c) ∈ base := by
    intro c; cases c <;> exact Or.inr (by simp)
  let st0 (v : Fin I → Bool) (idx : Nat) : Rec a b :=
    if h1 : idx < words then
      { keyBit := fun j => if j = 0 then false else if j = a + 1 then false else idx.testBit (j - 1)
        valBit := fun j => v ⟨idx * b + j.val, by
          have hmul : idx * b + b ≤ words * b := by
            have := Nat.mul_le_mul_right b (show idx + 1 ≤ words by omega)
            rw [Nat.succ_mul] at this
            exact this
          omega⟩ }
    else if h2 : idx < M then
      let qIdx := idx - words
      { keyBit := fun j =>
          if j = 0 then true
          else if j = a + 1 then false
          else if hj : j - 1 < a then
            v ⟨words * b + qIdx * a + (j - 1), by
              have hmul : qIdx * a + a ≤ q * a := by
                have := Nat.mul_le_mul_right a (show qIdx + 1 ≤ q by dsimp [qIdx, M] at *; omega)
                rw [Nat.succ_mul] at this
                exact this
              omega⟩
          else false
        valBit := fun _ => false }
    else
      { keyBit := fun j => if j = 0 then true else if j = a + 1 then true else false
        valBit := fun _ => false }
  have hK0 : ∀ idx < N, ∀ j < a + 2, (fun v => (st0 v idx).keyBit j) ∈ base := by
    intro idx _ j _
    by_cases h1 : idx < words
    · simp only [st0, h1, ↓reduceDIte]
      exact hbase_c _
    · by_cases h2 : idx < M
      · simp only [st0, h1, h2, ↓reduceDIte]
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]; exact hbase_c true
        · by_cases hja : j = a + 1
          · simp only [hj0, hja, ↓reduceIte]; exact hbase_c false
          · by_cases hja' : j - 1 < a
            · simp only [hj0, hja, hja', ↓reduceIte, ↓reduceDIte]
              exact Or.inl ⟨_, rfl⟩
            · simp only [hj0, hja, hja', ↓reduceIte, ↓reduceDIte]
              exact hbase_c false
      · simp only [st0, h1, h2, ↓reduceDIte]
        exact hbase_c _
  have hV0 : ∀ idx < N, ∀ j : Fin b, (fun v => (st0 v idx).valBit j) ∈ base := by
    intro idx _ j
    by_cases h1 : idx < words
    · simp only [st0, h1, ↓reduceDIte]
      exact Or.inl ⟨_, rfl⟩
    · by_cases h2 : idx < M
      · simp only [st0, h1, h2, ↓reduceDIte]; exact hbase_c false
      · simp only [st0, h1, h2, ↓reduceDIte]; exact hbase_c false
  have Hnet := netCircuit (A := base) N net hnet_mem st0 hK0 hV0 (hbase_c false)
  let Bnet :=
    {f | ∃ idx < N, ∃ j < a + 2, f = fun v => (runNet recKey net (st0 v) idx).keyBit j} ∪
    {f | ∃ idx < N, ∃ j : Fin b, f = fun v => (runNet recKey net (st0 v) idx).valBit j} ∪
    {f | ∃ t < net.length,
      f = (fun v => ((netSwaps recKey net (st0 v)).getD t (0, 0, false)).2.2) ∨
      f = (fun v => !(((netSwaps recKey net (st0 v)).getD t (0, 0, false)).2.2))}
  have Hscan := scanCircuit (A := base ∪ Bnet) N (fun v => runNet recKey net (st0 v))
    (fun idx hidx j hj => Or.inr (Or.inl (Or.inl ⟨idx, hidx, j, hj, rfl⟩)))
    (fun idx hidx j => Or.inr (Or.inl (Or.inr ⟨idx, hidx, j, rfl⟩)))
    (Or.inl (hbase_c false)) N (Nat.le_refl N)
  let Bscan :=
    {f | ∃ j : Fin b, f = fun v => (scanStep N (fun x => runNet recKey net (st0 x)) N v).1 j} ∪
    {f | ∃ idx < N, ∃ j : Fin b, f = fun v => (scanStep N (fun x => runNet recKey net (st0 x)) N v).2 idx j}
  let swsRev : (Fin I → Bool) → List (Nat × Nat × Bool) :=
    fun v => (netSwaps recKey net (st0 v)).reverse
  have hL_rev : ∀ v, (swsRev v).length = net.length := by
    intro v; simp [swsRev, netSwaps_length]
  have hget_rev : ∀ t < net.length, ∀ v,
      (swsRev v).getD t (0, 0, false) = (netSwaps recKey net (st0 v)).getD (net.length - 1 - t) (0, 0, false) := by
    intro t ht v
    have hlen : (netSwaps recKey net (st0 v)).length = net.length := netSwaps_length _ _ _
    dsimp only [swsRev]
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
        List.getD_eq_getElem _ _ (by omega),
        List.getElem_reverse]
    congr 1
    omega
  have hidx_rev : ∀ t < net.length, ∃ u' v', u' < N ∧ v' < N ∧
      ∀ x, ((swsRev x).getD t (0, 0, false)).1 = u' ∧ ((swsRev x).getD t (0, 0, false)).2.1 = v' := by
    intro t ht
    let t' := net.length - 1 - t
    have ht' : t' < net.length := by omega
    have hmem : net[t']'ht' ∈ net := List.getElem_mem ht'
    have hbd := hnet_mem _ hmem
    have hget : net.getD t' (0, 0, false) = net[t']'ht' := by simp [List.getD_eq_getElem?_getD, ht']
    refine ⟨(net[t']'ht').1, (net[t']'ht').2.1, hbd.1, hbd.2, fun x => ?_⟩
    rw [hget_rev t ht x]
    have huv := netSwaps_getD_uv recKey net (st0 x) t' ht'
    rw [hget] at huv
    exact huv
  have hsw_rev : ∀ t < net.length,
      (fun x => ((swsRev x).getD t (0, 0, false)).2.2) ∈ base ∪ (Bnet ∪ Bscan) ∧
      (fun x => !(((swsRev x).getD t (0, 0, false)).2.2)) ∈ base ∪ (Bnet ∪ Bscan) := by
    intro t ht
    let t' := net.length - 1 - t
    have e1 : (fun x => ((swsRev x).getD t (0, 0, false)).2.2) =
        (fun x => ((netSwaps recKey net (st0 x)).getD t' (0, 0, false)).2.2) := by
      funext x; rw [hget_rev t ht x]
    have e2 : (fun x => !(((swsRev x).getD t (0, 0, false)).2.2)) =
        (fun x => !(((netSwaps recKey net (st0 x)).getD t' (0, 0, false)).2.2)) := by
      funext x; rw [hget_rev t ht x]
    rw [e1, e2]
    exact ⟨Or.inr (Or.inl (Or.inr ⟨t', by omega, Or.inl rfl⟩)),
           Or.inr (Or.inl (Or.inr ⟨t', by omega, Or.inr rfl⟩))⟩
  let ansScan (v : Fin I → Bool) : Nat → Fin b → Bool :=
    (scanStep N (fun x => runNet recKey net (st0 x)) N v).2
  have Hrev := replayCircuit (A := base ∪ (Bnet ∪ Bscan)) N swsRev net.length hL_rev hidx_rev hsw_rev ansScan
    (fun idx hidx j => Or.inr (Or.inr (Or.inr ⟨idx, hidx, j, rfl⟩)))
  let Bout := {f | ∃ idx < N, ∃ j : Fin b, f = fun x => replaySwaps (swsRev x) (ansScan x) idx j}
  have Htot : Build inputs ({fun _ => false} ∪ Bout)
      (2 + (net.length * (11 * a + 6 * b + 23) + (N * (3 * b + 4) + net.length * (6 * b)))) := by
    have H12 := seq Hnet Hscan
    have H123 := seq H12 Hrev
    have H0123 := seq Hconst H123
    refine relax H0123 le_rfl ?_ (by omega)
    rintro f (rfl | hf)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr hf)
  obtain ⟨c, hc, HS⟩ := Htot.run (GateBridge.start (F := id) (fun i : Fin I => fun v => v i) (by intros; rfl)) le_rfl
  clear Htot
  rcases HS with ⟨gs, hgs, hread, hfan, hwire⟩
  have hpos : 0 < I + c := by
    have hcf : (fun _ : Fin I → Bool => false) ∈ (Set.range (fun i : Fin I => fun v => v i)) ∪ ({fun _ => false} ∪ Bout) :=
      Or.inr (Or.inl rfl)
    obtain ⟨idx0, hidx0, _⟩ := hwire _ hcf
    omega
  let C : Circuit := ⟨gs, 0⟩
  have hCsize : C.size = c := by simp [C, Circuit.size, hgs]
  have hout_ex : ∀ (j : Fin q) (i : Fin b), ∃ idx < I + C.size,
      ∀ v : Fin I → Bool, (C.wires (List.ofFn v)).getD idx false =
        replaySwaps (swsRev v) (ansScan v) (words + j.val) i := by
    intro j i
    have hmem : (fun x : Fin I → Bool => replaySwaps (swsRev x) (ansScan x) (words + j.val) i) ∈
        (Set.range (fun idx : Fin I => fun v => v idx)) ∪ ({fun _ => false} ∪ Bout) :=
      Or.inr (Or.inr ⟨words + j.val, by dsimp [N, M] at *; omega, i, rfl⟩)
    obtain ⟨idx, hidx, hval⟩ := hwire _ hmem
    exact ⟨idx, by rw [hCsize]; omega, hval⟩
  let outBit : Fin q → Fin b → Fin (I + C.size) :=
    fun j i => ⟨Classical.choose (hout_ex j i), (Classical.choose_spec (hout_ex j i)).1⟩
  refine ⟨C, outBit, hfan, hread, ?_, ?_, ?_⟩
  · simp only [C]; rw [hCsize]; omega
  · rw [hCsize]
    let L := a + b + Nat.log2 (q + 1) + 3
    have hL3 : 3 ≤ L := by dsimp [L]; omega
    have hMpos : 1 ≤ M := by have := Nat.two_pow_pos a; dsimp [M, words]; omega
    have h4net : 4 * net.length = p * (p + 1) * N := bitonicSort_length 0 p true
    have hnet_cost : net.length * (11 * a + 12 * b + 23) ≤ 6 * (M * L ^ 3) := by
      have h1 : 11 * a + 12 * b + 23 ≤ 12 * L := by dsimp [L]; omega
      have h2 : p ≤ L := by dsimp [L]; omega
      have h3 : p + 1 ≤ L := by dsimp [L]; omega
      have h4 : 4 * (net.length * (11 * a + 12 * b + 23)) ≤ 24 * (M * L ^ 3) := by
        have e1 : 4 * (net.length * (11 * a + 12 * b + 23)) =
            (p * (p + 1) * N) * (11 * a + 12 * b + 23) := by
          rw [← Nat.mul_assoc, h4net]
        have hpp : p * (p + 1) ≤ L * L := Nat.mul_le_mul h2 h3
        have hppN : p * (p + 1) * N ≤ (L * L) * (2 * M) := Nat.mul_le_mul hpp hN2M
        have hprod := Nat.mul_le_mul hppN h1
        have e2 : (L * L) * (2 * M) * (12 * L) = 24 * (M * L ^ 3) := by
          have eL3 : L ^ 3 = L * L * L := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          rw [eL3]
          calc
            (L * L) * (2 * M) * (12 * L) = (2 * 12) * (M * (L * L * L)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 24 * (M * (L * L * L)) := rfl
        rw [e1, ← e2]
        exact hprod
      omega
    have hscan_cost : N * (3 * b + 4) ≤ 6 * (M * L ^ 3) := by
      have h1 : 3 * b + 4 ≤ 3 * L := by dsimp [L]; omega
      have h2 : N * (3 * b + 4) ≤ (2 * M) * (3 * L) := Nat.mul_le_mul hN2M h1
      have hL1 : L ≤ L ^ 3 := by
        have hLL : L ≤ L * L := Nat.le_mul_of_pos_right L (by omega)
        have hLLL : L * L ≤ L * L * L := Nat.le_mul_of_pos_right (L * L) (by omega)
        have eL3 : L ^ 3 = L * L * L := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        omega
      have h3 : (2 * M) * (3 * L) = 6 * (M * L) := by
        calc
          (2 * M) * (3 * L) = (2 * 3) * (M * L) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 6 * (M * L) := rfl
      have h4 : 6 * (M * L) ≤ 6 * (M * L ^ 3) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left M hL1)
      omega
    have h2le : 2 ≤ M * L ^ 3 := by
      have h27 : 27 ≤ L ^ 3 := by
        have eL3 : L ^ 3 = L * L * L := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have hLL : 9 ≤ L * L := Nat.mul_le_mul hL3 hL3
        have hLLL : 27 ≤ L * L * L := Nat.mul_le_mul hLL hL3
        omega
      have hm := Nat.mul_le_mul hMpos h27
      omega
    have hcomb : net.length * (11 * a + 6 * b + 23) + net.length * (6 * b) =
        net.length * (11 * a + 12 * b + 23) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hrhs : 128 * (words + q) * (a + b + Nat.log2 (q + 1) + 3) ^ 3 = 128 * (M * L ^ 3) := by
      exact Nat.mul_assoc 128 M (L ^ 3)
    rw [hrhs]
    omega
  · intro table address x j i
    have hx_len : x.length = I := by
      dsimp only [x, I]
      rw [List.length_append, list_ofFn_flatten_length, list_ofFn_flatten_length]
    let v : Fin I → Bool := fun idx => x.getD idx.val false
    have hv_eq : List.ofFn v = x := by
      apply List.ext_getElem (by simp [hx_len])
      intro idx h1 h2
      rw [List.getElem_ofFn]
      simp only [v, List.getD_eq_getElem _ _ h2]
    have hwire_j := (Classical.choose_spec (hout_ex j i)).2 v
    rw [hv_eq] at hwire_j
    change (C.wires x).getD (Classical.choose (hout_ex j i)) false = table (address j) i
    rw [hwire_j]
    have hv_tab : ∀ (r : Fin words) (c : Fin b),
        v ⟨r.val * b + c.val, by
          have := Nat.mul_le_mul_right b (show r.val + 1 ≤ words by omega)
          rw [Nat.succ_mul] at this; omega⟩ = table r c := by
      intro r c
      dsimp only [v, x]
      have hlt : r.val * b + c.val < ((List.ofFn (fun r' : Fin words => List.ofFn (table r'))).flatten).length := by
        rw [list_ofFn_flatten_length]
        have := Nat.mul_le_mul_right b (show r.val + 1 ≤ words by omega)
        rw [Nat.succ_mul] at this; omega
      rw [List.getD_append _ _ _ _ hlt]
      exact list_ofFn_flatten_getD table r c
    have hv_addr : ∀ (r : Fin q) (c : Fin a),
        v ⟨words * b + r.val * a + c.val, by
          have := Nat.mul_le_mul_right a (show r.val + 1 ≤ q by omega)
          rw [Nat.succ_mul] at this; omega⟩ = (address r).val.testBit c.val := by
      intro r c
      dsimp only [v, x]
      have hlen1 : ((List.ofFn (fun r' : Fin words => List.ofFn (table r'))).flatten).length = words * b :=
        list_ofFn_flatten_length table
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have hsub : words * b + r.val * a + c.val - words * b = r.val * a + c.val := by omega
      rw [hlen1, hsub]
      exact list_ofFn_flatten_getD (fun r' c' => (address r').val.testBit c'.val) r c
    let sws := netSwaps recKey net (st0 v)
    let pFwd : Nat → Nat := replaySwaps sws id
    let pInv : Nat → Nat := replaySwaps sws.reverse id
    have hinv_fwd : ∀ idx, pFwd (pInv idx) = idx := by
      intro idx
      have h1 : replaySwaps sws pInv idx = idx := by
        have h := congrFun (replaySwaps_reverse_cancel sws.reverse id) idx
        rw [List.reverse_reverse] at h
        exact h
      have h2 : replaySwaps sws pInv idx = pInv (pFwd idx) :=
        congrFun (replaySwaps_comp sws pInv id) idx
      have h3 : replaySwaps sws.reverse pFwd idx = idx :=
        congrFun (replaySwaps_reverse_cancel sws id) idx
      have h4 : replaySwaps sws.reverse pFwd idx = pFwd (pInv idx) :=
        congrFun (replaySwaps_comp sws.reverse pFwd id) idx
      rw [← h4]
      exact h3
    have hpInv_lt : ∀ idx < N, pInv idx < N := by
      have hgen : ∀ (l : List (Nat × Nat × Bool)), (∀ c ∈ l, c.1 < N ∧ c.2.1 < N) →
          ∀ (f : Nat → Nat), (∀ k < N, f k < N) → ∀ k < N, replaySwaps l f k < N := by
        intro l
        induction l with
        | nil => intro _ f hf k hk; exact hf k hk
        | cons c rest ih =>
          rcases c with ⟨u', v', sw'⟩
          intro hl f hf k hk
          have hc := hl (u', v', sw') List.mem_cons_self
          apply ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) _ _ k hk
          intro m hm
          simp only [applySwap]
          cases sw'
          · exact hf m hm
          · simp only [↓reduceIte]
            by_cases h1 : m = u'
            · simp [h1, hf v' hc.2]
            · by_cases h2 : m = v'
              · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact hf u' hc.1
              · simp [h1, h2, hf m hm]
      have hsws_lt : ∀ c ∈ sws.reverse, c.1 < N ∧ c.2.1 < N := by
        intro c hc
        rcases List.getElem_of_mem hc with ⟨t, ht, rfl⟩
        have ht' : t < net.length := by
          have : sws.reverse.length = net.length := by simp [sws, netSwaps_length]
          omega
        rcases hidx_rev t ht' with ⟨u', v', hu', hv', hEq⟩
        have hget : (swsRev v).getD t (0, 0, false) = sws.reverse[t]'ht :=
          List.getD_eq_getElem _ _ ht
        have hv0 := hEq v
        rw [hget] at hv0
        rw [hv0.1, hv0.2]
        exact ⟨hu', hv'⟩
      exact hgen sws.reverse hsws_lt id (fun k hk => hk)
    have hst_inv : ∀ idx, runNet recKey net (st0 v) (pInv idx) = st0 v idx := by
      intro idx
      rw [runNet_eq_replay]
      have h1 : replaySwaps sws (st0 v) (pInv idx) = st0 v (pFwd (pInv idx)) :=
        congrFun (replaySwaps_comp sws (st0 v) id) (pInv idx)
      rw [h1, hinv_fwd]
    have hst0_tab : ∀ idx (hidx : idx < words),
        (st0 v idx).keyBit (a + 1) = false ∧ (st0 v idx).keyBit 0 = false ∧
        recKey (st0 v idx) = 2 * idx ∧ (st0 v idx).valBit = table ⟨idx, hidx⟩ := by
      intro idx hidx
      have h1 : (st0 v idx).keyBit (a + 1) = false := by simp [st0, hidx]
      have h2 : (st0 v idx).keyBit 0 = false := by simp [st0, hidx]
      have h3 : recKey (st0 v idx) = 2 * idx := by
        have hk := keyBits_val a false false idx hidx
        simpa [recKey, st0, hidx] using hk
      have h4 : (st0 v idx).valBit = table ⟨idx, hidx⟩ := by
        funext c
        simp only [st0, hidx, ↓reduceDIte]
        exact hv_tab ⟨idx, hidx⟩ c
      exact ⟨h1, h2, h3, h4⟩
    have hst0_q : ∀ r : Fin q,
        (st0 v (words + r.val)).keyBit (a + 1) = false ∧
        (st0 v (words + r.val)).keyBit 0 = true ∧
        recKey (st0 v (words + r.val)) = 2 * (address r).val + 1 := by
      intro r
      have hnot : ¬ words + r.val < words := by omega
      have hltM : words + r.val < M := by dsimp [M]; omega
      have h1 : (st0 v (words + r.val)).keyBit (a + 1) = false := by simp [st0, hnot, hltM]
      have h2 : (st0 v (words + r.val)).keyBit 0 = true := by simp [st0, hnot, hltM]
      have h3 : recKey (st0 v (words + r.val)) = 2 * (address r).val + 1 := by
        have hk := keyBits_val a false true (address r).val (address r).isLt
        have hkb : (st0 v (words + r.val)).keyBit =
            (fun j => if j = 0 then true else if j = a + 1 then false else (address r).val.testBit (j - 1)) := by
          funext t
          simp only [st0, hnot, hltM, ↓reduceDIte]
          by_cases ht0 : t = 0
          · simp [ht0]
          · by_cases hta : t = a + 1
            · simp [ht0, hta]
            · by_cases hta' : t - 1 < a
              · simp only [ht0, hta, hta', ↓reduceIte, ↓reduceDIte]
                have e1 : words + r.val - words = r.val := by omega
                have hA := hv_addr r ⟨t - 1, hta'⟩
                simpa only [e1] using hA
              · simp only [ht0, hta, hta', ↓reduceIte, ↓reduceDIte]
                exact (Nat.testBit_lt_two_pow ((address r).isLt.trans_le
                  (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))).symm
        change bitsVal (st0 v (words + r.val)).keyBit (a + 2) = _
        rw [hkb]
        simpa using hk
      exact ⟨h1, h2, h3⟩
    have hsorted := bitonicSort_sorted recKey p (st0 v)
    have htab_real : ∀ t < N, (runNet recKey net (st0 v) t).keyBit (a + 1) = false →
        (runNet recKey net (st0 v) t).keyBit 0 = false →
        ∃ addr : Fin words, recKey (runNet recKey net (st0 v) t) = 2 * addr.val ∧
          (runNet recKey net (st0 v) t).valBit = table addr := by
      intro t ht hd0 ht0
      have hrun_eq : runNet recKey net (st0 v) t = st0 v (pFwd t) := by
        rw [runNet_eq_replay]
        exact congrFun (replaySwaps_comp sws (st0 v) id) t
      rw [hrun_eq] at hd0 ht0 ⊢
      let orig := pFwd t
      by_cases h1 : orig < words
      · rcases hst0_tab orig h1 with ⟨_, _, hk, hv⟩
        exact ⟨⟨orig, h1⟩, hk, hv⟩
      · by_cases h2 : orig < M
        · have hnot : (st0 v orig).keyBit 0 = true := by simp [st0, h1, h2]
          rw [hnot] at ht0; cases ht0
        · have hnot : (st0 v orig).keyBit 0 = true := by simp [st0, h1, h2]
          rw [hnot] at ht0; cases ht0
    have htab_exists : ∀ addr : Fin words, ∃ t < N,
        (runNet recKey net (st0 v) t).keyBit (a + 1) = false ∧
        (runNet recKey net (st0 v) t).keyBit 0 = false ∧
        recKey (runNet recKey net (st0 v) t) = 2 * addr.val := by
      intro addr
      refine ⟨pInv addr.val, hpInv_lt addr.val (by dsimp [N, M] at *; omega), ?_⟩
      rw [hst_inv addr.val]
      rcases hst0_tab addr.val addr.isLt with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
    have hscan_ok := (scanStep_answer N (runNet recKey net (st0 v)) table hsorted htab_real htab_exists N (Nat.le_refl N)).1
    have hscan_indep : ∀ m, (scanStep N (fun x => runNet recKey net (st0 x)) m v).2 =
        (scanStep N (fun _ : Fin 0 → Bool => runNet recKey net (st0 v)) m (fun z => z.elim0)).2 := by
      have hboth : ∀ m, scanStep N (fun x => runNet recKey net (st0 x)) m v =
          scanStep N (fun _ : Fin 0 → Bool => runNet recKey net (st0 v)) m (fun z => z.elim0) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [scanStep, ih]
      intro m
      rw [hboth m]
    change replaySwaps sws.reverse (ansScan v) (words + j.val) i = table (address j) i
    have hrev_app : replaySwaps sws.reverse (ansScan v) (words + j.val) = ansScan v (pInv (words + j.val)) :=
      congrFun (replaySwaps_comp sws.reverse (ansScan v) id) (words + j.val)
    rw [hrev_app]
    dsimp only [ansScan]
    rw [hscan_indep N]
    have hlt_q : words + j.val < N := by dsimp [N, M] at *; omega
    have hinv_q := hpInv_lt (words + j.val) hlt_q
    have hq_rec := hst0_q j
    have hEq_ans := hscan_ok (pInv (words + j.val)) hinv_q
      (by rw [hst_inv]; exact hq_rec.1)
      (by rw [hst_inv]; exact hq_rec.2.1)
      (address j)
      (by rw [hst_inv]; exact hq_rec.2.2)
    exact congrFun hEq_ans i

end Lookup049
end Batch


abbrev F := ZMod 2
abbrev W (k : ℕ) := Fin k → F

def ix {k : ℕ} (hk : 0 < k) (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩
def shift {k : ℕ} (hk : 0 < k) (j : Fin k) (s : ℕ) := ix hk (j.val+k-s%k)
def start (b : Bool) : ℕ := if b then 3 else 1
def delay (b : Bool) : ℕ := if b then 2 else 1
def feed (b : Bool) (i : ℕ) := if b then 3*(i+1)+1 else 2*i

def deps {k r : ℕ} (hk : 0 < k) (b : Bool) (i : Fin r) (old : Fin k → Finset (Fin k)) :=
  let mix := fun j : Fin k => old j ∪ old (ix hk (j.val+delay b)) ∪ old (shift hk j (delay b))
  fun j : Fin k => insert (shift hk j (feed b i.val)) (mix j ∪ mix (ix hk (j.val+1)) ∪ mix (ix hk (j.val+2)))

def depRun {k r : ℕ} (hk : 0 < k) (b : Bool) (l : List (Fin r)) :=
  l.foldl (fun old i => deps hk b i old) (fun j => {shift hk j (start b)})

def run {k r : ℕ} (hk : 0 < k) (b : Bool) (name : W k) (c : Fin r → W k) (w : W k) (l : List (Fin r)) :=
  l.foldl (fun z i =>
    let mix := fun j : Fin k => z j + z (ix hk (j.val+delay b)) + z (shift hk j (delay b))
    fun j : Fin k => mix j + (1+mix (ix hk (j.val+1)))*mix (ix hk (j.val+2)) + w (shift hk j (feed b i.val)) + c i j)
    ((fun j => w (shift hk j (start b))) + name)

def Agree {k : ℕ} (S : Finset (Fin k)) (x y : W k) : Prop := ∀ j ∈ S, x j = y j

theorem run_congr {k r : ℕ} (hk : 0 < k) (b : Bool) (name : W k) (c : Fin r → W k) (x y : W k)
    (l : List (Fin r)) (j : Fin k) (h : Agree (depRun hk b l j) x y) :
    run hk b name c x l j = run hk b name c y l j := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    change x (shift hk j (start b)) + _ = y (shift hk j (start b)) + _
    rw [h _ (Finset.mem_singleton_self _)]
  | append_singleton l i ih =>
    let D := depRun hk b l
    let mixD := fun a : Fin k => D a ∪ D (ix hk (a.val+delay b)) ∪ D (shift hk a (delay b))
    let mix := fun (w : W k) (a : Fin k) => run hk b name c w l a +
      run hk b name c w l (ix hk (a.val+delay b)) + run hk b name c w l (shift hk a (delay b))
    have he : ∀ a : Fin k, Agree (mixD a) x y → mix x a = mix y a := by
      intro a ha
      unfold mix
      rw [ih a (fun p hp => ha p (by simp [mixD, D, hp])),
        ih (ix hk (a.val+delay b)) (fun p hp => ha p (by simp [mixD, D, hp])),
        ih (shift hk a (delay b)) (fun p hp => ha p (by simp [mixD, D, hp]))]
    simp only [depRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    change Agree (insert _ (mixD j ∪ mixD (ix hk (j.val+1)) ∪ mixD (ix hk (j.val+2)))) x y at h
    simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change mix x j + (1+mix x (ix hk (j.val+1)))*mix x (ix hk (j.val+2)) + _ + _ =
      mix y j + (1+mix y (ix hk (j.val+1)))*mix y (ix hk (j.val+2)) + _ + _
    rw [he j (fun p hp => h p (by simp [hp])), he (ix hk (j.val+1)) (fun p hp => h p (by simp [hp])),
      he (ix hk (j.val+2)) (fun p hp => h p (by simp [hp])), h _ (Finset.mem_insert_self _ _)]

def past {k : ℕ} (order : Equiv.Perm (Fin k)) (n : ℕ) := Finset.univ.filter (fun j => (order j).val < n)
def future {k t : ℕ} (scope : Fin t → Finset (Fin k)) (P : Finset (Fin k)) :=
  (Finset.univ \ P) ∪ P.filter (fun a => ∃ j, a ∈ scope j ∧ ¬ scope j ⊆ P)

lemma past_succ {k : ℕ} (order : Equiv.Perm (Fin k)) (i : Fin k) :
    past order (i.val+1) = insert (order.symm i) (past order i.val) := by
  ext j
  simp only [past, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply, ← Fin.val_inj]
  omega

lemma past_zero {k : ℕ} (order : Equiv.Perm (Fin k)) : past order 0 = ∅ := by simp [past]
lemma past_last {k : ℕ} (order : Equiv.Perm (Fin k)) : past order k = Finset.univ := by ext j; simp [past]
lemma cover {k t : ℕ} (scope : Fin t → Finset (Fin k)) (P : Finset (Fin k)) (j : Fin k) :
    j ∈ P ∨ j ∈ future scope P := by by_cases h : j ∈ P <;> simp [h, future]
lemma future_pending {k t : ℕ} {scope : Fin t → Finset (Fin k)} {P : Finset (Fin k)} {j : Fin t}
    (hj : ¬ scope j ⊆ P) : scope j ⊆ future scope P := by
  intro a ha
  by_cases hp : a ∈ P
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,j,ha,hj⟩)
  · simp [future, hp]
lemma future_anti {k t : ℕ} (scope : Fin t → Finset (Fin k)) {P R : Finset (Fin k)} (h : P ⊆ R) :
    future scope R ⊆ future scope P := by
  intro x hx
  simp only [future, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hx
  rcases hx with hn | ⟨_,j,hj,hopen⟩
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => hn (h hp)⟩)
  · exact future_pending (fun hsub => hopen (hsub.trans h)) hj
lemma scope_nonempty {k r : ℕ} (hk : 0 < k) (b : Bool) (l : List (Fin r)) (a : Fin k) :
    (depRun hk b l a).Nonempty := by
  induction l using List.reverseRecOn with
  | nil => exact Finset.singleton_nonempty _
  | append_singleton l i ih => simp [depRun, deps, List.foldl_append]

private def linGen {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun a := ∑ h : Fin m, a h • gen h
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private def projSub {k : ℕ} (S : Finset (Fin k)) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) where
  toFun w s := w s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def codeSub {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    Submodule (ZMod 2) (Fin k → ZMod 2) :=
  LinearMap.range (linGen gen)

private def kerOn {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) (S : Finset (Fin k)) :
    Submodule (ZMod 2) ↥(codeSub gen) :=
  LinearMap.ker ((projSub S).comp (codeSub gen).subtype)

private theorem mem_kerOn_iff {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (S : Finset (Fin k)) (w : ↥(codeSub gen)) :
    w ∈ kerOn gen S ↔ ∀ x ∈ S, w.val x = 0 := by
  simp only [kerOn, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, projSub,
    LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply, Subtype.forall]

private theorem rk_eq_finrank_range {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (S : Finset (Fin k)) :
    (Matrix.of fun (row : Fin m) (coord : ↥S) => gen row coord.val).rank =
      Module.finrank (ZMod 2) ↥(LinearMap.range ((projSub S).comp (codeSub gen).subtype)) := by
  let M : Matrix (Fin m) ↥S (ZMod 2) := fun row coord => gen row coord.val
  change M.rank = _
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have hmul : M.transpose.mulVecLin = (projSub S).comp (linGen gen) := by
    apply LinearMap.ext
    intro a
    funext c
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
      LinearMap.comp_apply, projSub, linGen, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  rw [hmul, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  rfl

private theorem rk_add_ker {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (S : Finset (Fin k)) :
    (Matrix.of fun (row : Fin m) (coord : ↥S) => gen row coord.val).rank +
      Module.finrank (ZMod 2) ↥(kerOn gen S) =
      Module.finrank (ZMod 2) ↥(codeSub gen) := by
  rw [rk_eq_finrank_range]
  exact LinearMap.finrank_range_add_finrank_ker ((projSub S).comp (codeSub gen).subtype)

private theorem kerOn_univ {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    kerOn gen Finset.univ = ⊥ := by
  ext w
  rw [mem_kerOn_iff, Submodule.mem_bot, Subtype.ext_iff]
  simp only [Finset.mem_univ, forall_true_left, Submodule.coe_zero, funext_iff, Pi.zero_apply]

private theorem rk_univ {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    (Matrix.of fun (row : Fin m) (coord : ↥(Finset.univ : Finset (Fin k))) => gen row coord.val).rank =
      Module.finrank (ZMod 2) ↥(codeSub gen) := by
  have h := rk_add_ker gen Finset.univ
  rw [kerOn_univ, finrank_bot, Nat.add_zero] at h
  exact h

private theorem kerOn_inf_bot {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (P Q : Finset (Fin k)) (hPQ : ∀ x : Fin k, x ∈ P ∨ x ∈ Q) :
    kerOn gen P ⊓ kerOn gen Q = ⊥ := by
  ext w
  simp only [Submodule.mem_inf, mem_kerOn_iff, Submodule.mem_bot, Subtype.ext_iff,
    Submodule.coe_zero, funext_iff, Pi.zero_apply]
  constructor
  · rintro ⟨hP, hQ⟩ x
    rcases hPQ x with hx | hx
    · exact hP x hx
    · exact hQ x hx
  · intro h
    exact ⟨fun x _ => h x, fun x _ => h x⟩

private theorem finrank_quot_cut {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (P Q : Finset (Fin k)) (hPQ : ∀ x : Fin k, x ∈ P ∨ x ∈ Q) :
    Module.finrank (ZMod 2) (↥(codeSub gen) ⧸ (kerOn gen P ⊔ kerOn gen Q)) =
      (Matrix.of fun (row : Fin m) (coord : ↥P) => gen row coord.val).rank +
      (Matrix.of fun (row : Fin m) (coord : ↥Q) => gen row coord.val).rank -
      (Matrix.of fun (row : Fin m) (coord : ↥(Finset.univ : Finset (Fin k))) => gen row coord.val).rank := by
  have hP := rk_add_ker gen P
  have hQ := rk_add_ker gen Q
  have hU := rk_univ gen
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (kerOn gen P) (kerOn gen Q)
  rw [kerOn_inf_bot gen P Q hPQ, finrank_bot, Nat.add_zero] at hsup
  have hq := Submodule.finrank_quotient_add_finrank (kerOn gen P ⊔ kerOn gen Q)
  omega

private theorem card_quot_cut {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (P Q : Finset (Fin k)) (hPQ : ∀ x : Fin k, x ∈ P ∨ x ∈ Q) :
    Nat.card (↥(codeSub gen) ⧸ (kerOn gen P ⊔ kerOn gen Q)) =
      2 ^ ((Matrix.of fun (row : Fin m) (coord : ↥P) => gen row coord.val).rank +
           (Matrix.of fun (row : Fin m) (coord : ↥Q) => gen row coord.val).rank -
           (Matrix.of fun (row : Fin m) (coord : ↥(Finset.univ : Finset (Fin k))) => gen row coord.val).rank) := by
  let _ : Finite ↥(codeSub gen) := Subtype.finite
  let _ : Finite (↥(codeSub gen) ⧸ (kerOn gen P ⊔ kerOn gen Q)) := Quotient.finite _
  let _ : Fintype (↥(codeSub gen) ⧸ (kerOn gen P ⊔ kerOn gen Q)) := Fintype.ofFinite _
  rw [← finrank_quot_cut gen P Q hPQ, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private theorem quot_eq_iff_glued {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2))
    (P Q : Finset (Fin k)) (w₁ w₂ : ↥(codeSub gen)) :
    Submodule.Quotient.mk (p := kerOn gen P ⊔ kerOn gen Q) w₁ =
      Submodule.Quotient.mk (p := kerOn gen P ⊔ kerOn gen Q) w₂ ↔
    ∃ w : ↥(codeSub gen), (∀ x ∈ P, w.val x = w₁.val x) ∧ (∀ x ∈ Q, w.val x = w₂.val x) := by
  rw [Submodule.Quotient.eq, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨w₁ - u, ?_, ?_⟩
    · intro x hx
      have hux : u.val x = 0 := (mem_kerOn_iff gen P u).mp hu x hx
      simp [hux]
    · intro x hx
      have hvx : v.val x = 0 := (mem_kerOn_iff gen Q v).mp hv x hx
      have hweq : w₁ - u = w₂ + v := by
        have h1 : w₁ - w₂ = u + v := huv.symm
        calc w₁ - u = (w₁ - w₂) + w₂ - u := by abel
          _ = (u + v) + w₂ - u := by rw [h1]
          _ = w₂ + v := by abel
      rw [hweq]
      simp [hvx]
  · rintro ⟨w, hP, hQ⟩
    refine ⟨w₁ - w, ?_, w - w₂, ?_, by abel⟩
    · rw [mem_kerOn_iff]
      intro x hx
      simp [hP x hx]
    · rw [mem_kerOn_iff]
      intro x hx
      simp [hQ x hx]


section Tail

variable {k m t : ℕ} (gen : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop)

private noncomputable def tails (P : Finset (Fin k)) (u : W k) : Finset (codeSub gen) := by
  classical
  exact Finset.univ.filter fun z => Agree P z.val u ∧ ∀ j, ¬ scope j ⊆ P → ok j z.val

private lemma mem_tails {P : Finset (Fin k)} {z : codeSub gen} {u : W k} :
    z ∈ tails gen scope ok P u ↔ Agree P z.val u ∧ ∀ j, ¬ scope j ⊆ P → ok j z.val := by
  classical
  simp [tails]

private lemma tails_bad {P : Finset (Fin k)} (u : W k) (h : ¬ ∃ z : codeSub gen, Agree P z.val u) :
    (tails gen scope ok P u).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun z hz => h ⟨z, ((mem_tails gen scope ok).mp hz).1⟩

private lemma tails_last (u : codeSub gen) : (tails gen scope ok Finset.univ u.val).card = 1 := by
  classical
  have h : tails gen scope ok Finset.univ u.val = {u} := by
    ext z
    simp only [mem_tails, Agree, Finset.mem_univ, forall_true_left, Finset.subset_univ,
      not_true_eq_false, false_implies, implies_true, and_true, Finset.mem_singleton]
    exact ⟨fun h => Subtype.ext (funext h), fun h j => by rw [h]⟩
  simp [h]

private lemma tails_start (base : W k) (hn : ∀ j, (scope j).Nonempty) (probe : Fin t → W k → Prop)
    (hprobe : ∀ j w, ok j w ↔ probe j (base+w)) :
    (tails gen scope ok ∅ (0 : W k)).card = Nat.card {w : W k //
      w ∈ Set.range (fun a : Fin m → F => base + ∑ g : Fin m, a g • gen g) ∧ ∀ j, probe j w} := by
  classical
  let S := tails gen scope ok ∅ (0 : W k)
  let T := {w : W k // w ∈ Set.range (fun a : Fin m → F => base + ∑ g : Fin m, a g • gen g) ∧ ∀ j, probe j w}
  have he (z : codeSub gen) : z ∈ S ↔ ∀ j, ok j z.val := by
    rw [mem_tails]
    simp [Agree, fun j => (hn j).ne_empty]
  let f : S → T := fun z => ⟨base+z.val.val, by
    obtain ⟨a,ha⟩ := z.val.property
    exact ⟨⟨a, congrArg (base+·) ha⟩, fun j => (hprobe j _).mp ((he _).mp z.property j)⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (Subtype.ext (add_left_cancel (congrArg Subtype.val hab)))
    · rintro ⟨w,⟨a,rfl⟩,hp⟩
      let z : codeSub gen := ⟨linGen gen a, a, rfl⟩
      exact ⟨⟨z, (he z).mpr fun j => (hprobe j _).mpr (hp j)⟩,rfl⟩
  calc _ = Nat.card S := (Nat.card_eq_fintype_card.trans (Fintype.card_coe S)).symm
       _ = Nat.card T := Nat.card_congr (Equiv.ofBijective f hb)

variable (dep : ∀ j a b, Agree (scope j) a b → (ok j a ↔ ok j b))

include dep in
private theorem tails_glue {P : Finset (Fin k)} (u : W k) (v z : codeSub gen)
    (hP : Agree P z.val u) (hQ : Agree (future scope P) z.val v.val) :
    (tails gen scope ok P u).card = (tails gen scope ok P v.val).card := by
  classical
  let e : (codeSub gen) ≃ (codeSub gen) := Equiv.addRight (v-z)
  apply Finset.card_bijective e e.bijective
  intro a
  rw [mem_tails, mem_tails]
  have hv (j : Fin k) : (e a).val j = a.val j + (v.val j-z.val j) := rfl
  have he (j : Fin t) (h : ¬ scope j ⊆ P) : ok j a.val ↔ ok j (e a).val := by
    apply dep
    intro p hp
    rw [hv, hQ p (future_pending h hp), sub_self, add_zero]
  have hp : Agree P a.val u ↔ Agree P (e a).val v.val := by
    constructor <;> intro ha p h
    · rw [hv,ha p h,← hP p h]; abel
    · have h' := ha p h
      rw [hv] at h'
      rw [← hP p h]
      linear_combination h'
  exact and_congr hp (forall_congr' fun j => imp_congr_right (he j))

private def newOK (P R : Finset (Fin k)) (w : W k) := ∀ j, ¬scope j ⊆ P → scope j ⊆ R → ok j w

include dep in
private theorem tails_branch {P : Finset (Fin k)} {p : Fin k} (hn : p ∉ P) (u : W k) (b : F) :
    let R := insert p P
    let v := Function.update u p b
    ((tails gen scope ok P u).filter fun z => z.val p = b).card =
      @ite _ (newOK scope ok P R v) (Classical.propDecidable _) (tails gen scope ok R v).card 0 := by
  classical
  intro R v
  have agree (z : codeSub gen) : Agree R z.val v ↔ Agree P z.val u ∧ z.val p = b := by
    constructor
    · intro h
      exact ⟨fun j hj => by simpa [v, Function.update_of_ne (show j ≠ p from fun he => hn (he ▸ hj))] using h j (Finset.mem_insert_of_mem hj), by simpa [v] using h p (Finset.mem_insert_self _ _)⟩
    · rintro ⟨h,hb⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa [v] using hb
      · simpa [v, Function.update_of_ne (show j ≠ p from fun he => hn (he ▸ hj))] using h j hj
  have same (z : codeSub gen) (hz : Agree R z.val v) (j : Fin t) (h : scope j ⊆ R) :
      ok j z.val ↔ ok j v := dep j _ _ (fun x hx => hz x (h hx))
  by_cases h : newOK scope ok P R v
  · rw [if_pos h]
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, mem_tails, agree]
    constructor
    · rintro ⟨⟨hP,hf⟩,hb⟩
      exact ⟨⟨hP,hb⟩,fun j hj => hf j (fun hP => hj (hP.trans (Finset.subset_insert _ _)))⟩
    · rintro ⟨hp,hf⟩
      refine ⟨⟨hp.1,fun j hj => ?_⟩,hp.2⟩
      by_cases hj' : scope j ⊆ R
      · exact (same z ((agree z).mpr hp) j hj').mpr (h j hj hj')
      · exact hf j hj'
  · rw [if_neg h,Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
    obtain ⟨hP,hf⟩ := (mem_tails gen scope ok).mp hz
    exact h fun j h1 h2 => (same z ((agree z).mpr ⟨hP,hb⟩) j h2).mp (hf j h1)

include dep in
private theorem tails_split {P : Finset (Fin k)} {p : Fin k} (hn : p ∉ P) (u : W k) :
    (tails gen scope ok P u).card = ∑ b : F,
      @ite _ (newOK scope ok P (insert p P) (Function.update u p b)) (Classical.propDecidable _)
        (tails gen scope ok (insert p P) (Function.update u p b)).card 0 := by
  classical
  simp_rw [← tails_branch gen scope ok dep hn u]
  simpa using (Finset.sum_card_fiberwise_eq_card_filter (tails gen scope ok P u) Finset.univ (fun z => z.val p)).symm

end Tail



section Greedy

variable {m : ℕ} {V : Type} [AddCommGroup V] [Module F V]

private def lin (g : Fin m → V) : W m →ₗ[F] V := Fintype.linearCombination F g
private lemma lin_apply (g : Fin m → V) (a : W m) : lin g a = ∑ j, a j • g j := rfl
private def Restr (S : Finset (Fin m)) (a : W m) := ∀ j ∉ S, a j = 0
private def spanAt (v : Fin m → V) (S : Finset (Fin m)) := Submodule.span F (v '' (S : Set (Fin m)))
private noncomputable def keep (v : Fin m → V) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => v j ∉ spanAt v (Finset.Iio j)

private lemma mem_spanAt (v : Fin m → V) (S : Finset (Fin m)) (z : V) :
    z ∈ spanAt v S ↔ ∃ a : W m, Restr S a ∧ lin v a = z := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      refine ⟨Pi.single j 1,?_,by simp [lin_apply,Pi.single_apply,ite_smul]⟩
      intro l hl
      exact Pi.single_eq_of_ne (show l ≠ j from fun e => hl (e.symm ▸ hj)) _
    | zero => exact ⟨0,fun _ _ => rfl,map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx,rfl⟩ := ha; obtain ⟨y,hy,rfl⟩ := hb
      exact ⟨x+y,fun j hj => by simp [hx j hj,hy j hj],map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨x,hx,rfl⟩ := ha
      exact ⟨c • x,fun j hj => by simp [hx j hj],map_smul _ _ _⟩
  · rintro ⟨a,ha,rfl⟩
    rw [lin_apply]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    · simp [ha j hj]

private lemma greedySpec (v : Fin m → V) : LinearIndepOn F v (keep v) ∧ spanAt v (keep v) = spanAt v Finset.univ := by
  classical
  let P (n : ℕ) := Finset.univ.filter (fun j : Fin m => j.val < n)
  let S (n : ℕ) := (P n) ∩ keep v
  have loop (n : ℕ) (hn : n ≤ m) : LinearIndepOn F v (S n) ∧ spanAt v (S n) = spanAt v (P n) := by
    induction n with
    | zero => simp [P,S,spanAt]
    | succ n ih =>
      let j : Fin m := ⟨n,by omega⟩
      obtain ⟨hl,he⟩ := ih (by omega)
      have ep : P (n+1) = insert j (P n) := by ext a; simp [P, j, Fin.ext_iff]; omega
      have ek : j ∈ keep v ↔ v j ∉ spanAt v (P n) := by
        simp only [keep,Finset.mem_filter, Finset.mem_univ,true_and]
        rw [show Finset.Iio j = P n by ext a; simp [P,j,Fin.lt_def]]
      have ins (R : Finset (Fin m)) : spanAt v (insert j R) = Submodule.span F (insert (v j) (v '' (R : Set (Fin m)))) := by simp [spanAt]
      by_cases hj : j ∈ keep v
      · have es : S (n+1) = insert j (S n) := by ext a; simp only [S,ep,Finset.mem_inter,Finset.mem_insert]; grind
        rw [es,ep,ins,ins,Submodule.span_insert,Submodule.span_insert]
        exact ⟨by simpa using hl.insert (show v j ∉ spanAt v (S n) by rw [he]; exact ek.mp hj), congrArg (fun a => (F ∙ v j) ⊔ a) he⟩
      · have es : S (n+1) = S n := by ext a; simp only [S,ep,Finset.mem_inter,Finset.mem_insert]; grind
        rw [es,ep,ins,Submodule.span_insert_eq_span ((not_not.mp (hj ∘ ek.mpr)) : v j ∈ spanAt v (P n))]
        exact ⟨hl,he⟩
  simpa [S,P] using loop m (le_refl m)

private lemma restr_lin_inj (v : Fin m → V) {a b : W m} (ha : Restr (keep v) a) (hb : Restr (keep v) b)
    (h : lin v a = lin v b) : a = b := by
  classical
  let S := keep v
  have small (c : W m) (hc : Restr S c) : ∑ j : S, c j.val • v j.val = lin v c := by
    rw [lin_apply,← Finset.sum_subtype S (fun _ => Iff.rfl) (fun j => c j • v j)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hc j hj])
  have he : (fun j : S => a j.val) = (fun j : S => b j.val) :=
    (linearIndependent_iff_injective_fintypeLinearCombination.mp (greedySpec v).1) (by change ∑ j : S, a j.val • v j.val = ∑ j : S, b j.val • v j.val; rw [small a ha,small b hb,h])
  funext j
  by_cases hj : j ∈ S
  · exact congrFun he ⟨j,hj⟩
  · rw [ha j hj,hb j hj]

end Greedy



section Codec

variable {k m : ℕ}
private abbrev Lab (g : Fin m → W k) (P Q : Finset (Fin k)) := ↥(codeSub g) ⧸ (kerOn g P ⊔ kerOn g Q)
private def label (g : Fin m → W k) (P Q : Finset (Fin k)) : W m →ₗ[F] Lab g P Q :=
  (kerOn g P ⊔ kerOn g Q).mkQ.comp (linGen g).rangeRestrict
private def cols (g : Fin m → W k) (P Q : Finset (Fin k)) (j : Fin m) : Lab g P Q := label g P Q (Pi.single j 1)
private lemma coords (g : Fin m → W k) (P Q : Finset (Fin k)) : lin (cols g P Q) = label g P Q := by
  ext a
  simp [lin_apply,Pi.single_apply,ite_smul,cols]

private def Fits (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) (a : W m) :=
  ∃ z : codeSub g, Agree P z.val u ∧ Agree Q z.val (linGen g a)
private lemma fits_label (g : Fin m → W k) (P Q : Finset (Fin k)) (a b : W m) :
    Fits g P Q (linGen g a) b ↔ label g P Q a = label g P Q b := (quot_eq_iff_glued g P Q ((linGen g).rangeRestrict a) ((linGen g).rangeRestrict b)).symm

private def allowed (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) (S : Finset (Fin m)) (force : Option (Fin m)) :=
  ∃ a : W m, Restr S a ∧ (∀ j, force = some j → a j = 1) ∧ Fits g P Q u a
private lemma free_spec (g : Fin m → W k) (P Q : Finset (Fin k)) (j : Fin m) :
    j ∈ keep (cols g P Q) ↔ ¬ allowed g P Q (g j) (Finset.Iio j) none := by
  classical
  have unit : linGen g (Pi.single j 1) = g j := by simp [linGen,Pi.single_apply,ite_smul]
  simp only [keep,Finset.mem_filter,Finset.mem_univ,true_and,mem_spanAt,coords,allowed]
  rw [← unit]
  simp [fits_label,cols,eq_comm]

private lemma fits_same (g : Fin m → W k) (P Q : Finset (Fin k)) {u : W k} {a b : W m}
    (ha : Fits g P Q u a) (hb : Fits g P Q u b) : label g P Q a = label g P Q b := by
  obtain ⟨z,hp,hq⟩ := ha
  obtain ⟨w,hr,hs⟩ := hb
  obtain ⟨c,hc⟩ := z.property
  obtain ⟨d,hd⟩ := w.property
  have hca := (fits_label g P Q c a).mp ⟨z,fun j _ => congrFun hc.symm j,hq⟩
  have hdb := (fits_label g P Q d b).mp ⟨w,fun j _ => congrFun hd.symm j,hs⟩
  exact hca.symm.trans (((fits_label g P Q c d).mp ⟨w,fun j hj => (hr j hj).trans ((hp j hj).symm.trans (congrFun hc.symm j)),fun j _ => congrFun hd.symm j⟩).trans hdb)

private lemma normal_exists (g : Fin m → W k) (P Q : Finset (Fin k)) {u : W k} (h : ∃ z : codeSub g, Agree P z.val u) :
    ∃! a : W m, Restr (keep (cols g P Q)) a ∧ Fits g P Q u a := by
  classical
  obtain ⟨z,hz⟩ := h
  obtain ⟨c,hc⟩ := z.property
  let v := cols g P Q
  have hmem : lin v c ∈ spanAt v (keep v) := by
    rw [(greedySpec v).2,mem_spanAt]
    exact ⟨c,fun _ hj => False.elim (hj (Finset.mem_univ _)),rfl⟩
  obtain ⟨a,hS,he⟩ := (mem_spanAt _ _ _).mp hmem
  have he' : label g P Q a = label g P Q c := by simpa [v,coords] using he
  obtain ⟨w,h1,h2⟩ := (fits_label g P Q c a).mpr he'.symm
  have hA : Fits g P Q u a := ⟨w,fun j hj => (h1 j hj).trans ((congrFun hc j).trans (hz j hj)),h2⟩
  refine ⟨a,⟨hS,hA⟩,?_⟩
  rintro b ⟨hb1,hb2⟩
  exact restr_lin_inj v hb1 hS (by simpa [v,coords] using fits_same g P Q hb2 hA)

end Codec


open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (N : ℕ) := (Fin N → Bool) → Bool

def Scheduled (N : ℕ) (k : ℕ) (S : Set (Sig N)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack N ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem startSched (N : ℕ) :
    Scheduled N 0 (Set.range (fun i : Fin N => fun x : Fin N → Bool => x i)) := by
  refine ⟨[], rfl, by simp [ReadsBack], by simp [FanInTwo], ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
  refine ⟨i.val, by simp, fun x => ?_⟩
  change (List.ofFn x).getD i.val false = x i
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem realizeDeps {N k : ℕ} {S : Set (Sig N)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x)
    (deps : List (Sig N)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List ℕ, is.length = deps.length ∧ (∀ i ∈ is, i < N + k) ∧
      ∀ x : Fin N → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

theorem pushSched {N k : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Scheduled N (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin N → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = N + k := by
    rw [wireLength]; simpa using congrArg (N + ·) hgs
  have hsnoc (x : Fin N → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x]
    rw [hvalues x, hval x]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · rw [List.mem_singleton.mp hg']
      exact ⟨hop, by change is.length ≤ 2; simpa only [his] using hlen⟩
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨N + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

theorem finishFinBits {N k L : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (bits : Fin L → Sig N) (hbits : ∀ p, bits p ∈ S) :
    ∃ (C : Circuit) (out : Fin L → Fin (N + C.size)),
      FanInTwo C ∧ ReadsBack N C ∧ C.size = k ∧
      ∀ (p : Fin L) (x : Fin N → Bool),
        (C.wires (List.ofFn x)).getD (out p).val false = bits p x := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  have hcho : ∀ p : Fin L, ∃ i : Fin (N + gs.length),
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i.val false = bits p x := by
    intro p
    obtain ⟨i, hi, hv⟩ := hw (bits p) (hbits p)
    exact ⟨⟨i, by omega⟩, hv⟩
  choose out hout using hcho
  refine ⟨⟨gs, 0⟩, out, hf, hr, hgs, ?_⟩
  intro p x
  exact hout p x

structure Build {N : ℕ} (A B : Set (Sig N)) (b : ℕ) : Prop where
  run : ∀ {k : ℕ} {S : Set (Sig N)}, Scheduled N k S → A ⊆ S →
    ∃ c ≤ b, Scheduled N (k + c) (S ∪ B)

theorem idleB {N : ℕ} {A B : Set (Sig N)} (h : B ⊆ A) : Build A B 0 :=
  ⟨fun hs ha => ⟨0, le_rfl, by simpa [Set.union_eq_left.mpr (h.trans ha)] using hs⟩⟩

theorem relaxB {N : ℕ} {A A' B B' : Set (Sig N)} {b b' : ℕ}
    (H : Build A B b) (hA : A ⊆ A') (hB : B' ⊆ A' ∪ B) (hb : b ≤ b') : Build A' B' b' :=
  ⟨fun hs ha => by
    obtain ⟨c, hc, hsc⟩ := H.run hs (hA.trans ha)
    obtain ⟨gs, hgs, hr, hf, hw⟩ := hsc
    refine ⟨c, hc.trans hb, gs, hgs, hr, hf, fun a hmem => ?_⟩
    rcases hmem with h1 | h2
    · exact hw a (Or.inl h1)
    · rcases hB h2 with h2a | h2b
      · exact hw a (Or.inl (ha h2a))
      · exact hw a (Or.inr h2b)⟩

theorem seqB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A (B ∪ C) (b + c) :=
  ⟨fun hs ha => by
    obtain ⟨c1, hc1, hs1⟩ := H1.run hs ha
    obtain ⟨c2, hc2, hs2⟩ := H2.run hs1
      (Set.union_subset (ha.trans Set.subset_union_left) Set.subset_union_right)
    refine ⟨c1 + c2, Nat.add_le_add hc1 hc2, ?_⟩
    simpa [Nat.add_assoc, Set.union_assoc] using hs2⟩

theorem seq2B {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A C (b + c) :=
  relaxB (seqB H1 H2) le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem extB {N : ℕ} {A B : Set (Sig N)} {b : ℕ} (H : Build A B b) : Build A (A ∪ B) b :=
  relaxB H le_rfl le_rfl le_rfl

theorem transB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build B C c) : Build A C (b + c) :=
  relaxB (seqB H1 (relaxB H2 Set.subset_union_right Set.subset_union_right le_rfl))
    le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem gateB {N : ℕ} {A : Set (Sig N)} (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ A)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Build A {out} 1 :=
  ⟨fun hs ha => ⟨1, le_rfl, by
    simpa [Set.union_singleton] using
      pushSched hs op deps out hop hlen (fun a hm => ha (hdeps a hm)) hval⟩⟩

theorem constB {N : ℕ} {A : Set (Sig N)} (b : Bool) : Build A {fun _ => b} 1 := by
  cases b with
  | false => exact gateB .or [] (fun _ => false) (by simp) (by simp) (by simp) (fun _ => rfl)
  | true => exact gateB .and [] (fun _ => true) (by simp) (by simp) (by simp) (fun _ => rfl)

theorem notB {N : ℕ} {A : Set (Sig N)} {f : Sig N} (hf : f ∈ A) :
    Build A {fun x => !(f x)} 1 :=
  gateB .not [f] (fun x => !(f x)) (by simp) (by simp) (by simpa using hf) (fun _ => rfl)

theorem andB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x && g x} 1 :=
  gateB .and [f, g] (fun x => f x && g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem orB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x || g x} 1 :=
  gateB .or [f, g] (fun x => f x || g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem xor_eq_or_and_not_and (a b : Bool) :
    xor a b = ((a || b) && !(a && b)) := by
  cases a <;> cases b <;> rfl

theorem xorB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => xor (f x) (g x)} 4 := by
  let s1 : Sig N := fun x => f x || g x
  let s2 : Sig N := fun x => f x && g x
  let s3 : Sig N := fun x => !(s2 x)
  let s4 : Sig N := fun x => s1 x && s3 x
  have h1 : Build A {s1} 1 := orB hf hg
  have h2 : Build (A ∪ {s1}) {s2} 1 := andB (Or.inl hf) (Or.inl hg)
  have h3 : Build (A ∪ ({s1} ∪ {s2})) {s3} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({s1} ∪ {s2}) ∪ {s3})) {s4} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have heq : s4 = fun x => xor (f x) (g x) := by
    funext x
    simp only [s4, s3, s2, s1]
    exact (xor_eq_or_and_not_and (f x) (g x)).symm
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem iteB {N : ℕ} {A : Set (Sig N)} {c a b : Sig N}
    (hc : c ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    Build A {fun x => if c x then a x else b x} 4 := by
  let nc : Sig N := fun x => !(c x)
  let t1 : Sig N := fun x => c x && a x
  let t2 : Sig N := fun x => nc x && b x
  let out : Sig N := fun x => t1 x || t2 x
  have h1 : Build A {nc} 1 := notB hc
  have h2 : Build (A ∪ {nc}) {t1} 1 := andB (Or.inl hc) (Or.inl ha)
  have h3 : Build (A ∪ ({nc} ∪ {t1})) {t2} 1 :=
    andB (Or.inr (Or.inl rfl)) (Or.inl hb)
  have h4 : Build (A ∪ (({nc} ∪ {t1}) ∪ {t2})) {out} 1 :=
    orB (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
  have heq : out = fun x => if c x then a x else b x := by
    funext x
    simp only [out, t1, t2, nc]
    cases c x <;> cases a x <;> cases b x <;> rfl
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem listB {N : ℕ} {α : Type*} {A : Set (Sig N)} (F : α → Set (Sig N)) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, Build A (F a) c) :
    Build A (⋃ a ∈ xs, F a) (xs.length * c) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    exact idleB (by simp)
  | cons a xs ih =>
    have h1 := h a List.mem_cons_self
    have h2 : Build (A ∪ F a) (⋃ b ∈ xs, F b) (xs.length * c) :=
      relaxB (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
        Set.subset_union_left Set.subset_union_right le_rfl
    have hseq := seqB h1 h2
    refine relaxB hseq le_rfl ?_ (by simp [Nat.succ_mul, Nat.add_comm])
    intro f hf
    simp only [Set.mem_iUnion, List.mem_cons] at hf
    rcases hf with ⟨b, rfl | hb, hfb⟩
    · exact Or.inr (Or.inl hfb)
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hfb⟩⟩))

theorem finB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Set (Sig N)) (c : ℕ)
    (h : ∀ i : Fin n, Build A (F i) c) :
    Build A (⋃ i : Fin n, F i) (n * c) := by
  have hl := listB F c (List.finRange n) (fun i _ => h i)
  refine relaxB hl le_rfl ?_ (by simp)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨i, hfi⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨List.mem_finRange i, hfi⟩⟩)

theorem finSigB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Sig N) (c : ℕ)
    (h : ∀ i : Fin n, Build A {F i} c) :
    Build A (Set.range F) (n * c) := by
  refine relaxB (finB (fun i => {F i}) c h) le_rfl ?_ le_rfl
  intro f hf
  rcases Set.mem_range.mp hf with ⟨i, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, rfl⟩)

theorem fin2SigB {N n1 n2 : ℕ} {A : Set (Sig N)} (F : Fin n1 → Fin n2 → Sig N) (c : ℕ)
    (h : ∀ i j, Build A {F i j} c) :
    Build A {f | ∃ i j, F i j = f} (n1 * (n2 * c)) := by
  have h1 : Build A (⋃ i : Fin n1, Set.range (F i)) (n1 * (n2 * c)) :=
    finB (fun i => Set.range (F i)) (n2 * c) (fun i => finSigB (F i) c (fun j => h i j))
  refine relaxB h1 le_rfl ?_ le_rfl
  rintro f ⟨i, j, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩)

theorem unionB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build A C c) : Build A (B ∪ C) (b + c) :=
  seqB H1 (relaxB H2 Set.subset_union_left Set.subset_union_right le_rfl)

theorem andListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (htrue : (fun _ => true) ∈ A) :
    Build A {fun x => xs.all (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using htrue)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.all (fun g => g x)})
        {fun x => (f :: xs).all (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).all (fun g => g x)) =
          (fun x => f x && xs.all (fun g => g x)) := by
        funext x; simp [List.all_cons]
      rw [heq]
      exact andB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

theorem orListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xs.any (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.any (fun g => g x)})
        {fun x => (f :: xs).any (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).any (fun g => g x)) =
          (fun x => f x || xs.any (fun g => g x)) := by
        funext x; simp [List.any_cons]
      rw [heq]
      exact orB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

def xorList (bs : List Bool) : Bool :=
  bs.foldr xor false

theorem xorListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xorList (xs.map fun f => f x)} (4 * xs.length) := by
  induction xs with
  | nil =>
    exact idleB (by simpa [xorList] using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xorList (xs.map fun g => g x)})
        {fun x => xorList ((f :: xs).map fun g => g x)} 4 := by
      have heq : (fun x => xorList ((f :: xs).map fun g => g x)) =
          (fun x => xor (f x) (xorList (xs.map fun g => g x))) := by
        funext x; rfl
      rw [heq]
      exact xorB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp; omega)

theorem iterB {N : ℕ} {α : Type*} (Sigs : ((Fin N → Bool) → α) → Set (Sig N))
    (step : ℕ → α → α) (c : ℕ) (Base : Set (Sig N))
    (hstep : ∀ t (st : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st) (Sigs (fun x => step t (st x))) c) :
    ∀ T (st0 : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st0)
        (Sigs (fun x => (List.range T).foldl (fun s t => step t s) (st0 x)))
        (T * c) := by
  intro T
  induction T with
  | zero =>
    intro st0
    simpa using idleB (A := Base ∪ Sigs st0) (B := Sigs st0) Set.subset_union_right
  | succ T ih =>
    intro st0
    let stT : (Fin N → Bool) → α :=
      fun x => (List.range T).foldl (fun s t => step t s) (st0 x)
    have h1 : Build (Base ∪ Sigs st0) (Sigs stT) (T * c) := ih st0
    have h2 : Build ((Base ∪ Sigs st0) ∪ Sigs stT) (Sigs (fun x => step T (stT x))) c :=
      relaxB (hstep T stT)
        (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)
        Set.subset_union_right le_rfl
    have heq : (fun x => (List.range (T + 1)).foldl (fun s t => step t s) (st0 x)) =
        (fun x => step T (stT x)) := by
      funext x
      simp [List.range_succ, List.foldl_append, stT]
    rw [heq]
    exact relaxB (seq2B h1 h2) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])

def faSum (a b c : Bool) : Bool := xor (xor a b) c

def faCarry (a b c : Bool) : Bool := (a && b) || (xor a b && c)

theorem fullAdderB {N : ℕ} {A : Set (Sig N)} {fa fb fc : Sig N}
    (ha : fa ∈ A) (hb : fb ∈ A) (hc : fc ∈ A) :
    Build A ({fun x => faSum (fa x) (fb x) (fc x), fun x => faCarry (fa x) (fb x) (fc x)}) 9 := by
  let abOr : Sig N := fun x => fa x || fb x
  let abAnd : Sig N := fun x => fa x && fb x
  let abNand : Sig N := fun x => !(abAnd x)
  let t1 : Sig N := fun x => abOr x && abNand x
  let tcOr : Sig N := fun x => t1 x || fc x
  let tcAnd : Sig N := fun x => t1 x && fc x
  let tcNand : Sig N := fun x => !(tcAnd x)
  let sOut : Sig N := fun x => tcOr x && tcNand x
  let cOut : Sig N := fun x => abAnd x || tcAnd x
  have h1 : Build A {abOr} 1 := orB ha hb
  have h2 : Build (A ∪ {abOr}) {abAnd} 1 := andB (Or.inl ha) (Or.inl hb)
  have h3 : Build (A ∪ ({abOr} ∪ {abAnd})) {abNand} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({abOr} ∪ {abAnd}) ∪ {abNand})) {t1} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have h5 : Build (A ∪ ((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1})) {tcOr} 1 :=
    orB (Or.inr (Or.inr rfl)) (Or.inl hc)
  have h6 : Build (A ∪ (((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr})) {tcAnd} 1 :=
    andB (Or.inr (Or.inl (Or.inr rfl))) (Or.inl hc)
  have h7 : Build (A ∪ ((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd})) {tcNand} 1 :=
    notB (Or.inr (Or.inr rfl))
  have h8 : Build (A ∪ (((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand})) {sOut} 1 :=
    andB (Or.inr (Or.inl (Or.inl (Or.inr rfl)))) (Or.inr (Or.inr rfl))
  have h9 : Build (A ∪ ((((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand}) ∪ {sOut})) {cOut} 1 :=
    orB (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
        (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
  have hall := seqB (seqB (seqB (seqB (seqB (seqB (seqB (seqB h1 h2) h3) h4) h5) h6) h7) h8) h9
  have hsEq : sOut = fun x => faSum (fa x) (fb x) (fc x) := by
    funext x
    simp only [sOut, tcOr, tcNand, tcAnd, t1, abOr, abNand, abAnd, faSum]
    rw [xor_eq_or_and_not_and (fa x) (fb x), xor_eq_or_and_not_and _ (fc x)]
  have hcEq : cOut = fun x => faCarry (fa x) (fb x) (fc x) := by
    funext x
    simp only [cOut, tcAnd, t1, abOr, abNand, abAnd, faCarry]
    rw [xor_eq_or_and_not_and (fa x) (fb x)]
  refine relaxB hall le_rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · rw [← hsEq]
    exact Or.inr (Or.inl (Or.inr rfl))
  · rw [← hcEq]
    exact Or.inr (Or.inr rfl)

def rippleCarry (a b : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => faCarry (a.testBit j) (b.testBit j) (rippleCarry a b j)

theorem testBit_eq_decide_div_mod (x j : ℕ) :
    x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]

theorem mod_two_pow_succ_eq (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + (if a.testBit j then 2 ^ j else 0) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv1 := Nat.div_add_mod a (2 ^ j)
  have hdiv2 := Nat.div_add_mod (a / 2 ^ j) 2
  have ha_eq : a = (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) + 2 ^ (j + 1) * (a / 2 ^ j / 2) := by
    rw [Nat.pow_succ]
    have h1 : 2 ^ j * (a / 2 ^ j) = 2 ^ j * (2 * (a / 2 ^ j / 2) + (a / 2 ^ j) % 2) := by
      rw [hdiv2]
    rw [Nat.mul_add] at h1
    have h2 : 2 ^ j * (2 * (a / 2 ^ j / 2)) = 2 ^ j * 2 * (a / 2 ^ j / 2) := by ring
    omega
  have hlt_rem : a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) < 2 ^ (j + 1) := by
    have h1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    have h2 : (a / 2 ^ j) % 2 ≤ 1 := by have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
    have h3 : 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j := by
      calc 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ h2
        _ = 2 ^ j := Nat.mul_one _
    rw [Nat.pow_succ]; omega
  have h1 : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := by
    conv_lhs => rw [ha_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  rw [h1, testBit_eq_decide_div_mod a j]
  have hcases : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  rcases hcases with h | h <;> simp [h]

theorem rippleCarry_spec (a b : ℕ) :
    ∀ j : ℕ,
      rippleCarry a b j = decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j) ∧
      (a + b).testBit j = faSum (a.testBit j) (b.testBit j) (rippleCarry a b j) := by
  intro j
  have hcarry : ∀ k : ℕ, rippleCarry a b k = decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k) := by
    intro k
    induction k with
    | zero => simp [rippleCarry, Nat.mod_one]
    | succ k ih =>
      unfold rippleCarry
      rw [ih, mod_two_pow_succ_eq a k, mod_two_pow_succ_eq b k]
      have ha_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_lt : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;>
        by_cases h3 : 2 ^ k ≤ a % 2 ^ k + b % 2 ^ k <;>
        simp [faCarry, h3, hp] <;> omega
  refine ⟨hcarry j, ?_⟩
  rw [hcarry j]
  have hdiv : (a + b) / 2 ^ j =
      a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
    have ha := Nat.div_add_mod a (2 ^ j)
    have hb := Nat.div_add_mod b (2 ^ j)
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hsum : a + b = (a % 2 ^ j + b % 2 ^ j) + (a / 2 ^ j + b / 2 ^ j) * 2 ^ j := by
      have : 2 ^ j * (a / 2 ^ j) = (a / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      have : 2 ^ j * (b / 2 ^ j) = (b / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      rw [Nat.add_mul]; omega
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
    omega
  have hcdiv : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j = if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0 := by
    have ha_lt : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    have hb_lt : b % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    by_cases hle : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j
    · simp only [hle, ↓reduceIte]
      have hsub : a % 2 ^ j + b % 2 ^ j = (a % 2 ^ j + b % 2 ^ j - 2 ^ j) + 1 * 2 ^ j := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  rw [testBit_eq_decide_div_mod (a + b) j, testBit_eq_decide_div_mod a j,
    testBit_eq_decide_div_mod b j, hdiv, hcdiv]
  have ha2 : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  have hb2 : (b / 2 ^ j) % 2 = 0 ∨ (b / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (b / 2 ^ j) (by omega : 0 < 2); omega
  have hmod : (a / 2 ^ j + b / 2 ^ j + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 =
      ((a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 := by
    omega
  rw [hmod]
  by_cases hc : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j <;>
  rcases ha2 with ha | ha <;>
  rcases hb2 with hb | hb <;>
  simp [faSum, hc, ha, hb]

def bitsOf {N : ℕ} (L : ℕ) (F : (Fin N → Bool) → ℕ) : Fin L → Sig N :=
  fun j x => (F x).testBit j.val

theorem rippleB {N : ℕ} {A : Set (Sig N)} (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A) :
    ∀ L : ℕ,
      (∀ j : Fin L, (fun x => (F x).testBit j.val) ∈ A) →
      (∀ j : Fin L, (fun x => (G x).testBit j.val) ∈ A) →
      Build A
        ((Set.range (bitsOf L (fun x => F x + G x))) ∪ {fun x => rippleCarry (F x) (G x) L})
        (9 * L) := by
  intro L
  induction L with
  | zero =>
    intro _ _
    simp only [Nat.mul_zero]
    apply idleB
    intro f hf
    rcases hf with ⟨j, _⟩ | rfl
    · exact Fin.elim0 j
    · exact hfalse
  | succ L ih =>
    intro hF hG
    have hprev := ih (fun j => hF j.castSucc) (fun j => hG j.castSucc)
    have hstep : Build
        (A ∪ (Set.range (bitsOf L (fun x => F x + G x)) ∪ {fun x => rippleCarry (F x) (G x) L}))
        ({fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L),
          fun x => faCarry ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L)}) 9 :=
      fullAdderB (Or.inl (hF (Fin.last L))) (Or.inl (hG (Fin.last L))) (Or.inr (Or.inr rfl))
    have hseq := seqB hprev hstep
    refine relaxB hseq le_rfl ?_ (by omega)
    intro f hf
    rcases hf with ⟨j, rfl⟩ | rfl
    · by_cases hj : j.val < L
      · have hjeq : bitsOf (L + 1) (fun x => F x + G x) j =
            bitsOf L (fun x => F x + G x) ⟨j.val, hj⟩ := rfl
        rw [hjeq]
        exact Or.inr (Or.inl (Or.inl ⟨⟨j.val, hj⟩, rfl⟩))
      · have hjeq : j.val = L := by omega
        have hfeq : bitsOf (L + 1) (fun x => F x + G x) j =
            fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L) := by
          funext x
          unfold bitsOf
          rw [hjeq]
          exact (rippleCarry_spec (F x) (G x) L).2
        rw [hfeq]
        exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem sumTwoB {N : ℕ} {A : Set (Sig N)} (L : ℕ) (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin L, bitsOf L F j ∈ A)
    (hG : ∀ j : Fin L, bitsOf L G j ∈ A) :
    Build A (Set.range (bitsOf L (fun x => F x + G x))) (9 * L) :=
  relaxB (rippleB F G hfalse L hF hG) le_rfl
    (fun _ hf => Or.inr (Or.inl hf)) le_rfl

def sumListVal {N : ℕ} : List ((Fin N → Bool) → ℕ) → (Fin N → Bool) → ℕ
  | [] => fun _ => 0
  | f :: fs => fun x => f x + sumListVal fs x

theorem sumListB {N : ℕ} {A : Set (Sig N)} (L : ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (Fs : List ((Fin N → Bool) → ℕ))
    (hFs : ∀ F ∈ Fs, ∀ j : Fin L, bitsOf L F j ∈ A) :
    Build A (Set.range (bitsOf L (sumListVal Fs))) (Fs.length * (9 * L)) := by
  induction Fs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    apply idleB
    rintro _ ⟨j, rfl⟩
    have : bitsOf L (sumListVal ([] : List ((Fin N → Bool) → ℕ))) j = fun _ => false := by
      funext x; simp [bitsOf, sumListVal]
    rw [this]; exact hfalse
  | cons F Fs ih =>
    have h1 := ih (fun G hG => hFs G (List.mem_cons_of_mem F hG))
    have h2 : Build (A ∪ Set.range (bitsOf L (sumListVal Fs)))
        (Set.range (bitsOf L (fun x => F x + sumListVal Fs x))) (9 * L) :=
      sumTwoB L F (sumListVal Fs) (Or.inl hfalse)
        (fun j => Or.inl (hFs F List.mem_cons_self j))
        (fun j => Or.inr ⟨j, rfl⟩)
    refine relaxB (seq2B h1 h2) le_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    ring_nf
    omega

def firstTrue {n : ℕ} (cond : Fin n → Bool) (i : Fin n) : Bool :=
  cond i && !(List.finRange n |>.filter (fun j => decide (j.val < i.val)) |>.any cond)

theorem firstTrue_spec {n : ℕ} (cond : Fin n → Bool) (i : Fin n) :
    firstTrue cond i = true ↔ cond i = true ∧ ∀ j : Fin n, j.val < i.val → cond j = false := by
  unfold firstTrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by
      have := h2 j hj
      cases h : cond j <;> simp_all⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by simp [h2 j hj]⟩

theorem firstTrue_unique {n : ℕ} (cond : Fin n → Bool) {i j : Fin n}
    (hi : firstTrue cond i = true) (hj : firstTrue cond j = true) : i = j := by
  have hi' := (firstTrue_spec cond i).mp hi
  have hj' := (firstTrue_spec cond j).mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hj'.2 i hlt
    rw [hi'.1] at this
    exact Bool.noConfusion this
  · have := hi'.2 j hgt
    rw [hj'.1] at this
    exact Bool.noConfusion this

theorem exists_firstTrue_iff {n : ℕ} (cond : Fin n → Bool) :
    (∃ i : Fin n, firstTrue cond i = true) ↔ (∃ i : Fin n, cond i = true) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((firstTrue_spec cond i).mp hi).1⟩
  · rintro ⟨i0, hi0⟩
    classical
    have hex : ∃ k : ℕ, ∃ h : k < n, cond ⟨k, h⟩ = true := ⟨i0.val, i0.isLt, hi0⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk, hcond⟩
    refine ⟨⟨k, hk⟩, (firstTrue_spec cond ⟨k, hk⟩).mpr ⟨hcond, ?_⟩⟩
    intro j hj
    by_contra hne
    have hjtrue : cond j = true := by cases h : cond j <;> simp_all
    exact Nat.find_min hex hj ⟨j.isLt, hjtrue⟩

theorem firstTrueB {N n : ℕ} {A : Set (Sig N)} (cond : Fin n → Sig N)
    (hfalse : (fun _ => false) ∈ A)
    (hcond : ∀ i : Fin n, cond i ∈ A) :
    Build A (Set.range (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i)) (n * (n + 2)) := by
  refine finSigB (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i) (n + 2) ?_
  intro i
  let xs : List (Sig N) := (List.finRange n |>.filter (fun j => decide (j.val < i.val))).map cond
  have hxs : ∀ f ∈ xs, f ∈ A := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
    exact hcond j
  have h1 : Build A {fun x => xs.any (fun f => f x)} xs.length := orListB xs hxs hfalse
  have h2 : Build (A ∪ {fun x => xs.any (fun f => f x)})
      {fun x => !(xs.any (fun f => f x))} 1 := notB (Or.inr rfl)
  have h3 : Build ((A ∪ {fun x => xs.any (fun f => f x)}) ∪ {fun x => !(xs.any (fun f => f x))})
      {fun x => cond i x && !(xs.any (fun f => f x))} 1 :=
    andB (Or.inl (Or.inl (hcond i))) (Or.inr rfl)
  have hlen : xs.length ≤ n := by
    calc
      xs.length = (List.finRange n |>.filter (fun j => decide (j.val < i.val))).length :=
        List.length_map _
      _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have heq : (fun x => cond i x && !(xs.any (fun f => f x))) =
      (fun x => firstTrue (fun j => cond j x) i) := by
    funext x
    simp [firstTrue, xs, List.any_map]
  rw [← heq]
  exact relaxB (transB (transB (extB h1) (extB h2)) h3) le_rfl Set.subset_union_right (by omega)

def z2b (x : ZMod 2) : Bool := decide (x ≠ 0)

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide +kernel

theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_zero : z2b 0 = false := by decide +kernel

theorem z2b_one : z2b 1 = true := by decide +kernel

theorem z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem z2b_mul (x y : ZMod 2) : z2b (x * y) = (z2b x && z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> rfl

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> rfl

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2_mul_self (x : ZMod 2) : x * x = x := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_sum {α : Type*} (l : List α) (f : α → ZMod 2) :
    z2b (l.map f).sum = xorList (l.map (fun a => z2b (f a))) := by
  induction l with
  | nil => simp [xorList, z2b_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, z2b_add, ih, xorList, List.foldr_cons]

theorem z2b_fin_sum {n : ℕ} (f : Fin n → ZMod 2) :
    z2b (∑ i : Fin n, f i) = xorList ((List.finRange n).map (fun i => z2b (f i))) := by
  rw [Fin.sum_univ_def, z2b_sum]

structure GaussState (R C P : ℕ) where
  used : Fin R → Bool
  M : Fin R → Fin C → ZMod 2
  Pay : Fin R → Fin P → ZMod 2

def gaussStep {R C P : ℕ} (col : ℕ) (st : GaussState R C P) : GaussState R C P :=
  if hcol : col < C then
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let isPiv : Fin R → Bool := firstTrue cond
    let pivM : Fin C → ZMod 2 := fun c =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
    let pivP : Fin P → ZMod 2 := fun p =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
    { used := fun r => st.used r || isPiv r
      M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
      Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p }
  else st

def gaussElim {R C P : ℕ} (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    GaussState R C P :=
  (List.range C).foldl (fun st col => gaussStep col st) ⟨fun _ => false, M0, Pay0⟩

theorem gaussStep_spec {R C P : ℕ} (col : ℕ) (hcol : col < C) (st : GaussState R C P) :
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let st' := gaussStep col st
    (∀ r, st'.used r = true ↔ st.used r = true ∨ firstTrue cond r = true) ∧
    ((∀ r, cond r = false) → st' = st) ∧
    (∀ p0, firstTrue cond p0 = true →
      st'.M p0 = st.M p0 ∧ st'.Pay p0 = st.Pay p0 ∧
      ∀ r, r ≠ p0 →
        st'.M r = st.M r + (st.M r c0) • st.M p0 ∧
        st'.Pay r = st.Pay r + (st.M r c0) • st.Pay p0) := by
  intro c0 cond st'
  have hst' : st' =
      let isPiv : Fin R → Bool := firstTrue cond
      let pivM : Fin C → ZMod 2 := fun c =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
      let pivP : Fin P → ZMod 2 := fun p =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
      { used := fun r => st.used r || isPiv r
        M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
        Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p } := by
    simp only [st', gaussStep, hcol, ↓reduceDIte, c0, cond]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hst']
    simp
  · intro hnone
    have hnoPiv : ∀ r, firstTrue cond r = false := by
      intro r
      cases h : firstTrue cond r
      · rfl
      · have := ((firstTrue_spec cond r).mp h).1
        rw [hnone r] at this
        exact Bool.noConfusion this
    rw [hst']
    cases st with
    | mk u M Pay =>
      have hany0 : ((List.finRange R).any (fun _ => false)) = false := by simp
      dsimp only
      congr 1
      · funext r; simp [hnoPiv r]
      · funext r c
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
      · funext r p
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
  · intro p0 hp0
    have huniq : ∀ r, firstTrue cond r = true ↔ r = p0 := fun r =>
      ⟨fun h => firstTrue_unique cond h hp0, fun h => h ▸ hp0⟩
    have hpivM : ∀ c, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
        st.M p0 c := by
      intro c
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
          z2b (st.M p0 c) := by
        cases h : z2b (st.M p0 c)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    have hpivP : ∀ p, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
        st.Pay p0 p := by
      intro p
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
          z2b (st.Pay p0 p) := by
        cases h : z2b (st.Pay p0 p)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    rw [hst']
    refine ⟨?_, ?_, ?_⟩
    · funext c; simp [hp0]
    · funext p; simp [hp0]
    · intro r hr
      have hrf : firstTrue cond r = false := by
        cases h' : firstTrue cond r
        · rfl
        · exact absurd ((huniq r).mp h') hr
      refine ⟨?_, ?_⟩
      · funext c
        simp only [hrf, Bool.not_false, Bool.true_and, hpivM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]
      · funext p
        simp only [hrf, Bool.not_false, Bool.true_and, hpivP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]

theorem gaussElim_invariants {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
    (∀ r, st.used r = true → ∃ c : Fin C, st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
    (∀ r, st.used r = false → ∀ c : Fin C, st.M r c = 0) ∧
    (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
      (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
      ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
    (∀ (PropRow : (Fin C → ZMod 2) → Prop),
      PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
      (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
  have hloop : ∀ t ≤ C,
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
      (∀ r, st.used r = true → ∃ c : Fin C, c.val < t ∧ st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
      (∀ r, st.used r = false → ∀ c : Fin C, c.val < t → st.M r c = 0) ∧
      (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
        (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
        ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
      (∀ (PropRow : (Fin C → ZMod 2) → Prop),
        PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
        (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro r h; exact Bool.noConfusion h
      · intro r _ c hc; omega
      · intro _ _ _ _ _; exact Iff.rfl
      · intro _ _ _ h; exact h
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hspan, hpiv, hzero, hlin, hprop⟩
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      have hst_next : (List.range (t + 1)).foldl (fun s col => gaussStep col s)
          ⟨fun _ => false, M0, Pay0⟩ = gaussStep t st := by
        simp [List.range_succ, List.foldl_append, st]
      rw [hst_next]
      have hcol : t < C := by omega
      let c0 : Fin C := ⟨t, hcol⟩
      let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
      rcases gaussStep_spec t hcol st with ⟨hused, hnone, hsome⟩
      by_cases hex : ∃ r : Fin R, cond r = true
      · rcases (exists_firstTrue_iff cond).mpr hex with ⟨p0, hp0⟩
        rcases hsome p0 hp0 with ⟨hMp0, hPp0, hother⟩
        have hp0_cond := ((firstTrue_spec cond p0).mp hp0).1
        have hp0_unused : st.used p0 = false := by
          simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hp0_cond
          exact hp0_cond.1
        have hp0_one : st.M p0 c0 = 1 := by
          simp only [cond, Bool.and_eq_true] at hp0_cond
          have := hp0_cond.2
          rcases z2_cases (st.M p0 c0) with h | h
          · simp [h, z2b_zero] at this
          · exact h
        have hstep_span : Submodule.span (ZMod 2) (Set.range (gaussStep t st).M) =
            Submodule.span (ZMod 2) (Set.range st.M) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · rw [(hother r hr).1]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [← hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · have heq : st.M r = (gaussStep t st).M r + (st.M r c0) • (gaussStep t st).M p0 := by
                rw [(hother r hr).1, hMp0, add_assoc]
                have h2 : (st.M r c0) • st.M p0 + (st.M r c0) • st.M p0 = 0 := by
                  funext c; simp [z2_add_self]
                rw [h2, add_zero]
              rw [heq]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
        refine ⟨hstep_span.trans hspan, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases (hused r).mp hr with hr_old | hr_new
          · rcases hpiv r hr_old with ⟨c, hct, hrc1, hoth⟩
            have hp0_ne : p0 ≠ r := fun h => by rw [h, hr_old] at hp0_unused; exact Bool.noConfusion hp0_unused
            have hp0c0 : st.M p0 c = 0 := hoth p0 hp0_ne
            refine ⟨c, by omega, ?_, ?_⟩
            · have hrp0 : r ≠ p0 := Ne.symm hp0_ne
              have := congrFun (hother r hrp0).1 c
              rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hrc1]
            · intro j hj
              by_cases hjp0 : j = p0
              · subst hjp0; rw [hMp0]; exact hp0c0
              · have := congrFun (hother j hjp0).1 c
                rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hoth j hj]
          · have hrp0 : r = p0 := firstTrue_unique cond hr_new hp0
            subst hrp0
            refine ⟨c0, by simp [c0], by rw [hMp0]; exact hp0_one, ?_⟩
            intro j hj
            have := congrFun (hother j hj).1 c0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0_one, mul_one] at this
            rw [this, z2_add_self]
        · intro r hr c hc
          have hr_old : st.used r = false := by
            cases hu : st.used r
            · rfl
            · have := (hused r).mpr (Or.inl hu)
              rw [hr] at this; exact Bool.noConfusion this
          have hr_ne : r ≠ p0 := by
            intro h; subst h
            have := (hused r).mpr (Or.inr hp0)
            rw [hr] at this; exact Bool.noConfusion this
          have hm := congrFun (hother r hr_ne).1 c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
          by_cases hct : c.val < t
          · rw [hm, hzero r hr_old c hct, hzero p0 hp0_unused c hct, mul_zero, add_zero]
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            rw [hm, hp0_one, mul_one, z2_add_self]
        · intro α _ _ f hf
          rw [← hlin α f hf]
          have hscale : ∀ (s : ZMod 2) m1 m2 p1 p2,
              f (m1 + s • m2) (p1 + s • p2) = f m1 p1 + s • f m2 p2 := by
            intro s m1 m2 p1 p2
            rcases z2_cases s with rfl | rfl
            · simp
            · simpa using hf m1 m2 p1 p2
          constructor
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [← hMp0, ← hPp0]; exact hall r
            · have h1 := hall r
              have h2 := hall p0
              rw [(hother r hr).1, (hother r hr).2, hscale, ← hMp0, ← hPp0, h2, smul_zero, add_zero] at h1
              exact h1
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [hMp0, hPp0]; exact hall r
            · rw [(hother r hr).1, (hother r hr).2, hscale, hall r, hall p0, smul_zero, add_zero]
        · intro PropRow hP0 hPadd hPM0 r
          have hPrev := hprop PropRow hP0 hPadd hPM0
          by_cases hr : r = p0
          · subst hr; rw [hMp0]; exact hPrev r
          · rw [(hother r hr).1]
            rcases z2_cases (st.M r c0) with h0 | h1
            · rw [h0, zero_smul, add_zero]; exact hPrev r
            · rw [h1, one_smul]; exact hPadd _ _ (hPrev r) (hPrev p0)
      · push Not at hex
        have hallf : ∀ r, cond r = false := fun r => by
          cases h : cond r
          · rfl
          · exact absurd h (hex r)
        rw [hnone hallf]
        refine ⟨hspan, ?_, ?_, hlin, hprop⟩
        · intro r hr
          rcases hpiv r hr with ⟨c, hct, h1, h2⟩
          exact ⟨c, by omega, h1, h2⟩
        · intro r hr c hc
          by_cases hct : c.val < t
          · exact hzero r hr c hct
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            have hcf := hallf r
            simp only [cond, hr, Bool.not_false, Bool.true_and] at hcf
            rcases z2_cases (st.M r c0) with h | h
            · exact h
            · simp [h, z2b_one] at hcf
  rcases hloop C le_rfl with ⟨hspan, hpiv, hzero, hlin, hprop⟩
  refine ⟨hspan, ?_, ?_, hlin, hprop⟩
  · intro r hr
    rcases hpiv r hr with ⟨c, _, h1, h2⟩
    exact ⟨c, h1, h2⟩
  · intro r hr c
    exact hzero r hr c c.isLt

theorem gaussElim_rank_eq {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    (Finset.univ.filter (fun r : Fin R => st.used r = true)).card =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M0)) := by
  classical
  intro st
  rcases gaussElim_invariants M0 Pay0 with ⟨hspan, hpiv, hzero, _, _⟩
  let U : Finset (Fin R) := Finset.univ.filter (fun r : Fin R => st.used r = true)
  let S : Submodule (ZMod 2) (Fin C → ZMod 2) := Submodule.span (ZMod 2) (Set.range M0)
  have hmemS : ∀ r : U, st.M r.val ∈ S := by
    intro r
    change st.M r.val ∈ Submodule.span (ZMod 2) (Set.range M0)
    rw [← hspan]
    exact Submodule.subset_span ⟨r.val, rfl⟩
  let v : U → S := fun r => ⟨st.M r.val, hmemS r⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have hval := congrArg Subtype.val ha
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, v] at hval
    rcases hpiv r.val (Finset.mem_filter.mp r.2).2 with ⟨c, h1, hoth⟩
    have hc := congrFun hval c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    rw [Finset.sum_eq_single r] at hc
    · change a r * (gaussElim M0 Pay0).M r.val c = 0 at hc
      rw [h1, mul_one] at hc
      exact hc
    · intro j _ hj
      have hne : j.val ≠ r.val := fun h => hj (Subtype.ext h)
      change a j * (gaussElim M0 Pay0).M j.val c = 0
      rw [hoth j.val hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span (ZMod 2) (Set.range st.M) := by rwa [hspan]
    have hmap : Submodule.span (ZMod 2) (Set.range st.M) ≤
        Submodule.map S.subtype (Submodule.span (ZMod 2) (Set.range v)) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      by_cases hu : st.used r = true
      · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        exact ⟨v ⟨r, hrU⟩, Submodule.subset_span ⟨⟨r, hrU⟩, rfl⟩, rfl⟩
      · have huf : st.used r = false := by cases h : st.used r <;> simp_all
        have hr0 : st.M r = 0 := funext (hzero r huf)
        rw [hr0]
        exact Submodule.zero_mem _
    rcases hmap hy' with ⟨w, hw, hwy⟩
    have : w = ⟨y, hy⟩ := Subtype.ext hwy
    rwa [← this]
  let b : Module.Basis U (ZMod 2) S := Module.Basis.mk hli htop
  have hcard : Fintype.card U = Module.finrank (ZMod 2) S := (Module.finrank_eq_card_basis b).symm
  rw [← Fintype.card_coe]
  exact hcard

def gaussSigs {N R C P : ℕ} (st : (Fin N → Bool) → GaussState R C P) : Set (Sig N) :=
  Set.range (fun r : Fin R => fun x => (st x).used r) ∪
  {f | ∃ r c, (fun x => z2b ((st x).M r c)) = f} ∪
  {f | ∃ r p, (fun x => z2b ((st x).Pay r p)) = f}

theorem gaussStepB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (col : ℕ) (st : (Fin N → Bool) → GaussState R C P) :
    Build (Base ∪ gaussSigs st) (gaussSigs (fun x => gaussStep col (st x)))
      (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10)) := by
  by_cases hcol : col < C
  · let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Sig N := fun r x => !((st x).used r) && z2b ((st x).M r c0)
    let isPiv : Fin R → Sig N := fun r x => firstTrue (fun j => cond j x) r
    let pivM : Fin C → Sig N := fun c x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).M r c))
    let pivP : Fin P → Sig N := fun p x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).Pay r p))
    have hcondB : Build (Base ∪ gaussSigs st) (Set.range cond) (R * 2) := by
      refine finSigB cond 2 (fun r => ?_)
      have h1 : Build (Base ∪ gaussSigs st) {fun x => !((st x).used r)} 1 :=
        notB (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))
      have h2 : Build ((Base ∪ gaussSigs st) ∪ {fun x => !((st x).used r)}) {cond r} 1 :=
        andB (Or.inr rfl) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))
      exact seq2B h1 h2
    have hftB : Build ((Base ∪ gaussSigs st) ∪ Set.range cond) (Set.range isPiv) (R * (R + 2)) :=
      firstTrueB cond (Or.inl (Or.inl hfalse)) (fun r => Or.inr ⟨r, rfl⟩)
    let A1 := (Base ∪ gaussSigs st) ∪ (Set.range cond ∪ Set.range isPiv)
    have h1 : Build (Base ∪ gaussSigs st) (Set.range cond ∪ Set.range isPiv) (R * 2 + R * (R + 2)) :=
      seqB hcondB hftB
    have hpivMB : Build A1 (Set.range pivM) (C * (2 * R)) := by
      refine finSigB pivM (2 * R) (fun c => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).M r c)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))
      have hor : Build (A1 ∪ Set.range term) {pivM c} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivM c := by
          funext x; simp [pivM, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have hpivPB : Build A1 (Set.range pivP) (P * (2 * R)) := by
      refine finSigB pivP (2 * R) (fun p => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).Pay r p)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))
      have hor : Build (A1 ∪ Set.range term) {pivP p} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivP p := by
          funext x; simp [pivP, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have h2 : Build A1 (Set.range pivM ∪ Set.range pivP) (C * (2 * R) + P * (2 * R)) :=
      unionB hpivMB hpivPB
    let A2 := A1 ∪ (Set.range pivM ∪ Set.range pivP)
    have h3 : Build A2 (gaussSigs (fun x => gaussStep col (st x))) (R * (1 + (C + P) * 10)) := by
      have husedB : Build A2 (Set.range (fun r : Fin R => fun x => (gaussStep col (st x)).used r)) (R * 1) :=
        finSigB _ 1 (fun r => by
          have heq : (fun x => (gaussStep col (st x)).used r) = fun x => (st x).used r || isPiv r x := by
            funext x; simp [gaussStep, hcol, isPiv, cond, c0]
          rw [heq]
          exact orB (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))))
            (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩))))
      have hMB : Build A2 {f | ∃ r c, (fun x => z2b ((gaussStep col (st x)).M r c)) = f} (R * (C * 10)) :=
        fin2SigB _ 10 (fun r c => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).M r c)) (pivM c x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).M r c)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))))
              (Or.inl (Or.inl (Or.inr (Or.inl ⟨c, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩))))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).M r c) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivM]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      have hPB : Build A2 {f | ∃ r p, (fun x => z2b ((gaussStep col (st x)).Pay r p)) = f} (R * (P * 10)) :=
        fin2SigB _ 10 (fun r p => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).Pay r p)) (pivP p x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).Pay r p)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))))
              (Or.inl (Or.inl (Or.inr (Or.inr ⟨p, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩)))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).Pay r p) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivP]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      exact relaxB (unionB (unionB husedB hMB) hPB) le_rfl Set.subset_union_right
        (by ring_nf; omega)
    have hall := transB (transB (extB h1) (extB h2)) h3
    exact relaxB hall le_rfl Set.subset_union_right (by ring_nf; omega)
  · have heq : (fun x => gaussStep col (st x)) = st := by
      funext x; simp [gaussStep, hcol]
    rw [heq]
    exact relaxB (idleB (A := Base ∪ gaussSigs st) (B := gaussSigs st) Set.subset_union_right)
      le_rfl Set.subset_union_right (Nat.zero_le _)

theorem gaussElimB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (M0 : (Fin N → Bool) → Fin R → Fin C → ZMod 2)
    (Pay0 : (Fin N → Bool) → Fin R → Fin P → ZMod 2)
    (hM0 : ∀ r c, (fun x => z2b (M0 x r c)) ∈ Base)
    (hPay0 : ∀ r p, (fun x => z2b (Pay0 x r p)) ∈ Base) :
    Build Base (gaussSigs (fun x => gaussElim (M0 x) (Pay0 x)))
      (C * (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))) := by
  let st0 : (Fin N → Bool) → GaussState R C P := fun x => ⟨fun _ => false, M0 x, Pay0 x⟩
  have hst0 : gaussSigs st0 ⊆ Base := by
    rintro f ((⟨r, rfl⟩ | ⟨r, c, rfl⟩) | ⟨r, p, rfl⟩)
    · exact hfalse
    · exact hM0 r c
    · exact hPay0 r p
  have hit := iterB (Sigs := gaussSigs) (step := gaussStep)
    (c := R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))
    (Base := Base) (fun col st => gaussStepB Base hfalse col st) C st0
  exact relaxB hit (Set.union_subset le_rfl hst0) Set.subset_union_right le_rfl


section Solver

private def linSAT {ι κ : Type} [Fintype κ] (M : ι → κ → ZMod 2) (rhs : ι → ZMod 2) :=
  ∃ x : κ → ZMod 2, ∀ i, dotProduct (M i) x = rhs i

private theorem linSAT_elim {R C : ℕ} (M : Fin R → Fin C → ZMod 2) (rhs : Fin R → ZMod 2) :
    let st := gaussElim M (fun i (_ : Fin 1) => rhs i)
    linSAT M rhs ↔ ∀ i, st.used i = false → st.Pay i 0 = 0 := by
  classical
  intro st
  obtain ⟨_,hp,hz,heq,_⟩ := gaussElim_invariants M (fun i (_ : Fin 1) => rhs i)
  have he (x : Fin C → ZMod 2) : (∀ i, dotProduct (st.M i) x = st.Pay i 0) ↔
      ∀ i, dotProduct (M i) x = rhs i := by
    simpa only [sub_eq_zero] using heq (ZMod 2) (fun u v => dotProduct u x - v 0)
      (fun a b c d => by rw [add_dotProduct, Pi.add_apply]; abel)
  constructor
  · rintro ⟨x,hx⟩ i hi
    have h := (he x).mpr hx i
    rw [show st.M i = 0 from funext (hz i hi), zero_dotProduct] at h
    exact h.symm
  · intro h
    let U := Finset.univ.filter (fun i => st.used i = true)
    have hpiv (r : U) := hp r.val (Finset.mem_filter.mp r.property).2
    choose piv h1 h0 using hpiv
    let x := ∑ r : U, (st.Pay r.val 0) • Pi.single (piv r) (1 : ZMod 2)
    refine ⟨x, (he x).mp fun i => ?_⟩
    cases hi : st.used i with
    | false => rw [show st.M i = 0 from funext (hz i hi), zero_dotProduct,h _ hi]
    | true =>
      have hu : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      let ii : U := ⟨i,hu⟩
      simp only [x,dotProduct_sum,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul]
      rw [Fintype.sum_eq_single ii]
      · rw [show st.M i (piv ii) = 1 from h1 ii,mul_one]
      · intro j hj
        rw [h0 j i (fun he => hj (Subtype.ext he.symm)),mul_zero]

private def rawCost (a b : ℕ) := b * (a*(a+4)+(b+1)*(2*a)+a*(1+(b+1)*10)) + a*2 + a

private theorem finiteSATB {N R C : ℕ} (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (M : (Fin N → Bool) → Fin R → Fin C → ZMod 2) (rhs : (Fin N → Bool) → Fin R → ZMod 2)
    (hM : ∀ r c, (fun x => z2b (M x r c)) ∈ A) (hr : ∀ r, (fun x => z2b (rhs x r)) ∈ A) :
    Build A {fun x => @decide (linSAT (M x) (rhs x)) (Classical.propDecidable _)} (rawCost R C) := by
  classical
  let st := fun x => gaussElim (M x) (fun i (_ : Fin 1) => rhs x i)
  have G := gaussElimB A (hc false) M (fun x i (_ : Fin 1) => rhs x i) hM (fun i _ => hr i)
  let A1 := A ∪ gaussSigs st
  let f := fun (i : Fin R) x => (st x).used i || !z2b ((st x).Pay i 0)
  have F1 : Build A1 (Set.range f) (R*2) := by
    refine finSigB f 2 (fun i => ?_)
    have ha : (fun x => z2b ((st x).Pay i 0)) ∈ A1 := Or.inr (Or.inr ⟨i,0,rfl⟩)
    have hb : (fun x => (st x).used i) ∈ A1 := Or.inr (Or.inl (Or.inl ⟨i,rfl⟩))
    exact seq2B (notB ha) (orB (Or.inl hb) (Or.inr rfl))
  have F2 := andListB (A := A1 ∪ Set.range f) ((List.finRange R).map f)
    (by intro g hg; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg; exact Or.inr ⟨i,rfl⟩) (Or.inl (Or.inl (hc true)))
  have e : (fun x => ((List.finRange R).map f).all (fun g => g x)) =
      fun x => @decide (linSAT (M x) (rhs x)) (Classical.propDecidable _) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_map,Function.comp_def,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,linSAT_elim]
    apply forall_congr' (fun i => ?_)
    cases h : (st x).used i <;> simp [f,h,z2b,st] at *
  rw [e] at F2
  simpa [rawCost,Nat.add_assoc] using seq2B G (seq2B F1 F2)

private theorem systemB {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (M : (Fin N → Bool) → ι → κ → ZMod 2) (rhs : (Fin N → Bool) → ι → ZMod 2)
    (hM : ∀ r c, (fun x => z2b (M x r c)) ∈ A) (hr : ∀ r, (fun x => z2b (rhs x r)) ∈ A) :
    Build A {fun x => @decide (linSAT (M x) (rhs x)) (Classical.propDecidable _)} (rawCost (Fintype.card ι) (Fintype.card κ)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let d := (Fintype.equivFin κ).symm
  have h := finiteSATB A hc (fun x r c => M x (e r) (d c)) (fun x r => rhs x (e r))
    (fun r c => hM (e r) (d c)) (fun r => hr (e r))
  have eqv (x) : linSAT (M x) (rhs x) ↔ linSAT (fun r c => M x (e r) (d c)) (fun r => rhs x (e r)) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a ∘ d,fun r => ((d.sum_comp (fun j => M x (e r) j * a j))).trans (ha (e r))⟩
    · rintro ⟨b,hb⟩
      refine ⟨b ∘ d.symm,fun r => ?_⟩
      obtain ⟨i,rfl⟩ := e.surjective r
      simpa [dotProduct,Function.comp_def] using (d.symm.sum_comp (fun j => M x (e i) (d j) * b j)).trans (hb i)
  simpa only [← eqv] using h

end Solver



section Oracle

private abbrev EqRow (k m : ℕ) := Fin k ⊕ Fin k ⊕ Fin m ⊕ Unit
private abbrev EqVar (m : ℕ) := Fin m ⊕ Fin m
private def coefRow {k m : ℕ} (g : Fin m → W k) (P Q : Finset (Fin k)) (S : Finset (Fin m)) (force : Option (Fin m)) : EqRow k m → EqVar m → F :=
  Sum.elim (fun x => Sum.elim (fun i => if x ∈ P then g i x else 0) (fun _ => 0))
    (Sum.elim (fun x => Sum.elim (fun i => if x ∈ Q then g i x else 0) (fun i => if x ∈ Q then g i x else 0))
      (Sum.elim (fun j => Sum.elim (fun _ => 0) (fun i => if i = j ∧ j ∉ S then 1 else 0))
        (fun _ => Sum.elim (fun _ => 0) (fun i => if force = some i then 1 else 0))))
private def rhsRow {k m : ℕ} (u : W k) (P : Finset (Fin k)) (force : Option (Fin m)) : EqRow k m → F :=
  Sum.elim (fun x => if x ∈ P then u x else 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => if force.isSome then 1 else 0)))
private lemma col_dot {k m} (g : Fin m → W k) (c : W m) (p : Fin k) :
    (∑ j, g j p * c j) = linGen g c p := by simp [linGen,Finset.sum_apply,mul_comm]
private theorem oracle_spec {k m : ℕ} (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) (S : Finset (Fin m)) (force : Option (Fin m)) :
    linSAT (coefRow g P Q S force) (rhsRow u P force) ↔ allowed g P Q u S force := by
  classical
  have rows (z a : W m) : (∀ i, dotProduct (coefRow g P Q S force i) (Sum.elim z a) = rhsRow u P force i) ↔
      (Agree P (linGen g z) u ∧ Agree Q (linGen g z) (linGen g a)) ∧ Restr S a ∧ (∀ j, force = some j → a j = 1) := by
    have H (s t : F) : s + t = 0 ↔ s = t := by revert s t; decide +kernel
    simp only [Sum.forall,coefRow,rhsRow, Sum.elim_inl,Sum.elim_inr, dotProduct,Fintype.sum_sum_type,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
    have he (j : Fin m) : (∑ i, (if i = j ∧ j ∉ S then (1:F) else 0) * a i) = if j ∈ S then 0 else a j := by by_cases hj : j ∈ S <;> simp [hj,ite_mul]
    have ht (B : Finset (Fin k)) (x : Fin k) (v : W m) : (∑ i, (if x ∈ B then g i x else 0) * v i) = if x ∈ B then linGen g v x else 0 := by split_ifs with h <;> simp [h,col_dot]
    simp only [he,ht]
    cases force with
    | none => simp [Agree,Restr,H,ite_add_ite,ite_eq_iff] <;> grind
    | some j => simp [Agree,Restr,H,ite_add_ite,ite_mul,ite_eq_iff] <;> grind
  constructor
  · rintro ⟨x,hx⟩
    let z := x ∘ Sum.inl; let a := x ∘ Sum.inr
    have ex : Sum.elim z a = x := funext (fun j => by cases j <;> rfl)
    obtain ⟨⟨hp,hq⟩,hs,hf⟩ := (rows z a).mp (by rwa [ex])
    exact ⟨a,hs,hf,⟨⟨_,z,rfl⟩,hp,hq⟩⟩
  · rintro ⟨a,hs,hf,⟨z,hp,hq⟩⟩
    obtain ⟨c,hc⟩ := z.property
    exact ⟨Sum.elim c a,(rows c a).mpr ⟨by simpa [hc] using And.intro hp hq,hs,hf⟩⟩

end Oracle


def shiftOneHot {L : ℕ} (p : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  fun k => if h0 : k.val = 0 then false else p ⟨k.val - 1, by omega⟩

theorem shiftOneHot_spec {L e : ℕ} (_he : e < L) :
    shiftOneHot (fun k : Fin (L + 1) => decide (k.val = e)) =
      fun k : Fin (L + 1) => decide (k.val = e + 1) := by
  funext k
  unfold shiftOneHot
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hk : k.val = e + 1
    · simp [hk]
    · simp only [hk, decide_false, decide_eq_false_iff_not]; omega
def countOneHot {m : ℕ} (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  (List.range m).foldl
    (fun p r => if hr : r < m then (if u ⟨r, hr⟩ then shiftOneHot p else p) else p)
    (fun k => decide (k.val = 0))

theorem countOneHot_spec {m : ℕ} (u : Fin m → Bool) :
    countOneHot u = fun k : Fin (m + 1) =>
      decide (k.val = (Finset.univ.filter (fun j : Fin m => u j = true)).card) := by
  have hloop : ∀ r ≤ m,
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (fun k : Fin (m + 1) => decide (k.val = 0)) =
      fun k : Fin (m + 1) =>
        decide (k.val = (Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)).card) := by
    intro r
    induction r with
    | zero =>
      intro _; funext k; simp
    | succ r ih =>
      intro hr
      have hrm : r < m := by omega
      let j0 : Fin m := ⟨r, hrm⟩
      set Sr := Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)
      set Sr1 := Finset.univ.filter (fun j : Fin m => j.val < r + 1 ∧ u j = true)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [hrm, ↓reduceDIte]
      by_cases hu : u j0 = true
      · have hSr1_eq : Sr1 = insert j0 Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hju⟩
            by_cases hje : j.val = r
            · left; exact Fin.ext hje
            · right; exact ⟨by omega, hju⟩
          · rintro (rfl | ⟨hlt, hju⟩)
            · exact ⟨by simp [j0], hu⟩
            · exact ⟨by omega, hju⟩
        have hj0_not : j0 ∉ Sr := by simp [Sr, j0]
        have hlt_m : Sr.card < m := by
          have hsub : Sr1.card ≤ m := by
            calc Sr1.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := Fintype.card_fin m
          rw [hSr1_eq, Finset.card_insert_of_notMem hj0_not] at hsub
          omega
        simp only [j0, hu, ↓reduceIte]
        rw [shiftOneHot_spec hlt_m, hSr1_eq, Finset.card_insert_of_notMem hj0_not]
      · have huf : u j0 = false := by cases h' : u j0 <;> simp_all
        have hSr1_eq : Sr1 = Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hju⟩
            refine ⟨?_, hju⟩
            by_contra hge
            have hje : j = j0 := Fin.ext (by dsimp [j0]; omega)
            rw [hje, huf] at hju; exact Bool.noConfusion hju
          · rintro ⟨hlt, hju⟩; exact ⟨by omega, hju⟩
        simp only [j0, huf, Bool.false_eq_true, ↓reduceIte, hSr1_eq]
  rw [countOneHot, hloop m le_rfl]
  funext k
  congr 1
  congr 1
  congr 1
  ext j
  simp

theorem countOneHotB {N m : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base) (htrue : (fun _ => true) ∈ Base)
    (u : (Fin N → Bool) → Fin m → Bool)
    (hu : ∀ j : Fin m, (fun x => u x j) ∈ Base) :
    Build Base (Set.range (fun k : Fin (m + 1) => fun x => countOneHot (u x) k))
      (m * ((m + 1) * 4)) := by
  let Sigs : ((Fin N → Bool) → (Fin (m + 1) → Bool)) → Set (Sig N) :=
    fun p => Set.range (fun k : Fin (m + 1) => fun x => p x k)
  let st0 : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun _ k => decide (k.val = 0)
  have hst0 : Sigs st0 ⊆ Base := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k = 0
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => true) := by
        funext _; simp [st0, hk]
      rw [heq]; exact htrue
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => false) := by
        funext _; simp [st0, hk]
      rw [heq]; exact hfalse
  have hloop : ∀ r, Build Base (Sigs (fun x =>
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (st0 x))) (r * ((m + 1) * 4)) := by
    intro r
    induction r with
    | zero => simpa using idleB (A := Base) (B := Sigs st0) hst0
    | succ r ih =>
      let pr : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun x =>
        (List.range r).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
          (st0 x)
      have hstep : Build (Base ∪ Sigs pr)
          (Sigs (fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x))
          ((m + 1) * 4) := by
        by_cases hr : r < m
        · refine finSigB _ 4 (fun k => ?_)
          have hsh : (fun x => shiftOneHot (pr x) k) ∈ Base ∪ Sigs pr := by
            unfold shiftOneHot
            by_cases h0 : k.val = 0
            · simp only [h0, ↓reduceDIte]; exact Or.inl hfalse
            · simp only [h0, ↓reduceDIte]; exact Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩
          have heq : (fun x => (if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) k) =
              fun x => if u x ⟨r, hr⟩ then shiftOneHot (pr x) k else pr x k := by
            funext x; simp only [hr, ↓reduceDIte]; cases u x ⟨r, hr⟩ <;> rfl
          rw [heq]
          exact iteB (Or.inl (hu ⟨r, hr⟩)) hsh (Or.inr ⟨k, rfl⟩)
        · have heq : (fun x => if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) = pr := by
            funext x; simp [hr]
          rw [heq]
          exact relaxB (idleB (A := Base ∪ Sigs pr) (B := Sigs pr) Set.subset_union_right)
            le_rfl Set.subset_union_right (Nat.zero_le _)
      have heq : (fun x => (List.range (r + 1)).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p) (st0 x)) =
          fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x := by
        funext x; simp [List.range_succ, List.foldl_append, pr]
      rw [heq]
      exact relaxB (seq2B ih hstep) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])
  exact hloop m
theorem bankAnyB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => false) ∈ A) :
    Build A {fun x => (List.finRange n).any (fun i => f i x)} n := by
  simpa [List.any_map,Function.comp_def] using orListB ((List.finRange n).map f) (by simpa using hf) hz
theorem bankAllB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => true) ∈ A) :
    Build A {fun x => (List.finRange n).all (fun i => f i x)} n := by
  simpa [List.all_map,Function.comp_def] using andListB ((List.finRange n).map f) (by simpa using hf) hz

private def bitsVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => bitsVal f m + if f m then 2 ^ m else 0

private theorem bitsVal_lt (f : Nat → Bool) : ∀ m, bitsVal f m < 2 ^ m
  | 0 => by simp [bitsVal]
  | m + 1 => by
    have ih := bitsVal_lt f m
    simp only [bitsVal, Nat.pow_succ]
    cases f m <;> simp <;> omega

private theorem bitsVal_testBit (f : Nat → Bool) : ∀ m i, i < m → (bitsVal f m).testBit i = f i
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    simp only [bitsVal]
    have hlt := bitsVal_lt f m
    by_cases him : i = m
    · subst him
      cases hfm : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
    · have him' : i < m := by omega
      cases hfm : f m
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitsVal_testBit f m i him'
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt him']
        exact bitsVal_testBit f m i him'


section Address
variable {k m t : ℕ}
private def before (S : Finset (Fin m)) (j : Fin m) : ℕ := (S.filter (· < j)).card
private lemma before_lt {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) : before S j < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  exact ⟨Finset.filter_subset _ _,fun h => by have hh := h.symm ▸ hj; exact lt_irrefl j (Finset.mem_filter.mp (show j ∈ S.filter (· < j) from hh)).2⟩
private lemma before_strict {S : Finset (Fin m)} {i j : Fin m} (hi : i ∈ S) (h : i < j) : before S i < before S j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,lt_trans (Finset.mem_filter.mp ha).2 h⟩,fun e => ?_⟩
  have he : i ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨hi,h⟩
  rw [← e] at he
  exact lt_irrefl _ (Finset.mem_filter.mp he).2
private lemma before_inj {S : Finset (Fin m)} {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (h : before S i = before S j) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim ((before_strict hi he).ne h)
  · exact he
  · exact False.elim ((before_strict hj he).ne h.symm)
private def decode {d : ℕ} (S : Finset (Fin m)) (l : Fin (2^d)) (j : Fin m) : F :=
  if j ∈ S then b2z (l.val.testBit (before S j)) else 0
private noncomputable def flags (g : Fin m → W k) (P Q : Finset (Fin k)) := keep (cols g P Q)
private noncomputable def destBit (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) (h : ℕ) : Bool := by
  classical
  exact decide (∃ j ∈ flags g P Q, before (flags g P Q) j = h ∧ allowed g P Q u (flags g P Q) (some j))
private noncomputable def dest (d : ℕ) (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) : Fin (2^d) :=
  ⟨bitsVal (destBit g P Q u) d,bitsVal_lt _ _⟩
private abbrev valid (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) := allowed g P Q u (flags g P Q) none
private lemma valid_iff (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k) : valid g P Q u ↔ ∃ z : codeSub g, Agree P z.val u := by
  constructor
  · rintro ⟨a,_,_,z,hp,_⟩; exact ⟨z,hp⟩
  · intro h; obtain ⟨a,⟨hs,hf⟩,_⟩ := normal_exists g P Q h; exact ⟨a,hs,by simp,hf⟩
private theorem dest_spec (d : ℕ) (g : Fin m → W k) (P Q : Finset (Fin k)) (u : W k)
    (hd : (flags g P Q).card ≤ d) (hv : valid g P Q u) : Fits g P Q u (decode (flags g P Q) (dest d g P Q u)) := by
  classical
  let S := flags g P Q
  obtain ⟨a,⟨hs,hf⟩,hu⟩ := normal_exists g P Q ((valid_iff _ _ _ _).mp hv)
  suffices decode S (dest d g P Q u) = a by rw [show flags g P Q = S from rfl,this]; exact hf
  funext j
  by_cases hj : j ∈ S
  · rw [decode, ite_eq_left hj]
    rw [show (dest d g P Q u).val.testBit (before S j) = destBit g P Q u (before S j) from bitsVal_testBit _ _ _ (lt_of_lt_of_le (before_lt hj) hd)]
    rw [← b2z_z2b (a j)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [destBit,decide_eq_true_eq,z2b]
    constructor
    · rintro ⟨i,hi,he,b,hb,hforce,hfit⟩
      have e : b = a := hu b ⟨hb,hfit⟩
      have hij : i = j := before_inj hi hj he
      simpa [e,hij,hforce i rfl] using (show b i ≠ 0 by rw [hforce i rfl]; exact one_ne_zero)
    · intro h; refine ⟨j,hj,rfl,a,hs,?_,hf⟩
      rintro l hl; obtain rfl := Option.some.inj hl
      exact (z2_cases (a j)).resolve_left h
  · rw [decode,ite_eq_right hj,hs j hj]
private theorem flags_le (g : Fin m → W k) (P Q : Finset (Fin k)) (q : ℕ) (hPQ : ∀ a, a ∈ P ∨ a ∈ Q)
    (hr : (Matrix.of fun (i : Fin m) (x : P) => g i x.val).rank + (Matrix.of fun (i : Fin m) (x : Q) => g i x.val).rank ≤
      (Matrix.of fun (i : Fin m) (x : (Finset.univ : Finset (Fin k))) => g i x.val).rank + q) :
    (flags g P Q).card ≤ min q k := by
  have hh : (flags g P Q).card ≤ Module.finrank F (Lab g P Q) := by simpa [flags] using (greedySpec (cols g P Q)).1.fintype_card_le_finrank
  have hd := finrank_quot_cut g P Q hPQ
  have h1 := (kerOn g P ⊔ kerOn g Q).finrank_quotient_le
  have h2 : Module.finrank F (codeSub g) ≤ k := by simpa using (codeSub g).finrank_le
  exact le_min (hh.trans (by change Module.finrank F (↥(codeSub g) ⧸ _) ≤ q; rw [hd]; omega)) (hh.trans (h1.trans h2))
end Address



section Compile
variable {N : ℕ}
private abbrev X (N : ℕ) := Fin N → Bool
private abbrev Single (A : Set (Sig N)) (f : Sig N) (cost : ℕ) := Build A {f} cost
private theorem given {A : Set (Sig N)} {f : Sig N} (h : f ∈ A) : Single A f 0 := idleB (Set.singleton_subset_iff.mpr h)
private theorem widen {A : Set (Sig N)} {B : Set (Sig N)} {a b : ℕ} (h : Build A B a) (he : a ≤ b) : Build A B b := relaxB h le_rfl Set.subset_union_right he
private theorem bothB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => f x && g x) (a+b+1) := seq2B (unionB h h') (andB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
private theorem diffB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => xor (f x) (g x)) (a+b+4) := seq2B (unionB h h') (xorB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
private theorem negB {A : Set (Sig N)} {f : Sig N} {a : ℕ} (h : Single A f a) : Single A (fun x => !(f x)) (a+1) := seq2B h (notB (Or.inr rfl))
private theorem plusB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x + g x)) (a+b+4) := by simpa only [z2b_add] using diffB h h'
private theorem timesB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x * g x)) (a+b+1) := by simpa only [z2b_mul] using bothB h h'
private theorem eqFB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => decide (f x = g x)) (a+b+5) := by
  have he : ∀ a b : F, decide (a = b) = !xor (z2b a) (z2b b) := by decide +kernel
  simpa only [he,Nat.add_assoc] using negB (diffB h h')
private theorem orFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => (List.finRange m).any (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAnyB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h0))
private theorem allFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h1 : (fun _ => true) ∈ A) :
    Single A (fun x => (List.finRange m).all (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAllB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h1))
private def wordS {k} (v : X N → W k) : Set (Sig N) := Set.range fun j => fun x => z2b (v x j)
private abbrev WordIn {k} (A : Set (Sig N)) (v : X N → W k) := ∀ j, (fun x => z2b (v x j)) ∈ A
private theorem leading {A : Set (Sig N)} {k} {v : X N → W k} : WordIn (A ∪ wordS v) v := fun j => Or.inr ⟨j,rfl⟩
private theorem runBuild {k r} (hk : 0 < k) (b : Bool) (name w : X N → W k) (ct : X N → Fin r → W k) (A : Set (Sig N))
    (hc : ∀ b : Bool, (fun _ => b) ∈ A) (hn : WordIn A name) (hw : WordIn A w) (hct : ∀ i, WordIn A (fun x => ct x i)) (l : List (Fin r)) :
    Build A (wordS fun x => run hk b (name x) (ct x) (w x) l) (k*4 + l.length*(k*60)) := by
  induction l using List.reverseRecOn with
  | nil => simpa [run,wordS] using finSigB _ 4 (fun j => plusB (given (hw (shift hk j (start b)))) (given (hn j)))
  | append_singleton l i ih =>
    let z := fun x => run hk b (name x) (ct x) (w x) l
    let B := A ∪ wordS z
    let mix := fun (j : Fin k) (x : X N) => z x j + z x (ix hk (j.val+delay b)) + z x (shift hk j (delay b))
    have mixB (j : Fin k) : Single B (fun x => z2b (mix j x)) 8 :=
      plusB (plusB (given (leading j)) (given (leading (ix hk (j.val+delay b))))) (given (leading (shift hk j (delay b))))
    have one : Single B (fun _ => z2b (1:F)) 0 := given (Or.inl (hc _))
    have hstep : Build B (wordS fun x => run hk b (name x) (ct x) (w x) (l++[i])) (k*60) := by
      refine finSigB _ 60 (fun j => ?_)
      have bus := plusB (plusB (plusB (mixB j) (timesB (plusB one (mixB (ix hk (j.val+1)))) (mixB (ix hk (j.val+2)))))
        (given (Or.inl (hw (shift hk j (feed b i.val)))) : Single B _ 0)) (given (Or.inl (hct i j)) : Single B _ 0)
      simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,mix,z] using widen bus (show _ ≤ 60 by decide +kernel)
    exact widen (seq2B ih hstep) (by simp [Nat.add_mul,Nat.add_assoc])

end Compile



section BatchRead
open PEqualNP.CircuitLowerBounds
variable {N : ℕ}
private def evalSigGate (w : List (Sig N)) (g : Gate) : Sig N := fun x => g.op.eval (g.inputs.map fun i => (w.getD i (fun _ => false)) x)
private def symWires (w : List (Sig N)) (gs : List Gate) := gs.foldl (fun w g => w ++ [evalSigGate w g]) w
private theorem sym_eval (gs : List Gate) (w : List (Sig N)) (x : Fin N → Bool) :
    (symWires w gs).map (fun f => f x) = (Circuit.mk gs 0).wires (w.map fun f => f x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (symWires (w++[evalSigGate w g]) gs).map _ = _
    rw [ih]
    unfold Circuit.wires
    simp only [List.foldl_cons,List.map_append,List.map_cons,List.map_nil]
    congr 2
    unfold evalSigGate
    congr 1
    apply congrArg g.op.eval
    refine List.map_congr_left fun i _ => ?_
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? <;> rfl
private theorem sym_build (A : Set (Sig N)) (w : List (Sig N)) (gs : List Gate)
    (hf : FanInTwo ⟨gs,0⟩) (h0 : (fun _ => false) ∈ A) (hw : ∀ f ∈ w, f ∈ A) :
    Build A {f | f ∈ symWires w gs} gs.length := by
  induction gs generalizing A w with
  | nil => exact idleB hw
  | cons g gs ih =>
    obtain ⟨hop,hl⟩ := hf g List.mem_cons_self
    have H : Build A {evalSigGate w g} 1 := by
      refine gateB g.op (g.inputs.map (fun i => w.getD i (fun _ => false))) _ hop (by simpa using hl) ?_ (fun _ => by simp only [evalSigGate,List.map_map,Function.comp_def])
      intro f h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      by_cases hi : i < w.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hw _ (List.getElem_mem _)
      · rwa [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    have T := ih (A ∪ {evalSigGate w g}) (w++[evalSigGate w g]) (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (Or.inl h0)
      (by intro f hh; rcases List.mem_append.mp hh with h|h; exact Or.inl (hw _ h); exact Or.inr (List.mem_singleton.mp h))
    simpa [symWires,Nat.add_comm] using seq2B H T

private def batchCost (d w : ℕ) := 128*(2^d+2^d)*(d+w+Nat.log2 (2^d+1)+3)^3
private theorem batchB (A : Set (Sig N)) (d w : ℕ) (tab : X N → Fin (2^d) → ℕ) (addr : X N → Fin (2^d) → Fin (2^d))
    (ht : ∀ s (j : Fin w), (fun x => (tab x s).testBit j.val) ∈ A)
    (ha : ∀ s (j : Fin d), (fun x => (addr x s).val.testBit j.val) ∈ A) (h0 : (fun _ => false) ∈ A) :
    Build A {f | ∃ (s : Fin (2^d)) (j : Fin w), (fun x => (tab x (addr x s)).testBit j.val) = f} (batchCost d w) := by
  classical
  obtain ⟨C,out,hf,_,_,hs,hv⟩ := Batch.Lookup049.solve_049 d w (2^d)
  let input : List (Sig N) := (List.ofFn (fun s : Fin (2^d) => List.ofFn (fun j : Fin w => fun x => (tab x s).testBit j.val))).flatten ++
    (List.ofFn (fun s : Fin (2^d) => List.ofFn (fun j : Fin d => fun x => (addr x s).val.testBit j.val))).flatten
  have hw : ∀ f ∈ input, f ∈ A := by
    intro f h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨l,hl,hf⟩ := List.mem_flatten.mp h
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact ht s j
    · obtain ⟨l,hl,hf⟩ := List.mem_flatten.mp h
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact ha s j
  have H := sym_build A input C.gates hf h0 hw
  refine relaxB H le_rfl ?_ hs
  rintro f ⟨s,j,rfl⟩
  let ws := symWires input C.gates
  have ew : (fun x => (tab x (addr x s)).testBit j.val) = ws.getD (out s j).val (fun _ => false) := by
    funext x
    have he := hv (fun s (j : Fin w) => (tab x s).testBit j.val) (addr x) s j
    rw [← List.getD_map (f := fun f : Sig N => f x) (d := fun _ => false),show ws = symWires input C.gates from rfl, sym_eval]
    simpa [Circuit.wires,input,List.map_flatten,List.map_ofFn,Function.comp_def] using he.symm
  rw [ew]
  by_cases h : (out s j).val < ws.length
  · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  · left; rwa [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
end BatchRead



noncomputable section OracleBuild
variable {N k m : ℕ}
private abbrev ZB (p : Prop) := @decide p (Classical.propDecidable _)
private def scost (k m : ℕ) := rawCost (k+(k+(m+1))) (m+m)
private theorem allowB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k) (hg : ∀ j, WordIn A (fun x => g x j))
    (P Q : Finset (Fin k)) (u : X N → W k) (hw : WordIn A u) (S : X N → Finset (Fin m)) (force : Option (Fin m))
    (hm : ∀ j, (fun x => ZB (j ∉ S x)) ∈ A) : Single A (fun x => ZB (allowed (g x) P Q (u x) (S x) force)) (scost k m) := by
  classical
  have H := systemB A hc (fun x => coefRow (g x) P Q (S x) force) (fun x => rhsRow (u x) P force)
  simp only [oracle_spec,EqRow,EqVar,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at H
  apply H <;> clear H
  · intro r j
    rcases r with r|r|r|r <;> rcases j with j|j
    · by_cases h : r ∈ P <;> simp only [coefRow,Sum.elim_inl,h,↓reduceIte] <;> first | exact hg _ _ | exact hc _
    · exact hc _
    · by_cases h : r ∈ Q <;> simp only [coefRow,Sum.elim_inl,Sum.elim_inr,h,↓reduceIte] <;> first | exact hg _ _ | exact hc _
    · by_cases h : r ∈ Q <;> simp only [coefRow,Sum.elim_inl,Sum.elim_inr,h,↓reduceIte] <;> first | exact hg _ _ | exact hc _
    · exact hc _
    · by_cases h : j = r
      · subst j; simpa [coefRow,z2b,ZB] using hm r
      · simpa [coefRow,h] using hc (z2b 0)
    · exact hc _
    · by_cases h : force = some j <;> simp only [coefRow, Sum.elim_inr, h, ↓reduceIte] <;> exact hc _
  · intro row
    rcases row with r|r|r|r
    · by_cases h : r ∈ P <;> simp only [rhsRow,Sum.elim_inl,h,↓reduceIte] <;> first | exact hw _ | exact hc _
    · exact hc _
    · exact hc _
    · cases force <;> exact hc _
private def flagSet (g : X N → Fin m → W k) (P Q : Finset (Fin k)) : Set (Sig N) := Set.range fun j => fun x => ZB (j ∈ flags (g x) P Q)
private def flagCost (k m : ℕ) := m*(scost k m+1)
private theorem flagsB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (P Q : Finset (Fin k)) : Build A (flagSet g P Q) (flagCost k m) := by
  classical
  apply finSigB
  intro j
  have h := allowB A hc g hg P Q (fun x => g x j) (hg j) (fun _ => Finset.Iio j) none (fun _ => hc _)
  simpa only [flags,free_spec,ZB,decide_not] using negB h

private abbrev hist (S : X N → Finset (Fin m)) : Set (Sig N) := {f | ∃ (j : Fin m) (l : Fin (m+1)), (fun x => ZB (l.val = before (S x) j)) = f}
private def histCost (m : ℕ) := m*(m*((m+1)*4))
private theorem histB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (S : X N → Finset (Fin m))
    (hi : ∀ j, (fun x => ZB (j ∈ S x)) ∈ A) : Build A (hist S) (histCost m) := by
  classical
  have H (j : Fin m) := countOneHotB A (hc false) (hc true) (fun x (l : Fin m) => if l < j then ZB (l ∈ S x) else false)
    (fun l => by by_cases h : l < j <;> simp only [h,↓reduceIte] <;> first | exact hi _ | exact hc _)
  have he (x : X N) (j : Fin m) : (Finset.univ.filter fun l : Fin m => (if l < j then ZB (l ∈ S x) else false) = true) = (S x).filter (· < j) := by
    ext l; by_cases h : l < j <;> simp [h,ZB]
  have T := finB _ _ H
  refine relaxB T le_rfl ?_ le_rfl
  rintro f ⟨j,l,rfl⟩
  right; apply Set.mem_iUnion.mpr; refine ⟨j,l,?_⟩
  funext x
  change countOneHot (fun a : Fin m => if a < j then ZB (a ∈ S x) else false) l = _
  rw [countOneHot_spec]
  dsimp only
  rw [he]
  by_cases h : l.val = before (S x) j <;> simp_all only [before, ZB, decide_true, decide_false]

private def coefCost (m : ℕ) := m*( (m+1)+(1:ℕ))
private theorem decodeB (A : Set (Sig N)) (S : X N → Finset (Fin m)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (hi : ∀ j, (fun x => ZB (j ∈ S x)) ∈ A)
    (hh : hist S ⊆ A) {d : ℕ} (u : Fin (2^d)) : Build A (wordS fun x => decode (S x) u) (coefCost m) := by
  classical
  refine finSigB _ _ (fun j => ?_)
  let f (l : Fin (m+1)) (x : X N) := if u.val.testBit l.val then ZB (l.val = before (S x) j) else false
  have hf (l : Fin (m+1)) : f l ∈ A := by by_cases h : u.val.testBit l.val <;> simp only [f,h,↓reduceIte] <;> first | exact hh ⟨j,l,rfl⟩ | exact hc _
  have H := bothB (given (hi j)) (bankAnyB f hf (hc false))
  have eq (x : X N) : (List.finRange (m+1)).any (fun l => f l x) = u.val.testBit (before (S x) j) := by
    apply Bool.eq_iff_iff.mpr
    have hb : before (S x) j < m+1 := Nat.lt_succ_of_le (by simpa [before] using ((S x).filter (· < j)).card_le_univ)
    simp only [List.any_eq_true,List.mem_finRange,true_and,f,ZB]
    constructor
    · rintro ⟨l,hl⟩
      split_ifs at hl with h
      · have he : l.val = before (S x) j := by simpa only [decide_eq_true_eq] using hl
        rwa [← he]
    · intro h; exact ⟨⟨_,hb⟩,by simp [h]⟩
  have hh' : (fun x => ZB (j ∈ S x) && (List.finRange (m+1)).any (fun l => f l x)) = fun x => z2b (decode (S x) u j) := by
    funext x; rw [eq]; by_cases hj : j ∈ S x <;> simp [ZB,decode,hj,z2b_b2z,z2b_zero]
  simpa only [hh',zero_add] using H
private def genCost (k m : ℕ) := k*(m+m*4)
private theorem produceB (A : Set (Sig N)) (hc : (fun _ => false) ∈ A) (g : X N → Fin m → W k) (a : X N → W m)
    (hg : ∀ j, WordIn A (fun x => g x j)) (ha : WordIn A a) : Build A (wordS fun x => linGen (g x) (a x)) (genCost k m) := by
  refine finSigB _ _ (fun p => ?_)
  let z := fun (i : Fin m) (x : X N) => z2b (a x i * g x i p)
  have hh := finSigB z 1 (fun i => timesB (given (ha i)) (given (hg i p)))
  have ht := xorListB (A := A ∪ Set.range z) ((List.finRange m).map z) (by intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨i,rfl⟩) (Or.inl hc)
  have he : (fun x => z2b (linGen (g x) (a x) p)) = fun x => xorList (((List.finRange m).map z).map (fun f => f x)) := by
    funext x; simp only [linGen,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z2b_fin_sum,List.map_map,Function.comp_def,z]
  rw [he]; simpa [Nat.mul_comm] using seq2B hh ht
end OracleBuild



noncomputable section AddressBuild
variable {N k m d : ℕ}
private def negSet (S : X N → Finset (Fin m)) : Set (Sig N) := Set.range fun j => fun x => ZB (j ∉ S x)
private structure Metadata (A : Set (Sig N)) (S : X N → Finset (Fin m)) : Prop where
  yes : ∀ j, (fun x => ZB (j ∈ S x)) ∈ A
  no : ∀ j, (fun x => ZB (j ∉ S x)) ∈ A
  ranks : hist S ⊆ A
private def metaCost (k m : ℕ) := flagCost k m + (m+histCost m)
private theorem metaB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (P Q : Finset (Fin k)) :
    ∃ B, Build A B (metaCost k m) ∧ A ⊆ B ∧ Metadata B (fun x => flags (g x) P Q) := by
  classical
  let S := fun x => flags (g x) P Q
  let B := A ∪ flagSet g P Q
  have hy (j : Fin m) : (fun x => ZB (j ∈ S x)) ∈ B := Or.inr ⟨j,rfl⟩
  have neg : Build B (negSet S) m := by
    have he (j : Fin m) : (fun x => ZB (j ∉ S x)) = (fun x => !(ZB (j ∈ S x))) := by
      funext x; by_cases h : j ∈ S x <;> simp [h,ZB]
    have hn (j : Fin m) : Single B (fun x => ZB (j ∉ S x)) 1 := (he j) ▸ notB (hy j)
    exact widen (finSigB _ 1 hn) (by omega)
  have hh := histB B (fun b => Or.inl (hc b)) S hy
  have H := seqB (flagsB A hc g hg P Q) (unionB neg hh)
  refine ⟨_,extB H,Set.subset_union_left,fun j => Or.inr (Or.inl ⟨j,rfl⟩),fun j => Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)),fun _ hj => Or.inr (Or.inr (Or.inr hj))⟩

private def repCode (g : Fin m → W k) (P Q : Finset (Fin k)) (s : Fin (2^d)) : W k := linGen g (decode (flags g P Q) s)
private def repCost (k m : ℕ) := metaCost k m + (coefCost m + genCost k m)
private theorem repB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (P Q : Finset (Fin k)) (s : Fin (2^d)) :
    Build A (wordS fun x => repCode (g x) P Q s) (repCost k m) := by
  obtain ⟨B,hB,hA,hM⟩ := metaB A hc g hg P Q
  let S := fun x => flags (g x) P Q
  have D := decodeB B S (fun b => hA (hc b)) hM.yes hM.ranks s
  exact transB hB (seq2B D (produceB _ (Or.inl (hA (hc false))) g (fun x => decode (S x) s)
    (fun j l => Or.inl (hA (hg j l))) leading))

private def posCost (k m : ℕ) := m*(scost k m+2)+m
private theorem destBitB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (P Q : Finset (Fin k)) (u : X N → W k) (hu : WordIn A u)
    (hM : Metadata A (fun x => flags (g x) P Q)) (h : ℕ) :
    Single A (fun x => destBit (g x) P Q (u x) h) (posCost k m) := by
  classical
  let S := fun x => flags (g x) P Q
  let f (j : Fin m) (x : X N) := ZB (j ∈ S x) && ZB (h = before (S x) j) && ZB (allowed (g x) P Q (u x) (S x) (some j))
  have hf (j : Fin m) : Single A (f j) (scost k m+2) := by
    have hb (x : X N) : before (S x) j ≤ m := by simpa [before] using ((S x).filter (· < j)).card_le_univ
    have he : (fun x => ZB (h = before (S x) j)) ∈ A := by
      by_cases hl : h < m+1
      · exact hM.ranks ⟨j,⟨h,hl⟩,rfl⟩
      · simpa only [show (fun x => ZB (h = before (S x) j)) = fun _ => false from funext (fun x => by simp [ZB,show h ≠ before (S x) j by have := hb x; omega])] using hc false
    have u := bothB (bothB (given (hM.yes j)) (given he)) (allowB A hc g hg P Q u hu S (some j) hM.no)
    exact widen u (by omega)
  have he : (fun x => (List.finRange m).any (fun j => f j x)) = fun x => destBit (g x) P Q (u x) h := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [f,destBit,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,S,ZB]
    grind
  simpa only [he,posCost] using orFinCost f hf (hc false)
end AddressBuild



noncomputable section Packet
variable {N k m t d pc : ℕ}
private def ProbeBuild (A : Set (Sig N)) (ok : X N → Fin t → W k → Prop) (pc : ℕ) :=
  ∀ (D : Set (Sig N)), A ⊆ D → ∀ (v : X N → W k), WordIn D v → ∀ j, Single D (fun x => ZB (ok x j (v x))) pc
private theorem newB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (scope : Fin t → Finset (Fin k))
    (ok : X N → Fin t → W k → Prop) (ho : ProbeBuild A ok pc) (P R : Finset (Fin k)) (v : X N → W k) (hv : WordIn A v) :
    Single A (fun x => ZB (newOK scope (ok x) P R (v x))) (t*pc+t) := by
  classical
  let f (j : Fin t) (x : X N) := if ¬scope j ⊆ P ∧ scope j ⊆ R then ZB (ok x j (v x)) else true
  have hf (j : Fin t) : Single A (f j) pc := by
    by_cases h : ¬scope j ⊆ P ∧ scope j ⊆ R
    · simpa [f,h.1,h.2] using ho A le_rfl v hv j
    · simpa only [f,h,↓reduceIte] using widen (given (hc true)) (Nat.zero_le pc)
  have he : (fun x => (List.finRange t).all fun j => f j x) = fun x => ZB (newOK scope (ok x) P R (v x)) := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [f,List.all_eq_true,List.mem_finRange,forall_const,ZB,decide_eq_true_eq,newOK]; grind
  simpa only [he] using allFinCost f hf (hc true)
private def vword (g : Fin m → W k) (P Q : Finset (Fin k)) (p : Fin k) (b : F) (s : Fin (2^d)) := Function.update (repCode g P Q s) p b
private def activeB (g : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop) (P R : Finset (Fin k)) (v : W k) :=
  ZB (valid g R (future scope R) v) && ZB (newOK scope ok P R v)
private abbrev packetS (addr : X N → Fin (2^d)) (e : Sig N) := Set.range (fun j : Fin d => fun x => (addr x).val.testBit j.val) ∪ {e}
private def pktCost (k m t d pc : ℕ) := repCost k m + (metaCost k m + (d*posCost k m + (scost k m + (t*pc+t) + 1)))
private theorem packetB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (scope : Fin t → Finset (Fin k)) (ok : X N → Fin t → W k → Prop) (ho : ProbeBuild A ok pc)
    (P R : Finset (Fin k)) (p : Fin k) (b : F) (s : Fin (2^d)) :
    let v := fun x => vword (g x) P (future scope P) p b s
    Build A (packetS (fun x => dest d (g x) R (future scope R) (v x)) (fun x => activeB (g x) scope (ok x) P R (v x))) (pktCost k m t d pc) := by
  classical
  intro v
  have hrep := repB A hc g hg P (future scope P) s
  let B := A ∪ wordS (fun x => repCode (g x) P (future scope P) s)
  have hc' (b : Bool) : (fun _ => b) ∈ B := Or.inl (hc b)
  have hg' (j : Fin m) : WordIn B (fun x => g x j) := fun l => Or.inl (hg j l)
  obtain ⟨D,hm,hBD,hM⟩ := metaB B hc' g hg' R (future scope R)
  have hAD : A ⊆ D := Set.subset_union_left.trans hBD
  have hv : WordIn D v := by
    intro j
    by_cases e : j = p
    · subst j; simpa [v,vword,Function.update_self] using hAD (hc (z2b b))
    · simpa only [v,vword,Function.update_of_ne e] using hBD (leading (A := A) (v := fun x => repCode (g x) P (future scope P) s) j)
  have hd (j : Fin d) := destBitB D (fun b => hAD (hc b)) g (fun j l => hAD (hg j l)) R (future scope R) v hv hM j.val
  have hh (j : Fin d) (x : X N) : (dest d (g x) R (future scope R) (v x)).val.testBit j.val = destBit (g x) R (future scope R) (v x) j.val := bitsVal_testBit _ _ _ j.isLt
  have ha := finSigB _ _ hd
  have hvalid := allowB D (fun b => hAD (hc b)) g (fun j l => hAD (hg j l)) R (future scope R) v hv _ none hM.no
  have hn := newB D (fun b => hAD (hc b)) scope ok (fun E hDE => ho E (hAD.trans hDE)) P R v hv
  apply seq2B hrep
  apply transB hm
  simpa only [packetS,hh,activeB,valid] using unionB ha (bothB hvalid hn)
end Packet



noncomputable section Layer
variable {N k m t d pc w : ℕ}
private def tableS (w : ℕ) {h : ℕ} (T : X N → Fin h → ℕ) : Set (Sig N) := {f | ∃ (s : Fin h) (j : Fin w), (fun x => (T x s).testBit j.val) = f}
private def branchVal (g : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop)
    (P R : Finset (Fin k)) (p : Fin k) (b : F) (T : Fin (2^d) → ℕ) (s : Fin (2^d)) : ℕ :=
  let v := vword g P (future scope P) p b s
  if activeB g scope ok P R v then T (dest d g R (future scope R) v) else 0
private def branchCost (k m t d pc w : ℕ) := 2^d*pktCost k m t d pc + (batchCost d w + 2^d*(w*1))
private theorem branchB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (scope : Fin t → Finset (Fin k)) (ok : X N → Fin t → W k → Prop) (ho : ProbeBuild A ok pc)
    (P R : Finset (Fin k)) (p : Fin k) (b : F) (T : X N → Fin (2^d) → ℕ) (ht : tableS w T ⊆ A) :
    Build A (tableS w (fun x => branchVal (g x) scope (ok x) P R p b (T x))) (branchCost k m t d pc w) := by
  let v := fun x (s : Fin (2^d)) => vword (g x) P (future scope P) p b s
  let a := fun x s => dest d (g x) R (future scope R) (v x s)
  let e := fun s x => activeB (g x) scope (ok x) P R (v x s)
  let S := fun s => packetS (fun x => a x s) (e s)
  let B := A ∪ ⋃ s, S s
  have hp := finB S _ (packetB A hc g hg scope ok ho P R p b)
  have he (s : Fin (2^d)) : e s ∈ B := Or.inr (Set.mem_iUnion.mpr ⟨s,Or.inr rfl⟩)
  have H := batchB B d w T a (fun s j => Or.inl (ht ⟨s,j,rfl⟩)) (fun s j => Or.inr (Set.mem_iUnion.mpr ⟨s,Or.inl ⟨j,rfl⟩⟩)) (Or.inl (hc false))
  apply seq2B hp
  apply seq2B H
  apply fin2SigB _ 1
  intro s j
  have heq : (fun x => (branchVal (g x) scope (ok x) P R p b (T x) s).testBit j.val) = fun x => e s x && (T x (a x s)).testBit j.val := by
    funext x; change (if e s x then T x (a x s) else 0).testBit _ = _
    cases e s x <;> simp
  rw [heq]
  exact andB (Or.inl (he s)) (Or.inr ⟨s,j,rfl⟩)
private def layerCost (k m t d pc w : ℕ) := (branchCost k m t d pc w + branchCost k m t d pc w) + 2^d*(9*w)
private def nextTab (g : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop) (P R : Finset (Fin k))
    (p : Fin k) (T : Fin (2^d) → ℕ) (s : Fin (2^d)) := branchVal g scope ok P R p 0 T s + branchVal g scope ok P R p 1 T s
private theorem layerB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (scope : Fin t → Finset (Fin k)) (ok : X N → Fin t → W k → Prop) (ho : ProbeBuild A ok pc)
    (P R : Finset (Fin k)) (p : Fin k) (T : X N → Fin (2^d) → ℕ) (ht : tableS w T ⊆ A) :
    Build A (tableS w (fun x => nextTab (g x) scope (ok x) P R p (T x))) (layerCost k m t d pc w) := by
  let col := fun b x => branchVal (g x) scope (ok x) P R p b (T x)
  have H (b : F) := branchB A hc g hg scope ok ho P R p b T ht
  let B := A ∪ (tableS w (col 0) ∪ tableS w (col 1))
  have sm (s : Fin (2^d)) := sumTwoB (A := B) w (fun x => col 0 x s) (fun x => col 1 x s) (Or.inl (hc false))
    (fun j => Or.inr (Or.inl ⟨s,j,rfl⟩)) (fun j => Or.inr (Or.inr ⟨s,j,rfl⟩))
  apply seq2B (unionB (H 0) (H 1))
  exact relaxB (finB _ _ sm) le_rfl (fun f ⟨s,j,h⟩ => Or.inr (Set.mem_iUnion.mpr ⟨s,j,h⟩)) le_rfl
end Layer



noncomputable section TailsDP
variable {k m t d N pc w : ℕ}
private def tailVal (g : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop)
    (P : Finset (Fin k)) (s : Fin (2^d)) : ℕ := (tails g scope ok P (repCode g P (future scope P) s)).card
private theorem transition (g : Fin m → W k) (scope : Fin t → Finset (Fin k)) (ok : Fin t → W k → Prop)
    (dep : ∀ j a b, Agree (scope j) a b → (ok j a ↔ ok j b)) (P : Finset (Fin k)) (p : Fin k) (hp : p ∉ P)
    (hd : (flags g (insert p P) (future scope (insert p P))).card ≤ d) (s : Fin (2^d)) :
    nextTab g scope ok P (insert p P) p (tailVal g scope ok (insert p P)) s = tailVal g scope ok P s := by
  classical
  let R := insert p P
  let Q := future scope R
  let u := repCode g P (future scope P) s
  let f (b : F) := if newOK scope ok P R (Function.update u p b) then (tails g scope ok R (Function.update u p b)).card else 0
  have br (b : F) : branchVal g scope ok P R p b (tailVal g scope ok R) s = f b := by
    let v := Function.update u p b
    change (if (ZB (valid g R Q v) && ZB (newOK scope ok P R v)) then tailVal g scope ok R (dest d g R Q v) else 0) = (if newOK scope ok P R v then (tails g scope ok R v).card else 0)
    by_cases h : newOK scope ok P R v
    · by_cases hv : valid g R Q v
      · obtain ⟨z,hp,hq⟩ := dest_spec d g R Q v hd hv
        let y : codeSub g := ⟨repCode g R Q (dest d g R Q v), _, rfl⟩
        simp only [ZB,hv,h,decide_true,Bool.and_self,ite_true,Bool.true_eq]
        exact (tails_glue g scope ok dep v y z hp hq).symm
      · have H := tails_bad g scope ok v (fun hz => hv ((valid_iff _ _ _ _).mpr hz))
        simp [ZB,h,hv,H]
    · simp [ZB,h]
  change branchVal g scope ok P R p 0 (tailVal g scope ok R) s + branchVal g scope ok P R p 1 (tailVal g scope ok R) s = _
  rw [br,br]
  have he : (∑ b : F, f b) = f 0 + f 1 := Fin.sum_univ_two f
  rw [← he]; exact (tails_split g scope ok dep hp u).symm

private def smallCut (g : Fin m → W k) (order : Equiv.Perm (Fin k)) (scope : Fin t → Finset (Fin k)) (d : ℕ) :=
  ∀ i : Fin (k+1), (flags g (past order i.val) (future scope (past order i.val))).card ≤ d
private theorem backwardB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (g : X N → Fin m → W k)
    (hg : ∀ j, WordIn A (fun x => g x j)) (order : Equiv.Perm (Fin k)) (scope : Fin t → Finset (Fin k)) (ok : X N → Fin t → W k → Prop)
    (ho : ProbeBuild A ok pc) (dep : ∀ x j a b, Agree (scope j) a b → (ok x j a ↔ ok x j b)) (d w n i : ℕ) (hs : i+n=k) :
    ∃ T : X N → Fin (2^d) → ℕ, Build A (tableS w T) (n * layerCost k m t d pc w) ∧
      ∀ x, smallCut (g x) order scope d → T x = tailVal (g x) scope (ok x) (past order i) := by
  classical
  induction n generalizing i with
  | zero =>
    have he : i=k := by omega
    refine ⟨fun _ _ => 1, ?_, ?_⟩
    · simpa only [zero_mul] using idleB (A := A) (B := tableS (h := 2^d) w (fun _ _ => 1)) (fun _ ⟨s,j,h⟩ => h ▸ hc ((1:ℕ).testBit j.val))
    · intro x _; funext s
      rw [he,past_last,tailVal]
      exact (tails_last (g x) scope (ok x) ⟨_,_,rfl⟩).symm
  | succ n ih =>
    let p : Fin k := order.symm ⟨i,by omega⟩
    let P := past order i
    let R := past order (i+1)
    have eR : R = insert p P := past_succ order ⟨i,by omega⟩
    have hp : p ∉ P := by simp [p,P,past]
    obtain ⟨T,ht,hval⟩ := ih (i+1) (by omega)
    let B := A ∪ tableS w T
    have H := layerB B (fun b => Or.inl (hc b)) g (fun j l => Or.inl (hg j l)) scope ok
      (fun E hBE => ho E (Set.subset_union_left.trans hBE)) P R p T Set.subset_union_right
    refine ⟨_,widen (seq2B ht H) (by rw [Nat.succ_mul]),?_⟩
    intro x h
    funext s
    have hd := h ⟨i+1,by omega⟩
    change (flags (g x) R (future scope R)).card ≤ d at hd
    change nextTab (g x) scope (ok x) P R p (T x) s = _
    rw [hval x h]; change nextTab (g x) scope (ok x) P R p (tailVal (g x) scope (ok x) R) s = _
    rw [eR] at hd ⊢
    exact transition _ _ _ (dep x) P p hp hd s
end TailsDP



section RawInputs
private abbrev InputN (k m t r : ℕ) := (m+3+2*r)*k+t
private abbrev Slot (k m t r : ℕ) := Fin k ⊕ ((Fin m × Fin k) ⊕ ((Bool × Fin k) ⊕ ((Bool × Fin r × Fin k) ⊕ Fin t)))
private def sBase {k m t r} (j : Fin k) : Slot k m t r := Sum.inl j
private def sGen {k m t r} (i : Fin m) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inl (i,j))
private def sName {k m t r} (b : Bool) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inl (b,j)))
private def sCT {k m t r} (b : Bool) (i : Fin r) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inl (b,i,j))))
private def sTar {k m t r} (i : Fin t) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
private def slots (k m t r : ℕ) : List (Slot k m t r) :=
  List.ofFn sBase ++ (List.ofFn fun i => List.ofFn (sGen i)).flatten ++ List.ofFn (sName false) ++ List.ofFn (sName true) ++
    (List.ofFn fun i => List.ofFn (sCT false i)).flatten ++ (List.ofFn fun i => List.ofFn (sCT true i)).flatten ++ List.ofFn sTar
private theorem sizeSlots (k m t r : ℕ) : (slots k m t r).length = InputN k m t r := by
  simp [slots,List.length_flatten, InputN, Function.comp_def, List.ofFn_const]; ring
private theorem allSlots {k m t r} (s : Slot k m t r) : s ∈ slots k m t r := by
  rcases s with j | (⟨i,j⟩ | (⟨b,j⟩ | (⟨b,i,j⟩ | i)))
  · simp [slots,sBase,List.mem_ofFn]
  · simp [slots,sGen,List.mem_flatten,List.mem_ofFn]
  · cases b <;> simp [slots,sName,List.mem_ofFn]
  · cases b <;> simp [slots,sCT,List.mem_flatten,List.mem_ofFn] <;> tauto
  · simp [slots,sTar,List.mem_ofFn]
private def sIx {k m t r} (s : Slot k m t r) : Fin (InputN k m t r) :=
  ⟨(slots k m t r).idxOf s, sizeSlots k m t r ▸ List.idxOf_lt_length_of_mem (allSlots s)⟩
private def raw {k m t r} (x : X (InputN k m t r)) (s : Slot k m t r) := b2z (x (sIx s))
private def vec {k m t r} (f : Slot k m t r → F) : X (InputN k m t r) :=
  fun i => z2b (f ((slots k m t r).get ⟨i.val,by rw [sizeSlots]; exact i.isLt⟩))
private theorem raw_vec {k m t r} (f : Slot k m t r → F) : raw (vec f) = f := by
  funext s; simp [raw,vec,sIx,b2z_z2b,List.get_eq_getElem,List.getElem_idxOf]
private def assignment {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) : Slot k m t r → F :=
  Sum.elim base (Sum.elim (fun p => gen p.1 p.2) (Sum.elim (fun p => name p.1 p.2) (Sum.elim (fun p => ct p.1 p.2.1 p.2.2) tar)))
private theorem vec_spec {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) :
    let pack := fun w : W k => List.ofFn (fun j => decide (w j ≠ 0))
    List.ofFn (vec (assignment base gen name ct tar)) = pack base ++ (List.ofFn (fun i => pack (gen i))).flatten ++ pack (name false) ++ pack (name true) ++
    (List.ofFn (fun i => pack (ct false i))).flatten ++ (List.ofFn (fun i => pack (ct true i))).flatten ++ List.ofFn (fun i => decide (tar i ≠ 0)) := by
  intro pack
  let f := assignment base gen name ct tar
  have he : List.ofFn (vec f) = (slots k m t r).map (fun s => z2b (f s)) := by
    apply List.ext_getElem
    · simp [sizeSlots]
    · intro i hi hj; simp [vec]
  rw [he]; simp only [slots,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def]; rfl
end RawInputs



noncomputable section Probes
variable {k m t r : ℕ}
private abbrev Fields := Slot k m t r → F
private def bg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (j : Fin k) := z (sBase j)
private def gg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin m) (j : Fin k) := z (sGen i j)
private def nm (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (j : Fin k) := z (sName b j)
private def ctAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (i : Fin r) (j : Fin k) := z (sCT b i j)
private def tarAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin t) := z (sTar i)
private def traceOf (time : Fin t → Fin (r+1)) (j : Fin t) := (List.finRange r).take (time j).val
private def scopeOf (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) (j : Fin t) := depRun hk (col j) (traceOf time j) (site j)
private def probe (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1))
    (z : Fields (m:=m)) (j : Fin t) (w : W k) := run hk (col j) (nm z (col j)) (ctAt z (col j)) w (traceOf time j) (site j) = tarAt z j
private def probeCost (k r : ℕ) := k*4 + ((k*4+r*(k*60))+5)
private def plusKey (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (w : W k) := bg z + w
private def wires0 (N : ℕ) := Set.range (fun i : Fin N => fun x : X N => x i)
private def startSet (N : ℕ) : Set (Sig N) := wires0 N ∪ ({fun _ => false} ∪ {fun _ => true})
private lemma constants0 {N} (b : Bool) : (fun _ => b) ∈ startSet N := by cases b <;> simp [startSet]
private lemma field0 (s : Slot k m t r) : (fun x => z2b (raw x s)) ∈ startSet (InputN k m t r) := by
  left; exact ⟨sIx s,funext (fun x => (z2b_b2z (x (sIx s))).symm)⟩
private theorem compileProbe (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) :
    ProbeBuild (startSet (InputN k m t r)) (fun x j w => probe hk site col time (raw x) j (plusKey (raw x) w)) (probeCost k r) := by
  intro D hD v hv j
  let w := fun x => plusKey (raw x) (v x)
  have Wb : Build D (wordS w) (k*4) := finSigB _ 4 (fun l => plusB (given (hD (field0 (sBase l)))) (given (hv l)))
  let B := D ∪ wordS w
  have hB (s : Slot k m t r) : (fun x => z2b (raw x s)) ∈ B := Or.inl (hD (field0 s))
  let l := traceOf time j
  let z := fun x => run hk (col j) (nm (raw x) (col j)) (ctAt (raw x) (col j)) (w x) l
  have R := runBuild hk (col j) (fun x => nm (raw x) (col j)) w (fun x => ctAt (raw x) (col j)) B
    (fun b => Or.inl (hD (constants0 b))) (fun a => hB (sName (col j) a)) leading (fun i a => hB (sCT (col j) i a)) l
  have hl : l.length ≤ r := by simp [l,traceOf]
  have hh : k*4+l.length*(k*60) ≤ k*4+r*(k*60) := by gcongr
  have E := eqFB (A := B ∪ wordS z) (given (leading (site j))) (given (Or.inl (hB (sTar j))))
  have he (x : X (InputN k m t r)) : decide (z x (site j) = raw x (sTar j)) = ZB (probe hk site col time (raw x) j (w x)) := by
    change decide (z x (site j) = raw x (sTar j)) = ZB (z x (site j) = raw x (sTar j))
    by_cases h : z x (site j) = raw x (sTar j) <;> simp [h,ZB]
  apply seq2B Wb
  apply seq2B (widen R hh)
  simpa only [he,zero_add] using E
private def answer (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) (z : Fields (m:=m)) :=
  Nat.card {w : W k // w ∈ Set.range (fun a : W m => bg z + ∑ j : Fin m, a j • gg z j) ∧ ∀ j, probe hk site col time z j w}
private lemma repZero (g : Fin m → W k) (P Q : Finset (Fin k)) (d : ℕ) : repCode g P Q (0 : Fin (2^d)) = 0 := by
  have hh : decode (flags g P Q) (0 : Fin (2^d)) = 0 := by ext j; simp [decode,b2z]
  unfold repCode; rw [hh,map_zero]
private theorem init_value (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) (z : Fields (m:=m)) (d : ℕ) :
    tailVal (gg z) (scopeOf hk site col time) (fun j w => probe hk site col time z j (plusKey z w)) ∅ (0 : Fin (2^d)) = answer hk site col time z := by
  unfold tailVal; rw [repZero]; exact tails_start _ _ _ (bg z) (fun j => scope_nonempty _ _ _ _) _ (fun _ _ => Iff.rfl)
end Probes



section Budget
private theorem totalBound (k m t r d : ℕ) (hd : d ≤ k) : 2+k*layerCost k m t d (probeCost k r) (k+1) ≤ 2^20*(k+m+t+r+2)^9*2^d := by
  let s := k+m+t+r
  let X := 2^d
  have hk : k ≤ s := by dsimp [s]; omega
  have hm : m ≤ s := by dsimp [s]; omega
  have ht : t ≤ s := by dsimp [s]; omega
  have hr : r ≤ s := by dsimp [s]; omega
  have hds := hd.trans hk
  have hx : 0 < X := by dsimp [X]; positivity
  have hl : Nat.log2 (2^d+1) ≤ s+1 := by
    have H : (2^d+1).log2 < d+2 := (Nat.log2_lt (by omega)).2 (by rw [pow_succ,pow_succ]; change X+1 < X*2*2; omega)
    omega
  have hp : pktCost k m t d (probeCost k r) ≤ pktCost s s s s (probeCost s s) := by
    simp only [pktCost,repCost,metaCost,flagCost,scost,rawCost,histCost,coefCost,genCost,posCost,probeCost]
    gcongr
  let B := X*pktCost s s s s (probeCost s s) + (128*(X+X)*(s+(s+1)+(s+1)+3)^3+X*((s+1)*1))
  have hb : branchCost k m t d (probeCost k r) (k+1) ≤ B := by
    dsimp only [branchCost,batchCost,B,X]; gcongr
  calc 2+k*layerCost k m t d (probeCost k r) (k+1) ≤ 2*X + s*((B+B)+X*(9*(s+1))) := by
          unfold layerCost; gcongr <;> omega
       _ ≤ 2^20*(s+2)^9*X := by
          dsimp only [B,pktCost,repCost,metaCost,flagCost,scost,rawCost,histCost,coefCost,genCost,posCost,probeCost]
          ring_nf; omega
end Budget



noncomputable section Complete
open PEqualNP.CircuitLowerBounds
variable {k m t r : ℕ}
private def rankWord (g : Fin m → W k) (S : Finset (Fin k)) := (Matrix.of fun (i : Fin m) (j : S) => g i j.val).rank
private def premise (g : Fin m → W k) (order : Equiv.Perm (Fin k)) (scope : Fin t → Finset (Fin k)) (q : ℕ) :=
  ∀ i : Fin (k+1), let P := past order i.val; let Q := future scope P; rankWord g P + rankWord g Q ≤ rankWord g Finset.univ + q
private theorem core (k m t r q : ℕ) (hk : 0 < k) (order : Equiv.Perm (Fin k)) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) :
    ∃ (C : Circuit) (out : Fin (k+1) → Fin (InputN k m t r + C.size)), FanInTwo C ∧ ReadsBack (InputN k m t r) C ∧
      C.size ≤ 2^20*(k+m+t+r+2)^9*2^(min q k) ∧
      ∀ x : X (InputN k m t r), premise (gg (raw x)) order (scopeOf hk site col time) q → ∀ o : Fin (k+1),
        (C.wires (List.ofFn x)).getD (out o).val false = (answer hk site col time (raw x)).testBit o.val := by
  let N := InputN k m t r
  let g (x : X N) := gg (raw x)
  let sc := scopeOf hk site col time
  let ok (x : X N) (j : Fin t) (w : W k) := probe hk site col time (raw x) j (plusKey (raw x) w)
  have dep (x : X N) (j : Fin t) (a b : W k) (h : Agree (sc j) a b) : ok x j a ↔ ok x j b := by
    have he := run_congr hk (col j) (nm (raw x) (col j)) (ctAt (raw x) (col j)) (plusKey (raw x) a) (plusKey (raw x) b) (traceOf time j) (site j)
      (fun p hp => congrArg (bg (raw x) p + ·) (h p hp))
    exact ⟨(he.symm.trans ·), (he.trans ·)⟩
  let d := min q k
  obtain ⟨T,ht,hval⟩ := backwardB (startSet N) constants0 g (fun i j => field0 (sGen i j)) order sc ok (compileProbe hk site col time) dep d (k+1) k 0 (Nat.zero_add k)
  have hC := unionB (constB (A := wires0 N) false) (constB (A := wires0 N) true)
  have H := seq2B hC ht
  obtain ⟨n,hn,hs⟩ := H.run (startSched N) le_rfl
  obtain ⟨C,out,hf,hr,hsz,he⟩ := finishFinBits hs (bitsOf (k+1) (fun x => T x 0)) (fun o => Or.inr ⟨0,o,rfl⟩)
  refine ⟨C,out,hf,hr,?_,?_⟩
  · rw [hsz,zero_add]; exact hn.trans (totalBound k m t r d (min_le_right q k))
  · intro x hp o
    have hsmall : smallCut (g x) order sc d := fun i => flags_le (g x) _ _ q (cover sc _) (hp i)
    have et := congrFun (hval x hsmall) 0
    rw [past_zero] at et
    exact (he o x).trans (congrArg (fun z : ℕ => z.testBit o.val) (et.trans (init_value hk site col time (raw x) d)))
private theorem packed (k m t r q : ℕ) (hk : 0 < k) (order : Equiv.Perm (Fin k)) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1)) :
    ∃ (C : Circuit) (out : Fin (k+1) → Fin (InputN k m t r+C.size)), FanInTwo C ∧ ReadsBack (InputN k m t r) C ∧ C.size ≤ 2^20*(k+m+t+r+2)^9*2^(min q k) ∧
    ∀ (base : W k) (gen : Fin m → W k) (u v : W k) (cr cc : Fin r → W k) (target : Fin t → F),
      let z := assignment base gen (fun b => if b then v else u) (fun b i => if b then cc i else cr i) target
      let pack := fun w : W k => List.ofFn (fun j => decide (w j ≠ 0))
      let bits := pack base ++ (List.ofFn (fun i => pack (gen i))).flatten ++ pack u ++ pack v ++ (List.ofFn (fun i => pack (cr i))).flatten ++ (List.ofFn (fun i => pack (cc i))).flatten ++ List.ofFn (fun j => decide (target j ≠ 0))
      premise gen order (scopeOf hk site col time) q → ∀ o : Fin (k+1), (C.wires bits).getD (out o).val false = (answer hk site col time z).testBit o.val := by
  obtain ⟨C,out,h1,h2,h3,h4⟩ := core k m t r q hk order site col time
  refine ⟨C,out,h1,h2,h3,?_⟩
  intro base gen u v cr cc target z pack bits h
  have hz := h4 (vec z)
  rw [raw_vec] at hz
  have hb : List.ofFn (vec z) = bits := vec_spec base gen (fun b => if b then v else u) (fun b i => if b then cc i else cr i) target
  rw [hb] at hz
  exact hz h
end Complete


end PEqualNP.Outside.L_meta_25905

theorem PEqualNP.Outside.L_meta_25905 : (∀ (k m t r q : ℕ) (hk : 0 < k),
  let W := Fin k → ZMod 2
  let ix := fun index : ℕ => (⟨index % k, Nat.mod_lt _ hk⟩ : Fin k)
  let shift := fun (inputPos : Fin k) (s : ℕ) => ix (inputPos.val+k-s % k)
  let rot := fun (s : ℕ) (word : W) (pos : Fin k) => word (shift pos s)
  ∀ (order : Equiv.Perm (Fin k)) (site : Fin t → Fin k)
    (column : Fin t → Bool) (time : Fin t → Fin (r+1)),
    let delay := fun (b : Bool) => if b then 2 else 1
    let start := fun (b : Bool) => if b then 3 else 1
    let feed := fun (b : Bool) (i : ℕ) => if b then 3*(i+1)+1 else 2*i
    let deps := fun (b : Bool) (i : Fin r) (old : Fin k → Finset (Fin k)) =>
      let mix := fun mid : Fin k =>
        old mid ∪ old (ix (mid.val+delay b)) ∪ old (shift mid (delay b))
      fun dest : Fin k =>
        insert (shift dest (feed b i.val)) (mix dest ∪ mix (ix (dest.val+1)) ∪ mix (ix (dest.val+2)))
    let scope := fun obs : Fin t =>
      (((List.finRange r).take (time obs).val).foldl
        (fun prior tick => deps (column obs) tick prior)
        (fun rawSite : Fin k => {shift rawSite (start (column obs))})) (site obs)
    let inputs := (m+3+2*r)*k+t
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (k+1) → Fin (inputs+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 2^20 * (k+m+t+r+2)^9 * 2^(min q k) ∧
      ∀ (base : W) (gen : Fin m → W) (u v : W) (cr cc : Fin r → W)
        (target : Fin t → ZMod 2),
        let key := fun coeff : Fin m → ZMod 2 => base + ∑ g : Fin m, coeff g • gen g
        let rk := fun S : Finset (Fin k) =>
          let M : Matrix (Fin m) S (ZMod 2) := fun row coord => gen row coord.val
          M.rank
        let run := fun (b : Bool) (w : W) (n : ℕ) =>
          ((List.finRange r).take n).foldl (fun z tick =>
            let mix := fun midPos : Fin k =>
              z midPos + z (ix (midPos.val+delay b)) + z (shift midPos (delay b))
            fun j : Fin k =>
              mix j + (1+mix (ix (j.val+1)))*mix (ix (j.val+2)) +
              rot (feed b tick.val) w j + (if b then cc tick else cr tick) j)
            (rot (start b) w + (if b then v else u))
        let pack := fun inputWord : W => List.ofFn (fun bit : Fin k => decide (inputWord bit ≠ 0))
        let bits := pack base ++ (List.ofFn (fun gi => pack (gen gi))).flatten ++
          pack u ++ pack v ++ (List.ofFn (fun ri => pack (cr ri))).flatten ++
          (List.ofFn (fun ci => pack (cc ci))).flatten ++ List.ofFn (fun obsIdx => decide (target obsIdx ≠ 0))
        (∀ i : Fin (k+1),
          let P := Finset.univ.filter (fun raw : Fin k => (order raw).val < i.val)
          let Q := (Finset.univ \ P) ∪ P.filter (fun active => ∃ later : Fin t, active ∈ scope later ∧ ¬ scope later ⊆ P)
          rk P + rk Q ≤ rk Finset.univ + q) →
        let count := Nat.card {w : W // w ∈ Set.range key ∧
          ∀ j, run (column j) w (time j).val (site j) = target j}
        ∀ o : Fin (k+1), (C.wires bits).getD (out o).val false = count.testBit o.val) := by
  intro k m t r q hk W ix shift rot order site column time delay start feed deps scope inputs
  exact PEqualNP.Outside.L_meta_25905.packed k m t r q hk order site column time
