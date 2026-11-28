import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1805

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private def Fits {n : Nat} (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def targetSupp {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (b : Bool) (i : Fin n) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun l => ∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private def Makes {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) : Prop :=
  ReadsBack (2 * n) C ∧
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
    (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
      decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private def unitVec (n : Nat) (l : Fin (2 * n)) : List Bool :=
  List.ofFn (fun h : Fin (2 * n) => decide (h = l))

private def suppStep {n : Nat} (S : List (Finset (Fin (2 * n)))) (g : Gate) :
    List (Finset (Fin (2 * n))) :=
  S ++ [g.inputs.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅]

private def allSupps (n : Nat) (C : Circuit) : List (Finset (Fin (2 * n))) :=
  C.gates.foldl suppStep (List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n)))))

private def wireSupp (n : Nat) (C : Circuit) (w : Nat) : Finset (Fin (2 * n)) :=
  (allSupps n C).getD w ∅

private lemma foldl_suppStep_len {n : Nat} (gs : List Gate) (S : List (Finset (Fin (2 * n)))) :
    (gs.foldl suppStep S).length = S.length + gs.length := by
  induction gs generalizing S with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih (suppStep S g)]
    simp only [suppStep, List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    omega

private lemma allSupps_len (n : Nat) (C : Circuit) :
    (allSupps n C).length = 2 * n + C.size := by
  simp [allSupps, foldl_suppStep_len, Circuit.size]

private lemma foldl_suppStep_prefix {n : Nat} (gs : List Gate)
    (S : List (Finset (Fin (2 * n)))) (w : Nat) (hw : w < S.length) :
    (gs.foldl suppStep S).getD w ∅ = S.getD w ∅ := by
  induction gs generalizing S with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (suppStep S g) (by simp [suppStep]; omega)]
    simp only [suppStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private lemma wireSupp_input (n : Nat) (C : Circuit) (l : Fin (2 * n)) :
    wireSupp n C l.val = {l} := by
  unfold wireSupp allSupps
  rw [foldl_suppStep_prefix _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

private lemma foldl_suppStep_gate {n : Nat} (gs : List Gate) :
    ∀ (S : List (Finset (Fin (2 * n)))) (j : Nat) (hj : j < gs.length),
      (gs.foldl suppStep S).getD (S.length + j) ∅ =
        ((gs.getD j ⟨.or, []⟩).inputs.foldr
          (fun idx acc => (gs.foldl suppStep S).getD idx ∅ ∪ acc) ∅) ∨
        ¬ (∀ i ∈ (gs.getD j ⟨.or, []⟩).inputs, i < S.length + j) := by
  induction gs with
  | nil => intro _ j hj; simp at hj
  | cons g gs ih =>
    intro S j hj
    cases j with
    | zero =>
      by_cases hrb : ∀ i ∈ g.inputs, i < S.length
      · left
        simp only [List.foldl_cons, Nat.add_zero, List.getD_cons_zero]
        rw [foldl_suppStep_prefix gs (suppStep S g) S.length (by simp [suppStep])]
        have hstep : (suppStep S g).getD S.length ∅ =
            g.inputs.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅ := by
          simp [suppStep, List.getD_eq_getElem?_getD]
        rw [hstep]
        have hcongr : ∀ (ins : List Nat), (∀ i ∈ ins, i < S.length) →
            ins.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅ =
            ins.foldr (fun idx acc => (gs.foldl suppStep (suppStep S g)).getD idx ∅ ∪ acc) ∅ := by
          intro ins hins
          induction ins with
          | nil => rfl
          | cons a as iha =>
            simp only [List.foldr_cons]
            rw [iha (fun i hi => hins i (List.mem_cons_of_mem _ hi))]
            have ha : a < S.length := hins a (List.mem_cons_self ..)
            rw [foldl_suppStep_prefix gs (suppStep S g) a (by simp [suppStep]; omega)]
            simp only [suppStep, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
        exact hcongr g.inputs hrb
      · right
        simpa using hrb
    | succ j =>
      simp only [List.foldl_cons, List.getD_cons_succ]
      have hlen : (suppStep S g).length = S.length + 1 := by simp [suppStep]
      have hadd : S.length + (j + 1) = (suppStep S g).length + j := by omega
      rw [hadd]
      have hj' : j < gs.length := by simp at hj; omega
      exact ih (suppStep S g) j hj'

private lemma wireSupp_gate_or2 {n : Nat} {C : Circuit} (hRB : ReadsBack (2 * n) C)
    (j : Nat) (hj : j < C.gates.length) (u v : Nat)
    (hins : (gateAt C j).inputs = [u, v]) :
    wireSupp n C (2 * n + j) = wireSupp n C u ∪ wireSupp n C v := by
  have h1 := foldl_suppStep_gate C.gates
    (List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n))))) j hj
  have hlen : (List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n))))).length = 2 * n := by
    simp
  have hg : C.gates.getD j ⟨.or, []⟩ = gateAt C j := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hlen, hg] at h1
  rcases h1 with heq | hbad
  · unfold wireSupp allSupps
    rw [heq, hins]
    simp
  · exfalso
    exact hbad (fun i hi => hRB j hj i hi)

private lemma foldl_wires_eq_supp {n : Nat} (l : Fin (2 * n)) (gs : List Gate) :
    ∀ (W : List Bool) (S : List (Finset (Fin (2 * n)))),
      W.length = S.length →
      (∀ g ∈ gs, g.op = GateOp.or) →
      (∀ w, W.getD w false = decide (l ∈ S.getD w ∅)) →
      ∀ w, (gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map fun i => s.getD i false)]) W).getD w false =
        decide (l ∈ (gs.foldl suppStep S).getD w ∅) := by
  induction gs with
  | nil =>
    intro W S _ _ h w
    exact h w
  | cons g gs ih =>
    intro W S hlen hop h w
    simp only [List.foldl_cons]
    have hg_or : g.op = GateOp.or := hop g (List.mem_cons_self ..)
    have hval : g.op.eval (g.inputs.map fun i => W.getD i false) =
        decide (l ∈ g.inputs.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅) := by
      rw [hg_or]
      simp only [GateOp.eval]
      induction g.inputs with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.any_cons, List.foldr_cons, id_eq, h a, iha,
          Finset.mem_union]
        by_cases h1 : l ∈ S.getD a ∅ <;> by_cases h2 : l ∈ as.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅ <;>
          simp [h1, h2]
    apply ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)]) (suppStep S g)
      (by simp [suppStep, hlen]) (fun g' hg' => hop g' (List.mem_cons_of_mem _ hg'))
    intro u
    by_cases hu : u < S.length
    · simp only [suppStep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : u < W.length),
        List.getElem?_append_left hu]
      simpa [List.getD_eq_getElem?_getD] using h u
    · by_cases hu2 : u = S.length
      · subst u
        let vW := g.op.eval (g.inputs.map fun i => W.getD i false)
        let vS := g.inputs.foldr (fun idx acc => S.getD idx ∅ ∪ acc) ∅
        change (W ++ [vW]).getD S.length false = decide (l ∈ (S ++ [vS]).getD S.length ∅)
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        have h1 : (W ++ [vW])[S.length]? = some vW := by
          rw [← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have h2 : (S ++ [vS])[S.length]? = some vS := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [h1, h2]
        exact hval
      · have hgt1 : W.length + 1 ≤ u := by omega
        have hgt2 : S.length + 1 ≤ u := by omega
        simp only [suppStep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega : (W ++ [_]).length ≤ u),
          List.getElem?_eq_none (by simp; omega : (S ++ [_]).length ≤ u),
          Option.getD_none, Finset.notMem_empty, decide_false]

private lemma wires_eq_wireSupp {n : Nat} {C : Circuit}
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or) (w : Nat) (l : Fin (2 * n)) :
    (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
      decide (l ∈ wireSupp n C w) := by
  unfold Circuit.wires wireSupp allSupps
  apply foldl_wires_eq_supp l C.gates (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))
    (List.ofFn (fun h : Fin (2 * n) => ({h} : Finset (Fin (2 * n)))))
  · simp
  · exact hOr
  · intro u
    by_cases hu : u < 2 * n
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu, dite_true,
        Option.getD_some, Finset.mem_singleton]
      by_cases hEq : (⟨u, hu⟩ : Fin (2 * n)) = l
      · simp [hEq]
      · have hNe : l ≠ ⟨u, hu⟩ := Ne.symm hEq
        simp [hEq, hNe]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hu, dite_false,
        Option.getD_none, Finset.notMem_empty, decide_false]

private lemma wireSupp_nonempty {n : Nat} {C : Circuit} (hRB : ReadsBack (2 * n) C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∀ w < 2 * n + C.size, (wireSupp n C w).Nonempty := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 2 * n
    · rw [wireSupp_input n C ⟨w, hlt⟩]
      exact Finset.singleton_nonempty _
    · set j := w - 2 * n
      have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
      have hw_eq : w = 2 * n + j := by omega
      have hg_mem : gateAt C j ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have hlen2 : (gateAt C j).inputs.length = 2 := (hOr2 _ hg_mem).2
      rcases List.length_eq_two.mp hlen2 with ⟨u, v, hins⟩
      have hu : u < 2 * n + j := hRB j hj u (by rw [hins]; simp)
      rw [hw_eq, wireSupp_gate_or2 hRB j hj u v hins]
      rcases ih u (by omega) (by omega) with ⟨x, hx⟩
      exact ⟨x, Finset.mem_union_left _ hx⟩

section GraphComps

private def Reach {α : Type} (es : List (α × α)) (x y : α) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ es ∨ (b, a) ∈ es) x y

private lemma reach_refl {α : Type} (es : List (α × α)) (x : α) : Reach es x x :=
  Relation.ReflTransGen.refl

private lemma reach_symm {α : Type} (es : List (α × α)) {x y : α} (h : Reach es x y) :
    Reach es y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.head (hab.symm) ih

private lemma reach_trans {α : Type} (es : List (α × α)) {x y z : α}
    (h1 : Reach es x y) (h2 : Reach es y z) : Reach es x z :=
  Relation.ReflTransGen.trans h1 h2

private lemma reach_mono {α : Type} {es1 es2 : List (α × α)}
    (hsub : ∀ e ∈ es1, e ∈ es2) {x y : α} (h : Reach es1 x y) : Reach es2 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact ih.tail (by rcases hab with h1 | h1; exact Or.inl (hsub _ h1); exact Or.inr (hsub _ h1))

private lemma reach_cons_cases {α : Type} (u v : α) (es : List (α × α)) {x y : α}
    (h : Reach ((u, v) :: es) x y) :
    Reach es x y ∨ (Reach es x u ∧ Reach es v y) ∨ (Reach es x v ∧ Reach es u y) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hstep : Reach es b c ∨ (b = u ∧ c = v) ∨ (b = v ∧ c = u) := by
      rcases hbc with h1 | h1
      · rcases List.mem_cons.mp h1 with heq | hmem
        · right; left; exact Prod.mk.inj heq
        · left; exact Relation.ReflTransGen.single (Or.inl hmem)
      · rcases List.mem_cons.mp h1 with heq | hmem
        · right; right; have hp := Prod.mk.inj heq; exact ⟨hp.2, hp.1⟩
        · left; exact Relation.ReflTransGen.single (Or.inr hmem)
    rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
    · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (reach_trans es hxb hbc')
      · exact Or.inr (Or.inl ⟨hxb, reach_refl es c⟩)
      · exact Or.inr (Or.inr ⟨hxb, reach_refl es c⟩)
    · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨hxu, reach_trans es hvb hbc'⟩)
      · exact Or.inr (Or.inl ⟨hxu, reach_refl es c⟩)
      · exact Or.inl (reach_trans es hxu (reach_refl es _))
    · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨hxv, reach_trans es hub hbc'⟩)
      · exact Or.inl (reach_trans es hxv (reach_refl es _))
      · exact Or.inr (Or.inr ⟨hxv, reach_refl es c⟩)

private noncomputable def compOf {α : Type} [Fintype α] (es : List (α × α)) (x : α) : Finset α :=
  letI : DecidablePred (fun y => Reach es x y) := Classical.decPred _
  Finset.univ.filter (fun y => Reach es x y)

private lemma mem_compOf {α : Type} [Fintype α] (es : List (α × α)) (x y : α) :
    y ∈ compOf es x ↔ Reach es x y := by
  unfold compOf
  simp

private lemma compOf_eq_iff {α : Type} [Fintype α] (es : List (α × α)) (x y : α) :
    compOf es x = compOf es y ↔ Reach es x y := by
  constructor
  · intro heq
    have : y ∈ compOf es x := by rw [heq, mem_compOf]; exact reach_refl es y
    exact (mem_compOf es x y).mp this
  · intro hxy
    ext z
    rw [mem_compOf, mem_compOf]
    exact ⟨fun hxz => reach_trans es (reach_symm es hxy) hxz, fun hyz => reach_trans es hxy hyz⟩

private noncomputable def numComps {α : Type} [Fintype α] [DecidableEq α]
    (es : List (α × α)) : Nat :=
  (Finset.univ.image (compOf es)).card

private lemma numComps_nil {α : Type} [Fintype α] [DecidableEq α] :
    numComps ([] : List (α × α)) = Fintype.card α := by
  unfold numComps
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro x y hxy
    have h := (compOf_eq_iff [] x y).mp hxy
    cases h with
    | refl => rfl
    | tail _ hab => simp at hab

private lemma numComps_cons_le {α : Type} [Fintype α] [DecidableEq α]
    (u v : α) (es : List (α × α)) :
    numComps es ≤ numComps ((u, v) :: es) + 1 := by
  unfold numComps
  let Cold := Finset.univ.image (compOf es)
  let Cnew := Finset.univ.image (compOf ((u, v) :: es))
  let Kv := compOf es v
  have hKv_mem : Kv ∈ Cold := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  let f : Finset α → Finset α := fun A =>
    if h : ∃ x, compOf es x = A then compOf ((u, v) :: es) (Classical.choose h) else ∅
  have hf_eq : ∀ x, f (compOf es x) = compOf ((u, v) :: es) x := by
    intro x
    have hex : ∃ y, compOf es y = compOf es x := ⟨x, rfl⟩
    simp only [f, dif_pos hex]
    have hy : Reach es (Classical.choose hex) x :=
      (compOf_eq_iff es _ _).mp (Classical.choose_spec hex)
    exact (compOf_eq_iff _ _ _).mpr (reach_mono (fun e he => List.mem_cons_of_mem _ he) hy)
  have hf_maps : ∀ A ∈ Cold.erase Kv, f A ∈ Cnew := by
    intro A hA
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hA) with ⟨x, _, rfl⟩
    rw [hf_eq x]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hf_inj : Set.InjOn f (Cold.erase Kv : Set (Finset α)) := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hA) with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hB) with ⟨y, _, rfl⟩
    have hxv : ¬ Reach es x v := fun h =>
      (Finset.mem_erase.mp hA).1 ((compOf_eq_iff es x v).mpr h)
    have hyv : ¬ Reach es y v := fun h =>
      (Finset.mem_erase.mp hB).1 ((compOf_eq_iff es y v).mpr h)
    rw [hf_eq x, hf_eq y] at hAB
    have hxy := (compOf_eq_iff _ x y).mp hAB
    rcases reach_cons_cases u v es hxy with h1 | ⟨_, h2⟩ | ⟨h2, _⟩
    · exact (compOf_eq_iff es x y).mpr h1
    · exact False.elim (hyv (reach_symm es h2))
    · exact False.elim (hxv h2)
  have hcard_le : (Cold.erase Kv).card ≤ Cnew.card := by
    have h1 : ((Cold.erase Kv).image f).card = (Cold.erase Kv).card :=
      Finset.card_image_of_injOn hf_inj
    have h2 : (Cold.erase Kv).image f ⊆ Cnew := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      exact hf_maps A hA
    rw [← h1]
    exact Finset.card_le_card h2
  have herase : (Cold.erase Kv).card = Cold.card - 1 := Finset.card_erase_of_mem hKv_mem
  have hpos : 0 < Cold.card := Finset.card_pos.mpr ⟨Kv, hKv_mem⟩
  change Cold.card ≤ Cnew.card + 1
  omega

private lemma card_le_numComps_add_len {α : Type} [Fintype α] [DecidableEq α]
    (es : List (α × α)) :
    Fintype.card α ≤ numComps es + es.length := by
  induction es with
  | nil => simp [numComps_nil]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    have h1 := numComps_cons_le u v es
    simp only [List.length_cons]
    omega

private lemma comp_card_le_edges_add_one {α : Type} [Fintype α] [DecidableEq α]
    (es : List (α × α)) (x : α) :
    (compOf es x).card ≤ es.length + 1 := by
  let K := compOf es x
  have hsub : Finset.univ.image (compOf es) ⊆ insert K ((Finset.univ \ K).image (compOf es)) := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨y, _, rfl⟩
    by_cases hy : y ∈ K
    · have hxy : Reach es x y := (mem_compOf es x y).mp hy
      rw [(compOf_eq_iff es y x).mpr (reach_symm es hxy)]
      exact Finset.mem_insert_self K _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, rfl⟩)
  have hnum : numComps es ≤ 1 + (Finset.univ \ K).card := by
    unfold numComps
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le K ((Finset.univ \ K).image (compOf es))
    have h3 := Finset.card_image_le (s := Finset.univ \ K) (f := compOf es)
    omega
  have hsdiff : (Finset.univ \ K).card = Fintype.card α - K.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K), Finset.card_univ]
  have hKle : K.card ≤ Fintype.card α := Finset.card_le_univ K
  have hmain := card_le_numComps_add_len es
  change K.card ≤ es.length + 1
  omega

end GraphComps

section UpperBound

private def prefWire (n k : Nat) : Nat :=
  if k = 0 then 0 else 2 * n + (k - 1)

private def prefGates (n : Nat) : List Gate :=
  (List.range (n - 2)).map fun k => ⟨.or, [prefWire n k, 2 * (k + 1)]⟩

private def posGates (n cnt : Nat) : List Gate :=
  (List.range cnt).map fun idx => ⟨.or, [prefWire n idx, 2 * (idx + 1) + 1]⟩

private def buildCircuit (n : Nat) (requireOwn : Bool) : Circuit :=
  ⟨prefGates n ++ posGates n (if requireOwn then n - 1 else n - 2), 0⟩

private def buildM (n : Nat) (requireOwn : Bool) : Bool → Fin n → Finset (Fin n) :=
  fun _ i =>
    if i.val = n - 1 ∧ requireOwn = false then
      Finset.univ.filter (fun j : Fin n => j.val < i.val)
    else
      Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)

private lemma buildM_fits {n : Nat} (hn : 3 ≤ n) (requireOwn : Bool) :
    Fits (buildM n requireOwn) := by
  intro i z hne
  by_cases hlt : i.val < z.val
  · refine ⟨i, ?_, ?_, by simp [hne]⟩
    · have hi_lt : i.val ≠ n - 1 := by have := z.isLt; omega
      simp [buildM, hi_lt]
    · simp only [buildM]
      split_ifs
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt hlt⟩
  · have hgt : z.val < i.val := by
      have hne' : i.val ≠ z.val := fun e => hne (Fin.ext e)
      omega
    refine ⟨z, ?_, ?_, by simp [Ne.symm hne]⟩
    · simp only [buildM]
      split_ifs
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hgt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_lt hgt⟩
    · have hz_lt : z.val ≠ n - 1 := by have := i.isLt; omega
      simp [buildM, hz_lt]

private lemma buildCircuit_size (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) :
    (buildCircuit n requireOwn).size = if requireOwn then 2 * n - 3 else 2 * n - 4 := by
  unfold buildCircuit Circuit.size prefGates posGates
  cases requireOwn <;> simp <;> omega

private lemma buildCircuit_or2 (n : Nat) (requireOwn : Bool) :
    ∀ g ∈ (buildCircuit n requireOwn).gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  intro g hg
  simp only [buildCircuit, List.mem_append, prefGates, posGates, List.mem_map] at hg
  rcases hg with ⟨k, _, rfl⟩ | ⟨idx, _, rfl⟩ <;> simp

private lemma buildCircuit_gate_lo (n : Nat) (requireOwn : Bool) (j : Nat) (hj : j < n - 2) :
    gateAt (buildCircuit n requireOwn) j = ⟨.or, [prefWire n j, 2 * (j + 1)]⟩ := by
  have hjP : j < (prefGates n).length := by simp [prefGates]; omega
  unfold gateAt buildCircuit
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjP]
  simp [prefGates, hj]

private lemma buildCircuit_gate_hi (n : Nat) (requireOwn : Bool) (j : Nat)
    (hge : n - 2 ≤ j) (hj : j < (buildCircuit n requireOwn).gates.length) :
    gateAt (buildCircuit n requireOwn) j = ⟨.or, [prefWire n (j - (n - 2)), 2 * (j - (n - 2) + 1) + 1]⟩ := by
  have hlenP : (prefGates n).length = n - 2 := by simp [prefGates]
  have hidx : j - (n - 2) < if requireOwn then n - 1 else n - 2 := by
    simp only [buildCircuit, List.length_append, prefGates, posGates, List.length_map,
      List.length_range] at hj
    omega
  unfold gateAt buildCircuit
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  rw [hlenP]
  simp [posGates, hidx]

private lemma buildCircuit_readsBack (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) :
    ReadsBack (2 * n) (buildCircuit n requireOwn) := by
  intro j hj i hi
  by_cases h1 : j < n - 2
  · rw [buildCircuit_gate_lo n requireOwn j h1] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · unfold prefWire; split_ifs <;> omega
    · omega
  · rw [buildCircuit_gate_hi n requireOwn j (by omega) hj] at hi
    have hidx : j - (n - 2) < (if requireOwn then n - 1 else n - 2) := by
      simp only [buildCircuit, List.length_append, prefGates, posGates, List.length_map,
        List.length_range] at hj
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · unfold prefWire; split_ifs <;> omega
    · cases requireOwn <;> simp at hidx <;> omega

private lemma buildCircuit_pref_supp (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) :
    ∀ k ≤ n - 2, wireSupp n (buildCircuit n requireOwn) (prefWire n k) =
      Finset.univ.filter (fun l : Fin (2 * n) => ∃ j : Fin n, j.val ≤ k ∧ l.val = 2 * j.val) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [prefWire, ite_true]
    rw [wireSupp_input n (buildCircuit n requireOwn) ⟨0, by omega⟩]
    ext l
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨⟨0, by omega⟩, le_rfl, rfl⟩
    · rintro ⟨j, hj, hl⟩
      apply Fin.ext
      have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj
      dsimp only; omega
  | succ k ih =>
    intro hk
    have hkj : k < n - 2 := by omega
    have hj_lt : k < (buildCircuit n requireOwn).gates.length := by
      simp only [buildCircuit, List.length_append, prefGates, posGates, List.length_map,
        List.length_range]
      cases requireOwn <;> omega
    have hins : (gateAt (buildCircuit n requireOwn) k).inputs = [prefWire n k, 2 * (k + 1)] := by
      rw [buildCircuit_gate_lo n requireOwn k hkj]
    have hpw : prefWire n (k + 1) = 2 * n + k := by simp [prefWire]
    rw [hpw, wireSupp_gate_or2 (buildCircuit_readsBack n hn requireOwn) k hj_lt _ _ hins,
      ih (by omega), wireSupp_input n (buildCircuit n requireOwn) ⟨2 * (k + 1), by omega⟩]
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (⟨j, hj, hl⟩ | rfl)
      · exact ⟨j, by omega, hl⟩
      · exact ⟨⟨k + 1, by omega⟩, le_rfl, rfl⟩
    · rintro ⟨j, hj, hl⟩
      by_cases hle : j.val ≤ k
      · left; exact ⟨j, hle, hl⟩
      · right
        apply Fin.ext
        have hjeq : j.val = k + 1 := by omega
        dsimp only; omega

private lemma buildCircuit_makes (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) :
    Makes (buildM n requireOwn) (buildCircuit n requireOwn) := by
  let C := buildCircuit n requireOwn
  have hRB := buildCircuit_readsBack n hn requireOwn
  have hOr2 := buildCircuit_or2 n requireOwn
  refine ⟨hRB, hOr2, fun b i => ?_⟩
  by_cases hi0 : i.val = 0
  · refine ⟨1, by omega, fun l => ?_⟩
    rw [wires_eq_wireSupp (fun g hg => (hOr2 g hg).1) 1 l,
      wireSupp_input n C ⟨1, by omega⟩]
    simp only [Finset.mem_singleton]
    have hiff : l = ⟨1, by omega⟩ ↔ ∃ j ∈ buildM n requireOwn b i,
        l.val = 2 * j.val + (if j = i then 1 else 0) := by
      have hi_ne : i.val ≠ n - 1 := by omega
      constructor
      · rintro rfl
        refine ⟨i, ?_, by simp [hi0]⟩
        simp [buildM, hi_ne]
      · rintro ⟨j, hj, hl⟩
        simp only [buildM, hi_ne, false_and, ite_false, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        have hji : j = i := Fin.ext (by omega)
        subst hji
        apply Fin.ext
        simpa [hi0] using hl
    by_cases h : l = ⟨1, by omega⟩
    · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
    · have hn' : ¬ ∃ j ∈ buildM n requireOwn b i, l.val = 2 * j.val + (if j = i then 1 else 0) :=
        fun h2 => h (hiff.mpr h2)
      rw [decide_eq_false h, decide_eq_false hn']
  · by_cases hlast : i.val = n - 1 ∧ requireOwn = false
    · refine ⟨prefWire n (n - 2), ?_, fun l => ?_⟩
      · have hsz := buildCircuit_size n hn requireOwn
        have hne0 : n - 2 ≠ 0 := by omega
        simp only [prefWire, hne0, ite_false]
        rw [hlast.2] at hsz
        simp only [Bool.false_eq_true, ite_false] at hsz
        rw [hlast.2]
        omega
      · rw [wires_eq_wireSupp (fun g hg => (hOr2 g hg).1) _ l,
          buildCircuit_pref_supp n hn requireOwn (n - 2) le_rfl]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : (∃ j : Fin n, j.val ≤ n - 2 ∧ l.val = 2 * j.val) ↔
            ∃ j ∈ buildM n requireOwn b i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
          constructor
          · rintro ⟨j, hj, hl⟩
            have hji : j ≠ i := fun e => by rw [e] at hj; omega
            refine ⟨j, ?_, by simp [hji, hl]⟩
            simp only [buildM, hlast, and_self, ite_true, Finset.mem_filter, Finset.mem_univ,
              true_and]
            omega
          · rintro ⟨j, hj, hl⟩
            simp only [buildM, hlast, and_self, ite_true, Finset.mem_filter, Finset.mem_univ,
              true_and] at hj
            have hji : j ≠ i := fun e => by rw [e] at hj; omega
            refine ⟨j, by omega, by simpa [hji] using hl⟩
        by_cases h : ∃ j : Fin n, j.val ≤ n - 2 ∧ l.val = 2 * j.val
        · simp [h, hiff.mp h]
        · have hn' : ¬ ∃ j ∈ buildM n requireOwn b i, l.val = 2 * j.val + (if j = i then 1 else 0) :=
            fun h2 => h (hiff.mpr h2)
          simp [h, hn']
    · let idx := i.val - 1
      let gidx := (n - 2) + idx
      have hidx_lt : idx < if requireOwn then n - 1 else n - 2 := by
        have := i.isLt
        cases requireOwn
        · have : i.val ≠ n - 1 := fun e => hlast ⟨e, rfl⟩
          simp [idx]; omega
        · simp [idx]; omega
      have hgidx_lt : gidx < C.gates.length := by
        simp only [C, buildCircuit, List.length_append, prefGates, posGates, List.length_map,
          List.length_range, gidx]
        omega
      refine ⟨2 * n + gidx, by change 2 * n + gidx < 2 * n + C.gates.length; omega, fun l => ?_⟩
      have hins : (gateAt C gidx).inputs = [prefWire n idx, 2 * (idx + 1) + 1] := by
        rw [buildCircuit_gate_hi n requireOwn gidx (by omega) hgidx_lt]
        have hsub : gidx - (n - 2) = idx := by omega
        simp [hsub]
      rw [wires_eq_wireSupp (fun g hg => (hOr2 g hg).1) (2 * n + gidx) l,
        wireSupp_gate_or2 hRB gidx hgidx_lt _ _ hins,
        buildCircuit_pref_supp n hn requireOwn idx (by have := i.isLt; omega),
        wireSupp_input n C ⟨2 * (idx + 1) + 1, by have := i.isLt; omega⟩]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hiff : ((∃ j : Fin n, j.val ≤ idx ∧ l.val = 2 * j.val) ∨ l = ⟨2 * (idx + 1) + 1, by have := i.isLt; omega⟩) ↔
          ∃ j ∈ buildM n requireOwn b i, l.val = 2 * j.val + (if j = i then 1 else 0) := by
        constructor
        · rintro (⟨j, hj, hl⟩ | rfl)
          · have hji : j ≠ i := fun e => by rw [e] at hj; omega
            refine ⟨j, ?_, by simp [hji, hl]⟩
            simp only [buildM, hlast, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · refine ⟨i, ?_, by simp [idx]; omega⟩
            simp only [buildM, hlast, ite_false, Finset.mem_filter, Finset.mem_univ, true_and]
            exact le_rfl
        · rintro ⟨j, hj, hl⟩
          simp only [buildM, hlast, ite_false, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hji : j = i
          · right
            subst hji
            apply Fin.ext
            simp only [ite_true] at hl
            dsimp only [idx]; omega
          · left
            have hjne : j.val ≠ i.val := fun e => hji (Fin.ext e)
            refine ⟨j, by omega, by simpa [hji] using hl⟩
      by_cases h : (∃ j : Fin n, j.val ≤ idx ∧ l.val = 2 * j.val) ∨ l = ⟨2 * (idx + 1) + 1, by have := i.isLt; omega⟩
      · simp [h, hiff.mp h]
      · have hn' : ¬ ∃ j ∈ buildM n requireOwn b i, l.val = 2 * j.val + (if j = i then 1 else 0) :=
          fun h2 => h (hiff.mpr h2)
        simp [h, hn']

private lemma upper_bound (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) (s : Nat)
    (hs : (if requireOwn then 2 * n - 3 else 2 * n - 4) ≤ s) :
    ∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      Fits M ∧ Makes M C ∧ C.size ≤ s ∧ (requireOwn = true → ∀ b i, i ∈ M b i) := by
  refine ⟨buildM n requireOwn, buildCircuit n requireOwn, buildM_fits hn requireOwn,
    buildCircuit_makes n hn requireOwn, by rw [buildCircuit_size n hn requireOwn]; exact hs, ?_⟩
  intro hreq b i
  simp [buildM, hreq]

end UpperBound

section LowerBound

private lemma pair_union_bound {n : Nat} {α : Type} [DecidableEq α] (hn : 1 ≤ n)
    (p q : Fin n → α) (hpair : ∀ i z : Fin n, i ≠ z → q i = p z ∨ p i = q z) :
    (Finset.univ.image p ∪ Finset.univ.image q).card ≤ 3 := by
  by_cases hdiag : ∀ i : Fin n, p i = q i
  · let i0 : Fin n := ⟨0, by omega⟩
    have hsub : Finset.univ.image p ∪ Finset.univ.image q ⊆ {p i0} := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_singleton]
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_cases hi : i = i0
        · rw [hi]
        · rcases hpair i i0 hi with h1 | h1
          · rw [hdiag i, h1]
          · rw [h1, ← hdiag i0]
      · rw [← hdiag i]
        by_cases hi : i = i0
        · rw [hi]
        · rcases hpair i i0 hi with h1 | h1
          · rw [hdiag i, h1]
          · rw [h1, ← hdiag i0]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · push Not at hdiag
    rcases hdiag with ⟨i0, hne_ab⟩
    let a := p i0
    let b := q i0
    by_cases hall : ∀ z : Fin n, (p z = a ∨ p z = b) ∧ (q z = a ∨ q z = b)
    · have hsub : Finset.univ.image p ∪ Finset.univ.image q ⊆ {a, b} := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · exact (hall z).1
        · exact (hall z).2
      exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
    · push Not at hall
      rcases hall with ⟨z1, hz1⟩
      have hz1_ne : z1 ≠ i0 := by
        intro h; subst h
        exact (hz1 (Or.inl rfl)).2 rfl
      by_cases hpz : p z1 ≠ a ∧ p z1 ≠ b
      · let c := p z1
        have hqz1 : q z1 = a := by
          rcases hpair i0 z1 (Ne.symm hz1_ne) with h1 | h1
          · exact False.elim (hpz.2 h1.symm)
          · exact h1.symm
        have hsub : Finset.univ.image p ∪ Finset.univ.image q ⊆ {a, b, c} := by
          have hmem : ∀ w : Fin n, p w ∈ ({a, b, c} : Finset α) ∧ q w ∈ ({a, b, c} : Finset α) := by
            intro w
            by_cases hw0 : w = i0
            · subst hw0; simp [a, b]
            · by_cases hw1 : w = z1
              · subst hw1; simp [c, hqz1]
              · have h1 := hpair w i0 hw0
                have h2 := hpair w z1 hw1
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases h1 with hqw | hpw <;> rcases h2 with hqw2 | hpw2
                · exfalso; exact hpz.1 (hqw2.symm.trans hqw)
                · exact ⟨Or.inl (hpw2.trans hqz1), Or.inl hqw⟩
                · exact ⟨Or.inr (Or.inl hpw), Or.inr (Or.inr hqw2)⟩
                · exfalso; exact hne_ab ((hpw2.trans hqz1).symm.trans hpw)
          intro x hx
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · exact (hmem w).1
          · exact (hmem w).2
        have hcard3 : ({a, b, c} : Finset α).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
        exact le_trans (Finset.card_le_card hsub) hcard3
      · have hqz : q z1 ≠ a ∧ q z1 ≠ b := by
          by_cases h1 : p z1 = a ∨ p z1 = b
          · exact hz1 h1
          · exfalso; exact hpz ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr e)⟩
        let c := q z1
        have hpz1 : p z1 = b := by
          rcases hpair z1 i0 hz1_ne with h1 | h1
          · exact False.elim (hqz.1 h1)
          · exact h1
        have hsub : Finset.univ.image p ∪ Finset.univ.image q ⊆ {a, b, c} := by
          have hmem : ∀ w : Fin n, p w ∈ ({a, b, c} : Finset α) ∧ q w ∈ ({a, b, c} : Finset α) := by
            intro w
            by_cases hw0 : w = i0
            · subst hw0; simp [a, b]
            · by_cases hw1 : w = z1
              · subst hw1; simp [c, hpz1]
              · have h1 := hpair w i0 hw0
                have h2 := hpair w z1 hw1
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases h1 with hqw | hpw <;> rcases h2 with hqw2 | hpw2
                · exfalso; exact hne_ab (hqw.symm.trans (hqw2.trans hpz1))
                · exact ⟨Or.inr (Or.inr hpw2), Or.inl hqw⟩
                · exact ⟨Or.inr (Or.inl hpw), Or.inr (Or.inl (hqw2.trans hpz1))⟩
                · exfalso; exact hqz.2 (hpw2.symm.trans hpw)
          intro x hx
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · exact (hmem w).1
          · exact (hmem w).2
        have hcard3 : ({a, b, c} : Finset α).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
        exact le_trans (Finset.card_le_card hsub) hcard3

private lemma fits_iff {n : Nat} {M : Bool → Fin n → Finset (Fin n)} (hF : Fits M)
    {i z : Fin n} (hne : i ≠ z) :
    (i ∈ M false i ∧ i ∈ M true z) ∨ (z ∈ M false i ∧ z ∈ M true z) := by
  rcases hF i z hne with ⟨j, hj1, hj2, hiff⟩
  by_cases hji : j = i
  · subst hji; exact Or.inl ⟨hj1, hj2⟩
  · have hjz : j = z := by
      by_contra hne_z
      exact hji (hiff.mpr hne_z)
    subst hjz; exact Or.inr ⟨hj1, hj2⟩

private lemma wire_targetSupp {n : Nat} {M : Bool → Fin n → Finset (Fin n)} {C : Circuit}
    (hM : Makes M C) (b : Bool) (i : Fin n) :
    ∃ w < 2 * n + C.size, wireSupp n C w = targetSupp M b i := by
  rcases hM.2.2 b i with ⟨w, hw, hval⟩
  refine ⟨w, hw, ?_⟩
  ext l
  have h1 := hval l
  rw [wires_eq_wireSupp (fun g hg => (hM.2.1 g hg).1) w l] at h1
  simp only [targetSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hl
    rw [decide_eq_true hl] at h1
    exact of_decide_eq_true h1.symm
  · intro hl
    rw [decide_eq_true hl] at h1
    exact of_decide_eq_true h1

private lemma targetSupp_pos_mem {n : Nat} {M : Bool → Fin n → Finset (Fin n)}
    (b : Bool) (i j : Fin n) :
    (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) ∈ targetSupp M b i ↔ j = i ∧ i ∈ M b i := by
  simp only [targetSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hval⟩
    by_cases hki : k = i
    · subst hki
      simp only [ite_true] at hval
      have hjk : j = k := Fin.ext (by omega)
      exact ⟨hjk, hk⟩
    · simp only [hki, ite_false] at hval
      omega
  · rintro ⟨rfl, hi⟩
    exact ⟨j, hi, by simp⟩

private lemma targetSupp_neg_mem {n : Nat} {M : Bool → Fin n → Finset (Fin n)}
    (b : Bool) (i j : Fin n) :
    (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ targetSupp M b i ↔ j ≠ i ∧ j ∈ M b i := by
  simp only [targetSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hval⟩
    by_cases hki : k = i
    · subst hki
      simp only [ite_true] at hval
      omega
    · simp only [hki, ite_false] at hval
      have hjk : j = k := Fin.ext (by omega)
      subst hjk
      exact ⟨hki, hk⟩
  · rintro ⟨hne, hj⟩
    exact ⟨j, hj, by simp [hne]⟩

private noncomputable def gateEdge {n : Nat} (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.gates.length) : Fin (2 * n) × Fin (2 * n) :=
  let g := gateAt C j
  have hg_mem : g ∈ C.gates := by
    simp only [g, gateAt, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have h2 := List.length_eq_two.mp (hOr2 g hg_mem).2
  let u := Classical.choose h2
  let v := Classical.choose (Classical.choose_spec h2)
  have hins : g.inputs = [u, v] := Classical.choose_spec (Classical.choose_spec h2)
  have hu : u < 2 * n + j := hRB j hj u (by rw [hins]; simp)
  have hv : v < 2 * n + j := hRB j hj v (by rw [hins]; simp)
  (Classical.choose (wireSupp_nonempty hRB hOr2 u (by simp [Circuit.size]; omega)),
   Classical.choose (wireSupp_nonempty hRB hOr2 v (by simp [Circuit.size]; omega)))

private lemma gateEdge_mem {n : Nat} (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.gates.length) (u v : Nat) (hins : (gateAt C j).inputs = [u, v]) :
    (gateEdge C hRB hOr2 j hj).1 ∈ wireSupp n C u ∧
    (gateEdge C hRB hOr2 j hj).2 ∈ wireSupp n C v := by
  unfold gateEdge
  dsimp only
  set h2 := List.length_eq_two.mp (hOr2 (gateAt C j) (by simp only [gateAt, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)).2
  have hins' : (gateAt C j).inputs = [Classical.choose h2, Classical.choose (Classical.choose_spec h2)] :=
    Classical.choose_spec (Classical.choose_spec h2)
  have hpeq : [u, v] = [Classical.choose h2, Classical.choose (Classical.choose_spec h2)] :=
    hins.symm.trans hins'
  have hu : u = Classical.choose h2 := (List.cons.inj hpeq).1
  have hv : v = Classical.choose (Classical.choose_spec h2) :=
    (List.cons.inj (List.cons.inj hpeq).2).1
  rw [hu, hv]
  exact ⟨Classical.choose_spec _, Classical.choose_spec _⟩

private lemma lower_bound_all_own {n : Nat} (hn : 3 ≤ n)
    {M : Bool → Fin n → Finset (Fin n)} {C : Circuit}
    (hF : Fits M) (hM : Makes M C) (hOwn : ∀ b i, i ∈ M b i) :
    2 * n - 3 ≤ C.size := by
  have hRB := hM.1
  have hOr2 := hM.2.1
  let es : List (Fin (2 * n) × Fin (2 * n)) :=
    (List.finRange C.gates.length).map (fun j => gateEdge C hRB hOr2 j.val j.isLt)
  have hes_len : es.length = C.size := by simp [es, Circuit.size]
  have hsupp_conn : ∀ w < 2 * n + C.size, ∀ x y, x ∈ wireSupp n C w → y ∈ wireSupp n C w →
      Reach es x y := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw x y hx hy
      by_cases hlt : w < 2 * n
      · rw [wireSupp_input n C ⟨w, hlt⟩] at hx hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact reach_refl es _
      · set j := w - 2 * n
        have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
        have hw_eq : w = 2 * n + j := by omega
        have hg_mem : gateAt C j ∈ C.gates := by
          simp only [gateAt, List.getD_eq_getElem _ _ hj]
          exact List.getElem_mem hj
        rcases List.length_eq_two.mp (hOr2 _ hg_mem).2 with ⟨u, v, hins⟩
        have hu : u < 2 * n + j := hRB j hj u (by rw [hins]; simp)
        have hv : v < 2 * n + j := hRB j hj v (by rw [hins]; simp)
        rw [hw_eq, wireSupp_gate_or2 hRB j hj u v hins] at hx hy
        have hedge_mem : gateEdge C hRB hOr2 j hj ∈ es :=
          List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
        have hge := gateEdge_mem C hRB hOr2 j hj u v hins
        have hxy_edge : Reach es (gateEdge C hRB hOr2 j hj).1 (gateEdge C hRB hOr2 j hj).2 :=
          Relation.ReflTransGen.single (Or.inl hedge_mem)
        rcases Finset.mem_union.mp hx with hxu | hxv <;> rcases Finset.mem_union.mp hy with hyu | hyv
        · exact ih u (by omega) (by omega) x y hxu hyu
        · exact reach_trans es (ih u (by omega) (by omega) x _ hxu hge.1)
            (reach_trans es hxy_edge (ih v (by omega) (by omega) _ y hge.2 hyv))
        · exact reach_trans es (ih v (by omega) (by omega) x _ hxv hge.2)
            (reach_trans es (reach_symm es hxy_edge) (ih u (by omega) (by omega) _ y hge.1 hyu))
        · exact ih v (by omega) (by omega) x y hxv hyv
  let p : Fin n → Finset (Fin (2 * n)) := fun i => compOf es ⟨2 * i.val + 1, by omega⟩
  let q : Fin n → Finset (Fin (2 * n)) := fun i => compOf es ⟨2 * i.val, by omega⟩
  have hpair : ∀ i z : Fin n, i ≠ z → q i = p z ∨ p i = q z := by
    intro i z hne
    rcases fits_iff hF hne with ⟨_, hiz⟩ | ⟨hzi, _⟩
    · left
      rcases wire_targetSupp hM true z with ⟨w, hw, hsupp⟩
      have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C w := by
        rw [hsupp, targetSupp_neg_mem]; exact ⟨hne, hiz⟩
      have h2 : (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C w := by
        rw [hsupp, targetSupp_pos_mem]; exact ⟨rfl, hOwn true z⟩
      exact (compOf_eq_iff es _ _).mpr (hsupp_conn w hw _ _ h1 h2)
    · right
      rcases wire_targetSupp hM false i with ⟨w, hw, hsupp⟩
      have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C w := by
        rw [hsupp, targetSupp_pos_mem]; exact ⟨rfl, hOwn false i⟩
      have h2 : (⟨2 * z.val, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C w := by
        rw [hsupp, targetSupp_neg_mem]; exact ⟨Ne.symm hne, hzi⟩
      exact (compOf_eq_iff es _ _).mpr (hsupp_conn w hw _ _ h1 h2)
  have h3 : (Finset.univ.image p ∪ Finset.univ.image q).card ≤ 3 :=
    pair_union_bound (by omega) p q hpair
  have hnum : numComps es ≤ 3 := by
    unfold numComps
    have hsub : Finset.univ.image (compOf es) ⊆ Finset.univ.image p ∪ Finset.univ.image q := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨l, _, rfl⟩
      by_cases hev : l.val % 2 = 0
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨⟨l.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [q]
        congr 1
        apply Fin.ext
        dsimp only; omega
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨l.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [p]
        congr 1
        apply Fin.ext
        dsimp only; omega
    exact le_trans (Finset.card_le_card hsub) h3
  have hcard := card_le_numComps_add_len es
  rw [Fintype.card_fin, hes_len] at hcard
  omega

private lemma lower_bound_has_neg {n : Nat} (hn : 3 ≤ n)
    {M : Bool → Fin n → Finset (Fin n)} {C : Circuit}
    (hF : Fits M) (hM : Makes M C) (hNegEx : ∃ b i, i ∉ M b i) :
    2 * n - 4 ≤ C.size := by
  have hRB := hM.1
  have hOr2 := hM.2.1
  let isNegWire : Nat → Prop := fun w => ∀ l ∈ wireSupp n C w, l.val % 2 = 0
  letI : DecidablePred isNegWire := Classical.decPred _
  let Gneg : Finset Nat := (Finset.range C.size).filter (fun j => isNegWire (2 * n + j))
  let Gpos : Finset Nat := (Finset.range C.size).filter (fun j => ¬ isNegWire (2 * n + j))
  have hpart : Gneg.card + Gpos.card = C.size := by
    have hd : Disjoint Gneg Gpos := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : Gneg ∪ Gpos = Finset.range C.size := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Gneg, Gpos]
      by_cases h : isNegWire (2 * n + j) <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]
  let NegLab : Finset (Fin n) := Finset.univ.filter (fun i => i ∉ M false i ∨ i ∉ M true i)
  have hNegLab_ne : NegLab.Nonempty := by
    rcases hNegEx with ⟨b, i, hi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    cases b
    · exact Or.inl hi
    · exact Or.inr hi
  have hNegGate : ∀ i ∈ NegLab, ∃ j ∈ Gneg,
      wireSupp n C (2 * n + j) = Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * i.val) := by
    intro i hi
    have hcases := (Finset.mem_filter.mp hi).2
    have hex_b : ∃ b : Bool, i ∉ M b i := by
      rcases hcases with h1 | h1
      · exact ⟨false, h1⟩
      · exact ⟨true, h1⟩
    rcases hex_b with ⟨b, hnot⟩
    have hM_eq : ∀ z : Fin n, z ≠ i → z ∈ M b i := by
      intro z hzne
      cases b with
      | false =>
        rcases fits_iff hF (Ne.symm hzne) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hnot h1)
        · exact h1
      | true =>
        rcases fits_iff hF hzne with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact h1
        · exact False.elim (hnot h1)
    rcases wire_targetSupp hM b i with ⟨w, hw, hsupp⟩
    have hsupp_eq : wireSupp n C w =
        Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * i.val) := by
      rw [hsupp]
      ext l
      simp only [targetSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hl⟩
        have hji : j ≠ i := fun e => hnot (e ▸ hj)
        simp only [hji, ite_false] at hl
        have hjne : j.val ≠ i.val := fun e => hji (Fin.ext e)
        omega
      · rintro ⟨hev, hne⟩
        let j : Fin n := ⟨l.val / 2, by omega⟩
        have hji : j ≠ i := fun e => hne (by have := congrArg Fin.val e; dsimp [j] at this; omega)
        refine ⟨j, hM_eq j hji, ?_⟩
        simp only [hji, ite_false, j]
        omega
    have hcard_ge2 : 2 ≤ (wireSupp n C w).card := by
      rw [hsupp_eq]
      have hcard_eq : (Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * i.val)).card = n - 1 := by
        let f : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val, by omega⟩
        have himg : (Finset.univ.erase i).image f =
            Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * i.val) := by
          ext l
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and, f]
          constructor
          · rintro ⟨j, hji, rfl⟩
            have hjne : j.val ≠ i.val := fun e => hji (Fin.ext e)
            dsimp only; omega
          · rintro ⟨hev, hne⟩
            refine ⟨⟨l.val / 2, by omega⟩, fun e => hne (by have := congrArg Fin.val e; dsimp only at this; omega), ?_⟩
            apply Fin.ext; dsimp only; omega
        rw [← himg, Finset.card_image_of_injective]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        · intro x y hxy; apply Fin.ext; have := congrArg Fin.val hxy; dsimp only [f] at this; omega
      omega
    have hw_ge : 2 * n ≤ w := by
      by_contra hlt
      have hlt' : w < 2 * n := by omega
      rw [wireSupp_input n C ⟨w, hlt'⟩, Finset.card_singleton] at hcard_ge2
      omega
    let j := w - 2 * n
    have hj_lt : j < C.size := by omega
    have hw_eq : 2 * n + j = w := by omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, hw_eq.symm ▸ hsupp_eq⟩
    intro l hl
    rw [hw_eq, hsupp_eq] at hl
    exact (Finset.mem_filter.mp hl).2.1
  let pickG : (i : Fin n) → i ∈ NegLab → Nat := fun i hi => Classical.choose (hNegGate i hi)
  have hpickG_mem : ∀ i hi, pickG i hi ∈ Gneg := fun i hi => (Classical.choose_spec (hNegGate i hi)).1
  have hpickG_supp : ∀ i hi, wireSupp n C (2 * n + pickG i hi) =
      Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * i.val) :=
    fun i hi => (Classical.choose_spec (hNegGate i hi)).2
  let roots : Finset Nat := NegLab.attach.image (fun x => pickG x.1 x.2)
  have hroots_sub : roots ⊆ Gneg := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨⟨i, hi⟩, _, rfl⟩
    exact hpickG_mem i hi
  have hroots_card : roots.card = NegLab.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      apply Subtype.ext
      have hs := (hpickG_supp x.1 x.2).symm.trans ((congrArg (fun g => wireSupp n C (2 * n + g)) hxy).trans (hpickG_supp y.1 y.2))
      by_contra hne
      have hmem : (⟨2 * y.val.val, by omega⟩ : Fin (2 * n)) ∈
          Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * x.1.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne' : y.1.val ≠ x.1.val := fun e => hne (Fin.ext e.symm)
        omega
      rw [hs] at hmem
      simp at hmem
  have hroots_ne : roots.Nonempty := by
    rcases hNegLab_ne with ⟨i, hi⟩
    exact ⟨pickG i hi, Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩⟩
  let gStar := roots.min' hroots_ne
  have hgStar_mem : gStar ∈ roots := Finset.min'_mem roots hroots_ne
  have hgStar_le : ∀ g ∈ roots, gStar ≤ g := fun g hg => Finset.min'_le roots g hg
  let GnegLo : Finset Nat := Gneg.filter (fun j => j ≤ gStar)
  have hGnegLo_card : n - 2 ≤ GnegLo.card := by
    let esLo : List (Fin (2 * n) × Fin (2 * n)) :=
      GnegLo.toList.attach.map (fun ⟨j, hj⟩ =>
        have hj_lt : j < C.gates.length := by
          have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).1
          exact Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        gateEdge C hRB hOr2 j hj_lt)
    have hesLo_len : esLo.length = GnegLo.card := by
      simp [esLo, Finset.length_toList]
    have hneg_conn : ∀ w ≤ 2 * n + gStar, isNegWire w →
        ∀ x y, x ∈ wireSupp n C w → y ∈ wireSupp n C w → Reach esLo x y := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw hnw x y hx hy
        by_cases hlt : w < 2 * n
        · rw [wireSupp_input n C ⟨w, hlt⟩] at hx hy
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          exact reach_refl esLo _
        · set j := w - 2 * n
          have hj_le : j ≤ gStar := by omega
          have hgStar_lt : gStar < C.size := Finset.mem_range.mp (Finset.mem_filter.mp (hroots_sub hgStar_mem)).1
          have hj_lt : j < C.gates.length := by simp [Circuit.size] at hgStar_lt; omega
          have hw_eq : w = 2 * n + j := by omega
          have hg_mem : gateAt C j ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem _ _ hj_lt]
            exact List.getElem_mem hj_lt
          rcases List.length_eq_two.mp (hOr2 _ hg_mem).2 with ⟨u, v, hins⟩
          have hu : u < 2 * n + j := hRB j hj_lt u (by rw [hins]; simp)
          have hv : v < 2 * n + j := hRB j hj_lt v (by rw [hins]; simp)
          have hsupp_eq := wireSupp_gate_or2 hRB j hj_lt u v hins
          have hnw_u : isNegWire u := fun l hl => hnw l (by rw [hw_eq, hsupp_eq]; exact Finset.mem_union_left _ hl)
          have hnw_v : isNegWire v := fun l hl => hnw l (by rw [hw_eq, hsupp_eq]; exact Finset.mem_union_right _ hl)
          have hj_in_lo : j ∈ GnegLo := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [Circuit.size] using hj_lt), ?_⟩, hj_le⟩
            simpa [hw_eq] using hnw
          have hedge_mem : gateEdge C hRB hOr2 j hj_lt ∈ esLo := by
            apply List.mem_map.mpr
            refine ⟨⟨j, Finset.mem_toList.mpr hj_in_lo⟩, List.mem_attach _ _, rfl⟩
          have hge := gateEdge_mem C hRB hOr2 j hj_lt u v hins
          have hxy_edge : Reach esLo (gateEdge C hRB hOr2 j hj_lt).1 (gateEdge C hRB hOr2 j hj_lt).2 :=
            Relation.ReflTransGen.single (Or.inl hedge_mem)
          rw [hw_eq, hsupp_eq] at hx hy
          rcases Finset.mem_union.mp hx with hxu | hxv <;> rcases Finset.mem_union.mp hy with hyu | hyv
          · exact ih u (by omega) (by omega) hnw_u x y hxu hyu
          · exact reach_trans esLo (ih u (by omega) (by omega) hnw_u x _ hxu hge.1)
              (reach_trans esLo hxy_edge (ih v (by omega) (by omega) hnw_v _ y hge.2 hyv))
          · exact reach_trans esLo (ih v (by omega) (by omega) hnw_v x _ hxv hge.2)
              (reach_trans esLo (reach_symm esLo hxy_edge) (ih u (by omega) (by omega) hnw_u _ y hge.1 hyu))
          · exact ih v (by omega) (by omega) hnw_v x y hxv hyv
    rcases Finset.mem_image.mp hgStar_mem with ⟨⟨iStar, hiStar⟩, _, hgStar_eq⟩
    have hsupp_star := hpickG_supp iStar hiStar
    rw [hgStar_eq] at hsupp_star
    have hnw_star : isNegWire (2 * n + gStar) := (Finset.mem_filter.mp (hroots_sub hgStar_mem)).2
    have hcard_star : (wireSupp n C (2 * n + gStar)).card = n - 1 := by
      rw [hsupp_star]
      let f : Fin n → Fin (2 * n) := fun j => ⟨2 * j.val, by omega⟩
      have himg : (Finset.univ.erase iStar).image f =
          Finset.univ.filter (fun l : Fin (2 * n) => l.val % 2 = 0 ∧ l.val ≠ 2 * iStar.val) := by
        ext l
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and, f]
        constructor
        · rintro ⟨j, hji, rfl⟩
          have hjne : j.val ≠ iStar.val := fun e => hji (Fin.ext e)
          dsimp only; omega
        · rintro ⟨hev, hne⟩
          refine ⟨⟨l.val / 2, by omega⟩, fun e => hne (by have := congrArg Fin.val e; dsimp only at this; omega), ?_⟩
          apply Fin.ext; dsimp only; omega
      rw [← himg, Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ, Fintype.card_fin]
      · intro x y hxy; apply Fin.ext; have := congrArg Fin.val hxy; dsimp only [f] at this; omega
    have hne_star : (wireSupp n C (2 * n + gStar)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne_star with ⟨x0, hx0⟩
    have hsub_comp : wireSupp n C (2 * n + gStar) ⊆ compOf esLo x0 := by
      intro y hy
      exact (mem_compOf esLo x0 y).mpr (hneg_conn (2 * n + gStar) le_rfl hnw_star x0 y hx0 hy)
    have h1 := Finset.card_le_card hsub_comp
    have h2 := comp_card_le_edges_add_one esLo x0
    rw [hcard_star] at h1
    rw [hesLo_len] at h2
    omega
  have hGneg_card : (n - 2) + (NegLab.card - 1) ≤ Gneg.card := by
    have hdisj : Disjoint GnegLo (roots.erase gStar) := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have hle : g ≤ gStar := (Finset.mem_filter.mp hg1).2
      have hne : g ≠ gStar := (Finset.mem_erase.mp hg2).1
      have hge : gStar ≤ g := hgStar_le g (Finset.mem_of_mem_erase hg2)
      omega
    have hsub : GnegLo ∪ roots.erase gStar ⊆ Gneg := by
      apply Finset.union_subset
      · exact Finset.filter_subset _ _
      · exact Finset.Subset.trans (Finset.erase_subset _ _) hroots_sub
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hgStar_mem, hroots_card] at h1
    omega
  let Rem : Finset (Fin n) := Finset.univ \ NegLab
  have hRem_card : Rem.card = n - NegLab.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ NegLab), Finset.card_univ, Fintype.card_fin]
  let NeedPos : Finset (Fin n) := Rem.filter (fun i =>
    ∃ j ∈ Gpos, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C (2 * n + j) ∧
      ∀ k : Fin n, (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C (2 * n + j) → k = i)
  have hNoPos_le1 : (Rem \ NeedPos).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i1 hi1 i2 hi2
    by_contra hne
    have hbare : ∀ i ∈ Rem \ NeedPos, M false i = {i} ∧ M true i = {i} := by
      intro i hi
      have hiRem : i ∈ Rem := (Finset.mem_sdiff.mp hi).1
      have hiNot : i ∉ NeedPos := (Finset.mem_sdiff.mp hi).2
      have hiOwn : i ∈ M false i ∧ i ∈ M true i := by
        have hnotNeg : i ∉ NegLab := (Finset.mem_sdiff.mp hiRem).2
        simp only [NegLab, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hnotNeg
        exact hnotNeg
      have hsingle : ∀ b : Bool, M b i = {i} := by
        intro b
        rcases wire_targetSupp hM b i with ⟨w, hw, hsupp⟩
        by_cases hlt : w < 2 * n
        · rw [wireSupp_input n C ⟨w, hlt⟩] at hsupp
          ext j
          simp only [Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hji
            have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ targetSupp M b i :=
              (targetSupp_neg_mem b i j).mpr ⟨hji, hj⟩
            have h2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ targetSupp M b i :=
              (targetSupp_pos_mem b i i).mpr ⟨rfl, by cases b; exact hiOwn.1; exact hiOwn.2⟩
            rw [← hsupp] at h1 h2
            have he1 := Finset.mem_singleton.mp h1
            have he2 := Finset.mem_singleton.mp h2
            have hval : (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)).val :=
              congrArg Fin.val (he1.trans he2.symm)
            simp at hval; omega
          · rintro rfl; cases b; exact hiOwn.1; exact hiOwn.2
        · exfalso
          apply hiNot
          refine Finset.mem_filter.mpr ⟨hiRem, w - 2 * n, ?_, ?_, ?_⟩
          · have hweq : 2 * n + (w - 2 * n) = w := by omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            intro hneg
            have hpos : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C (2 * n + (w - 2 * n)) := by
              rw [hweq, hsupp, targetSupp_pos_mem]
              exact ⟨rfl, by cases b; exact hiOwn.1; exact hiOwn.2⟩
            have hmod := hneg _ hpos
            simp at hmod
          · have hweq : 2 * n + (w - 2 * n) = w := by omega
            rw [hweq, hsupp, targetSupp_pos_mem]
            exact ⟨rfl, by cases b; exact hiOwn.1; exact hiOwn.2⟩
          · intro k hk
            have hweq : 2 * n + (w - 2 * n) = w := by omega
            rw [hweq, hsupp, targetSupp_pos_mem] at hk
            exact hk.1
      exact ⟨hsingle false, hsingle true⟩
    have hb1 := hbare i1 hi1
    have hb2 := hbare i2 hi2
    rcases fits_iff hF hne with ⟨_, hmem⟩ | ⟨hmem, _⟩
    · rw [hb2.2, Finset.mem_singleton] at hmem; exact hne hmem
    · rw [hb1.1, Finset.mem_singleton] at hmem; exact hne hmem.symm
  have hNeedPos_le : NeedPos.card ≤ Gpos.card := by
    let gOf : (i : Fin n) → i ∈ NeedPos → Nat := fun i hi =>
      Classical.choose (Finset.mem_filter.mp hi).2
    have hgOf_mem : ∀ i hi, gOf i hi ∈ Gpos := fun i hi =>
      (Classical.choose_spec (Finset.mem_filter.mp hi).2).1
    have hgOf_pos : ∀ i hi, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C (2 * n + gOf i hi) :=
      fun i hi => (Classical.choose_spec (Finset.mem_filter.mp hi).2).2.1
    have hgOf_uniq : ∀ i hi k, (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp n C (2 * n + gOf i hi) → k = i :=
      fun i hi => (Classical.choose_spec (Finset.mem_filter.mp hi).2).2.2
    have hsub : NeedPos.attach.image (fun x => gOf x.1 x.2) ⊆ Gpos := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩
      exact hgOf_mem x.1 x.2
    have hinj : Function.Injective (fun x : {i // i ∈ NeedPos} => gOf x.1 x.2) := by
      intro x y hxy
      dsimp only at hxy
      apply Subtype.ext
      have h1 := hgOf_pos x.1 x.2
      rw [hxy] at h1
      exact hgOf_uniq y.1 y.2 x.1 h1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach] at h1
    exact h1
  have hNeed_sub : NeedPos ⊆ Rem := Finset.filter_subset _ _
  have hRem_split : (Rem \ NeedPos).card + NeedPos.card = Rem.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNeed_sub]
    have := Finset.card_le_card hNeed_sub
    omega
  have hNegPos : 1 ≤ NegLab.card := Finset.card_pos.mpr hNegLab_ne
  have hNegLe : NegLab.card ≤ n := by
    have := Finset.card_le_univ NegLab
    rwa [Fintype.card_fin] at this
  omega

private lemma lower_bound (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) (s : Nat)
    (h : ∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      Fits M ∧ Makes M C ∧ C.size ≤ s ∧ (requireOwn = true → ∀ b i, i ∈ M b i)) :
    (if requireOwn then 2 * n - 3 else 2 * n - 4) ≤ s := by
  rcases h with ⟨M, C, hF, hM, hsz, hreq⟩
  cases requireOwn with
  | true =>
    simp only [ite_true]
    exact le_trans (lower_bound_all_own hn hF hM (hreq rfl)) hsz
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hall : ∀ b i, i ∈ M b i
    · have h1 := lower_bound_all_own hn hF hM hall
      omega
    · push Not at hall
      rcases hall with ⟨b, i, hi⟩
      exact le_trans (lower_bound_has_neg hn hF hM ⟨b, i, hi⟩) hsz

end LowerBound

private theorem main_thm (n : Nat) (hn : 3 ≤ n) (requireOwn : Bool) (s : Nat) :
    (∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      Fits M ∧ Makes M C ∧ C.size ≤ s ∧ (requireOwn = true → ∀ b i, i ∈ M b i)) ↔
      (if requireOwn then 2 * n - 3 else 2 * n - 4) ≤ s :=
  ⟨lower_bound n hn requireOwn s, upper_bound n hn requireOwn s⟩

end PEqualNP.Outside.L_lib_1805

theorem PEqualNP.Outside.L_lib_1805 : (∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  ∀ (requireOwn : Bool) (s : Nat),
  (∃ M C, fits M ∧ makes M C ∧ C.size ≤ s ∧
    (requireOwn = true → ∀ b i, i ∈ M b i)) ↔
    (if requireOwn then 2*n-3 else 2*n-4) ≤ s) := by
  intro n hn fits makes requireOwn s
  exact PEqualNP.Outside.L_lib_1805.main_thm n hn requireOwn s
