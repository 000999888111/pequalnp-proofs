import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53193_aux

noncomputable section

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W (n : Nat) := Finset (Fin n)
abbrev Edge (n : Nat) := Fin n × Fin n
abbrev F (n : Nat) := (Fin n → Bool) → Bool
abbrev pos {n : Nat} (i : Fin n) : F n := fun x => x i
abbrev negF {n : Nat} (i : Fin n) : F n := fun x => !(x i)
abbrev eqBit {n : Nat} (e : Edge n) : F n := fun x => x e.1 == x e.2
abbrev xorBit {n : Nat} (e : Edge n) : F n := fun x => !(x e.1 == x e.2)
abbrev zz {n : Nat} (e : Edge n) : F n := fun x => !(x e.1) && !(x e.2)
abbrev oz {n : Nat} (e : Edge n) : F n := fun x => x e.1 && !(x e.2)
abbrev zo {n : Nat} (e : Edge n) : F n := fun x => !(x e.1) && x e.2

abbrev rawF {n : Nat} (E : Finset (Edge n)) : Finset (F n) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image pos ∪ E.image eqBit ∪ E.image xorBit

abbrev targetF {n : Nat} (E : Finset (Edge n)) : Finset (F n) :=
  Finset.univ.image negF ∪ E.image zz ∪ E.image oz ∪ E.image zo

abbrev asWord {n : Nat} (f : F n) (u : W n) : Bool := f (fun i => decide (i ∈ u))
abbrev block {n c : Nat} (color : Fin n → Fin c) (j : Fin c) : W n :=
  Finset.univ.filter (fun i => color i = j)

abbrev tr {n : Nat} (A : Finset (W n)) (f : W n → Bool) : A → Bool := fun x => f x.val

private lemma edge_same_color {n c : Nat} {E : Finset (Edge n)} {color : Fin n → Fin c}
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Edge n} (he : e ∈ E) : color e.1 = color e.2 := by
  let Z := Finset.univ.filter (fun i : Fin n => color i = color e.2)
  have hcl : ∀ e' ∈ E, e'.1 ∈ Z ↔ e'.2 ∈ Z :=
    (part Z).mpr (fun i k eq => by simp [Z, eq])
  simpa [Z] using (hcl e he).mpr (by simp [Z])

private lemma negF_inj {n : Nat} : Function.Injective (negF (n := n)) := by
  intro i j h
  have hv := congrFun h (fun k => decide (k = i))
  simp [negF] at hv
  exact hv.symm

private lemma zz_inj {n : Nat} {E : Finset (Edge n)} (sorted : ∀ e ∈ E, e.1 < e.2) :
    Set.InjOn (zz (n := n)) E := by
  intro e1 he1 e2 he2 h
  have h12 : e1.1 ≠ e1.2 := ne_of_lt (sorted e1 he1)
  have hv1 := congrFun h (fun k => decide (k = e1.1))
  have hv2 := congrFun h (fun k => decide (k = e1.2))
  simp [zz] at hv1 hv2
  have h1 : e2.1 = e1.1 ∨ e2.2 = e1.1 := by
    by_contra hno
    push Not at hno
    simp [hno.1, hno.2] at hv1
  have h2 : e2.1 = e1.2 ∨ e2.2 = e1.2 := by
    by_contra hno
    push Not at hno
    simp [hno.1, hno.2] at hv2
  have hs1 := sorted e1 he1
  have hs2 := sorted e2 he2
  rcases e1 with ⟨a1, b1⟩
  rcases e2 with ⟨a2, b2⟩
  dsimp only at h1 h2 hs1 hs2 h12
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact False.elim (h12 h2)
  · subst h2; rfl
  · subst h2; exact False.elim (lt_asymm hs1 hs2)
  · exact False.elim (h12 h2)

private lemma negF_ne_zz {n : Nat} {E : Finset (Edge n)} (sorted : ∀ e ∈ E, e.1 < e.2)
    (i : Fin n) {e : Edge n} (he : e ∈ E) : negF i ≠ zz e := by
  intro h
  have hne : e.1 ≠ e.2 := ne_of_lt (sorted e he)
  by_cases hi : i = e.1
  · subst hi
    have hv := congrFun h (fun k => decide (k = e.2))
    simp [negF, zz] at hv
    exact hne hv
  · have hv := congrFun h (fun k => decide (k = e.1))
    simp [negF, zz, hi] at hv

private lemma oz_inj {n : Nat} {E : Finset (Edge n)} (sorted : ∀ e ∈ E, e.1 < e.2) :
    Set.InjOn (oz (n := n)) E := by
  intro e1 he1 e2 he2 h
  have h12 : e1.1 ≠ e1.2 := ne_of_lt (sorted e1 he1)
  have hv1 := congrFun h (fun k => decide (k = e1.1))
  simp [oz, h12.symm] at hv1
  have hv2 := congrFun h (fun k => decide (k ≠ e1.2))
  simp [oz, h12] at hv2
  have ha : e2.1 = e1.1 := hv1.1
  have hb : e2.2 = e1.2 := by
    by_contra hne
    have := hv2.2
    simp [hne] at this
  exact Prod.ext ha.symm hb.symm

private lemma zo_inj {n : Nat} {E : Finset (Edge n)} (sorted : ∀ e ∈ E, e.1 < e.2) :
    Set.InjOn (zo (n := n)) E := by
  intro e1 he1 e2 he2 h
  have h12 : e1.1 ≠ e1.2 := ne_of_lt (sorted e1 he1)
  have hv1 := congrFun h (fun k => decide (k = e1.2))
  simp [zo, h12] at hv1
  have hv2 := congrFun h (fun k => decide (k ≠ e1.1))
  simp [zo, h12.symm] at hv2
  have hb : e2.2 = e1.2 := hv1.2
  have ha : e2.1 = e1.1 := by
    by_contra hne
    have := hv2.1
    simp [hne] at this
  exact Prod.ext ha.symm hb.symm

private lemma oz_ne_zo {n : Nat} {E : Finset (Edge n)} (sorted : ∀ e ∈ E, e.1 < e.2)
    {e1 e2 : Edge n} (he1 : e1 ∈ E) (he2 : e2 ∈ E) : oz e1 ≠ zo e2 := by
  intro h
  have h12 : e1.1 ≠ e1.2 := ne_of_lt (sorted e1 he1)
  have hv1 := congrFun h (fun k => decide (k = e1.1))
  simp [oz, zo, h12.symm] at hv1
  have hv2 := congrFun h (fun k => decide (k ≠ e1.2))
  simp [oz, zo, h12] at hv2
  have ha : e2.2 = e1.1 := hv1.2
  have hb : e2.1 = e1.2 := by
    by_contra hne
    have := hv2.1
    simp [hne] at this
  have hs1 := sorted e1 he1
  have hs2 := sorted e2 he2
  rw [hb, ha] at hs2
  exact lt_asymm hs1 hs2

private lemma targetF_card {n : Nat} (E : Finset (Edge n)) (sorted : ∀ e ∈ E, e.1 < e.2) :
    (targetF E).card = n + 3 * E.card := by
  have hd1 : Disjoint (Finset.univ.image (negF (n := n))) (E.image zz) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h2
    exact negF_ne_zz sorted i he heq.symm
  have hd2 : Disjoint (Finset.univ.image (negF (n := n)) ∪ E.image zz) (E.image oz) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    obtain ⟨e2, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h1a
      have hv := congrFun heq (fun _ => false)
      simp [negF, oz] at hv
    · obtain ⟨e1, _, heq⟩ := Finset.mem_image.mp h1b
      have hv := congrFun heq (fun _ => false)
      simp [zz, oz] at hv
  have hd3 : Disjoint (Finset.univ.image (negF (n := n)) ∪ E.image zz ∪ E.image oz) (E.image zo) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1ab | h1c
    · rcases Finset.mem_union.mp h1ab with h1a | h1b
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h1a
        have hv := congrFun heq (fun _ => false)
        simp [negF, zo] at hv
      · obtain ⟨e1, _, heq⟩ := Finset.mem_image.mp h1b
        have hv := congrFun heq (fun _ => false)
        simp [zz, zo] at hv
    · obtain ⟨e1, he1, heq⟩ := Finset.mem_image.mp h1c
      exact oz_ne_zo sorted he1 he2 heq
  unfold targetF
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ negF_inj,
    Finset.card_image_of_injOn (zz_inj sorted),
    Finset.card_image_of_injOn (oz_inj sorted),
    Finset.card_image_of_injOn (zo_inj sorted)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private lemma mem_rawF_false {n : Nat} (E : Finset (Edge n)) : (fun _ => false) ∈ rawF E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))

private lemma mem_rawF_true {n : Nat} (E : Finset (Edge n)) : (fun _ => true) ∈ rawF E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))

private lemma mem_rawF_pos {n : Nat} (E : Finset (Edge n)) (i : Fin n) : pos i ∈ rawF E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem pos (Finset.mem_univ i))))

private lemma mem_rawF_eqBit {n : Nat} {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    eqBit e ∈ rawF E :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eqBit he))

private lemma mem_rawF_xorBit {n : Nat} {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    xorBit e ∈ rawF E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem xorBit he)

private lemma mem_targetF_negF {n : Nat} (E : Finset (Edge n)) (i : Fin n) : negF i ∈ targetF E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem negF (Finset.mem_univ i))))

private lemma mem_targetF_zz {n : Nat} {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    zz e ∈ targetF E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem zz he)))

private lemma mem_targetF_oz {n : Nat} {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    oz e ∈ targetF E :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem oz he))

private lemma mem_targetF_zo {n : Nat} {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    zo e ∈ targetF E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem zo he)

private lemma map_getD_lt {α β : Type} (l : List α) (f : α → β) (j : Nat) (hj : j < l.length) (d : β) :
    (l.map f).getD j d = f l[j] := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]

private lemma foldl_wires_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).length =
      xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

private lemma wires_len (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.size :=
  foldl_wires_len C.gates xs

private lemma foldl_wires_prefix (gs : List Gate) (xs : List Bool) (j : Nat) (hj : j < xs.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).getD j false =
      xs.getD j false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]) (by simp; omega)]
    rw [List.getD_append _ _ _ _ hj]

private lemma wires_input (C : Circuit) (xs : List Bool) (j : Nat) (hj : j < xs.length) :
    (C.wires xs).getD j false = xs.getD j false :=
  foldl_wires_prefix C.gates xs j hj

private lemma wires_snoc_getD (C : Circuit) (g : Gate) (xs : List Bool) (j : Nat) :
    (({ gates := C.gates ++ [g], output := C.output } : Circuit).wires xs).getD j false =
      if j < xs.length + C.size then (C.wires xs).getD j false
      else if j = xs.length + C.size then g.op.eval (g.inputs.map fun i => (C.wires xs).getD i false)
      else false := by
  have h1 : ({ gates := C.gates ++ [g], output := C.output } : Circuit).wires xs =
      C.wires xs ++ [g.op.eval (g.inputs.map fun i => (C.wires xs).getD i false)] := by
    simp [Circuit.wires, List.foldl_append]
  rw [h1]
  have hlen : (C.wires xs).length = xs.length + C.size := wires_len C xs
  by_cases hlt : j < xs.length + C.size
  · simp only [hlt, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by omega)]
  · by_cases heq : j = xs.length + C.size
    · simp only [hlt, heq, ↓reduceIte]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hlen]
    · simp only [hlt, heq, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]

private lemma foldl_wires_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    ∀ xs ys : List Bool, xs.length = ys.length →
      (∀ i, xs.getD i false = true → ys.getD i false = true) →
      ∀ j, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).getD j false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ys).getD j false = true := by
  induction gs with
  | nil => intro xs ys _ hle j hj; exact hle j hj
  | cons g gs ih =>
    intro xs ys hlen hle
    have hg := hmono g (by simp)
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
      fun g' hg' => hmono g' (by simp [hg'])
    simp only [List.foldl_cons]
    apply ih hgs
    · simp [hlen]
    · intro i hi
      by_cases hilt : i < xs.length
      · rw [List.getD_append _ _ _ _ hilt] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hle i hi
      · by_cases hieq : i = xs.length
        · subst hieq
          rw [List.getD_append_right _ _ _ _ le_rfl] at hi
          rw [List.getD_append_right _ _ _ _ (by omega)]
          simp only [Nat.sub_self, List.getD_cons_zero, hlen] at hi ⊢
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with hop | hop
          · simp only [hop, GateOp.eval, List.all_eq_true, id_eq, List.mem_map] at hi ⊢
            rintro b ⟨k, hk, rfl⟩
            exact hle k (hi _ ⟨k, hk, rfl⟩)
          · simp only [hop, GateOp.eval, List.any_eq_true, id_eq, List.mem_map] at hi ⊢
            obtain ⟨_, ⟨k, hk, rfl⟩, htrue⟩ := hi
            exact ⟨ys.getD k false, ⟨k, hk, rfl⟩, hle k htrue⟩
        · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
          cases hi

private lemma wires_mono (C : Circuit) (hm : Monotone2 C) (xs ys : List Bool)
    (hlen : xs.length = ys.length) (hle : ∀ i, xs.getD i false = true → ys.getD i false = true) :
    ∀ j, (C.wires xs).getD j false = true → (C.wires ys).getD j false = true :=
  foldl_wires_mono C.gates (fun g hg => (hm g hg).1) xs ys hlen hle

private lemma readsBack_snoc {w : Nat} {C : Circuit} (hr : NestedCover.ReadsBack w C)
    (g : Gate) (hg : ∀ i ∈ g.inputs, i < w + C.size) :
    NestedCover.ReadsBack w { gates := C.gates ++ [g], output := C.output } := by
  intro j hj i hi
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < C.gates.length
  · have hga : NestedCover.gateAt { gates := C.gates ++ [g], output := C.output } j =
        NestedCover.gateAt C j := by
      unfold NestedCover.gateAt
      exact List.getD_append _ _ _ _ hlt
    rw [hga] at hi
    exact hr j hlt i hi
  · have heq : j = C.gates.length := by omega
    subst heq
    have hga : NestedCover.gateAt { gates := C.gates ++ [g], output := C.output } C.gates.length = g := by
      unfold NestedCover.gateAt
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp
    rw [hga] at hi
    exact hg i hi

private lemma monotone2_snoc {C : Circuit} (hm : Monotone2 C) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hfin : g.inputs.length ≤ 2) :
    Monotone2 { gates := C.gates ++ [g], output := C.output } := by
  intro g' hg'
  simp only [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h1 | rfl
  · exact hm g' h1
  · exact ⟨hop, hfin⟩

private lemma build_bin_gate {n : Nat} (A : Finset (W n)) (L : List (W n → Bool))
    (C : Circuit) (hm : Monotone2 C) (hr : NestedCover.ReadsBack L.length C)
    (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (a b : Nat) (ha : a < L.length + C.size) (hb : b < L.length + C.size) :
    let g : Gate := ⟨op, [a, b]⟩
    let C' : Circuit := ⟨C.gates ++ [g], C.output⟩
    Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C'.size = C.size + 1 ∧
    (∀ j < L.length + C.size, ∀ x ∈ A,
      (C'.wires (L.map (fun f => f x))).getD j false = (C.wires (L.map (fun f => f x))).getD j false) ∧
    (∀ x ∈ A, (C'.wires (L.map (fun f => f x))).getD (L.length + C.size) false =
      op.eval [(C.wires (L.map (fun f => f x))).getD a false,
               (C.wires (L.map (fun f => f x))).getD b false]) := by
  intro g C'
  refine ⟨monotone2_snoc hm g hop (by simp [g]), ?_, by simp [C', Circuit.size], ?_, ?_⟩
  · apply readsBack_snoc hr g
    intro i hi
    simp only [g, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro j hj x _
    have h := wires_snoc_getD C g (L.map (fun f => f x)) j
    simp only [List.length_map, hj, ↓reduceIte] at h
    exact h
  · intro x _
    have h := wires_snoc_getD C g (L.map (fun f => f x)) (L.length + C.size)
    simp only [List.length_map, lt_irrefl, ↓reduceIte] at h
    simpa [g] using h

private lemma build_and_list {n : Nat} (A : Finset (W n)) (L : List (W n → Bool)) :
    ∀ (ws : List Nat) (C : Circuit),
      Monotone2 C → NestedCover.ReadsBack L.length C →
      ∀ (wTrue : Nat), wTrue < L.length + C.size →
      (∀ x ∈ A, (C.wires (L.map (fun f => f x))).getD wTrue false = true) →
      (∀ i ∈ ws, i < L.length + C.size) →
      ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C.size ≤ C'.size ∧
        (∀ j < L.length + C.size, ∀ x ∈ A,
          (C'.wires (L.map (fun f => f x))).getD j false = (C.wires (L.map (fun f => f x))).getD j false) ∧
        ∃ out < L.length + C'.size, ∀ x ∈ A,
          (C'.wires (L.map (fun f => f x))).getD out false =
            ws.all (fun i => (C.wires (L.map (fun f => f x))).getD i false) := by
  intro ws
  induction ws with
  | nil =>
    intro C hm hr wTrue hwT hT _
    exact ⟨C, hm, hr, le_rfl, fun _ _ _ _ => rfl, wTrue, hwT, fun x hx => by rw [hT x hx]; rfl⟩
  | cons a ws ih =>
    intro C hm hr wTrue hwT hT hws
    obtain ⟨C1, hm1, hr1, hsz1, hpres1, out1, hout1, hval1⟩ :=
      ih C hm hr wTrue hwT hT (fun i hi => hws i (by simp [hi]))
    have ha : a < L.length + C1.size := lt_of_lt_of_le (hws a (by simp)) (by omega)
    have hstep := build_bin_gate A L C1 hm1 hr1 GateOp.and (by simp) a out1 ha hout1
    refine ⟨⟨C1.gates ++ [⟨GateOp.and, [a, out1]⟩], C1.output⟩, hstep.1, hstep.2.1, by omega, ?_,
      L.length + C1.size, by omega, ?_⟩
    · intro j hj x hx
      rw [hstep.2.2.2.1 j (by omega) x hx, hpres1 j hj x hx]
    · intro x hx
      rw [hstep.2.2.2.2 x hx, hval1 x hx, hpres1 a (hws a (by simp)) x hx]
      simp [GateOp.eval]

private lemma build_or_list {n : Nat} (A : Finset (W n)) (L : List (W n → Bool)) :
    ∀ (ws : List Nat) (C : Circuit),
      Monotone2 C → NestedCover.ReadsBack L.length C →
      ∀ (wFalse : Nat), wFalse < L.length + C.size →
      (∀ x ∈ A, (C.wires (L.map (fun f => f x))).getD wFalse false = false) →
      (∀ i ∈ ws, i < L.length + C.size) →
      ∃ C' : Circuit, Monotone2 C' ∧ NestedCover.ReadsBack L.length C' ∧ C.size ≤ C'.size ∧
        (∀ j < L.length + C.size, ∀ x ∈ A,
          (C'.wires (L.map (fun f => f x))).getD j false = (C.wires (L.map (fun f => f x))).getD j false) ∧
        ∃ out < L.length + C'.size, ∀ x ∈ A,
          (C'.wires (L.map (fun f => f x))).getD out false =
            ws.any (fun i => (C.wires (L.map (fun f => f x))).getD i false) := by
  intro ws
  induction ws with
  | nil =>
    intro C hm hr wFalse hwF hF _
    exact ⟨C, hm, hr, le_rfl, fun _ _ _ _ => rfl, wFalse, hwF, fun x hx => by rw [hF x hx]; rfl⟩
  | cons a ws ih =>
    intro C hm hr wFalse hwF hF hws
    obtain ⟨C1, hm1, hr1, hsz1, hpres1, out1, hout1, hval1⟩ :=
      ih C hm hr wFalse hwF hF (fun i hi => hws i (by simp [hi]))
    have ha : a < L.length + C1.size := lt_of_lt_of_le (hws a (by simp)) (by omega)
    have hstep := build_bin_gate A L C1 hm1 hr1 GateOp.or (by simp) a out1 ha hout1
    refine ⟨⟨C1.gates ++ [⟨GateOp.or, [a, out1]⟩], C1.output⟩, hstep.1, hstep.2.1, by omega, ?_,
      L.length + C1.size, by omega, ?_⟩
    · intro j hj x hx
      rw [hstep.2.2.2.1 j (by omega) x hx, hpres1 j hj x hx]
    · intro x hx
      rw [hstep.2.2.2.2 x hx, hval1 x hx, hpres1 a (hws a (by simp)) x hx]
      simp [GateOp.eval]

private lemma dnf_build {n : Nat} (A : Finset (W n)) (L : List (W n → Bool))
    (hfalse : (fun _ => false) ∈ L) (htrue : (fun _ => true) ∈ L)
    (hord : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g x = true → g y = true) → x = y)
    (T : Finset (W n → Bool)) :
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      ∀ f ∈ T, ∃ j < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  obtain ⟨wF, hwF_lt, hwF_eq⟩ := List.mem_iff_getElem.mp hfalse
  obtain ⟨wT, hwT_lt, hwT_eq⟩ := List.mem_iff_getElem.mp htrue
  have hC0_inp : ∀ (j : Nat) (hj : j < L.length) (x : W n),
      (({ gates := [], output := 0 } : Circuit).wires (L.map (fun g => g x))).getD j false = L[j] x := by
    intro j hj x
    change (L.map (fun g => g x)).getD j false = L[j] x
    exact map_getD_lt L (fun g => g x) j hj false
  have hstep1 : ∀ (xs : List (W n)), (∀ x ∈ xs, x ∈ A) →
      ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        (∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD wF false = false) ∧
        (∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD wT false = true) ∧
        (∀ (j : Nat) (hj : j < L.length), ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = L[j] x) ∧
        ∀ u ∈ xs, ∃ ind < L.length + C.size, ∀ y ∈ A,
          (C.wires (L.map (fun g => g y))).getD ind false = decide (y = u) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      refine ⟨⟨[], 0⟩, by intro g hg; simp at hg, by intro j hj; simp at hj, ?_, ?_, ?_, by simp⟩
      · intro x _; rw [hC0_inp wF hwF_lt x, hwF_eq]
      · intro x _; rw [hC0_inp wT hwT_lt x, hwT_eq]
      · intro j hj x _; exact hC0_inp j hj x
    | cons u xs ih =>
      intro hxs
      obtain ⟨C1, hm1, hr1, hF1, hT1, hinp1, hinds1⟩ := ih (fun x hx => hxs x (by simp [hx]))
      let ws : List Nat := (List.range L.length).filter (fun i =>
        if h : i < L.length then L[i] u else false)
      have hws_lt : ∀ i ∈ ws, i < L.length + C1.size := by
        intro i hi
        have h1 := List.mem_range.mp (List.mem_filter.mp hi).1
        omega
      obtain ⟨C2, hm2, hr2, hsz2, hpres2, out, hout, hval⟩ :=
        build_and_list A L ws C1 hm1 hr1 wT (by omega) hT1 hws_lt
      refine ⟨C2, hm2, hr2, ?_, ?_, ?_, ?_⟩
      · intro x hx; rw [hpres2 wF (by omega) x hx, hF1 x hx]
      · intro x hx; rw [hpres2 wT (by omega) x hx, hT1 x hx]
      · intro j hj x hx; rw [hpres2 j (by omega) x hx, hinp1 j hj x hx]
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with hvu | hv'
        · subst hvu
          refine ⟨out, hout, ?_⟩
          intro y hy
          rw [hval y hy]
          apply Bool.eq_iff_iff.mpr
          rw [List.all_eq_true, decide_eq_true_eq]
          constructor
          · intro hall
            have huA : v ∈ A := hxs v (by simp)
            symm
            apply hord v huA y hy
            intro g hg hgu
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
            have him : i ∈ ws := by
              simp [ws, hi, hgu]
            have hres := hall i him
            rw [hinp1 i hi y hy] at hres
            exact hres
          · rintro rfl i hi
            have hir := List.mem_range.mp (List.mem_filter.mp hi).1
            have hiu := (List.mem_filter.mp hi).2
            simp only [hir, ↓reduceDIte] at hiu
            rw [hinp1 i hir y hy]
            exact hiu
        · obtain ⟨ind, hind, hval_v⟩ := hinds1 v hv'
          exact ⟨ind, by omega, fun y hy => by rw [hpres2 ind hind y hy, hval_v y hy]⟩
  obtain ⟨Cbase, hmb, hrb, hFb, _, _, hinds⟩ := hstep1 A.toList (fun x hx => Finset.mem_toList.mp hx)
  have hstep2 : ∀ (fs : List (W n → Bool)),
      ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ Cbase.size ≤ C.size ∧
        (∀ j < L.length + Cbase.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = (Cbase.wires (L.map (fun g => g x))).getD j false) ∧
        ∀ f ∈ fs, ∃ j < L.length + C.size, ∀ x ∈ A,
          (C.wires (L.map (fun g => g x))).getD j false = f x := by
    intro fs
    induction fs with
    | nil => exact ⟨Cbase, hmb, hrb, le_rfl, fun _ _ _ _ => rfl, by simp⟩
    | cons f fs ih =>
      obtain ⟨C1, hm1, hr1, hsz1, hpres1, hdone1⟩ := ih
      choose indOf hindOf using fun (u : W n) (hu : u ∈ A.toList) => hinds u hu
      let ws : List Nat := A.toList.attach.filterMap (fun p => if f p.1 then some (indOf p.1 p.2) else none)
      have hws_lt : ∀ i ∈ ws, i < L.length + C1.size := by
        intro i hi
        simp only [ws, List.mem_filterMap, List.mem_attach, true_and] at hi
        obtain ⟨⟨u, hu⟩, hopt⟩ := hi
        dsimp only at hopt
        by_cases hfu : f u = true
        · simp only [hfu, ↓reduceIte, Option.some.injEq] at hopt
          subst hopt
          have h1 := (hindOf u hu).1
          omega
        · simp only [hfu, ↓reduceIte, reduceCtorEq] at hopt
      have hF1 : ∀ x ∈ A, (C1.wires (L.map (fun g => g x))).getD wF false = false := fun x hx => by
        rw [hpres1 wF (by omega) x hx, hFb x hx]
      obtain ⟨C2, hm2, hr2, hsz2, hpres2, out, hout, hval⟩ :=
        build_or_list A L ws C1 hm1 hr1 wF (by omega) hF1 hws_lt
      refine ⟨C2, hm2, hr2, by omega, ?_, ?_⟩
      · intro j hj x hx; rw [hpres2 j (by omega) x hx, hpres1 j hj x hx]
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg'
        · refine ⟨out, hout, ?_⟩
          intro y hy
          rw [hval y hy]
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true]
          constructor
          · rintro ⟨i, hi, htrue⟩
            simp only [ws, List.mem_filterMap, List.mem_attach, true_and] at hi
            obtain ⟨⟨u, hu⟩, hopt⟩ := hi
            dsimp only at hopt
            by_cases hfu : g u = true
            · simp only [hfu, ↓reduceIte, Option.some.injEq] at hopt
              subst hopt
              rw [hpres1 _ (hindOf u hu).1 y hy, (hindOf u hu).2 y hy] at htrue
              have hyu : y = u := decide_eq_true_eq.mp htrue
              rw [hyu]; exact hfu
            · simp only [hfu, ↓reduceIte, reduceCtorEq] at hopt
          · intro hfy
            have hyL : y ∈ A.toList := Finset.mem_toList.mpr hy
            refine ⟨indOf y hyL, ?_, ?_⟩
            · simp only [ws, List.mem_filterMap, List.mem_attach, true_and]
              exact ⟨⟨y, hyL⟩, by simp [hfy]⟩
            · rw [hpres1 _ (hindOf y hyL).1 y hy, (hindOf y hyL).2 y hy]
              simp
        · obtain ⟨j, hj, hvg⟩ := hdone1 g hg'
          exact ⟨j, by omega, fun y hy => by rw [hpres2 j hj y hy, hvg y hy]⟩
  obtain ⟨Cfin, hmf, hrf, _, _, hdone⟩ := hstep2 T.toList
  refine ⟨⟨Cfin.gates, 0⟩, hmf, hrf, by have := List.length_pos_of_mem hfalse; change 0 < L.length + _; omega, ?_⟩
  intro f hf
  exact hdone f (Finset.mem_toList.mpr hf)

private structure Pool {n : Nat} (A : Finset (W n)) (L : List (W n → Bool)) (bankA : Finset (A → Bool)) where
  C : Circuit
  mono : Monotone2 C
  rb : NestedCover.ReadsBack L.length C
  U : Finset (A → Bool)
  bank_sub : bankA ⊆ U
  size_le : C.size ≤ (U \ bankA).card
  rep : ∀ u ∈ U, ∃ j < L.length + C.size, ∀ x : A, (C.wires (L.map (fun g => g x.val))).getD j false = u x

private def poolAdd {n : Nat} {A : Finset (W n)} {L : List (W n → Bool)} {bankA : Finset (A → Bool)}
    (P : Pool A L bankA) (u : A → Bool) (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (a b : A → Bool) (ha : a ∈ P.U) (hb : b ∈ P.U)
    (heval : ∀ x : A, op.eval [a x, b x] = u x) :
    { P' : Pool A L bankA // P.U ⊆ P'.U ∧ u ∈ P'.U ∧ P'.U ⊆ insert u P.U } := by
  by_cases hu : u ∈ P.U
  · exact ⟨P, Finset.Subset.refl _, hu, Finset.subset_insert u P.U⟩
  · have hja := P.rep a ha
    have hjb := P.rep b hb
    let ja := Classical.choose hja
    let jb := Classical.choose hjb
    have hja_spec := Classical.choose_spec hja
    have hjb_spec := Classical.choose_spec hjb
    have hstep := build_bin_gate A L P.C P.mono P.rb op hop ja jb hja_spec.1 hjb_spec.1
    let C' : Circuit := ⟨P.C.gates ++ [⟨op, [ja, jb]⟩], P.C.output⟩
    have hunotb : u ∉ bankA := fun hm => hu (P.bank_sub hm)
    have hdiff_eq : insert u P.U \ bankA = insert u (P.U \ bankA) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hnb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hv, hnb⟩
      · rintro (rfl | ⟨hv, hnb⟩)
        · exact ⟨Or.inl rfl, hunotb⟩
        · exact ⟨Or.inr hv, hnb⟩
    have hcard_inc : (insert u P.U \ bankA).card = (P.U \ bankA).card + 1 := by
      rw [hdiff_eq, Finset.card_insert_of_notMem (by simp [hu])]
    refine ⟨⟨C', hstep.1, hstep.2.1, insert u P.U, P.bank_sub.trans (Finset.subset_insert u P.U),
      by rw [hstep.2.2.1, hcard_inc]; exact Nat.add_le_add_right P.size_le 1, ?_⟩,
      Finset.subset_insert u P.U, Finset.mem_insert_self u P.U, Finset.Subset.refl _⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · refine ⟨L.length + P.C.size, by rw [hstep.2.2.1]; omega, ?_⟩
      intro x
      rw [hstep.2.2.2.2 x.val x.property, hja_spec.2 x, hjb_spec.2 x, heval x]
    · obtain ⟨j, hj, hjv⟩ := P.rep v hv'
      refine ⟨j, by rw [hstep.2.2.1]; omega, ?_⟩
      intro x
      rw [hstep.2.2.2.1 j hj x.val x.property, hjv x]

private lemma greedy_build {n c : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (A : Finset (W n)) (S : W n) (hcov : ∀ j : Fin c, ∃ i ∈ S, color i = j) :
    let L := ((rawF E).image asWord ∪ S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList
    let bankA := L.toFinset.image (tr A)
    let targA := ((targetF E).image asWord).image (tr A)
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ (targA \ bankA).card ∧
      ∀ f ∈ (targetF E).image asWord, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  intro L bankA targA
  have hLlen : 0 < L.length := by
    apply List.length_pos_of_mem (a := fun _ => false)
    rw [Finset.mem_toList]
    apply Finset.mem_union_left
    exact Finset.mem_image_of_mem asWord (mem_rawF_false E)
  have hbank_raw : ∀ f ∈ rawF E, tr A (asWord f) ∈ bankA := by
    intro f hf
    apply Finset.mem_image_of_mem (tr A)
    rw [List.mem_toFinset, Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord hf)
  have hbank_seed : ∀ i ∈ S, tr A (asWord (negF i)) ∈ bankA := by
    intro i hi
    apply Finset.mem_image_of_mem (tr A)
    rw [List.mem_toFinset, Finset.mem_toList]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  let P0 : Pool A L bankA := {
    C := ⟨[], 0⟩
    mono := by intro g hg; simp at hg
    rb := by intro j hj; simp at hj
    U := bankA
    bank_sub := Finset.Subset.refl _
    size_le := by simp [Circuit.size]
    rep := by
      intro u hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
      refine ⟨j, by simp [Circuit.size, hj], ?_⟩
      intro x
      change (L.map (fun g => g x.val)).getD j false = L[j] x.val
      exact map_getD_lt L (fun g => g x.val) j hj false
  }
  have hadd_oz_zo : ∀ (es : List (Edge n)), (∀ e ∈ es, e ∈ E) →
      ∀ P : Pool A L bankA, P.U ⊆ bankA ∪ targA →
      ∃ P' : Pool A L bankA, P.U ⊆ P'.U ∧ P'.U ⊆ bankA ∪ targA ∧
        ∀ e ∈ es, tr A (asWord (oz e)) ∈ P'.U ∧ tr A (asWord (zo e)) ∈ P'.U := by
    intro es
    induction es with
    | nil => intro _ P hsub; exact ⟨P, Finset.Subset.refl _, hsub, by simp⟩
    | cons e es ih =>
      intro hes P hsub
      obtain ⟨P1, h1a, h1b, h1c⟩ := ih (fun e' he' => hes e' (by simp [he'])) P hsub
      have heE : e ∈ E := hes e (by simp)
      have hozT : tr A (asWord (oz e)) ∈ targA :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_oz heE))
      have hzoT : tr A (asWord (zo e)) ∈ targA :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_zo heE))
      have hp1 : tr A (asWord (pos e.1)) ∈ P1.U := P1.bank_sub (hbank_raw _ (mem_rawF_pos E e.1))
      have hp2 : tr A (asWord (pos e.2)) ∈ P1.U := P1.bank_sub (hbank_raw _ (mem_rawF_pos E e.2))
      have hxor : tr A (asWord (xorBit e)) ∈ P1.U := P1.bank_sub (hbank_raw _ (mem_rawF_xorBit heE))
      obtain ⟨P2, h2a, h2mem, h2sub⟩ := poolAdd P1 (tr A (asWord (oz e))) GateOp.and (by simp)
        (tr A (asWord (pos e.1))) (tr A (asWord (xorBit e))) hp1 hxor (fun x => by
          simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id_eq, tr, asWord, pos, xorBit, oz]
          by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
      obtain ⟨P3, h3a, h3mem, h3sub⟩ := poolAdd P2 (tr A (asWord (zo e))) GateOp.and (by simp)
        (tr A (asWord (pos e.2))) (tr A (asWord (xorBit e))) (h2a hp2) (h2a hxor) (fun x => by
          simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id_eq, tr, asWord, pos, xorBit, zo]
          by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
      refine ⟨P3, h1a.trans (h2a.trans h3a), ?_, ?_⟩
      · exact h3sub.trans (Finset.insert_subset (Finset.mem_union_right _ hzoT)
          (h2sub.trans (Finset.insert_subset (Finset.mem_union_right _ hozT) h1b)))
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he''
        · exact ⟨h3a h2mem, h3mem⟩
        · exact ⟨h3a (h2a (h1c e' he'').1), h3a (h2a (h1c e' he'').2)⟩
  obtain ⟨P1, _, hP1sub, hP1dir⟩ := hadd_oz_zo E.toList (fun e he => Finset.mem_toList.mp he) P0 Finset.subset_union_left
  have hP1dir' : ∀ e ∈ E, tr A (asWord (oz e)) ∈ P1.U ∧ tr A (asWord (zo e)) ∈ P1.U :=
    fun e he => hP1dir e (Finset.mem_toList.mpr he)
  have hprop : ∀ (m : Nat) (P : Pool A L bankA),
      P.U ⊆ bankA ∪ targA →
      (∀ e ∈ E, tr A (asWord (oz e)) ∈ P.U ∧ tr A (asWord (zo e)) ∈ P.U) →
      (Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ P.U)).card = m →
      ∃ P' : Pool A L bankA, P.U ⊆ P'.U ∧ P'.U ⊆ bankA ∪ targA ∧
        ∀ i : Fin n, tr A (asWord (negF i)) ∈ P'.U := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hsub hdir hcard
      set Z := Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ P.U)
      by_cases hZ : Z.Nonempty
      · have hnotcl : ¬ (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) := by
          intro hcl
          obtain ⟨i0, hi0⟩ := hZ
          obtain ⟨s0, hs0, hcs⟩ := hcov (color i0)
          have hsZ : s0 ∈ Z := ((part Z).mp hcl i0 s0 hcs.symm).mp hi0
          exact (Finset.mem_filter.mp hsZ).2 (P.bank_sub (hbank_seed s0 hs0))
        push Not at hnotcl
        obtain ⟨e, heE, hcross⟩ := hnotcl
        have hzzT : tr A (asWord (zz e)) ∈ targA :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_zz heE))
        have hsame : tr A (asWord (eqBit e)) ∈ P.U := P.bank_sub (hbank_raw _ (mem_rawF_eqBit heE))
        rcases hcross with ⟨h1Z, h2nZ⟩ | ⟨h1nZ, h2Z⟩
        · have hneg2 : tr A (asWord (negF e.2)) ∈ P.U := by
            by_contra hm; exact h2nZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have hneg1T : tr A (asWord (negF e.1)) ∈ targA :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_negF E e.1))
          obtain ⟨Pa, ha_sub, ha_zz, ha_ub⟩ := poolAdd P (tr A (asWord (zz e))) GateOp.and (by simp)
            (tr A (asWord (negF e.2))) (tr A (asWord (eqBit e))) hneg2 hsame (fun x => by
              simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id_eq, tr, asWord, negF, eqBit, zz]
              by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
          obtain ⟨Pb, hb_sub, hb_neg1, hb_ub⟩ := poolAdd Pa (tr A (asWord (negF e.1))) GateOp.or (by simp)
            (tr A (asWord (zz e))) (tr A (asWord (zo e))) ha_zz (ha_sub (hdir e heE).2) (fun x => by
              simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id_eq, tr, asWord, zz, zo, negF]
              by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
          have hZsub : Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ Pb.U) ⊂ Z := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨e.1, h1Z, by simp [hb_neg1]⟩
            · intro i hi
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact fun hm => hi (hb_sub (ha_sub hm))
          have hlt : (Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ Pb.U)).card < m := by
            rw [← hcard]; exact Finset.card_lt_card hZsub
          obtain ⟨Pf, hf1, hf2, hf3⟩ := ih _ hlt Pb
            (hb_ub.trans (Finset.insert_subset (Finset.mem_union_right _ hneg1T)
              (ha_ub.trans (Finset.insert_subset (Finset.mem_union_right _ hzzT) hsub))))
            (fun e' he' => ⟨hb_sub (ha_sub (hdir e' he').1), hb_sub (ha_sub (hdir e' he').2)⟩) rfl
          exact ⟨Pf, (ha_sub.trans hb_sub).trans hf1, hf2, hf3⟩
        · have hneg1 : tr A (asWord (negF e.1)) ∈ P.U := by
            by_contra hm; exact h1nZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have hneg2T : tr A (asWord (negF e.2)) ∈ targA :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_negF E e.2))
          obtain ⟨Pa, ha_sub, ha_zz, ha_ub⟩ := poolAdd P (tr A (asWord (zz e))) GateOp.and (by simp)
            (tr A (asWord (negF e.1))) (tr A (asWord (eqBit e))) hneg1 hsame (fun x => by
              simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id_eq, tr, asWord, negF, eqBit, zz]
              by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
          obtain ⟨Pb, hb_sub, hb_neg2, hb_ub⟩ := poolAdd Pa (tr A (asWord (negF e.2))) GateOp.or (by simp)
            (tr A (asWord (zz e))) (tr A (asWord (oz e))) ha_zz (ha_sub (hdir e heE).1) (fun x => by
              simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id_eq, tr, asWord, zz, oz, negF]
              by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
          have hZsub : Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ Pb.U) ⊂ Z := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨e.2, h2Z, by simp [hb_neg2]⟩
            · intro i hi
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact fun hm => hi (hb_sub (ha_sub hm))
          have hlt : (Finset.univ.filter (fun i : Fin n => tr A (asWord (negF i)) ∉ Pb.U)).card < m := by
            rw [← hcard]; exact Finset.card_lt_card hZsub
          obtain ⟨Pf, hf1, hf2, hf3⟩ := ih _ hlt Pb
            (hb_ub.trans (Finset.insert_subset (Finset.mem_union_right _ hneg2T)
              (ha_ub.trans (Finset.insert_subset (Finset.mem_union_right _ hzzT) hsub))))
            (fun e' he' => ⟨hb_sub (ha_sub (hdir e' he').1), hb_sub (ha_sub (hdir e' he').2)⟩) rfl
          exact ⟨Pf, (ha_sub.trans hb_sub).trans hf1, hf2, hf3⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hZ
        refine ⟨P, Finset.Subset.refl _, hsub, ?_⟩
        intro i
        by_contra hm
        have : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        rw [hZ] at this
        simp at this
  obtain ⟨P2, hP2from1, hP2sub, hP2neg⟩ := hprop _ P1 hP1sub hP1dir' rfl
  have hadd_zz : ∀ (es : List (Edge n)), (∀ e ∈ es, e ∈ E) →
      ∀ P : Pool A L bankA, P.U ⊆ bankA ∪ targA →
      (∀ i : Fin n, tr A (asWord (negF i)) ∈ P.U) →
      ∃ P' : Pool A L bankA, P.U ⊆ P'.U ∧ P'.U ⊆ bankA ∪ targA ∧
        ∀ e ∈ es, tr A (asWord (zz e)) ∈ P'.U := by
    intro es
    induction es with
    | nil => intro _ P hsub _; exact ⟨P, Finset.Subset.refl _, hsub, by simp⟩
    | cons e es ih =>
      intro hes P hsub hneg
      obtain ⟨Pa, ha1, ha2, ha3⟩ := ih (fun e' he' => hes e' (by simp [he'])) P hsub hneg
      have heE : e ∈ E := hes e (by simp)
      have hzzT : tr A (asWord (zz e)) ∈ targA :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_zz heE))
      obtain ⟨Pb, hb1, hb2, hb3⟩ := poolAdd Pa (tr A (asWord (zz e))) GateOp.and (by simp)
        (tr A (asWord (negF e.1))) (tr A (asWord (eqBit e))) (ha1 (hneg e.1))
        (Pa.bank_sub (hbank_raw _ (mem_rawF_eqBit heE))) (fun x => by
          simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id_eq, tr, asWord, negF, eqBit, zz]
          by_cases a : e.1 ∈ x.val <;> by_cases b : e.2 ∈ x.val <;> simp [a, b])
      refine ⟨Pb, ha1.trans hb1, hb3.trans (Finset.insert_subset (Finset.mem_union_right _ hzzT) ha2), ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact hb2
      · exact hb1 (ha3 e' he'')
  obtain ⟨P3, hP3from2, hP3sub, hP3zz⟩ := hadd_zz E.toList (fun e he => Finset.mem_toList.mp he) P2 hP2sub hP2neg
  have hsz : P3.C.size ≤ (targA \ bankA).card := by
    have hdiff_sub : P3.U \ bankA ⊆ targA \ bankA := by
      intro u hu
      obtain ⟨huU, hunb⟩ := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (hP3sub huU) with hb | ht
      · exact False.elim (hunb hb)
      · exact Finset.mem_sdiff.mpr ⟨ht, hunb⟩
    exact P3.size_le.trans (Finset.card_le_card hdiff_sub)
  refine ⟨⟨P3.C.gates, 0⟩, P3.mono, P3.rb, by change 0 < L.length + _; omega, hsz, ?_⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  have hmemU : tr A (asWord f) ∈ P3.U := by
    simp only [targetF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact hP3from2 (hP2neg i)
    · exact hP3zz e (Finset.mem_toList.mpr he)
    · exact hP3from2 (hP2from1 (hP1dir' e he).1)
    · exact hP3from2 (hP2from1 (hP1dir' e he).2)
  obtain ⟨j, hj, hjv⟩ := P3.rep _ hmemU
  exact ⟨j, hj, fun x hx => hjv ⟨x, hx⟩⟩

private lemma pigeonhole_lb {n : Nat} (A : Finset (W n)) (L : List (W n → Bool))
    (T : Finset (W n → Bool)) (C : Circuit)
    (hcomp : ∀ f ∈ T, ∃ j < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) :
    (T.image (tr A) \ L.toFinset.image (tr A)).card ≤ C.size := by
  let gateTr : Fin C.size → (A → Bool) := fun k x =>
    (C.wires (L.map (fun g => g x.val))).getD (L.length + k.val) false
  have hsub : T.image (tr A) \ L.toFinset.image (tr A) ⊆ Finset.univ.image gateTr := by
    intro u hu
    obtain ⟨huT, hunL⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp huT
    obtain ⟨j, hj, hjv⟩ := hcomp f hf
    by_cases hlt : j < L.length
    · exfalso
      apply hunL
      have heq : tr A f = tr A L[j] := by
        funext x
        have h1 := hjv x.val x.property
        have h2 := wires_input C (L.map (fun g => g x.val)) j (by simp [hlt])
        rw [map_getD_lt L (fun g => g x.val) j hlt false] at h2
        dsimp only [tr]
        rw [← h1, h2]
      rw [heq]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.getElem_mem hlt))
    · refine Finset.mem_image.mpr ⟨⟨j - L.length, by omega⟩, Finset.mem_univ _, ?_⟩
      funext x
      have hidx : L.length + (j - L.length) = j := by omega
      dsimp only [gateTr]
      rw [hidx]
      exact hjv x.val x.property
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private def separates {n : Nat} (A : Finset (W n)) (E : Finset (Edge n)) : Prop :=
  (∀ f ∈ targetF E, ∀ g ∈ targetF E, f ≠ g → ∃ u ∈ A, asWord f u ≠ asWord g u) ∧
  ∀ f ∈ targetF E, ∀ g ∈ rawF E, ∃ u ∈ A, asWord f u ≠ asWord g u

private lemma raw_mono_on_switch {n c : Nat} {E : Finset (Edge n)} {color : Fin n → Fin c}
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {j : Fin c} {x : W n} (hdis : Disjoint x (block color j)) :
    ∀ g ∈ rawF E, asWord g x = true → asWord g (x ∪ block color j) = true := by
  intro g hg htrue
  simp only [rawF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hg
  rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
  · exact htrue
  · exact htrue
  · simp only [asWord, pos, decide_eq_true_eq] at htrue ⊢
    exact Finset.mem_union_left _ htrue
  · by_cases hc : color e.1 = j
    · have hc2 : color e.2 = j := (edge_same_color part he).symm.trans hc
      have h1 : e.1 ∈ x ∪ block color j := Finset.mem_union_right _ (by simp [block, hc])
      have h2 : e.2 ∈ x ∪ block color j := Finset.mem_union_right _ (by simp [block, hc2])
      simp [asWord, eqBit, h1, h2]
    · have hc2 : color e.2 ≠ j := by rw [← edge_same_color part he]; exact hc
      have h1 : e.1 ∈ x ∪ block color j ↔ e.1 ∈ x := by simp [block, hc]
      have h2 : e.2 ∈ x ∪ block color j ↔ e.2 ∈ x := by simp [block, hc2]
      simpa [asWord, eqBit, h1, h2] using htrue
  · by_cases hc : color e.1 = j
    · have hc2 : color e.2 = j := (edge_same_color part he).symm.trans hc
      have h1 : e.1 ∉ x := fun hx => Finset.disjoint_left.mp hdis hx (by simp [block, hc])
      have h2 : e.2 ∉ x := fun hx => Finset.disjoint_left.mp hdis hx (by simp [block, hc2])
      simp [asWord, xorBit, h1, h2] at htrue
    · have hc2 : color e.2 ≠ j := by rw [← edge_same_color part he]; exact hc
      have h1 : e.1 ∈ x ∪ block color j ↔ e.1 ∈ x := by simp [block, hc]
      have h2 : e.2 ∈ x ∪ block color j ↔ e.2 ∈ x := by simp [block, hc2]
      simpa [asWord, xorBit, h1, h2] using htrue

private lemma keeps_iff_tested_separates {n c : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color)
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (A : Finset (W n)) :
    (∀ (S : W n) (p : Nat),
      let L := ((rawF E).image asWord ∪ S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList
      (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ (targetF E).image asWord, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    (∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A) ∧
      separates A E := by
  have htc := targetF_card E sorted
  constructor
  · intro hk
    have htested : ∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A := by
      intro j
      by_contra hno
      let S : W n := Finset.univ \ block color j
      let L := ((rawF E).image asWord ∪ S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList
      have hfalseL : (fun _ : W n => false) ∈ L := by
        rw [Finset.mem_toList]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord (mem_rawF_false E))
      have htrueL : (fun _ : W n => true) ∈ L := by
        rw [Finset.mem_toList]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord (mem_rawF_true E))
      have hord : ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g x = true → g y = true) → x = y := by
        intro x hx y hy hle
        have hsub : x ⊆ y := by
          intro i hi
          have hbit : asWord (pos i) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord (mem_rawF_pos E i))
          have := hle _ hbit (by simp [asWord, pos, hi])
          simpa [asWord, pos] using this
        have hout : ∀ i, color i ≠ j → (i ∈ x ↔ i ∈ y) := by
          intro i hci
          refine ⟨fun h => hsub h, fun hiy => ?_⟩
          by_contra hix
          have hiS : i ∈ S := by simp [S, block, hci]
          have hnegL : (fun u : W n => !(decide (i ∈ u))) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiS)
          have := hle _ hnegL (by simp [hix])
          simp [hiy] at this
        have hcl : ∀ e ∈ E, e.1 ∈ y \ x ↔ e.2 ∈ y \ x := by
          intro e he
          have hsameL : asWord (eqBit e) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord (mem_rawF_eqBit he))
          have hxorL : asWord (xorBit e) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem asWord (mem_rawF_xorBit he))
          have hs := hle _ hsameL
          have hx_ := hle _ hxorL
          simp only [Finset.mem_sdiff]
          by_cases a1 : e.1 ∈ x <;> by_cases a2 : e.2 ∈ x <;>
            by_cases b1 : e.1 ∈ y <;> by_cases b2 : e.2 ∈ y
          · simp [a1, a2, b1, b2]
          · exact False.elim (b2 (hsub a2))
          · exact False.elim (b1 (hsub a1))
          · exact False.elim (b1 (hsub a1))
          · exfalso; have := hx_ (by simp [asWord, xorBit, a1, a2]); simp [asWord, xorBit, b1, b2] at this
          · simp [a1, a2, b1, b2]
          · exact False.elim (b1 (hsub a1))
          · exact False.elim (b1 (hsub a1))
          · exfalso; have := hx_ (by simp [asWord, xorBit, a1, a2]); simp [asWord, xorBit, b1, b2] at this
          · exact False.elim (b2 (hsub a2))
          · simp [a1, a2, b1, b2]
          · exact False.elim (b2 (hsub a2))
          · simp [a1, a2, b1, b2]
          · exfalso; have := hs (by simp [asWord, eqBit, a1, a2]); simp [asWord, eqBit, b1, b2] at this
          · exfalso; have := hs (by simp [asWord, eqBit, a1, a2]); simp [asWord, eqBit, b1, b2] at this
          · simp [a1, a2, b1, b2]
        have hpart := (part (y \ x)).mp hcl
        by_cases hne : (y \ x).Nonempty
        · obtain ⟨i0, hi0⟩ := hne
          have hci0 : color i0 = j := by
            by_contra hne_j
            have ⟨hi0y, hi0x⟩ := Finset.mem_sdiff.mp hi0
            exact hi0x ((hout i0 hne_j).mpr hi0y)
          have hEqB : y \ x = block color j := by
            ext k
            simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hk
              by_contra hck
              have ⟨hky, hkx⟩ := Finset.mem_sdiff.mp hk
              exact hkx ((hout k hck).mpr hky)
            · intro hck
              exact (hpart i0 k (hci0.trans hck.symm)).mp hi0
          have hdis : Disjoint x (block color j) := by
            rw [← hEqB]; exact Finset.disjoint_sdiff
          have hyEq : x ∪ block color j = y := by
            rw [← hEqB]; exact Finset.union_sdiff_of_subset hsub
          exact False.elim (hno ⟨x, hx, hdis, hyEq ▸ hy⟩)
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
          exact Finset.Subset.antisymm hsub hne
      obtain ⟨C, hm, hr, ho, hw⟩ := dnf_build A L hfalseL htrueL hord ((targetF E).image asWord)
      have hcovS : ∀ j', ∃ i ∈ S, color i = j' := ((hk S C.size).mp ⟨C, hm, hr, ho, le_rfl, hw⟩).1
      obtain ⟨i, hiS, hci⟩ := hcovS j
      simp [S, block, hci] at hiS
    refine ⟨htested, ?_⟩
    choose rep hrep using onto
    let K : W n := Finset.univ.image rep
    have hKcov : ∀ j : Fin c, ∃ i ∈ K, color i = j := fun j =>
      ⟨rep j, Finset.mem_image_of_mem rep (Finset.mem_univ j), hrep j⟩
    have hKcard : K.card ≤ n := (Finset.card_le_univ K).trans (by simp)
    let LK := ((rawF E).image asWord ∪ K.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList
    let bankK := LK.toFinset.image (tr A)
    let rawA := ((rawF E).image asWord).image (tr A)
    let targA := ((targetF E).image asWord).image (tr A)
    let seedK := (K.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).image (tr A)
    obtain ⟨C, hm, hr, ho, hsz, hw⟩ := greedy_build E color part A K hKcov
    have hge : n + 3 * E.card - K.card ≤ (targA \ bankK).card :=
      ((hk K (targA \ bankK).card).mp ⟨C, hm, hr, ho, hsz, hw⟩).2
    have hbankK_eq : bankK = rawA ∪ seedK := by
      simp [bankK, LK, rawA, seedK, Finset.image_union]
    have hseedK_sub : seedK ⊆ targA := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image_of_mem (tr A) (Finset.mem_image_of_mem asWord (mem_targetF_negF E i))
    have hseedK_dis : Disjoint seedK rawA := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg1
      obtain ⟨g2, hg2, hEq⟩ := Finset.mem_image.mp hu2
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg2
      obtain ⟨x, hx, hdis, hhi⟩ := htested (color i)
      have h1 := congrFun hEq ⟨x, hx⟩
      have h2 := congrFun hEq ⟨x ∪ block color (color i), hhi⟩
      dsimp only [tr] at h1 h2
      have hix : i ∉ x := fun hx' => Finset.disjoint_left.mp hdis hx' (by simp [block])
      have hiy : i ∈ x ∪ block color (color i) := Finset.mem_union_right _ (by simp [block])
      have hfx : asWord f x = true := by rw [h1]; simp [hix]
      have hfy : asWord f (x ∪ block color (color i)) = true := raw_mono_on_switch part hdis f hf hfx
      rw [h2] at hfy
      simp [hiy] at hfy
    have hseedK_card : seedK.card ≤ K.card :=
      Finset.card_image_le.trans Finset.card_image_le
    have hraw_diff : targA \ rawA ⊆ (targA \ bankK) ∪ seedK := by
      intro u hu
      obtain ⟨huT, hunR⟩ := Finset.mem_sdiff.mp hu
      by_cases huS : u ∈ seedK
      · exact Finset.mem_union_right _ huS
      · apply Finset.mem_union_left
        rw [hbankK_eq]
        exact Finset.mem_sdiff.mpr ⟨huT, by simp [hunR, huS]⟩
    have hraw_diff_card : (targA \ bankK).card + seedK.card ≤ (targA \ rawA).card := by
      have hsub : (targA \ bankK) ∪ seedK ⊆ targA \ rawA := by
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · rw [hbankK_eq] at h1
          obtain ⟨huT, hunB⟩ := Finset.mem_sdiff.mp h1
          exact Finset.mem_sdiff.mpr ⟨huT, fun hr => hunB (Finset.mem_union_left _ hr)⟩
        · exact Finset.mem_sdiff.mpr ⟨hseedK_sub h2, Finset.disjoint_left.mp hseedK_dis h2⟩
      have hdis : Disjoint (targA \ bankK) seedK := by
        rw [Finset.disjoint_left, hbankK_eq]
        intro u h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ h2)
      rw [← Finset.card_union_of_disjoint hdis]
      exact Finset.card_le_card hsub
    have hseedK_ge : K.card ≤ seedK.card := by
      have hmap : ∀ i ∈ K, tr A (fun x => !(decide (i ∈ x))) ∈ seedK := fun i hi =>
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)
      have hinjK : Set.InjOn (fun i : Fin n => tr A (fun x => !(decide (i ∈ x)))) K := by
        intro i1 hi1 i2 hi2 hEq
        obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hi1
        obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hi2
        by_contra hne
        have hjne : j1 ≠ j2 := fun h => hne (by rw [h])
        obtain ⟨x, hx, hdis, hhi⟩ := htested j1
        have h1 := congrFun hEq ⟨x, hx⟩
        have h2 := congrFun hEq ⟨x ∪ block color j1, hhi⟩
        dsimp only [tr] at h1 h2
        have hm1x : rep j1 ∉ x := fun hm => Finset.disjoint_left.mp hdis hm (by simp [block, hrep j1])
        have hm1y : rep j1 ∈ x ∪ block color j1 := Finset.mem_union_right _ (by simp [block, hrep j1])
        have hm2iff : rep j2 ∈ x ∪ block color j1 ↔ rep j2 ∈ x := by
          simp [block, hrep j2, hjne.symm]
        simp only [hm1x, hm1y, hm2iff, decide_false, decide_true, Bool.not_false, Bool.not_true] at h1 h2
        rw [← h1] at h2
        cases h2
      have hsub : K.image (fun i : Fin n => tr A (fun x => !(decide (i ∈ x)))) ⊆ seedK := by
        intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; exact hmap i hi
      calc K.card = (K.image (fun i : Fin n => tr A (fun x => !(decide (i ∈ x))))).card :=
            (Finset.card_image_of_injOn hinjK).symm
        _ ≤ seedK.card := Finset.card_le_card hsub
    have htar_card_le : (targA \ rawA).card ≤ (targetF E).card :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_image_le.trans Finset.card_image_le)
    have htar_eq : (targA \ rawA).card = (targetF E).card := by omega
    have hproj_eq : ((targetF E).image (fun f => tr A (asWord f)) \
        (rawF E).image (fun f => tr A (asWord f))).card = (targetF E).card := by
      simpa only [targA, rawA, Finset.image_image, Function.comp_def] using htar_eq
    have hsmall : (targetF E).image (fun f => tr A (asWord f)) \
        (rawF E).image (fun f => tr A (asWord f)) ⊆ (targetF E).image (fun f => tr A (asWord f)) :=
      Finset.sdiff_subset
    have himg_eq : ((targetF E).image (fun f => tr A (asWord f))).card = (targetF E).card := by
      have h1 := Finset.card_le_card hsmall
      have h2 := Finset.card_image_le (s := targetF E) (f := fun f => tr A (asWord f))
      omega
    have hinjT : Set.InjOn (fun f => tr A (asWord f)) (targetF E) := Finset.card_image_iff.mp himg_eq
    have hdisTR : Disjoint ((targetF E).image (fun f => tr A (asWord f)))
        ((rawF E).image (fun f => tr A (asWord f))) :=
      Finset.sdiff_eq_self_iff_disjoint.mp (Finset.eq_of_subset_of_card_le hsmall (by omega))
    refine ⟨?_, ?_⟩
    · intro f hf g hg hne
      by_contra hall
      push Not at hall
      have hEq : tr A (asWord f) = tr A (asWord g) := funext (fun x => hall x.val x.property)
      exact hne (hinjT hf hg hEq)
    · intro f hf g hg
      by_contra hall
      push Not at hall
      have hEq : tr A (asWord f) = tr A (asWord g) := funext (fun x => hall x.val x.property)
      exact Finset.disjoint_left.mp hdisTR (Finset.mem_image_of_mem _ hf)
        (hEq ▸ Finset.mem_image_of_mem _ hg)
  · rintro ⟨htested, hsep⟩ S p
    let L := ((rawF E).image asWord ∪ S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList
    let bankA := L.toFinset.image (tr A)
    let rawA := ((rawF E).image asWord).image (tr A)
    let targA := ((targetF E).image asWord).image (tr A)
    let seedS := (S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).image (tr A)
    have hbank_eq : bankA = rawA ∪ seedS := by
      simp [bankA, L, rawA, seedS, Finset.image_union]
    have hdisTR : Disjoint targA rawA := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨g1, hg1, hEq⟩ := Finset.mem_image.mp hu2
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg1
      obtain ⟨x, hx, hne⟩ := hsep.2 f hf g hg
      exact hne (congrFun hEq.symm ⟨x, hx⟩)
    have hinjT : Set.InjOn (fun f => tr A (asWord f)) (targetF E) := by
      intro f hf g hg hEq
      by_contra hne
      obtain ⟨x, hx, hdiff⟩ := hsep.1 f hf g hg hne
      exact hdiff (congrFun hEq ⟨x, hx⟩)
    have htarg_card : targA.card = n + 3 * E.card := by
      have : targA = (targetF E).image (fun f => tr A (asWord f)) := by
        simp [targA, Finset.image_image, Function.comp_def]
      rw [this, Finset.card_image_of_injOn hinjT, htc]
    have hseed_sub : seedS ⊆ targA := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem asWord (mem_targetF_negF E i))
    have hseed_card : seedS.card = S.card := by
      have heq : seedS = S.image (fun i => tr A (asWord (negF i))) := by
        simp [seedS, Finset.image_image, Function.comp_def, asWord, negF]
      rw [heq]
      apply Finset.card_image_of_injOn
      intro i1 _ i2 _ hEq
      exact negF_inj (hinjT (mem_targetF_negF E i1) (mem_targetF_negF E i2) hEq)
    have hdiff_card : (targA \ bankA).card = n + 3 * E.card - S.card := by
      have heq : targA \ bankA = targA \ seedS := by
        rw [hbank_eq]
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨huT, hnb⟩; exact ⟨huT, fun h => hnb (Or.inr h)⟩
        · rintro ⟨huT, hns⟩
          exact ⟨huT, fun h => h.elim (fun hr => Finset.disjoint_left.mp hdisTR huT hr) hns⟩
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hseed_sub, htarg_card, hseed_card]
    constructor
    · rintro ⟨C, hm, hr, ho, hsz, hcomp⟩
      refine ⟨?_, ?_⟩
      · intro j
        by_contra hno
        push Not at hno
        obtain ⟨i0, hi0⟩ := onto j
        obtain ⟨x, hx, hdis, hhi⟩ := htested j
        have hle : ∀ k, (L.map (fun g => g x)).getD k false = true →
            (L.map (fun g => g (x ∪ block color j))).getD k false = true := by
          intro k hk
          by_cases hklt : k < L.length
          · rw [map_getD_lt L (fun g => g x) k hklt false] at hk
            rw [map_getD_lt L (fun g => g (x ∪ block color j)) k hklt false]
            have hmem : L[k] ∈ (rawF E).image asWord ∪ S.image (fun (i : Fin n) (u : W n) => !(decide (i ∈ u))) :=
              Finset.mem_toList.mp (List.getElem_mem hklt)
            rcases Finset.mem_union.mp hmem with hr_ | hs_
            · obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp hr_
              rw [← hfeq] at hk ⊢
              exact raw_mono_on_switch part hdis f hf hk
            · obtain ⟨i, hiS, hieq⟩ := Finset.mem_image.mp hs_
              have hci : color i ≠ j := hno i hiS
              have hiff : i ∈ x ∪ block color j ↔ i ∈ x := by simp [block, hci]
              rw [← hieq] at hk ⊢
              simpa [hiff] using hk
          · rw [List.getD_eq_default _ _ (by simp; omega)] at hk
            cases hk
        obtain ⟨w, _, hw⟩ := hcomp (asWord (negF i0)) (Finset.mem_image_of_mem asWord (mem_targetF_negF E i0))
        have hmono := wires_mono C hm _ _ (by simp) hle w
        rw [hw x hx, hw (x ∪ block color j) hhi] at hmono
        have h1 : i0 ∉ x := fun h => Finset.disjoint_left.mp hdis h (by simp [block, hi0])
        have h2 : i0 ∈ x ∪ block color j := Finset.mem_union_right _ (by simp [block, hi0])
        have hbad := hmono (by simp [asWord, negF, h1])
        simp [asWord, negF, h2] at hbad
      · have hlb := pigeonhole_lb A L ((targetF E).image asWord) C hcomp
        have : (targA \ bankA).card ≤ C.size := hlb
        omega
    · rintro ⟨hcov, hp⟩
      obtain ⟨C, hm, hr, ho, hsz, hcomp⟩ := greedy_build E color part A S hcov
      exact ⟨C, hm, hr, ho, hsz.trans (by rw [hdiff_card]; exact hp), hcomp⟩

private lemma cube_dirs_le_card {c : Nat} :
    ∀ (m : Nat) (F : Finset (Finset (Fin c))), F.card = m → F.Nonempty →
      (Finset.univ.filter (fun j : Fin c => ∃ S ∈ F, j ∉ S ∧ insert j S ∈ F)).card + 1 ≤ F.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hcard hne
    set D := Finset.univ.filter (fun j : Fin c => ∃ S ∈ F, j ∉ S ∧ insert j S ∈ F)
    by_cases hD : D.Nonempty
    · obtain ⟨j, hj⟩ := hD
      obtain ⟨S0, hS0, hjS0, hS1⟩ := (Finset.mem_filter.mp hj).2
      let F0 := F.filter (fun S => j ∉ S)
      let F1 := F.filter (fun S => j ∈ S)
      have hF0ne : F0.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨hS0, hjS0⟩⟩
      have hF1ne : F1.Nonempty := ⟨insert j S0, Finset.mem_filter.mpr ⟨hS1, Finset.mem_insert_self j S0⟩⟩
      have hdis : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]
        intro S h0 h1
        exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      have hunion : F0 ∪ F1 = F := by
        ext S
        simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
        tauto
      have hsum : F0.card + F1.card = F.card := by
        rw [← Finset.card_union_of_disjoint hdis, hunion]
      have hlt0 : F0.card < m := by have := hF1ne.card_pos; omega
      have hlt1 : F1.card < m := by have := hF0ne.card_pos; omega
      have ih0 := ih F0.card hlt0 F0 rfl hF0ne
      have ih1 := ih F1.card hlt1 F1 rfl hF1ne
      let D0 := Finset.univ.filter (fun k : Fin c => ∃ S ∈ F0, k ∉ S ∧ insert k S ∈ F0)
      let D1 := Finset.univ.filter (fun k : Fin c => ∃ S ∈ F1, k ∉ S ∧ insert k S ∈ F1)
      have hsub : D.erase j ⊆ D0 ∪ D1 := by
        intro k hk
        obtain ⟨hkne, hkD⟩ := Finset.mem_erase.mp hk
        obtain ⟨S, hSF, hkS, hkin⟩ := (Finset.mem_filter.mp hkD).2
        by_cases hjS : j ∈ S
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, S, Finset.mem_filter.mpr ⟨hSF, hjS⟩, hkS,
            Finset.mem_filter.mpr ⟨hkin, Finset.mem_insert_of_mem hjS⟩⟩
        · apply Finset.mem_union_left
          have hjins : j ∉ insert k S := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hS'
            · exact hkne rfl
            · exact hjS hS'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, S, Finset.mem_filter.mpr ⟨hSF, hjS⟩, hkS,
            Finset.mem_filter.mpr ⟨hkin, hjins⟩⟩
      have hDcard : D.card ≤ D0.card + D1.card + 1 := by
        have h1 : (D.erase j).card ≤ (D0 ∪ D1).card := Finset.card_le_card hsub
        have h2 : (D0 ∪ D1).card ≤ D0.card + D1.card := Finset.card_union_le D0 D1
        have h3 : (D.erase j).card + 1 = D.card := Finset.card_erase_add_one hj
        omega
      change D0.card + 1 ≤ F0.card at ih0
      change D1.card + 1 ≤ F1.card at ih1
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hD
      rw [hD, Finset.card_empty]
      have := hne.card_pos
      omega

private def phi {n c : Nat} (color : Fin n → Fin c) (x : W n) : W n :=
  x.filter (fun i => ¬ (block color (color i) ⊆ x))

private def hiSet {n c : Nat} (color : Fin n → Fin c) (x : W n) : Finset (Fin c) :=
  Finset.univ.filter (fun j => block color j ⊆ x)

private lemma phi_hiSet_inj {n c : Nat} (color : Fin n → Fin c) :
    Function.Injective (fun x : W n => (phi color x, hiSet color x)) := by
  intro x y h
  have h1 : phi color x = phi color y := congrArg Prod.fst h
  have h2 : hiSet color x = hiSet color y := congrArg Prod.snd h
  ext i
  by_cases hb : block color (color i) ⊆ x
  · have hby : block color (color i) ⊆ y := by
      have hm : color i ∈ hiSet color x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [h2] at hm
      exact (Finset.mem_filter.mp hm).2
    have him : i ∈ block color (color i) := by simp [block]
    exact ⟨fun _ => hby him, fun _ => hb him⟩
  · have hby : ¬ (block color (color i) ⊆ y) := by
      intro hsub
      have hm : color i ∈ hiSet color y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
      rw [← h2] at hm
      exact hb (Finset.mem_filter.mp hm).2
    have hix : i ∈ x ↔ i ∈ phi color x := by simp [phi, hb]
    have hiy : i ∈ y ↔ i ∈ phi color y := by simp [phi, hby]
    rw [hix, h1, ← hiy]

private lemma phi_union_block {n c : Nat} (color : Fin n → Fin c) (j : Fin c)
    (x : W n) (hdis : Disjoint x (block color j)) :
    phi color (x ∪ block color j) = phi color x := by
  ext i
  simp only [phi, Finset.mem_filter, Finset.mem_union]
  by_cases hc : color i = j
  · have him : i ∈ block color j := by simp [block, hc]
    have hnot : i ∉ x := fun hx => Finset.disjoint_left.mp hdis hx him
    have hsub : block color (color i) ⊆ x ∪ block color j := by
      rw [hc]; exact Finset.subset_union_right
    simp [hnot, hsub]
  · have hsub_iff : block color (color i) ⊆ x ∪ block color j ↔ block color (color i) ⊆ x := by
      constructor
      · intro hsub k hk
        rcases Finset.mem_union.mp (hsub hk) with hkx | hkb
        · exact hkx
        · have hck : color k = color i := (Finset.mem_filter.mp hk).2
          have hcj : color k = j := (Finset.mem_filter.mp hkb).2
          exact False.elim (hc (hck.symm.trans hcj))
      · exact fun hsub => hsub.trans Finset.subset_union_left
    simp [block, hc, hsub_iff]

private lemma hiSet_union_block {n c : Nat} (color : Fin n → Fin c) (onto : Function.Surjective color)
    (j : Fin c) (x : W n) (hdis : Disjoint x (block color j)) :
    j ∉ hiSet color x ∧ hiSet color (x ∪ block color j) = insert j (hiSet color x) := by
  constructor
  · intro hm
    have hsub := (Finset.mem_filter.mp hm).2
    obtain ⟨i, hi⟩ := onto j
    have hib : i ∈ block color j := by simp [block, hi]
    exact Finset.disjoint_left.mp hdis (hsub hib) hib
  · ext k
    simp only [hiSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkj : k = j
    · subst hkj
      simp [Finset.subset_union_right]
    · simp only [hkj, false_or]
      constructor
      · intro hsub i hi
        rcases Finset.mem_union.mp (hsub hi) with hix | hib
        · exact hix
        · have h1 : color i = k := (Finset.mem_filter.mp hi).2
          have h2 : color i = j := (Finset.mem_filter.mp hib).2
          exact False.elim (hkj (h1.symm.trans h2))
      · exact fun hsub => hsub.trans Finset.subset_union_left

private lemma collapse_card_le {n c : Nat} (color : Fin n → Fin c) (onto : Function.Surjective color)
    (A : Finset (W n))
    (htested : ∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A) :
    (A.image (phi color)).card + c ≤ A.card := by
  let U := A.image (phi color)
  let F : W n → Finset (Finset (Fin c)) := fun u => (A.filter (fun x => phi color x = u)).image (hiSet color)
  let D : W n → Finset (Fin c) := fun u =>
    Finset.univ.filter (fun j : Fin c => ∃ S ∈ F u, j ∉ S ∧ insert j S ∈ F u)
  have hFcard : ∀ u ∈ U, (F u).card = (A.filter (fun x => phi color x = u)).card := by
    intro u _
    apply Finset.card_image_of_injOn
    intro x hx y hy hhi
    have hpx := (Finset.mem_filter.mp hx).2
    have hpy := (Finset.mem_filter.mp hy).2
    exact phi_hiSet_inj color (Prod.ext (hpx.trans hpy.symm) hhi)
  have hFne : ∀ u ∈ U, (F u).Nonempty := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨hiSet color x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hcov : (Finset.univ : Finset (Fin c)) ⊆ U.biUnion D := by
    intro j _
    obtain ⟨x, hx, hdis, hhi⟩ := htested j
    have hu : phi color x ∈ U := Finset.mem_image_of_mem _ hx
    apply Finset.mem_biUnion.mpr
    refine ⟨phi color x, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    obtain ⟨hnot, hins⟩ := hiSet_union_block color onto j x hdis
    have hphi := phi_union_block color j x hdis
    refine ⟨hiSet color x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩), hnot, ?_⟩
    rw [← hins]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hhi, hphi⟩)
  have hc_le : c ≤ ∑ u ∈ U, (D u).card := by
    have h1 : (Finset.univ : Finset (Fin c)).card ≤ (U.biUnion D).card := Finset.card_le_card hcov
    have h2 : (U.biUnion D).card ≤ ∑ u ∈ U, (D u).card := Finset.card_biUnion_le
    simpa using h1.trans h2
  have hstep : ∀ u ∈ U, (D u).card + 1 ≤ (F u).card := fun u hu =>
    cube_dirs_le_card (F u).card (F u) rfl (hFne u hu)
  have hsum_le : ∑ u ∈ U, ((D u).card + 1) ≤ ∑ u ∈ U, (F u).card := Finset.sum_le_sum hstep
  have hsum_split : ∑ u ∈ U, ((D u).card + 1) = (∑ u ∈ U, (D u).card) + U.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_F : ∑ u ∈ U, (F u).card = A.card := by
    rw [Finset.sum_congr rfl hFcard]
    exact (Finset.card_eq_sum_card_fiberwise (f := phi color) (s := A) (t := U)
      (fun x hx => Finset.mem_image_of_mem _ hx)).symm
  change U.card + c ≤ A.card
  omega

private lemma phi_preserves_edge_funcs {n c : Nat} {E : Finset (Edge n)} {color : Fin n → Fin c}
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Edge n} (he : e ∈ E) (x : W n) :
    asWord (oz e) (phi color x) = asWord (oz e) x ∧
    asWord (zo e) (phi color x) = asWord (zo e) x ∧
    asWord (eqBit e) (phi color x) = asWord (eqBit e) x ∧
    asWord (xorBit e) (phi color x) = asWord (xorBit e) x := by
  have hce := edge_same_color part he
  by_cases hb : block color (color e.1) ⊆ x
  · have hb2 : block color (color e.2) ⊆ x := by rw [← hce]; exact hb
    have h1x : e.1 ∈ x := hb (by simp [block])
    have h2x : e.2 ∈ x := hb2 (by simp [block])
    have h1p : e.1 ∉ phi color x := by simp [phi, hb]
    have h2p : e.2 ∉ phi color x := by simp [phi, hb2]
    simp [asWord, oz, zo, eqBit, xorBit, h1x, h2x, h1p, h2p]
  · have hb2 : ¬ (block color (color e.2) ⊆ x) := by rw [← hce]; exact hb
    have h1 : e.1 ∈ phi color x ↔ e.1 ∈ x := by simp [phi, hb]
    have h2 : e.2 ∈ phi color x ↔ e.2 ∈ x := by simp [phi, hb2]
    simp [asWord, oz, zo, eqBit, xorBit, h1, h2]

private lemma rawF_image_asWord {n : Nat} (E : Finset (Edge n)) :
    (rawF E).image asWord =
      ({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun (i : Fin n) (x : W n) => decide (i ∈ x)) ∪
        E.image (fun e (x : W n) => decide (e.1 ∈ x) == decide (e.2 ∈ x)) ∪
        E.image (fun e (x : W n) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x)))) := by
  simp only [rawF, Finset.image_union, Finset.image_insert, Finset.image_singleton,
    Finset.image_image, Function.comp_def]

private lemma targetF_image_asWord {n : Nat} (E : Finset (Edge n)) :
    (targetF E).image asWord =
      (Finset.univ.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) ∪
        E.image (fun e (x : W n) => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e (x : W n) => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e (x : W n) => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) := by
  simp only [targetF, Finset.image_union, Finset.image_image, Function.comp_def]

private lemma forward_dir {n c t : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color)
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (A : Finset (W n))
    (htested : ∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A)
    (hsep : separates A E) (hcard : A.card ≤ c + t) :
    ∃ V : Fin n → Finset (Fin t),
      (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
      (∀ j : Fin c,
        ((Finset.univ.filter (fun i => color i = j)).image V ∪
          (E.filter (fun e => color e.1 = j)).image (fun e => V e.1 ∪ V e.2)).card =
        (Finset.univ.filter (fun i => color i = j)).card + (E.filter (fun e => color e.1 = j)).card) ∧
      ((E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)).card = 2 * E.card ∧
       ∀ d ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1),
         d.Nonempty ∧ ∀ e ∈ E,
           d ≠ (V e.1 \ V e.2) ∪ (V e.2 \ V e.1) ∧ d ≠ Finset.univ \ ((V e.1 \ V e.2) ∪ (V e.2 \ V e.1))) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hn0 : n = 0 := by
      by_contra hne
      exact Fin.elim0 (color ⟨0, Nat.pos_of_ne_zero hne⟩)
    subst hn0
    have hE0 : E = ∅ := by
      ext e; exact Fin.elim0 e.1
    subst hE0
    refine ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    set U := A.image (phi color)
    have hUcard : U.card + c ≤ A.card := collapse_card_le color onto A htested
    have hUle : U.card ≤ t := by omega
    obtain ⟨x0, hx0, _, _⟩ := htested ⟨0, hcpos⟩
    have hUne : U.Nonempty := ⟨phi color x0, Finset.mem_image_of_mem _ hx0⟩
    have hUpos : 0 < U.card := hUne.card_pos
    let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp : Fintype.card U = U.card)).symm
    let row : Fin t → W n := fun r =>
      if hr : r.val < U.card then (eU ⟨r.val, hr⟩).val else (eU ⟨0, hUpos⟩).val
    have hrow_surj : ∀ u ∈ U, ∃ r : Fin t, row r = u := by
      intro u hu
      obtain ⟨k, hk⟩ := eU.surjective ⟨u, hu⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hUle⟩, ?_⟩
      dsimp only [row]
      simp only [k.isLt, ↓reduceDIte]
      exact congrArg Subtype.val hk
    let V : Fin n → Finset (Fin t) := fun i => Finset.univ.filter (fun r => i ∈ row r)
    refine ⟨V, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨xj, hxj, hdis, _⟩ := htested j
      obtain ⟨r, hr⟩ := hrow_surj (phi color xj) (Finset.mem_image_of_mem _ hxj)
      refine ⟨r, ?_⟩
      intro i hi hmem
      have hir : i ∈ row r := (Finset.mem_filter.mp hmem).2
      rw [hr] at hir
      have hix : i ∈ xj := (Finset.mem_filter.mp hir).1
      exact Finset.disjoint_left.mp hdis hix (by simp [block, hi])
    · intro j
      set vs := Finset.univ.filter (fun i : Fin n => color i = j)
      set es := E.filter (fun e => color e.1 = j)
      have h_agree : ∀ (f g : F n),
          (∀ x : W n, block color j ⊆ x → asWord f x = false ∧ asWord g x = false) →
          (∀ x : W n, ¬ (block color j ⊆ x) → asWord f (phi color x) = asWord f x ∧ asWord g (phi color x) = asWord g x) →
          (∀ r : Fin t, asWord f (row r) = asWord g (row r)) →
          ∀ x ∈ A, asWord f x = asWord g x := by
        intro f g hhi hlo hrow x hx
        by_cases hb : block color j ⊆ x
        · obtain ⟨hf, hg⟩ := hhi x hb
          rw [hf, hg]
        · obtain ⟨hf, hg⟩ := hlo x hb
          obtain ⟨r, hr⟩ := hrow_surj (phi color x) (Finset.mem_image_of_mem _ hx)
          rw [← hf, ← hg, ← hr]
          exact hrow r
      have hneg_lo : ∀ i ∈ vs, ∀ x : W n, ¬ (block color j ⊆ x) →
          asWord (negF i) (phi color x) = asWord (negF i) x := by
        intro i hi x hb
        have hci : color i = j := (Finset.mem_filter.mp hi).2
        have hiff : i ∈ phi color x ↔ i ∈ x := by simp [phi, hci, hb]
        simp [asWord, negF, hiff]
      have hneg_hi : ∀ i ∈ vs, ∀ x : W n, block color j ⊆ x → asWord (negF i) x = false := by
        intro i hi x hb
        have hci : color i = j := (Finset.mem_filter.mp hi).2
        have hix : i ∈ x := hb (by simp [block, hci])
        simp [asWord, negF, hix]
      have hzz_lo : ∀ e ∈ es, ∀ x : W n, ¬ (block color j ⊆ x) →
          asWord (zz e) (phi color x) = asWord (zz e) x := by
        intro e he x hb
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have hc1 : color e.1 = j := (Finset.mem_filter.mp he).2
        have hc2 : color e.2 = j := (edge_same_color part heE).symm.trans hc1
        have h1 : e.1 ∈ phi color x ↔ e.1 ∈ x := by simp [phi, hc1, hb]
        have h2 : e.2 ∈ phi color x ↔ e.2 ∈ x := by simp [phi, hc2, hb]
        simp [asWord, zz, h1, h2]
      have hzz_hi : ∀ e ∈ es, ∀ x : W n, block color j ⊆ x → asWord (zz e) x = false := by
        intro e he x hb
        have hc1 : color e.1 = j := (Finset.mem_filter.mp he).2
        have h1x : e.1 ∈ x := hb (by simp [block, hc1])
        simp [asWord, zz, h1x]
      have hinjV : Set.InjOn V vs := by
        intro i1 hi1 i2 hi2 hV
        by_contra hne
        have hfn : negF i1 ≠ negF i2 := fun h => hne (negF_inj h)
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (negF i1) (mem_targetF_negF E i1) (negF i2) (mem_targetF_negF E i2) hfn
        apply hdiff
        refine h_agree (negF i1) (negF i2) (fun y hy => ⟨hneg_hi i1 hi1 y hy, hneg_hi i2 hi2 y hy⟩)
          (fun y hy => ⟨hneg_lo i1 hi1 y hy, hneg_lo i2 hi2 y hy⟩) (fun r => ?_) x hx
        have hr : r ∈ V i1 ↔ r ∈ V i2 := by rw [hV]
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [asWord, negF, hr]
      have hinjE : Set.InjOn (fun e : Edge n => V e.1 ∪ V e.2) es := by
        intro e1 he1 e2 he2 hV
        by_contra hne
        have he1E : e1 ∈ E := (Finset.mem_filter.mp he1).1
        have he2E : e2 ∈ E := (Finset.mem_filter.mp he2).1
        have hfn : zz e1 ≠ zz e2 := fun h => hne (zz_inj sorted he1E he2E h)
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (zz e1) (mem_targetF_zz he1E) (zz e2) (mem_targetF_zz he2E) hfn
        apply hdiff
        refine h_agree (zz e1) (zz e2) (fun y hy => ⟨hzz_hi e1 he1 y hy, hzz_hi e2 he2 y hy⟩)
          (fun y hy => ⟨hzz_lo e1 he1 y hy, hzz_lo e2 he2 y hy⟩) (fun r => ?_) x hx
        dsimp only at hV
        have hr : r ∈ V e1.1 ∪ V e1.2 ↔ r ∈ V e2.1 ∪ V e2.2 := by rw [hV]
        simp only [V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have h1 : asWord (zz e1) (row r) = true ↔ ¬ (e1.1 ∈ row r ∨ e1.2 ∈ row r) := by
          simp [asWord, zz]
        have h2 : asWord (zz e2) (row r) = true ↔ ¬ (e2.1 ∈ row r ∨ e2.2 ∈ row r) := by
          simp [asWord, zz]
        exact Bool.eq_iff_iff.mpr (by rw [h1, h2, hr])
      have hdisVE : Disjoint (vs.image V) (es.image (fun e => V e.1 ∪ V e.2)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS1
        obtain ⟨e, he, hV⟩ := Finset.mem_image.mp hS2
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have hfn : negF i ≠ zz e := negF_ne_zz sorted i heE
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (negF i) (mem_targetF_negF E i) (zz e) (mem_targetF_zz heE) hfn
        apply hdiff
        refine h_agree (negF i) (zz e) (fun y hy => ⟨hneg_hi i hi y hy, hzz_hi e he y hy⟩)
          (fun y hy => ⟨hneg_lo i hi y hy, hzz_lo e he y hy⟩) (fun r => ?_) x hx
        have hr : r ∈ V e.1 ∪ V e.2 ↔ r ∈ V i := by rw [hV]
        simp only [V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have h1 : asWord (negF i) (row r) = true ↔ ¬ (i ∈ row r) := by simp [asWord, negF]
        have h2 : asWord (zz e) (row r) = true ↔ ¬ (e.1 ∈ row r ∨ e.2 ∈ row r) := by
          simp [asWord, zz]
        exact Bool.eq_iff_iff.mpr (by rw [h1, h2, hr])
      rw [Finset.card_union_of_disjoint hdisVE, Finset.card_image_of_injOn hinjV,
        Finset.card_image_of_injOn hinjE]
    · set D1 := E.image (fun e => V e.1 \ V e.2)
      set D2 := E.image (fun e => V e.2 \ V e.1)
      have h_oz_row : ∀ e : Edge n, ∀ r : Fin t, r ∈ V e.1 \ V e.2 ↔ asWord (oz e) (row r) = true := by
        intro e r
        simp only [V, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, asWord, oz]
        by_cases h1 : e.1 ∈ row r <;> by_cases h2 : e.2 ∈ row r <;> simp [h1, h2]
      have h_zo_row : ∀ e : Edge n, ∀ r : Fin t, r ∈ V e.2 \ V e.1 ↔ asWord (zo e) (row r) = true := by
        intro e r
        simp only [V, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, asWord, zo]
        by_cases h1 : e.1 ∈ row r <;> by_cases h2 : e.2 ∈ row r <;> simp [h1, h2]
      have h_xor_row : ∀ e : Edge n, ∀ r : Fin t,
          r ∈ (V e.1 \ V e.2) ∪ (V e.2 \ V e.1) ↔ asWord (xorBit e) (row r) = true := by
        intro e r
        simp only [V, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          asWord, xorBit]
        by_cases h1 : e.1 ∈ row r <;> by_cases h2 : e.2 ∈ row r <;> simp [h1, h2]
      have h_eq_row : ∀ e : Edge n, ∀ r : Fin t,
          r ∈ Finset.univ \ ((V e.1 \ V e.2) ∪ (V e.2 \ V e.1)) ↔ asWord (eqBit e) (row r) = true := by
        intro e r
        simp only [V, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          asWord, eqBit]
        by_cases h1 : e.1 ∈ row r <;> by_cases h2 : e.2 ∈ row r <;> simp [h1, h2]
      have h_lift : ∀ f g : F n,
          (∀ x ∈ A, asWord f (phi color x) = asWord f x ∧ asWord g (phi color x) = asWord g x) →
          (∀ r : Fin t, asWord f (row r) = asWord g (row r)) →
          ∀ x ∈ A, asWord f x = asWord g x := by
        intro f g hinv hrow x hx
        obtain ⟨hf, hg⟩ := hinv x hx
        obtain ⟨r, hr⟩ := hrow_surj (phi color x) (Finset.mem_image_of_mem _ hx)
        rw [← hf, ← hg, ← hr]
        exact hrow r
      have hinj1 : Set.InjOn (fun e : Edge n => V e.1 \ V e.2) E := by
        intro e1 he1 e2 he2 hEq
        dsimp only at hEq
        by_contra hne
        have hfn : oz e1 ≠ oz e2 := fun h => hne (oz_inj sorted he1 he2 h)
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (oz e1) (mem_targetF_oz he1) (oz e2) (mem_targetF_oz he2) hfn
        apply hdiff
        refine h_lift (oz e1) (oz e2)
          (fun y _ => ⟨(phi_preserves_edge_funcs part he1 y).1, (phi_preserves_edge_funcs part he2 y).1⟩)
          (fun r => Bool.eq_iff_iff.mpr (by rw [← h_oz_row, ← h_oz_row, hEq])) x hx
      have hinj2 : Set.InjOn (fun e : Edge n => V e.2 \ V e.1) E := by
        intro e1 he1 e2 he2 hEq
        dsimp only at hEq
        by_contra hne
        have hfn : zo e1 ≠ zo e2 := fun h => hne (zo_inj sorted he1 he2 h)
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (zo e1) (mem_targetF_zo he1) (zo e2) (mem_targetF_zo he2) hfn
        apply hdiff
        refine h_lift (zo e1) (zo e2)
          (fun y _ => ⟨(phi_preserves_edge_funcs part he1 y).2.1, (phi_preserves_edge_funcs part he2 y).2.1⟩)
          (fun r => Bool.eq_iff_iff.mpr (by rw [← h_zo_row, ← h_zo_row, hEq])) x hx
      have hdis12 : Disjoint D1 D2 := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hd1
        obtain ⟨e2, he2, hEq⟩ := Finset.mem_image.mp hd2
        have hfn : oz e1 ≠ zo e2 := oz_ne_zo sorted he1 he2
        obtain ⟨x, hx, hdiff⟩ := hsep.1 (oz e1) (mem_targetF_oz he1) (zo e2) (mem_targetF_zo he2) hfn
        apply hdiff
        refine h_lift (oz e1) (zo e2)
          (fun y _ => ⟨(phi_preserves_edge_funcs part he1 y).1, (phi_preserves_edge_funcs part he2 y).2.1⟩)
          (fun r => Bool.eq_iff_iff.mpr (by rw [← h_oz_row, ← h_zo_row, hEq])) x hx
      refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis12, Finset.card_image_of_injOn hinj1,
          Finset.card_image_of_injOn hinj2]
        omega
      · intro d hd
        have hcheck : ∀ (f : F n), f ∈ targetF E →
            (∀ x ∈ A, asWord f (phi color x) = asWord f x) →
            (∀ r : Fin t, r ∈ d ↔ asWord f (row r) = true) →
            d.Nonempty ∧ ∀ e' ∈ E, d ≠ (V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1) ∧
              d ≠ Finset.univ \ ((V e'.1 \ V e'.2) ∪ (V e'.2 \ V e'.1)) := by
          intro f hf hinv hrep_d
          refine ⟨?_, ?_⟩
          · by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            obtain ⟨x, hx, hdiff⟩ := hsep.2 f hf (fun _ => false) (mem_rawF_false E)
            apply hdiff
            refine h_lift f (fun _ => false) (fun y hy => ⟨hinv y hy, rfl⟩) (fun r => ?_) x hx
            have hr : r ∉ d := by rw [hemp]; simp
            have hff : asWord f (row r) ≠ true := fun ht => hr ((hrep_d r).mpr ht)
            cases hv : asWord f (row r)
            · rfl
            · exact False.elim (hff hv)
          · intro e' he'
            constructor
            · intro hEq
              obtain ⟨x, hx, hdiff⟩ := hsep.2 f hf (xorBit e') (mem_rawF_xorBit he')
              apply hdiff
              refine h_lift f (xorBit e')
                (fun y hy => ⟨hinv y hy, (phi_preserves_edge_funcs part he' y).2.2.2⟩)
                (fun r => Bool.eq_iff_iff.mpr (by rw [← hrep_d, ← h_xor_row, hEq])) x hx
            · intro hEq
              obtain ⟨x, hx, hdiff⟩ := hsep.2 f hf (eqBit e') (mem_rawF_eqBit he')
              apply hdiff
              refine h_lift f (eqBit e')
                (fun y hy => ⟨hinv y hy, (phi_preserves_edge_funcs part he' y).2.2.1⟩)
                (fun r => Bool.eq_iff_iff.mpr (by rw [← hrep_d, ← h_eq_row, hEq])) x hx
        rcases Finset.mem_union.mp hd with hd1 | hd2
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd1
          exact hcheck (oz e) (mem_targetF_oz he) (fun y _ => (phi_preserves_edge_funcs part he y).1)
            (h_oz_row e)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd2
          exact hcheck (zo e) (mem_targetF_zo he) (fun y _ => (phi_preserves_edge_funcs part he y).2.1)
            (h_zo_row e)

private lemma backward_dir {n c t : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (V : Fin n → Finset (Fin t))
    (hC1 : ∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i)
    (hC2 : ∀ j : Fin c,
      ((Finset.univ.filter (fun i => color i = j)).image V ∪
        (E.filter (fun e => color e.1 = j)).image (fun e => V e.1 ∪ V e.2)).card =
      (Finset.univ.filter (fun i => color i = j)).card + (E.filter (fun e => color e.1 = j)).card)
    (hDcard : (E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)).card = 2 * E.card)
    (hDprop : ∀ d ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1),
      d.Nonempty ∧ ∀ e ∈ E,
        d ≠ (V e.1 \ V e.2) ∪ (V e.2 \ V e.1) ∧ d ≠ Finset.univ \ ((V e.1 \ V e.2) ∪ (V e.2 \ V e.1))) :
    ∃ A : Finset (W n),
      ((∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A) ∧ separates A E) ∧
      A.card ≤ c + t := by
  choose rj hrj using hC1
  let base : Fin t → W n := fun r => Finset.univ.filter (fun i => r ∈ V i)
  let sw : Fin c → W n := fun j => base (rj j) ∪ block color j
  let A : Finset (W n) := Finset.univ.image base ∪ Finset.univ.image sw
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro j
    refine ⟨base (rj j), Finset.mem_union_left _ (Finset.mem_image_of_mem base (Finset.mem_univ _)), ?_,
      Finset.mem_union_right _ (Finset.mem_image_of_mem sw (Finset.mem_univ j))⟩
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hrv : rj j ∈ V i := (Finset.mem_filter.mp hi1).2
    have hci : color i = j := (Finset.mem_filter.mp hi2).2
    exact hrj j i hci hrv
  · have hbase_mem : ∀ r : Fin t, base r ∈ A := fun r =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem base (Finset.mem_univ r))
    have hsw_mem : ∀ j : Fin c, sw j ∈ A := fun j =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem sw (Finset.mem_univ j))
    have hbase_iff : ∀ r i, i ∈ base r ↔ r ∈ V i := by intro r i; simp [base]
    have hdis_rj : ∀ j i, color i = j → i ∉ base (rj j) := by
      intro j i hci hmem; exact hrj j i hci ((hbase_iff _ _).mp hmem)
    have hdis_block : ∀ j : Fin c, Disjoint (base (rj j)) (block color j) := by
      intro j; rw [Finset.disjoint_left]; intro i hi1 hi2
      exact hdis_rj j i (Finset.mem_filter.mp hi2).2 hi1
    have hsw_iff : ∀ j i, i ∈ sw j ↔ i ∈ base (rj j) ∨ color i = j := by
      intro j i; simp [sw, block]
    have hraw_mono : ∀ g ∈ rawF E, ∀ j : Fin c,
        asWord g (base (rj j)) = true → asWord g (sw j) = true :=
      fun g hg j => raw_mono_on_switch part (hdis_block j) g hg
    have hdir_inv : ∀ e ∈ E, ∀ j : Fin c,
        asWord (oz e) (sw j) = asWord (oz e) (base (rj j)) ∧
        asWord (zo e) (sw j) = asWord (zo e) (base (rj j)) := by
      intro e he j
      by_cases hc : color e.1 = j
      · have hc2 : color e.2 = j := (edge_same_color part he).symm.trans hc
        have h1b : e.1 ∉ base (rj j) := hdis_rj j e.1 hc
        have h2b : e.2 ∉ base (rj j) := hdis_rj j e.2 hc2
        have h1s : e.1 ∈ sw j := (hsw_iff j e.1).mpr (Or.inr hc)
        have h2s : e.2 ∈ sw j := (hsw_iff j e.2).mpr (Or.inr hc2)
        simp [asWord, oz, zo, h1b, h2b, h1s, h2s]
      · have hc2 : color e.2 ≠ j := by rw [← edge_same_color part he]; exact hc
        have h1 : e.1 ∈ sw j ↔ e.1 ∈ base (rj j) := by simp [hsw_iff, hc]
        have h2 : e.2 ∈ sw j ↔ e.2 ∈ base (rj j) := by simp [hsw_iff, hc2]
        simp [asWord, oz, zo, h1, h2]
    have hneg_fall : ∀ i : Fin n, ∀ j : Fin c,
        (color i = j → asWord (negF i) (base (rj j)) = true ∧ asWord (negF i) (sw j) = false) ∧
        (color i ≠ j → asWord (negF i) (sw j) = asWord (negF i) (base (rj j))) := by
      intro i j
      constructor
      · intro hc
        have hb : i ∉ base (rj j) := hdis_rj j i hc
        have hs : i ∈ sw j := (hsw_iff j i).mpr (Or.inr hc)
        simp [asWord, negF, hb, hs]
      · intro hc
        have h1 : i ∈ sw j ↔ i ∈ base (rj j) := by simp [hsw_iff, hc]
        simp [asWord, negF, h1]
    have hzz_fall : ∀ e ∈ E, ∀ j : Fin c,
        (color e.1 = j → asWord (zz e) (base (rj j)) = true ∧ asWord (zz e) (sw j) = false) ∧
        (color e.1 ≠ j → asWord (zz e) (sw j) = asWord (zz e) (base (rj j))) := by
      intro e he j
      constructor
      · intro hc
        have hc2 : color e.2 = j := (edge_same_color part he).symm.trans hc
        have h1b : e.1 ∉ base (rj j) := hdis_rj j e.1 hc
        have h2b : e.2 ∉ base (rj j) := hdis_rj j e.2 hc2
        have h1s : e.1 ∈ sw j := (hsw_iff j e.1).mpr (Or.inr hc)
        simp [asWord, zz, h1b, h2b, h1s]
      · intro hc
        have hc2 : color e.2 ≠ j := by rw [← edge_same_color part he]; exact hc
        have h1 : e.1 ∈ sw j ↔ e.1 ∈ base (rj j) := by simp [hsw_iff, hc]
        have h2 : e.2 ∈ sw j ↔ e.2 ∈ base (rj j) := by simp [hsw_iff, hc2]
        simp [asWord, zz, h1, h2]
    have hC2_unpacked : ∀ j : Fin c,
        let vs := Finset.univ.filter (fun i => color i = j)
        let es := E.filter (fun e => color e.1 = j)
        Set.InjOn V vs ∧ Set.InjOn (fun e : Edge n => V e.1 ∪ V e.2) es ∧
          Disjoint (vs.image V) (es.image (fun e => V e.1 ∪ V e.2)) := by
      intro j
      set vs := Finset.univ.filter (fun i => color i = j)
      set es := E.filter (fun e => color e.1 = j)
      have hcard := hC2 j
      change (vs.image V ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card at hcard
      have hu := Finset.card_union_le (vs.image V) (es.image (fun e => V e.1 ∪ V e.2))
      have h1 := Finset.card_image_le (s := vs) (f := V)
      have h2 := Finset.card_image_le (s := es) (f := fun e => V e.1 ∪ V e.2)
      have h1eq : (vs.image V).card = vs.card := by omega
      have h2eq : (es.image (fun e => V e.1 ∪ V e.2)).card = es.card := by omega
      have hdis : Disjoint (vs.image V) (es.image (fun e => V e.1 ∪ V e.2)) := by
        have hcap := Finset.card_union_add_card_inter (vs.image V) (es.image (fun e => V e.1 ∪ V e.2))
        have hzero : (vs.image V ∩ es.image (fun e => V e.1 ∪ V e.2)).card = 0 := by omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
      exact ⟨Finset.card_image_iff.mp h1eq, Finset.card_image_iff.mp h2eq, hdis⟩
    have hD_unpacked : Set.InjOn (fun e : Edge n => V e.1 \ V e.2) E ∧
        Set.InjOn (fun e : Edge n => V e.2 \ V e.1) E ∧
        Disjoint (E.image (fun e => V e.1 \ V e.2)) (E.image (fun e => V e.2 \ V e.1)) := by
      have hu := Finset.card_union_le (E.image (fun e => V e.1 \ V e.2)) (E.image (fun e => V e.2 \ V e.1))
      have h1 := Finset.card_image_le (s := E) (f := fun e => V e.1 \ V e.2)
      have h2 := Finset.card_image_le (s := E) (f := fun e => V e.2 \ V e.1)
      have h1eq : (E.image (fun e => V e.1 \ V e.2)).card = E.card := by omega
      have h2eq : (E.image (fun e => V e.2 \ V e.1)).card = E.card := by omega
      have hdis : Disjoint (E.image (fun e => V e.1 \ V e.2)) (E.image (fun e => V e.2 \ V e.1)) := by
        have hcap := Finset.card_union_add_card_inter (E.image (fun e => V e.1 \ V e.2))
          (E.image (fun e => V e.2 \ V e.1))
        have hzero : (E.image (fun e => V e.1 \ V e.2) ∩ E.image (fun e => V e.2 \ V e.1)).card = 0 := by omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
      exact ⟨Finset.card_image_iff.mp h1eq, Finset.card_image_iff.mp h2eq, hdis⟩
    have hdiff_of_ne_set : ∀ (f g : F n) (S1 S2 : Finset (Fin t)),
        S1 ≠ S2 →
        (∀ r : Fin t, r ∈ S1 ↔ asWord f (base r) = true) →
        (∀ r : Fin t, r ∈ S2 ↔ asWord g (base r) = true) →
        ∃ u ∈ A, asWord f u ≠ asWord g u := by
      intro f g S1 S2 hne h1 h2
      have hex : ∃ r : Fin t, ¬ (r ∈ S1 ↔ r ∈ S2) := by
        by_contra hall
        push_neg at hall
        exact hne (Finset.ext hall)
      obtain ⟨r, hr⟩ := hex
      refine ⟨base r, hbase_mem r, ?_⟩
      intro heq
      exact hr (by rw [h1 r, h2 r, heq])
    have hdiff_fall_vs_inv : ∀ (f g : F n) (j : Fin c),
        asWord f (base (rj j)) = true → asWord f (sw j) = false →
        asWord g (sw j) = asWord g (base (rj j)) →
        ∃ u ∈ A, asWord f u ≠ asWord g u := by
      intro f g j hfb hfs hgi
      by_cases hgb : asWord g (base (rj j)) = true
      · refine ⟨sw j, hsw_mem j, ?_⟩
        rw [hfs, hgi, hgb]; decide
      · refine ⟨base (rj j), hbase_mem (rj j), ?_⟩
        rw [hfb]; exact Ne.symm hgb
    have hdiff_fall_vs_mono : ∀ (f g : F n) (j : Fin c),
        asWord f (base (rj j)) = true → asWord f (sw j) = false →
        (asWord g (base (rj j)) = true → asWord g (sw j) = true) →
        ∃ u ∈ A, asWord f u ≠ asWord g u := by
      intro f g j hfb hfs hgm
      by_cases hgb : asWord g (base (rj j)) = true
      · refine ⟨sw j, hsw_mem j, ?_⟩
        rw [hfs, hgm hgb]; decide
      · refine ⟨base (rj j), hbase_mem (rj j), ?_⟩
        rw [hfb]; exact Ne.symm hgb
    have hneg_base : ∀ i r, r ∈ Finset.univ \ V i ↔ asWord (negF i) (base r) = true := by
      intro i r; simp [asWord, negF, base]
    have hzz_base : ∀ e r, r ∈ Finset.univ \ (V e.1 ∪ V e.2) ↔ asWord (zz e) (base r) = true := by
      intro e r
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, asWord, zz, base,
        Finset.mem_filter]
      by_cases h1 : r ∈ V e.1 <;> by_cases h2 : r ∈ V e.2 <;> simp [h1, h2]
    have hoz_base : ∀ e r, r ∈ V e.1 \ V e.2 ↔ asWord (oz e) (base r) = true := by
      intro e r
      simp only [Finset.mem_sdiff, asWord, oz, base, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : r ∈ V e.1 <;> by_cases h2 : r ∈ V e.2 <;> simp [h1, h2]
    have hzo_base : ∀ e r, r ∈ V e.2 \ V e.1 ↔ asWord (zo e) (base r) = true := by
      intro e r
      simp only [Finset.mem_sdiff, asWord, zo, base, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : r ∈ V e.1 <;> by_cases h2 : r ∈ V e.2 <;> simp [h1, h2]
    have hxor_base : ∀ e r, r ∈ (V e.1 \ V e.2) ∪ (V e.2 \ V e.1) ↔ asWord (xorBit e) (base r) = true := by
      intro e r
      simp only [Finset.mem_union, Finset.mem_sdiff, asWord, xorBit, base, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : r ∈ V e.1 <;> by_cases h2 : r ∈ V e.2 <;> simp [h1, h2]
    have heq_base : ∀ e r, r ∈ Finset.univ \ ((V e.1 \ V e.2) ∪ (V e.2 \ V e.1)) ↔
        asWord (eqBit e) (base r) = true := by
      intro e r
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, asWord, eqBit, base,
        Finset.mem_filter]
      by_cases h1 : r ∈ V e.1 <;> by_cases h2 : r ∈ V e.2 <;> simp [h1, h2]
    have hcomp_ne : ∀ S1 S2 : Finset (Fin t), S1 ≠ S2 → Finset.univ \ S1 ≠ Finset.univ \ S2 := by
      intro S1 S2 hne heq
      apply hne
      ext r
      have := Finset.ext_iff.mp heq r
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      tauto
    refine ⟨?_, ?_⟩
    · intro f hf g hg hne
      simp only [targetF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf hg
      rcases hf with ((⟨i1, rfl⟩ | ⟨e1, he1, rfl⟩) | ⟨e1, he1, rfl⟩) | ⟨e1, he1, rfl⟩ <;>
        rcases hg with ((⟨i2, rfl⟩ | ⟨e2, he2, rfl⟩) | ⟨e2, he2, rfl⟩) | ⟨e2, he2, rfl⟩
      · by_cases hc : color i1 = color i2
        · have hVi : V i1 ≠ V i2 := fun hV =>
            hne (congrArg negF ((hC2_unpacked (color i1)).1 (by simp) (by simp [hc]) hV))
          exact hdiff_of_ne_set _ _ _ _ (hcomp_ne _ _ hVi) (hneg_base i1) (hneg_base i2)
        · obtain ⟨hfb, hfs⟩ := (hneg_fall i1 (color i1)).1 rfl
          exact hdiff_fall_vs_inv _ _ (color i1) hfb hfs ((hneg_fall i2 (color i1)).2 (Ne.symm hc))
      · by_cases hc : color i1 = color e2.1
        · have hVi : V i1 ≠ V e2.1 ∪ V e2.2 := fun hV => by
            have hm1 : V i1 ∈ (Finset.univ.filter (fun i => color i = color i1)).image V :=
              Finset.mem_image_of_mem V (by simp)
            have hm2 : V i1 ∈ (E.filter (fun e => color e.1 = color i1)).image (fun e => V e.1 ∪ V e.2) := by
              rw [hV]
              exact Finset.mem_image_of_mem (fun e : Fin n × Fin n => V e.1 ∪ V e.2) (by simp [he2, hc.symm])
            exact Finset.disjoint_left.mp (hC2_unpacked (color i1)).2.2 hm1 hm2
          exact hdiff_of_ne_set _ _ _ _ (hcomp_ne _ _ hVi) (hneg_base i1) (hzz_base e2)
        · obtain ⟨hfb, hfs⟩ := (hneg_fall i1 (color i1)).1 rfl
          exact hdiff_fall_vs_inv _ _ (color i1) hfb hfs ((hzz_fall e2 he2 (color i1)).2 (Ne.symm hc))
      · obtain ⟨hfb, hfs⟩ := (hneg_fall i1 (color i1)).1 rfl
        exact hdiff_fall_vs_inv _ _ (color i1) hfb hfs (hdir_inv e2 he2 (color i1)).1
      · obtain ⟨hfb, hfs⟩ := (hneg_fall i1 (color i1)).1 rfl
        exact hdiff_fall_vs_inv _ _ (color i1) hfb hfs (hdir_inv e2 he2 (color i1)).2
      · by_cases hc : color e1.1 = color i2
        · have hVi : V e1.1 ∪ V e1.2 ≠ V i2 := fun hV => by
            have hm1 : V i2 ∈ (Finset.univ.filter (fun i => color i = color i2)).image V :=
              Finset.mem_image_of_mem V (by simp)
            have hm2 : V i2 ∈ (E.filter (fun e => color e.1 = color i2)).image (fun e => V e.1 ∪ V e.2) := by
              rw [← hV]
              exact Finset.mem_image_of_mem (fun e : Fin n × Fin n => V e.1 ∪ V e.2) (by simp [he1, hc])
            exact Finset.disjoint_left.mp (hC2_unpacked (color i2)).2.2 hm1 hm2
          exact hdiff_of_ne_set _ _ _ _ (hcomp_ne _ _ hVi) (hzz_base e1) (hneg_base i2)
        · obtain ⟨hfb, hfs⟩ := (hzz_fall e1 he1 (color e1.1)).1 rfl
          exact hdiff_fall_vs_inv _ _ (color e1.1) hfb hfs ((hneg_fall i2 (color e1.1)).2 (Ne.symm hc))
      · by_cases hc : color e1.1 = color e2.1
        · have hVe : V e1.1 ∪ V e1.2 ≠ V e2.1 ∪ V e2.2 := fun hV =>
            hne (congrArg zz ((hC2_unpacked (color e1.1)).2.1 (by simp [he1]) (by simp [he2, hc]) hV))
          exact hdiff_of_ne_set _ _ _ _ (hcomp_ne _ _ hVe) (hzz_base e1) (hzz_base e2)
        · obtain ⟨hfb, hfs⟩ := (hzz_fall e1 he1 (color e1.1)).1 rfl
          exact hdiff_fall_vs_inv _ _ (color e1.1) hfb hfs ((hzz_fall e2 he2 (color e1.1)).2 (Ne.symm hc))
      · obtain ⟨hfb, hfs⟩ := (hzz_fall e1 he1 (color e1.1)).1 rfl
        exact hdiff_fall_vs_inv _ _ (color e1.1) hfb hfs (hdir_inv e2 he2 (color e1.1)).1
      · obtain ⟨hfb, hfs⟩ := (hzz_fall e1 he1 (color e1.1)).1 rfl
        exact hdiff_fall_vs_inv _ _ (color e1.1) hfb hfs (hdir_inv e2 he2 (color e1.1)).2
      · obtain ⟨hfb, hfs⟩ := (hneg_fall i2 (color i2)).1 rfl
        obtain ⟨u, hu, hd⟩ := hdiff_fall_vs_inv _ _ (color i2) hfb hfs (hdir_inv e1 he1 (color i2)).1
        exact ⟨u, hu, Ne.symm hd⟩
      · obtain ⟨hfb, hfs⟩ := (hzz_fall e2 he2 (color e2.1)).1 rfl
        obtain ⟨u, hu, hd⟩ := hdiff_fall_vs_inv _ _ (color e2.1) hfb hfs (hdir_inv e1 he1 (color e2.1)).1
        exact ⟨u, hu, Ne.symm hd⟩
      · have hVd : V e1.1 \ V e1.2 ≠ V e2.1 \ V e2.2 := fun hV =>
          hne (congrArg oz (hD_unpacked.1 he1 he2 hV))
        exact hdiff_of_ne_set _ _ _ _ hVd (hoz_base e1) (hoz_base e2)
      · have hVd : V e1.1 \ V e1.2 ≠ V e2.2 \ V e2.1 := fun hV =>
          Finset.disjoint_left.mp hD_unpacked.2.2 (Finset.mem_image_of_mem _ he1)
            (hV ▸ Finset.mem_image_of_mem _ he2)
        exact hdiff_of_ne_set _ _ _ _ hVd (hoz_base e1) (hzo_base e2)
      · obtain ⟨hfb, hfs⟩ := (hneg_fall i2 (color i2)).1 rfl
        obtain ⟨u, hu, hd⟩ := hdiff_fall_vs_inv _ _ (color i2) hfb hfs (hdir_inv e1 he1 (color i2)).2
        exact ⟨u, hu, Ne.symm hd⟩
      · obtain ⟨hfb, hfs⟩ := (hzz_fall e2 he2 (color e2.1)).1 rfl
        obtain ⟨u, hu, hd⟩ := hdiff_fall_vs_inv _ _ (color e2.1) hfb hfs (hdir_inv e1 he1 (color e2.1)).2
        exact ⟨u, hu, Ne.symm hd⟩
      · have hVd : V e1.2 \ V e1.1 ≠ V e2.1 \ V e2.2 := fun hV =>
          Finset.disjoint_left.mp hD_unpacked.2.2 (Finset.mem_image_of_mem _ he2)
            (hV.symm ▸ Finset.mem_image_of_mem _ he1)
        exact hdiff_of_ne_set _ _ _ _ hVd (hzo_base e1) (hoz_base e2)
      · have hVd : V e1.2 \ V e1.1 ≠ V e2.2 \ V e2.1 := fun hV =>
          hne (congrArg zo (hD_unpacked.2.1 he1 he2 hV))
        exact hdiff_of_ne_set _ _ _ _ hVd (hzo_base e1) (hzo_base e2)
    · intro f hf g hg
      simp only [targetF, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · obtain ⟨hfb, hfs⟩ := (hneg_fall i (color i)).1 rfl
        exact hdiff_fall_vs_mono _ _ (color i) hfb hfs (hraw_mono g hg (color i))
      · obtain ⟨hfb, hfs⟩ := (hzz_fall e he (color e.1)).1 rfl
        exact hdiff_fall_vs_mono _ _ (color e.1) hfb hfs (hraw_mono g hg (color e.1))
      · have hmemD : V e.1 \ V e.2 ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1) :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
        obtain ⟨hdne, hdu⟩ := hDprop (V e.1 \ V e.2) hmemD
        simp only [rawF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at hg
        rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
        · obtain ⟨r, hr⟩ := hdne
          refine ⟨base r, hbase_mem r, ?_⟩
          rw [(hoz_base e r).mp hr]; simp [asWord]
        · refine ⟨base (rj (color e.1)), hbase_mem _, ?_⟩
          have h1 : e.1 ∉ base (rj (color e.1)) := hdis_rj (color e.1) e.1 rfl
          simp [asWord, oz, h1]
        · have hinv := (hdir_inv e he (color i)).1
          have hb : asWord (pos i) (base (rj (color i))) = false := by
            simp [asWord, pos, hdis_rj (color i) i rfl]
          have hs : asWord (pos i) (sw (color i)) = true := by
            simp [asWord, pos, (hsw_iff (color i) i).mpr (Or.inr rfl)]
          by_cases hval : asWord (oz e) (base (rj (color i))) = true
          · refine ⟨base (rj (color i)), hbase_mem _, ?_⟩
            rw [hval, hb]; decide
          · refine ⟨sw (color i), hsw_mem _, ?_⟩
            rw [hinv, hs]; exact hval
        · exact hdiff_of_ne_set _ _ _ _ (hdu e' he').2 (hoz_base e) (heq_base e')
        · exact hdiff_of_ne_set _ _ _ _ (hdu e' he').1 (hoz_base e) (hxor_base e')
      · have hmemD : V e.2 \ V e.1 ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
        obtain ⟨hdne, hdu⟩ := hDprop (V e.2 \ V e.1) hmemD
        simp only [rawF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_univ, true_and] at hg
        rcases hg with ((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
        · obtain ⟨r, hr⟩ := hdne
          refine ⟨base r, hbase_mem r, ?_⟩
          rw [(hzo_base e r).mp hr]; simp [asWord]
        · refine ⟨base (rj (color e.1)), hbase_mem _, ?_⟩
          have h2 : e.2 ∉ base (rj (color e.1)) := hdis_rj (color e.1) e.2 (edge_same_color part he).symm
          simp [asWord, zo, h2]
        · have hinv := (hdir_inv e he (color i)).2
          have hb : asWord (pos i) (base (rj (color i))) = false := by
            simp [asWord, pos, hdis_rj (color i) i rfl]
          have hs : asWord (pos i) (sw (color i)) = true := by
            simp [asWord, pos, (hsw_iff (color i) i).mpr (Or.inr rfl)]
          by_cases hval : asWord (zo e) (base (rj (color i))) = true
          · refine ⟨base (rj (color i)), hbase_mem _, ?_⟩
            rw [hval, hb]; decide
          · refine ⟨sw (color i), hsw_mem _, ?_⟩
            rw [hinv, hs]; exact hval
        · exact hdiff_of_ne_set _ _ _ _ (hdu e' he').2 (hzo_base e) (heq_base e')
        · exact hdiff_of_ne_set _ _ _ _ (hdu e' he').1 (hzo_base e) (hxor_base e')
  · have hu := Finset.card_union_le (Finset.univ.image base) (Finset.univ.image sw)
    have h1 : (Finset.univ.image base).card ≤ t := Finset.card_image_le.trans (by simp)
    have h2 : (Finset.univ.image sw).card ≤ c := Finset.card_image_le.trans (by simp)
    change (Finset.univ.image base ∪ Finset.univ.image sw).card ≤ c + t
    omega

private lemma keeps_iff_classical {n c : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color)
    (part : ∀ Z : W n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔ ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (A : Finset (W n)) :
    (∀ (S : W n) (p : Nat),
      (∃ C : Circuit, Monotone2 C ∧
        NestedCover.ReadsBack
          (({fun _ => false, fun _ => true} ∪
            Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
            S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length C ∧
        C.output <
          (({fun _ => false, fun _ => true} ∪
            Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
            S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length + C.size ∧
        C.size ≤ p ∧
        ∀ f ∈ (Finset.univ.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && @decide (e.2 ∈ x) (Classical.propDecidable _))),
          ∃ j <
            (({fun _ => false, fun _ => true} ∪
              Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
              S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length + C.size,
            ∀ x ∈ A, (C.wires ((({fun _ => false, fun _ => true} ∪
              Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
              S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.map (fun g => g x))).getD j false = f x) ↔
      (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    (∀ j : Fin c, ∃ x ∈ A, Disjoint x (block color j) ∧ x ∪ block color j ∈ A) ∧ separates A E := by
  have hbit : (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) =
      (fun (i : Fin n) (x : W n) => decide (i ∈ x)) := by
    funext i x
    by_cases h : i ∈ x <;> simp [h]
  have hraw : ({fun _ => false, fun _ => true} ∪
      Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
      E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
      E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) =
      (rawF E).image asWord := by
    rw [rawF_image_asWord E]
    have h2 : (fun (e : Edge n) (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) =
        (fun (e : Edge n) (x : W n) => decide (e.1 ∈ x) == decide (e.2 ∈ x)) := by
      funext e x; rw [congrFun (congrFun hbit e.1) x, congrFun (congrFun hbit e.2) x]
    have h3 : (fun (e : Edge n) (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _))) =
        (fun (e : Edge n) (x : W n) => !(decide (e.1 ∈ x) == decide (e.2 ∈ x))) := by
      funext e x; rw [congrFun (congrFun hbit e.1) x, congrFun (congrFun hbit e.2) x]
    rw [hbit, h2, h3]
  have hneed : (Finset.univ.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) ∪
      E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
      E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
      E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && @decide (e.2 ∈ x) (Classical.propDecidable _))) =
      (targetF E).image asWord := by
    rw [targetF_image_asWord E]
    have h1 : (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) =
        (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) := by
      funext i x; rw [congrFun (congrFun hbit i) x]
    have h2 : (fun (e : Edge n) (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) =
        (fun (e : Edge n) (x : W n) => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) := by
      funext e x; rw [congrFun (congrFun hbit e.1) x, congrFun (congrFun hbit e.2) x]
    have h3 : (fun (e : Edge n) (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) =
        (fun (e : Edge n) (x : W n) => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) := by
      funext e x; rw [congrFun (congrFun hbit e.1) x, congrFun (congrFun hbit e.2) x]
    have h4 : (fun (e : Edge n) (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && @decide (e.2 ∈ x) (Classical.propDecidable _)) =
        (fun (e : Edge n) (x : W n) => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x)) := by
      funext e x; rw [congrFun (congrFun hbit e.1) x, congrFun (congrFun hbit e.2) x]
    rw [h1, h2, h3, h4]
  have hneg : (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) =
      (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) := by
    funext i x; rw [congrFun (congrFun hbit i) x]
  rw [hraw, hneed, hneg]
  exact keeps_iff_tested_separates E color sorted onto part A

theorem main :
    ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
      (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
      (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
        ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let W := Finset (Fin n)
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
      let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
        E.image same ∪ E.image (fun e x => !(same e x))
      let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
        E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
      let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
      ∀ t : Nat, (∃ A : Finset W, keeps A ∧ A.card ≤ c+t) ↔
        ∃ V : Fin n → Finset (Fin t),
          (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
          (∀ j : Fin c,
            let vs := Finset.univ.filter (fun i => color i = j)
            let es := E.filter (fun e => color e.1 = j)
            ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
          (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
           D.card = 2*E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
             let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
             d ≠ u ∧ d ≠ Finset.univ \ u) := by
  intro n c E color sorted onto part
  dsimp only
  intro t
  constructor
  · rintro ⟨A, hkeeps, hcard⟩
    have hkeeps' : (∀ (S : W n) (p : Nat),
      (∃ C : Circuit, Monotone2 C ∧
        NestedCover.ReadsBack
          (({fun _ => false, fun _ => true} ∪
            Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
            S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length C ∧
        C.output <
          (({fun _ => false, fun _ => true} ∪
            Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
            E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
            S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length + C.size ∧
        C.size ≤ p ∧
        ∀ f ∈ (Finset.univ.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) && !(@decide (e.2 ∈ x) (Classical.propDecidable _))) ∪
          E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _)) && @decide (e.2 ∈ x) (Classical.propDecidable _))),
          ∃ j <
            (({fun _ => false, fun _ => true} ∪
              Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
              S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.length + C.size,
            ∀ x ∈ A, (C.wires ((({fun _ => false, fun _ => true} ∪
              Finset.univ.image (fun (i : Fin n) (x : W n) => @decide (i ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => @decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)) ∪
              E.image (fun e (x : W n) => !(@decide (e.1 ∈ x) (Classical.propDecidable _) == @decide (e.2 ∈ x) (Classical.propDecidable _)))) ∪
              S.image (fun (i : Fin n) (x : W n) => !(@decide (i ∈ x) (Classical.propDecidable _)))).toList.map (fun g => g x))).getD j false = f x) ↔
      (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
      convert hkeeps
    obtain ⟨htested, hsep⟩ := (keeps_iff_classical E color sorted onto part A).mp hkeeps'
    convert forward_dir E color sorted onto part A htested hsep hcard
  · rintro ⟨V, hC1, hC2, hDcard, hDprop⟩
    have hC2' : ∀ j : Fin c,
        ((Finset.univ.filter (fun i => color i = j)).image V ∪
          (E.filter (fun e => color e.1 = j)).image (fun e => V e.1 ∪ V e.2)).card =
        (Finset.univ.filter (fun i => color i = j)).card + (E.filter (fun e => color e.1 = j)).card := by
      intro j; convert hC2 j
    have hDcard' : (E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)).card = 2 * E.card := by
      convert hDcard
    have hDprop' : ∀ d ∈ E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1),
        d.Nonempty ∧ ∀ e ∈ E,
          d ≠ (V e.1 \ V e.2) ∪ (V e.2 \ V e.1) ∧ d ≠ Finset.univ \ ((V e.1 \ V e.2) ∪ (V e.2 \ V e.1)) := by
      convert hDprop
    obtain ⟨A, ⟨htested, hsep⟩, hcard⟩ := backward_dir E color part V hC1 hC2' hDcard' hDprop'
    refine ⟨A, ?_, hcard⟩
    convert (keeps_iff_classical E color sorted onto part A).mpr ⟨htested, hsep⟩

end

end PEqualNP.Outside.L_meta_53193_aux

theorem PEqualNP.Outside.L_meta_53193 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  ∀ t : Nat, (∃ A : Finset W, keeps A ∧ A.card ≤ c+t) ↔
    ∃ V : Fin n → Finset (Fin t),
      (∀ j : Fin c, ∃ r : Fin t, ∀ i, color i = j → r ∉ V i) ∧
      (∀ j : Fin c,
        let vs := Finset.univ.filter (fun i => color i = j)
        let es := E.filter (fun e => color e.1 = j)
        ((vs.image V) ∪ es.image (fun e => V e.1 ∪ V e.2)).card = vs.card + es.card) ∧
      (let D := E.image (fun e => V e.1 \ V e.2) ∪ E.image (fun e => V e.2 \ V e.1)
       D.card = 2*E.card ∧ ∀ d ∈ D, d.Nonempty ∧ ∀ e ∈ E,
         let u := (V e.1 \ V e.2) ∪ (V e.2 \ V e.1)
         d ≠ u ∧ d ≠ Finset.univ \ u) :=
  PEqualNP.Outside.L_meta_53193_aux.main
