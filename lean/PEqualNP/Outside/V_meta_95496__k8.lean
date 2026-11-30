import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95496__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def T : Nat := 26307949053474312802282684212909333
private def f (x : Fin 7 → Bool) : Bool := T.testBit (tableIndex x)

private def witC : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.not, [13]⟩], 14⟩

private lemma witC_fanIn : FanInTwo witC := by
  intro g hg
  simp only [witC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

private lemma witC_size : witC.size ≤ 8 := by decide

private lemma vec7 (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i; fin_cases i <;> rfl

private lemma witC_eval_bits :
    ∀ a0 a1 a2 a3 a4 a5 a6 : Bool,
      witC.eval (List.ofFn ![a0, a1, a2, a3, a4, a5, a6]) = f ![a0, a1, a2, a3, a4, a5, a6] := by
  decide

private lemma witC_eval : ∀ x : Fin 7 → Bool, witC.eval (List.ofFn x) = f x := by
  intro x
  rw [vec7 x]
  exact witC_eval_bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private def gateDep (L : List (Finset (Fin 7))) (g : Gate) : Finset (Fin 7) :=
  match g.op, g.inputs with
  | GateOp.not, a :: _ => L.getD a ∅
  | GateOp.not, [] => ∅
  | GateOp.and, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.and, [a] => L.getD a ∅
  | GateOp.or, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.or, [a] => L.getD a ∅
  | _, _ => ∅

private def depWires (gs : List Gate) (L : List (Finset (Fin 7))) : List (Finset (Fin 7)) :=
  gs.foldl (fun acc g => acc ++ [gateDep acc g]) L

private def initDep : List (Finset (Fin 7)) := List.ofFn fun i : Fin 7 => {i}

private def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | GateOp.and, [_, _] => true
  | GateOp.or, [_, _] => true
  | _, _ => false

private def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

private def isOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def countBin : List Gate → Nat
  | [] => 0
  | g :: gs => (if isBin g then 1 else 0) + countBin gs

private def countNot : List Gate → Nat
  | [] => 0
  | g :: gs => (if isNot g then 1 else 0) + countNot gs

private lemma countBin_add_countNot (gs : List Gate) :
    countBin gs + countNot gs ≤ gs.length := by
  induction gs with
  | nil => simp [countBin, countNot]
  | cons g gs ih =>
    simp only [countBin, countNot, List.length_cons]
    have hdisj : ¬ (isBin g = true ∧ isNot g = true) := by
      rcases g with ⟨op, ins⟩
      cases op <;> simp [isBin, isNot]
    cases hb : isBin g <;> cases hn : isNot g <;> simp_all <;> omega

private lemma getD_snoc {α : Type _} (L : List α) (v d : α) (j : Nat) :
    (L ++ [v]).getD j d = if j < L.length then L.getD j d else if j = L.length then v else d := by
  by_cases h1 : j < L.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]
  · rw [if_neg h1]
    by_cases h2 : j = L.length
    · subst h2; simp
    · rw [if_neg h2, List.getD_eq_default]
      simp; omega

private lemma getD_ofFn_lt {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : j < n) :
    (List.ofFn fn).getD j d = fn ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]

private lemma getD_ofFn_ge {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : n ≤ j) :
    (List.ofFn fn).getD j d = d := by
  rw [List.getD_eq_default]; simp [hj]

private def MonotoneOn (S : Finset (Fin 7)) (p : Fin 7 → Bool) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool,
    (∀ i ∈ S, x i = p i → y i = p i) → u x = true → u y = true

private def DepOnly (S : Finset (Fin 7)) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool, (∀ i ∈ S, x i = y i) → u x = u y

private def ROInter (S : Finset (Fin 7)) (p : Fin 7 → Bool) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool,
    u x = true → u y = false →
    (∀ i ∈ S, x i = p i → u (Function.update x i (!p i)) = false) →
    (∀ i ∈ S, y i ≠ p i → u (Function.update y i (p i)) = true) →
    (S.filter fun i => x i = p i ∧ y i ≠ p i).card ≤ 1

private def UnateRO (S : Finset (Fin 7)) (u : (Fin 7 → Bool) → Bool) : Prop :=
  DepOnly S u ∧ ∃ p : Fin 7 → Bool, MonotoneOn S p u ∧ ROInter S p u

private lemma unateRO_const (b : Bool) : UnateRO ∅ (fun _ => b) := by
  refine ⟨fun _ _ _ => rfl, fun _ => true, fun _ _ _ h => h, ?_⟩
  intro _ _ _ _ _ _; simp

private lemma unateRO_var (k : Fin 7) : UnateRO {k} (fun x => x k) := by
  refine ⟨fun x y h => h k (by simp), fun _ => true, ?_, ?_⟩
  · intro x y h hx; exact h k (by simp) hx
  · intro _ _ _ _ _ _
    exact (Finset.card_filter_le _ _).trans (by simp)

private lemma bool_ne_eq_not (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

private lemma unateRO_not {S : Finset (Fin 7)} {u : (Fin 7 → Bool) → Bool} (h : UnateRO S u) :
    UnateRO S (fun x => !(u x)) := by
  obtain ⟨hdep, p, hmon, hro⟩ := h
  refine ⟨fun x y hxy => by dsimp only; rw [hdep x y hxy], fun i => !(p i), ?_, ?_⟩
  · intro x y hxy hx
    dsimp only at hxy hx ⊢
    have hux : u x = false := by cases h1 : u x <;> simp_all
    cases huy : u y
    · rfl
    · exfalso
      have hdom : ∀ i ∈ S, y i = p i → x i = p i := by
        intro i hi hyi
        by_contra hxi
        have h1 : x i = !p i := (bool_ne_eq_not _ _).mp hxi
        have h2 : y i = !p i := hxy i hi h1
        rw [hyi] at h2
        cases p i <;> simp at h2
      have := hmon y x hdom huy
      rw [this] at hux; cases hux
  · intro x y hnx hny hmin hmax
    dsimp only at hnx hny hmin hmax ⊢
    have hux : u x = false := by cases h1 : u x <;> simp_all
    have huy : u y = true := by cases h1 : u y <;> simp_all
    have hmin' : ∀ i ∈ S, y i = p i → u (Function.update y i (!p i)) = false := by
      intro i hi hyi
      have h1 : y i ≠ !p i := by rw [hyi]; cases p i <;> decide
      have h2 := hmax i hi h1
      cases h3 : u (Function.update y i (!p i)) <;> simp_all
    have hmax' : ∀ i ∈ S, x i ≠ p i → u (Function.update x i (p i)) = true := by
      intro i hi hxi
      have h1 : x i = !p i := (bool_ne_eq_not _ _).mp hxi
      have h2 := hmin i hi h1
      rw [Bool.not_not] at h2
      cases h3 : u (Function.update x i (p i)) <;> simp_all
    have hcard := hro y x huy hux hmin' hmax'
    have hfeq : (S.filter fun i => x i = !p i ∧ y i ≠ !p i) =
        (S.filter fun i => y i = p i ∧ x i ≠ p i) := by
      ext i; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hi, h1, h2⟩
        exact ⟨hi, by cases hy : y i <;> cases hp : p i <;> simp_all, by rw [h1]; cases p i <;> decide⟩
      · rintro ⟨hi, h1, h2⟩
        exact ⟨hi, (bool_ne_eq_not _ _).mp h2, by rw [h1]; cases p i <;> decide⟩
    rw [hfeq]; exact hcard

private lemma roInter_and_side {A B : Finset (Fin 7)} {v1 v2 : (Fin 7 → Bool) → Bool}
    {p q1 q2 : Fin 7 → Bool} {x y : Fin 7 → Bool}
    (hAB : Disjoint A B) (hd1 : DepOnly A v1) (hd2 : DepOnly B v2)
    (hr1 : ROInter A q1 v1) (hp1 : ∀ i ∈ A, p i = q1 i)
    (hx1 : v1 x = true) (hx2 : v2 x = true) (hy1 : v1 y = false)
    (hmin : ∀ i ∈ A ∪ B, x i = p i → (v1 (Function.update x i (!p i)) && v2 (Function.update x i (!p i))) = false)
    (hmax : ∀ i ∈ A ∪ B, y i ≠ p i → (v1 (Function.update y i (p i)) && v2 (Function.update y i (p i))) = true) :
    ((A ∪ B).filter fun i => x i = p i ∧ y i ≠ p i).card ≤ 1 := by
  have hallB : ∀ j ∈ B, y j = p j := by
    intro j hj
    by_contra hnj
    have hupd := hmax j (Finset.mem_union_right _ hj) hnj
    have hv1u : v1 (Function.update y j (p j)) = v1 y :=
      hd1 _ _ fun i hi => Function.update_of_ne (fun h => by subst h; exact Finset.disjoint_left.mp hAB hi hj) _ _
    rw [hv1u, hy1] at hupd; simp at hupd
  have hmin1 : ∀ i ∈ A, x i = q1 i → v1 (Function.update x i (!q1 i)) = false := by
    intro i hi hxi
    have h1 : x i = p i := by rw [hp1 i hi]; exact hxi
    have hupd := hmin i (Finset.mem_union_left _ hi) h1
    rw [hp1 i hi] at hupd
    have hv2u : v2 (Function.update x i (!q1 i)) = v2 x :=
      hd2 _ _ fun j hj => Function.update_of_ne (fun h => by subst h; exact Finset.disjoint_left.mp hAB hi hj) _ _
    rw [hv2u, hx2, Bool.and_true] at hupd
    exact hupd
  have hmax1 : ∀ i ∈ A, y i ≠ q1 i → v1 (Function.update y i (q1 i)) = true := by
    intro i hi hyi
    have h1 : y i ≠ p i := by rw [hp1 i hi]; exact hyi
    have hupd := hmax i (Finset.mem_union_left _ hi) h1
    rw [hp1 i hi] at hupd
    exact (Bool.and_eq_true _ _).mp hupd |>.1
  have hcard := hr1 x y hx1 hy1 hmin1 hmax1
  have hfeq : ((A ∪ B).filter fun i => x i = p i ∧ y i ≠ p i) =
      (A.filter fun i => x i = q1 i ∧ y i ≠ q1 i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨ha | hb, h1, h2⟩
      · exact ⟨ha, by rw [← hp1 i ha]; exact h1, by rw [← hp1 i ha]; exact h2⟩
      · exact absurd (hallB i hb) h2
    · rintro ⟨ha, h1, h2⟩
      exact ⟨Or.inl ha, by rw [hp1 i ha]; exact h1, by rw [hp1 i ha]; exact h2⟩
  rw [hfeq]; exact hcard

private lemma unateRO_and {S1 S2 : Finset (Fin 7)} {u1 u2 : (Fin 7 → Bool) → Bool}
    (hdisj : Disjoint S1 S2) (h1 : UnateRO S1 u1) (h2 : UnateRO S2 u2) :
    UnateRO (S1 ∪ S2) (fun x => u1 x && u2 x) := by
  obtain ⟨hd1, p1, hm1, hr1⟩ := h1
  obtain ⟨hd2, p2, hm2, hr2⟩ := h2
  let p : Fin 7 → Bool := fun i => if i ∈ S1 then p1 i else p2 i
  have hp1 : ∀ i ∈ S1, p i = p1 i := fun i hi => if_pos hi
  have hp2 : ∀ i ∈ S2, p i = p2 i := fun i hi => if_neg (Finset.disjoint_right.mp hdisj hi)
  refine ⟨fun x y hxy => by
    dsimp only
    rw [hd1 x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
        hd2 x y (fun i hi => hxy i (Finset.mem_union_right _ hi))], p, ?_, ?_⟩
  · intro x y hxy hux
    dsimp only at hux ⊢
    have hx1 : u1 x = true := (Bool.and_eq_true _ _).mp hux |>.1
    have hx2 : u2 x = true := (Bool.and_eq_true _ _).mp hux |>.2
    have hy1 : u1 y = true := hm1 x y (fun i hi h => by
      have := hxy i (Finset.mem_union_left _ hi) (by rw [hp1 i hi]; exact h)
      rwa [hp1 i hi] at this) hx1
    have hy2 : u2 y = true := hm2 x y (fun i hi h => by
      have := hxy i (Finset.mem_union_right _ hi) (by rw [hp2 i hi]; exact h)
      rwa [hp2 i hi] at this) hx2
    simp [hy1, hy2]
  · intro x y hx hy hmin hmax
    dsimp only at hx hy hmin hmax
    have hx1 : u1 x = true := (Bool.and_eq_true _ _).mp hx |>.1
    have hx2 : u2 x = true := (Bool.and_eq_true _ _).mp hx |>.2
    cases hy1 : u1 y
    · exact roInter_and_side (q2 := p2) hdisj hd1 hd2 hr1 hp1 hx1 hx2 hy1 hmin hmax
    · have hy2 : u2 y = false := by rw [hy1, Bool.true_and] at hy; exact hy
      rw [Finset.union_comm]
      exact roInter_and_side (q2 := p1) hdisj.symm hd2 hd1 hr2 hp2 hx2 hx1 hy2
        (fun i hi h => by
          have := hmin i (by rwa [Finset.union_comm]) h
          rwa [Bool.and_comm])
        (fun i hi h => by
          have := hmax i (by rwa [Finset.union_comm]) h
          rwa [Bool.and_comm])

private lemma unateRO_or {S1 S2 : Finset (Fin 7)} {u1 u2 : (Fin 7 → Bool) → Bool}
    (hdisj : Disjoint S1 S2) (h1 : UnateRO S1 u1) (h2 : UnateRO S2 u2) :
    UnateRO (S1 ∪ S2) (fun x => u1 x || u2 x) := by
  have h := unateRO_not (unateRO_and hdisj (unateRO_not h1) (unateRO_not h2))
  have heq : (fun x => !(!u1 x && !u2 x)) = (fun x => u1 x || u2 x) := by
    funext x; cases u1 x <;> cases u2 x <;> rfl
  rwa [heq] at h

private lemma eval_gateDep_depOnly (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (W : (Fin 7 → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      (∀ j, DepOnly (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, DepOnly ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ hD j; exact hD j
  | cons g gs ih =>
    intro L W hlen hok hD
    have hg : isOk g := hok g (by simp)
    have hgs : ∀ g' ∈ gs, isOk g' := fun g' hg' => hok g' (by simp [hg'])
    apply ih (L ++ [gateDep L g]) (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · intro x; simp [hlen x]
    · exact hgs
    · intro j x y hxy
      dsimp only
      rw [getD_snoc, getD_snoc, hlen x, hlen y]
      by_cases hj1 : j < L.length
      · rw [if_pos hj1, if_pos hj1]
        rw [getD_snoc, if_pos hj1] at hxy
        exact hD j x y hxy
      · rw [if_neg hj1, if_neg hj1]
        by_cases hj2 : j = L.length
        · rw [if_pos hj2, if_pos hj2]
          rw [getD_snoc, if_neg hj1, if_pos hj2] at hxy
          rcases hg with ⟨hop, hlenG⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl <;>
            rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp at hlenG
        · rw [if_neg hj2, if_neg hj2]

private lemma noNot_monotone (gs : List Gate) :
    ∀ (W : (Fin 7 → Bool) → List Bool),
      (∀ g ∈ gs, isOk g ∧ isNot g = false) →
      (∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        (W x).length = (W y).length ∧ ∀ j, (W x).getD j false = true → (W y).getD j false = true) →
      ∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        ∀ j, (evalWires gs (W x)).getD j false = true → (evalWires gs (W y)).getD j false = true := by
  induction gs with
  | nil => intro W _ hM x y hxy j h; exact (hM x y hxy).2 j h
  | cons g gs ih =>
    intro W hok hM
    have hg := hok g (by simp)
    apply ih (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · exact fun g' hg' => hok g' (by simp [hg'])
    · intro x y hxy
      obtain ⟨hl, hm⟩ := hM x y hxy
      refine ⟨by simp [hl], ?_⟩
      intro j hj
      rw [getD_snoc] at hj ⊢
      rw [hl] at hj
      by_cases h1 : j < (W y).length
      · rw [if_pos h1] at hj ⊢; exact hm j hj
      · rw [if_neg h1] at hj ⊢
        by_cases h2 : j = (W y).length
        · rw [if_pos h2] at hj ⊢
          rcases hg with ⟨⟨hop, _⟩, hnn⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl
          · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hj ⊢
            intro a ha; exact hm a (hj a ha)
          · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hj ⊢
            obtain ⟨_, ⟨a, ha, rfl⟩, hval⟩ := hj
            exact ⟨_, ⟨a, ha, rfl⟩, hm a hval⟩
          · simp [isNot] at hnn
        · rw [if_neg h2] at hj; cases hj

private def GoodCol (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7) : Prop :=
  ∀ j, ∀ u ∈ L.getD j ∅, ∀ v ∈ L.getD j ∅, col u = col v

private def DisjRun : List Gate → List (Finset (Fin 7)) → Prop
  | [], _ => True
  | g :: gs, L =>
      (match g.op, g.inputs with
       | GateOp.and, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
       | GateOp.or, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
       | _, _ => True) ∧ DisjRun gs (L ++ [gateDep L g])

private lemma recolor_card (col : Fin 7 → Fin 7) (ca cb : Fin 7) :
    (Finset.univ.image col).card ≤
      (Finset.univ.image (fun i => if col i = cb then ca else col i)).card + 1 := by
  let col' : Fin 7 → Fin 7 := fun i => if col i = cb then ca else col i
  have hsub : Finset.univ.image col ⊆ insert cb (Finset.univ.image col') := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases h : col i = cb
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [col', h]⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma goodCol_snoc {L : List (Finset (Fin 7))} {S : Finset (Fin 7)} {col : Fin 7 → Fin 7}
    (hL : GoodCol L col) (hS : ∀ u ∈ S, ∀ v ∈ S, col u = col v) :
    GoodCol (L ++ [S]) col := by
  intro j u hu v hv
  rw [getD_snoc] at hu hv
  by_cases h1 : j < L.length
  · rw [if_pos h1] at hu hv; exact hL j u hu v hv
  · rw [if_neg h1] at hu hv
    by_cases h2 : j = L.length
    · rw [if_pos h2] at hu hv; exact hS u hu v hv
    · rw [if_neg h2] at hu; simp at hu

private lemma goodCol_step_same {L : List (Finset (Fin 7))} {col : Fin 7 → Fin 7} {g : Gate}
    (hL : GoodCol L col) (hb : isBin g = false) : GoodCol (L ++ [gateDep L g]) col := by
  apply goodCol_snoc hL
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, gateDep] at hb ⊢
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a

private lemma coloring_bound (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7),
      GoodCol L col →
      ∃ col' : Fin 7 → Fin 7,
        GoodCol (depWires gs L) col' ∧
        (Finset.univ.image col).card ≤ (Finset.univ.image col').card + countBin gs ∧
        (¬ DisjRun gs L → (Finset.univ.image col).card + 1 ≤ (Finset.univ.image col').card + countBin gs) := by
  induction gs with
  | nil =>
    intro L col hL
    exact ⟨col, hL, by simp [countBin], fun h => absurd trivial h⟩
  | cons g gs ih =>
    intro L col hL
    cases hbin : isBin g
    · have hgood1 := goodCol_step_same hL hbin
      obtain ⟨col', hgc', hbd', hnd'⟩ := ih _ col hgood1
      refine ⟨col', hgc', ?_, ?_⟩
      · simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hbd'
      · intro hnd
        have hndTail : ¬ DisjRun gs (L ++ [gateDep L g]) := by
          intro ht; apply hnd
          rcases g with ⟨op, ins⟩
          cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin <;> exact ⟨trivial, ht⟩
        simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hnd' hndTail
    · rcases g with ⟨op, ins⟩
      have hcases : (op = GateOp.and ∨ op = GateOp.or) ∧ ∃ a b, ins = [a, b] := by
        cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin ⊢
      obtain ⟨hop, a, b, rfl⟩ := hcases
      have hdep_eq : gateDep L ⟨op, [a, b]⟩ = L.getD a ∅ ∪ L.getD b ∅ := by
        rcases hop with rfl | rfl <;> rfl
      by_cases hdisj : Disjoint (L.getD a ∅) (L.getD b ∅)
      · by_cases hneA : (L.getD a ∅).Nonempty
        · by_cases hneB : (L.getD b ∅).Nonempty
          · obtain ⟨ua, hua⟩ := hneA
            obtain ⟨ub, hub⟩ := hneB
            let col1 : Fin 7 → Fin 7 := fun i => if col i = col ub then col ua else col i
            have hL1 : GoodCol L col1 := by
              intro j u hu v hv; simp [col1, hL j u hu v hv]
            have hU1 : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, ∀ v ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col1 v := by
              have hval : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col ua := by
                intro u hu
                rcases Finset.mem_union.mp hu with ha | hb
                · have := hL a u ha ua hua; simp [col1, this]
                · have := hL b u hb ub hub; simp [col1, this]
              intro u hu v hv; rw [hval u hu, hval v hv]
            have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col1 := by
              rw [hdep_eq]; exact goodCol_snoc hL1 hU1
            obtain ⟨col', hgc', hbd', hnd'⟩ := ih _ col1 hgood1
            have hrc : (Finset.univ.image col).card ≤ (Finset.univ.image col1).card + 1 :=
              recolor_card col (col ua) (col ub)
            refine ⟨col', hgc', ?_, ?_⟩
            · simp only [countBin, hbin, ↓reduceIte]; omega
            · intro hnd
              have hndTail : ¬ DisjRun gs (L ++ [gateDep L ⟨op, [a, b]⟩]) := by
                intro ht; apply hnd; rcases hop with rfl | rfl <;> exact ⟨hdisj, ht⟩
              have := hnd' hndTail
              simp only [countBin, hbin, ↓reduceIte]; omega
          · have hemB : L.getD b ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneB
            have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
              rw [hdep_eq, hemB, Finset.union_empty]; exact goodCol_snoc hL (hL a)
            obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
            refine ⟨col', hgc', ?_, ?_⟩
            · simp only [countBin, hbin, ↓reduceIte]; omega
            · intro _; simp only [countBin, hbin, ↓reduceIte]; omega
        · have hemA : L.getD a ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
          have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
            rw [hdep_eq, hemA, Finset.empty_union]; exact goodCol_snoc hL (hL b)
          obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
          refine ⟨col', hgc', ?_, ?_⟩
          · simp only [countBin, hbin, ↓reduceIte]; omega
          · intro _; simp only [countBin, hbin, ↓reduceIte]; omega
      · obtain ⟨w, hwa, hwb⟩ := Finset.not_disjoint_iff.mp hdisj
        have hU : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, ∀ v ∈ L.getD a ∅ ∪ L.getD b ∅, col u = col v := by
          have hval : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, col u = col w := by
            intro u hu
            rcases Finset.mem_union.mp hu with ha | hb
            · exact hL a u ha w hwa
            · exact hL b u hb w hwb
          intro u hu v hv; rw [hval u hu, hval v hv]
        have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
          rw [hdep_eq]; exact goodCol_snoc hL hU
        obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
        refine ⟨col', hgc', ?_, ?_⟩
        · simp only [countBin, hbin, ↓reduceIte]; omega
        · intro _; simp only [countBin, hbin, ↓reduceIte]; omega

private lemma disjRun_unateRO (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (W : (Fin 7 → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      DisjRun gs L →
      (∀ j, UnateRO (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, UnateRO ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ _ hU j; exact hU j
  | cons g gs ih =>
    intro L W hlen hok hdisj hU
    have hg : isOk g := hok g (by simp)
    apply ih (L ++ [gateDep L g]) (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · intro x; simp [hlen x]
    · exact fun g' hg' => hok g' (by simp [hg'])
    · exact hdisj.2
    · intro j
      have heqL : (L ++ [gateDep L g]).getD j ∅ =
          if j < L.length then L.getD j ∅ else if j = L.length then gateDep L g else ∅ := getD_snoc L _ ∅ j
      have heqW : (fun x => (W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)]).getD j false) =
          if j < L.length then (fun x => (W x).getD j false)
          else if j = L.length then (fun x => g.op.eval (g.inputs.map fun i => (W x).getD i false))
          else (fun _ => false) := by
        funext x; rw [getD_snoc, hlen x]; split_ifs <;> rfl
      rw [heqL, heqW]
      by_cases h1 : j < L.length
      · rw [if_pos h1, if_pos h1]; exact hU j
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : j = L.length
        · rw [if_pos h2, if_pos h2]
          rcases hg with ⟨hop, hlenG⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl <;>
            rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · exact unateRO_const true
          · simpa [gateDep, GateOp.eval] using hU a
          · simpa [gateDep, GateOp.eval] using unateRO_and hdisj.1 (hU a) (hU b)
          · simp at hlenG
          · exact unateRO_const false
          · simpa [gateDep, GateOp.eval] using hU a
          · simpa [gateDep, GateOp.eval] using unateRO_or hdisj.1 (hU a) (hU b)
          · simp at hlenG
          · exact unateRO_const true
          · simpa [gateDep, GateOp.eval] using unateRO_not (hU a)
          · simpa [gateDep, GateOp.eval] using unateRO_not (hU a)
          · simp at hlenG
        · rw [if_neg h2, if_neg h2]; exact unateRO_const false

private def bits7 (m : Nat) : Fin 7 → Bool := fun i => Nat.testBit m i.val

private def negFlipRow : Fin 7 → Nat := ![0, 4, 2, 34, 36, 10, 10]

private lemma f_negFlip :
    ∀ i : Fin 7,
      bits7 (negFlipRow i) i = false ∧
      f (bits7 (negFlipRow i)) = true ∧
      f (Function.update (bits7 (negFlipRow i)) i true) = false := by
  decide

private def xWit : Fin 7 → Bool := fun i => !(Nat.testBit 99 i.val)
private def yWit : Fin 7 → Bool := fun i => Nat.testBit 42 i.val

private lemma wit_props :
    f xWit = true ∧ f yWit = false ∧
    (∀ i : Fin 7, xWit i = false → f (Function.update xWit i true) = false) ∧
    (∀ i : Fin 7, yWit i ≠ false → f (Function.update yWit i false) = true) ∧
    2 ≤ (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false).card := by
  decide

private lemma lower8 (t : Nat) (h : HasCircuitSize 7 f t) : 8 ≤ t := by
  by_contra hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hC7 : C.gates.length ≤ 7 := by unfold Circuit.size at hsz; omega
  have hok : ∀ g ∈ C.gates, isOk g := hfan
  have hinitLen : ∀ x : Fin 7 → Bool, (List.ofFn x).length = initDep.length := by
    intro x; simp [initDep]
  have hinitU : ∀ j, UnateRO (initDep.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) := by
    intro j
    by_cases hj : j < 7
    · have h1 : initDep.getD j ∅ = {⟨j, hj⟩} := getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj
      have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j, hj⟩) := by
        funext x; exact getD_ofFn_lt x false hj
      rw [h1, h2]; exact unateRO_var ⟨j, hj⟩
    · have h1 : initDep.getD j ∅ = ∅ := getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (by omega)
      have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
        funext x; exact getD_ofFn_ge x false (by omega)
      rw [h1, h2]; exact unateRO_const false
  have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
    have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
      (fun j => (hinitU j).1) C.output
    have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
      funext x; exact hev x
    rwa [h2] at h1
  have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    by_contra hni
    obtain ⟨_, hf0, hf1⟩ := f_negFlip i
    have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
      (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
    rw [hf0, hf1] at heq; cases heq
  have hnotPos : 1 ≤ countNot C.gates := by
    by_contra h0
    have hallNN : ∀ g ∈ C.gates, isOk g ∧ isNot g = false := by
      have hcz : countNot C.gates = 0 := by omega
      have haux : ∀ gs : List Gate, countNot gs = 0 → ∀ g ∈ gs, isNot g = false := by
        intro gs hgs; induction gs with
        | nil => intro g hg; simp at hg
        | cons g0 gs ih =>
          simp only [countNot] at hgs
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · cases h : isNot g' <;> simp_all
          · exact ih (by cases isNot g0 <;> simp_all) g' hg'
      exact fun g hg => ⟨hok g hg, haux C.gates hcz g hg⟩
    obtain ⟨hx0, hfx, hfy⟩ := f_negFlip 0
    have hxy : ∀ i : Fin 7, bits7 (negFlipRow 0) i = true → Function.update (bits7 (negFlipRow 0)) 0 true i = true := by
      intro i hi
      by_cases h0i : i = 0
      · subst h0i; simp
      · rwa [Function.update_of_ne h0i]
    have hm := noNot_monotone C.gates (fun x => List.ofFn x) hallNN (fun a b hab => by
      refine ⟨by simp, fun j hj => ?_⟩
      by_cases hj7 : j < 7
      · rw [getD_ofFn_lt a false hj7] at hj
        rw [getD_ofFn_lt b false hj7]
        exact hab ⟨j, hj7⟩ hj
      · rw [getD_ofFn_ge a false (by omega)] at hj; cases hj) _ _ hxy C.output
    have hfx' : (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).getD C.output false = true := by
      change C.eval (List.ofFn (bits7 (negFlipRow 0))) = true; rw [hev]; exact hfx
    have hfy' : (evalWires C.gates (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true))).getD C.output false = true :=
      hm hfx'
    change C.eval (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true)) = true at hfy'
    rw [hev] at hfy'; rw [hfy'] at hfy; cases hfy
  have hbinLe : countBin C.gates ≤ 6 := by
    have := countBin_add_countNot C.gates; omega
  have hinitCol : GoodCol initDep id := by
    intro j u hu v hv
    unfold initDep at hu hv
    by_cases hj : j < 7
    · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
      simp only [Finset.mem_singleton] at hu hv
      rw [hu, hv]
    · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu
      simp at hu
  obtain ⟨col', hgc', hbd', hnd'⟩ := coloring_bound C.gates initDep id hinitCol
  have hcolCard1 : (Finset.univ.image col').card = 1 := by
    have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
      hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
    have himg : Finset.univ.image col' = {col' 0} := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact hconst i
      · rintro rfl; exact ⟨0, rfl⟩
    rw [himg]; simp
  have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
  have hdisj : DisjRun C.gates initDep := by
    by_contra hnd
    have := hnd' hnd
    omega
  have hUout : UnateRO Finset.univ f := by
    have h1 := disjRun_unateRO C.gates initDep (fun x => List.ofFn x) hinitLen hok hdisj hinitU C.output
    have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
      funext x; exact hev x
    rw [houtUniv, h2] at h1; exact h1
  obtain ⟨_, p, hmon, hro⟩ := hUout
  have hpFalse : ∀ i : Fin 7, p i = false := by
    intro i
    cases hpi : p i
    · rfl
    · exfalso
      obtain ⟨hx0, hf0, hf1⟩ := f_negFlip i
      have hdom : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
          bits7 (negFlipRow i) j = p j → Function.update (bits7 (negFlipRow i)) i true j = p j := by
        intro j _ hj
        by_cases hji : j = i
        · subst hji; simp [hpi]
        · rwa [Function.update_of_ne hji]
      have := hmon (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true) hdom hf0
      rw [this] at hf1; cases hf1
  obtain ⟨hxW, hyW, hminW, hmaxW, hcardW⟩ := wit_props
  have hle1 := hro xWit yWit hxW hyW
    (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hminW i hi)
    (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hmaxW i hi)
  have hfeq : (Finset.univ.filter fun i : Fin 7 => xWit i = p i ∧ yWit i ≠ p i) =
      (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false) := by
    ext i; simp [hpFalse i]
  rw [hfeq] at hle1
  omega

end PEqualNP.Outside.V_meta_95496__k8

theorem PEqualNP.Outside.V_meta_95496__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307949053474312802282684212909333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307949053474312802282684212909333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨⟨PEqualNP.Outside.V_meta_95496__k8.witC,
    PEqualNP.Outside.V_meta_95496__k8.witC_fanIn,
    PEqualNP.Outside.V_meta_95496__k8.witC_size,
    PEqualNP.Outside.V_meta_95496__k8.witC_eval⟩,
   PEqualNP.Outside.V_meta_95496__k8.lower8⟩
