import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- Gate extension and input wires adapted from lean/PEqualNP/Outside/L_meta_53206.lean
-- at 095fa8dec1444d5b50e91d85c7cf237b531e4911.
def val (x : List Bool) (g : List Gate) (w : ℕ) : Bool :=
  ((⟨g, 0⟩ : Circuit).wires x).getD w false

def Ok (n : ℕ) (g : List Gate) : Prop :=
  (∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) ∧
  (∀ j (hj : j < g.length), ∀ i ∈ (g[j]).inputs, i < n + j)

def Ext (n : ℕ) (g g' : List Gate) : Prop :=
  Ok n g' ∧ g.length ≤ g'.length ∧ ∀ x : List Bool, x.length = n → ∀ w < n + g.length, val x g' w = val x g w

lemma wires_snoc (x : List Bool) (g : List Gate) (h : Gate) :
    (⟨g ++ [h], 0⟩ : Circuit).wires x =
      (⟨g, 0⟩ : Circuit).wires x ++ [h.op.eval (h.inputs.map fun i => val x g i)] := by
  simp [Circuit.wires, val, List.foldl_append]

lemma wires_length (x : List Bool) (g : List Gate) : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := by
  induction g using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton g h ih => rw [wires_snoc]; simp [ih]; omega

lemma Ext.refl {n g} (h : Ok n g) : Ext n g g := ⟨h, le_rfl, fun _ _ _ _ => rfl⟩

lemma Ext.trans {n g g' g''} (a : Ext n g g') (b : Ext n g' g'') : Ext n g g'' :=
  ⟨b.1, a.2.1.trans b.2.1, fun x hx w hw => by
    rw [b.2.2 x hx w (by have := a.2.1; omega), a.2.2 x hx w hw]⟩

lemma add_gate {n g} (hg : Ok n g) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ)
    (ha : a < n + g.length) (hb : b < n + g.length) :
    Ext n g (g ++ [⟨op, [a, b]⟩]) ∧ n + g.length < n + (g ++ [(⟨op, [a, b]⟩ : Gate)]).length ∧
      ∀ x : List Bool, x.length = n → val x (g ++ [⟨op, [a, b]⟩]) (n + g.length) = op.eval [val x g a, val x g b] := by
  refine ⟨⟨⟨?_, ?_⟩, by simp, ?_⟩, by simp, ?_⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact hg.1 h hh
    · rw [List.mem_singleton.1 hh]; exact ⟨hop, by simp⟩
  · intro j hj i hi
    by_cases hlt : j < g.length
    · rw [List.getElem_append_left hlt] at hi
      exact hg.2 j hlt i hi
    · have : j = g.length := by simp at hj; omega
      subst this
      simp at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x hx w hw
    unfold val
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length, hx]; exact hw)]
  · intro x hx
    have hl : ((⟨g, 0⟩ : Circuit).wires x).length = n + g.length := by rw [wires_length, hx]
    unfold val
    rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [hl])]
    simp [hl, val]


lemma val_input (x : List Bool) (g : List Gate) (i : ℕ) (hi : i < x.length) : val x g i = x.getD i false := by
  induction g using List.reverseRecOn with
  | nil => simp [val, Circuit.wires]
  | append_singleton g h ih =>
    unfold val at ih ⊢
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih


lemma reads_of_ok' {n : ℕ} {g : List Gate} (h : Ok n g) (o : ℕ) : ReadsBack n ⟨g, o⟩ := by
  intro j hj i hi
  have e : gateAt ⟨g, o⟩ j = g[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at hi
  exact h.2 j hj i hi

open Finset

lemma wire_of {α : Type} [DecidableEq (α → Bool)] (L : List (α → Bool)) (g : α → Bool) (hg : g ∈ L) (x : α) :
    L.idxOf g < L.length ∧ (L.map (fun h => h x)).getD (L.idxOf g) false = g x := by
  have lt := List.idxOf_lt_length_iff.2 hg
  refine ⟨lt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt]
  simp

/-- El circuito de entradas L tiene un cable que calcula f en todas las asignaciones. -/
def Has {α : Type} (L : List (α → Bool)) (g : List Gate) (f : α → Bool) : Prop :=
  ∃ w, w < L.length + g.length ∧ ∀ x : α, val (L.map (fun h => h x)) g w = f x

lemma Has.mono {α : Type} {L : List (α → Bool)} {g g' : List Gate} {f : α → Bool}
    (e : Ext L.length g g') (h : Has L g f) : Has L g' f := by
  obtain ⟨w, hw, hv⟩ := h
  refine ⟨w, by have := e.2.1; omega, fun x => ?_⟩
  rw [e.2.2 _ (List.length_map _) w hw]
  exact hv x

lemma Has.input {α : Type} [DecidableEq (α → Bool)] {L : List (α → Bool)} (g : List Gate) {f : α → Bool}
    (h : f ∈ L) : Has L g f := by
  refine ⟨L.idxOf f, by have := List.idxOf_lt_length_iff.2 h; omega, fun x => ?_⟩
  have w := wire_of L f h x
  rw [val_input _ g _ (by rw [List.length_map]; exact w.1)]
  exact w.2

lemma Has.gate {α : Type} {L : List (α → Bool)} {g : List Gate} (ok : Ok L.length g) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) {a b f : α → Bool} (ha : Has L g a) (hb : Has L g b)
    (hf : ∀ x, op.eval [a x, b x] = f x) :
    ∃ g', Ext L.length g g' ∧ g'.length = g.length + 1 ∧ Has L g' f := by
  obtain ⟨i, hi, vi⟩ := ha
  obtain ⟨j, hj, vj⟩ := hb
  obtain ⟨e, hw, hv⟩ := add_gate ok op hop i j hi hj
  refine ⟨_, e, by simp, L.length + g.length, hw, fun x => ?_⟩
  rw [hv _ (List.length_map _), vi, vj]
  exact hf x


-- Boolean wire monotonicity adapted from lean/PEqualNP/Outside/L_meta_53189.lean
-- at 095fa8dec1444d5b50e91d85c7cf237b531e4911.
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Wr (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x
theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) : Wr (gs ++ [g]) x = stp (Wr gs x) g := by
  simp [Wr, List.foldl_append]
theorem W_len (gs : List Gate) (x : List Bool) : (Wr gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Wr]
  | append_singleton gs g ih => rw [W_snoc]; simp [stp, ih]; omega
theorem getD_app_l (l l' : List Bool) (i : ℕ) (h : i < l.length) : (l ++ l').getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_m (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD_eq_getElem?_getD]
theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem eval_mono (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool)
    (hle : ∀ i ∈ g.inputs, w.getD i false = true → w'.getD i false = true)
    (hv : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases h with h | h <;> rw [h] at hv ⊢
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, id] at hv ⊢
    intro i hi; exact hle i hi (hv i hi)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id] at hv ⊢
    obtain ⟨v, ⟨i, hi, rfl⟩, hv⟩ := hv
    exact ⟨true, ⟨i, hi, hle i hi hv⟩, rfl⟩

theorem W_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (X Y : List Bool)
    (hl : X.length = Y.length)
    (hle : ∀ i, X.getD i false = true → Y.getD i false = true) :
    ∀ i, (Wr gs X).getD i false = true → (Wr gs Y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa [Wr] using hle
  | append_singleton gs g ih =>
    have ih' := ih (fun g' hg' => hm g' (by simp [hg']))
    intro i
    rw [W_snoc, W_snoc]
    unfold stp
    have e1 : (Wr gs X).length = X.length + gs.length := W_len _ _
    have e2 : (Wr gs Y).length = X.length + gs.length := by rw [W_len, hl]
    rcases lt_trichotomy i (X.length + gs.length) with h | h | h
    · rw [getD_app_l _ _ _ (by omega), getD_app_l _ _ _ (by omega)]; exact ih' i
    · subst h
      have a1 := getD_app_m (Wr gs X) (g.op.eval (g.inputs.map fun i => (Wr gs X).getD i false))
      have a2 := getD_app_m (Wr gs Y) (g.op.eval (g.inputs.map fun i => (Wr gs Y).getD i false))
      rw [e1] at a1
      rw [e2] at a2
      rw [a1, a2]
      exact eval_mono g (hm g (by simp)) _ _ (fun k _ => ih' k)
    · rw [getD_big _ _ (by simp [e1]; omega)]
      intro hf
      exact absurd hf (by decide)


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Keys (n : ℕ × ℕ × ℕ) := Fin n.1 ⊕ (Fin n.2.1 ⊕ Fin n.2.2)
abbrev V (n : ℕ × ℕ × ℕ) := Keys n × Bool
abbrev X (n : ℕ × ℕ × ℕ) := Finset (V n)

def bit {n} (v : V n) (x : X n) : Bool := decide (v ∈ x)
def neg {n} (v : V n) (x : X n) : Bool := !(bit v x)
def same {n} (i : Keys n) (x : X n) : Bool := bit (i,false) x == bit (i,true) x
def mixed {n} (i : Keys n) (x : X n) : Bool := !(same i x)
def zeroPair {n} (i : Keys n) (x : X n) : Bool := neg (i,false) x && neg (i,true) x
def arrow {n} (v : V n) (x : X n) : Bool := bit v x && neg (v.1,!v.2) x

def raw {n} [DecidableEq (X n → Bool)] : Finset (X n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image mixed

def need {n} [DecidableEq (X n → Bool)] : Finset (X n → Bool) :=
  Finset.univ.image neg ∪ Finset.univ.image zeroPair ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)

def Fits {α : Type} (A : Finset α) (L : List (α → Bool)) (N : Finset (α → Bool)) (g : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length+C.size ∧ C.size ≤ g ∧
    ∀ target ∈ N, ∃ t < L.length+C.size, ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x

def Keeps {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) : Prop :=
  ∀ (S : Finset (V n)) (g : ℕ), Fits A (raw ∪ S.image neg).toList need g ↔
    Fits Finset.univ (raw ∪ S.image neg).toList need g

def star {n} (i : Keys n) : X n := Finset.univ.filter (fun v => v.1 ≠ i)

def pureRows {n} : Finset (X n) := insert Finset.univ (Finset.univ.image star)

lemma mem_raw_const {n} [DecidableEq (X n → Bool)] (c : Bool) : (fun _ => c : X n → Bool) ∈ raw := by
  cases c <;> simp [raw]

lemma mem_raw_bit {n} [DecidableEq (X n → Bool)] (v : V n) : bit v ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_raw_same {n} [DecidableEq (X n → Bool)] (i : Keys n) : same i ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

lemma mem_raw_mixed {n} [DecidableEq (X n → Bool)] (i : Keys n) : mixed i ∈ raw := by
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma mem_need_neg {n} [DecidableEq (X n → Bool)] (v : V n) : neg v ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_need_zeroPair {n} [DecidableEq (X n → Bool)] (i : Keys n) : zeroPair i ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma arrow_true {n} (i : Keys n) : arrow (i,true) = (fun x => neg (i,false) x && bit (i,true) x) := by
  funext x
  exact Bool.and_comm _ _

lemma mem_need_arrow {n} [DecidableEq (X n → Bool)] (v : V n) : arrow v ∈ need := by
  rcases v with ⟨i,b⟩
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · rw [arrow_true]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma need_cases {n} [DecidableEq (X n → Bool)] {f : X n → Bool} (h : f ∈ need) :
    (∃ v, f = neg v) ∨ (∃ i, f = zeroPair i) ∨ (∃ v, f = arrow v) := by
  simp only [need,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at h
  rcases h with (((⟨v,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · exact Or.inl ⟨v,rfl⟩
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inr (Or.inr ⟨(i,false),rfl⟩)
  · exact Or.inr (Or.inr ⟨(i,true),(arrow_true i).symm⟩)

lemma fits_mono {α : Type} {A B : Finset α} {L : List (α → Bool)} {N : Finset (α → Bool)} {g : ℕ}
    (inc : A ⊆ B) (h : Fits B L N g) : Fits A L N g := by
  obtain ⟨C,hM,hR,hO,hG,hT⟩ := h
  refine ⟨C,hM,hR,hO,hG,fun f hf => ?_⟩
  obtain ⟨t,ht,he⟩ := hT f hf
  exact ⟨t,ht,fun x hx => he x (inc hx)⟩

lemma bit_star {n} (i : Keys n) (v : V n) : bit v (star i) = decide (v.1 ≠ i) := by
  simp [bit,star]

lemma bit_top {n} (v : V n) : bit v Finset.univ = true := by simp [bit]

lemma fits_seed {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} {S : Finset (V n)} {g : ℕ}
    (hs : pureRows ⊆ A) (h : Fits A (raw ∪ S.image neg).toList need g) (i : Keys n) :
    ∃ b : Bool, (i,b) ∈ S := by
  by_contra H
  have topA : Finset.univ ∈ A := hs (Finset.mem_insert_self _ _)
  have starA : star i ∈ A := hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨C, hm, _, _, _, ht⟩ := h
  obtain ⟨t, _, hval⟩ := ht _ (mem_need_neg (i,false))
  let L := (raw ∪ S.image neg).toList
  have hcol : ∀ f ∈ L, f (star i) = true → f Finset.univ = true := by
    intro f hf
    simp only [L,Finset.mem_toList,Finset.mem_union,raw,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hf
    rcases hf with (((((rfl | rfl) | ⟨v,rfl⟩) | ⟨j,rfl⟩) | ⟨j,rfl⟩) | ⟨⟨j,b⟩,hj,rfl⟩)
    · simp
    · simp
    · simp [bit_top]
    · simp [same,bit_top]
    · simp [mixed,same,bit_star]
    · have hji : j ≠ i := fun e => H ⟨b,e ▸ hj⟩
      simp [neg,bit_star,hji]
  have hle : ∀ k, (L.map (fun f => f (star i))).getD k false = true →
      (L.map (fun f => f Finset.univ)).getD k false = true := by
    intro k
    by_cases hk : k < L.length
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk] using
        hcol L[k] (List.getElem_mem hk)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt hk)]
  have hw := W_mono C.gates (fun a ha => by simpa using (hm a ha).1) (L.map (fun f => f (star i)))
    (L.map (fun f => f Finset.univ)) (by simp) hle t
  change (C.wires (L.map (fun f => f (star i)))).getD t false = true →
    (C.wires (L.map (fun f => f Finset.univ))).getD t false = true at hw
  rw [hval _ starA,hval _ topA] at hw
  simp [neg,bit_top,bit_star] at hw


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

lemma fits_of_has {α : Type} {A : Finset α} {N : Finset (α → Bool)} {L : List (α → Bool)}
    {gs : List Gate} {g : ℕ} (hL : 0 < L.length) (ok : Ok L.length gs) (budget : gs.length ≤ g)
    (col : ∀ f ∈ N, Has L gs f) : Fits A L N g := by
  refine ⟨⟨gs,0⟩,?_,reads_of_ok' ok 0,?_,budget,?_⟩
  · intro a ha
    exact ⟨by simpa using (ok.1 a ha).1,(ok.1 a ha).2⟩
  · change 0 < L.length + gs.length
    omega
  · intro f hf
    obtain ⟨t,ht,hval⟩ := col f hf
    exact ⟨t,ht,fun x _ => hval x⟩

lemma fit_bound {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (S : Finset (V n)) (p : ℕ)
    (seeds : ∀ i, ∃ b : Bool, (i,b) ∈ S) (budget : 5*(Fintype.card (Keys n))-S.card ≤ p) :
    Fits A (raw ∪ S.image neg).toList need p := by
  let L := (raw ∪ S.image neg).toList
  have rawHas (gs) (f) (h : f ∈ raw) : Has L gs f :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_left _ h))
  have seedHas (gs) (v) (h : v ∈ S) : Has L gs (neg v) :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have localG (gs : List Gate) (ok : Ok L.length gs) (i : Keys n) :
      ∃ gt, Ext L.length gs gt ∧
        gt.length + (S.filter (fun v => v.1 = i)).card = gs.length + 5 ∧
        Has L gt (zeroPair i) ∧ ∀ b : Bool, Has L gt (arrow (i,b)) ∧ Has L gt (neg (i,b)) := by
    obtain ⟨b,hb⟩ := seeds i
    have atom0 : ∀ x, GateOp.and.eval [neg (i,b) x,same i x] = zeroPair i x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, neg, same, zeroPair] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have atom1 : ∀ x, GateOp.and.eval [bit (i,b) x,mixed i x] = arrow (i,b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, arrow, neg, mixed, same, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have atom2 : ∀ x, GateOp.and.eval [neg (i,b) x,mixed i x] = arrow (i,!b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, id, arrow, neg, mixed, same, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    have neg2 : ∀ x, GateOp.or.eval [zeroPair i x,arrow (i,b) x] = neg (i,!b) x := by
      intro x
      cases b <;> simp only [GateOp.eval, List.any_cons, List.any_nil, Bool.or_false, id, arrow, neg, zeroPair, Bool.not_false, Bool.not_true] <;>
        cases bit (i,false) x <;> cases bit (i,true) x <;> rfl
    obtain ⟨g1,e1,l1,a0⟩ := Has.gate ok .and (Or.inl rfl) (seedHas gs (i,b) hb) (rawHas gs _ (mem_raw_same i)) atom0
    obtain ⟨g2,e2,l2,a1⟩ := Has.gate e1.1 .and (Or.inl rfl) (rawHas g1 _ (mem_raw_bit (i,b))) (rawHas g1 _ (mem_raw_mixed i)) atom1
    obtain ⟨g3,e3,l3,a2⟩ := Has.gate e2.1 .and (Or.inl rfl) (seedHas g2 (i,b) hb) (rawHas g2 _ (mem_raw_mixed i)) atom2
    have E := (e1.trans e2).trans e3
    have ar (c : Bool) : Has L g3 (arrow (i,c)) := by
      cases b <;> cases c <;> first | exact (a1.mono e3) | exact a2
    have sf : S.filter (fun v => v.1 = i) = if (i,!b) ∈ S then {(i,b),(i,!b)} else {(i,b)} := by
      ext ⟨j,c⟩
      by_cases hj : j = i
      · subst j
        by_cases h : (i,!b) ∈ S <;> cases b <;> cases c <;> simp_all
      · simp [hj,Finset.mem_filter]
        split <;> simp [hj]
    by_cases hh : (i,!b) ∈ S
    · have card : (S.filter (fun v => v.1 = i)).card = 2 := by rw [sf,if_pos hh]; cases b <;> simp
      refine ⟨g3,E,by omega,(a0.mono e2).mono e3,fun c => ⟨ar c,seedHas _ _ ?_⟩⟩
      cases b <;> cases c <;> assumption
    · have card : (S.filter (fun v => v.1 = i)).card = 1 := by rw [sf,if_neg hh]; simp
      obtain ⟨g4,e4,l4,n2⟩ := Has.gate e3.1 .or (Or.inr rfl) ((a0.mono e2).mono e3) (a1.mono e3) neg2
      refine ⟨g4,E.trans e4,by omega,((a0.mono e2).mono e3).mono e4,fun c => ⟨(ar c).mono e4,?_⟩⟩
      cases b <;> cases c <;> first | exact seedHas _ _ hb | exact n2
  have batch (s : Finset (Keys n)) :
      ∃ gs, Ok L.length gs ∧
        gs.length + (S.filter (fun v => v.1 ∈ s)).card = 5*s.card ∧
        ∀ i ∈ s, Has L gs (zeroPair i) ∧ ∀ b : Bool, Has L gs (arrow (i,b)) ∧ Has L gs (neg (i,b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],⟨by simp,by simp⟩,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨gs,ok,len,hgs⟩ := ih
      obtain ⟨gt,e,l,hgt⟩ := localG gs ok i
      have eq : S.filter (fun v => v.1 ∈ insert i s) = S.filter (fun v => v.1 = i) ∪ S.filter (fun v => v.1 ∈ s) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
        tauto
      have dj : Disjoint (S.filter (fun v => v.1 = i)) (S.filter (fun v => v.1 ∈ s)) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hi ((Finset.mem_filter.1 h1).2 ▸ (Finset.mem_filter.1 h2).2)
      refine ⟨gt,e.1,?_,?_⟩
      · rw [eq,Finset.card_union_of_disjoint dj,Finset.card_insert_of_notMem hi]
        omega
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hgt
        · exact ⟨(hgs j hj).1.mono e,fun b => ⟨((hgs j hj).2 b).1.mono e,((hgs j hj).2 b).2.mono e⟩⟩
  obtain ⟨gs,ok,len,cols⟩ := batch Finset.univ
  simp at len
  have hsize : Fintype.card (Keys n) = n.1 + (n.2.1 + n.2.2) := by simp [Keys]
  have hL : 0 < L.length := by have := rawHas [] _ (mem_raw_const (n := n) false); obtain ⟨t,ht,_⟩ := this; simpa using (Nat.zero_lt_of_lt ht)
  refine fits_of_has hL ok (by omega) (fun f hf => ?_)
  rcases need_cases hf with ⟨v,rfl⟩ | ⟨i,rfl⟩ | ⟨v,rfl⟩
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).2
  · exact (cols i (Finset.mem_univ _)).1
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).1


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Tag (n : ℕ × ℕ × ℕ) := V n ⊕ (Keys n ⊕ V n)

def signal {n} : Tag n → X n → Bool
  | .inl v => neg v
  | .inr (.inl i) => zeroPair i
  | .inr (.inr v) => arrow v

def Agree {α : Type} (A : Finset α) (f g : α → Bool) : Prop := ∀ x ∈ A, f x = g x

def Separates {n} (A : Finset (X n)) : Prop :=
  (∀ v, ¬ Agree A (arrow v) (fun _ => false)) ∧
  (∀ v u, v ≠ u → ¬ Agree A (arrow v) (arrow u)) ∧
  (∀ v i, ¬ Agree A (arrow v) (mixed i))

lemma arrow_on {n} (v : V n) (x : X n) (h : arrow v x = true) : bit v x = true ∧ bit (v.1,!v.2) x = false := by
  simpa [arrow,neg] using h

lemma signal_top {n} (t : Tag n) : signal t Finset.univ = false := by
  rcases t with v | i | v <;> simp [signal, neg, zeroPair, arrow, bit_top]

lemma neg_star {n} (v : V n) (i : Keys n) : neg v (star i) = decide (v.1 = i) := by
  simp [neg,bit_star]

lemma zeroPair_star {n} (i j : Keys n) : zeroPair i (star j) = decide (i = j) := by
  simp [zeroPair,neg_star]

lemma arrow_star {n} (v : V n) (i : Keys n) : arrow v (star i) = false := by
  simp [arrow,neg_star,bit_star]

lemma mixed_star {n} (i j : Keys n) : mixed i (star j) = false := by
  simp [mixed,same,bit_star]

lemma signal_inj {n} {A : Finset (X n)} (pure : pureRows ⊆ A) (sep : Separates A) :
    ∀ t u : Tag n, Agree A (signal t) (signal u) → t = u := by
  classical
  have hstar (i : Keys n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have ha (v : V n) : ∃ x ∈ A, arrow v x = true := by
    simpa [Agree,not_forall,Bool.not_eq_false] using sep.1 v
  have nz (v : V n) : ¬ Agree A (neg v) (zeroPair v.1) := by
    intro H
    obtain ⟨x,hx,h⟩ := ha (v.1,!v.2)
    obtain ⟨h1,h2⟩ := arrow_on _ _ h
    have eq := H x hx
    rcases v with ⟨i,b⟩
    cases b <;> simp only [Prod.fst,Prod.snd,Bool.not_false,Bool.not_true] at h1 h2 <;>
      simp [zeroPair,neg,h1,h2] at eq
  have nn (v : V n) : ¬ Agree A (neg v) (neg (v.1,!v.2)) := by
    intro H
    obtain ⟨x,hx,h⟩ := ha v
    obtain ⟨h1,h2⟩ := arrow_on _ _ h
    simpa [neg,h1,h2] using H x hx
  intro t u H
  rcases t with v | i | v <;> rcases u with w | j | w
  · have F := H (star v.1) (hstar _)
    simp [signal,neg_star] at F
    have eq1 : v.1 = w.1 := F.symm
    have eq2 : v.2 = w.2 := by
      by_contra diseq
      have eq : w = (v.1,!v.2) := Prod.ext eq1.symm (by
        revert diseq
        change ¬v.2 = w.2 → w.2 = !v.2
        cases v.2 <;> cases w.2 <;> decide)
      exact nn v (eq ▸ H)
    exact congrArg Sum.inl (Prod.ext eq1 eq2)
  · have F := H (star v.1) (hstar _)
    simp [signal,neg_star,zeroPair_star] at F
    exact False.elim (nz v (F ▸ H))
  · simpa [signal,neg_star,arrow_star] using H (star v.1) (hstar _)
  · have F := H (star i) (hstar _)
    simp [signal,neg_star,zeroPair_star] at F
    exact False.elim (nz w (fun x hx => by simpa [signal,F] using (H x hx).symm))
  · have F := H (star i) (hstar _)
    simp [signal,zeroPair_star] at F
    simp [F]
  · simpa [signal,zeroPair_star,arrow_star] using H (star i) (hstar _)
  · simpa [signal,neg_star,arrow_star] using H (star w.1) (hstar _)
  · simpa [signal,zeroPair_star,arrow_star] using H (star j) (hstar _)
  · by_contra h
    exact sep.2.1 v w (fun e => h (congrArg (fun q => Sum.inr (Sum.inr q)) e)) H

lemma signal_raw {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} (pure : pureRows ⊆ A) (sep : Separates A)
    (t : Tag n) (f : X n → Bool) (hf : f ∈ raw) : ¬ Agree A (signal t) f := by
  have htop : Finset.univ ∈ A := pure (Finset.mem_insert_self _ _)
  have hstar (i : Keys n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with ((((rfl | rfl) | ⟨v,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · intro H
    rcases t with v | j | v
    · simpa [signal,neg_star] using H (star v.1) (hstar _)
    · simpa [signal,zeroPair_star] using H (star j) (hstar _)
    · exact sep.1 v H
  · intro H; simpa [signal_top] using H Finset.univ htop
  · intro H; simpa [signal_top,bit_top] using H Finset.univ htop
  · intro H; simpa [signal_top,same,bit_top] using H Finset.univ htop
  · intro H
    rcases t with v | j | v
    · simpa [signal,neg_star,mixed_star] using H (star v.1) (hstar _)
    · simpa [signal,zeroPair_star,mixed_star] using H (star j) (hstar _)
    · exact sep.2.2 v i H

lemma bound_from_separation {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} {S : Finset (V n)} {p : ℕ}
    (pure : pureRows ⊆ A) (sep : Separates A) (h : Fits A (raw ∪ S.image neg).toList need p) :
    5*(Fintype.card (Keys n))-S.card ≤ p := by
  classical
  let L := (raw ∪ S.image neg).toList
  let keys : Finset (Tag n) := Finset.univ \ S.image Sum.inl
  obtain ⟨C,_,_,_,hsize,targets⟩ := h
  have has (t : ↥keys) : ∃ k < L.length + C.size, ∀ x ∈ A, (C.wires (L.map (fun f => f x))).getD k false = signal t x := by
    apply targets
    rcases t.val with v | i | v
    · exact mem_need_neg v
    · exact mem_need_zeroPair i
    · exact mem_need_arrow v
  choose wire hwire hval using has
  have generated (t : ↥keys) : L.length ≤ wire t := by
    by_contra H
    have hi : wire t < L.length := Nat.lt_of_not_ge H
    let f := L[wire t]
    have hAgree : Agree A (signal t) f := by
      intro x hx
      have h := hval t x hx
      change val (L.map (fun f => f x)) C.gates (wire t) = signal t x at h
      rw [val_input _ _ _ (by simpa using hi)] at h
      simpa [f,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi] using h.symm
    have hf : f ∈ raw ∪ S.image neg := Finset.mem_toList.1 (List.getElem_mem hi)
    rcases Finset.mem_union.1 hf with hr | hs
    · exact signal_raw pure sep t f hr hAgree
    · obtain ⟨v,hv,he⟩ := Finset.mem_image.1 hs
      have eAgr : Agree A (signal t) (neg v) := by rw [he]; exact hAgree
      have eq := signal_inj pure sep (t : Tag n) (.inl v) eAgr
      exact (Finset.mem_sdiff.1 t.property).2 (eq ▸ Finset.mem_image_of_mem _ hv)
  let map : ↥keys → Fin C.size := fun t => ⟨wire t-L.length, by
    change wire t - (raw ∪ S.image neg).toList.length < C.size
    have h : wire t < (raw ∪ S.image neg).toList.length + C.size := hwire t
    have hh : (raw ∪ S.image neg).toList.length ≤ wire t := generated t
    omega⟩
  have hinj : Function.Injective map := by
    intro t u h
    have he := congrArg Fin.val h
    have eq : wire t = wire u := by
      have ht := generated t
      have hu := generated u
      change wire t-L.length = wire u-L.length at he
      omega
    apply Subtype.ext
    apply signal_inj pure sep
    intro x hx
    rw [← hval t x hx,← hval u x hx,eq]
  have cnt := Fintype.card_le_of_injective map hinj
  have hk : keys.card = 5*(Fintype.card (Keys n))-S.card := by
    dsimp [keys]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ Sum.inl_injective]
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  simpa [hk] using (by simpa using cnt : keys.card ≤ C.size).trans hsize


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Atom (n : ℕ × ℕ × ℕ) := Keys n ⊕ V n

def atom {n} : Atom n → X n → Bool
  | .inl i => zeroPair i
  | .inr v => arrow v

lemma fullSeparates {n} : Separates (Finset.univ : Finset (X n)) := by
  classical
  have singleton (v u : V n) : arrow v {u} = decide (v = u) := by
    rcases v with ⟨i,b⟩
    rcases u with ⟨j,c⟩
    cases b <;> cases c <;> simp [arrow,bit,neg]
  refine ⟨?_,?_,?_⟩
  · intro v h
    simpa [singleton] using h {v} (Finset.mem_univ _)
  · intro v u hne h
    simpa [singleton,hne.symm] using h {v} (Finset.mem_univ _)
  · intro v i h
    rcases v with ⟨j,b⟩
    by_cases eq : j = i
    · subst j
      have r := h {(i,!b)} (Finset.mem_univ _)
      cases b <;> simp [singleton,mixed,same,bit] at r
    · have r := h {(j,b)} (Finset.mem_univ _)
      cases b <;> simp [singleton,mixed,same,bit,Ne.symm eq] at r

lemma collision {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (skip : V n)
    (replace : (∃ f ∈ raw, Agree A (arrow skip) f) ∨ ∃ v, v ≠ skip ∧ Agree A (arrow skip) (arrow v)) :
    Fits A (raw ∪ (Finset.univ : Finset (V n)).image neg).toList need (3*(Fintype.card (Keys n))-1) := by
  classical
  let L := (raw ∪ (Finset.univ : Finset (V n)).image neg).toList
  let lift (f : X n → Bool) : ↥A → Bool := fun x => f x
  let L' := L.map lift
  have len : L'.length = L.length := List.length_map _
  have inRaw (f) (h : f ∈ raw) : f ∈ L := Finset.mem_toList.2 (Finset.mem_union_left _ h)
  have inNeg (v) : neg v ∈ L := Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hL : 0 < L.length := List.length_pos_of_mem (inRaw _ (mem_raw_const false))
  have input (gs : List Gate) (f) (hf : f ∈ L) : Has L' gs (lift f) := Has.input _ (List.mem_map.2 ⟨f,hf,rfl⟩)
  have push (gs : List Gate) (ok : Ok L'.length gs) (t : Atom n) :
      ∃ gt, Ext L'.length gs gt ∧ gt.length = gs.length+1 ∧ Has L' gt (lift (atom t)) := by
    cases t with
    | inl i => exact Has.gate ok .and (Or.inl rfl) (input _ _ (inNeg (i,false))) (input _ _ (inNeg (i,true))) (by intro x; simp [lift,atom,zeroPair,GateOp.eval])
    | inr v => exact Has.gate ok .and (Or.inl rfl) (input _ _ (inRaw _ (mem_raw_bit v))) (input _ _ (inNeg (v.1,!v.2))) (by intro x; simp [lift,atom,arrow,GateOp.eval])
  have batch (T : Finset (Atom n)) : ∃ gs, Ok L'.length gs ∧ gs.length = T.card ∧ ∀ t ∈ T, Has L' gs (lift (atom t)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],⟨by simp,by simp⟩,by simp,by simp⟩
    | @insert t T ht ih =>
      obtain ⟨gs,ok,lg,hs⟩ := ih
      obtain ⟨gt,e,lt,ha⟩ := push gs ok t
      refine ⟨gt,e.1,by rw [lt,lg,Finset.card_insert_of_notMem ht],fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ha
      · exact (hs _ hu).mono e
  obtain ⟨gs,ok,sz,hs⟩ := batch (Finset.univ.erase (.inr skip))
  have allAr (v : V n) : Has L' gs (lift (arrow v)) := by
    by_cases h : v = skip
    · subst v
      rcases replace with ⟨f,hf,heq⟩ | ⟨v,hv,heq⟩
      · have eq : lift (arrow skip) = lift f := funext (fun x => heq x x.property)
        rw [eq]; exact input _ _ (inRaw _ hf)
      · have eq : lift (arrow skip) = lift (arrow v) := funext (fun x => heq x x.property)
        rw [eq]; exact hs (.inr v) (by simp [hv])
    · exact hs (.inr v) (by simp [h])
  have hsz : gs.length = 3*(Fintype.card (Keys n))-1 := by
    rw [sz,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  rw [len] at ok
  refine ⟨⟨gs,0⟩,fun a ha => ⟨by simpa using (ok.1 a ha).1,(ok.1 a ha).2⟩,reads_of_ok' ok 0,?_,hsz.le,?_⟩
  · change 0 < L.length + gs.length; omega
  · intro f hf
    have out : Has L' gs (lift f) := by
      rcases need_cases hf with ⟨v,rfl⟩ | ⟨i,rfl⟩ | ⟨v,rfl⟩
      · exact input _ _ (inNeg v)
      · exact hs (.inl i) (by simp)
      · exact allAr v
    obtain ⟨t,ht,hval⟩ := out
    have ht' : t < L.length + gs.length := by simpa only [len] using ht
    refine ⟨t,ht',fun x hx => ?_⟩
    simpa [L',lift,List.map_map,val,Function.comp_def,Circuit.wires] using hval ⟨x,hx⟩

lemma keeps_iff {n} [DecidableEq (X n → Bool)] (A : Finset (X n)) (pure : pureRows ⊆ A) :
    Keeps A ↔ Separates A := by
  classical
  constructor
  · intro H
    have bad (v : V n) (q : (∃ f ∈ raw, Agree A (arrow v) f) ∨ ∃ u, u ≠ v ∧ Agree A (arrow v) (arrow u)) : False := by
      have C := (H Finset.univ (3*(Fintype.card (Keys n))-1)).1 (collision A v q)
      have B := bound_from_separation (Finset.subset_univ _) fullSeparates C
      have hn : 0 < Fintype.card (Keys n) := Fintype.card_pos_iff.mpr ⟨v.1⟩
      simp [Fintype.card_prod] at B
      simp [Keys] at hn
      omega
    refine ⟨fun v h => bad v (Or.inl ⟨_,mem_raw_const false,h⟩),?_,fun v i h => bad v (Or.inl ⟨_,mem_raw_mixed i,h⟩)⟩
    intro v u hne H'
    exact bad v (Or.inr ⟨u,hne.symm,H'⟩)
  · intro H S g
    exact ⟨fun h => fit_bound _ _ _ (fits_seed pure h) (bound_from_separation pure H h),fits_mono (Finset.subset_univ _)⟩


open Finset

def Dist {α : Type} [Fintype α] (w : α → ℕ) (f g : α → Bool) : ℕ :=
  ∑ x, if f x ≠ g x then w x else 0

def Valid {n} [DecidableEq (X n → Bool)] (D : ℕ) (w : X n → ℕ) : Prop :=
  ∀ loss : X n → ℕ, (∑ x, loss x) < D → Keeps (Finset.univ.filter (fun x => loss x < w x))

lemma dist_add {α : Type} [Fintype α] (w e : α → ℕ) (f g : α → Bool) :
    Dist (fun x => w x + e x) f g = Dist w f g + Dist e f g := by
  simp only [Dist,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x ≠ g x <;> simp [h]

lemma dist_char {α : Type} [Fintype α] (D : ℕ) (w : α → ℕ) (f g : α → Bool) :
    (∀ loss : α → ℕ, (∑ x, loss x) < D →
      ¬ Agree (Finset.univ.filter (fun x => loss x < w x)) f g) ↔ D ≤ Dist w f g := by
  classical
  constructor
  · intro H
    by_contra h
    have bad := H (fun x => if f x ≠ g x then w x else 0) (Nat.lt_of_not_ge h)
    apply bad
    intro x hx
    by_contra he
    simpa [he] using (Finset.mem_filter.1 hx).2
  · intro H loss hl eq
    have bound : Dist w f g ≤ ∑ x, loss x := by
      apply Finset.sum_le_sum
      intro x hx
      split
      · rename_i neq
        by_contra hh
        exact neq (eq x (Finset.mem_filter.2 ⟨hx,Nat.lt_of_not_ge hh⟩))
      · exact Nat.zero_le _
    omega

lemma valid_dist {n} [DecidableEq (X n → Bool)] (D : ℕ) (w : X n → ℕ)
    (pure : ∀ x ∈ (pureRows : Finset (X n)), D ≤ w x) :
    Valid D w ↔
      (∀ v, D ≤ Dist w (arrow v) (fun _ => false)) ∧
      (∀ v u, v ≠ u → D ≤ Dist w (arrow v) (arrow u)) ∧
      (∀ v i, D ≤ Dist w (arrow v) (mixed i)) := by
  have sub (loss : X n → ℕ) (hl : (∑ x, loss x) < D) :
      pureRows ⊆ Finset.univ.filter (fun x => loss x < w x) := by
    intro x hx
    have h := Finset.single_le_sum (f := loss) (fun a _ => Nat.zero_le (loss a)) (Finset.mem_univ x)
    have hp := pure x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x,by omega⟩
  constructor
  · intro H
    refine ⟨fun v => (dist_char D w _ _).1 (fun loss hl => ?_),
      fun v u hv => (dist_char D w _ _).1 (fun loss hl => ?_),
      fun v i => (dist_char D w _ _).1 (fun loss hl => ?_)⟩
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).1 v
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).2.1 v u hv
    · exact ((keeps_iff _ (sub loss hl)).1 (H loss hl)).2.2 v i
  · intro H loss hl
    apply (keeps_iff _ (sub loss hl)).2
    exact ⟨fun v => (dist_char D w _ _).2 (H.1 v) loss hl,
      fun v u h => (dist_char D w _ _).2 (H.2.1 v u h) loss hl,
      fun v i => (dist_char D w _ _).2 (H.2.2 v i) loss hl⟩




noncomputable section
open Finset
open scoped BigOperators

private lemma splitBool60338 (b : Bool) : b=false ∨ b=true := by cases b <;> simp

def tally {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) := ∑ x, if f x then w x else 0

lemma twoDisjoint {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) (D : ℕ)
    (hfg : ∀ x, ¬(f x = true ∧ g x = true))
    (hD : (∑ x, w x) ≤ 2*D) (hf : D ≤ tally w f) (hg : D ≤ tally w g) :
    (∑ x, w x) = 2*D ∧ tally w f = D ∧ tally w g = D ∧
      ∀ x, 0 < w x → g x = !(f x) := by
  classical
  let both := fun x => (if f x then w x else 0)+(if g x then w x else 0)
  have hpoint (x : X) : both x ≤ w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have hs : tally w f + tally w g = ∑ x, both x := by
    simp only [tally,both,Finset.sum_add_distrib]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (x : X) _ => hpoint x)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x hx
  by_contra ne
  have hlt : both x < w x := by
    have lim := hfg x
    cases h : f x <;> cases k : g x <;> simp_all [both]
  have strict : (∑ x, both x) < ∑ x, w x :=
    Finset.sum_lt_sum (fun y _ => hpoint y) ⟨x,Finset.mem_univ _,hlt⟩
  omega

lemma tallyPair {X : Type*} [Fintype X] (w : X → ℕ) (f g : X → Bool) :
    tally w (fun x => xor (f x) (g x)) + 2*tally w (fun x => f x && g x) =
      tally w f+tally w g := by
  classical
  simp only [tally, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hf | hf <;>
    rcases splitBool60338 (g x) with hg | hg <;> simp [hf,hg] <;> omega

lemma weightedCongr {X : Type*} [Fintype X] (w : X → ℕ) {f g : X → Bool}
    (agree : ∀ x, 0 < w x → f x = g x) : tally w f = tally w g := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0 < w x
  · rw [agree x h]
  · have z : w x = 0 := by omega
    simp [z]

lemma doubleOverlap {X : Type*} [Fintype X] (w : X → ℕ) (f g ng : X → Bool) (D : ℕ)
    (total : (∑ x, w x) = 2*D) (hf : tally w f = D) (hg : tally w g = D)
    (hn : ∀ x, 0 < w x → ng x = !(g x))
    (dl : D ≤ tally w (fun x => xor (f x) (g x)))
    (dr : D ≤ tally w (fun x => xor (f x) (ng x))) :
    2*tally w (fun x => f x && g x) = D := by
  classical
  have eq : tally w (fun x => xor (f x) (ng x)) =
      tally w (fun x => !(xor (f x) (g x))) := by
    apply weightedCongr
    intro x hx
    rw [hn x hx]
    cases f x <;> cases g x <;> rfl
  have part : tally w (fun x => xor (f x) (g x)) + tally w (fun x => !(xor (f x) (g x))) = ∑ x, w x := by
    simp only [tally, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases splitBool60338 (xor (f x) (g x)) with hh | hh <;> simp [hh]
  have ident := tallyPair w f g
  omega

lemma tallyNot {X : Type*} [Fintype X] (w : X → ℕ) (f : X → Bool) :
    tally w f + tally w (fun x => !(f x)) = ∑ x, w x := by
  classical
  simp only [tally,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases splitBool60338 (f x) with hh | hh <;> simp [hh]

def law {I X : Type*} [Fintype X] (w : X → ℕ) (port : I → Bool → X → Bool) (D : ℕ) :=
  (∑ x, w x) = 2*D ∧
  (∀ x, 0<w x → ∀ i, port i false x = !(port i true x)) ∧
  (∀ i, tally w (port i true) = D) ∧
  (∀ i j, i≠j → 2*tally w (fun x => port i true x && port j true x)=D)

private lemma opposite_same (b c x : Bool) (h : b≠c) :
    xor (if b then x else !x) (if c then x else !x) = true := by
  cases b <;> cases c <;> cases x <;> simp_all

private lemma equal_xor (b x y : Bool) :
    xor (if b then x else !x) (if b then y else !y) = xor x y := by
  cases b <;> cases x <;> cases y <;> rfl

private lemma unequal_xor (b c x y : Bool) (h : b≠c) :
    xor (if b then x else !x) (if c then y else !y) = !(xor x y) := by
  cases b <;> cases c <;> cases x <;> cases y <;> simp_all

lemma lawCriteria {I X : Type*} [Fintype X] (i0 : I) (w : X → ℕ)
    (p : I → Bool → X → Bool) (D : ℕ)
    (disjoint : ∀ i x, ¬(p i true x=true ∧ p i false x=true))
    (bound : (∑ x, w x) ≤ 2*D) :
    law w p D ↔
      (∀ i b, D ≤ tally w (p i b)) ∧
      (∀ i j b c, (i,b) ≠ (j,c) → D ≤ tally w (fun x => xor (p i b x) (p j c x))) ∧
      (∀ i j b, D ≤ tally w (fun x => xor (p i b x) (p j false x || p j true x))) := by
  classical
  constructor
  · rintro ⟨total,pol,one,two⟩
    have allOne (i : I) (b : Bool) : tally w (p i b)=D := by
      cases b with
      | true => exact one i
      | false =>
        have eq := weightedCongr w (f := p i false) (g := fun x => !(p i true x)) (fun x hx => pol x hx i)
        have on := one i
        have nt := tallyNot w (p i true)
        omega
    have val (i : I) (b : Bool) {x : X} (hx : 0<w x) :
        p i b x = (if b then p i true x else !(p i true x)) := by
      cases b with
      | false => exact pol x hx i
      | true => rfl
    refine ⟨fun i b => (allOne i b).ge,?_,?_⟩
    · intro i j b c diff
      by_cases ij : i=j
      · subst j
        have bc : b≠c := fun e => diff (e ▸ rfl)
        have ee : tally w (fun x => xor (p i b x) (p i c x)) = tally w (fun _ => true) := by
          apply weightedCongr
          intro x hx
          rw [val i b hx,val i c hx]
          exact opposite_same b c _ bc
        have et : tally w (fun _ => true) = ∑ x, w x := by simp [tally]
        rw [et] at ee
        change D ≤ tally w (fun x => xor (p i b x) (p i c x))
        omega
      · have hbase := tallyPair w (p i true) (p j true)
        rw [one i,one j,two i j ij] at hbase
        let g := fun x => xor (p i true x) (p j true x)
        have hg : tally w g=D := by dsimp [g]; omega
        have ng := tallyNot w g
        have hng : tally w (fun x => !(g x))=D := by omega
        have hconvert : tally w (fun x => xor (p i b x) (p j c x)) =
            (if b=c then tally w g else tally w (fun x => !(g x))) := by
          split <;> rename_i hh
          · subst c
            apply weightedCongr
            intro x hx
            rw [val i b hx,val j b hx]
            exact equal_xor b _ _
          · apply weightedCongr
            intro x hx
            rw [val i b hx,val j c hx]
            exact unequal_xor b c _ _ hh
        rw [hconvert,hg,hng]; simp
    · intro i j b
      have eq : tally w (fun x => xor (p i b x) (p j false x || p j true x)) =
          tally w (fun x => !(p i b x)) := by
        apply weightedCongr
        intro x hx
        rw [pol x hx j]
        cases p j true x <;> cases p i b x <;> rfl
      rw [eq]
      have nt := tallyNot w (p i b)
      have on := allOne i b
      omega
  · rintro ⟨single,pair,_⟩
    have sat (i : I) := twoDisjoint w (p i true) (p i false) D (disjoint i) bound (single i true) (single i false)
    refine ⟨(sat i0).1,fun x hx i => (sat i).2.2.2 x hx,fun i => (sat i).2.1,?_⟩
    intro i j ne
    apply doubleOverlap w (p i true) (p j true) (p j false) D (sat i0).1 (sat i).2.1 (sat j).2.1
      (fun x hx => (sat j).2.2.2 x hx)
    · exact pair i j true true (fun eq => ne (congrArg Prod.fst eq))
    · exact pair i j true false (fun eq => ne (congrArg Prod.fst eq))

end
lemma pureRows_card {n} : (pureRows : Finset (X n)).card = Fintype.card (Keys n)+1 := by
  have inj : Function.Injective (@star n) := by
    intro i j h
    have F := congrArg (bit (i,false)) h
    simpa [bit_star] using F
  have notTop : (Finset.univ : X n) ∉ Finset.univ.image star := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.1 h
    have F := congrArg (bit (i,false)) he
    simp [bit_star,bit_top] at F
  simp [pureRows,Finset.card_insert_of_notMem notTop,Finset.card_image_of_injective _ inj]

lemma same_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (i : Keys n) : same i x = true := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩ <;> simp [same,bit_top,bit_star]

lemma arrow_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (v : V n) : arrow v x = false := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩
  · simp [arrow,neg,bit_top]
  · exact arrow_star _ _


lemma arrow_mixed_or {n} (i : Keys n) (x : X n) :
    mixed i x = (arrow (i,false) x || arrow (i,true) x) := by
  simp only [mixed,same,arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> rfl

lemma arrows_disjoint {n} (i : Keys n) (x : X n) :
    ¬ (arrow (i,false) x = true ∧ arrow (i,true) x = true) := by
  simp only [arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> decide


noncomputable section
open Finset

def anchors {n} (D : ℕ) (x : X n) := if x ∈ pureRows then D else 0

lemma anchorsMass {n} (D : ℕ) : (∑ x : X n, anchors D x) = (Fintype.card (Keys n)+1)*D := by
  classical
  simp [anchors,Finset.sum_ite_mem,pureRows_card]

lemma physicalEq {n} (i : Keys n) (x : X n) : mixed i x = (arrow (i,false) x || arrow (i,true) x) := by
  exact arrow_mixed_or i x

lemma anchorDrop {n} (w : X n → ℕ) (D : ℕ) (f g : X n → Bool)
    (agree : ∀ x ∈ (pureRows : Finset (X n)), f x=g x) :
    Dist (fun x => anchors D x+w x) f g = tally w (fun x => xor (f x) (g x)) := by
  classical
  unfold Dist tally
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈(pureRows : Finset (X n))
  · simp [agree x hx]
  · simp only [anchors,if_neg hx,Nat.zero_add]
    rcases splitBool60338 (f x) with hf | hf <;> rcases splitBool60338 (g x) with hg | hg <;> simp [hf,hg]

lemma anchoredLaw {n} [DecidableEq (X n → Bool)] (i0 : Keys n) (w : X n → ℕ)
    (D : ℕ) (budget : (∑ x,w x) ≤ 2*D) :
    Valid D (fun x => anchors D x+w x) ↔ law w (fun i b => arrow (i,b)) D := by
  classical
  have pure (x : X n) (hx : x∈pureRows) : D ≤ anchors D x + w x := by simp [anchors,hx]
  rw [valid_dist _ _ pure,lawCriteria i0 _ _ _ (fun i x h => arrows_disjoint i x ⟨h.2,h.1⟩) budget]
  have h0 (v : V n) : Dist (fun x => anchors D x+w x) (arrow v) (fun _ => false) = tally w (arrow v) := by
    rw [anchorDrop w D _ _ (fun x hx => arrow_on_pureRows x hx v)]
    simp
  have h1 (v u : V n) : Dist (fun x => anchors D x+w x) (arrow v) (arrow u) =
      tally w (fun x => xor (arrow v x) (arrow u x)) := anchorDrop w D _ _ (fun x hx =>
    (arrow_on_pureRows x hx v).trans (arrow_on_pureRows x hx u).symm)
  have h2 (v : V n) (i : Keys n) : Dist (fun x => anchors D x+w x) (arrow v) (mixed i) =
      tally w (fun x => xor (arrow v x) (arrow (i,false) x || arrow (i,true) x)) := by
    rw [anchorDrop w D _ _ (fun x hx => by simp [arrow_on_pureRows x hx v,mixed,same_on_pureRows x hx i])]
    simp only [physicalEq]
  simp_rw [h0,h1,h2]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun i t => a (i,t),fun i j t u h => b (i,t) (j,u) h,fun i j t => c (i,t) j⟩
  · rintro ⟨a,b,c⟩
    exact ⟨fun v => a v.1 v.2,fun v u h => b v.1 u.1 v.2 u.2 h,fun v i => c v.1 i v.2⟩

end

open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

noncomputable section

lemma noTableWeight {n} [DecidableEq (X n → Bool)] (i : Keys n)
    (D b W : ℕ) (cheap : b < D) :
    let w := fun x : X n => if x=Finset.univ then W else 0
    (∑ x, w x) = W ∧ ∀ e : X n → ℕ, (∑ x, e x) ≤ b → ¬Valid D (fun x => w x+e x) := by
  classical
  dsimp only
  refine ⟨by simp, ?_⟩
  intro e hsz yes
  let A := Finset.univ.filter (fun x : X n => e x < (if x=Finset.univ then W else 0)+e x)
  have onlyTop (x : X n) (hx : x∈A) : x=Finset.univ := by
    by_contra hn
    have hx' := (Finset.mem_filter.1 hx).2
    simp [hn] at hx'
  let S : Finset (V n) := ∅
  let L := (raw ∪ S.image neg).toList
  have hmem (q : Bool) : (fun _ => q : X n → Bool) ∈ L :=
    Finset.mem_toList.mpr (Finset.mem_union_left _ (mem_raw_const q))
  have hlo : 0<L.length := Nat.zero_lt_of_lt (List.idxOf_lt_length_iff.mpr (hmem false))
  have fit : Fits A L need 0 := by
    refine ⟨⟨[],0⟩,?_,?_,?_,by decide,?_⟩
    · intro g hg
      simp at hg
    · exact reads_of_ok' (show Ok L.length [] from ⟨by simp,by simp⟩) 0
    · exact hlo
    · intro f _
      refine ⟨L.idxOf (fun _ => f Finset.univ),List.idxOf_lt_length_iff.mpr (hmem _),?_⟩
      intro x hx
      rw [onlyTop x hx]
      exact (wire_of L (fun _ => f Finset.univ) (hmem _) Finset.univ).2
  have bad := ((yes e (hsz.trans_lt cheap)) S 0).mp fit
  have absent := fits_seed (Finset.subset_univ _) bad i
  simpa [S] using absent

end


open Finset
-- Binary linear forms adapted from pinned L_meta_60342.
section MixedRows

open scoped BigOperators Classical

abbrev mixedDim (n : Nat) := Nat.log2 (n + 1) + 2
abbrev MixedInput (n : Nat) := Fin (mixedDim n) → ZMod 2
private abbrev MixedX (n : Nat) := Finset (Fin n × Bool)

theorem mixedInput_card (n : Nat) :
    Fintype.card (MixedInput n) = 4 * 2 ^ Nat.log2 (n + 1) := by
  rw [Fintype.card_pi_const, ZMod.card]
  change 2 ^ (Nat.log2 (n + 1) + 2) = 4 * 2 ^ Nat.log2 (n + 1)
  rw [pow_add]
  exact Nat.mul_comm _ _

-- A nonempty coordinate mask specifies a nonzero binary linear form.
private noncomputable def mixedMaskEmbedding (n : Nat) :
    Fin n ↪ {s : Finset (Fin (mixedDim n)) // s ≠ ∅} := by
  classical
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have hc : Fintype.card {s : Finset (Fin (mixedDim n)) // s ≠ ∅} =
      2 ^ mixedDim n - 1 := by
    simpa only [Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun s : Finset (Fin (mixedDim n)) => s = ∅))
  rw [Fintype.card_fin, hc]
  have hlo : n + 1 < (2 : Nat) ^ (Nat.log2 (n + 1) + 1) := by
    simpa only [Nat.log2_eq_log_two] using
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 1))
  have hhi : (2 : Nat) ^ (Nat.log2 (n + 1) + 1) ≤ 2 ^ mixedDim n :=
    Nat.pow_le_pow_right (by decide) (by unfold mixedDim; omega)
  omega

private noncomputable def mixedMask (n : Nat) (i : Fin n) : Finset (Fin (mixedDim n)) :=
  (mixedMaskEmbedding n i).val

private theorem mixedMask_nonempty (n : Nat) (i : Fin n) : (mixedMask n i).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (mixedMaskEmbedding n i).property

private theorem mixedMask_injective (n : Nat) : Function.Injective (mixedMask n) := fun _ _ h =>
  (mixedMaskEmbedding n).injective (Subtype.ext h)

private def mixedEval {k : Nat} (s : Finset (Fin k)) : (Fin k → ZMod 2) →+ ZMod 2 where
  toFun a := ∑ i ∈ s, a i
  map_zero' := by change (∑ _ ∈ s, (0 : ZMod 2)) = 0; simp
  map_add' a b := by
    change (∑ i ∈ s, (a i + b i)) = (∑ i ∈ s, a i) + (∑ i ∈ s, b i)
    exact Finset.sum_add_distrib

private def mixedSingle {k : Nat} (i : Fin k) (z : ZMod 2) : Fin k → ZMod 2 :=
  fun j => if j = i then z else 0

private theorem mixedEval_single {k : Nat} (s : Finset (Fin k)) (i : Fin k) (z : ZMod 2) :
    mixedEval s (mixedSingle i z) = if i ∈ s then z else 0 := by
  change (∑ j ∈ s, if j = i then z else 0) = _
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])] <;> simp
  · rw [if_neg hi]
    exact Finset.sum_eq_zero (fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji])

private theorem mixedEval_surjective {k : Nat} {s : Finset (Fin k)} (hs : s.Nonempty) :
    Function.Surjective (mixedEval s) := by
  obtain ⟨i, hi⟩ := hs
  intro z
  exact ⟨mixedSingle i z, by rw [mixedEval_single, if_pos hi]⟩

private theorem mixedEval_pair_surjective {k : Nat} {s t : Finset (Fin k)}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ≠ t) :
    Function.Surjective ((mixedEval s).prod (mixedEval t)) := by
  classical
  rintro ⟨a, b⟩
  have hex : (∃ i, i ∈ s ∧ i ∉ t) ∨ (∃ i, i ∈ t ∧ i ∉ s) := by
    by_contra h
    apply hst
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra hj
      exact h (.inl ⟨i, hi, hj⟩)
    · intro hi
      by_contra hj
      exact h (.inr ⟨i, hi, hj⟩)
  rcases hex with ⟨i, his, hit⟩ | ⟨i, hit, his⟩
  · obtain ⟨j, hjt⟩ := ht
    let c : ZMod 2 := if j ∈ s then b else 0
    let x := mixedSingle i (a - c) + mixedSingle j b
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change mixedEval s (mixedSingle i (a - c) + mixedSingle j b) = a
      rw [map_add, mixedEval_single, mixedEval_single, if_pos his]
      exact sub_add_cancel a c
    · change mixedEval t (mixedSingle i (a - c) + mixedSingle j b) = b
      rw [map_add, mixedEval_single, mixedEval_single, if_neg hit, if_pos hjt, zero_add]
  · obtain ⟨j, hjs⟩ := hs
    let c : ZMod 2 := if j ∈ t then a else 0
    let x := mixedSingle i (b - c) + mixedSingle j a
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change mixedEval s (mixedSingle i (b - c) + mixedSingle j a) = a
      rw [map_add, mixedEval_single, mixedEval_single, if_neg his, if_pos hjs, zero_add]
    · change mixedEval t (mixedSingle i (b - c) + mixedSingle j a) = b
      rw [map_add, mixedEval_single, mixedEval_single, if_pos hit]
      exact sub_add_cancel b c

private def mixedFib {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : Nat :=
  (Finset.univ.filter fun a => f a = b).card

-- Translation by a preimage of the difference identifies any two fibers.
private theorem mixedFib_hom {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H]
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    mixedFib f y = Fintype.card G / Fintype.card H := by
  classical
  have heq (u v : H) : mixedFib f u = mixedFib f v := by
    obtain ⟨z, hz⟩ := hf (v - u)
    let e : {x : G // f x = u} ≃ {x : G // f x = v} :=
      { toFun := fun x => ⟨z + x.val, by rw [map_add, hz, x.property, sub_add_cancel]⟩
        invFun := fun x => ⟨-z + x.val, by rw [map_add, map_neg, hz, x.property]; abel⟩
        left_inv := fun x => Subtype.ext (by change -z + (z + x.val) = x.val; abel)
        right_inv := fun x => Subtype.ext (by change z + (-z + x.val) = x.val; abel) }
    simpa only [mixedFib, Fintype.card_subtype] using Fintype.card_congr e
  have htotal : (∑ v : H, mixedFib f v) = Fintype.card G := by
    simpa only [mixedFib, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) (Finset.univ : Finset H) f
  have hm : Fintype.card H * mixedFib f y = Fintype.card G := by
    calc
      Fintype.card H * mixedFib f y = ∑ _v : H, mixedFib f y := by simp [nsmul_eq_mul]
      _ = ∑ v : H, mixedFib f v := Finset.sum_congr rfl (fun v _ => heq y v)
      _ = Fintype.card G := htotal
  rw [← hm, Nat.mul_div_cancel_left _ (Fintype.card_pos_iff.mpr ⟨y⟩)]

private def mixedTag (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem mixedTag_injective : Function.Injective mixedTag := by
  intro a b
  cases a <;> cases b <;> simp [mixedTag]

private theorem mixedTag_surjective : Function.Surjective mixedTag :=
  ((Fintype.bijective_iff_injective_and_card mixedTag).mpr
    ⟨mixedTag_injective, by simp [ZMod.card]⟩).2

noncomputable def codeBit {I : Type} [Fintype I] (u : MixedInput (Fintype.card I)) (i : I) : Bool :=
  decide (mixedEval (mixedMask _ (Fintype.equivFin I i)) u = 1)

noncomputable def shiftBit {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : MixedInput (Fintype.card I)) (i : I) : Bool :=
  xor (decide (i ∈ s)) (codeBit u i)

private lemma code_tag {I : Type} [Fintype I] (u : MixedInput (Fintype.card I)) (i : I) :
    mixedTag (codeBit u i) = mixedEval (mixedMask _ (Fintype.equivFin I i)) u := by
  obtain ⟨b,hb⟩ := mixedTag_surjective (mixedEval (mixedMask _ (Fintype.equivFin I i)) u)
  unfold codeBit
  rw [←hb]
  cases b <;> simp [mixedTag]

private lemma shift_eq {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : MixedInput (Fintype.card I)) (i : I) (b : Bool) :
    shiftBit s u i = b ↔ mixedEval (mixedMask _ (Fintype.equivFin I i)) u =
      mixedTag (xor (decide (i∈s)) b) := by
  rw [←code_tag,mixedTag_injective.eq_iff]
  unfold shiftBit
  cases decide (i∈s) <;> cases codeBit u i <;> cases b <;> decide

lemma shiftZero {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (i : I) :
    shiftBit s (0 : MixedInput (Fintype.card I)) i = decide (i∈s) := by
  simp [shiftBit,codeBit]

lemma shiftOne {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (i : I) (b : Bool) :
    (Finset.univ.filter (fun u : MixedInput (Fintype.card I) => shiftBit s u i = b)).card =
        (4 * 2 ^ Nat.log2 (Fintype.card I+1))/2 := by
  classical
  let f := mixedEval (mixedMask _ (Fintype.equivFin I i))
  let z := mixedTag (xor (decide (i∈s)) b)
  have eq : Finset.univ.filter (fun u : MixedInput (Fintype.card I) => shiftBit s u i = b) =
      Finset.univ.filter (fun u => f u = z) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,z,shift_eq]
  rw [eq]
  change mixedFib f z = _
  simpa only [mixedInput_card,ZMod.card] using
    mixedFib_hom f (mixedEval_surjective (mixedMask_nonempty _ _)) z

lemma shiftTwo {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (i j : I) (hij : i≠j) (b c : Bool) :
    (Finset.univ.filter (fun u : MixedInput (Fintype.card I) =>
      shiftBit s u i = b ∧ shiftBit s u j = c)).card =
        (4 * 2 ^ Nat.log2 (Fintype.card I+1))/4 := by
  classical
  let f := (mixedEval (mixedMask _ (Fintype.equivFin I i))).prod
    (mixedEval (mixedMask _ (Fintype.equivFin I j)))
  let z := (mixedTag (xor (decide (i∈s)) b),mixedTag (xor (decide (j∈s)) c))
  have eq : Finset.univ.filter (fun u : MixedInput (Fintype.card I) =>
      shiftBit s u i = b ∧ shiftBit s u j = c) = Finset.univ.filter (fun u => f u = z) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,z,shift_eq,AddMonoidHom.prod_apply,Prod.mk.injEq]
  rw [eq]
  change mixedFib f z = _
  have surj : Function.Surjective f := mixedEval_pair_surjective
    (mixedMask_nonempty _ _) (mixedMask_nonempty _ _)
      (fun h => hij ((Fintype.equivFin I).injective (mixedMask_injective _ h)))
  simpa only [mixedInput_card,Fintype.card_prod,ZMod.card,show 2*2=4 from rfl] using mixedFib_hom f surj z

end MixedRows


open Finset
open scoped BigOperators
noncomputable section

def atomW {X : Type*} [DecidableEq X] (point x : X) : ℕ := if point=x then 1 else 0
def valW {X : Type*} [Fintype X] (w f : X → ℕ) := ∑ x, w x * f x
def blockW {Ω X : Type*} [Fintype Ω] [DecidableEq X] (row : Ω → X) (mult : Ω → ℕ) :=
  fun x => ∑ u, mult u * atomW (row u) x

lemma atomVal {X : Type*} [Fintype X] [DecidableEq X] (p : X) (f : X → ℕ) :
    valW (atomW p) f = f p := by
  classical
  unfold valW atomW
  simp [ite_mul]

lemma blockVal {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] (row : Ω → X)
    (mult : Ω → ℕ) (f : X → ℕ) :
    valW (blockW row mult) f = ∑ u, mult u * f (row u) := by
  classical
  unfold valW blockW
  simp only [Finset.sum_mul, Nat.mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Finset.mul_sum]
  exact congrArg (mult u * ·) (atomVal (row u) f)

lemma plusVal {X : Type*} [Fintype X] (f u v : X → ℕ) :
    valW (fun x => u x+v x) f = valW u f+valW v f := by
  simp [valW,Nat.add_mul,Finset.sum_add_distrib]

lemma scaleVal {X : Type*} [Fintype X] (f u : X → ℕ) (r : ℕ) :
    valW (fun x => r*u x) f = r*valW u f := by
  simp [valW,Finset.mul_sum,Nat.mul_assoc]

lemma sumVal {J X : Type*} [Fintype J] [Fintype X] (f : X → ℕ) (w : J → X → ℕ) :
    valW (fun x => ∑ j, w j x) f = ∑ j, valW (w j) f := by
  simp only [valW,Finset.sum_mul]
  rw [Finset.sum_comm]

def reserveCell {Ω X : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq X]
    (B : ℕ) (zero : Ω) (r r12 r13 r23 : Ω → X) (s1 s2 s3 : X) : X → ℕ :=
  let del := fun v : Ω => if v=zero then 0 else 1
  fun x => (B-4)*blockW r (fun _ => 1) x +
    blockW r del x+blockW r12 del x+blockW r13 del x+blockW r23 del x+
    atomW s1 x+atomW s2 x+atomW s3 x

lemma reserveMoment {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (B : ℕ) (hB : 4 ≤ B) (z : Ω) (r r12 r13 r23 : Ω → X)
    (s1 s2 s3 trip : X) (f : X → ℕ) (H : ℕ)
    (a0 : (∑ v, f (r v))=H) (a12 : (∑ v, f (r12 v))=H)
    (a13 : (∑ v, f (r13 v))=H) (a23 : (∑ v, f (r23 v))=H)
    (cube : f (r z)+f (r12 z)+f (r13 z)+f (r23 z) = f s1+f s2+f s3+f trip) :
    valW (reserveCell B z r r12 r13 r23 s1 s2 s3) f + f trip = B * H := by
  classical
  let del := fun v : Ω => if v=z then 0 else 1
  have restore (R : Ω → X) : valW (blockW R del) f + f (R z) = ∑ v, f (R v) := by
    rw [blockVal]
    have eq : (∑ v, (if v=z then f (R v) else 0))=f (R z) := by simp
    rw [←eq, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v=z <;> simp [del,h]
  have h0 := restore r
  have h12 := restore r12
  have h13 := restore r13
  have h23 := restore r23
  rw [a0] at h0
  rw [a12] at h12
  rw [a13] at h13
  rw [a23] at h23
  change valW (fun x => (B-4)*blockW r (fun _ => 1) x +
    blockW r del x+blockW r12 del x+blockW r13 del x+blockW r23 del x+
    atomW s1 x+atomW s2 x+atomW s3 x) f + f trip = _
  simp only [plusVal,scaleVal,atomVal,blockVal,one_mul,a0] at *
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hB
  rw [ht]
  simp only [Nat.add_sub_cancel_left,Nat.add_mul]
  omega

def smallSeeds (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  ({∅} ∪ Finset.univ.image (fun i : I => ({i} : Finset I))) ∪
    Finset.univ.powersetCard 2

lemma smallCard (I : Type*) [Fintype I] [DecidableEq I] :
    (smallSeeds I).card ≤ 1+Fintype.card I+(Fintype.card I).choose 2 := by
  classical
  unfold smallSeeds
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add_left (Finset.card_image_le (s := Finset.univ) (f := fun i : I => ({i} : Finset I))) 1
  · simp

lemma pairSeed {I : Type*} [Fintype I] [DecidableEq I] (i j : I) (h : i ≠ j) :
    ({i,j} : Finset I) ∈ smallSeeds I := by
  classical
  apply Finset.mem_union_right
  simp [Finset.mem_powersetCard,h]

end

abbrev PairRow (I : Type) := Finset (I × Bool)

def bitsRow {I : Type} [Fintype I] [DecidableEq I] (f : I → Bool) : PairRow I :=
  univ.filter (fun v => v.2=f v.1)

lemma bitAt {I : Type} [Fintype I] [DecidableEq I] (f : I → Bool) (i : I) :
    decide ((i,true)∈bitsRow f) = f i := by
  cases h : f i <;> simp [bitsRow,h]

noncomputable def chart {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
  (u : MixedInput (Fintype.card I)) : PairRow I := bitsRow (shiftBit s u)

inductive Test2 (I : Type) where
  | total
  | one (i : I)
  | two (i j : I) (different : i≠j)

def Test2.evaluate {I : Type} (q : Test2 I) (f : I → Bool) : ℕ :=
  match q with
  | .total => 1
  | .one i => if f i then 1 else 0
  | .two i j _ => if f i && f j then 1 else 0

def Test2.valAt {I : Type} [DecidableEq I] (q : Test2 I) (x : PairRow I) : ℕ :=
  q.evaluate fun i => decide ((i,true) ∈x)

def Test2.price {I : Type} [Fintype I] (q : Test2 I) : ℕ :=
  let Q := 4 * 2 ^ Nat.log2 (Fintype.card I+1)
  match q with | .total => Q | .one _ => Q/2 | .two _ _ _ => Q/4

lemma bitsEval {I : Type} [Fintype I] [DecidableEq I] (q : Test2 I) (f : I → Bool) :
    q.valAt (bitsRow f) = q.evaluate f := by simp only [Test2.valAt,bitAt]

lemma boolSumCard {U : Type*} [Fintype U] (b : U → Bool) :
    (∑ u, if b u then 1 else 0) = (univ.filter (fun u => b u=true)).card := by
  classical
  rw [Finset.card_filter]

lemma chartPrice {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (q : Test2 I) :
    (∑ u, q.valAt (chart s u)) = q.price := by
  classical
  simp only [chart,bitsEval]
  cases q with
  | total => simpa [Test2.evaluate, Test2.price] using mixedInput_card (Fintype.card I)
  | one i =>
    change (∑ u, if shiftBit s u i then 1 else 0) = _
    rw [boolSumCard]
    exact shiftOne s i true
  | two i j h =>
    change (∑ u, if shiftBit s u i && shiftBit s u j then 1 else 0) = _
    rw [boolSumCard]
    trans (univ.filter (fun u => shiftBit s u i=true ∧ shiftBit s u j=true)).card
    · congr 1
    · exact shiftTwo s i j h true true

noncomputable def boards {I : Type} [Fintype I] [DecidableEq I] : Finset (PairRow I) :=
  (smallSeeds I).biUnion (fun s => univ.image (chart s))

lemma boardMem {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (hs : s ∈ smallSeeds I)
    (u : MixedInput (Fintype.card I)) : chart s u ∈ boards := by
  exact Finset.mem_biUnion.mpr ⟨s,hs, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma boardSize (I : Type) [Fintype I] [DecidableEq I] :
    (boards (I := I)).card ≤ (4*2^Nat.log2 (Fintype.card I+1)) *
        (1+Fintype.card I+(Fintype.card I).choose 2) := by
  classical
  let Q := 4*2^Nat.log2 (Fintype.card I+1)
  calc
    (boards (I := I)).card ≤ ∑ s ∈ smallSeeds I, (univ.image (chart s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ smallSeeds I, Q := Finset.sum_le_sum (fun s _ => by
      simpa only [Finset.card_univ,mixedInput_card,Q] using (Finset.card_image_le (s := Finset.univ) (f := chart s)))
    _ = Q*(smallSeeds I).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left Q (smallCard I)



section
variable {I : Type*} [DecidableEq I]

def select3 (a b c x : I) (i j k : Bool) : Bool :=
  if x=a then i else if x=b then j else if x=c then k else false

def localTest (a b c u v : I) (F : Bool → Bool → ℕ) (i j k : Bool) : ℕ :=
  F (select3 a b c u i j k) (select3 a b c v i j k)

lemma cubeBalance (a b c u v : I) (F : Bool → Bool → ℕ) :
    let h := localTest a b c u v F
    h false false false + h true true false + h true false true + h false true true =
      h true false false + h false true false + h false false true + h true true true := by
  let slot (x : I) : Fin 4 := if x=a then 0 else if x=b then 1 else if x=c then 2 else 3
  let read (v : Fin 4) (i j k : Bool) := if v=0 then i else if v=1 then j else if v=2 then k else false
  have hv (x : I) (i j k : Bool) : select3 a b c x i j k = read (slot x) i j k := by
    by_cases ea : x=a
    · simp [select3,slot,read,ea]
    · by_cases eb : x=b
      · simp only [select3,slot,if_neg ea,if_pos eb]; simp [read]
      · by_cases ec : x=c <;> simp only [select3,slot,if_neg ea,if_neg eb] <;> simp [read,ec]
  have any (ru rv : Fin 4) :
      let g := fun i j k => F (read ru i j k) (read rv i j k)
      g false false false+g true true false+g true false true+g false true true =
        g true false false+g false true false+g false false true+g true true true := by
    fin_cases ru <;> fin_cases rv <;> norm_num [read] <;> omega
  simpa only [localTest,hv] using any (slot u) (slot v)

end

section
variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open Finset
open scoped BigOperators

def rowFlip [DecidableEq I] (s : Finset I) (r : I → Bool) (x : I) : Bool :=
  xor (decide (x ∈ s)) (r x)

lemma oneDeleted (R : Ω → ℕ) (z : Ω) :
    (∑ i, if i=z then 0 else R i) + R z = ∑ i, R i := by
  classical
  have eq : (∑ i, if i=z then R i else 0) = R z := by simp
  rw [←eq, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by by_cases h : i=z <;> simp [h])

lemma restoreFour (R Z U V : Ω → ℕ) (z : Ω) (f1 f2 f3 f4 : ℕ)
    (mom : R z+Z z+U z+V z=f1+f2+f3+f4) :
    (∑ i, if i=z then 0 else R i) + (∑ i, if i=z then 0 else Z i) +
    (∑ i, if i=z then 0 else U i) + (∑ i, if i=z then 0 else V i) +
    f1+f2+f3+f4 = (∑ i, R i)+(∑ i, Z i)+(∑ i, U i)+(∑ i, V i) := by
  have hR := oneDeleted R z
  have hZ := oneDeleted Z z
  have hU := oneDeleted U z
  have hV := oneDeleted V z
  omega
end


open Finset
open scoped BigOperators
noncomputable section

abbrev Labels (a c d : ℕ) := Sum (Fin a) (Sum (Fin c) (Fin d))
abbrev Row (a c d : ℕ) := Finset (Labels a c d × Bool)
abbrev Cells (a c d : ℕ) := Fin a × Fin c × Fin d
variable {a c d : ℕ}

def tri (p : Cells a c d) : Row a c d := by
  classical
  let s : Finset (Labels a c d) := {Sum.inl p.1, Sum.inr (Sum.inl p.2.1), Sum.inr (Sum.inr p.2.2)}
  exact Finset.univ.filter (fun v => v.2 = decide (v.1 ∈ s))

@[simp] lemma triLeft (p : Cells a c d) (i : Fin a) :
    (Sum.inl i,true) ∈ tri p ↔ i=p.1 := by classical simp [tri]
@[simp] lemma triMid (p : Cells a c d) (j : Fin c) :
    (Sum.inr (Sum.inl j),true) ∈ tri p ↔ j=p.2.1 := by classical simp [tri]
@[simp] lemma triRight (p : Cells a c d) (k : Fin d) :
    (Sum.inr (Sum.inr k),true) ∈ tri p ↔ k=p.2.2 := by classical simp [tri]
@[simp] lemma triPair (p : Cells a c d) (i : Labels a c d) :
    (i,false) ∈ tri p ↔ (i,true) ∉ tri p := by
  classical
  simp [tri]

lemma triInj : Function.Injective (@tri a c d) := by
  intro p q h
  have hL : (Sum.inl p.1,true) ∈ tri q := h ▸ (triLeft p p.1).2 rfl
  have hM : (Sum.inr (Sum.inl p.2.1),true) ∈ tri q := h ▸ (triMid p p.2.1).2 rfl
  have hR : (Sum.inr (Sum.inr p.2.2),true) ∈ tri q := h ▸ (triRight p p.2.2).2 rfl
  exact Prod.ext ((triLeft _ _).1 hL) (Prod.ext ((triMid _ _).1 hM) ((triRight _ _).1 hR))

lemma triRecover (x : Row a c d)
    (mix : ∀ i, (i,false) ∈ x ↔ (i,true) ∉ x)
    (L : ∃! i : Fin a, (Sum.inl i,true) ∈ x)
    (M : ∃! j : Fin c, (Sum.inr (Sum.inl j),true) ∈ x)
    (R : ∃! k : Fin d, (Sum.inr (Sum.inr k),true) ∈ x) :
    ∃ p : Cells a c d, tri p=x := by
  obtain ⟨i,hi,ui⟩ := L
  obtain ⟨j,hj,uj⟩ := M
  obtain ⟨k,hk,uk⟩ := R
  let p : Cells a c d := (i,j,k)
  have ht (l : Labels a c d) : (l,true) ∈ tri p ↔ (l,true) ∈ x := by
    rcases l with v | v
    · exact (triLeft p v).trans ⟨fun h => h.symm ▸ hi,ui v⟩
    · rcases v with v | v
      · exact (triMid p v).trans ⟨fun h => h.symm ▸ hj,uj v⟩
      · exact (triRight p v).trans ⟨fun h => h.symm ▸ hk,uk v⟩
  refine ⟨p,?_⟩
  ext ⟨l,b⟩
  cases b with
  | false => exact (triPair p l).trans ((not_congr (ht l)).trans (mix l).symm)
  | true => exact ht l

def push {J X : Type*} [Fintype J] (f : J → X) (w : J → ℕ) (x : X) : ℕ := by
  classical exact ∑ i, if f i=x then w i else 0

lemma pushRecover {J X : Type*} [Fintype J] (f : J → X) (hf : Function.Injective f)
    (w : X → ℕ) (hs : ∀ x, 0 < w x → ∃ i, f i=x) :
    w = push f (w ∘ f) := by
  classical
  funext x
  by_cases h : ∃ i, f i=x
  · obtain ⟨i,rfl⟩ := h
    unfold push
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show f j ≠ f i from fun e => hji (hf e)]
    · simp
  · have hw : w x = 0 := by by_contra hn; exact h (hs x (Nat.pos_of_ne_zero hn))
    simp [push,hw,show ∀ i, f i ≠ x from fun i e => h ⟨i,e⟩]

lemma pushTest {J X : Type*} [Fintype J] [Fintype X] (f : J → X) (w : J → ℕ)
    (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then push f w x else 0) = ∑ i, if P (f i) then w i else 0 := by
  classical
  have norm (x : X) : (if P x then push f w x else 0) =
      ∑ i, if f i=x then (if P x then w i else 0) else 0 := by
    by_cases h : P x <;> simp [push,h]
  simp_rw [norm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  · simp

end

noncomputable section
variable {Ω J X : Type*} [Fintype Ω] [Fintype J] [Fintype X]
  [DecidableEq Ω] [DecidableEq X]

def backW (S M : ℕ) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u : J → X) (table : J → ℕ) : X → ℕ := fun x =>
  S*blockW r (fun _ => 1) x + ∑ j, table j * reserveCell M z r (p j) (q j) (v j) (s j) (t j) (u j) x

lemma tokenVal (y : J → X) (T : J → ℕ) (f : X → ℕ) :
    valW (blockW y T) f = ∑ j, T j * f (y j) := blockVal y T f

lemma backMoment (S M b : ℕ) (hM : 4 ≤ M) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u triple : J → X) (table : J → ℕ) (total : (∑ j, table j) = b)
    (f : X → ℕ) (H : ℕ) (hr : (∑ k, f (r k))=H)
    (hp : ∀ j, (∑ k, f (p j k))=H) (hq : ∀ j, (∑ k, f (q j k))=H)
    (hv : ∀ j, (∑ k, f (v j k))=H)
    (cube : ∀ j, f (r z)+f (p j z)+f (q j z)+f (v j z) =
      f (s j)+f (t j)+f (u j)+f (triple j)) :
    valW (fun x => backW S M z r p q v s t u table x + blockW triple table x) f = (S+b*M)*H := by
  classical
  have ht (j : J) := reserveMoment M hM z r (p j) (q j) (v j) (s j) (t j) (u j) (triple j) f H hr (hp j) (hq j) (hv j) (cube j)
  simp only [plusVal,backW,scaleVal,sumVal,blockVal,one_mul,hr]
  rw [Nat.add_assoc,←Finset.sum_add_distrib]
  simp_rw [←Nat.mul_add,ht]
  rw [←Finset.sum_mul,total]
  ring

lemma atomOutside (G : Finset X) (p : X) (h : p∈G) {x : X} (hx : x∉G) :
    atomW p x=0 := by
  have hn : p≠x := fun eq => hx (eq ▸ h)
  simp [atomW,hn]

lemma blockOutside (G : Finset X) (row : Ω → X) (h : ∀ k, row k∈G)
    (mult : Ω → ℕ) {x : X} (hx : x∉G) : blockW row mult x=0 := by
  classical
  unfold blockW
  exact Finset.sum_eq_zero fun k _ => by rw [atomOutside G _ (h k) hx, Nat.mul_zero]

lemma backOutside (G : Finset X) (S M : ℕ) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u : J → X) (T : J → ℕ) (rG : ∀ k, r k∈G)
    (pG : ∀ j k, p j k∈G) (qG : ∀ j k, q j k∈G) (vG : ∀ j k, v j k∈G)
    (sG : ∀ j, s j∈G) (tG : ∀ j, t j∈G) (uG : ∀ j, u j∈G)
    {x : X} (hx : x∉G) : backW S M z r p q v s t u T x=0 := by
  classical
  have jr (j : J) : reserveCell M z r (p j) (q j) (v j) (s j) (t j) (u j) x=0 := by
    simp [reserveCell, blockOutside G r rG _ hx,blockOutside G (p j) (pG j) _ hx,
      blockOutside G (q j) (qG j) _ hx,blockOutside G (v j) (vG j) _ hx,
      atomOutside G _ (sG j) hx,atomOutside G _ (tG j) hx,atomOutside G _ (uG j) hx]
  simp [backW,blockOutside G r rG _ hx,jr]

end

noncomputable section
open Finset
variable {a c d : ℕ}

def marks (p : Cells a c d) (x y z : Bool) : Finset (Labels a c d) :=
  (if x then {Sum.inl p.1} else ∅) ∪
   ((if y then {Sum.inr (Sum.inl p.2.1)} else ∅) ∪ (if z then {Sum.inr (Sum.inr p.2.2)} else ∅))

def markRow (p : Cells a c d) (x y z : Bool) : Row a c d :=
  bitsRow (fun l => decide (l ∈ marks p x y z))

lemma markTri (p : Cells a c d) : markRow p true true true = tri p := by
  classical
  ext l
  simp [marks,markRow,bitsRow,tri,Bool.or_left_comm,Bool.or_comm,Bool.or_assoc]

lemma chart_zero (s : Finset (Labels a c d)) :
    chart s 0 = bitsRow (fun l => decide (l∈s)) := by
  unfold chart
  congr 1
  funext l
  exact shiftZero s l

lemma markSelect (p : Cells a c d) (l : Labels a c d) (x y z : Bool) :
    decide (l∈marks p x y z) =
      select3 (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2)) l x y z := by
  rcases l with i | (j | k)
  · by_cases hi : i=p.1 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hi]
  · by_cases hj : j=p.2.1 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hj]
  · by_cases hk : k=p.2.2 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hk]

lemma marksCube (p : Cells a c d) (q : Test2 (Labels a c d)) :
    let h := fun x y z => q.valAt (markRow p x y z)
    h false false false + h true true false + h true false true + h false true true =
      h true false false + h false true false + h false false true + h true true true := by
  dsimp only
  simp only [markRow,bitsEval]
  cases q with
  | total => rfl
  | one i =>
    simpa only [Test2.evaluate,markSelect,localTest] using
      cubeBalance (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2))
        i i (fun b _ => if b then 1 else 0)
  | two i j ne =>
    simpa only [Test2.evaluate,markSelect,localTest] using
      cubeBalance (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2))
        i j (fun b c => if b && c then 1 else 0)

lemma emptySeed (I : Type) [Fintype I] [DecidableEq I] : ∅ ∈ smallSeeds I := by
  simp [smallSeeds]
lemma singletonSeed {I : Type} [Fintype I] [DecidableEq I] (i : I) : {i} ∈ smallSeeds I := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

def backTable (S M : ℕ) (T : Cells a c d → ℕ) : Row a c d → ℕ :=
  backW S M 0 (chart ∅) (fun p => chart (marks p true true false))
    (fun p => chart (marks p true false true)) (fun p => chart (marks p false true true))
    (fun p => markRow p true false false) (fun p => markRow p false true false)
    (fun p => markRow p false false true) T

lemma balancedTable (S M b : ℕ) (hM : 4 ≤ M) (T : Cells a c d → ℕ)
    (totalT : (∑ p,T p)=b) (q : Test2 (Labels a c d)) :
    valW (fun x => backTable S M T x + blockW tri T x) q.valAt = (S+b*M)*q.price := by
  apply backMoment S M b hM _ _ _ _ _ _ _ _ _ T totalT _ _
    (chartPrice _ q) (fun p => chartPrice _ q) (fun p => chartPrice _ q) (fun p => chartPrice _ q)
  intro p
  simpa only [chart_zero,←markTri,markRow,marks, Bool.false_eq_true,if_false,
    Finset.empty_union] using marksCube p q

lemma supportTable (S M : ℕ) (T : Cells a c d → ℕ) {x : Row a c d}
    (hx : x∉boards) : backTable S M T x=0 := by
  apply backOutside _ S M _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ hx
  · exact boardMem ∅ (emptySeed _)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inl p.1 : Labels a c d) (Sum.inr (Sum.inl p.2.1)) (by simp)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inl p.1 : Labels a c d) (Sum.inr (Sum.inr p.2.2)) (by simp)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inr (Sum.inl p.2.1) : Labels a c d) (Sum.inr (Sum.inr p.2.2)) (by simp)
  all_goals
    intro p
    unfold markRow
    rw [←chart_zero]
    apply boardMem
    simp only [marks, Bool.false_eq_true, if_false, if_true,Finset.empty_union,Finset.union_empty]
    exact singletonSeed _
end


noncomputable section
open Finset
open scoped BigOperators

def mass {X : Type*} [Fintype X] (e : X → ℕ) (P : X → Prop) : ℕ := by
  classical
  exact ∑ x, if P x then e x else 0

lemma uniqueHits {I X : Type*} [Fintype I] [Fintype X]
    (e : X → ℕ) (hit : I → X → Prop)
    (holes : ∀ i j, i ≠ j → mass e (fun x => hit i x ∧ hit j x) = 0)
    (total : (∑ x, e x) ≤ ∑ i, mass e (hit i)) :
    ∀ x, 0 < e x → ∃! i, hit i x := by
  classical
  have sep : ∀ x, 0 < e x → ∀ i j, hit i x → hit j x → i = j := by
    intro x hx i j hi hj
    by_contra h
    have hzero := holes i j h
    unfold mass at hzero
    have eq := (Finset.sum_eq_zero_iff.mp hzero) x (Finset.mem_univ _)
    simp [hi,hj] at eq
    omega
  let v (x : X) := ∑ i, if hit i x then e x else 0
  have lew (x : X) : v x ≤ e x := by
    by_cases h : 0 < e x
    · by_cases he : ∃ i, hit i x
      · obtain ⟨i,hi⟩ := he
        unfold v
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hn : ¬hit j x := fun hj => hji (sep x h j i hj hi)
          simp [hn]
        · simp
      · simp [v,show ∀ i, ¬hit i x from fun i hi => he ⟨i,hi⟩]
    · have hx : e x = 0 := by omega
      simp [v,hx]
  have full : (∑ x, e x) ≤ ∑ x, v x := by
    unfold mass at total
    unfold v
    rw [Finset.sum_comm] at total
    exact total
  intro x hx
  have ex : ∃ i, hit i x := by
    by_contra he
    have zero : v x = 0 := by
      simp [v,show ∀ i, ¬hit i x from fun i hi => he ⟨i,hi⟩]
    have bad : (∑ y, v y) < ∑ y, e y :=
      Finset.sum_lt_sum (fun y _ => lew y) ⟨x,Finset.mem_univ _,by omega⟩
    omega
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => sep x hx j i hj hi⟩

variable {a c d : ℕ}
def La (i : Fin a) (x : Row a c d) := (Sum.inl i,true) ∈ x
def Lb (j : Fin c) (x : Row a c d) := (Sum.inr (Sum.inl j),true) ∈ x
def Lc (k : Fin d) (x : Row a c d) := (Sum.inr (Sum.inr k),true) ∈ x

lemma pushMass {J X : Type*} [Fintype J] [Fintype X] (f : J → X) (w : J → ℕ)
    (P : X → Prop) : mass (push f w) P = mass w (P ∘ f) := by
  classical exact pushTest f w P

lemma cellAB (t : Cells a c d → ℕ) (i : Fin a) (j : Fin c) :
    mass (push tri t) (fun x => La i x ∧ Lb j x) = ∑ k : Fin d, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => La i x ∧ Lb j x) ]
  unfold mass
  simp [La,Lb,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]
  rw [Finset.sum_comm]; simp

lemma cellAC (t : Cells a c d → ℕ) (i : Fin a) (k : Fin d) :
    mass (push tri t) (fun x => La i x ∧ Lc k x) = ∑ j : Fin c, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => La i x ∧ Lc k x) ]
  unfold mass
  simp [La,Lc,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]

lemma cellBC (t : Cells a c d → ℕ) (j : Fin c) (k : Fin d) :
    mass (push tri t) (fun x => Lb j x ∧ Lc k x) = ∑ i : Fin a, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => Lb j x ∧ Lc k x) ]
  unfold mass
  simp [Lb,Lc,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]

lemma pushExpand (T : Cells a c d → ℕ) (x : Row a c d) :
    push tri T x = ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d, if tri (i,j,k)=x then T (i,j,k) else 0 := by
  classical
  simp only [push, Cells, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : tri (i,j,k)=x <;> simp [h]

lemma tabulate (e : Row a c d → ℕ) (b : ℕ)
    (AB : Fin a → Fin c → ℕ) (AC : Fin a → Fin d → ℕ) (BC : Fin c → Fin d → ℕ)
    (budget : (∑ x, e x) ≤ b)
    (mixed : ∀ x, 0 < e x → ∀ i, (i,false) ∈ x ↔ (i,true) ∉ x)
    (sa : ∀ i j : Fin a, i ≠ j → mass e (fun x => La i x ∧ La j x) = 0)
    (sb : ∀ i j : Fin c, i ≠ j → mass e (fun x => Lb i x ∧ Lb j x) = 0)
    (sc : ∀ i j : Fin d, i ≠ j → mass e (fun x => Lc i x ∧ Lc j x) = 0)
    (ta : b ≤ ∑ i : Fin a, mass e (La i))
    (tb : b ≤ ∑ j : Fin c, mass e (Lb j))
    (tc : b ≤ ∑ k : Fin d, mass e (Lc k))
    (hab : ∀ i j, mass e (fun x => La i x ∧ Lb j x) = AB i j)
    (hac : ∀ i k, mass e (fun x => La i x ∧ Lc k x) = AC i k)
    (hbc : ∀ j k, mass e (fun x => Lb j x ∧ Lc k x) = BC j k) :
    ∃ t : Fin a → Fin c → Fin d → ℕ,
      e = (fun x => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if tri (i,j,k) = x then t i j k else 0) ∧
      (∀ i j, ∑ k : Fin d, t i j k = AB i j) ∧
      (∀ i k, ∑ j : Fin c, t i j k = AC i k) ∧
      (∀ j k, ∑ i : Fin a, t i j k = BC j k) := by
  classical
  have hs (x) (hx : 0 < e x) : ∃ p : Cells a c d, tri p=x :=
    triRecover x (mixed x hx) (uniqueHits e La sa (budget.trans ta) x hx)
      (uniqueHits e Lb sb (budget.trans tb) x hx) (uniqueHits e Lc sc (budget.trans tc) x hx)
  let T := e ∘ (@tri a c d)
  have eq : e = push tri T := pushRecover tri triInj e hs
  refine ⟨fun i j k => T (i,j,k), ?_, ?_, ?_, ?_⟩
  · funext x
    exact (congrFun eq x).trans (pushExpand T x)
  · intro i j
    rw [eq] at hab
    exact (cellAB T i j).symm.trans (hab i j)
  · intro i k
    rw [eq] at hac
    exact (cellAC T i k).symm.trans (hac i k)
  · intro j k
    rw [eq] at hbc
    exact (cellBC T j k).symm.trans (hbc j k)

def pickLabel (l : Labels a c d) (x : Row a c d) := (l,true)∈x

lemma massExchange {J X : Type*} [Fintype J] [Fintype X] (T : J → ℕ) (f : J → X)
    (hit : J → Prop) (P : X → Prop) (eq : ∀ j, P (f j) ↔ hit j) :
    mass (push f T) P = mass T hit := by
  rw [pushMass]
  congr 1
  funext j
  exact propext (eq j)

lemma noDouble (T : Cells a c d → ℕ) (i j : Labels a c d)
    (h : ∀ p : Cells a c d, ¬(pickLabel i (tri p) ∧ pickLabel j (tri p))) :
    mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) = 0 := by
  rw [pushMass]
  simp [mass,Function.comp_def,h]

lemma marginalTotals {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (T : J → ℕ) (coord : J → K) :
    (∑ i : K, mass T (fun j => coord j=i)) = ∑ j, T j := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (coord j)]
  · simp
  · intro k _ hn
    simp [Ne.symm hn]
  · simp

lemma groupSums (T : Cells a c d → ℕ) :
    (∑ i : Fin a, mass (push tri T) (La i)) = ∑ p, T p := by
  calc
    _ = ∑ i : Fin a, mass T (fun p => p.1=i) := Finset.sum_congr rfl (fun i _ =>
      massExchange T tri _ _ (fun p => by simp [La,eq_comm]))
    _ = _ := marginalTotals T Prod.fst

lemma groupSumsB (T : Cells a c d → ℕ) :
    (∑ j : Fin c, mass (push tri T) (Lb j)) = ∑ p, T p := by
  calc
    _ = ∑ j : Fin c, mass T (fun p => p.2.1=j) := Finset.sum_congr rfl (fun j _ =>
      massExchange T tri _ _ (fun p => by simp [Lb,eq_comm]))
    _ = _ := marginalTotals T (fun p => p.2.1)

lemma groupSumsC (T : Cells a c d → ℕ) :
    (∑ k : Fin d, mass (push tri T) (Lc k)) = ∑ p, T p := by
  calc
    _ = ∑ k : Fin d, mass T (fun p => p.2.2=k) := Finset.sum_congr rfl (fun k _ =>
      massExchange T tri _ _ (fun p => by simp [Lc,eq_comm]))
    _ = _ := marginalTotals T (fun p => p.2.2)

lemma recoverSimilar (e : Row a c d → ℕ) (b : ℕ) (T : Cells a c d → ℕ)
    (totalT : (∑ p,T p)=b) (eb : (∑ x, e x)≤b)
    (pol : ∀ x, 0<e x → ∀ i, (i,false)∈x ↔ (i,true)∉x)
    (one : ∀ i, mass e (pickLabel i) = mass (push tri T) (pickLabel i))
    (two : ∀ i j, i≠j → mass e (fun x => pickLabel i x ∧ pickLabel j x) =
      mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x)) :
    ∃ t : Fin a → Fin c → Fin d → ℕ,
      e = (fun x => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if tri (i,j,k)=x then t i j k else 0) ∧
      (∀ i j, ∑ k, t i j k = ∑ k, T (i,j,k)) ∧
      (∀ i k, ∑ j, t i j k = ∑ j, T (i,j,k)) ∧
      (∀ j k, ∑ i, t i j k = ∑ i, T (i,j,k)) := by
  apply tabulate e b _ _ _ eb pol
  · intro i j ne
    exact (two (.inl i) (.inl j) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triLeft p i).mp h.1).trans ((triLeft p j).mp h.2).symm)))
  · intro i j ne
    exact (two (.inr (.inl i)) (.inr (.inl j)) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triMid p i).mp h.1).trans ((triMid p j).mp h.2).symm)))
  · intro i j ne
    exact (two (.inr (.inr i)) (.inr (.inr j)) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triRight p i).mp h.1).trans ((triRight p j).mp h.2).symm)))
  · rw [←totalT,←groupSums T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inl i)).symm)).le
  · rw [←totalT,←groupSumsB T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inr (.inl i))).symm)).le
  · rw [←totalT,←groupSumsC T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inr (.inr i))).symm)).le
  · intro i j
    exact (two (.inl i) (.inr (.inl j)) (by simp)).trans (cellAB T i j)
  · intro i k
    exact (two (.inl i) (.inr (.inr k)) (by simp)).trans (cellAC T i k)
  · intro j k
    exact (two (.inr (.inl j)) (.inr (.inr k)) (by simp)).trans (cellBC T j k)

lemma massAndSwap {X : Type*} [Fintype X] (w : X → ℕ) (P Q : X → Prop) :
    mass w (fun x => P x ∧ Q x) = mass w (fun x => Q x ∧ P x) := by
  unfold mass
  congr 1
  funext x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

lemma partitionMass {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (T : J → ℕ) (coord : J → K) (P : J → Prop) :
    (∑ k, mass T (fun p => P p ∧ coord p=k)) = mass T P := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [h]

lemma singleByPair {K : Type} [Fintype K] [DecidableEq K] (T : Cells a c d → ℕ)
    (coord : Cells a c d → K) (P : Row a c d → Prop) (Q : K → Row a c d → Prop)
    (h : ∀ j p, Q j (tri p) ↔ coord p=j) :
    (∑ j, mass (push tri T) (fun x => P x ∧ Q j x)) = mass (push tri T) P := by
  rw [pushMass tri T P,←partitionMass T coord (P ∘ tri)]
  exact Finset.sum_congr rfl (fun j _ => massExchange T tri _ _ (fun p => and_congr_right (fun _ => h j p)))

lemma equalProfiles (T U : Cells a c d → ℕ)
    (ab : ∀ (i : Fin a) (j : Fin c), (∑ k, T (i,j,k))=∑ k,U (i,j,k))
    (ac : ∀ (i : Fin a) (k : Fin d), (∑ j, T (i,j,k))=∑ j,U (i,j,k))
    (bc : ∀ (j : Fin c) (k : Fin d), (∑ i, T (i,j,k))=∑ i,U (i,j,k)) :
    (∀ i, mass (push tri T) (pickLabel i)=mass (push tri U) (pickLabel i)) ∧
    (∀ i j, i≠j → mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) =
      mass (push tri U) (fun x => pickLabel i x ∧ pickLabel j x)) := by
  let cross (i j : Labels a c d) := mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) =
    mass (push tri U) (fun x => pickLabel i x ∧ pickLabel j x)
  have sab (i : Fin a) (j : Fin c) : cross (.inl i) (.inr (.inl j)) :=
    (cellAB T i j).trans ((ab i j).trans (cellAB U i j).symm)
  have sac (i : Fin a) (k : Fin d) : cross (.inl i) (.inr (.inr k)) :=
    (cellAC T i k).trans ((ac i k).trans (cellAC U i k).symm)
  have sbc (j : Fin c) (k : Fin d) : cross (.inr (.inl j)) (.inr (.inr k)) :=
    (cellBC T j k).trans ((bc j k).trans (cellBC U j k).symm)
  have flip {i j} (h : cross i j) : cross j i := (massAndSwap _ _ _).trans (h.trans (massAndSwap _ _ _))
  have sng {K : Type} [Fintype K] [DecidableEq K] (i : Labels a c d)
      (coord : Cells a c d → K) (label : K → Labels a c d)
      (hh : ∀ j p, pickLabel (label j) (tri p) ↔ coord p=j)
      (hc : ∀ j, cross i (label j)) :
      mass (push tri T) (pickLabel i)=mass (push tri U) (pickLabel i) := by
    rw [←singleByPair T coord (pickLabel i) (fun j => pickLabel (label j)) hh,
      ←singleByPair U coord (pickLabel i) (fun j => pickLabel (label j)) hh]
    exact Finset.sum_congr rfl (fun j _ => hc j)
  constructor
  · intro l
    rcases l with i | (j | k)
    · exact sng _ (fun p => p.2.1) (fun j => .inr (.inl j))
        (fun j p => (triMid p j).trans eq_comm) (sab i)
    · exact sng _ (fun p => p.1) Sum.inl
        (fun i p => (triLeft p i).trans eq_comm) (fun i => flip (sab i j))
    · exact sng _ (fun p => p.1) Sum.inl
        (fun i p => (triLeft p i).trans eq_comm) (fun i => flip (sac i k))
  · intro l m ne
    have same (op : ∀ p : Cells a c d, ¬ (pickLabel l (tri p) ∧ pickLabel m (tri p))) :
        cross l m := (noDouble T l m op).trans (noDouble U l m op).symm
    rcases l with i | (j | k) <;> rcases m with i' | (j' | k')
    · apply same
      intro p h
      exact ne (congrArg Sum.inl (((triLeft p i).mp h.1).trans ((triLeft p i').mp h.2).symm))
    · exact sab i j'
    · exact sac i k'
    · exact flip (sab i' j)
    · apply same
      intro p h
      exact ne (congrArg (fun j : Fin c => (Sum.inr (Sum.inl j) : Labels a c d))
        (((triMid p j).mp h.1).trans ((triMid p j').mp h.2).symm))
    · exact sbc j k'
    · exact flip (sac i' k)
    · exact flip (sbc j' k)
    · apply same
      intro p h
      exact ne (congrArg (fun k : Fin d => (Sum.inr (Sum.inr k) : Labels a c d))
        (((triRight p k).mp h.1).trans ((triRight p k').mp h.2).symm))

end
noncomputable section

open Finset
variable {a c d : ℕ}


def clean (w : Row a c d → ℕ) := ∀ x, 0<w x → ∀ i : Labels a c d, (i,false)∈x ↔ (i,true)∉x

lemma cleanAt (x : Row a c d) (i : Labels a c d) :
    (arrow (n := (a,c,d)) (i,false) x = !(arrow (n := (a,c,d)) (i,true) x)) ↔
       ((i,false) ∈ x ↔ (i,true) ∉ x) := by
  by_cases l : (i,false)∈x <;> by_cases r : (i,true)∈x <;> simp [arrow,neg,bit,l,r]

lemma cleanArrow {x : Row a c d} (h : ∀ i : Labels a c d, (i,false)∈x ↔ (i,true)∉x) (i : Labels a c d) :
    arrow (n := (a,c,d)) (i,true) x = decide ((i,true)∈x) := by
  specialize h i
  by_cases l : (i,false)∈x <;> by_cases r : (i,true)∈x <;> simp_all [arrow,neg,bit]

lemma cleanPlus (u v : Row a c d → ℕ) : clean (fun x => u x+v x) ↔ clean u ∧ clean v := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (show 0<u x+v x by omega),fun x hx => h x (show 0<u x+v x by omega)⟩
  · rintro ⟨hu,hv⟩ x hx
    change 0 < u x+v x at hx
    by_cases hp : 0<u x
    · exact hu x hp
    · exact hv x (by omega)

lemma boardClean {x : Row a c d} (h : x ∈ boards) (i : Labels a c d) :
    (i,false)∈x ↔ (i,true)∉x := by
  obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hs
  cases hh : shiftBit s u i <;> simp [chart,bitsRow,hh]

lemma tableClean (T : Cells a c d → ℕ) : clean (push tri T) := by
  intro x h i
  by_contra bad
  have z (p : Cells a c d) : tri p≠x := by
    intro eq
    exact bad (eq ▸ triPair p i)
  simp [push,z] at h

lemma backClean (S M : ℕ) (T : Cells a c d → ℕ) : clean (backTable S M T) := by
  intro x h
  by_cases hx : x∈boards
  · exact boardClean hx
  · rw [supportTable S M T hx] at h
    omega

lemma blockPush (T : Cells a c d → ℕ) : blockW tri T = push tri T := by
  classical
  funext x
  unfold blockW push
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : tri j=x <;> simp [atomW,h]

lemma queryTotal (w : Row a c d → ℕ) : valW w (Test2.total (I := Labels a c d)).valAt = ∑ x,w x := by
  simp [valW,Test2.valAt,Test2.evaluate]
lemma queryOne (w : Row a c d → ℕ) (i : Labels a c d) :
    valW w (Test2.one i).valAt = mass w (pickLabel i) := by
  classical
  unfold valW mass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (i,true)∈x <;> simp [Test2.valAt,Test2.evaluate,pickLabel,h]
lemma queryTwo (w : Row a c d → ℕ) (i j : Labels a c d) (h : i≠j) :
    valW w (Test2.two i j h).valAt = mass w (fun x => pickLabel i x ∧ pickLabel j x) := by
  classical
  unfold valW mass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : (i,true)∈x <;> by_cases hj : (j,true)∈x <;> simp [Test2.valAt,Test2.evaluate,pickLabel,hi,hj]

lemma queryLaw (w : Row a c d → ℕ) (D : ℕ) :
    law w (fun i b => arrow (n := (a,c,d)) (i,b)) D ↔
    clean w ∧ valW w (Test2.total (I := Labels a c d)).valAt = 2*D ∧
      (∀ i, valW w (Test2.one i).valAt = D) ∧
      (∀ i j h, 2*valW w (Test2.two i j h).valAt = D) := by
  classical
  have hc : (∀ x, 0<w x → ∀ i, arrow (n := (a,c,d)) (i,false) x = !(arrow (n := (a,c,d)) (i,true) x)) ↔ clean w :=
    ⟨fun h x hx i => (cleanAt x i).mp (h x hx i),fun h x hx i => (cleanAt x i).mpr (h x hx i)⟩
  have h1 (hw : clean w) (i : Labels a c d) :
      tally w (arrow (n := (a,c,d)) (i,true)) = valW w (Test2.one i).valAt := by
    rw [queryOne]
    trans tally w (fun x => decide (pickLabel i x))
    · apply weightedCongr
      intro x hx
      rw [cleanArrow (hw x hx) i]
      by_cases hm : (i,true)∈x <;> simp [pickLabel,hm]
    · simp [tally,mass]
  have h2 (hw : clean w) (i j : Labels a c d) (ij : i≠j) :
      tally w (fun x => arrow (n := (a,c,d)) (i,true) x && arrow (n := (a,c,d)) (j,true) x) =
        valW w (Test2.two i j ij).valAt := by
    rw [queryTwo]
    trans tally w (fun x => decide (pickLabel i x ∧ pickLabel j x))
    · apply weightedCongr
      intro x hx
      rw [cleanArrow (hw x hx) i,cleanArrow (hw x hx) j]
      by_cases hi : (i,true)∈x <;> by_cases hj : (j,true)∈x <;> simp [pickLabel,hi,hj]
    · unfold tally mass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : pickLabel i x ∧ pickLabel j x <;> simp [h]
  rw [queryTotal]
  constructor
  · rintro ⟨hT,hP,hO,hB⟩
    have cw := hc.mp hP
    exact ⟨cw,hT,fun i => (h1 cw i).symm.trans (hO i),fun i j ij => by rw [←h2 cw i j ij]; exact hB i j ij⟩
  · rintro ⟨cw,hT,hO,hB⟩
    exact ⟨hT,hc.mpr cw,fun i => (h1 cw i).trans (hO i),fun i j ij => by rw [h2 cw i j ij]; exact hB i j ij⟩

lemma compareLaw (u v r : Row a c d → ℕ) (D : ℕ) (target : law (fun x => u x+r x)
    (fun i b => arrow (n := (a,c,d)) (i,b)) D) :
    law (fun x => u x+v x) (fun i b => arrow (n := (a,c,d)) (i,b)) D ↔
      clean v ∧ ∀ q : Test2 (Labels a c d), valW v q.valAt=valW r q.valAt := by
  rw [queryLaw,cleanPlus] at target ⊢
  simp only [plusVal] at target ⊢
  obtain ⟨⟨hu,hr⟩,hT,hO,hB⟩ := target
  constructor
  · rintro ⟨⟨_,hv⟩,t0,t1,t2⟩
    refine ⟨hv,fun q => ?_⟩
    cases q with
    | total => omega
    | one i => have := t1 i; have := hO i; omega
    | two i j h => have := t2 i j h; have := hB i j h; omega
  · rintro ⟨hv,same⟩
    refine ⟨⟨hu,hv⟩,?_,?_,?_⟩
    · rw [same]; exact hT
    · intro i; rw [same]; exact hO i
    · intro i j h; rw [same]; exact hB i j h

end

noncomputable section
open Finset
variable {a c d : ℕ}

lemma tableTotal (T : Cells a c d → ℕ) : (∑ x,push tri T x) = ∑ p,T p := by
  classical
  simpa [mass] using (pushMass tri T (fun _ => True))

def admissible (G : Finset (Row a c d)) (D b W : ℕ) [DecidableEq (X (a,c,d) → Bool)]
    (AB : Fin a → Fin c → ℕ) (AC : Fin a → Fin d → ℕ) (BC : Fin c → Fin d → ℕ) :=
    ∃ w : Row a c d → ℕ, (∀ x, x∉G → w x=0) ∧ (∑ x, w x)+b=W ∧
      ∀ e : Row a c d → ℕ, (∑ x,e x)≤b →
        (Valid (n := (a,c,d)) D (fun x => w x+e x) ↔
          ∃ t : Fin a → Fin c → Fin d → ℕ,
            e = (fun x => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d, if tri (i,j,k)=x then t i j k else 0) ∧
            (∀ i j, (∑ k,t i j k)=AB i j) ∧ (∀ i k, (∑ j,t i j k)=AC i k) ∧ (∀ j k, (∑ i,t i j k)=BC j k))

set_option maxHeartbeats 2000000 in
lemma structural60338 (a c d b : ℕ) (ha : 0<a) (hc : 0<c) (hd : 0<d) [DecidableEq (X (a,c,d) → Bool)] :
    let N := a+c+d
    let S := 1+N+Nat.choose N 2
    let M := 1+N+2*Nat.choose N 2
    let Q := 4*2^(Nat.log2 (N+1))
    let D := (Q/2)*(S+b*M)
    ∃ G : Finset (Row a c d), G.card ≤ N+1+Q*S ∧
      ∀ AB AC BC, (∑ i : Fin a, ∑ j : Fin c, AB i j)=b →
        admissible G D b ((N+3)*D) AB AC BC := by
  classical
  intro N S M Q D
  let G : Finset (Row a c d) := pureRows (n := (a,c,d)) ∪ boards
  let i0 : Labels a c d := Sum.inl ⟨0,ha⟩
  have nc : Fintype.card (Labels a c d) = N := by simp [Labels,N,Nat.add_assoc]
  have hM : 4≤M := by
    dsimp [M,N]; omega
  have eqQ : Q=4*2^(Nat.log2 (N+1)) := rfl
  have hp : 0<2^(Nat.log2 (N+1)) := by positivity
  have hh : 0<S := by dsimp [S]; omega
  have cp : b<D := by
    have qlo : 1≤Q/2 := by omega
    have bM : b ≤ b*M := by simpa using Nat.mul_le_mul_left b (show 1≤M by omega)
    have pD : S+b*M ≤ D := by simpa [D] using Nat.mul_le_mul_right (S+b*M) qlo
    omega
  refine ⟨G,?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    have hbd := boardSize (Labels a c d)
    rw [nc] at hbd
    have hpure := @pureRows_card (a,c,d)
    change (pureRows (n := (a,c,d))).card = Fintype.card (Labels a c d)+1 at hpure
    rw [nc] at hpure
    exact Nat.add_le_add hpure.le hbd
  · intro AB AC BC hAB
    by_cases feas : ∃ T : Cells a c d → ℕ,
        (∀ i j, (∑ k,T (i,j,k))=AB i j) ∧ (∀ i k, (∑ j,T (i,j,k))=AC i k) ∧
          (∀ j k, (∑ i,T (i,j,k))=BC j k)
    · obtain ⟨T,tAB,tAC,tBC⟩ := feas
      have ttotal : (∑ p,T p)=b := by simpa only [Cells,Fintype.sum_prod_type,tAB] using hAB
      let u := backTable S M T
      let r := push tri T
      have price (q : Test2 (Labels a c d)) : valW (fun x => u x+r x) q.valAt=(S+b*M)*q.price := by
        simpa only [u,r,blockPush] using balancedTable S M b hM T ttotal q
      have ref : law (fun x => u x+r x) (fun i b => arrow (n := (a,c,d)) (i,b)) D := by
        rw [queryLaw]
        refine ⟨(cleanPlus u r).mpr ⟨backClean _ _ _,tableClean _⟩,?_,?_,?_⟩
        · rw [price]; simp only [Test2.price,nc]
          have hhQ : 2*(Q/2)=Q := by omega
          change (S+b*M)*Q=2*((Q/2)*(S+b*M))
          calc
            (S+b*M)*Q = (2*(Q/2))*(S+b*M) := by rw [hhQ,Nat.mul_comm]
            _ = 2*((Q/2)*(S+b*M)) := Nat.mul_assoc _ _ _
        · intro i; rw [price]; simp only [Test2.price,nc]; exact Nat.mul_comm _ _
        · intro i j h; rw [price]; simp only [Test2.price,nc]
          have hhQ : 2*(Q/4)=Q/2 := by omega
          change 2*((S+b*M)*(Q/4))=(Q/2)*(S+b*M)
          rw [Nat.mul_comm (S+b*M),←Nat.mul_assoc,hhQ]
      have rsz : (∑ x,r x)=b := (tableTotal T).trans ttotal
      have uz : (∑ x,u x)+b=2*D := by
        have sz := ref.1
        rw [Finset.sum_add_distrib,rsz] at sz
        exact sz
      let w := fun x => anchors (n := (a,c,d)) D x +u x
      refine ⟨w,?_,?_,?_⟩
      · intro x hx
        have hx1 : x∉(pureRows (n := (a,c,d))) := fun h => hx (Finset.mem_union_left _ h)
        have hx2 : x∉(boards (I := Labels a c d)) := fun h => hx (Finset.mem_union_right _ h)
        simp [w,anchors,hx1,u,supportTable S M T hx2]
      · change (∑ x : Row a c d, (anchors (n := (a,c,d)) D x+u x))+b=_
        rw [Finset.sum_add_distrib,anchorsMass (n := (a,c,d)) D]
        change (Fintype.card (Labels a c d)+1)*D+(∑ x,u x)+b = _
        rw [nc,Nat.add_assoc,uz]; ring
      · intro e eb
        have eb' : (∑ x : Row a c d, (u x+e x)) ≤ 2*D := by rw [Finset.sum_add_distrib]; omega
        change Valid (n := (a,c,d)) D (fun x => (anchors (n := (a,c,d)) D x+u x)+e x) ↔ _
        simp only [Nat.add_assoc]
        refine (anchoredLaw (n := (a,c,d)) i0 (fun x : Row a c d => u x+e x) D eb').trans ?_
        refine (compareLaw (a := a) (c := c) (d := d) u e r D ref).trans ?_
        constructor
        · rintro ⟨cl,eq⟩
          have s1 (i : Labels a c d) := eq (.one i)
          have s2 (i j : Labels a c d) (h : i≠j) := eq (.two i j h)
          simp only [queryOne] at s1
          simp only [queryTwo] at s2
          obtain ⟨t,te,tab,tac,tbc⟩ := recoverSimilar e b T ttotal eb cl s1 s2
          exact ⟨t,te,fun i j => (tab i j).trans (tAB i j),fun i k => (tac i k).trans (tAC i k),
            fun j k => (tbc j k).trans (tBC j k)⟩
        · rintro ⟨t,te,tab,tac,tbc⟩
          let U : Cells a c d → ℕ := fun p => t p.1 p.2.1 p.2.2
          have eu : e=push tri U := by
            funext x
            exact (congrFun te x).trans (pushExpand U x).symm
          have uAB (i j) : (∑ k,U (i,j,k))=∑ k,T (i,j,k) := (tab i j).trans (tAB i j).symm
          have uAC (i k) : (∑ j,U (i,j,k))=∑ j,T (i,j,k) := (tac i k).trans (tAC i k).symm
          have uBC (j k) : (∑ i,U (i,j,k))=∑ i,T (i,j,k) := (tbc j k).trans (tBC j k).symm
          have same := equalProfiles U T uAB uAC uBC
          rw [eu]
          refine ⟨tableClean _,fun q => ?_⟩
          cases q with
          | total => simp only [queryTotal,r,tableTotal,Cells,Fintype.sum_prod_type,uAB]
          | one i => exact (queryOne _ _).trans ((same.1 i).trans (queryOne _ _).symm)
          | two i j h => exact (queryTwo _ i j h).trans ((same.2 i j h).trans (queryTwo _ i j h).symm)
    · let W := (N+3)*D-b
      let w := fun x : Row a c d => if x=Finset.univ then W else 0
      obtain ⟨hs,invalid⟩ := noTableWeight (n := (a,c,d)) i0 D b W cp
      refine ⟨w,?_,?_,?_⟩
      · intro x hx
        have xn : x≠Finset.univ := by
          rintro rfl
          exact hx (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        simp [w,xn]
      · change (∑ x : Row a c d, if x=Finset.univ then W else 0)+b=_
        have sumW : (∑ x : Row a c d, if x=Finset.univ then W else 0) = W := by simp
        rw [sumW]
        have hW : D≤(N+3)*D := by simpa using Nat.mul_le_mul_right D (show 1≤N+3 by omega)
        exact Nat.sub_add_cancel (by omega)
      · intro e he
        constructor
        · intro yes
          exact False.elim (invalid e he yes)
        · rintro ⟨t,_,ab,ac,bc⟩
          exact False.elim (feas ⟨fun p => t p.1 p.2.1 p.2.2,ab,ac,bc⟩)
end

end PEqualNP.Outside.L_meta_60338

theorem PEqualNP.Outside.L_meta_60338 : ∀ (a c d b : Nat), 0 < a → 0 < c → 0 < d →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let N := a+c+d
  let I := Sum (Fin a) (Sum (Fin c) (Fin d))
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  let S := 1+N+Nat.choose N 2
  let Q := 4 * 2^(Nat.log2 (N+1))
  let D := (Q/2)*(S + b*(1+N+2*Nat.choose N 2))
  let triple := fun (i : Fin a) (j : Fin c) (k : Fin d) =>
    let labels : Finset I := {Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k)}
    (Finset.univ : Finset V).filter (fun v => v.2 = decide (v.1 ∈ labels))
  let liftTable := fun (t : Fin a → Fin c → Fin d → Nat) (x : X) =>
    ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d, if triple i j k = x then t i j k else 0
  ∃ G : Finset X, G.card ≤ N+1+Q*S ∧
    ∀ (AB : Fin a → Fin c → Nat) (AC : Fin a → Fin d → Nat) (BC : Fin c → Fin d → Nat),
      (∑ i : Fin a, ∑ j : Fin c, AB i j) = b →
      (∀ i, (∑ j : Fin c, AB i j) = ∑ k : Fin d, AC i k) →
      (∀ j, (∑ i : Fin a, AB i j) = ∑ k : Fin d, BC j k) →
      (∀ k, (∑ i : Fin a, AC i k) = ∑ j : Fin c, BC j k) →
      ∃ w : X → Nat, (∀ x, x ∉ G → w x = 0) ∧ (∑ x, w x) + b = (N+3)*D ∧
        ∀ e : X → Nat, (∑ x, e x) ≤ b →
          (valid D (fun x => w x + e x) ↔
            ∃ t : Fin a → Fin c → Fin d → Nat, e = liftTable t ∧
              (∀ i j, (∑ k : Fin d, t i j k) = AB i j) ∧
              (∀ i k, (∑ j : Fin c, t i j k) = AC i k) ∧
              (∀ j k, (∑ i : Fin a, t i j k) = BC j k)) := by
  intro a c d b ha hc hd N I V X bit neg same raw need fits valid S Q D triple liftTable
  letI decFn : DecidableEq (X → Bool) := fun f g => Classical.propDecidable (f = g)
  have hbit : bit = @PEqualNP.Outside.L_meta_60338.bit (a,c,d) := by
    funext v x
    dsimp only [bit,PEqualNP.Outside.L_meta_60338.bit]
    congr
  have hneg : neg = @PEqualNP.Outside.L_meta_60338.neg (a,c,d) := by
    funext v x
    dsimp only [neg,PEqualNP.Outside.L_meta_60338.neg]
    rw [hbit] <;> rfl
  have hsame : same = @PEqualNP.Outside.L_meta_60338.same (a,c,d) := by
    funext i x
    dsimp only [same,PEqualNP.Outside.L_meta_60338.same]
    rw [hbit]
    exact @Bool.decide_congr _ _ (Classical.propDecidable _) (instDecidableEqBool _ _) Iff.rfl
  have hraw : raw = @PEqualNP.Outside.L_meta_60338.raw (a,c,d) decFn := by
    change ({fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))) = _
    rw [hbit,hsame] <;> rfl
  have hneed : need = @PEqualNP.Outside.L_meta_60338.need (a,c,d) decFn := by
    change (Finset.univ.image neg ∪ Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
      Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
      Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)) = _
    rw [hbit,hneg] <;> rfl
  have hvalid (w : X → ℕ) : valid D w = @PEqualNP.Outside.L_meta_60338.Valid (a,c,d) decFn D w := by
    apply propext
    unfold PEqualNP.Outside.L_meta_60338.Valid PEqualNP.Outside.L_meta_60338.Keeps
    constructor <;> intro h loss hl S g
    · have h' := h loss hl S g
      change PEqualNP.Outside.L_meta_60338.Fits _ (raw ∪ S.image neg).toList need g ↔
        PEqualNP.Outside.L_meta_60338.Fits _ (raw ∪ S.image neg).toList need g at h'
      rw [hraw,hneg,hneed] at h'
      convert h' using 2 <;> ext x <;> simp
    · change PEqualNP.Outside.L_meta_60338.Fits _ (raw ∪ S.image neg).toList need g ↔
        PEqualNP.Outside.L_meta_60338.Fits _ (raw ∪ S.image neg).toList need g
      rw [hraw,hneg,hneed]
      convert h loss hl S g using 2 <;> ext x <;> simp
  have ht (i : Fin a) (j : Fin c) (k : Fin d) : triple i j k = PEqualNP.Outside.L_meta_60338.tri (i,j,k) := by
    ext v
    simp only [triple,PEqualNP.Outside.L_meta_60338.tri,Finset.mem_filter,
      Finset.mem_univ,true_and]
    have bridge (z : Bool) (p q : Prop) (left : Decidable p) (right : Decidable q)
        (eq : p ↔ q) : z = @decide p left ↔ z = @decide q right := by
      rw [@Bool.decide_congr p q left right eq]
    apply bridge
    simp only [Finset.mem_insert,Finset.mem_singleton]
  have hlift (t : Fin a → Fin c → Fin d → ℕ) (x : X) :
      liftTable t x = ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if PEqualNP.Outside.L_meta_60338.tri (i,j,k)=x then t i j k else 0 := by
    dsimp only [liftTable]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [ht]
    by_cases h : PEqualNP.Outside.L_meta_60338.tri (i,j,k)=x <;> simp [h]
  obtain ⟨G,card,res⟩ := @PEqualNP.Outside.L_meta_60338.structural60338 a c d b ha hc hd decFn
  refine ⟨G,card,?_⟩
  intro AB AC BC total _ _ _
  obtain ⟨w,sub,amt,ok⟩ := res AB AC BC total
  refine ⟨w,sub,amt,?_⟩
  intro e eb
  rw [hvalid]
  have h := ok e eb
  have eq (t : Fin a → Fin c → Fin d → ℕ) : liftTable t =
      fun x : X => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if PEqualNP.Outside.L_meta_60338.tri (i,j,k)=x then t i j k else 0 := funext (hlift t)
  constructor
  · intro y
    obtain ⟨t,he,v1,v2,v3⟩ := h.mp y
    exact ⟨t,he.trans (eq t).symm,v1,v2,v3⟩
  · rintro ⟨t,he,v1,v2,v3⟩
    exact h.mpr ⟨t,he.trans (eq t),v1,v2,v3⟩
