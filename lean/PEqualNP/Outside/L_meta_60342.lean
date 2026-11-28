import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60342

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

abbrev V (n : ℕ) := Fin n × Bool
abbrev X (n : ℕ) := Finset (V n)

def bit {n} (v : V n) (x : X n) : Bool := decide (v ∈ x)
def neg {n} (v : V n) (x : X n) : Bool := !(bit v x)
def same {n} (i : Fin n) (x : X n) : Bool := bit (i,false) x == bit (i,true) x
def mixed {n} (i : Fin n) (x : X n) : Bool := !(same i x)
def zeroPair {n} (i : Fin n) (x : X n) : Bool := neg (i,false) x && neg (i,true) x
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

def star {n} (i : Fin n) : X n := Finset.univ.filter (fun v => v.1 ≠ i)

def pureRows {n} : Finset (X n) := insert Finset.univ (Finset.univ.image star)

lemma mem_raw_const {n} [DecidableEq (X n → Bool)] (c : Bool) : (fun _ => c : X n → Bool) ∈ raw := by
  cases c <;> simp [raw]

lemma mem_raw_bit {n} [DecidableEq (X n → Bool)] (v : V n) : bit v ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_raw_same {n} [DecidableEq (X n → Bool)] (i : Fin n) : same i ∈ raw := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

lemma mem_raw_mixed {n} [DecidableEq (X n → Bool)] (i : Fin n) : mixed i ∈ raw := by
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma mem_need_neg {n} [DecidableEq (X n → Bool)] (v : V n) : neg v ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma mem_need_zeroPair {n} [DecidableEq (X n → Bool)] (i : Fin n) : zeroPair i ∈ need := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))

lemma arrow_true {n} (i : Fin n) : arrow (i,true) = (fun x => neg (i,false) x && bit (i,true) x) := by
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

lemma bit_star {n} (i : Fin n) (v : V n) : bit v (star i) = decide (v.1 ≠ i) := by
  simp [bit,star]

lemma bit_top {n} (v : V n) : bit v Finset.univ = true := by simp [bit]

lemma fits_seed {n} [DecidableEq (X n → Bool)] {A : Finset (X n)} {S : Finset (V n)} {g : ℕ}
    (hs : pureRows ⊆ A) (h : Fits A (raw ∪ S.image neg).toList need g) (i : Fin n) :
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
    (seeds : ∀ i, ∃ b : Bool, (i,b) ∈ S) (budget : 5*n-S.card ≤ p) :
    Fits A (raw ∪ S.image neg).toList need p := by
  let L := (raw ∪ S.image neg).toList
  have rawHas (gs) (f) (h : f ∈ raw) : Has L gs f :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_left _ h))
  have seedHas (gs) (v) (h : v ∈ S) : Has L gs (neg v) :=
    Has.input _ (Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have localG (gs : List Gate) (ok : Ok L.length gs) (i : Fin n) :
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
  have batch (s : Finset (Fin n)) :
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
  have hL : 0 < L.length := by have := rawHas [] _ (mem_raw_const (n := n) false); obtain ⟨t,ht,_⟩ := this; simpa using (Nat.zero_lt_of_lt ht)
  refine fits_of_has hL ok (by omega) (fun f hf => ?_)
  rcases need_cases hf with ⟨v,rfl⟩ | ⟨i,rfl⟩ | ⟨v,rfl⟩
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).2
  · exact (cols i (Finset.mem_univ _)).1
  · exact ((cols v.1 (Finset.mem_univ _)).2 v.2).1


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Tag (n : ℕ) := V n ⊕ (Fin n ⊕ V n)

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

lemma neg_star {n} (v : V n) (i : Fin n) : neg v (star i) = decide (v.1 = i) := by
  simp [neg,bit_star]

lemma zeroPair_star {n} (i j : Fin n) : zeroPair i (star j) = decide (i = j) := by
  simp [zeroPair,neg_star]

lemma arrow_star {n} (v : V n) (i : Fin n) : arrow v (star i) = false := by
  simp [arrow,neg_star,bit_star]

lemma mixed_star {n} (i j : Fin n) : mixed i (star j) = false := by
  simp [mixed,same,bit_star]

lemma signal_inj {n} {A : Finset (X n)} (pure : pureRows ⊆ A) (sep : Separates A) :
    ∀ t u : Tag n, Agree A (signal t) (signal u) → t = u := by
  classical
  have hstar (i : Fin n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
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
  have hstar (i : Fin n) : star i ∈ A := pure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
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
    5*n-S.card ≤ p := by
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
  have hk : keys.card = 5*n-S.card := by
    dsimp [keys]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ Sum.inl_injective]
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  simpa [hk] using (by simpa using cnt : keys.card ≤ C.size).trans hsize


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Atom (n : ℕ) := Fin n ⊕ V n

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
    Fits A (raw ∪ (Finset.univ : Finset (V n)).image neg).toList need (3*n-1) := by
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
  have hsz : gs.length = 3*n-1 := by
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
      have C := (H Finset.univ (3*n-1)).1 (collision A v q)
      have B := bound_from_separation (Finset.subset_univ _) fullSeparates C
      have hn : 0 < n := Nat.zero_lt_of_lt v.1.isLt
      simp [Fintype.card_prod] at B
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

def empirical {ι α : Type} [Fintype ι] [DecidableEq α] (rows : ι → α) (x : α) : ℕ :=
  (Finset.univ.filter (fun r => rows r = x)).card

lemma sum_empirical {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (rows : ι → α) (p : α → ℕ) :
    (∑ x, empirical rows x * p x) = ∑ r, p (rows r) := by
  classical
  simp only [empirical, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (rows r)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma empirical_total {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (rows : ι → α) :
    (∑ x, empirical rows x) = Fintype.card ι := by
  simpa using sum_empirical rows (fun _ => 1)

lemma empirical_dist {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α] (rows : ι → α) (f g : α → Bool) :
    Dist (empirical rows) f g = (Finset.univ.filter (fun r => f (rows r) ≠ g (rows r))).card := by
  unfold Dist
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  convert sum_empirical rows (fun x => if f x ≠ g x then 1 else 0) using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x ≠ g x <;> simp [h]

lemma empirical_pos {ι α : Type} [Fintype ι] [DecidableEq α] (rows : ι → α) (x : α) :
    0 < empirical rows x ↔ ∃ r, rows r = x := by
  simp [empirical,Finset.card_pos,Finset.Nonempty]

lemma pureRows_card {n} : (pureRows : Finset (X n)).card = n+1 := by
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

lemma same_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (i : Fin n) : same i x = true := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩ <;> simp [same,bit_top,bit_star]

lemma arrow_on_pureRows {n} (x : X n) (hx : x ∈ pureRows) (v : V n) : arrow v x = false := by
  simp only [pureRows,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | ⟨j,rfl⟩
  · simp [arrow,neg,bit_top]
  · exact arrow_star _ _


/-- The two auxiliary words and the two directions of each edge. -/
def capacityCode {K : Type*} [Fintype K] {n : ℕ}
    (W : Fin n × Bool → Finset K) : Bool ⊕ (Fin n × Bool) → Finset K
  | .inl false => ∅
  | .inl true => Finset.univ
  | .inr a => W a

private theorem capacity_card_erase {K : Type*} [DecidableEq K] (q : K) (s : Finset K) :
    s.card = (s.erase q).card + if q ∈ s then 1 else 0 := by
  by_cases h : q ∈ s
  · rw [if_pos h]
    exact (Finset.card_erase_add_one h).symm
  · simp [h, Finset.erase_eq_of_notMem h]

private theorem capacity_even_eq_of_erase {K : Type*} [DecidableEq K] {q : K}
    {s t : Finset K} (hs : Even s.card) (ht : Even t.card) (he : s.erase q = t.erase q) :
    s = t := by
  have hsc := capacity_card_erase q s
  have htc := capacity_card_erase q t
  rw [he] at hsc
  have hq : q ∈ s ↔ q ∈ t := by
    rw [Nat.even_iff] at hs ht
    by_cases hqs : q ∈ s <;> by_cases hqt : q ∈ t <;>
      simp [hqs, hqt] at hsc htc ⊢ <;> omega
  ext x
  by_cases hx : x = q
  · subst x
    exact hq
  · have hh : x ∈ s.erase q ↔ x ∈ t.erase q := by rw [he]
    exact ⟨fun h => (Finset.mem_erase.mp (hh.mp (Finset.mem_erase.mpr ⟨hx, h⟩))).2,
      fun h => (Finset.mem_erase.mp (hh.mpr (Finset.mem_erase.mpr ⟨hx, h⟩))).2⟩

/-- A saturated puncture of a face containing the empty word forces even cardinalities. -/
private theorem capacity_face_even {K : Type*} [DecidableEq K] (p q : K)
    (F : Finset (Finset K))
    (hinj : ∀ t : K, Set.InjOn (fun s : Finset K => s.erase t) (F : Set (Finset K)))
    (hempty : ∅ ∈ F)
    (hface : ∀ s ∈ F, p ∉ s)
    (hsat : ∀ r : Finset K, q ∉ r → p ∉ r → ∃ s ∈ F, s.erase q = r) :
    ∀ s ∈ F, Even s.card := by
  have aux (r : Finset K) : q ∉ r → p ∉ r → ∀ s ∈ F, s.erase q = r → Even s.card := by
    induction r using Finset.induction_on with
    | empty =>
      intro _ _ s hs hse
      have h : s = ∅ := hinj q hs hempty (by simpa using hse)
      simp [h]
    | insert x r hxr ih =>
      intro hqi hpi s hs hsp
      have hqx : q ≠ x := by
        intro e
        subst x
        exact hqi (Finset.mem_insert_self _ _)
      have hqr : q ∉ r := fun h => hqi (Finset.mem_insert_of_mem h)
      have hpr : p ∉ r := fun h => hpi (Finset.mem_insert_of_mem h)
      obtain ⟨t, ht, htp⟩ := hsat r hqr hpr
      have hte := ih hqr hpr t ht htp
      have hflip : ¬ (q ∈ t ↔ q ∈ s) := by
        intro hsame
        have hErase : t.erase x = s.erase x := by
          ext y
          by_cases hyx : y = x
          · subst y
            simp
          by_cases hyq : y = q
          · subst y
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h => ⟨hqx, hsame.mp h.2⟩, fun h => ⟨hqx, hsame.mpr h.2⟩⟩
          have hyt : y ∈ t ↔ y ∈ r := by
            rw [← htp, Finset.mem_erase]
            simp [hyq]
          have hys : y ∈ s ↔ y ∈ insert x r := by
            rw [← hsp, Finset.mem_erase]
            simp [hyq]
          simp only [Finset.mem_erase, hyt, hys, hyx, Finset.mem_insert, false_or]
        have hts : t = s := hinj x ht hs hErase
        have hre : r = insert x r := htp.symm.trans
          ((congrArg (fun f : Finset K => f.erase q) hts).trans hsp)
        exact hxr (hre.symm ▸ Finset.mem_insert_self x r)
      have htc := capacity_card_erase q t
      have hsc := capacity_card_erase q s
      rw [htp] at htc
      rw [hsp, Finset.card_insert_of_notMem hxr] at hsc
      rw [Nat.even_iff] at hte ⊢
      by_cases hqt : q ∈ t <;> by_cases hqs : q ∈ s <;>
        simp [hqt, hqs] at hflip htc hsc <;> omega
  intro s hs
  exact aux (s.erase q) (Finset.notMem_erase _ _)
    (fun h => hface s hs (Finset.mem_erase.mp h).2) s hs rfl

/-- A puncture-injective family has at most `2^(k-2)-1` disjoint directed pairs.
If a position is outside both words of one pair, exclusion of its union costs two pairs. -/
theorem upperCapacity {n m : ℕ} (W : Fin n × Bool → Finset (Fin (2*m+6)))
    (hinj : ∀ p : Fin (2*m+6), Function.Injective (fun a => (capacityCode W a).erase p))
    (hdisj : ∀ i : Fin n, Disjoint (W (i, false)) (W (i, true)))
    (hunion : ∀ i j : Fin n, i ≠ j → ∀ b : Bool, W (i, false) ∪ W (i, true) ≠ W (j, b)) :
    n ≤ 2^(2*m+6-2)-1 ∧
      ((∃ p : Fin (2*m+6), ∃ i : Fin n, p ∉ W (i, false) ∧ p ∉ W (i, true)) →
        n+2 ≤ 2^(2*m+6-2)-1) := by
  classical
  let V := Fin (2*m+6)
  let α := Bool ⊕ (Fin n × Bool)
  let M : ℕ := 2^(2*m+6-2)
  let a₀ : V := ⟨0, by omega⟩
  let a₁ : V := ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := by
    intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hdom : (Finset.univ : Finset α).card = 2+n*2 := by
    simp [α, Fintype.card_sum, Fintype.card_prod]
  have hOneCard (p : V) : ((Finset.univ : Finset V).erase p).powerset.card = 2*M := by
    have hexp : 2*m+6-1 = (2*m+6-2)+1 := by omega
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    rw [show Fintype.card V = 2*m+6 from Fintype.card_fin _, hexp, pow_succ]
    simp [M, Nat.mul_comm]
  have hbound : (Finset.univ : Finset α).card ≤
      ((Finset.univ : Finset V).erase a₀).powerset.card := by
    apply Finset.card_le_card_of_injOn (fun a : α => (capacityCode W a).erase a₀) _
      (hinj a₀).injOn
    intro a _
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
  rw [hdom, hOneCard] at hbound
  have hn : n ≤ M-1 := by omega
  refine ⟨hn, ?_⟩
  rintro ⟨p, i, hi₀, hi₁⟩
  change n+2 ≤ M-1
  by_contra! hnear
  obtain ⟨q, hqp⟩ : ∃ q : V, q ≠ p := by
    by_cases h : a₀ = p
    · exact ⟨a₁, fun he => ha₀₁ (h.trans he.symm)⟩
    · exact ⟨a₀, h⟩
  let D₀ : Finset α := Finset.univ.filter (fun a => p ∉ capacityCode W a)
  let D₁ : Finset α := Finset.univ.filter (fun a => p ∈ capacityCode W a)
  have hpart : D₁.card + D₀.card = 2+n*2 := by
    exact (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun a => p ∈ capacityCode W a)).trans hdom
  have hD₁ : D₁.card ≤ n := by
    let key : α → Option (Fin n) := Sum.elim (fun _ => none) (fun a => some a.1)
    let keys : Finset (Option (Fin n)) := insert none ((Finset.univ.erase i).image some)
    have hK : keys.card = n := by
      have hnone : (none : Option (Fin n)) ∉ (Finset.univ.erase i).image some := by simp
      have hsome : Function.Injective (some : Fin n → Option (Fin n)) := by
        intro a b h
        simpa using h
      change (insert none ((Finset.univ.erase i).image some)).card = n
      rw [Finset.card_insert_of_notMem hnone, Finset.card_image_of_injective _ hsome,
        Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← hK]
    apply Finset.card_le_card_of_injOn key
    · intro a ha
      have hpa := (Finset.mem_filter.mp (show a ∈ D₁ from ha)).2
      change key a ∈ keys
      cases a with
      | inl b => simp [key, keys]
      | inr a =>
        obtain ⟨j, b⟩ := a
        have hji : j ≠ i := by
          intro h
          subst j
          cases b
          · exact hi₀ hpa
          · exact hi₁ hpa
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩))
    · intro a ha b hb he
      have hpa := (Finset.mem_filter.mp (show a ∈ D₁ from ha)).2
      have hpb := (Finset.mem_filter.mp (show b ∈ D₁ from hb)).2
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          cases a <;> cases b
          · rfl
          · exact False.elim (Finset.notMem_empty p hpa)
          · exact False.elim (Finset.notMem_empty p hpb)
          · rfl
        | inr b => simp [key] at he
      | inr a =>
        cases b with
        | inl b => simp [key] at he
        | inr b =>
          obtain ⟨j, c⟩ := a
          obtain ⟨l, d⟩ := b
          have hjl : j = l := by simpa [key] using he
          subst l
          change p ∈ W (j, c) at hpa
          change p ∈ W (j, d) at hpb
          cases c <;> cases d
          · rfl
          · exact False.elim ((Finset.disjoint_left.mp (hdisj j)) hpa hpb)
          · exact False.elim ((Finset.disjoint_left.mp (hdisj j)) hpb hpa)
          · rfl
  -- At either near-maximal width, the pure pair uses no word on the p-present
  -- face. Thus the p-absent face must saturate after erasing a second position.
  have hD₀ : M ≤ D₀.card := by omega
  let R : Finset V := ((Finset.univ : Finset V).erase p).erase q
  have hR : R.powerset.card = M := by
    have hqmem : q ∈ (Finset.univ : Finset V).erase p :=
      Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩
    have hexp : 2*m+6-1-1 = 2*m+6-2 := by omega
    simp only [R, M, Finset.card_powerset, Finset.card_erase_of_mem hqmem,
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
      Fintype.card_fin, hexp]
  have hProjected : D₀.image (fun a => (capacityCode W a).erase q) = R.powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      have hpa := (Finset.mem_filter.mp ha).2
      apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨hxq, hxa⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr
        ⟨fun he => hpa (he ▸ hxa), Finset.mem_univ _⟩⟩
    · rw [hR, Finset.card_image_of_injective _ (hinj q)]
      exact hD₀
  let F : Finset (Finset V) := D₀.image (capacityCode W)
  have hmem (a : α) (ha : p ∉ capacityCode W a) : capacityCode W a ∈ F :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hFempty : ∅ ∈ F := hmem (.inl false) (Finset.notMem_empty p)
  have hFface : ∀ s ∈ F, p ∉ s := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp ha).2
  have hFinj (t : V) : Set.InjOn (fun s : Finset V => s.erase t) (F : Set (Finset V)) := by
    intro s hs r hr he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (show s ∈ F from hs)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (show r ∈ F from hr)
    exact congrArg (capacityCode W) (hinj t he)
  have hFsat (r : Finset V) (hrq : q ∉ r) (hrp : p ∉ r) : ∃ s ∈ F, s.erase q = r := by
    have hr : r ∈ R.powerset := by
      apply Finset.mem_powerset.mpr
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => hrq (he ▸ hx), Finset.mem_erase.mpr
        ⟨fun he => hrp (he ▸ hx), Finset.mem_univ _⟩⟩
    rw [← hProjected] at hr
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hr
    exact ⟨capacityCode W a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, he⟩
  have heven := capacity_face_even p q F hFinj hFempty hFface hFsat
  have hE₀ : Even (W (i, false)).card := heven _ (hmem (.inr (i, false)) hi₀)
  have hE₁ : Even (W (i, true)).card := heven _ (hmem (.inr (i, true)) hi₁)
  let U := W (i, false) ∪ W (i, true)
  have hUp : p ∉ U := by simp [U, hi₀, hi₁]
  have hUE : Even U.card := by
    change Even (W (i, false) ∪ W (i, true)).card
    rw [Finset.card_union_of_disjoint (hdisj i), Nat.even_add]
    exact ⟨fun _ => hE₁, fun _ => hE₀⟩
  obtain ⟨s, hs, hsq⟩ := hFsat (U.erase q) (Finset.notMem_erase _ _)
    (fun h => hUp (Finset.mem_erase.mp h).2)
  have hUF : U ∈ F := (capacity_even_eq_of_erase (heven s hs) hUE hsq) ▸ hs
  have hne (b : Bool) : W (i, b) ≠ ∅ := by
    intro h
    have hproj : (capacityCode W (.inr (i, b))).erase q =
        (capacityCode W (.inl false)).erase q := by simp [capacityCode, h]
    have hf := hinj q hproj
    cases hf
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hUF
  cases a with
  | inl b =>
    cases b
    · have hUempty : U = ∅ := he.symm
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hne false)
      have hxU : x ∈ U := Finset.mem_union.mpr (Or.inl hx)
      exact Finset.notMem_empty x (hUempty ▸ hxU)
    · exact (Finset.mem_filter.mp ha).2 (Finset.mem_univ p)
  | inr a =>
    obtain ⟨j, b⟩ := a
    by_cases hji : j = i
    · subst j
      cases b
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hne true)
        have hxU : x ∈ U := Finset.mem_union.mpr (Or.inr hx)
        have h : W (i, false) = U := he
        exact (Finset.disjoint_left.mp (hdisj i)) (h.symm ▸ hxU) hx
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hne false)
        have hxU : x ∈ U := Finset.mem_union.mpr (Or.inl hx)
        have h : W (i, true) = U := he
        exact (Finset.disjoint_left.mp (hdisj i)) hx (h.symm ▸ hxU)
    · exact hunion i j (Ne.symm hji) b he.symm


abbrev WordCode (n k : Nat) :=
  {word : Fin n × Bool → Finset (Fin k) //
    Function.Injective word ∧
      (∀ v, (word v).Nonempty) ∧
      (∀ v, word v ≠ Finset.univ) ∧
      (∀ v, Even (word v).card) ∧
      (∀ i, Disjoint (word (i, false)) (word (i, true))) ∧
      (∀ i v, word (i, false) ∪ word (i, true) ≠ word v)}

def WordCode.word {n k : Nat} (w : WordCode n k) : Fin n × Bool → Finset (Fin k) :=
  w.val

theorem WordCode.inj {n k : Nat} (w : WordCode n k) : Function.Injective w.word :=
  w.property.1

theorem WordCode.nonempty {n k : Nat} (w : WordCode n k) (v : Fin n × Bool) :
    (w.word v).Nonempty :=
  w.property.2.1 v

theorem WordCode.proper {n k : Nat} (w : WordCode n k) (v : Fin n × Bool) :
    w.word v ≠ Finset.univ :=
  w.property.2.2.1 v

theorem WordCode.even_card {n k : Nat} (w : WordCode n k) (v : Fin n × Bool) :
    Even (w.word v).card :=
  w.property.2.2.2.1 v

theorem WordCode.disjoint {n k : Nat} (w : WordCode n k) (i : Fin n) :
    Disjoint (w.word (i, false)) (w.word (i, true)) :=
  w.property.2.2.2.2.1 i

theorem WordCode.union_clean {n k : Nat} (w : WordCode n k) (i : Fin n) (v : Fin n × Bool) :
    w.word (i, false) ∪ w.word (i, true) ≠ w.word v :=
  w.property.2.2.2.2.2 i v

theorem WordCode.union_nonempty {n k : Nat} (w : WordCode n k) (i : Fin n) :
    (w.word (i, false) ∪ w.word (i, true)).Nonempty := by
  obtain ⟨a, ha⟩ := w.nonempty (i, false)
  exact ⟨a, Finset.mem_union_left _ ha⟩

theorem WordCode.union_even {n k : Nat} (w : WordCode n k) (i : Fin n) :
    Even (w.word (i, false) ∪ w.word (i, true)).card := by
  rw [Finset.card_union_of_disjoint (w.disjoint i)]
  exact (w.even_card (i, false)).add (w.even_card (i, true))

-- Representatives omit p, and q is the parity bit of a subset avoiding both positions.
private def wordAdjust {k : Nat} (q : Fin k) (s : Finset (Fin k)) : Finset (Fin k) :=
  if Even s.card then s else insert q s

private theorem wordAdjust_erase {k : Nat} {q : Fin k} {s : Finset (Fin k)}
    (hq : q ∉ s) : (wordAdjust q s).erase q = s := by
  by_cases hs : Even s.card
  · rw [wordAdjust, if_pos hs, Finset.erase_eq_of_notMem hq]
  · rw [wordAdjust, if_neg hs, Finset.erase_insert hq]

private def wordReps {k : Nat} (p q : Fin k) : Finset (Finset (Fin k)) :=
  ((((Finset.univ.erase p).erase q).powerset.image (wordAdjust q)).erase ∅)

private theorem mem_wordReps {k : Nat} {p q : Fin k} (hpq : p ≠ q)
    {s : Finset (Fin k)} : s ∈ wordReps p q ↔ p ∉ s ∧ s.Nonempty ∧ Even s.card := by
  unfold wordReps
  constructor
  · intro hs
    obtain ⟨hne, himage⟩ := Finset.mem_erase.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp himage
    have hsub := Finset.mem_powerset.mp ht
    have hp : p ∉ t := fun h =>
      (Finset.notMem_erase p Finset.univ) (Finset.mem_of_mem_erase (hsub h))
    have hq : q ∉ t := fun h => (Finset.notMem_erase q _) (hsub h)
    refine ⟨?_, Finset.nonempty_iff_ne_empty.mpr hne, ?_⟩
    · by_cases he : Even t.card <;> simp [wordAdjust, he, hp, hpq]
    · by_cases he : Even t.card
      · simpa [wordAdjust, he] using he
      · rw [wordAdjust, if_neg he, Finset.card_insert_of_notMem hq, Nat.even_iff]
        have hm := Nat.not_even_iff.mp he
        omega
  · rintro ⟨hp, hne, he⟩
    refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hne, ?_⟩
    refine Finset.mem_image.mpr ⟨s.erase q, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨hxq, hxs⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      rintro rfl
      exact hp hxs
    · by_cases hq : q ∈ s
      · have hn : ¬ Even (s.erase q).card := by
          rw [Nat.not_even_iff, Finset.card_erase_of_mem hq]
          have hpos := Finset.card_pos.mpr hne
          have hm := Nat.even_iff.mp he
          omega
        rw [wordAdjust, if_neg hn, Finset.insert_erase hq]
      · rw [Finset.erase_eq_of_notMem hq, wordAdjust, if_pos he]

private theorem card_wordReps {k : Nat} {p q : Fin k} (hpq : p ≠ q) :
    (wordReps p q).card = 2 ^ (k - 2) - 1 := by
  let T : Finset (Fin k) := (Finset.univ.erase p).erase q
  have hq : q ∈ (Finset.univ : Finset (Fin k)).erase p := by simp [hpq.symm]
  have hcard : T.card = k - 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hinj : Set.InjOn (wordAdjust q) (↑(T.powerset) : Set (Finset (Fin k))) := by
    intro s hs t ht hst
    have hs' : s ⊆ T := Finset.mem_powerset.mp hs
    have ht' : t ⊆ T := Finset.mem_powerset.mp ht
    have hs0 : q ∉ s := fun h => (Finset.notMem_erase q _) (hs' h)
    have ht0 : q ∉ t := fun h => (Finset.notMem_erase q _) (ht' h)
    calc
      s = (wordAdjust q s).erase q := (wordAdjust_erase hs0).symm
      _ = (wordAdjust q t).erase q := by rw [hst]
      _ = t := wordAdjust_erase ht0
  have hzero : ∅ ∈ T.powerset.image (wordAdjust q) :=
    Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset T, by simp [wordAdjust]⟩
  change ((T.powerset.image (wordAdjust q)).erase ∅).card = _
  rw [Finset.card_erase_of_mem hzero, Finset.card_image_of_injOn hinj,
    Finset.card_powerset, hcard]

private theorem word_ne_univ {k : Nat} {p : Fin k} {s : Finset (Fin k)}
    (hp : p ∉ s) : s ≠ Finset.univ := by
  rintro rfl
  exact hp (Finset.mem_univ p)

private theorem word_even_compl (m : Nat) {s : Finset (Fin (2*m+6))}
    (hs : Even s.card) : Even sᶜ.card := by
  have hcard := Finset.card_add_card_compl s
  rw [Fintype.card_fin] at hcard
  have hm := Nat.even_iff.mp hs
  rw [Nat.even_iff]
  omega

private theorem word_compl_good (m : Nat) {p : Fin (2*m+6)} {s : Finset (Fin (2*m+6))}
    (hs : p ∉ s ∧ s.Nonempty ∧ Even s.card) :
    p ∈ sᶜ ∧ sᶜ ≠ Finset.univ ∧ Even sᶜ.card :=
  ⟨Finset.mem_compl.mpr hs.1, (Finset.compl_ne_univ_iff_nonempty s).mpr hs.2.1,
    word_even_compl m hs.2.2⟩

private noncomputable def wordTake {k n : Nat} (S : Finset (Finset (Fin k)))
    (h : n ≤ S.card) : Fin n ↪ S :=
  (Fin.castLEEmb h).trans (S.equivFinOfCardEq rfl).symm.toEmbedding

-- The distinguished position separates all left words from all right words and unions.
private def wordFromReps {k n : Nat} (p : Fin k) (S : Finset (Finset (Fin k)))
    (e : Fin n ↪ S) (right : Finset (Fin k) → Finset (Fin k))
    (hL : ∀ s ∈ S, p ∉ s ∧ s.Nonempty ∧ Even s.card)
    (hR : ∀ s ∈ S, p ∈ right s ∧ right s ≠ Finset.univ ∧ Even (right s).card)
    (hinj : Set.InjOn right (↑S : Set (Finset (Fin k))))
    (hdisj : ∀ s ∈ S, Disjoint s (right s))
    (hclean : ∀ s ∈ S, ∀ t ∈ S, s ∪ right s ≠ right t) : WordCode n k := by
  let word : Fin n × Bool → Finset (Fin k) := fun v =>
    if v.2 then right (e v.1).val else (e v.1).val
  have hl (i : Fin n) := hL (e i).val (e i).property
  have hr (i : Fin n) := hR (e i).val (e i).property
  refine ⟨word, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · change (e i).val = (e j).val at h
      exact congrArg (fun a => (a, false)) (e.injective (Subtype.ext h))
    · change (e i).val = right (e j).val at h
      have hi := (hl i).1
      rw [h] at hi
      exact (hi (hr j).1).elim
    · change right (e i).val = (e j).val at h
      have hj := (hl j).1
      rw [← h] at hj
      exact (hj (hr i).1).elim
    · change right (e i).val = right (e j).val at h
      exact congrArg (fun a => (a, true))
        (e.injective (Subtype.ext (hinj (e i).property (e j).property h)))
  · rintro ⟨i,b⟩
    cases b
    · exact (hl i).2.1
    · exact ⟨p, (hr i).1⟩
  · rintro ⟨i,b⟩
    cases b
    · exact word_ne_univ (hl i).1
    · exact (hr i).2.1
  · rintro ⟨i,b⟩
    cases b
    · exact (hl i).2.2
    · exact (hr i).2.2
  · intro i
    exact hdisj _ (e i).property
  · rintro i ⟨j,b⟩
    cases b
    · intro he
      have hp : p ∈ (e i).val ∪ right (e i).val := Finset.mem_union_right _ (hr i).1
      change (e i).val ∪ right (e i).val = (e j).val at he
      rw [he] at hp
      exact (hl j).1 hp
    · exact hclean _ (e i).property _ (e j).property

theorem evenWords (m n : Nat) (h : n ≤ 2 ^ (2*m+6-2) - 1) :
    Nonempty (WordCode n (2*m+6)) := by
  let p : Fin (2*m+6) := ⟨0, by omega⟩
  let q : Fin (2*m+6) := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  let S := wordReps p q
  have hS : n ≤ S.card := h.trans_eq (card_wordReps hpq).symm
  have hL : ∀ s ∈ S, p ∉ s ∧ s.Nonempty ∧ Even s.card :=
    fun _ hs => (mem_wordReps hpq).mp hs
  refine ⟨wordFromReps p S (wordTake S hS) (fun s => sᶜ) hL
    (fun _ hs => word_compl_good m (hL _ hs)) compl_injective.injOn
    (fun _ _ => disjoint_compl_right) ?_⟩
  intro s _ t ht
  rw [Finset.union_compl]
  exact ((word_compl_good m (hL t ht)).2.1).symm

theorem evenWordsWithPure (m n : Nat) (hn : 0 < n)
    (h : n+2 ≤ 2 ^ (2*m+6-2) - 1) :
    ∃ code : WordCode n (2*m+6), ∃ (i : Fin n) (r : Fin (2*m+6)),
      r ∉ code.word (i, false) ∧ r ∉ code.word (i, true) := by
  let p : Fin (2*m+6) := ⟨0, by omega⟩
  let q : Fin (2*m+6) := ⟨1, by omega⟩
  let t : Fin (2*m+6) := ⟨2, by omega⟩
  let u : Fin (2*m+6) := ⟨3, by omega⟩
  let r : Fin (2*m+6) := ⟨4, by omega⟩
  let A : Finset (Fin (2*m+6)) := {p, q}
  let B : Finset (Fin (2*m+6)) := {t, u}
  let C := (A ∪ B)ᶜ
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have htu : t ≠ u := by simp [t, u, Fin.ext_iff]
  have hpA : p ∈ A := Finset.mem_insert_self _ _
  have hpB : p ∉ B := by simp [B, p, t, u, Fin.ext_iff]
  have hqB : q ∉ B := by simp [B, q, t, u, Fin.ext_iff]
  have htA : t ∉ A := by simp [A, t, p, q, Fin.ext_iff]
  have htB : t ∈ B := Finset.mem_insert_self _ _
  have hrA : r ∉ A := by simp [A, r, p, q, Fin.ext_iff]
  have hrB : r ∉ B := by simp [B, r, t, u, Fin.ext_iff]
  have hcardA : A.card = 2 := by
    change (insert p ({q} : Finset (Fin (2*m+6)))).card = 2
    have hp : p ∉ ({q} : Finset (Fin (2*m+6))) := by simpa using hpq
    rw [Finset.card_insert_of_notMem hp, Finset.card_singleton]
  have hcardB : B.card = 2 := by
    change (insert t ({u} : Finset (Fin (2*m+6)))).card = 2
    have ht : t ∉ ({u} : Finset (Fin (2*m+6))) := by simpa using htu
    rw [Finset.card_insert_of_notMem ht, Finset.card_singleton]
  have heA : Even A.card := Nat.even_iff.mpr (by simpa [hcardA])
  have heB : Even B.card := Nat.even_iff.mpr (by simpa [hcardB])
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpB
    · rw [Finset.mem_singleton.mp hx]
      exact hqB
  have hpAB : p ∈ A ∪ B := Finset.mem_union_left _ hpA
  have htAB : t ∈ A ∪ B := Finset.mem_union_right _ htB
  have hrC : r ∈ C := Finset.mem_compl.mpr (by simp [hrA, hrB])
  have hpC : p ∉ C := fun hc => (Finset.mem_compl.mp hc) hpAB
  have htC : t ∉ C := fun hc => (Finset.mem_compl.mp hc) htAB
  have heC : Even C.card := by
    apply word_even_compl m
    rw [Finset.card_union_of_disjoint hAB]
    exact heA.add heB
  let R := wordReps p q
  have hAc : Aᶜ ∈ R := (mem_wordReps hpq).mpr
    ⟨fun hc => (Finset.mem_compl.mp hc) hpA, ⟨r, Finset.mem_compl.mpr hrA⟩,
      word_even_compl m heA⟩
  have hB : B ∈ R := (mem_wordReps hpq).mpr ⟨hpB, ⟨t, htB⟩, heB⟩
  have hC : C ∈ R := (mem_wordReps hpq).mpr ⟨hpC, ⟨r, hrC⟩, heC⟩
  have hBAc : B ≠ Aᶜ := by
    intro he
    exact hrB (he.symm ▸ Finset.mem_compl.mpr hrA)
  have hCAc : C ≠ Aᶜ := by
    intro he
    exact htC (he.symm ▸ Finset.mem_compl.mpr htA)
  have hBC : B ≠ C := by
    intro he
    exact htC (he ▸ htB)
  -- Drop the A and C pairs; retain B's position but give it A as partner.
  let S := (R.erase Aᶜ).erase C
  have hBS : B ∈ S := Finset.mem_erase.mpr ⟨hBC, Finset.mem_erase.mpr ⟨hBAc, hB⟩⟩
  have hSCard : S.card = (2 ^ (2*m+6-2) - 1) - 2 := by
    change ((R.erase Aᶜ).erase C).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hCAc, hC⟩),
      Finset.card_erase_of_mem hAc, show R.card = _ from card_wordReps hpq]
    omega
  have hS : n ≤ S.card := by rw [hSCard]; omega
  let i : Fin n := ⟨0, hn⟩
  let e₀ := wordTake S hS
  let mark : S := ⟨B, hBS⟩
  let e := e₀.trans (Equiv.swap (e₀ i) mark).toEmbedding
  have hmark : (e i).val = B :=
    congrArg Subtype.val (Equiv.swap_apply_left (e₀ i) mark)
  let right : Finset (Fin (2*m+6)) → Finset (Fin (2*m+6)) :=
    fun s => if s = B then A else sᶜ
  have hnos : ∀ s ∈ S, s ≠ C ∧ s ≠ Aᶜ ∧ s ∈ R := by
    intro s hs
    obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp hs
    obtain ⟨h₃, h₄⟩ := Finset.mem_erase.mp h₂
    exact ⟨h₁, h₃, h₄⟩
  have hL : ∀ s ∈ S, p ∉ s ∧ s.Nonempty ∧ Even s.card :=
    fun s hs => (mem_wordReps hpq).mp (hnos s hs).2.2
  have hR : ∀ s ∈ S, p ∈ right s ∧ right s ≠ Finset.univ ∧ Even (right s).card := by
    intro s hs
    by_cases hsb : s = B
    · simpa [right, hsb] using And.intro hpA (And.intro (word_ne_univ hrA) heA)
    · simpa [right, hsb] using word_compl_good m (hL s hs)
  have hRi : Set.InjOn right (↑S : Set (Finset (Fin (2*m+6)))) := by
    intro s hs v hv he
    have aux {x : Finset (Fin (2*m+6))} (hx : x ∈ S) : A ≠ xᶜ := by
      intro heq
      exact (hnos x hx).2.1 (by simpa using (congrArg (fun y => yᶜ) heq).symm)
    by_cases hsb : s = B <;> by_cases hvb : v = B
    · exact hsb.trans hvb.symm
    · exact (aux hv (by simpa [right, hsb, hvb] using he)).elim
    · exact (aux hs (by simpa [right, hsb, hvb] using he.symm)).elim
    · exact compl_injective (by simpa [right, hsb, hvb] using he)
  have hDis : ∀ s ∈ S, Disjoint s (right s) := by
    intro s _
    by_cases hsb : s = B
    · simpa [right, hsb] using hAB.symm
    · simpa [right, hsb] using (disjoint_compl_right : Disjoint s sᶜ)
  have hClean : ∀ s ∈ S, ∀ v ∈ S, s ∪ right s ≠ right v := by
    intro s _ v hv
    by_cases hsb : s = B
    · rw [hsb, show right B = A by simp [right], Finset.union_comm B A]
      by_cases hvb : v = B
      · rw [hvb, show right B = A by simp [right]]
        intro he
        exact htA (he ▸ htAB)
      · rw [show right v = vᶜ by simp [right, hvb]]
        intro he
        exact (hnos v hv).1 (by
          simpa [C] using (congrArg (fun y => yᶜ) he).symm)
    · rw [show right s = sᶜ by simp [right, hsb], Finset.union_compl]
      exact (hR v hv).2.1.symm
  let code := wordFromReps p S e right hL hR hRi hDis hClean
  refine ⟨code, i, r, ?_, ?_⟩
  · change r ∉ (e i).val
    simpa [hmark] using hrB
  · change r ∉ right (e i).val
    simpa [right, hmark] using hrA


section MixedRows

open scoped BigOperators Classical

private abbrev mixedDim (n : Nat) := Nat.log2 (n + 1) + 2
private abbrev MixedInput (n : Nat) := Fin (mixedDim n) → ZMod 2
private abbrev MixedX (n : Nat) := Finset (Fin n × Bool)

private theorem mixedInput_card (n : Nat) :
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

private noncomputable def mixedRow (n : Nat) (a : MixedInput n) : MixedX n :=
  Finset.univ.filter fun v => mixedEval (mixedMask n v.1) a = mixedTag v.2

private theorem mixedRow_mem (n : Nat) (a : MixedInput n) (v : Fin n × Bool) :
    v ∈ mixedRow n a ↔ mixedEval (mixedMask n v.1) a = mixedTag v.2 := by
  simp [mixedRow]

private theorem mixedRow_decide_eq (n : Nat) (a : MixedInput n) (v : Fin n × Bool) (b : Bool) :
    decide (v ∈ mixedRow n a) = b ↔
      mixedEval (mixedMask n v.1) a = mixedTag (if b then v.2 else !v.2) := by
  rcases v with ⟨i, v⟩
  obtain ⟨r, hr⟩ := mixedTag_surjective (mixedEval (mixedMask n i) a)
  have hm : (i, v) ∈ mixedRow n a ↔ r = v := by
    rw [mixedRow_mem, ← hr]
    exact mixedTag_injective.eq_iff
  change decide ((i, v) ∈ mixedRow n a) = b ↔
    mixedEval (mixedMask n i) a = mixedTag (if b then v else !v)
  rw [Bool.decide_congr hm, ← hr, mixedTag_injective.eq_iff]
  cases r <;> cases v <;> cases b <;> decide

private noncomputable def mixedWeight (n : Nat) (x : MixedX n) : Nat :=
  mixedFib (mixedRow n) x

private theorem mixedWeight_sum_on (n : Nat) (s : Finset (MixedX n)) :
    (∑ x ∈ s, mixedWeight n x) = (Finset.univ.filter fun a => mixedRow n a ∈ s).card := by
  classical
  simpa only [mixedWeight, mixedFib] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (MixedInput n)) s (mixedRow n)

private theorem mixedWeight_sum (n : Nat) :
    (∑ x, mixedWeight n x) = 4 * 2 ^ Nat.log2 (n + 1) := by
  rw [mixedWeight_sum_on]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, mixedInput_card]

private theorem mixedWeight_pos_iff (n : Nat) (x : MixedX n) :
    0 < mixedWeight n x ↔ ∃ a, mixedRow n a = x := by
  change 0 < (Finset.univ.filter fun a => mixedRow n a = x).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

private theorem mixedWeight_support (n : Nat) :
    (Finset.univ.filter fun x => 0 < mixedWeight n x) = Finset.univ.image (mixedRow n) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mixedWeight_pos_iff]

private theorem mixedWeight_support_card (n : Nat) :
    (Finset.univ.filter fun x => 0 < mixedWeight n x).card ≤ 4 * 2 ^ Nat.log2 (n + 1) := by
  rw [mixedWeight_support]
  calc
    _ ≤ (Finset.univ : Finset (MixedInput n)).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_univ, mixedInput_card]

private theorem mixedWeight_mixed (n : Nat) {x : MixedX n} (hx : 0 < mixedWeight n x) (i : Fin n) :
    decide ((i, false) ∈ x) ≠ decide ((i, true) ∈ x) := by
  obtain ⟨a, rfl⟩ := (mixedWeight_pos_iff n x).mp hx
  obtain ⟨r, hr⟩ := mixedTag_surjective (mixedEval (mixedMask n i) a)
  have hdec (b : Bool) : decide ((i, b) ∈ mixedRow n a) = decide (r = b) :=
    Bool.decide_congr (by rw [mixedRow_mem, ← hr]; exact mixedTag_injective.eq_iff)
  rw [hdec false, hdec true]
  cases r <;> decide

private theorem mixedWeight_bit_count (n : Nat) (v : Fin n × Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x : MixedX n => decide (v ∈ x) = b), mixedWeight n x) =
      (4 * 2 ^ Nat.log2 (n + 1)) / 2 := by
  rw [mixedWeight_sum_on]
  let t := mixedTag (if b then v.2 else !v.2)
  have hfilter : (Finset.univ.filter fun a : MixedInput n =>
      mixedRow n a ∈ Finset.univ.filter (fun x : MixedX n => decide (v ∈ x) = b)) =
      (Finset.univ.filter fun a : MixedInput n => mixedEval (mixedMask n v.1) a = t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mixedRow_decide_eq, t]
  rw [hfilter]
  change mixedFib (mixedEval (mixedMask n v.1)) t = _
  simpa only [mixedInput_card, ZMod.card] using
    mixedFib_hom (mixedEval (mixedMask n v.1)) (mixedEval_surjective (mixedMask_nonempty n v.1)) t

private theorem mixedWeight_joint_count (n : Nat) (v w : Fin n × Bool) (h : v.1 ≠ w.1)
    (b c : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x : MixedX n => decide (v ∈ x) = b ∧ decide (w ∈ x) = c),
      mixedWeight n x) = (4 * 2 ^ Nat.log2 (n + 1)) / 4 := by
  rw [mixedWeight_sum_on]
  let f := (mixedEval (mixedMask n v.1)).prod (mixedEval (mixedMask n w.1))
  let t := (mixedTag (if b then v.2 else !v.2), mixedTag (if c then w.2 else !w.2))
  have hfilter : (Finset.univ.filter fun a : MixedInput n =>
      mixedRow n a ∈ Finset.univ.filter
        (fun x : MixedX n => decide (v ∈ x) = b ∧ decide (w ∈ x) = c)) =
      (Finset.univ.filter fun a : MixedInput n => f a = t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mixedRow_decide_eq,
      f, t, AddMonoidHom.prod_apply, Prod.mk.injEq]
  rw [hfilter]
  change mixedFib f t = _
  have hf : Function.Surjective f := mixedEval_pair_surjective
    (mixedMask_nonempty n v.1) (mixedMask_nonempty n w.1)
    (fun he => h (mixedMask_injective n he))
  simpa only [mixedInput_card, Fintype.card_prod, ZMod.card, show 2 * 2 = 4 from rfl] using
    mixedFib_hom f hf t

private theorem mixedWeight_dist (n : Nat) (v w : Fin n × Bool) (h : v.1 ≠ w.1) :
    (∑ x ∈ Finset.univ.filter (fun x : MixedX n => decide (v ∈ x) ≠ decide (w ∈ x)),
      mixedWeight n x) = (4 * 2 ^ Nat.log2 (n + 1)) / 2 := by
  let A : Finset (MixedX n) := Finset.univ.filter fun x => decide (v ∈ x) = true ∧ decide (w ∈ x) = false
  let B : Finset (MixedX n) := Finset.univ.filter fun x => decide (v ∈ x) = false ∧ decide (w ∈ x) = true
  have hsplit : (Finset.univ.filter fun x : MixedX n => decide (v ∈ x) ≠ decide (w ∈ x)) = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases decide (v ∈ x) <;> cases decide (w ∈ x) <;> decide
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Bool.noConfusion (hx.1.symm.trans hy.1)
  rw [hsplit, Finset.sum_union hdis]
  dsimp only [A, B]
  rw [mixedWeight_joint_count n v w h true false, mixedWeight_joint_count n v w h false true]
  omega

end MixedRows


abbrev baseQ (n : ℕ) : ℕ := 4*2^(Nat.log2 (n+1))
abbrev baseD (n : ℕ) : ℕ := baseQ n/2+2

noncomputable def baseW (n : ℕ) (x : X n) : ℕ :=
  (if x ∈ pureRows then baseD n else 0) + mixedWeight n x

lemma baseW_total (n : ℕ) : (∑ x, baseW n x) = (n+1)*baseD n + baseQ n := by
  classical
  have E : (∑ x : X n, if x ∈ pureRows then baseD n else 0) = (n+1)*baseD n := by
    rw [← Finset.sum_filter]
    have he : (Finset.univ : Finset (X n)).filter (fun x => x ∈ pureRows) = pureRows := by ext; simp
    rw [he]
    simp [pureRows_card]
  simp only [baseW,Finset.sum_add_distrib,E,mixedWeight_sum]

lemma baseW_support (n : ℕ) : ((Finset.univ : Finset (X n)).filter (fun x => 0 < baseW n x)).card ≤ n+1+baseQ n := by
  classical
  let s := (Finset.univ : Finset (X n)).filter (fun x => 0 < mixedWeight n x)
  have H : Finset.univ.filter (fun x => 0 < baseW n x) ⊆ pureRows ∪ s := by
    intro x hx
    have H := (Finset.mem_filter.1 hx).2
    by_cases h : x ∈ pureRows
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,by simpa [baseW,h] using H⟩)
  have h := (Finset.card_le_card H).trans (Finset.card_union_le pureRows s)
  rw [pureRows_card] at h
  have hs : s.card ≤ baseQ n := mixedWeight_support_card n
  omega

lemma baseW_pure (n : ℕ) (e : X n → ℕ) (x : X n) (hx : x ∈ pureRows) :
    baseD n ≤ baseW n x + e x := by simp only [baseW,if_pos hx]; omega

lemma mixed_eq_true {n} (i : Fin n) (x : X n) (hx : 0 < mixedWeight n x) : mixed i x = true := by
  have h : bit (i,false) x ≠ bit (i,true) x := mixedWeight_mixed n hx i
  simpa [mixed,same] using h

lemma arrow_eq_bit {n} (v : V n) (x : X n) (hx : 0 < mixedWeight n x) : arrow v x = bit v x := by
  obtain ⟨i,b⟩ := v
  have h : bit (i,false) x ≠ bit (i,true) x := mixedWeight_mixed n hx i
  cases b <;> cases hf : bit (i,false) x <;> cases ht : bit (i,true) x <;> simp_all [arrow,neg]

lemma base_dist_transfer {n} (f g F G : X n → Bool)
    (hp : ∀ x ∈ pureRows, f x = g x)
    (hm : ∀ x, 0 < mixedWeight n x → (f x ≠ g x ↔ F x ≠ G x)) :
    Dist (baseW n) f g = Dist (mixedWeight n) F G := by
  classical
  unfold Dist
  apply Finset.sum_congr rfl
  intro x _
  have Z : (if x ∈ pureRows then baseD n else 0) = 0 ∨ f x = g x := by
    by_cases h : x ∈ pureRows
    · exact Or.inr (hp x h)
    · exact Or.inl (by simp [h])
  by_cases h : f x ≠ g x
  · have h0 := Z.resolve_right h
    by_cases hw : mixedWeight n x = 0
    · simp [baseW,h,h0,hw]
    · have he := (hm x (Nat.pos_of_ne_zero hw)).1 h
      simp only [baseW,if_pos h,if_pos he,h0,Nat.zero_add]
  · by_cases hw : mixedWeight n x = 0
    · simp [h,hw]
    · have he := fun k => h ((hm x (Nat.pos_of_ne_zero hw)).2 k)
      simp only [if_neg h,if_neg he]

lemma base_arrow_zero {n} (v : V n) : Dist (baseW n) (arrow v) (fun _ => false) = baseQ n/2 := by
  rw [base_dist_transfer _ _ (bit v) (fun _ => false) (fun x hx => arrow_on_pureRows x hx v)
    (fun x hx => by rw [arrow_eq_bit v x hx])]
  simpa [Dist,← Finset.sum_filter,bit] using mixedWeight_bit_count n v true

lemma base_arrow_mixed {n} (v : V n) (i : Fin n) : Dist (baseW n) (arrow v) (mixed i) = baseQ n/2 := by
  rw [base_dist_transfer _ _ (bit v) (fun _ => true)
    (fun x hx => by simp [arrow_on_pureRows x hx v,mixed,same_on_pureRows x hx i])
    (fun x hx => by rw [arrow_eq_bit v x hx,mixed_eq_true i x hx])]
  unfold Dist
  rw [← Finset.sum_filter]
  simpa [bit] using mixedWeight_bit_count n v false

lemma base_arrow_cross {n} (v u : V n) (h : v.1 ≠ u.1) :
    Dist (baseW n) (arrow v) (arrow u) = baseQ n/2 := by
  rw [base_dist_transfer _ _ (bit v) (bit u) (fun x hx => by rw [arrow_on_pureRows x hx v,arrow_on_pureRows x hx u])
    (fun x hx => by rw [arrow_eq_bit v x hx,arrow_eq_bit u x hx])]
  unfold Dist
  rw [← Finset.sum_filter]
  exact mixedWeight_dist n v u h

lemma base_arrow_pair {n} (v u : V n) (h : v.1 = u.1) (ne : v ≠ u) :
    Dist (baseW n) (arrow v) (arrow u) = baseQ n := by
  rw [base_dist_transfer _ _ (fun _ => false) (fun _ => true)
    (fun x hx => by rw [arrow_on_pureRows x hx v,arrow_on_pureRows x hx u])]
  · simpa [Dist] using mixedWeight_sum n
  · intro x hx
    rw [arrow_eq_bit v x hx,arrow_eq_bit u x hx]
    rcases v with ⟨i,b⟩
    rcases u with ⟨j,c⟩
    change i = j at h
    subst j
    have hm : bit (i,false) x ≠ bit (i,true) x := mixedWeight_mixed n hx i
    cases b <;> cases c
    · exact (ne rfl).elim
    · exact ⟨fun _ => by decide,fun _ => hm⟩
    · exact ⟨fun _ => by decide,fun _ => Ne.symm hm⟩
    · exact (ne rfl).elim

lemma baseD_le (n : ℕ) : baseD n ≤ baseQ n := by
  have h : 0 < 2^(Nat.log2 (n+1)) := by positivity
  dsimp [baseD,baseQ]
  omega

def RepairWords {n k : ℕ} (rows : Fin k → X n) : Prop :=
  (∀ v, 2 ≤ (Finset.univ.filter (fun r => arrow v (rows r) ≠ false)).card) ∧
  (∀ v u, v.1 ≠ u.1 → 2 ≤ (Finset.univ.filter (fun r => arrow v (rows r) ≠ arrow u (rows r))).card) ∧
  (∀ v i, 2 ≤ (Finset.univ.filter (fun r => arrow v (rows r) ≠ mixed i (rows r))).card)

lemma valid_base_dist {n} [DecidableEq (X n → Bool)] (e : X n → ℕ) :
    Valid (baseD n) (fun x => baseW n x + e x) ↔
    (∀ v, 2 ≤ Dist e (arrow v) (fun _ => false)) ∧
    (∀ v u, v.1 ≠ u.1 → 2 ≤ Dist e (arrow v) (arrow u)) ∧
    (∀ v i, 2 ≤ Dist e (arrow v) (mixed i)) := by
  rw [valid_dist _ _ (baseW_pure n e)]
  change
    ((∀ v, baseQ n/2+2 ≤ Dist (fun x => baseW n x + e x) (arrow v) (fun _ => false)) ∧
    (∀ v u, v ≠ u → baseQ n/2+2 ≤ Dist (fun x => baseW n x + e x) (arrow v) (arrow u)) ∧
    (∀ v i, baseQ n/2+2 ≤ Dist (fun x => baseW n x + e x) (arrow v) (mixed i))) ↔ _
  constructor
  · intro h
    refine ⟨fun v => ?_,fun v u hne => ?_,fun v i => ?_⟩
    · have H := h.1 v
      rw [dist_add,base_arrow_zero] at H
      omega
    · have H := h.2.1 v u (fun h => hne (congrArg Prod.fst h))
      rw [dist_add,base_arrow_cross _ _ hne] at H
      omega
    · have H := h.2.2 v i
      rw [dist_add,base_arrow_mixed] at H
      omega
  · intro h
    refine ⟨fun v => ?_,fun v u hne => ?_,fun v i => ?_⟩
    · rw [dist_add,base_arrow_zero]
      have := h.1 v
      omega
    · rw [dist_add]
      by_cases he : v.1 = u.1
      · rw [base_arrow_pair _ _ he hne]
        exact (baseD_le n).trans (Nat.le_add_right _ _)
      · rw [base_arrow_cross _ _ he]
        have := h.2.1 v u he
        omega
    · rw [dist_add,base_arrow_mixed]
      have := h.2.2 v i
      omega

lemma valid_empirical {n k} [DecidableEq (X n → Bool)] (rows : Fin k → X n) :
    Valid (baseD n) (fun x => baseW n x + empirical rows x) ↔ RepairWords rows := by
  rw [valid_base_dist]
  simp only [empirical_dist,RepairWords]


open Finset

lemma arrow_mixed_or {n} (i : Fin n) (x : X n) :
    mixed i x = (arrow (i,false) x || arrow (i,true) x) := by
  simp only [mixed,same,arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> rfl

lemma arrows_disjoint {n} (i : Fin n) (x : X n) :
    ¬ (arrow (i,false) x = true ∧ arrow (i,true) x = true) := by
  simp only [arrow,neg,Prod.fst,Prod.snd,Bool.not_true,Bool.not_false]
  cases bit (i,false) x <;> cases bit (i,true) x <;> decide

def boolWord {k : ℕ} (f : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter (fun r => f r = true)

lemma mem_boolWord {k} {f : Fin k → Bool} {r : Fin k} : r ∈ boolWord f ↔ f r = true := by simp [boolWord]

lemma boolWord_const {k} (b : Bool) : boolWord (fun _ : Fin k => b) = if b then Finset.univ else ∅ := by
  cases b <;> ext <;> simp [boolWord]

lemma two_implies_puncture {k} (f g : Fin k → Bool) (r : Fin k)
    (h : 2 ≤ (Finset.univ.filter (fun a => f a ≠ g a)).card) :
    (boolWord f).erase r ≠ (boolWord g).erase r := by
  intro he
  have sub : Finset.univ.filter (fun a => f a ≠ g a) ⊆ {r} := by
    intro a ha
    by_contra hr
    have ne : a ≠ r := by simpa using hr
    have hh := Finset.ext_iff.1 he a
    have eq : f a = g a := Bool.eq_iff_iff.2 ⟨fun hf => by
      exact mem_boolWord.1 ((Finset.mem_erase.1 (hh.1 (Finset.mem_erase.2 ⟨ne,mem_boolWord.2 hf⟩))).2),
      fun hg => by
        exact mem_boolWord.1 ((Finset.mem_erase.1 (hh.2 (Finset.mem_erase.2 ⟨ne,mem_boolWord.2 hg⟩))).2)⟩
    exact (Finset.mem_filter.1 ha).2 eq
  have B := (Finset.card_le_card sub).trans_eq (Finset.card_singleton r)
  exact (by decide : ¬ 2 ≤ 1) (h.trans B)

lemma puncture_of_small {k} (f g : Fin k → Bool)
    (hk : 0 < k) (h : (Finset.univ.filter (fun a => f a ≠ g a)).card < 2) :
    ∃ r, (boolWord f).erase r = (boolWord g).erase r := by
  let S := Finset.univ.filter (fun a => f a ≠ g a)
  have h' : S.card = 0 ∨ S.card = 1 := by change S.card < 2 at h; omega
  have small : ∃ r : Fin k, S ⊆ {r} := by
    rcases h' with he | he
    · exact ⟨⟨0,hk⟩,Finset.card_eq_zero.1 he ▸ Finset.empty_subset _⟩
    · obtain ⟨r,hr⟩ := Finset.card_eq_one.1 he
      exact ⟨r,hr ▸ Finset.Subset.refl _⟩
  obtain ⟨r,hs⟩ := small
  refine ⟨r,?_⟩
  ext a
  by_cases hn : a = r
  · simp [hn]
  have hf : f a = g a := by
    by_contra nd
    exact hn (Finset.mem_singleton.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ _,nd⟩)))
  simp [hn,mem_boolWord,hf]

lemma even_words_dist {k} (hk : 0 < k) (f g : Fin k → Bool)
    (hf : Even (boolWord f).card) (hg : Even (boolWord g).card) (ne : boolWord f ≠ boolWord g) :
    2 ≤ (Finset.univ.filter (fun r => f r ≠ g r)).card := by
  by_contra h
  obtain ⟨r,hr⟩ := puncture_of_small f g hk (Nat.lt_of_not_ge h)
  exact ne (capacity_even_eq_of_erase hf hg hr)

def rowWords {n k} (rows : Fin k → X n) (v : V n) := boolWord (fun r => arrow v (rows r))

lemma rowWords_union {n k} (rows : Fin k → X n) (i : Fin n) :
    rowWords rows (i,false) ∪ rowWords rows (i,true) = boolWord (fun r => mixed i (rows r)) := by
  ext r
  simp [rowWords,mem_boolWord,arrow_mixed_or]

lemma rowWords_disj {n k} (rows : Fin k → X n) (i : Fin n) :
    Disjoint (rowWords rows (i,false)) (rowWords rows (i,true)) := by
  rw [Finset.disjoint_left]
  intro r hf ht
  exact arrows_disjoint i (rows r) ⟨mem_boolWord.1 hf,mem_boolWord.1 ht⟩

lemma repairWord_capacity {n m} (rows : Fin (2*m+6) → X n) (H : RepairWords rows) :
    n ≤ 2^(2*m+6-2)-1 ∧ ((∃ r i, same i (rows r) = true) → n+2 ≤ 2^(2*m+6-2)-1) := by
  let k := 2*m+6
  let eval : Bool ⊕ V n → Fin k → Bool := Sum.elim (fun b _ => b) (fun v r => arrow v (rows r))
  have code (t : Bool ⊕ V n) : capacityCode (rowWords rows) t = boolWord (eval t) := by
    rcases t with b | v
    · cases b <;> simp [capacityCode,eval,boolWord_const]
    · rfl
  have any (v : V n) : 2 ≤ (Finset.univ.filter (fun r => arrow v (rows r) = true)).card := by
    simpa using H.1 v
  have two (a b : Bool ⊕ V n) (neq : a ≠ b) : 2 ≤ (Finset.univ.filter (fun r => eval a r ≠ eval b r)).card := by
    rcases a with c | v <;> rcases b with d | u
    · cases c <;> cases d <;> simp_all [eval,k] <;> omega
    · cases c
      · have eq : Finset.univ.filter (fun r => eval (.inl false) r ≠ eval (.inr u) r) =
            Finset.univ.filter (fun r => arrow u (rows r) ≠ false) := by
          simp only [eval,Sum.elim_inl,Sum.elim_inr]
          apply Finset.filter_congr
          intro r _
          exact ⟨Ne.symm,Ne.symm⟩
        rw [eq]
        exact H.1 u
      · have sub : Finset.univ.filter (fun r => arrow (u.1,!u.2) (rows r) = true) ⊆
            Finset.univ.filter (fun r => eval (.inl true) r ≠ eval (.inr u) r) := by
          intro r hr
          have h := (Finset.mem_filter.1 hr).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,fun eq => ?_⟩
          change true = arrow u (rows r) at eq
          rcases u with ⟨i,b⟩
          cases b
          · exact arrows_disjoint i (rows r) ⟨eq.symm,h⟩
          · exact arrows_disjoint i (rows r) ⟨h,eq.symm⟩
        exact (any _).trans (Finset.card_le_card sub)
    · cases d
      · exact H.1 v
      · have sub : Finset.univ.filter (fun r => arrow (v.1,!v.2) (rows r) = true) ⊆
            Finset.univ.filter (fun r => eval (.inr v) r ≠ eval (.inl true) r) := by
          intro r hr
          have h := (Finset.mem_filter.1 hr).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,fun eq => ?_⟩
          change arrow v (rows r) = true at eq
          rcases v with ⟨i,b⟩
          cases b
          · exact arrows_disjoint i (rows r) ⟨eq,h⟩
          · exact arrows_disjoint i (rows r) ⟨h,eq⟩
        exact (any _).trans (Finset.card_le_card sub)
    · by_cases h : v.1 = u.1
      · have sub : Finset.univ.filter (fun r => arrow v (rows r) = true) ⊆
            Finset.univ.filter (fun r => eval (.inr v) r ≠ eval (.inr u) r) := by
          intro r hr
          have hv := (Finset.mem_filter.1 hr).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,fun eq => ?_⟩
          change arrow v (rows r) = arrow u (rows r) at eq
          rcases v with ⟨i,b⟩
          rcases u with ⟨j,c⟩
          change i = j at h
          subst j
          cases b <;> cases c
          · exact neq rfl
          · exact arrows_disjoint i (rows r) ⟨hv,eq ▸ hv⟩
          · exact arrows_disjoint i (rows r) ⟨eq ▸ hv,hv⟩
          · exact neq rfl
        exact (any v).trans (Finset.card_le_card sub)
      · exact H.2.1 v u h
  have cap := upperCapacity (rowWords rows) (fun p a b eq => by
    by_contra h
    apply two_implies_puncture (eval a) (eval b) p (two a b h)
    simpa only [code] using eq) (rowWords_disj rows) (fun i j h b => by
      rw [rowWords_union]
      exact fun eq => two_implies_puncture _ _ ⟨0,by omega⟩ (H.2.2 (j,b) i) (congrArg (fun x => x.erase ⟨0,by omega⟩) eq.symm))
  refine ⟨cap.1,?_⟩
  rintro ⟨r,i,hs⟩
  apply cap.2
  refine ⟨r,i,?_,?_⟩ <;> intro hr
  all_goals
    have he : mixed i (rows r) = true := mem_boolWord.1 (rowWords_union rows i ▸ Finset.mem_union.2 (by first | exact Or.inl hr | exact Or.inr hr))
    simp [mixed,hs] at he

def rowsOfWords {n k} (W : V n → Finset (Fin k)) (r : Fin k) : X n :=
  Finset.univ.filter (fun v => r ∈ W v)

lemma rowsOfWords_arrow {n k} (W : V n → Finset (Fin k))
    (disj : ∀ i, Disjoint (W (i,false)) (W (i,true))) (v : V n) :
    rowWords (rowsOfWords W) v = W v := by
  ext r
  have h (u : V n) : bit u (rowsOfWords W r) = decide (r ∈ W u) := by simp [bit,rowsOfWords]
  rw [rowWords,mem_boolWord]
  simp only [arrow,neg,h,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  refine ⟨fun H => H.1, fun H => ⟨H,fun A => ?_⟩⟩
  obtain ⟨i,b⟩ := v
  cases b
  · exact (Finset.disjoint_left.1 (disj i)) H A
  · exact (Finset.disjoint_left.1 (disj i)) A H

lemma code_repair {n k} (hk : 0 < k) (code : WordCode n k) : RepairWords (rowsOfWords code.word) := by
  let rows := rowsOfWords code.word
  have word := rowsOfWords_arrow code.word code.disjoint
  have union (i : Fin n) : boolWord (fun r => mixed i (rows r)) = code.word (i,false) ∪ code.word (i,true) := by
    rw [← rowWords_union,word,word]
  refine ⟨fun v => ?_,fun v u neq => ?_,fun v i => ?_⟩
  · apply even_words_dist hk
    · change Even (rowWords rows v).card
      rw [word]
      exact code.even_card v
    · simp [boolWord_const]
    · rw [show boolWord (fun r => arrow v (rows r)) = code.word v from word v,boolWord_const]
      exact (code.nonempty v).ne_empty
  · apply even_words_dist hk
    · change Even (rowWords rows v).card
      rw [word]
      exact code.even_card v
    · change Even (rowWords rows u).card
      rw [word]
      exact code.even_card u
    · change rowWords rows v ≠ rowWords rows u
      rw [word,word]
      exact fun he => neq (congrArg Prod.fst (code.inj he))
  · apply even_words_dist hk
    · change Even (rowWords rows v).card
      rw [word]
      exact code.even_card v
    · rw [union]
      exact code.union_even i
    · change rowWords rows v ≠ _
      rw [word,union]
      exact fun he => code.union_clean i v he.symm

lemma code_pure {n k} (code : WordCode n k) (i : Fin n) (r : Fin k)
    (h₀ : r ∉ code.word (i,false)) (h₁ : r ∉ code.word (i,true)) :
    same i (rowsOfWords code.word r) = true := by
  simp [same,bit,rowsOfWords,h₀,h₁]


lemma pad_repair {n k : ℕ} [DecidableEq (X n → Bool)] (e : X n → ℕ)
    (sz : (∑ x, e x) ≤ k) (hv : Valid (baseD n) (fun x => baseW n x + e x)) :
    ∃ rows : Fin k → X n, RepairWords rows ∧ ∀ x, 0 < e x → ∃ r, rows r = x := by
  classical
  let s := ∑ x, e x
  change s ≤ k at sz
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le sz
  let S := Σ x : X n, Fin (e x)
  have hs : Fintype.card S = s := by simp [S,s,Fintype.card_sigma]
  let equiv : S ≃ Fin s := (Fintype.equivFin _).trans (finCongr hs)
  let rows : Fin (s+d) → X n := Fin.addCases (fun r => (equiv.symm r).1) (fun _ => Finset.univ)
  have counts (f g : X n → Bool) : Dist e f g ≤ (Finset.univ.filter (fun r => f (rows r) ≠ g (rows r))).card := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_add]
    have eq : (∑ r : Fin s, if f (rows (Fin.castAdd d r)) ≠ g (rows (Fin.castAdd d r)) then (1 : ℕ) else 0) = Dist e f g := by
      simp only [rows,Fin.addCases_left]
      trans (∑ a : S, if f a.1 ≠ g a.1 then (1 : ℕ) else 0)
      · exact equiv.symm.sum_comp (fun a : S => if f a.1 ≠ g a.1 then (1 : ℕ) else 0)
      rw [Fintype.sum_sigma]
      unfold Dist
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x ≠ g x <;> simp [h]
    rw [eq]
    omega
  have h := (valid_base_dist e).1 hv
  refine ⟨rows,⟨fun v => (h.1 v).trans (counts _ _),fun v u ne => (h.2.1 v u ne).trans (counts _ _),
    fun v i => (h.2.2 v i).trans (counts _ _)⟩,?_⟩
  intro x hx
  exact ⟨Fin.castAdd d (equiv ⟨x,⟨0,hx⟩⟩),by simp [rows]⟩

lemma repair_thresholds (n : ℕ) (hn : 0 < n) [DecidableEq (X n → Bool)] (m : ℕ) :
    let k := 2*m+6
    let P := 2^(k-2)-1
    let repair := fun (e : X n → ℕ) => (∑ x, e x) ≤ k ∧ Valid (baseD n) (fun x => baseW n x + e x)
    ((∃ e, repair e) ↔ n ≤ P) ∧
      ((∃ e, repair e ∧ ∃ x : X n, 0 < e x ∧ ∃ i : Fin n, same i x = true) ↔ n+2 ≤ P) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨e,sz,hv⟩
      obtain ⟨rows,hr,_⟩ := pad_repair e sz hv
      exact (repairWord_capacity rows hr).1
    · intro h
      obtain ⟨code⟩ := evenWords m n h
      let rows := rowsOfWords code.word
      exact ⟨empirical rows,by simp [empirical_total],(valid_empirical rows).2 (code_repair (by omega) code)⟩
  · constructor
    · rintro ⟨e,⟨sz,hv⟩,x,hx,i,hi⟩
      obtain ⟨rows,hr,shown⟩ := pad_repair e sz hv
      obtain ⟨r,rfl⟩ := shown x hx
      exact (repairWord_capacity rows hr).2 ⟨r,i,hi⟩
    · intro h
      obtain ⟨code,i,r,hf,ht⟩ := evenWordsWithPure m n hn h
      let rows := rowsOfWords code.word
      refine ⟨empirical rows,⟨by simp [empirical_total],(valid_empirical rows).2 (code_repair (by omega) code)⟩,?_⟩
      exact ⟨rows r,(empirical_pos rows (rows r)).2 ⟨r,rfl⟩,i,code_pure code i r hf ht⟩

end PEqualNP.Outside.L_meta_60342

theorem PEqualNP.Outside.L_meta_60342 : ∀ n : Nat, 0 < n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin n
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
  let Q := 4*2^(Nat.log2 (n+1))
  let D := Q/2+2
  ∃ w : X → Nat,
    (∑ x, w x) = (n+1)*D+Q ∧
    ((Finset.univ : Finset X).filter (fun x => 0 < w x)).card ≤ n+1+Q ∧
    ∀ m : Nat,
      let k := 2*m+6
      let P := 2^(k-2)-1
      let repair := fun (e : X → Nat) => (∑ x, e x) ≤ k ∧ valid D (fun x => w x + e x)
      ((∃ e, repair e) ↔ n ≤ P) ∧
        ((∃ e, repair e ∧ ∃ x : X, 0 < e x ∧ ∃ i : I, same i x = true) ↔ n+2 ≤ P) := by
  intro n hn I V X bit neg same raw need fits valid Q D
  letI decFn : DecidableEq (X → Bool) := fun f g => Classical.propDecidable (f = g)
  have hbit : bit = @PEqualNP.Outside.L_meta_60342.bit n := by
    funext v x
    dsimp only [bit,PEqualNP.Outside.L_meta_60342.bit]
    congr
  have hneg : neg = @PEqualNP.Outside.L_meta_60342.neg n := by
    funext v x
    dsimp only [neg,PEqualNP.Outside.L_meta_60342.neg]
    rw [hbit] <;> rfl
  have hsame : same = @PEqualNP.Outside.L_meta_60342.same n := by
    funext i x
    dsimp only [same,PEqualNP.Outside.L_meta_60342.same]
    rw [hbit]
    exact @Bool.decide_congr _ _ (Classical.propDecidable _) (instDecidableEqBool _ _) Iff.rfl
  have hraw : raw = @PEqualNP.Outside.L_meta_60342.raw n decFn := by
    change ({fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))) = _
    rw [hbit,hsame] <;> rfl
  have hneed : need = @PEqualNP.Outside.L_meta_60342.need n decFn := by
    change (Finset.univ.image neg ∪ Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
      Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
      Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)) = _
    rw [hbit,hneg] <;> rfl
  have hvalid (w : X → ℕ) : valid D w = @PEqualNP.Outside.L_meta_60342.Valid n decFn D w := by
    apply propext
    unfold PEqualNP.Outside.L_meta_60342.Valid PEqualNP.Outside.L_meta_60342.Keeps
    constructor <;> intro h loss hl S g
    · have h' := h loss hl S g
      change PEqualNP.Outside.L_meta_60342.Fits _ (raw ∪ S.image neg).toList need g ↔
        PEqualNP.Outside.L_meta_60342.Fits _ (raw ∪ S.image neg).toList need g at h'
      rw [hraw,hneg,hneed] at h'
      convert h' using 2 <;> ext x <;> simp
    · change PEqualNP.Outside.L_meta_60342.Fits _ (raw ∪ S.image neg).toList need g ↔
        PEqualNP.Outside.L_meta_60342.Fits _ (raw ∪ S.image neg).toList need g
      rw [hraw,hneg,hneed]
      convert h loss hl S g using 2 <;> ext x <;> simp
  refine ⟨PEqualNP.Outside.L_meta_60342.baseW n,
    PEqualNP.Outside.L_meta_60342.baseW_total n,?_,?_⟩
  · convert PEqualNP.Outside.L_meta_60342.baseW_support n using 2 <;> ext x <;> simp
  · intro m k P repair
    dsimp only [repair]
    simp only [hvalid,hsame]
    exact @PEqualNP.Outside.L_meta_60342.repair_thresholds n hn decFn m
