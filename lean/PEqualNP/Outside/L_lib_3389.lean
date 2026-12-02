import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_lib_3389

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_start gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def Below (x y : List Bool) : Prop := x.length = y.length ∧
  ∀ j, x.getD j false = true → y.getD j false = true

theorem below_push {x y : List Bool} {a b : Bool} (h : Below x y) (hab : a = true → b = true) :
    Below (x ++ [a]) (y ++ [b]) := by
  obtain ⟨hl,hr⟩ := h
  refine ⟨by simp [hl], ?_⟩
  intro j
  by_cases hj : j = x.length
  · rw [hj,getD_snoc_eq,hl,getD_snoc_eq]; exact hab
  · rw [getD_snoc_ne _ _ _ _ hj,getD_snoc_ne _ _ _ _ (by omega)]; exact hr j

theorem below_run (gs : List Gate) (pos : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (x y : List Bool) (h : Below x y) : Below (wiresFrom gs x) (wiresFrom gs y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun a ha => pos a (List.mem_cons_of_mem g ha))
    apply below_push h
    rcases pos g List.mem_cons_self with hg|hg
    · simp only [hg,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
      intro a i hi; exact h.2 i (a i hi)
    · simp only [hg,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
      rintro ⟨i,hi,ht⟩; exact ⟨i,hi,h.2 i ht⟩

theorem bottomBelow (n : ℕ) (x : List Bool) (hx : x.length = n) : Below (List.replicate n false) x := by
  refine ⟨by simp [hx], ?_⟩
  intro i hi; simp [List.getD_eq_getElem?_getD,List.getElem?_replicate] at hi
  split at hi <;> simp_all

theorem belowTop (n : ℕ) (x : List Bool) (hx : x.length = n) : Below x (List.replicate n true) := by
  refine ⟨by simp [hx], ?_⟩
  intro i hi
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD,h]
  · rw [List.getD_eq_default _ _ (by omega)] at hi; contradiction

def gv (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map fun i => x.getD i false)

theorem value_at (pre post : List Gate) (g : Gate) (x : List Bool) :
    (wiresFrom (pre ++ g :: post) x).getD (x.length+pre.length) false = gv g (wiresFrom pre x) := by
  rw [wiresFrom_append]
  change (wiresFrom post (wiresFrom pre x ++ [gv g (wiresFrom pre x)])).getD _ _ = _
  have hl : (wiresFrom pre x).length = x.length + pre.length := by
    obtain ⟨t,ht,hh⟩ := wiresFrom_start pre x; simp [ht,hh]
  rw [← hl, getD_wiresFrom _ _ _ (by simp), getD_snoc_eq]

theorem compare_at (pre post : List Gate) (g : Gate) (x y : List Bool) (h : Below x y)
    (hp : ∀ g ∈ pre, g.op = .and ∨ g.op = .or) (hq : ∀ g ∈ post, g.op = .and ∨ g.op = .or)
    (hn : gv g (wiresFrom pre x) = true → gv g (wiresFrom pre y) = true) :
    Below (wiresFrom (pre ++ g :: post) x) (wiresFrom (pre ++ g :: post) y) := by
  simp only [wiresFrom_append]
  exact below_run post hq _ _ (below_push (below_run pre hp _ _ h) hn)

end PEqualNP.Outside.L_lib_3389

open PEqualNP.Outside.L_lib_3389 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_lib_3389 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ 1 →
  C.eval (List.replicate n false) = true → C.eval (List.replicate n true) = false →
  ∃ k : Nat, k < C.gates.length ∧
    (C.gates[k]?).map (fun g => g.op) = some PEqualNP.CircuitLowerBounds.GateOp.not ∧
    ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n+k) false = C.eval (List.ofFn x) := by
  classical
  intro n C hf hc hlo hhi
  obtain ⟨gs,o⟩ := C
  change (wiresFrom gs (List.replicate n false)).getD o false = true at hlo
  change (wiresFrom gs (List.replicate n true)).getD o false = false at hhi
  have ops (g) (hg : g ∈ gs) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff] using (hf g hg).1
  by_cases hex : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hg,hop⟩ := hex
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hg
    change ((pre ++ g :: post).filter (fun a => decide (a.op = GateOp.not))).length ≤ 1 at hc
    have hgf : (g :: post).filter (fun a => decide (a.op = GateOp.not)) = g :: post.filter (fun a => decide (a.op = GateOp.not)) := by simp [hop]
    rw [List.filter_append, hgf, List.length_append, List.length_cons] at hc
    have none (l : List Gate) (he : (l.filter (fun a => decide (a.op = GateOp.not))).length = 0)
        (a : Gate) (ha : a ∈ l) : a.op ≠ .not := by
      intro h
      have hh : a ∈ l.filter (fun a => decide (a.op = GateOp.not)) := List.mem_filter.mpr ⟨ha,by simp [h]⟩
      simp [List.length_eq_zero_iff.mp he] at hh
    have hp : ∀ a ∈ pre, a.op = .and ∨ a.op = .or := by
      intro a ha; rcases ops a (by simp [ha]) with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (none pre (by omega) a ha h)
    have hq : ∀ a ∈ post, a.op = .and ∨ a.op = .or := by
      intro a ha; rcases ops a (by simp [ha]) with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (none post (by omega) a ha h)
    refine ⟨pre.length, by simp, ?_, ?_⟩
    · simp [hop]
    · intro x
      let w := List.ofFn x
      have hw : w.length = n := by simp [w]
      change (wiresFrom (pre ++ g::post) w).getD (n+pre.length) false = (wiresFrom (pre ++ g::post) w).getD o false
      rw [← hw, value_at]
      cases hh : gv g (wiresFrom pre w) with
      | false =>
        have ht := compare_at pre post g w (List.replicate n true) (belowTop n w hw) hp hq (by simp [hh])
        cases h : (wiresFrom (pre ++ g :: post) w).getD o false with
        | false => rfl
        | true => have := ht.2 o h; rw [hhi] at this; contradiction
      | true =>
        have ht := compare_at pre post g (List.replicate n false) w (bottomBelow n w hw) hp hq (by simp [hh])
        exact (ht.2 o hlo).symm
  · have hp : ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
      intro a ha; rcases ops a ha with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hex ⟨a,ha,h⟩)
    have hh := (below_run gs hp _ _ (bottomBelow n (List.replicate n true) (List.length_replicate ..))).2 o hlo
    rw [hhi] at hh; contradiction
