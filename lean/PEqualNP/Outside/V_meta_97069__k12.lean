import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97069__k12_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (4439806073752615988414426104144068607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 3]⟩,
    ⟨.and, [3, 9]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [13, 2]⟩,
    ⟨.or, [10, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [16, 15]⟩, ⟨.not, [17]⟩], 18⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 12 :=
  ⟨witness, witness_fan, by decide, witness_eval⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem getD_append_le {w₁ w₂ : List Bool} {b₁ b₂ : Bool}
    (hlen : w₁.length = w₂.length)
    (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true)
    (hb : b₁ = true → b₂ = true) :
    ∀ i, (w₁ ++ [b₁]).getD i false = true → (w₂ ++ [b₂]).getD i false = true := by
  intro i hi
  by_cases hlt : i < w₁.length
  · have hlt2 : i < w₂.length := hlen ▸ hlt
    rw [List.getD_append _ _ _ _ hlt] at hi
    rw [List.getD_append _ _ _ _ hlt2]
    exact hw i hi
  · by_cases heq : i = w₁.length
    · subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
      rw [hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hb hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      cases hi

private theorem mono_op (op : GateOp) (hop : op = .and ∨ op = .or) (ins : List ℕ)
    (w₁ w₂ : List Bool) (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true) :
    op.eval (ins.map fun i => w₁.getD i false) = true →
      op.eval (ins.map fun i => w₂.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro h b ⟨i, hi, hb⟩
    rw [← hb]
    exact hw i (h (w₁.getD i false) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨w₂.getD i false, ⟨i, hi, rfl⟩, hw i hb⟩

private theorem mono_foldl (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    ∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (gs.foldl step w₁).getD i false = true →
        (gs.foldl step w₂).getD i false = true := by
  induction gs with
  | nil => intro w₁ w₂ _ hw i hi; exact hw i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hw i hi
    simp only [List.foldl_cons] at hi ⊢
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')) (step w₁ g) (step w₂ g)
    · simp [step, hlen]
    · exact getD_append_le hlen hw (mono_op g.op (hmono g (by simp)) g.inputs w₁ w₂ hw)
    · exact hi

theorem has_not_gate (C : Circuit) (hF : FanInTwo C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra hno
  push Not at hno
  have hmono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (hF g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno g hg h).elim
  have h0 : target (fun _ => false) = true := by decide +kernel
  have h1 : target (fun _ => true) = false := by decide +kernel
  have hev0 : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true := by rw [he]; exact h0
  have hev1 : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false := by rw [he]; exact h1
  have hle := mono_foldl C.gates hmono
    (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true))
    (by simp) (by
      intro i hi
      by_cases h : i < 7
      · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_ofFn] at hi
        cases hi
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
        cases hi) C.output hev0
  change C.eval (List.ofFn (fun _ : Fin 7 => true)) = true at hle
  rw [hev1] at hle
  cases hle

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

inductive Prog : Set F → F → ℕ → Prop where
  | done {s f} (h : Av s f) : Prog s f 0
  | gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
      (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1)

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem restrict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction p with
  | done h => exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_smp (i c) : ∀ u ∈ stock, Smp i c u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨c, by funext x; simp [rs]⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (stock_smp i c) h
  have := t j q
  omega

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl


namespace CoreSigned

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

end CoreSigned

namespace SignedProjection
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Zero β]

def avail (pin : α → β) (S : Finset α) := (S.image pin).erase 0
def lost (pin : α → β) (S : Finset α) := (S.filter fun x => pin x = 0).card

theorem avail_mem (pin : α → β) {S : Finset α} {x : β} :
    x ∈ avail pin S ↔ x ≠ 0 ∧ ∃ a ∈ S, pin a = x := by simp [avail]

theorem avail_mono (pin : α → β) {S T : Finset α} (h : S ⊆ T) : avail pin S ⊆ avail pin T := by
  intro y hy
  obtain ⟨hn,x,hx,rfl⟩ := (avail_mem pin).mp hy
  exact (avail_mem pin).mpr ⟨hn,x,h hx,rfl⟩

theorem avail_cases (pin : α → β) {S : Finset α} {c : α} {x : β} (h : x ∈ avail pin (insert c S)) :
    x = pin c ∨ x ∈ avail pin S := by
  obtain ⟨hn,y,hy,rfl⟩ := (avail_mem pin).mp h
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact Or.inl rfl
  · exact Or.inr ((avail_mem pin).mpr ⟨hn,y,hy,rfl⟩)

theorem lost_insert (pin : α → β) (c : α) (S : Finset α) :
    lost pin (insert c S) = lost pin S + (if pin c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem,ite_eq_right (fun q => q.2 mem),Nat.add_zero]
  · by_cases h : pin c = 0
    · rw [ite_eq_left ⟨h,mem⟩]
      unfold lost
      rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1),Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert,ite_eq_right h]

theorem projected (pin : α → β) (ops : α → α → Finset α) (ops2 : β → β → Finset β) (goal : α)
    (hgoal : pin goal ≠ 0)
    (maps : ∀ {a b c}, c ∈ ops a b → pin c ∈ ops2 (pin a) (pin b))
    (idA : ∀ {a b c}, c ∈ ops2 a b → a = 0 → c = 0 ∨ c = b)
    (idB : ∀ {a b c}, c ∈ ops2 a b → b = 0 → c = 0 ∨ c = a)
    (idS : ∀ {a b c}, c ∈ ops2 a b → a = b → c = 0 ∨ c = b)
    {k : Nat} {S : Finset α} (h : CoreSigned.live ops goal k S) :
    ∃ j, j + lost pin S ≤ k ∧ ∃ T ⊆ avail pin S, CoreSigned.live ops2 (pin goal) j T := by
  induction k generalizing S with
  | zero =>
    change S = {goal} at h
    subst S
    exact ⟨0,by simp [lost,hgoal],{(pin goal)},by simp [avail,hgoal],rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,ne,c,op,fresh,U,rfl,tail⟩
    · obtain ⟨j,hj,ws,sub,hws⟩ := ih skip
      exact ⟨j,by omega,ws,sub,hws⟩
    let prev := insert a (insert b U)
    have cnew : c ∉ U := fun h => fresh (by simp [h])
    have repr := maps op
    obtain ⟨j,limit,T,sub,path⟩ := ih tail
    have both (ha : pin a = 0) (hb : pin b = 0) : pin c = 0 := by
      exact (idA repr ha).elim id (fun e => e.trans hb)
    have skipcost : lost pin prev ≤ lost pin (insert c U) + 1 := by
      simp only [prev,lost_insert]
      split_ifs <;> grind
    have liftU : avail pin U ⊆ avail pin prev := avail_mono pin (by intro u hu; simp [prev,hu])
    by_cases useful : pin c ∈ T ∧ pin c ∉ avail pin prev
    · have nz := ((avail_mem pin).mp (sub useful.1)).1
      have df (v : α) (hv : v ∈ prev) : pin c ≠ pin v := by
        intro e
        exact useful.2 ((avail_mem pin).mpr ⟨nz,v,hv,e.symm⟩)
      have da := df a (by simp [prev])
      have db := df b (by simp [prev])
      have ha : pin a ≠ 0 := fun e => (idA repr e).elim nz db
      have hb : pin b ≠ 0 := fun e => (idB repr e).elim nz da
      have distinct : pin a ≠ pin b := fun e => (idS repr e).elim nz db
      have vcost : lost pin prev ≤ lost pin (insert c U) := by
        simp only [prev,lost_insert]
        split_ifs <;> grind
      let V := T.erase (pin c)
      have old (v : β) (hv : v ∈ V) : v ∈ avail pin U :=
        (avail_cases pin (sub (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
      let B := insert (pin a) (insert (pin b) V)
      refine ⟨j+1,by change j+1+lost pin prev ≤ k+1; omega,B,?_,Or.inr ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨ha,a,by simp,rfl⟩
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨hb,b,by simp,rfl⟩
        exact liftU (old _ hv)
      · refine ⟨pin a,by simp [B],pin b,by simp [B],distinct,pin c,?_,?_,V,rfl,?_⟩
        · exact repr
        · simp [B,V,da,db]
        · rwa [show insert (pin c) V = T from Finset.insert_erase useful.1]
    · refine ⟨j,by change j+lost pin prev ≤ k+1; omega,T,?_,path⟩
      intro v hv
      rcases avail_cases pin (sub hv) with rfl|old
      · by_contra miss
        exact useful ⟨hv,miss⟩
      · exact liftU old

end SignedProjection

namespace SignedProjection
variable {n : Nat}

def signedOps (a b : BitVec n) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a].toFinset

theorem zero_left {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = 0) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

theorem zero_right {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : b = 0) : c = 0 ∨ c = a := by
  subst b
  simpa [signedOps,or_comm] using h

theorem equal_inputs {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = b) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

def signedPin (mask : BitVec n) (base : Fin n) (x : BitVec n) : BitVec n :=
  (if x[base.val] then ~~~x else x) &&& mask

theorem masked_ops (m : BitVec n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    c &&& m ∈ signedOps (a &&& m) (b &&& m) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl
  · left; ext i h; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · right;left; ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> simp
  · right;right;left; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide
  · right;right;right; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide

def polarity (b : Bool) (x : BitVec n) := if b then ~~~x else x

theorem polarity_ops (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    polarity (z[i.val]) z ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not] <;>
    cases a[i.val] <;> cases b[i.val] <;>
    simp [polarity,BitVec.not_and,BitVec.not_or,BitVec.and_comm,BitVec.or_comm]

theorem signedPin_ops (m : BitVec n) (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    signedPin m i z ∈ signedOps (signedPin m i a) (signedPin m i b) :=
  masked_ops m (polarity_ops i h)

theorem live_build {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}
    {k : Nat} {S V : Finset α} (h : CoreSigned.live ops goal k S) (sub : S ⊆ V) :
    CoreSigned.build ops goal k V := by
  induction k generalizing S V with
  | zero => change S = {goal} at h; subst S; exact sub (Finset.mem_singleton_self _)
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,ne,c,opc,_,rest,eq,tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a,sub ha,b,sub hb,ne,c,opc,ih tail ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hr
      · simp
      · exact Finset.mem_insert_of_mem (sub (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))

end SignedProjection

namespace SignedProjection
variable {α : Type} [DecidableEq α]

def generated (ops : α → α → Finset α) (stock : Finset α) : List (α × α × α) → Finset α → Prop
  | [], result => stock = result
  | (a,b,w) :: rest, result =>
    a ∈ stock ∧ b ∈ stock ∧ a ≠ b ∧ w ∈ ops a b ∧ generated ops (insert w stock) rest result

theorem extend_generated {ops : α → α → Finset α} {goal : α} {stock result : Finset α}
    {recipe : List (α × α × α)} {k : ℕ}
    (h : generated ops stock recipe result) (tail : CoreSigned.build ops goal k result) :
    CoreSigned.build ops goal (k + recipe.length) stock := by
  induction recipe generalizing stock with
  | nil => change stock = result at h; simpa [h] using tail
  | cons step rest ih =>
    obtain ⟨a,b,w⟩ := step
    rcases h with ⟨ha,hb,hn,ho,hrest⟩
    change CoreSigned.build ops goal (k+rest.length+1) stock
    exact Or.inr ⟨a,ha,b,hb,hn,w,ho,ih hrest⟩

theorem pad_build {ops : α → α → Finset α} {goal : α} {S : Finset α} {a b : Nat}
    (le : a ≤ b) (ha : CoreSigned.build ops goal a S) : CoreSigned.build ops goal b S := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

end SignedProjection

namespace SignedProjection
variable {n : Nat}

theorem exclude_cut (m : BitVec n) (i : Fin n) (goal : BitVec n) (k cap : ℕ)
    (S A U : Finset (BitVec n)) (recipes : List (BitVec n × BitVec n × BitVec n))
    (nonzero : signedPin m i goal ≠ 0)
    (bound : ¬ CoreSigned.build signedOps (signedPin m i goal) cap A)
    (regen : generated signedOps A recipes U) (sub : avail (signedPin m i) S ⊆ U)
    (budget : recipes.length + k ≤ cap + lost (signedPin m i) S) :
    ¬ CoreSigned.live signedOps goal k S := by
  intro h
  obtain ⟨j, hj, T, ht, path⟩ := projected (signedPin m i) signedOps signedOps goal nonzero
    (signedPin_ops m i) zero_left zero_right equal_inputs h
  have localRun := live_build path (ht.trans sub)
  exact bound (pad_build (by omega) (extend_generated regen localRun))

end SignedProjection


namespace SignedProjection
open CoreSigned (live build first_live live_card pairs pick_two live_separates)

abbrev Word := BitVec 128
def signedList (a b : Word) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
theorem ops_swap (a b : Word) : signedOps a b = signedOps b a := by
  ext z
  simp only [signedOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto
def keepChoices (a b : Word) (r : List Word) : List (List Word) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Word} {a b : Word} {needed : Finset Word}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Word} {ws : List Word} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : Word) : List Word → List Word
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List Word) := ws.foldr insertW []

theorem insertW_perm (v : Word) (ws : List Word) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List Word) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

theorem perm_set {u v : List Word} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

def children (k : Nat) (ws : List Word) : List (List Word) :=
  (pairs ws).flatMap fun (a,b,r) => (signedList a b).flatMap fun z =>
    if z ∈ ws then [] else
      (keepChoices a b r).filterMap fun kept =>
        if kept.length ≤ k then some (ordered (z :: kept)) else none

theorem zero_prune {goal : Word} (nz : goal ≠ 0) {k : Nat} {S : Finset Word}
    (h : live signedOps goal k S) : ∃ j ≤ k, ∃ T ⊆ S.erase 0, live signedOps goal j T := by
  obtain ⟨j,le,T,sub,path⟩ := projected id signedOps signedOps goal nz (fun q => q)
    zero_left zero_right equal_inputs h
  refine ⟨j,by omega,T,?_,path⟩
  simpa [avail] using sub

theorem step_no (goal : Word) (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (done_ : ws ≠ [goal])
    (children_ : ∀ qs ∈ children n ws, ¬ live signedOps goal n qs.toFinset)
    : ¬ live signedOps goal (n+1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact done_ (singleton_list hn done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : Word} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ signedOps a b) : False := by
    obtain ⟨kept,hkeep,hnk,hfin⟩ := recover_kept hp hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hraw : live signedOps goal n (z :: kept).toFinset := by simpa [hfin] using tail
    have hc := live_card hraw
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    have hzws : z ∉ ws := by simpa using hout
    have hp' := ordered_perm (z :: kept)
    have mem : ordered (z :: kept) ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          ordered (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (ordered (z :: kept)) else none))
    exact children_ _ mem ((perm_set hp').symm ▸ hraw)
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V64 := BitVec 128

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 128) (qq : q < 128)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V64 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V64) (z : V64) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
    by_contra! fail
    apply dz
    obtain ⟨ea,eb⟩ := fail
    simp only [D, not_not] at ea eb
    change bitAt a p = bitAt a q at ea
    change bitAt b p = bitAt b q at eb
    simp only [signedOps, List.mem_toFinset,List.mem_cons, List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      simpa only [bitAt, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        pp,qq,decide_true, Bool.true_and, show a.getLsbD p = a.getLsbD q from ea,
        show b.getLsbD p = b.getLsbD q from eb]
  obtain ⟨x,hx,dx⟩ := CoreSigned.live_separates D dg hop h
  exact dx (beq_iff_eq.mp (List.all_eq_true.mp parts.2 x (List.mem_toFinset.mp hx)))

end SignedProjection

namespace SignedProjection
abbrev View := Word × Fin 128 × Word × List Word × Nat × (Nat → Nat)
abbrev Node := Nat × Nat × List Word × (Nat → Nat)
def vm (v : View) := v.1
def va (v : View) := v.2.1
def vg (v : View) := v.2.2.1
def vs (v : View) := v.2.2.2.1
def vk (v : View) := v.2.2.2.2.1
def vh (v : View) := v.2.2.2.2.2
def nv (a : Node) := a.1
def nk (a : Node) := a.2.1
def ns (a : Node) := a.2.2.1
def nh (a : Node) := a.2.2.2

def recipeRun : Nat → Nat → List Word → Option (List (Word × Word × Word) × List Word)
  | 0, code, ws => if code = 1 then some ([],ws) else none
  | fuel+1, code, ws => if code = 1 then some ([],ws) else
    let i := code % 16
    let j := (code / 16) % 16
    let o := (code / 256) % 4
    match ws[i]?, ws[j]? with
    | some a, some b => if a = b then none else
      let w := (signedList a b).getD o 0
      match recipeRun fuel (code / 1024) (ws++[w]) with
      | some (rs,ws') => some ((a,b,w)::rs,ws')
      | none => none
    | _,_ => none

theorem recipeRun_sound (fuel code : Nat) (ws : List Word) {rs out}
    (h : recipeRun fuel code ws = some (rs,out)) :
    generated signedOps ws.toFinset rs out.toFinset := by
  induction fuel generalizing code ws rs out with
  | zero =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ k ih =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    split at h <;> try contradiction
    rename_i a b ha hb
    split at h <;> try contradiction
    rename_i ne
    split at h <;> try contradiction
    rename_i tail end_ ht
    cases h
    set r := (code / 256) % 4
    let w := (signedList a b).getD r 0
    change a ∈ ws.toFinset ∧ b ∈ ws.toFinset ∧ a ≠ b ∧ w ∈ signedOps a b ∧ _
    refine ⟨List.mem_toFinset.mpr (List.mem_of_getElem? ha),
      List.mem_toFinset.mpr (List.mem_of_getElem? hb),ne,?_,?_⟩
    · have hr : r < 4 := Nat.mod_lt _ (by decide)
      change w ∈ (signedList a b).toFinset
      simp only [List.mem_toFinset]
      have hr' : r < (signedList a b).length := by simpa [signedList] using hr
      simpa [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'] using
        (List.getElem_mem (l := signedList a b) (i := r) hr')
    · have eq : (ws++[w]).toFinset = insert w ws.toFinset := by
        ext x
        simp [or_comm]
      rw [← eq]
      exact ih _ _ ht

def ViewOK (v : View) := ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      decide (avail p ws.toFinset ⊆ out.toFinset) &&
      decide (rs.length+k ≤ vk v + lost p ws.toFinset)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp hc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) (of_decide_eq_true parts.1)
    (of_decide_eq_true parts.2)

end SignedProjection

namespace SignedProjection.Fast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 128) ((val/128)%128)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws)
    | none => false
  | 2 =>
    let j := val % 1024
    if j < vID then
      match (get views j) with
      | some v => cutOK v g k ws (val/1024)
      | none => false
    else false
  | _ => (k == 0 && ws.toFinset != {g}) || decide (k+1 < ws.toFinset.card)

theorem checkHint_sound {views : Table View} {nodes : Table Node} {vID : Nat} {g : Word}
    {k : Nat} {ws : List Word} {h : Nat}
    (known : ∀ i < vID, ∀ v, (get views i) = some v → ViewOK v)
    (closed : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps g k (ns a).toFinset)
    (ok : checkHint views nodes vID g k ws h = true) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [checkHint] at ok
  split at ok
  · exact mismatch_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ok k
  · split at ok <;> try contradiction
    rename_i a ha
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2 ▸ closed _ a ha ok.1.1 ok.1.2
  · split at ok <;> try contradiction
    rename_i lt
    split at ok <;> try contradiction
    rename_i v hv
    exact cutOK_sound (known _ lt _ hv) ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
    intro h
    rcases ok with ⟨rfl,ne⟩|wide
    · exact ne h
    · exact (Nat.not_lt_of_ge (CoreSigned.live_card h)) wide

def scanFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x::xs => f i x && scanFrom f (i+1) xs

theorem scanFrom_sound {α : Type} (f : Nat → α → Bool) {i : Nat} {xs : List α}
    (ok : scanFrom f i xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,parts.1⟩
    · exact ih parts.2 hm

def evalNode (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => decide (ns a).Nodup && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanFrom (fun i ws => checkHint views nodes (nv a) (vg v) k ws (nh a i)) 0
               (children k (ns a))

def evalRoot (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanFrom (fun q ws => checkHint views nodes i (vg v) (vk v) ws (vh v q)) 0 (vs v).sublists

theorem view_from_earlier (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list ok.1 h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      apply step_no _ _ _ ok.1.1 ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanFrom_sound _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanFrom_sound _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot views nodes i v
  | none => true

def checkNodeAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode views nodes a
  | none => true

def passBlock (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => passBlock check start n && check (start+n)

theorem block_at (check : Nat → Bool) {s n i} (ok : passBlock check s n = true)
    (lo : s ≤ i) (hi : i < s+n) : check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

theorem merge_blocks {c : Nat → Bool} {s a b : Nat} (x : passBlock c s a = true)
    (y : passBlock c (s+a) b = true) : passBlock c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change passBlock c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

theorem certified_view (views : Table View) (nodes : Table Node)
    (roots : passBlock (checkRootAt views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok

end SignedProjection.Fast


namespace SignedProjection
def wb0 : Array (BitVec 128) := #[0xffff0000ffff0000ffff0000ffff0000,0xffffffffffffffff0000000000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xffffffff00000000ffffffff00000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0x44884488448844880000000000000000,0xc0c0c0c0c0c0c0c0,0xf0f000000000000f0f00000,0x44884488000000001122112200000000,0xf0f0f0f000000000,0xf0f00000f0f00000,0xf000f000f000f000,0xa0a0a0a0a0a0a0a0,0x4488000044884488000044880000,0xf0f0f0f0000000000000000,0xc0c0c0c00000000c0c0c0c0,0x44004400440044001100110011001100,0x40804080408040801020102010201020,0x50a0000050a050a0000050a00000,0x55aa0000000055aa000000000000,0x5500000055005500000055000000,0x44880000448800001122000011220000,0x55005500550055005500550055005500,0xf000f0000000000f000f000,0x55aa000055aa0000000000000000,0x3c3c00003c3c0000000000000000,0xa0a0a0a00000000a0a0a0a0,0x2828000028280000282800002828,0x3030000030300000303000003030,0x50005000a000a00050005000a000a000]
def wb1 : Array (BitVec 128) := #[0x505000000000000050500000000000,0x50a050a050a050a050a050a050a050a0,0x50000000a000000050000000a00000,0xa0a00000a0a00000000000000000,0x404000008080000040400000808000,0x55aa55aa55aa55aa0000000000000000,0x3c0000003c0000003c0000003c00,0xffff0000ffff0000000000000000,0x44884488448844884488448844884488,0x50a050a050a050a00000000000000000,0xf0f00000f0f00000f0f00000f0f0,0x3c3c0000000000003c3c00000000,0xaaaa0000aaaa0000aaaa0000aaaa,0x40804080408040804080408040804080,0x4488448800000000000000000000,0xa0a00000a0a0000000000000000000,0x55aa55aa0000000055aa55aa00000000,0xa0005000a0005000,0xa0a00000a0a00000,0xc0c00000c0c0000000000000000000,0xf0f0000000000000000000000000,0xf0f000000000000000000000000000,0x50a050a00000000050a050a000000000,0x50a0000050a0000050a0000050a00000,0xc0c00000c0c00000000000000000,0x55aa000055aa000055aa000055aa0000,0xf0000000f000000000000000000000,0xf0000000f0000000000000000000,0x50005000500050005000500050005000,0x10204080000000001020408000000000,0xffff000000000000ffff00000000,0xa0a0505000000000]
def wb2 : Array (BitVec 128) := #[0x8080404080804040,0xff000000ff000000ff000000ff00,0xcccc0000cccc0000cccc0000cccc,0x30003000c000c0030003000c000c000,0x30300000c0c000030300000c0c00000,0x2020202080808082020202080808080,0xf0f0f0f000000000f0f0f0f000000000,0x3030303000000003030303000000000,0x30303030c0c0c0c0000000000000000,0x50500000a0a0000000000000000000,0x50a050a050a050a0,0x55aa000055aa0000,0x44004400880088004400440088008800,0x10200000102000001020000010200000,0x10004000100040001000400010004000,0x30330300000000000000000,0x88224411882244110000000000000000,0x55aa55aa00000000,0x88004400880044008800440088004400,0x33003300330033003300330033003300,0x80808080000000080808080,0x55005500aa00aa000000000000000000,0x3003000000000000c00c000,0x88220000882200008822000088220000,0x3030000000000000c0c0000,0x55000000aa00000055000000aa000000,0x50a050a000000000000000000000,0x20220200000000008088080,0xcccccccc00000000cccccccc00000000,0x30303030303030303030303030303030,0x50505050000000005050505000000000,0x40404040808080804040404080808080]
def wb3 : Array (BitVec 128) := #[0x4488448844884488,0x50500000a0a0000050500000a0a00000,0x4400000044000000110000001100,0x50505050a0a0a0a00000000000000000,0x480048000000004800480000000000,0x5000500000000000,0xc0000000c0000000000000000000,0xf00000000000000f0000000,0xf000000000000000000000000000,0x500050000000000000a000a000000000,0x55aa000000000000000000000000,0x5500000055000000000000000000,0x5500550000000000000000000000,0x88224411000000008822441100000000,0x500050000000005000500000000000,0x80204010802040108020401080204010,0x5a0000000000005a00000000000000,0x112200000000000000000000,0xff00000000000000ff0000000000,0x40404040000000040404040,0x11004400110044001100440011004400,0x480048000000000000000000000000,0xaa000000aa000000aa000000aa00,0x400040000000004000400000000000,0x5500550055005500,0x11224488000000001122448800000000,0x3000c000000000000000000,0x55555555000000005555555500000000,0x20220200000000000000000,0x2000200000000002000200000000000,0xff000000ff000000000000000000,0x5a005a000000000000000000000000]
def wb4 : Array (BitVec 128) := #[0x2000200080008000000000000000000,0x400000008000000040000000800000,0x20002000800080000000000000000,0x44444444444444444444444444444444,0x10204080102040800000000000000000,0x20002000000000020002000000000,0x404000000000000040400000000000,0x110044000000000000000000,0xcc000000cc000000cc000000cc00,0x3000000000000000c000000,0xf0000000f0000000f0000000f000,0x50500000000000050500000,0x30030000000000000000000,0x10204080102040801020408010204080,0x30000000000000030000000,0x20200000000000008080000,0x55005500000000005500550000000000,0xf000f000f000f000f000f000f000f000,0x30003000000000030003000,0x11220000112200001122000011220000,0x3c0000003c000000000000000000,0x5050a0a0000000000000000,0x50a0000000000000000000000000,0x30c030c0000000000000000,0x1100110011001100,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,0x50005000000000005000500000000000,0x6600000066000000660000006600,0x50505050a0a0a0a050505050a0a0a0a0,0x55005500aa00aa0055005500aa00aa00,0x4400000044000000440000004400,0x55000000aa00000055000000aa00]
def wb5 : Array (BitVec 128) := #[0x4444000044440000444400004444,0x4080000040800000000000000000,0x5555000000000000555500000000,0xa5a50000a5a50000000000000000,0xcccc000000000000cccc00000000,0xff00ff0000000000ff00ff00,0x3c000000000000003c0000000000,0x55550000aaaa000055550000aaaa0000,0xa0a00000a0a000,0x55555555aaaaaaaa0000000000000000,0x50005000a000a000,0x2800000028000000280000002800,0x3000300000000000c000c000,0x6600000066000000000000000000,0x6000000060000000600000006000,0xc0000000c000000c0000000c000,0x6600000000000000660000000000,0x11224488112244880000000000000000,0x44444444888888884444444488888888,0x202020200000000080808080,0xa0000000a000000a0000000a000,0x30c00000000000030c00000,0xf0000000f00000000000,0x55550000aaaa0000000000000000,0x40404040000000000000000080808080,0x4444000088880000444400008888,0x4040404080808080,0x50a00000000000050a000000000,0x50000000a000000050000000a000,0x4400000088000000440000008800,0xf0f00000000000,0x50a00000000000000000000050a00000]
def wb6 : Array (BitVec 128) := #[0x50500000a0a0000050500000a0a0,0x50a050a000000000,0x50500000a0a00000,0x10201020102010200000000000000000,0x6666000000000000666600000000,0x6666000066660000000000000000,0xcc00000000000000cc000000000,0x3030000000000000c0c00000,0x10201020000000004080408000000000,0x500050000000000000000000a000a000,0xa5000000a5000000a5000000a500,0x44004400000000000088008800000000,0x50a050a0000000000000000000000000,0x40004000400040000080008000800080,0x8020401000000000,0x40408080000000040408080,0x50505050505050505050505050505050,0xcc000000000000cc0000000000,0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,0x40804080000000000000000040804080,0xaaaaaaaa00000000aaaaaaaa,0xcc00cc00cc00cc00cc00cc00cc00cc00,0x20802080000000020802080,0x8484000084840000848400008484,0xa5a5000000000000a5a500000000,0xf000f0000000,0x408000004080000408000004080,0x10200000102000004080000040800000,0xa0a00000a0a00000a0a00000a0a0,0xc0c00000c0c000,0x20020000000000008008000,0x404000008080000000000000000000]
def wb7 : Array (BitVec 128) := #[0xa0a0a0a00000,0x50a0000050a00000,0xc0c0c0c00000,0x505000000000000000000000a0a00000,0x550000000000000000aa000000000000,0xf0000000000000f00000000000,0xaa000000aa0000000000,0xcc000000cc00000000000000000,0xcc000000cc0000000000,0x5000a00000000005000a000,0x6060000060600000606000006060,0x500000005000000000a0000000a00000,0xaa000000000000aa0000000000,0x4080408040804080,0x55000000aa000000000000000000,0xf00000000000000f00000000000,0x880000008800000088000000880,0x500000005000000500000005000,0x404000004040000000000000000000,0x2020000020200000,0x5000500050005000,0x505000000000,0x50000000a0000000000000000000,0x8080404000000000,0xa0000000a000000000000000000000,0x50005000000000050005000,0x300000003000000000000000000000,0xa000500000000000,0xa0000000a00000,0xf000f00000000000,0xbbaabbaabbaabbaabbaabbaabbaabbaa,0xf0000000f00000]
def wb8 : Array (BitVec 128) := #[0xf0f00000,0x4488000044880000000000000000,0x5050000000000000000000000000,0xc0c0c0c0000000000000000,0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0,0x4040000040400000000000000000,0x50500000a000000050500000a00000,0x5050505000000000,0x8000400080004000,0xc0c0000000000000000000000000,0x505000000000000000000000000000,0x80808080,0xfcccfcccfcccfcccfcccfcccfcccfccc,0x102040800000000000000000,0xf0f0f0f050505050f0f0f0f050505050,0xb0b0b0b0000000000000000,0xf0f000000000,0xff00ff0000000000ff00ff0000000000,0xc0c0c0ccccccccc0c0c0c0ccccccccc,0xf00000000000000f00000,0xc0c000000000000000000000000000,0x5000000050000000000000000000,0x20020000000000000000000,0xc00000003000000000000000000000,0xf0f0f0f000000000f0f0f0f0,0x1010000020200000000000000000,0x9900000000000000,0x8484000084840000000000000000,0x11000000000000004400000000000000,0xc000000000c00000000000000000,0xa00000000a000000000000000000,0x8000400000800040]
def wb9 : Array (BitVec 128) := #[0x50a00000000000050a00000,0x6000000060000000000000000000,0x4080000000000000102000000000,0x55005500000000000000000000000000,0xa000a00000a000a0,0x2222000022220000222200002222,0x20200000000020200000000000000000,0x1414000000000000000000000000,0x1080108000000000,0x8000000080000000008000000080,0x40001000800020000000000000000000,0x500000000a000000,0x600000006000000000000000000000,0x50500000000000000000000,0x300000000000000000c00000,0x8000000080000000200000002000,0xc00000000000000000c000000000,0x2020404000000000,0x5a00000000000000,0x300030000000000000000000,0x50000000a000000000000000000000,0x804000008040000000000000000000,0xc030000000000000000000000000,0x8080000020200000,0x1400000014000000000000000000,0x44004400440044004400440044004400,0x2000000080000002000000080000000,0x404080800000,0x808000002020000000000000000000,0xa000000000a00000,0x200020000000000000800080,0xc00000000c000000000000000000]
def wb10 : Array (BitVec 128) := #[0x20008000000000020008000,0xaa000000000000000000000000,0xa0a0a0a0,0x80200000802000000000000000000000,0x440044000000,0x55000000000055000000,0x500000000000000a0000000,0x50505050000000000000000000000000,0x4400000000000000440000000000,0xc0000000c000000000000000000,0x8800000000000000440000000000,0xa0500000000000,0x8822000000000000,0x4000000020000000400000002000,0x8800440000000000,0xa0000000000000500000000000,0x8020000080200000,0x400000004000000040000000400,0x20000000800000020000000800000,0x4400000022000000000000000000,0xcc00000033000000cc0000003300,0x1100110000000000,0xc0c0c0c0,0x8020000080200000000000000000,0x11001100000000000000000000000000,0x40400000000000080800000,0xc000000000000000300000000000,0x4000400008000800,0x5000000000a00000,0x4000000040000000100000001000,0x1020000010200000000000000000,0x8000000020000000800000002000]
def wb11 : Array (BitVec 128) := #[0x1428000000000000000000000000,0x480000000000004800000000000000,0x9000900000000000,0x4000400000800080,0x4400440000000000,0x550000000000,0x40804080000000040804080,0x5500000000000000,0x8080000020200000000000000000,0x500050000000,0x303030300000000000000000,0xff000000000000000000,0xc00000c000000000000000000000,0x80204010000000000000000000000000,0x6060000000000000000000000000,0x10001000100010004000400040004000,0x480000000000000048000000000,0xc000c000000000000000000,0x30300000000000000000000000000000,0x3030000030300000000000000000,0x80008000000000000800080,0x80004000800040000000000000000000,0xa000000000000000500000000000,0x8800880000000000,0x8400000084000000000000000000,0x55aa0000110055aa000011000000,0x5500000000000000550000000000,0x1100000011001100000011000000,0xaaaa000000000000aaaa,0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc,0x10204080100040001020408010004000,0x55aa0000550055aa000055000000]
def wb12 : Array (BitVec 128) := #[0x606000000000000000000000000000,0x50005000500050000000000000000000,0x10004000000000000000000,0xc0000000c0000000c0000000c00,0x800000008000000200000002000,0x8888000022220000888800002222,0xf0a0a0a00000000f0a0a0a0,0xc0c0000030300000c0c000003030,0x4800480000000000,0x3000000030000000300000003000,0x4040000080800000000000000000,0x1400000028000000000000000000,0x30003000300030003000300030003000,0xcccc000033330000000000000000,0x20000000000000008000,0xcc0000000000,0x50005000000000000000000050005000,0x5500000055000000550000005500,0x10001000100010000000000000000000,0x1020000010201020000010200000,0xff000000000000000000000000,0xc00000000000000300000000000,0xf0000000f000000000000000000,0x1020102010201020,0x50a0000050a0000000000000000,0x80400000804000,0xa0a0000000000000000000,0x4488000044880000,0x1122000011220000,0x54005400a800a80054005400a800a800,0x40004000800080004000400080008000,0x500000000000000050000000000000]
def wb13 : Array (BitVec 128) := #[0x30300000000000000000,0x8000400020001000,0x50a000000000000000000000,0xc000000000000000c0000000000,0x4488000044880000448800004488,0xf000000000f00000,0x40804080400040001020102010001000,0x44884488440044001122112211001100,0x10001000200020001000100020002000,0xc000c00000c000c0,0x440044000000000011001100,0x44884488448844881100110011001100,0x2828000028280000000000000000,0x44884488000000001122112211001100,0x5588000055885588000055880000,0x8000000080000000800000008000,0x208000002080000000000000000000,0xa00000a000000000000000000000,0xa5a5000000000000000000000000,0x30000000000030000000000000000000,0x40401010000000000000000000000000,0xaa00000000000000000000000000,0x8800000000000000880000000000,0x40400000808000000000000000000000,0x30c000000000000000000000000000,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,0x2000400020004000,0x3f003f003f003f003f003f003f003f00,0x4000008080000000400000808000,0xc000000030000000000000000000,0xc0c0000,0xa05000000000000000000000000000]
def wb14 : Array (BitVec 128) := #[0xc0000000000000000c00000,0x5000500000000000000000000000,0x88000000000000440000000000,0xa000000000a00000000000000000,0x30f030f030f030f030f030f030f030f0,0xa5000000a5000000000000000000,0x10001000000000004000400000000000,0xf0f0f0f030303030f0f0f0f030303030,0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0,0x5000a0000000,0xcccccccc00000000cccccccc,0x8400000000000000840000000000,0x4080000004080000000000000000,0x5000000a0000000000000000000,0x8800000022000000000000000000,0x50a050a0000000000000000,0x404000080800000000000000000,0xcf00cf00cf00cf00cf00cf00cf00cf00,0xa000a000000000000000000000,0x480000004800000000000000000,0x10204080102000001020408010200000,0x505000000000000000000000000,0x5000000000000000500000000000,0x4444000000000000444400000000,0x1188000000000000,0x3c3c000000000000000000000000,0x88888888888888888888888888888888,0x5000000005000000000000000000,0x5050000000a0000050500000000000,0x44880000000044880000,0x5500000000005500000000000000,0x50a0000050a0000500000005000]
def wb15 : Array (BitVec 128) := #[0x50a050a0000000000000000050a050a0,0x50505050a000a00050505050a000a000,0x10201020102010204080408040804080,0xccffccff00000000ccffccff00000000,0x54004400a800a80054004000a8000000,0x50a040a0000000000000000050800000,0x500050005000500000a000a000a000a0,0x404000008080000040000000800000,0x40804080000000004080408000000000,0x28280000000000002828,0xffffffffccccccccffffffffcccccccc,0xf0f0f0f0f0f0f0f0,0xc08080800000000f0800000,0x112244880000000000000000,0x10001000000000000000000010001000,0x1122000055aa0000000000000000,0x2000200080000002000200080000000,0xe0a00000a0800000000000000000,0xa0a0505080804040,0xf0000000f000000f0000000f000,0x880088000000000022002200000000,0xf0f0f0f00000000f0f0f0f0,0x44000000ff00000044000000ff00,0x3033030000000000c0cc0c0,0xc08080830202020c0800000,0x55aa55aa55aa55aa,0x800080020002000800000,0x80008000000004800400000000000,0xcc000000cc000000cc000000cc0,0x88224411882244118822441188224411,0xa000a000a000a0,0x4400000022000000440000002200]
def wb16 : Array (BitVec 128) := #[0xc0000000c00000,0x500000a0a0000000000000000000,0x480000004800000048000000480,0x550055000000000000aa00aa00000000,0x10204080102040801000400010004000,0x88000000880088000000880000,0xa5a50000a5a50000a5a50000a5a5,0x50500000a0a0000050500000a0a000,0xf00000f000000000000000000000,0x40800080000000050800000,0x5a005a0000000000,0x30303030c0c0c0c00000000c0c00000,0x44000000a8880000400000000000,0xa000400000800000,0x3c3c00003c3c00003c3c00003c3c,0x8080400020000000,0x5500550000000000,0x3c000000300000003c0000003000,0xc00000008000000e00000000000,0x6020000020000000000000000000,0x800000000000000800000,0x55aa55aa00000000000000000000,0x50004000a080a08050004000a0800000,0x1014000000200000000000000000,0x30c0000030c0000000000000000000,0x100040000000000010004000,0xcccc000033330000cccc00003333,0xff000000ff0000000000,0x20000000800000,0x1414000028280000000000000000,0x30303030c0c0c0c3030303000000000,0x2000200080008002000200080008000]
def wb17 : Array (BitVec 128) := #[0x400054000000,0xa000000000000000a000,0x505000000000000a0a00000,0x440044001100110011001100,0x44a80000008854a8000054880000,0xa0000000a00000000000000000,0x102000000000000010200000,0x5000400008000000,0x2200000022000000000000000000,0x8800000022000000880000002200,0x44884488000000000000000000000000,0x550055000000,0x1088008000000000,0x8000000000030000000,0x10010000000000000000000,0x10204080100000801020408010000000,0xc0c0000030300000000000000000,0x50004000a0800000,0x44444444000000004444444400000000,0xa0000000000000a00000000000000,0x2c28000028080000000000000000,0x40a0000000800000000000000000,0x5050a0a00000,0x400000006040000000000000000000,0x80008002000200080000000,0xa0a05050a0a05050,0x54a840a054880000,0xf0f00000f0f0000000000000000000,0x40404040000000004040404000000000,0xa0e0000080a0000000000000000000,0x5a005a000000005a005a0000000000,0x50a040a050800000]
def wb18 : Array (BitVec 128) := #[0x40008080000000050000000,0x3001000000000000c000000,0x540044000000000000a800a000000000,0xf000c000f000c000,0x1100000055001100000055000000,0xf000f000000000000000000,0x303030300000c0c0000000000000000,0x30c030c0000000030c00000,0x3838000038380000383800003838,0xf08080800000000f0808080,0x6400000020000000600000000000,0xf0f0c0c0f0f0c0c0,0x4080000040800000400000004000,0x8020400080000000,0xa0e00000800000,0x44884488008800881122112200000000,0x5050a0a000000005050a0a0,0xa0000000a0000000000000000,0x33003300ff00ff0033003300ff00ff00,0xc000000080000000008000000000,0xe0a0f0800000,0x5000400000800000,0x80048000000000800480000000000,0x30303030000000030303030c0c00000,0x88204400880000008820400088000000,0x50505050a0a0a0a0,0xc0c0000000000000c0c00000000,0x30c030c0000000030c030c0,0x8020401080204010,0x400000000000000a0800000,0x800080000000030800000,0x10200020100000004080408040800000]
def wb19 : Array (BitVec 128) := #[0x2c28000028080000202000000000,0x5500000000000000000000000000,0xffffffffffffffffffffffffffffffff,0x50a050a0000000050a050a0,0xa8000000e00000000000,0x50a0000050a000050a0000050a0,0x2000000000000c000000,0xc000c000c000c0,0xf000e00000800000,0xc0000000c000000000c0000000c0,0x204010002040100020401000204010,0x30300000000000000000000,0x55550000aaaa000055550000aaaa,0xc0008000000000000800000,0x3000200000000000c0800000,0x20200200000000008080000,0x550055000000000000aa000000000000,0x2000000000000c080000,0x500040005000000000a000a000800000,0x6666000044440000666600004444,0xaaaa000088880000aaaa00008888,0x4400000020000000400000000000,0x80204000800000000000000000000000,0x3c3c0000080800003c3c00000808,0xf0000000f000,0x606000006060000000000000000000,0x80008000000005800400000000000,0xa0a00000000000000000,0x500040000000000000000000a0800000,0x5080508050805080,0x54a854a800000000000000000000,0x202020200000000000000000]
def wb20 : Array (BitVec 128) := #[0x10204080102040801020408000000000,0xc0c0c0c000000000,0x10204080102040801020000010200000,0x200080002000800020000000200000,0x3000000000000000300000000000,0x4400000044000000000000000000,0x44884488448844881122112200000000,0x4040404000000000,0x1000100010001000,0x1020102000000000000000000000,0xc000000000000000c000000000,0xfcfcfcfcccccccccfcfcfcfccccccccc,0xf0f00000c0c0000000000000000000,0x202000002020000000000000000000,0xa0a00000,0xa0a05050a0005000,0x404000004040,0xa0805040a0805040,0x50000000a0a0000050000000a00000,0x50000000a0a0000000000000000000,0x30803080000000030803080,0xf080f080f080f080,0x30300000c0c00000,0x50805080000000000000000050805080,0xa0000000a000,0x50005000500050000080008000800080,0x44aa44aa00000000,0x50000000000000050000000,0x10102020000000000000000,0x40408080000000000000000,0xcc000000000000000000,0x200020002000200000000000000000]
def wb21 : Array (BitVec 128) := #[0x5050000000a0000000000000000000,0x303000000000,0xf0f0c0c00000,0x40404040000000000000000000000000,0xcc000000000000000000000000,0x1122000000000000000000000000,0x50a050a05000500050a050a050005000,0x55aa448800000000000000000000,0x1100110000000000000000000000,0xe0e0e0e000000000,0x5588558800000000000000000000,0x8000000000000008000,0x2020000020200000000000000000,0x30020000000000000000000,0x4800000000000000,0x400040000000004800400000000000,0x480048000000004800000000000000,0x200080002000800000000000000000,0x480040000000004800400000000000,0x200200000000000000000,0x20220000000000008088000,0x20220000000000000000000,0x30004000000000030000000,0x2000200080008000000000080000000,0x400000008080000040000000800000,0x404000008080000040400000000000,0x7700000033000000770000003300,0x4000000080000000000000000000,0x100044000000000000000000,0x102000000000000000000000,0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa,0x102200000000000000000000]
def wb22 : Array (BitVec 128) := #[0x100040000000000000000000,0x20002000000000020002000800000,0xf0f00000f0000000000000000000,0xa0000000000000000000,0x3033030000000000c0c0000,0x3003000000000000c000000,0x20220200000000008080000,0x3000000000000c00c000,0x20200000000008088080,0x5a005a000000000a00000000000000,0x50000000000000500000000000,0x5a0050000000005a00500000000000,0x500000000000005000000000000000,0xe0e0e0e0e0e0e0e0,0x3030303000000000,0xf0c00000f0c00000000000000000,0x2000000080000000,0xccccccccfcfcfcfcccccccccfcfcfcfc,0x44880088448800884488008844880088,0x2000200000000002000200080000000,0xc08080800000000c0808080,0x2000200080008002000000080000000,0x80000000000000080000000,0x55aa448855aa4488,0x40004000400040001020102010201020,0xc0c000000000000c0c00000,0xaa0000000000aa000000000000,0x5500000055aa0000000000000000,0x55aa000055000000000000000000,0x1122000000001122000000000000,0x5522000000005522000000000000,0x55aa0000008855aa000000880000]
def wb23 : Array (BitVec 128) := #[0x4400000044004400000044000000,0x448844880000000000000000,0x1122112200000000,0x408040801020102010201020,0x30300000c0c00000000000000000000,0x44884488000000000022002200000000,0x44004400440044000000000000000000,0x800080008000801020102010201020,0x44880088448800001122002211220000,0x4488000044000000112200001100,0x44004400000000001100110000000000,0xa0a0000000000000a0a0,0x220000002200000022000000220000,0x88224400882244008822440088224400,0x88224400000000008822440000000000,0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0,0x33333333000000003333333300000000,0xcc00cc00ff00ff00cc00cc00ff00ff00,0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa,0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0,0xf3f0f3f033003300f3f0f3f033003300,0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa,0xbabababababababababababababababa,0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea,0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c,0xbb00bb00bb00bb00bb00bb00bb00bb00,0x22222222222222222222222222222222,0x5588000055880000000000000000,0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0,0x70707070707070707070707070707070,0x55aa00000000000055aa00000000,0x11221122000000001122112200000000]
def wb24 : Array (BitVec 128) := #[0x11001100550055001100110055005500,0x11001100110011001100110011001100,0x55aa440055aa440055aa440055aa4400,0x88880000cccc000088880000cccc,0x10200000102000001020408010204080,0x11224400112244001122440011224400,0xf0f0f0f0f000f000,0xf0f0f0f0000000040404040,0xf080f0800000000f080f080,0xf08000000000000f0800000,0xf000000000000000f00000000000,0xcc000000cc000000000000000000,0xcc00000000000000cc0000000000,0xaa000000aa000000000000000000,0x44884488440044001100110011001100,0x448800004488,0xa0000000a0000000a0000000a000,0xcccccccc0c0c0c0ccccccccc0c0c0c0c,0xa0a0a0000000000a0a0a0,0xf0f0f0f0c0c0c0c0,0xa0a0a0a080808080,0x3030000030300000,0xc0c00000c0c00000,0xf0f0f0f0c0c00000,0xf0c00000f0c00000,0xc000c000c000c000,0xe0a0e0a0e0a0e0a0,0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c,0x4040404040404040,0x55aa0000448855aa000044880000,0x88000000880000008800000088000000,0x224411000000000022441100000000]
def wb25 : Array (BitVec 128) := #[0x54000000a800000054000000a800,0x808080800000000080808080,0x30300000000000003030,0x1414000000000000141400000000,0x1010000010100000101000001010,0x2c2c0000000000002c2c00000000,0x2c0000002c0000002c0000002c00,0x5555000088880000555500008888,0x20002000800080000000000800000,0x40804080000000001020102010201020,0x10201020000000001020102000000000,0x408040800000000040804080,0x50a050a04080408050a050a040804080,0x10001000500050001000100050005000,0x10001000100010001000100010001000,0x40a040a00000000040a040a000000000,0x800080008000800080008000800080,0x50805080508050805080508050805080,0xf0f00000000000000000000,0x50505050000000000000000,0xf000f00000f000f0,0x30200000000020000000000000000000,0x44004400000000001122112200000000,0xec000000a8000000e00000000000,0xf0f0f0f000f000f0f0f0f0f000f000f0,0xa4a00000a0800000a0a000000000,0xcccccccceeeeeeeecccccccceeeeeeee,0x500000000000000500000,0x5050000a0a00000000000000000,0x55005500aa00aa005000500000000000,0xf0f00000f0f00000000000000000,0xc0c00000c0c0]
def wb26 : Array (BitVec 128) := #[0xe000000008000000000000000000,0xa0a04000a0800000,0xc0c000003030000000000000000000,0x8822441100000000,0xc80000008800000008000000000,0x2c00000028000000200000000000,0xa0000000a000000000000000000,0xa0500000a050000000000000000000,0x44884488000000004488448800000000,0x5588000055005588000055000000,0x30300000c0c0000000000000000,0xc0000000c000,0xa8000000000000e00000000000,0x6420000020000000602000000000,0x44884488448800881020002010000000,0x20002000800080020002000800080,0x40401010808020200000000000000000,0x12244000000000000000000,0x44884488448800001122000011220000,0xc0000003c0000000c0000003c00,0x8080000000000000000000,0x404000008000000040400000800000,0x480048000000000800000000000000,0x5400400000000000,0x102050a0102050a0,0x300020000000000000800000,0x6060000060600000000000000000,0x40000080a0000000400000800000,0xc00000008000000200000000000,0xf0f0f0f00000,0xa0500000a05000,0x10200000000000000000000]
def wb27 : Array (BitVec 128) := #[0xccccccccffccffccccccccccffccffcc,0x30303030c0c0c0c30300000c0c00000,0x500050000a000a00,0xffff0000cccc0000ffff0000cccc,0x50005000a080a08050005000a080a080,0x55555555aaaaaaaa55555555aaaaaaaa,0xa800000000000000400000000000,0x4080000040800000102000001020,0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0,0x50500000a0a00000000000000000,0x70007000000000070007000,0x30300000000030300000000000000000,0xecececececececececececececececec,0x50a0000050a00000000000000000,0x50a0408050a0000050a0408050a00000,0xf0f00000c0c00000000000000000,0x1188118800000000,0x8800000020000000800000000000,0x501000002000000000000000000000,0x40000000808020000000000000000000,0x3002000000000000c008000,0x40a0000000080000000000000000,0x5000500000a000a0,0x400040008000800040004000800080,0x80204010802040100000000000000000,0xc000c000000000000c000c0,0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc,0xf0c0f0c0f0c0f0c0,0x30008000000000000000000,0x4080000000800000002000000000,0x500000005000,0xff000000000000ff0000000000]
def wb28 : Array (BitVec 128) := #[0xf0f0c0c0f0f00000,0x404000000080000040400000000000,0x40004000400040004000400040004000,0x8080404020201010,0xc000000080000000200000000000,0xf0f00000f0f000,0x2020202020202020,0xc0000000c000000300000003000,0xeeeeeeee00000000eeeeeeee00000000,0xfca8eca8fc88a888fca8e0a0fc880000,0x3000c00000000003000c000,0x20002000800000020002000800000,0xaa000000000000550000000000,0x20000000000008080000,0xf00000000f000000000000000000,0xcc88000020000000c08000000000,0x2020000020200000202000002020,0xcccccccc44444444cccccccc44444444,0x44000000a8000000400000000000,0x4000000a0800000000000000000,0x50a00000050a0000000000000000,0x44884488448844881122112211221122,0x44aa0000000044aa000000000000,0x9800800000000000,0x9900990000000000,0xee00ee00ee00ee00ee00ee00ee00ee00,0x4488000044880000110000001100,0x6666000066660000666600006666,0xa4a00000a0800000000000000000,0x505050500000000000000000a0a0a0a0,0x5522000055220000000000000000,0x3000300030003000]
def wb29 : Array (BitVec 128) := #[0x20c000000080000000000000000000,0x40800000008000040a000000000,0x5800400000000000,0xa0400000800000,0xf0a00000f0a0000000000000000000,0x11224488112244881122448811224488,0xa0000000a050a0000050a00000,0xf000000000000000000000,0x55aa55aa55aa55aa55aa55aa55aa55aa,0xbbbb000000000000bbbb00000000,0x54004400a888a88854004000a8880000,0x55aa448855aa000055aa448855aa0000,0xeca80000a8880000e0a000000000,0xffff0000ffff0000ffff0000ffff,0x10204488100000881020408010000000,0x44880088448800881122000011220000,0xe000008000000000000000000000,0x20008000000000000000000,0x30303030c0c0c0c30303030c0c0c0c0,0x880088008800880000000000000000,0x55aa000055aa55aa000055aa0000,0x40800080408000801020002010200020,0x3030303000000000c0c0c0c0,0x10000000000000004400400000000000,0x80000000000000800000000000000,0x300030000000000000c000c0,0xa8000000000000400000000000,0xc0000000c0000000300000003000,0x20002000800080020000000800000,0xa000500000a00050,0x4488000000004488000000000000,0x30303030c0c000030303030c0c00000]
def wb30 : Array (BitVec 128) := #[0xa04000008000000000000000000000,0x80204000802040008020400080204000,0x4000008080000000400000800000,0x54a844a85488008854a840a054880000,0x2020400020000000,0x8400000080000000800000000000,0x11111111000000001111111100000000,0xf0a0e0a0f0800000,0x30c00000,0x44aa44aa0000000044aa44aa00000000,0x4000a0800000,0xc080000020000000000000000000,0x1000000014200000000000000000,0x11001100000000004400440000000000,0x4000400080008000400040008000800,0x44a8548800000000000000000000,0xf000f00ff00ff000f000f00ff00ff00,0x1428000014280000000000000000,0xc020000080000000000000000000,0xcccccccc00cc00cccccccccc00cc00cc,0x8080808080808080,0xe000000000800000000000000000,0x30303030f0f0f0f030303030f0f0f0f0,0x3c3c0000303000003c3c00003030,0xf000000000f00000000000000000,0x8400000084000000840000008400,0x80c000000020000000000000000000,0xaa00000000000000550000000000,0xa000000000000000a00000,0x40000000a0800000000000000000,0xc0300000c0300000000000000000,0x3030000000000000303000000000]
def wb31 : Array (BitVec 128) := #[0x800080000000000800080,0x50a040a05080008050a040a050800000,0x808000008080000080800000808,0x2020404020204040,0x480000000800000008000000000,0x30008000000000030008000,0x8820400000000000,0x505000000000000050500000000]
def wordsGet (i : Nat) : Option (BitVec 128) :=
 if i<512 then
  if i<256 then
   if i<128 then
    if i<64 then
     if i<32 then
      wb0[(i-0)]?
     else
      wb1[(i-32)]?
    else
     if i<96 then
      wb2[(i-64)]?
     else
      wb3[(i-96)]?
   else
    if i<192 then
     if i<160 then
      wb4[(i-128)]?
     else
      wb5[(i-160)]?
    else
     if i<224 then
      wb6[(i-192)]?
     else
      wb7[(i-224)]?
  else
   if i<384 then
    if i<320 then
     if i<288 then
      wb8[(i-256)]?
     else
      wb9[(i-288)]?
    else
     if i<352 then
      wb10[(i-320)]?
     else
      wb11[(i-352)]?
   else
    if i<448 then
     if i<416 then
      wb12[(i-384)]?
     else
      wb13[(i-416)]?
    else
     if i<480 then
      wb14[(i-448)]?
     else
      wb15[(i-480)]?
 else
  if i<768 then
   if i<640 then
    if i<576 then
     if i<544 then
      wb16[(i-512)]?
     else
      wb17[(i-544)]?
    else
     if i<608 then
      wb18[(i-576)]?
     else
      wb19[(i-608)]?
   else
    if i<704 then
     if i<672 then
      wb20[(i-640)]?
     else
      wb21[(i-672)]?
    else
     if i<736 then
      wb22[(i-704)]?
     else
      wb23[(i-736)]?
  else
   if i<896 then
    if i<832 then
     if i<800 then
      wb24[(i-768)]?
     else
      wb25[(i-800)]?
    else
     if i<864 then
      wb26[(i-832)]?
     else
      wb27[(i-864)]?
   else
    if i<960 then
     if i<928 then
      wb28[(i-896)]?
     else
      wb29[(i-928)]?
    else
     if i<992 then
      wb30[(i-960)]?
     else
      wb31[(i-992)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,3,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121]
def lb1 : Array Nat := #[125,129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249]
def lb2 : Array Nat := #[253,257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377]
def lb3 : Array Nat := #[381,385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505]
def lb4 : Array Nat := #[509,513,517,521,525,529,533,537,541,545,549,553,557,561,565,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633]
def lb5 : Array Nat := #[637,641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,705,709,713,717,721,725,729,733,737,741,745,749,753,757,761]
def lb6 : Array Nat := #[765,769,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,885,889]
def lb7 : Array Nat := #[893,897,901,905,909,913,917,921,925,929,933,937,941,945,949,953,957,961,965,969,973,977,981,985,989,993,997,1001,1005,1009,1013,1017]
def lb8 : Array Nat := #[1021,1025,1029,1033,1037,1041,1045,1049,1053,1057,1061,1065,1069,1073,1077,1081,1085,1089,1093,1097,1101,1105,1109,1113,1117,1121,1125,1129,1133,1137,1141,1145]
def lb9 : Array Nat := #[1149,1153,1157,1161,1165,1169,1173,1177,1181,1185,1189,1193,1197,1201,1205,1209,1213,1217,1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273]
def lb10 : Array Nat := #[1277,1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329,1333,1337,1341,1345,1349,1353,1357,1361,1365,1369,1373,1377,1381,1385,1389,1393,1397,1401]
def lb11 : Array Nat := #[1405,1409,1413,1417,1421,1425,1429,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1477,1481,1485,1489,1493,1497,1501,1505,1509,1513,1517,1521,1525,1529]
def lb12 : Array Nat := #[1533,1537,1541,1545,1549,1553,1557,1561,1565,1569,1573,1577,1581,1585,1589,1593,1597,1601,1605,1609,1613,1617,1621,1625,1629,1633,1637,1641,1645,1649,1653,1657]
def lb13 : Array Nat := #[1661,1665,1669,1673,1677,1681,1685,1689,1693,1697,1701,1705,1709,1713,1717,1721,1725,1729,1733,1737,1741,1745,1749,1753,1757,1761,1765,1769,1773,1777,1781,1785]
def lb14 : Array Nat := #[1789,1793,1797,1801,1805,1809,1813,1817,1821,1825,1829,1833,1837,1841,1845,1849,1853,1857,1861,1865,1869,1873,1877,1881,1885,1889,1893,1897,1901,1905,1909,1913]
def lb15 : Array Nat := #[1917,1921,1925,1929,1933,1937,1941,1945,1949,1953,1957,1961,1965,1969,1973,1977,1981,1985,1989,1993,1997,2001,2005,2009,2013,2017,2021,2025,2029,2033,2037,2041]
def lb16 : Array Nat := #[2045,2049,2053,2057,2061,2065,2069,2073,2077,2081,2085,2089,2093,2097,2101,2105,2109,2113,2117,2121,2125,2129,2133,2137,2141,2145,2149,2153,2157,2161,2165,2169]
def lb17 : Array Nat := #[2173,2177,2181,2185,2189,2193,2197,2201,2205,2209,2213,2217,2221,2225,2229,2233,2237,2241,2245,2249,2253,2257,2261,2265,2269,2273,2277,2281,2285,2289,2293,2297]
def lb18 : Array Nat := #[2301,2305,2309,2313,2317,2321,2325,2329,2333,2337,2341,2345,2349,2353,2357,2361,2365,2369,2373,2377,2381,2385,2389,2393,2397,2401,2405,2409,2413,2417,2421,2425]
def lb19 : Array Nat := #[2429,2433,2437,2441,2445,2449,2453,2457,2461,2465,2469,2473,2477,2481,2485,2489,2493,2497,2501,2505,2509,2513,2517,2521,2525,2529,2533,2537,2541,2545,2549,2553]
def lb20 : Array Nat := #[2557,2561,2565,2569,2573,2577,2581,2585,2589,2593,2597,2601,2605,2609,2613,2617,2621,2625,2629,2633,2637,2641,2645,2649,2653,2657,4098,4102,4106,4110,4114,4118]
def lb21 : Array Nat := #[4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174,4178,4182,4186,4190,4194,4198,4202,4206,4210,4214,4218,4222,4226,4230,4234,4238,4242,4246]
def lb22 : Array Nat := #[4250,4254,4258,4262,4266,4270,4274,4278,4282,4286,4290,4294,4298,4302,4306,4310,4314,4318,4322,4326,4330,4334,4338,4342,4346,4350,4354,4358,4362,4366,4370,4374]
def lb23 : Array Nat := #[4378,4382,4386,4390,4394,4398,4402,4406,4410,4414,4418,4422,4426,4430,4434,4438,4442,4446,4450,4454,4458,4462,4466,4470,4474,4478,4482,4486,4490,4494,4498,4502]
def lb24 : Array Nat := #[4506,4510,4514,4518,4522,4526,9740,9748,9752,9756,9760,9764,9768,9772,9784,9788,9792,9796,9800,9808,9812,9816,9824,9828,9860,9864,9868,9920,9924,9928,9988,10004]
def lb25 : Array Nat := #[10052,11796,11800,11804,11820,11824,11828,11832,11836,11844,11848,11852,11856,11860,11864,11872,11876,11916,11920,11928,11972,11984,11992,12036,12040,12052,12080,12088,12096,12100,12104,12116]
def lb26 : Array Nat := #[12184,12228,12248,13324,13344,13352,13356,13368,13372,13376,13380,13384,13400,13408,13412,13444,13452,13472,13480,13508,13512,13536,13600,13608,13616,13640,13664,13864,13868,13876,13880,13884]
def lb27 : Array Nat := #[13892,13896,13908,13920,13924,13928,13964,13984,13992,14100,14116,14120,14128,14148,14176,14364,14384,14388,14392,14396,14400,14416,14420,14424,14432,14436,14444,14468,14480,14496,14512,14528]
def lb28 : Array Nat := #[14532,14560,14592,14596,14600,14612,14624,14632,14640,14648,14656,14676,14688,14896,14900,14904,14908,14928,14932,14936,14944,14948,14956,14960,14992,15008,15024,15056,15076,15104,15136,15140]
def lb29 : Array Nat := #[15144,15168,15172,15176,15200,15416,15420,15440,15444,15448,15456,15468,15476,15504,15536,15560,15568,15636,15648,15652,15656,15664,15680,15688,15700,15704,15712,15928,15932,15956,15972,15992]
def lb30 : Array Nat := #[16040,16088,16168,16196,16212,16224,16344,18948,18956,18960,18964,18968,18972,18980,18988,18992,18996,19000,19004,19028,19072,19076,19080,19084,19088,19096,19104,19108,19116,19120,19140,19204]
def lb31 : Array Nat := #[19220,19248,19332,19360,19376,19988,19996,20008,20012,20020,20024,20028,20052,20100,20104,20108,20112,20116,20120,20128,20136,20140,20144,20244,20356,20400,23060,23068,23092,23096,23100,23124]
def lb32 : Array Nat := #[23192,23200,23204,23208,23212,23216,23332,23428,23460,23576,23580,23596,23600,23604,23608,23612,23640,23688,23696,23704,23712,23720,23724,23728,23732,23760,23768,23828,23848,23856,23864,23944]
def lb33 : Array Nat := #[23952,23960,23968,23984,24116,24124,24232,24236,24240,24248,24280,24376,24472,24484,26124,26208,26252,26272,26280,26284,26308,26312,26336,26372,26528,27156,27164,27220,27280,27288,27312,27332]
def lb34 : Array Nat := #[27344,27412,27476,27524,27536,27568,27588,28244,28312,29864,29896,29912,29920,29924,29984,29992,30112,30176,30376,30380,30404,30432,30436,30440,30504,30532,30800,30804,30820,30896,30928,30936]
def lb35 : Array Nat := #[30944,30948,30952,30996,31008,31024,31032,31060,31076,31120,31152,31184,31200,31316,31408,31652,31716,32040,32144,32152,32216,34316,34324,34328,34332,34336,34344,34348,34356,34360,34364,34372]
def lb36 : Array Nat := #[34388,34392,34400,34436,34440,34444,34464,34472,34476,34500,34528,34564,34568,34576,34580,34592,34596,34600,34624,34628,34632,34688,34692,34696,35600,35628,35636,35724,35732,36372,36380,36392]
def lb37 : Array Nat := #[36396,36400,36404,36408,36412,36436,36504,36524,36616,36624,36628,36632,36648,36656,36664,36692,36736,36744,36752,36760,38172,38180,38284,38312,38428,38444,38452,38460,38568,38572,38676,38692]
def lb38 : Array Nat := #[38696,38720,38728,38752,38756,38820,39452,39476,39480,39484,39508,39600,39640,39700,39704,39712,39716,39720,39724,39728,39736,39748,39760,39764,39776,39780,39808,39824,39840,39844,39856,39888]
def lb39 : Array Nat := #[40220,40244,40304,40372,40376,40476,40500,40508,40724,40744,40752,40756,40760,40784,40788,40792,40880,41756,41792,42524,42564,42580,42692,42820,42824,42836,42848,42884,42948,43804,43836,43856]
def lb40 : Array Nat := #[43868,43888,43956,43988,44760,44856,44884,44888,44896,44932,44944,45016,45424,46148,46168,46176,46304,46376,46392,46408,46420,46424,46432,46436,46468,46560,46888,46916,47012,47076,47188,47192]
def lb41 : Array Nat := #[47408,47416,47440,47444,47456,47460,47468,47492,47536,48472,48560,48952,48980,49016,50476,50564,50600,50820,50828,50856,50860,50884,50912,50948,50964,50984,51000,51028,51040,51076,51080,51096]
def lb42 : Array Nat := #[51104,51140,51740,51760,51768,51796,51864,51888,51988,51992,52000,52016,52052,52096,52100,52108,52112,52120,52144,52764,52792,52908,53012,53144,53168,54412,54432,54440,54444,54448,54496,54564]
def lb43 : Array Nat := #[54568,54576,54584,54656,54660,54664,54672,54680,54688,54692,54704,54724,54952,54956,55076,55204,55208,55216,55604,55612,55700,55720,55724,55736,55984,56084,56100,56148,56228,56236,56240,56376]
def lb44 : Array Nat := #[56380,56472,56496,56536,56600,56616,56624,56632,56656,56664,56720,56728,56748,56752,56756,56784,56792,59288,59352,59988,60180,60244,60304,60336,60356,60368,60764,60856,60884,61268,61400,63792]
def lb45 : Array Nat := #[63920,63952,63968,64944,64984,4260066,4260194,4260198,4260206,4260210,4260262,4260266,4260270,4325734,4325742,4325746,4325786,4325798,4325802,4325806,4329698,4329730,4329810,4329826,4329830,4329842,4329894,4329898,4329902,4391178,4391270,4391278]
def lb46 : Array Nat := #[4391282,4391286,4391294,4391306,4391322,4391334,4395234,4395366,4395394,4395430,4399330,4399462,4399474,4399526,4456858,4456870,4456874,4456878,4460898,4460950,4460966,4460970,4460974,4464994,4465050,4465062,4465066,4465070,4469142,4469146,4469158,5308446]
def lb47 : Array Nat := #[5308642,5308670,5308770,5308774,5308782,5308786,5308838,5373982,5373998,5374322,5374374,5374382,5378094,5378274,5378402,5378406,5378418,5378470,5378478,5439846,5439858,5439862,5439874,5439910,5443810,5443862,5443942,5443970,5444006,5448050,5448066,5448102]
def lb48 : Array Nat := #[5505446,5505450,5505454,5509474,5509482,5509542,5509546,5513570,5513638,5513642,5513646,5517734,6357022,6357062,6357218,6357318,6357346,6357350,6357358,6357362,6357414,6422558,6422894,6422898,6422950,6422958,6426882,6426978,6426982,6426994,6427030,6427042]
def lb49 : Array Nat := #[6427046,6427054,6488290,6488330,6488422,6488430,6488434,6488438,6488486,6492386,6492518,6492582,6496482,6496614,6496646,6496678,6553954,6553962,6554022,6554026,6554030,6558050,6558102,6558118,6558122,6558126,6562146,6562154,6562214,6562218,6562222,6566294]
def lb50 : Array Nat := #[6566310,7405794,7405822,7405922,7405926,7405934,7405938,7405990,7405994,7405998,7471150,7471330,7471458,7471462,7471470,7471514,7471526,7471530,7471534,7475246,7475426,7475554,7475558,7475622,7475630,7536866,7536998,7537006,7537010,7537014,7537022,7537034]
def lb51 : Array Nat := #[7537050,7537062,7540962,7541014,7541094,7541158,7545190,7545202,7545238,7545254,7602530,7602598,7602602,7602606,7606626,7606634,7606694,7606698,7610774,7610790,7614854,7614886,4365353382,4365423014,4429250982,4432396710,4502790566,4503835046,4504883622,4506980774,4508025254,4508098982]
def lb52 : Array Nat := #[4567732650,4567732654,4567859622,4569956774,4569964966,4569964974,4570808746,4571996582,4572058022,4574155174,4574163366,4575072678,4575142310,4576256422,4577100002,4640014694,4644208998,4698804646,4702994854,4703060390,4703125926,4706075046,4707123622,4707258790,4707324326,4707332518,4708172198,4709220774,4709220782,4710269350,4710338982,4711317926]
def lb53 : Array Nat := #[4711387558,4712366502,4712436134,4713415078,4713484710,4714463654,4714529190,4714533286,4714598822,4714602918,4715512230,4715581862,4716560806,4716630438,4717609382,4717679014,4717744550,4717748646,5507391910,5570240934,5573382566,5574431142,5576458270,5577572774,5580587038,5704388962,5704454502,5708579174,5710750054,5710815586,5771497894,5771497902]
def lb54 : Array Nat := #[5771563430,5771628966,5773595046,5773730222,5774643622,5774709158,5774774694,5775688102,5775753638,5775761830,5775827366,5777858982,5777916326,5777924518,5777928614,5778833830,5778907558,5780865446,5785059750,5788275110,5789254054,5789323686,5789389222,5790372262,5790437798,5790441894,5791351206,5791416742,5791420838,5791486374,6715351462,6717440422]
def lb55 : Array Nat := #[6721638822,6723740070,6725837222,6782320998,6782321010,6782386546,6782464406,6784491878,6784557410,6786580890,6788682086,6792941974,6793855386,6794969498,6845239718,6845370790,6845374886,6847336870,6847472042,6848385446,6848450982,6848516518,6849429926,6849495462,6849503654,6849569190,6851600806,6851658150,6851658154,6851658158,6851666342,6851666350]
def lb56 : Array Nat := #[6851670438,6852575654,6852575662,6852641190,6852649382,6853558694,6853558702,6853693862,6853755306,6853755310,6853759398,6853759406,6854607270,6855655846,6855791014,6855852454,6855856550,6855864742,6856704422,6856839590,6856901038,6856905126,6857752998,6857822630,6857953702,6857957798,6858801574,6858871206,6859915686,6859919782,6860898726,6860968358]
def lb57 : Array Nat := #[6861099430,6862012842,6862016934,6862082470,6862995878,6863065510,6864114086,6865093030,6865158574,6865162662,6865228198,6865232294,7653622182,7654875558,7658021286,7719821734,7720866214,7724011942,7861240178,7920030118,7924220326,7924285862,7924351398,7927300518,7929397670,7930446246,7931564454,7934640550,7934710182,7935689126,7935754662,7935758758]
def lb58 : Array Nat := #[7935824294,7935828390,7936737702,7936807334,7936872870,7937786278,7937855910,7937921446,7937925542,7938834854,7938900390,7938904486,7938970022]
def labelsGet (i : Nat) : Option Nat :=
 if i<928 then
  if i<448 then
   if i<224 then
    if i<96 then
     if i<32 then
      lb0[(i-0)]?
     else
      if i<64 then
       lb1[(i-32)]?
      else
       lb2[(i-64)]?
    else
     if i<160 then
      if i<128 then
       lb3[(i-96)]?
      else
       lb4[(i-128)]?
     else
      if i<192 then
       lb5[(i-160)]?
      else
       lb6[(i-192)]?
   else
    if i<320 then
     if i<256 then
      lb7[(i-224)]?
     else
      if i<288 then
       lb8[(i-256)]?
      else
       lb9[(i-288)]?
    else
     if i<384 then
      if i<352 then
       lb10[(i-320)]?
      else
       lb11[(i-352)]?
     else
      if i<416 then
       lb12[(i-384)]?
      else
       lb13[(i-416)]?
  else
   if i<672 then
    if i<544 then
     if i<480 then
      lb14[(i-448)]?
     else
      if i<512 then
       lb15[(i-480)]?
      else
       lb16[(i-512)]?
    else
     if i<608 then
      if i<576 then
       lb17[(i-544)]?
      else
       lb18[(i-576)]?
     else
      if i<640 then
       lb19[(i-608)]?
      else
       lb20[(i-640)]?
   else
    if i<800 then
     if i<736 then
      if i<704 then
       lb21[(i-672)]?
      else
       lb22[(i-704)]?
     else
      if i<768 then
       lb23[(i-736)]?
      else
       lb24[(i-768)]?
    else
     if i<864 then
      if i<832 then
       lb25[(i-800)]?
      else
       lb26[(i-832)]?
     else
      if i<896 then
       lb27[(i-864)]?
      else
       lb28[(i-896)]?
 else
  if i<1408 then
   if i<1152 then
    if i<1024 then
     if i<960 then
      lb29[(i-928)]?
     else
      if i<992 then
       lb30[(i-960)]?
      else
       lb31[(i-992)]?
    else
     if i<1088 then
      if i<1056 then
       lb32[(i-1024)]?
      else
       lb33[(i-1056)]?
     else
      if i<1120 then
       lb34[(i-1088)]?
      else
       lb35[(i-1120)]?
   else
    if i<1280 then
     if i<1216 then
      if i<1184 then
       lb36[(i-1152)]?
      else
       lb37[(i-1184)]?
     else
      if i<1248 then
       lb38[(i-1216)]?
      else
       lb39[(i-1248)]?
    else
     if i<1344 then
      if i<1312 then
       lb40[(i-1280)]?
      else
       lb41[(i-1312)]?
     else
      if i<1376 then
       lb42[(i-1344)]?
      else
       lb43[(i-1376)]?
  else
   if i<1632 then
    if i<1504 then
     if i<1440 then
      lb44[(i-1408)]?
     else
      if i<1472 then
       lb45[(i-1440)]?
      else
       lb46[(i-1472)]?
    else
     if i<1568 then
      if i<1536 then
       lb47[(i-1504)]?
      else
       lb48[(i-1536)]?
     else
      if i<1600 then
       lb49[(i-1568)]?
      else
       lb50[(i-1600)]?
   else
    if i<1760 then
     if i<1696 then
      if i<1664 then
       lb51[(i-1632)]?
      else
       lb52[(i-1664)]?
     else
      if i<1728 then
       lb53[(i-1696)]?
      else
       lb54[(i-1728)]?
    else
     if i<1824 then
      if i<1792 then
       lb55[(i-1760)]?
      else
       lb56[(i-1792)]?
     else
      if i<1856 then
       lb57[(i-1824)]?
      else
       lb58[(i-1856)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 11)) % 2048)).getD 0
def vb0 : Array View := #[
⟨w 528,⟨40,by decide⟩,w 855,[w 356,w 101,w 359],3,hints 0x105e0ac1889305e0ac18⟩,
⟨w 875,⟨68,by decide⟩,w 821,[w 294,w 435,w 370],3,hints 0x534e66cd3b2934e66cd3⟩,
⟨w 985,⟨10,by decide⟩,w 965,[w 431,w 459,w 376],3,hints 0x709a12c299cf09a12c29⟩,
⟨w 871,⟨5,by decide⟩,w 893,[w 349,w 290,w 161],3,hints 0x8f75ec3d8956f75ec3d8⟩,
⟨w 877,⟨69,by decide⟩,w 565,[w 161,w 277,w 150],3,hints 0xb2ae574abaa12ae574ab⟩,
⟨w 604,⟨4,by decide⟩,w 589,[w 264,w 336,w 206],3,hints 0xcef5ddbbf81cef5ddbbf⟩,
⟨w 889,⟨6,by decide⟩,w 621,[w 372,w 448,w 369],3,hints 0xecb991b2e970cb991b2e⟩,
⟨w 847,⟨7,by decide⟩,w 506,[w 338,w 133,w 130],3,hints 0x1ccb9ec32e918cb9ec32e⟩,
⟨w 553,⟨9,by decide⟩,w 881,[w 351,w 438,w 462],3,hints 0x1f09e1242998f09e12429⟩,
⟨w 493,⟨67,by decide⟩,w 849,[w 269,w 135,w 113],3,hints 0x2d4325acb59e53ca5acb5⟩,
⟨w 977,⟨67,by decide⟩,w 972,[w 350,w 312,w 352],3,hints 0x2f2625ac989392625ac98⟩,
⟨w 36,⟨15,by decide⟩,w 962,[w 129,w 134,w 223],3,hints 0x3ccba0c32e9d8cba0c32e⟩,
⟨w 873,⟨69,by decide⟩,w 989,[w 394,w 246,w 258],3,hints 0x3f2ae69cab9672ae69cab⟩,
⟨w 73,⟨77,by decide⟩,w 882,[w 223,w 308,w 266],3,hints 0x414027fcffaed4027fcff⟩,
⟨w 617,⟨6,by decide⟩,w 595,[w 297,w 304,w 102],3,hints 0x42fc9f33f29cafc9f33f2⟩,
⟨w 514,⟨7,by decide⟩,w 996,[w 337,w 368,w 467],3,hints 0x44fd1f93f2956fd1f93f2⟩,
⟨w 511,⟨9,by decide⟩,w 629,[w 333,w 328,w 339],3,hints 0x4705606c1898f05606c18⟩,
⟨w 906,⟨14,by decide⟩,w 557,[w 320,w 142,w 122],3,hints 0x55301bd37a977301bd37a⟩,
⟨w 858,⟨69,by decide⟩,w 531,[w 261,w 289,w 366],3,hints 0x5735269cd3aa135269cd3⟩,
⟨w 91,⟨7,by decide⟩,w 909,[w 222,w 143,w 124],3,hints 0x653358931299334d89312⟩,
⟨w 100,⟨43,by decide⟩,w 507,[w 119,w 353,w 117],3,hints 0x730622bc18a7d0622bc18⟩,
⟨w 835,⟨32,by decide⟩,w 998,[w 206,w 334,w 332],3,hints 0x750560941887905609418⟩,
⟨w 546,⟨21,by decide⟩,w 605,[w 345,w 326,w 301],3,hints 0x76cb9cbb2e67ccb9cbb2e⟩,
⟨w 522,⟨41,by decide⟩,w 930,[w 392,w 101,w 306],3,hints 0x7905e0b4188a705e0b418⟩,
⟨w 86,⟨14,by decide⟩,w 614,[w 222,w 137,w 140],3,hints 0x8734da734e99334da734e⟩,
⟨w 560,⟨68,by decide⟩,w 971,[w 360,w 445,w 265],3,hints 0x8934e66cd3aad34e66cd3⟩,
⟨w 955,⟨12,by decide⟩,w 900,[w 303,w 346,w 102],3,hints 0x8b015fe4059cd015fe405⟩,
⟨w 886,⟨5,by decide⟩,w 597,[w 355,w 348,w 101],3,hints 0x8ccb591b2e814cb591b2e⟩,
⟨w 888,⟨68,by decide⟩,w 630,[w 373,w 323,w 365],3,hints 0x8f4b295d2db0f4b295d2d⟩,
⟨w 957,⟨4,by decide⟩,w 525,[w 287,w 317,w 251],3,hints 0x90cb59132e812cb59132e⟩,
⟨w 990,⟨68,by decide⟩,w 978,[w 343,w 102,w 310],3,hints 0x933b2744eca913b2744ec⟩,
⟨w 899,⟨4,by decide⟩,w 527,[w 417,w 311,w 247],3,hints 0x94e49c6b97818e49c6b97⟩
]
def vb1 : Array View := #[
⟨w 984,⟨68,by decide⟩,w 981,[w 451,w 285,w 104],3,hints 0x972ae554abaf32ae554ab⟩,
⟨w 834,⟨76,by decide⟩,w 986,[w 316,w 279,w 276],3,hints 0x9934e6bcd3b1d34e6bcd3⟩,
⟨w 520,⟨84,by decide⟩,w 944,[w 433,w 364,w 104],3,hints 0x9b41e83507af741e83507⟩,
⟨w 880,⟨35,by decide⟩,w 556,[w 296,w 341,w 472],3,hints 0x9cfc9fb3f286afc9fb3f2⟩,
⟨w 541,⟨67,by decide⟩,w 535,[w 281,w 395,w 295],3,hints 0x9f2624d498a5f2624d498⟩,
⟨w 536,⟨78,by decide⟩,w 928,[w 432,w 250,w 440],3,hints 0xa13b2774ecb1d3b2774ec⟩,
⟨w 987,⟨40,by decide⟩,w 870,[w 330,w 374,w 437],3,hints 0xa305e0ac18ad905e0ac18⟩,
⟨w 543,⟨15,by decide⟩,w 568,[w 314,w 125,w 128],3,hints 0xb0efe02bbf980efe02bbf⟩,
⟨w 910,⟨72,by decide⟩,w 832,[w 286,w 319,w 104],3,hints 0xb33025fcc0af53025fcc0⟩,
⟨w 920,⟨40,by decide⟩,w 919,[w 375,w 354,w 282],3,hints 0xb50a213c298a70a213c29⟩,
⟨w 862,⟨12,by decide⟩,w 931,[w 409,w 252,w 331],3,hints 0xb6cb593b2e81ccb593b2e⟩,
⟨w 916,⟨65,by decide⟩,w 885,[w 460,w 475,w 150],3,hints 0xb923248c8caa123248c8c⟩,
⟨w 566,⟨21,by decide⟩,w 970,[w 315,w 457,w 245],3,hints 0xbacb9cbb2e666cb9cbb2e⟩,
⟨w 828,⟨69,by decide⟩,w 915,[w 464,w 461,w 469],3,hints 0xbd2ae69cab9632ae69cab⟩,
⟨w 839,⟨76,by decide⟩,w 960,[w 309,w 248,w 447],3,hints 0xbf41a82d07b0f41a82d07⟩,
⟨w 903,⟨12,by decide⟩,w 860,[w 388,w 405,w 329],3,hints 0xc1015fe405975015fe405⟩,
⟨w 633,⟨77,by decide⟩,w 567,[w 242,w 300,w 384],3,hints 0xc33867fce19c93867fce1⟩,
⟨w 995,⟨6,by decide⟩,w 964,[w 442,w 243,w 305],3,hints 0xc4e49c7b9781ce49c7b97⟩,
⟨w 953,⟨6,by decide⟩,w 857,[w 318,w 302,w 307],3,hints 0xc6cb991b2e98ccb991b2e⟩,
⟨w 848,⟨69,by decide⟩,w 883,[w 298,w 439,w 436],3,hints 0xc934e83cd39bd34e83cd3⟩,
⟨w 908,⟨40,by decide⟩,w 954,[w 450,w 335,w 321],3,hints 0xcb05e0ac18a6705e0ac18⟩,
⟨w 973,⟨42,by decide⟩,w 951,[w 454,w 284,w 344],3,hints 0xcd06226c1884706226c18⟩,
⟨w 866,⟨9,by decide⟩,w 551,[w 347,w 299,w 101],3,hints 0xced91ae365816d91ae365⟩,
⟨w 555,⟨24,by decide⟩,w 544,[w 324,w 361,w 357],3,hints 0xd0d39bd34e6a4d39bd34e⟩,
⟨w 830,⟨68,by decide⟩,w 497,[w 35,w 56,w 59,w 52],5,hints 0xeb2ae554ab99b2ae554aba912ae554ab99b2ae554ab⟩,
⟨w 574,⟨41,by decide⟩,w 634,[w 100,w 110,w 112,w 127],5,hints 0xf905e0b4188a705e0b418a6905e0b4188a705e0b418⟩,
⟨w 503,⟨6,by decide⟩,w 625,[w 91,w 86,w 88,w 79],5,hints 0x10cc49a5b12612c4987b12992c49a5b12612c4987b12⟩,
⟨w 519,⟨13,by decide⟩,w 859,[w 36,w 34,w 32,w 73],5,hints 0x12ecb59432e81ecb59432e9a6cb59432e81ecb59432e⟩,
⟨w 569,⟨4,by decide⟩,w 833,[w 64,w 49,w 50,w 63],5,hints 0x148cb5c932d644cb993b2e81ccb5c932d644cb993b2e⟩,
⟨w 571,⟨76,by decide⟩,w 573,[w 47,w 51,w 58,w 53],5,hints 0x16334e834d39af34e774d3b0f34e834d39af34e774d3⟩,
⟨w 508,⟨6,by decide⟩,w 836,[w 240,w 387,w 198,w 231],4,hints 0x168fc9fabf27ccfc9f43f293cfc9fabf27ccfc9f43f2⟩,
⟨w 74,⟨5,by decide⟩,w 575,[w 237,w 244,w 225,w 193],4,hints 0x16ecb5bb32d646cb993b2e7b0cb5bb32d646cb993b2e⟩
]
def vb2 : Array View := #[
⟨w 159,⟨9,by decide⟩,w 914,[w 189,w 188,w 378,w 238],4,hints 0x17505e0ac1781f05e0ac1897305e0ac1781f05e0ac18⟩,
⟨w 611,⟨5,by decide⟩,w 521,[w 358,w 249,w 288,w 463],4,hints 0x176cb5bb32d646cb993b2e8f0cb5bb32d646cb993b2e⟩,
⟨w 601,⟨5,by decide⟩,w 561,[w 186,w 170,w 194,w 263],4,hints 0x17ccb5c932d646cb99432e81ecb5c932d646cb99432e⟩,
⟨w 155,⟨9,by decide⟩,w 586,[w 158,w 174,w 176,w 173],4,hints 0x183352014037f8ff602c0598f322014037f8ff602c05⟩,
⟨w 38,⟨10,by decide⟩,w 837,[w 171,w 393,w 166,w 148],4,hints 0x189016024057f901602405973016024057f901602405⟩,
⟨w 141,⟨7,by decide⟩,w 559,[w 78,w 77,w 61,w 132],4,hints 0x1a4dd9b937a7e4dd9b937a956dd9b937a7e4dd9b937a⟩,
⟨w 163,⟨64,by decide⟩,w 924,[w 283,w 35,w 453,w 434],4,hints 0x1a72aa544ab99b2aa544aba912aa544ab99b2aa544ab⟩,
⟨w 27,⟨66,by decide⟩,w 564,[w 428,w 371,w 148,w 473],4,hints 0x1a92324748c99b2324748ca912324748c99b2324748c⟩,
⟨w 820,⟨4,by decide⟩,w 616,[w 292,w 425,w 421,w 253],4,hints 0x1aacb996b2e646cb996b2e7f4cb996b2e646cb996b2e⟩,
⟨w 950,⟨6,by decide⟩,w 622,[w 179,w 172,w 199,w 362],4,hints 0x1b0cb9d4b2e646cb99432e992cb9d4b2e646cb99432e⟩,
⟨w 613,⟨5,by decide⟩,w 929,[w 218,w 241,w 187,w 408],4,hints 0x1b705deebf67b0f61ec3d88f105deebf67b0f61ec3d8⟩,
⟨w 533,⟨81,by decide⟩,w 975,[w 46,w 90,w 108,w 106],4,hints 0x1d13e2924f8a473e2934f8a993e2924f8a473e2934f8⟩,
⟨w 895,⟨40,by decide⟩,w 844,[w 236,w 209,w 229,w 404],4,hints 0x1d70160bc0580501602405a690160bc0580501602405⟩,
⟨w 515,⟨33,by decide⟩,w 578,[w 203,w 105,w 228,w 291],4,hints 0x1dd0d1ec3d88610d5ec3d8ab30d1ec3d88610d5ec3d8⟩,
⟨w 925,⟨5,by decide⟩,w 636,[w 184,w 201,w 227,w 327],4,hints 0x1e2cb5c932d646cb99432eb00cb5c932d646cb99432e⟩,
⟨w 901,⟨12,by decide⟩,w 590,[w 168,w 221,w 255,w 190],4,hints 0x1e8cb996b2e650cb996b2e7f8cb996b2e650cb996b2e⟩,
⟨w 861,⟨20,by decide⟩,w 596,[w 224,w 226,w 217,w 272],4,hints 0x1eecb996b2e6f4cb996b2e7a6cb996b2e6f4cb996b2e⟩,
⟨w 603,⟨6,by decide⟩,w 606,[w 214,w 146,w 181,w 151],4,hints 0x1f8cb9bbb2e646cb99332e8f0cb9bbb2e646cb99332e⟩,
⟨w 482,⟨7,by decide⟩,w 607,[w 367,w 219,w 200,w 195],4,hints 0x1ff48d9732e7e4fc99732e67eee19732e7e4fc99732e⟩,
⟨w 539,⟨40,by decide⟩,w 612,[w 230,w 232,w 182,w 363],4,hints 0x2050160bc058050160240597b0160bc0580501602405⟩,
⟨w 592,⟨5,by decide⟩,w 576,[w 207,w 233,w 139,w 149],4,hints 0x20f22dbab776e2dcdbd37a8f1231bab776e2dcdbd37a⟩,
⟨w 486,⟨5,by decide⟩,w 626,[w 205,w 235,w 105,w 385],4,hints 0x214cb591b2e7b0cb591b2ea3ccb591b2e7b0cb591b2e⟩,
⟨w 499,⟨12,by decide⟩,w 530,[w 180,w 175,w 239,w 406],4,hints 0x21b0160bc057f9015ff4059770160bc057f9015ff405⟩,
⟨w 480,⟨5,by decide⟩,w 485,[w 211,w 400,w 191,w 204],4,hints 0x220cb5bb32d646cb993b2eaa0cb5bb32d646cb993b2e⟩,
⟨w 491,⟨4,by decide⟩,w 967,[w 14,w 8,w 13,w 12,w 11],6,hints 0x266cb996b2e6eacb996b2e646cb996b2e650cb996b2e794cb996b2e6eacb996b2e646cb996b2e650cb996b2e⟩,
⟨w 65,⟨8,by decide⟩,w 823,[w 118,w 136,w 138,w 114,w 126],6,hints 0x2730160bc05805016024057f9015ff405805016024059730160bc05805016024057f9015ff40580501602405⟩,
⟨w 501,⟨4,by decide⟩,w 492,[w 28,w 17,w 25,w 9,w 16],6,hints 0x2bacb996b2e6eacb996b2e646cb996b2e650cb996b2e8f0cb996b2e6eacb996b2e646cb996b2e650cb996b2e⟩,
⟨w 923,⟨1,by decide⟩,w 845,[w 160,w 234,w 155,w 196,w 197],6,hints 0x2c0f65eabd6826f65eabd6794f2dec3d87a0f45ec3d898ef65eabd6826f65eabd6794f2dec3d87a0f45ec3d8⟩,
⟨w 33,⟨5,by decide⟩,w 993,[w 45,w 60,w 55,w 54,w 41],6,hints 0x2dccb5bb32d646cb993b2e7b0cb5bb32d646cb993b2e93ccb5bb32d646cb993b2e7b0cb5bb32d646cb993b2e⟩,
⟨w 620,⟨1,by decide⟩,w 524,[w 185,w 192,w 159,w 162,w 183],6,hints 0x2e305e0ac1782705e0ac1781f05e0ac1782705e0ac188eb05e0ac1782705e0ac1781f05e0ac1782705e0ac18⟩,
⟨w 526,⟨2,by decide⟩,w 608,[w 29,w 30,w 38,w 43,w 27],6,hints 0x302f61ebbd899af61ebbd8794f61ebbd87a0f61ebbd88eaf61ebbd88f6f61ebbd8794f61ebbd87a0f61ebbd8⟩,
⟨w 156,⟨5,by decide⟩,w 534,[w 95,w 31,w 97,w 94,w 99],6,hints 0x312cb5c932d646cb99432e81ecb5c932d646cb99432e93ccb5c932d646cb99432e81ecb5c932d646cb99432e⟩
]
def vb3 : Array View := #[
⟨w 538,⟨0,by decide⟩,w 911,[w 389,w 391,w 340,w 164,w 397],6,hints 0x314fc9f7bf2826fc9f7bf27cafc9f7bf27d2fc9f7bf298efc9f7bf2826fc9f7bf27cafc9f7bf27d2fc9f7bf2⟩,
⟨w 505,⟨1,by decide⟩,w 570,[w 96,w 74,w 120,w 75,w 81],6,hints 0x328c45bc3116ecc45bc31160cc4984b12618c4987312794c45bc3116ecc45bc31160cc4984b12618c4987312⟩,
⟨w 157,⟨9,by decide⟩,w 484,[w 76,w 31,w 89,w 144,w 85],6,hints 0x33cd91cab646b8d95afb6581ed91cab646b8d95afb65972d91cab646b8d95afb6581ed91cab646b8d95afb65⟩,
⟨w 509,⟨0,by decide⟩,w 600,[w 111,w 82,w 87,w 109,w 80],6,hints 0x34f055b03626b6d79b2b6581d055b03626b6d79b2b65ab7055b03626b6d79b2b6581d055b03626b6d79b2b65⟩,
⟨w 518,⟨0,by decide⟩,w 825,[w 215,w 220,w 202,w 216,w 163],6,hints 0x3552a9ea3d699b2a9ea3d6794f31ec3d87a0f49ec3d893d2a9ea3d69492a9ea3d6794f31ec3d87a0f49ec3d8⟩,
⟨w 917,⟨1,by decide⟩,w 846,[w 19,w 18,w 23,w 10,w 7],6,hints 0x3a2de1bb3786e0de1bb37a794de1bb3786e0de1bb37a918de1bb3786e0de1bb37a794de1bb3786e0de1bb37a⟩,
⟨w 948,⟨17,by decide⟩,w 548,[w 15,w 20,w 22,w 21,w 26],6,hints 0x3e4c49bc3126ecc49bd312876c49bc3126ecc49bd3126aec49bc3126ecc49bd312876c49bc3126ecc49bd312⟩,
⟨w 946,⟨6,by decide⟩,w 504,[w 69,w 67,w 68,w 71,w 72],6,hints 0x3fccb9d4b2e646cb99432e798cb9d4b2e646cb99432e8f0cb9d4b2e646cb99432e798cb9d4b2e646cb99432e⟩,
⟨w 933,⟨3,by decide⟩,w 942,[w 141,w 116,w 147,w 121,w 177],6,hints 0x408de1bb3786e4de1bb37a7ccde1bb3786e4de1bb37a918de1bb3786e4de1bb37a7ccde1bb3786e4de1bb37a⟩,
⟨w 941,⟨0,by decide⟩,w 940,[w 44,w 66,w 42,w 65,w 62,w 39],8,hints 0x424f620bbd87aaf61ebbd8826f620bbd87aaf61ebbd8794f61e63d87aaf61ebbd87a0f61e93d87aaf61ebbd88eaf620bbd87aaf61ebbd8826f620bbd87aaf61ebbd8794f61e63d87aaf61ebbd87a0f61e93d87aaf61ebbd8⟩,
⟨w 869,⟨1,by decide⟩,w 938,[w 178,w 156,w 157,w 167,w 123,w 169],8,hints 0x42ac45cab11724c45cab1160cc4984b1261ac4987b1281ec45cab11724c45cab1160cc4984b1261ac4987b128eac45cab11724c45cab1160cc4984b1261ac4987b1281ec45cab11724c45cab1160cc4984b1261ac4987b12⟩,
⟨w 936,⟨1,by decide⟩,w 963,[w 40,w 33,w 24,w 57,w 48,w 37],8,hints 0x446c45bc3116ecc45bc31160cc4984b12618c4987312794c45bc3116ecc45bc31160cc4984b12618c49873128eac45bc3116ecc45bc31160cc4984b12618c4987312794c45bc3116ecc45bc31160cc4984b12618c4987312⟩,
⟨w 610,⟨0,by decide⟩,w 905,[w 2,w 3,w 5,w 6,w 0,w 4,w 1],10,hints 0x532c4988b126f0c4988b12696c4988b12698c4988b1260cc4988b12612c4988b1261ac4988b1261ec4988b12794c4988b126f0c4988b12696c4988b12698c4988b1260cc4988b12612c4988b1261ac4988b1261ec4988b128eac4988b126f0c4988b12696c4988b12698c4988b1260cc4988b12612c4988b1261ac4988b1261ec4988b12794c4988b126f0c4988b12696c4988b12698c4988b1260cc4988b12612c4988b1261ac4988b1261ec4988b12⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<64 then
  if i<32 then
   vb0[(i-0)]?
  else
   vb1[(i-32)]?
 else
  if i<96 then
   vb2[(i-64)]?
  else
   vb3[(i-96)]?
def nb0 : Array Node := #[
⟨0,3,[w 356,w 101,w 359],hints 0x82b1760ac608931263045d8c105624c1582f1260bc4c8bb1362644989905e2ec178990560c4178c10620bc1582f1323044c⟩,
⟨1,3,[w 294,w 435,w 370],hints 0x99b67e66da1b29652d0d9fb43336ca4cd9a765269d99b3f666ccd94b3334ecfcd3b33336694d3b4334e69ccd9a7666d0d99⟩,
⟨2,3,[w 431,w 459,w 376],hints 0x84b56e12d609cf39eb055bac109673c2584d39e134e9ab73b274ce79d309aadc269d309614c26ac10a61342584d3a6b04e9⟩,
⟨3,3,[w 349,w 290,w 161],hints 0x7b1609ec5879572aec3d82b0ef6255bd87bb609eecae9572ae57582942f7655bdd95d61e573dd7b0f61eed8779f2b9ec3d8⟩,
⟨4,3,[w 161,w 277,w 150],hints 0x95d61e57552aa1542a9587a972baa84ae95761e55d8daa1542c6d87b1b2aea84ab9572ba55d8daa554ac6cae95b2aea94ab⟩,
⟨5,3,[w 264,w 336,w 206],hints 0x7770edddc3c81d03a1e43b878eee073bb77b039dec128770620940e824ef61dbbd824eeddfbbd878efddebbb77b04a1e412⟩,
⟨6,3,[w 372,w 448,w 369],hints 0x64743991d119712e288d0ea22c8e5c32365d2e1974c0a1d302604b8980cba8732e980c8d96b2ea22cb99732365d30288cc0⟩,
⟨7,2,[w 133,w 907,w 130],hints 0x19748c886cba21c8c9f7231ec32e⟩,
⟨7,1,[w 133,w 808],hints 0x200400801⟩,
⟨7,2,[w 532,w 133,w 130],hints 0x1ec48c92cf619748c012cba7db2e⟩,
⟨7,2,[w 133,w 130,w 956],hints 0x24632e7b0cba7db2e7b13ee7dbd8⟩,
⟨7,1,[w 705,w 130],hints 0x200400801⟩,
⟨7,2,[w 540,w 133,w 130],hints 0x1ec48c9f6f6221b2e65cf600632e⟩,
⟨7,3,[w 338,w 133,w 130],hints 0x7b0f89ec4969192324b3e292cf62463d865d1199700d91923005c46886cba4632e65d3f19700a7b0f60044fc9f6cb9ec32e⟩,
⟨8,3,[w 351,w 438,w 462],hints 0x8495b61256e98f31eb756dadd09263c2484f31e13cd0adb34e684c79a109eb6c279a109214c27add0a613c2484f342b74d0⟩,
⟨9,2,[w 704,w 135,w 113],hints 0x25acf29c52d6714f2a193ca70cb5⟩,
⟨9,1,[w 703,w 135],hints 0x200400801⟩,
⟨9,2,[w 386,w 135,w 113],hints 0x270cf2a0338408cf2a193ca5acb5⟩,
⟨9,2,[w 701,w 135,w 113],hints 0x25acf2a032d67fcf2a032d6864b5⟩,
⟨9,1,[w 700,w 113],hints 0x200400801⟩,
⟨9,2,[w 863,w 135,w 113],hints 0x25acffa032d6794f20292d6864b5⟩,
⟨9,3,[w 269,w 135,w 113],hints 0x96b38a5ad019e53ca80ce2a032d6794b502b3f67fd0c9e53ca864fd9e204e794f202538270d0c96b2d6864e09680425acb5⟩,
⟨10,3,[w 350,w 312,w 352],hints 0x96b2de5ad74939272ba4b796d2d64e4b59312724c57596f2debac9c9372625bc989315d24c57596b2d6bad74aeb2625ac98⟩,
⟨11,2,[w 129,w 134,w 487],hints 0x20c33666d0619732e66d0619b418⟩,
⟨11,1,[w 129,w 897],hints 0x200400801⟩,
⟨11,2,[w 699,w 129,w 134],hints 0x197418834cba76418033062c1b2e⟩,
⟨11,2,[w 129,w 134,w 697],hints 0x20c41865d06a0d32e65d06a0d32e⟩,
⟨11,1,[w 696,w 134],hints 0x200400801⟩,
⟨11,2,[w 852,w 129,w 134],hints 0x197418834cba824189d8cb80e32e⟩,
⟨11,3,[w 129,w 134,w 223],hints 0x8300760c50b9d93b28581ba090627641865c069975909d93b2c8018b06cba7632e65ccd99741a8310620d336834cba0c32e⟩,
⟨12,3,[w 394,w 246,w 258],hints 0x9a737a69d8b9672cec5cde9b734e59cd39572ce55d8d9bd37ac6cb39652ae6f4ab95762e55d8d9a734ec6d8bb1b2ae69cab⟩,
⟨13,3,[w 223,w 308,w 266],hints 0x9ff66a7fd9baed5dacdd9ab373febb4ffa0166a80577aed5dabbd9aae7402bb500aef66ebbd009ff3fe8059b9fd5de7fcff⟩
]
def nb1 : Array Node := #[
⟨14,3,[w 297,w 304,w 102],hints 0x7cd605f35879cb396c3d81b0ef9a72be67e5395f94ecb033b2764e59d8fcac0bf29d8f99f8bf2b0efc9f93e67e53b2c3cec⟩,
⟨15,3,[w 337,w 368,w 467],hints 0x7e556df95609572aeb055bac0fca55bf27e956dfa4ac9572ae5655b93efd255bf4959582563f47e4fc9fa5607cf2b1f93f2⟩,
⟨16,3,[w 333,w 328,w 339],hints 0x81b56e06d5f98f31eafd5babf03663c0d82b31e0acd0ab734e684c79a1056adc159a10360c415abf0620ac0d82b342afcd0⟩,
⟨17,1,[w 142,w 892],hints 0x200400801⟩,
⟨17,2,[w 142,w 997,w 122],hints 0x25fcc0980091b9cbb986dcdbd37a⟩,
⟨17,2,[w 683,w 142,w 122],hints 0x1bd4bb740dea5fcc0980e91b9b7a⟩,
⟨17,2,[w 945,w 142,w 122],hints 0x1bd4c4740dea5fcc0980dea61b7a⟩,
⟨17,1,[w 694,w 122],hints 0x200400801⟩,
⟨17,2,[w 386,w 142,w 122],hints 0x1bd4bf988de9d24c0980de81437a⟩,
⟨17,3,[w 320,w 142,w 122],hints 0x6f4e31bd4c49772ee6238c70edea5db7a0532ee5fcc0719302604bb98009dc63a4980e41cb0266f4de812b906e7301bd37a⟩,
⟨18,3,[w 261,w 289,w 366],hints 0x9a761e69d8baa1542c5d87b1734ea84d39a961e6a551aa1542a8d87a93352a84d4aa362ea8cd49a734e6a58b99d54669cd3⟩,
⟨19,1,[w 143,w 693],hints 0x200400801⟩,
⟨19,2,[w 143,w 692,w 124],hints 0x269cd399a0b187cc99aac3d89312⟩,
⟨19,2,[w 398,w 143,w 124],hints 0x1894c96d2c4a69cd399adb587b12⟩,
⟨19,2,[w 278,w 143,w 124],hints 0x1894d96d2c4a69cd399ac4a6ab12⟩,
⟨19,1,[w 623,w 124],hints 0x200400801⟩,
⟨19,2,[w 691,w 143,w 124],hints 0x1894d39b2c49b6cd399ac4818312⟩,
⟨19,3,[w 222,w 143,w 124],hints 0x624c81894d99933266cb2063ec4a64b1206332669ccd64134e66cc999a0bd9036d99ad7db282e624c4816b5f61f33589312⟩,
⟨20,2,[w 119,w 690,w 117],hints 0x22bd3e8e715e39d3e8e74fa0c418⟩,
⟨20,1,[w 119,w 854],hints 0x200400801⟩,
⟨20,2,[w 952,w 119,w 117],hints 0x20c53ea7f0622bd3e06915ec8c18⟩,
⟨20,2,[w 119,w 117,w 688],hints 0x29f45783115e9fc188314fe9fc18⟩,
⟨20,1,[w 687,w 117],hints 0x200400801⟩,
⟨20,2,[w 686,w 119,w 117],hints 0x20c53ea7f06239c578af0601bc18⟩,
⟨20,3,[w 119,w 353,w 117],hints 0x8af1d22b838a7d4f81b4748e715e9f4578310860c53fa7d4fa9fc21a7f0629f4188300d60c5928af15ec9033b230622bc18⟩,
⟨21,3,[w 206,w 334,w 332],hints 0x82514a094548790f22a4528a904a1e41282b0f20ac3f8a51021fc3c87f0562941587f04a0c4158a90620ac1282b0fe2a43f⟩,
⟨22,3,[w 345,w 326,w 301],hints 0x72ee91cbd1367ccfa89ba4742e5d9f39765ccf997516748e928b33e678cb9d232e65d44d9751672ee5e8b513a2ccb9cbb2e⟩,
⟨23,3,[w 392,w 101,w 306],hints 0x82d1760b4618a714e30c5d8c305a29c1682f14e0bc568bb15e2b4538ad05e2ec178ad05a0c4178c30620bc1682f15a30c56⟩,
⟨24,1,[w 137,w 685],hints 0x200400801⟩,
⟨24,2,[w 137,w 884,w 140],hints 0x2694d39a60f5a44c99b0d21a734e⟩,
⟨24,2,[w 398,w 137,w 140],hints 0x1a74c96d8d3a694d39a6db9a434e⟩,
⟨24,2,[w 278,w 137,w 140],hints 0x1a74d96d8d3a694d39a6d3a6c34e⟩
]
def nb2 : Array Node := #[
⟨24,1,[w 577,w 140],hints 0x200400801⟩,
⟨24,2,[w 558,w 137,w 140],hints 0x1a74d29b2d39b74d39a6d3820b4e⟩,
⟨24,3,[w 222,w 137,w 140],hints 0x69cd69a74d99933266cb5a6b0d3a64b4e085326694d36b534e69cc99a6101ad36e9a6d7db203f69cd381f35f69134da734e⟩,
⟨25,3,[w 360,w 445,w 265],hints 0x99b61a66d8baad55ac5d86b17336ab4cd9a755a69d57b0d55eabd56aaf34ec34d3aaf336694d3b1734e69ccd9a755ec5d57⟩,
⟨26,3,[w 303,w 346,w 102],hints 0x7f9609fe5879cd39ac3d82b0eff2733fc80b39a02cecb053b2764e69d9016c14059d8ff202405b0f01602bfc80b3b2c3cec⟩,
⟨27,3,[w 355,w 348,w 101],hints 0x64716d91c5d81502a2ec5b8bac8e0532365b02996c178b70620bc0a82ecb62db2d82ec8d9732d8bacb996b2365b05e2ec17⟩,
⟨28,3,[w 373,w 323,w 365],hints 0xa5765695d96b0f61ecb595b2d4aec3d2ba5961e9658ab2b63ac5587b154b2cad2cb154ae96d2cb2d4b69652ba5962acb58a⟩,
⟨29,3,[w 287,w 317,w 251],hints 0x6451b59146e8130263746d8dcc8a04b2265b02596c178db0620bc0982ecb636b2d82ec899732d8dccb996b2265b05e37417⟩,
⟨30,3,[w 343,w 102,w 310],hints 0x9d161e7458aa91522c5587b153a2a44e89d952276550b0f542a8548aa13b2c3cecaa13a275cecb153b2764e89d9542c5550⟩,
⟨31,3,[w 417,w 311,w 247],hints 0x71b11dc6c4881903224447890e360638d725031c941388f06209c0c826e4a23b92826e35cbb92890e5dc938d72504e24413⟩,
⟨32,3,[w 451,w 285,w 104],hints 0x9556125558daf35e6c6d84b1b2aabccaa9575e655d7eb095fabf579afd2aec24abafd2aa554abb1b2ae55caa9575fac6d7e⟩,
⟨33,3,[w 316,w 279,w 276],hints 0x9af6766bd90b1d63ac859db1135ec74d79a767669d9eb1d63acf59db3d34ec74d39a735e69d9eb21642cf4d79ad34ec84d3⟩,
⟨34,3,[w 433,w 364,w 104],hints 0xa0d6268358daf75eec6d89b1b41abdd06a0f5ee83d7eb135fabf57bafd41ec4d07afd41a83507b1b41e83d06a0f5fac6d7e⟩,
⟨35,3,[w 296,w 341,w 472],hints 0x7ed175fb43686b0d61b45d862fda1abf67e5175f946086b0d63045d8c0fca1abf27e4fd9f946086d0da303f67e6fca1b3f2⟩,
⟨36,3,[w 281,w 395,w 295],hints 0x9355ca4d530a5f4be98572a5d26a97c9a9315ca4c575a5f4bebad72aeb26297c9893126a4c575a614c2bac9a93326298498⟩,
⟨37,3,[w 432,w 250,w 440],hints 0x9dd6567758fb1d63ac7d95b113bac74ee9d965676599b1d63accd95b333b2c74ec9d93ba76599b1f63ecccee9db3b2c7cec⟩,
⟨38,3,[w 330,w 374,w 437],hints 0x82b5e20ad7cad95b2be578af9056b641582f5b20bd6faf15c2b7d6cadf05ebc417adf0560c417af90620bc1582f5bebe56f⟩,
⟨39,2,[w 125,w 496,w 128],hints 0x1dfcc08deefe37cc0a3930202bbf⟩,
⟨39,1,[w 125,w 695],hints 0x200400801⟩,
⟨39,2,[w 726,w 125,w 128],hints 0x202cc098b015dfcc00a6efe8e3bf⟩,
⟨39,2,[w 125,w 128,w 725],hints 0x2603bf80aefe8e3bf80b4728e405⟩,
⟨39,1,[w 723,w 128],hints 0x200400801⟩,
⟨39,2,[w 720,w 125,w 128],hints 0x202cc0a3901637bbf77f0142b3bf⟩,
⟨39,3,[w 314,w 125,w 128],hints 0x80b02202cc598130262c0898b0166040577f1c1df8579813002ac708deefe603bf77f475df85480b0142951da38efe02bbf⟩,
⟨40,3,[w 286,w 319,w 104],hints 0x97f6165fd8daf55eac6d85b1b2febd4bf9815ea6057eb0b5fabf57aafd302c2cc0afd2fe5fcc0b1b302604bf9815fac6d7e⟩,
⟨41,3,[w 375,w 354,w 282],hints 0x84f17613c608a714e3045d8c109e29c2785114e144558bb15e2ac538ab0a22ec288ab09e14c288c10a61442785115630455⟩,
⟨42,3,[w 409,w 252,w 331],hints 0x64f0ed93c3e81d03a1f43b87cc9e0732765b03996c178770620bc0e82ecb61db2d82ec9d9732d87ccb996b2765b05e1f417⟩,
⟨43,3,[w 460,w 475,w 150],hints 0x92361648d52aa1542a9585a95246a84919196164658daa1542c6d85b1b232a848c9192464658daa554ac6c9191f232a948c⟩,
⟨44,3,[w 315,w 457,w 245],hints 0x72ee69cbc13666cce09b9a730e5d99b9765cccd97417734e6a0bb33664cb9cd32e65d04d9741772ee5e0bc1382ecb9cbb2e⟩,
⟨45,3,[w 464,w 461,w 469],hints 0x9a737269d659632c6b2cdc9b534e58cd39572c655d689b9372b44b19612ae6e4ab95759655d689a734eb4565ad12ae69cab⟩,
⟨46,3,[w 309,w 248,w 447],hints 0xa0b65682d97b0f61ecbd95b2f416c3d05a0d61e8358db2b63ac6d87b1b41acad06b1b41683d06b2f41e83505a0d636cbd8d⟩,
⟨47,3,[w 388,w 405,w 329],hints 0x7f9575fe5609752eab055dac0ff25d3fc80b2ea02cc0abb302604ba981016aec05980ff202405ac101602bfc80b302b04c0⟩
]
def nb3 : Array Node := #[
⟨48,3,[w 242,w 300,w 384],hints 0x9ff40e7fd9b9c9392cdd03a053fe724ff9c339270d9ca0740ece4e49c738681ce19c366e70d9c9ff3fece59bb393867fce1⟩,
⟨49,3,[w 442,w 243,w 305],hints 0x71f0edc7c3d81d03a1ec3b87ae3e0738f725039c941387706209c0e826e4a1db92826e3dcbb9287ae5dc938f72504e1ec13⟩,
⟨50,3,[w 318,w 302,w 307],hints 0x64747d91d2098d31a9051fa40c8e6332365d319974d3a3f34e69cc69a6cba8fb2e9a6c8d96b2ea40cb99732365d34e904d3⟩,
⟨51,3,[w 298,w 439,w 436],hints 0xa0f42e83da39bd37ad1d0ba1541e6f5079a737a69da4a1742ed24de9b734e85cd39a768e69da4a0f41ed25a3b4934e83cd3⟩,
⟨52,3,[w 450,w 335,w 321],hints 0x82b51e0ad4ea674cea7547a9d05699c1582f4ce0bd3da8f4fa9ed33a7b05ea3c17a7b0560c417a9d0620bc1582f4f6a753d⟩,
⟨53,3,[w 454,w 284,w 344],hints 0x89b14626da084708ed04518a113611c4d83108e0c5a28a3146d142384506228c188316820c5a289b136d15a0b4506226c18⟩,
⟨54,3,[w 347,w 299,w 101],hints 0x6b9171ae45d81702e2ec5c8bad7205b5c6c902db24178b90620bc0b82ed922e36482ed71b2b648bad95b235c6c905e2ec17⟩,
⟨55,3,[w 324,w 361,w 357],hints 0x6f4df9bd4156a4d4a0ab7e6fade9a937a69cd49a74176fcdfa0bb526a2d39bf34e69d055a74176f4dea0bc1582ed39bd34e⟩,
⟨56,4,[w 684,w 35,w 56,w 59,w 52],hints 0x1336a458b99b61ea458da9162e66d8d99b2aeabd489572ae764cd9572a655d8da9161ea458799b62e66d8b9552aa69cab⟩,
⟨56,4,[w 261,w 35,w 56,w 59,w 52],hints 0x1336a458b99b2aaa45879552aa66d8b95534ea85509a734a69cd3aa12a6554d3b0f522c3d48b17336c5ccdb1b2aa55cab⟩,
⟨56,4,[w 549,w 35,w 56,w 59,w 52],hints 0x161ea458ba912aaa458d9552aac6d8d95534ebf5489a734a69d8b9553b2554d3a9161ea458799b3365558d95563655cab⟩,
⟨56,4,[w 277,w 35,w 56,w 59,w 52],hints 0x1336a458799b2aaa458d9552aa66d8d9552aea855095734a66cab9552ae55d50b0f522c3d48b17336c6caab1b2aa69cab⟩,
⟨56,4,[w 635,w 35,w 56,w 59,w 52],hints 0x1336c5d8b99b2aac6d8d9552aa66d8d95553ea858799b5fa66d5095555e55550a9152266d8b99b62e5558d95563655cab⟩,
⟨56,4,[w 258,w 35,w 56,w 59,w 52],hints 0x1336a458b99b2aaa458d9552aa66d8d95553ea44ab95734e69cab9552ae55cd3b0f522c5ccdb17336c6caab1b2aaa84ab⟩,
⟨56,4,[w 35,w 102,w 56,w 59,w 52],hints 0x1336a458799b2aaa45879552aa66ab8b0f522c3d48b17336c6caa957542a84ab95734e69cab9552ae55cd39573b2764ab⟩,
⟨56,4,[w 35,w 56,w 59,w 719,w 52],hints 0x161ea4587a9161ea458ba9133666d87a91636a44aa95562ec6ab8957542a84abaa12ae55d5095734e69cab9a72ae55cd3⟩,
⟨56,4,[w 35,w 265,w 56,w 59,w 52],hints 0x1336a458b99b2aaa42b3955336c5caab0f522c5ccdb17336c6caa957542a84ab95734e69cab9552ae55cd395755eabcab⟩,
⟨56,4,[w 35,w 56,w 59,w 52,w 879],hints 0x1522a44cdb1762e66ccdb1762e66caa95561ec6ab3b17336c6ccd9a72ae55cd3957542a84ab95734e69cab9a72ae55cd3⟩,
⟨56,4,[w 35,w 56,w 104,w 59,w 52],hints 0x1336a42bab0f522c5ccd955522c6caa955336c6caa955636c6caa957542a84ab95734e69cab9575fabf4ab9552ae55cd3⟩,
⟨56,4,[w 35,w 56,w 59,w 52,w 706],hints 0x1522a44cd99b61ec5aba955636c6caa955636c6caa955636c6caa95734e69cab957542a84ab95734e69cab9552ae55cd3⟩,
⟨56,5,[w 35,w 56,w 59,w 52],hints 0x575336c3ccd57562ea45480e962ec3d8b0e7336a44cd5672aac3caa567636a45480e5636c3d8d0e32aaa44aa5712aac5caa57163666ccd0e1636c5d8d0df2aa66caa0dd2aea44ab0db542c3d5054d542a455054d2aec3cab0d92ae66cab0d734ec5cd353d34e66cd353d2aec5cab0d534e554aa0d32aec6cab5592ae554ab55934ec6cd3⟩,
⟨57,3,[w 598,w 110,w 112,w 127],hints 0x8a74d23945382d4d29fc1682d14e30c1682f4fa9ec1782f15e2b4178310620bc56⟩,
⟨57,4,[w 100,w 716,w 110,w 112,w 127],hints 0x114e9a46b8a705a9a53f82d05a29d918d74d235d348bb14e30c1682f4fa9ec1782f15e2b4178310620bc5682e1d957417⟩,
⟨57,4,[w 100,w 110,w 112,w 715,w 127],hints 0x10869a421a691769a4698bb14e29c61a6908630c1682d17630d9182f4fa9ec17a7b05e0bd3d82f15a2b4178ad05e0bc56⟩,
⟨57,4,[w 714,w 100,w 110,w 112,w 127],hints 0x114e9a46b8a71869a4218c318a30c5382f4fa9ec1782f15e2b4178ad05e0bc568434d210d348bb14e0b41682f15a0bc56⟩,
⟨57,3,[w 100,w 110,w 112,w 713],hints 0x8a714e34c5d82d4d230c1682d18a2ec1682f15a2b41782f15a2b4178310620bc56⟩,
⟨57,4,[w 563,w 100,w 110,w 112,w 127],hints 0x11769a4698bb05a9a53f82d18a2ec1682f4fa9ec1782f15a2b4178310620bc565634d03d5348a714e30c168ad05e2b417⟩,
⟨57,5,[w 100,w 110,w 112,w 127],hints 0x56314e35c53562ac69a534562ac635c6956314e9a45356305a10c165634fe9a5345634fe10d3f56305a9a4160f705a2ec160f318629c530f11862ec610ef05a29c1655d05e9a41755d4f635d3e55d4f69a53d55d05e35c1755d05e29c1755d15a2ec5755d15a29c5655d05e2ec1755d15a0b41855d05e30c1855d05e0b41755d15a30c56⟩,
⟨58,3,[w 712,w 86,w 88,w 79],hints 0x6133258fb0969733666b4b69cc2587b0f62534e69b12622c4989348624d2e69b12⟩,
⟨58,3,[w 711,w 91,w 88,w 79],hints 0x6133258fb0962534e69b12622c498934869733666b4b69cc2587b0f696c4a69b12⟩,
⟨58,4,[w 91,w 86,w 619,w 88,w 79],hints 0xc2664b1f6413266cb0969733666b4b69cc2587b0f6961f95934b62534e69b12622c49893486241f556b12624d2e69b12⟩,
⟨58,3,[w 710,w 86,w 88,w 79],hints 0x6913658fb4869733666b4b69cd39a5ccd62534e69b12622c4989348624d2e69b12⟩
]
def nb4 : Array Node := #[
⟨58,3,[w 91,w 709,w 88,w 79],hints 0x61f3658fb0f69733666b4b69cc3da5b0f62534e69b12622c49894d3624d2e69b12⟩,
⟨58,4,[w 91,w 86,w 88,w 79,w 708],hints 0x132664b09612c826cb1f564d2da588169733666b4b99ad2da5ccd55ac498908062534e69b129a6c49894d3624d2e69b12⟩,
⟨58,3,[w 446,w 416,w 91,w 86],hints 0x18934b9a6c4a66b4b99ad2e69b129a6c4984b4e61ec3d89311624d218fb09⟩,
⟨58,4,[w 446,w 91,w 86,w 88,w 79],hints 0x20e6ccc969733666b4b99ad2da5ccd62534e69b129a6c49894d3624d2e69b1264132584b09697335a5ccd62534d894d3⟩,
⟨58,4,[w 416,w 91,w 86,w 88,w 79],hints 0x20d9030969733666b4b69cc2587b0f62534e69b12622c4989348624d2e69b129933266cb0999ad2e66b4b9a6c4a69b12⟩,
⟨58,5,[w 91,w 86,w 88,w 79],hints 0x10ac259030910936664cc91053659031f0fec2664b09564d2e64b4b565335904cd56533664ccd564d2d9034b565335a3b4e564d2d84b09564d2da3b0f56533584b0f55ac4a64b1255b34dad4d355b34e64cd355ac49ad31255b34d84b1155ac49a3b1255ac4984b1255b34da3b4855ac4a66b1255b34da5b4b55b34e66cd355ac49a5b12⟩,
⟨59,2,[w 444,w 262,w 73],hints 0x65134e6632865b34e64b2d65ccb996cee⟩,
⟨59,3,[w 444,w 34,w 32,w 73],hints 0x81f34e65c0f65134e6532865103c43b2865b34e64b2d65b0620bb2d65ccb996c17⟩,
⟨59,3,[w 513,w 36,w 34,w 32],hints 0x65103e0d32865b0620bb2d65ccb996c179a703e65c0f9a6ca2653289a6cb664b2d⟩,
⟨59,3,[w 36,w 415,w 262,w 73],hints 0x1944d3996ca20d4d3a0906a6fb2865b34e64b2d65ccb996cee65a21e0cb2d⟩,
⟨59,4,[w 36,w 415,w 34,w 32,w 73],hints 0x103e69ccb81eca269cca650ca20788a11334d53cd366d03e0d32865b34e64b2d65b0620bb2d65ccb996c1765a22152b2d⟩,
⟨59,3,[w 853,w 34,w 32,w 73],hints 0x66d34e65b3683534e6541a66d06a0d4ee65b34d9fb2d65b0620bb2d65ccb996c17⟩,
⟨59,3,[w 707,w 36,w 34,w 32],hints 0x65103e0d32865b0620bb2d65ccb996c1799703e653289a6cb664b2d⟩,
⟨59,4,[w 36,w 34,w 32,w 262,w 73],hints 0x23669aa79a6cda69d0466d03e07c1a9a760e0d328650cda0d08a65b34e64b2d54acb59688c65b05e0bb2d82ecb596c17⟩,
⟨59,3,[w 36,w 34,w 32,w 672],hints 0x81f34e65c0f65134e6532865103e0d32865b34e64b2d65b0620bb2d65ccb996c17⟩,
⟨59,4,[w 988,w 36,w 34,w 32,w 73],hints 0x103e69ccb81f06a69d8383537e0d40f65b34e64b2d65b0620bb2d82ecb596c1711f34d53cd366d03d9432865b05d96c17⟩,
⟨59,3,[w 36,w 34,w 659,w 32],hints 0x9a703e65c0f65103e0d32865134e6532865b0620bb2d65b34e64b2d65ccb996c17⟩,
⟨59,4,[w 470,w 36,w 34,w 32,w 73],hints 0xcda69d0466cca269cca65137d9b32865b34e64b2d65b05e0bb2d65ccb996c1712334d53cd381f03e0d32882ecb60bb2d⟩,
⟨59,3,[w 36,w 34,w 32,w 476],hints 0x207c0f65106a0d32865106a0d32865b05e0bb2d65b05e0bb2d65ccb996c17⟩,
⟨59,4,[w 246,w 36,w 34,w 32],hints 0x19433665106a07c0f834cda0d32881eca196c0f65b05e6f41882f03e0bb2d9bccb60bb2865ccb72532e65aca196c17c9505e69cde9a623607c0f12737a65cd381f03ef42a799534d943289a763669ce765acb673d8d99334d96b2d⟩,
⟨59,3,[w 36,w 34,w 658,w 32],hints 0x19b40f66d03d9b40f66d03d9432865b0620bb2d82ecb596c1782ecb596c17⟩,
⟨59,4,[w 410,w 36,w 34,w 32],hints 0x19433665106a07c0f834cda0d32881eca196c0f65b05f29c1882f03e0bb2dca6cb60bb2865ccb66bb2e65aca196c179af05ef62a799734e07c0f9a735e6988d650ca04acd799534d943289a741a69ce765acb673d0699334d96b2d⟩,
⟨59,5,[w 36,w 34,w 32,w 73],hints 0x54f03c4b40f54f37a69cd354f37953ccb54f03e69c0f54eca04a32854f35e69cd354f35d53cca54eca269b28124ca19b32812106a07c0f11d0699b41a116ca207b2854acb673b2d54b41a69cd354b41a73cc954acb669b2d54acb607b2d54b05e6f41854b05e07c1754acb66f32d54b05d9432e54acb66bb2e54acb59432d54b05e6bc17⟩,
⟨60,4,[w 264,w 64,w 49,w 50,w 63],hints 0xc8a07333644e4a1dc0e724e5d91392644cb61dc0e65acb99732d71acb5c929f81d0ee0743b776c89ddb22826e4a0bb2d⟩,
⟨60,4,[w 64,w 49,w 657,w 50,w 63],hints 0xc8a0733364503a1dc0e876c8a1e32287903a09c13876e359132764ee49c940e82f05e1db2271ac89c7b2d65b04e0ba9f⟩,
⟨60,4,[w 656,w 64,w 49,w 50,w 63],hints 0xe360739a71ae4a09c13724e5dcbb92826cb61dc0e65acb996b8d65ae4a09b2d81d0ee0743b644c8a09b92826e4a0bb2d⟩,
⟨60,4,[w 243,w 64,w 49,w 50,w 63],hints 0xc8a07333644e4a09c13724eed9132764f03a0bc17876cb991417826e4a0bb9287703a1dc0e71ac89c941372504d96b2d⟩,
⟨60,4,[w 247,w 64,w 49,w 50,w 63],hints 0xc8a2039a644e4a09c13724e5d9132764ecb61dab965ccb996b8f65ae4a09b2d81d03a24322890c8a09b92826e4a0bb2d⟩,
⟨60,4,[w 64,w 49,w 50,w 63,w 498],hints 0x10ee0738d644c89c6b2281cccd9139282704dc939282704dc9397644c9d93b2d65b03a0bab9644e359138d826e4a0bb92⟩,
⟨60,4,[w 894,w 64,w 49,w 50,w 63],hints 0xc8a07333644e4a1dc0e724e5dc932265b05e0bb2d65ccb996c1765ae4a0bb2d81d0ee0743b71ac8a09b9282ecb60bb2d⟩,
⟨60,4,[w 252,w 64,w 49,w 50,w 63],hints 0xe360739a71b03a09c13876e5dc6c1365b05e0bb2d776cb596b8f65b05e0bb2d87703a1dc0e644c89c939265b05d96c17⟩,
⟨60,4,[w 64,w 251,w 49,w 50,w 63],hints 0xc8a20333644e4a1dab772ec8993b2781d03a373228dcc8a09b9265b05e0bb2d65ccb996b8f65ae4a0bb2d65b05e0bb2d⟩
]
def nb5 : Array Node := #[
⟨60,4,[w 64,w 49,w 50,w 63,w 655],hints 0x10ee0732271ae359132281ce699139272503a09ab771ac89c6b2265b05e0bb2d65b05e0bb2d65ccb996b8f65b05e0bb2d⟩,
⟨60,4,[w 654,w 64,w 49,w 50,w 63],hints 0x11021e40e72504e09b92826e49c941365b05e0bb2d82ecb596c1765ae4a0bb2d8770399132272504dc941365b05d96c17⟩,
⟨60,4,[w 245,w 64,w 49,w 50,w 63],hints 0x11021db2272504e09b9272ec8993b2765b05e0bb2d65ccb996b8f65ae4a0bb2d81d03a1e322826e4a09b9282ecb60bb2d⟩,
⟨60,5,[w 64,w 49,w 50,w 63],hints 0x146c8a1db221450f20740e58d0f21db3358cc8a0732256ee4a0739256f04e1dc1314304e07413140e4a1db9213f04dc6b9713ce4991322588e49c6b2758904d91327572cb60732d57305e1dc1713b05e07417138cb61db2d13705d9132e134cb5c6b2e596cb59132d59705dc6b8f53ecb609b2d53f05dc939213305e09c17130cb5c932d⟩,
⟨61,4,[w 653,w 47,w 51,w 58,w 53],hints 0x135ec3d7b9af632c6d8db2b6366bd8f9af3b2c3d959d93b283cd79d93aa7658db2b61ecad879af6426bd90a0d41a69cd3⟩,
⟨61,4,[w 242,w 47,w 51,w 58,w 53],hints 0x135ec3d7b9af41acad87a0d6426bcee9dd34ebf4de9a734ecccd69a73aa834d3b0f656c3d95b2135ec84d7b1b41a764d3⟩,
⟨61,4,[w 248,w 47,w 51,w 58,w 53],hints 0x1656c3d89b1341ac6d8da0d63683506b1b34ebf4de9a734ec84d69a73b26a4d3b2b61ecad879af35e8358da0d63683cd3⟩,
⟨61,4,[w 47,w 51,w 58,w 932,w 53],hints 0x1656c3d95b0f35ec3d7b9af6426bd06b1b6368358da0d41ac6d8d9af3ba77507b0f66683cd39a735e83cd6a0d41e83d8d⟩,
⟨61,4,[w 410,w 47,w 51,w 58,w 53],hints 0x135ec3d899af41ac6d8da0d6366bcee9dd5f6bf5879af6666bd7ea0d6368357eb2b61e6bd909af6428358da0d63669cd3⟩,
⟨61,4,[w 266,w 47,w 51,w 58,w 53],hints 0x135ec857b9af41ac6d8da0d6366bcee9dd5f6cacd39a741e6b4d39a73b26a4d3b0f61ec84d7b2135ec6d06b1b41abf4d3⟩,
⟨61,4,[w 102,w 47,w 51,w 58,w 53],hints 0x135ec3d7b9af41acad87a0cafe834d79a75fa6f4d39a741e6b4d39a73b2764d3b0f656c3d95b2135ec6d069d934e764d3⟩,
⟨61,4,[w 250,w 47,w 51,w 58,w 53],hints 0x1656c3d89b13632c6d8db2aafec858d9a75fa6f4d39a741e77cd39a73b26a4d3b2b61ecad879af35e83506b3334ecccd3⟩,
⟨61,4,[w 47,w 276,w 51,w 58,w 53],hints 0x135ec857b9af41acaabbb2135e774eeb0f61ec84d7b2135ec6d069a75fa6f4d39a741e6b4d39a73b26a4d39a767acf4d3⟩,
⟨61,4,[w 47,w 51,w 58,w 53,w 652],hints 0x1656c3cd7b216426bcd7b0f6266bd06a0d61ec6abbb1b35ec7cd79a73b2764d39a75fabf4d39a741e6b4d39a73b2764d3⟩,
⟨61,4,[w 935,w 47,w 51,w 58,w 53],hints 0xaf2c8587a0d636c6d06b1b41a8358d9a75fa6f4d39a741e83cd39a73b26a4d3b2b61e6bcd7a0d6368358da0f34e83cd3⟩,
⟨61,4,[w 104,w 47,w 51,w 58,w 53],hints 0xaf2cacd7a0d636c6d06b1b35e774ee9a75fabf4d39a741e6b4d39a73b26a4d3b0f61ec84d7b1b41ac6d06afd34ebf4d3⟩,
⟨61,5,[w 47,w 51,w 58,w 53],hints 0x16135ecacd715f642c3d87579642cad7b57935ec3cd757741ac3d06577636cad8d15d636c3d8d15b41acad06159636c858d15741a6bcd757f41ac84ee57f6366bcee15534ecacd31535fac3d7e54f5facacde54f34ec3cd359134e6bcd359141ec850715141e6bcd614f34ec84d314d34e834d314b3b2c6cec5953b2834d459534ec6cd3⟩,
⟨62,3,[w 240,w 419,w 198,w 231],hints 0x1f44a0ab6fa1faca0aaafd6b03e87e52ae55bf27e2fc9f94ab7e559dfa3f2⟩,
⟨62,3,[w 650,w 240,w 198,w 231],hints 0x2b4ca094f29df94ab956fca55bf27e52adfaca0acefd5f43e87e4fd1f94ab⟩,
⟨62,4,[w 240,w 387,w 198,w 231],hints 0x7cd56df356093d27ab055b97af9a4f3e67eb2e5fad6793d27ab3cb9940fd64f3f5167582b03f57ccf99fad607d02c9f33e87e5279f94abab72ae55c9e956fcaadbf2956f99f8bf2ac0fc9f93e67e52aeb04ab7e4fd5f94c0acf302603f57e8fcab3bf2⟩,
⟨63,3,[w 237,w 637,w 225,w 193],hints 0x193bd87a6c9dbb3d879edd993b7a64ef75f53d87d4f6193b2564edc996b2d⟩,
⟨63,3,[w 648,w 237,w 225,w 193],hints 0x193bd87a6c9d96bd87a2cb59732e65adc1bb3d879edd9bd3276ecc9dfb32d⟩,
⟨63,4,[w 237,w 244,w 225,w 193],hints 0x6470ed91c5d7b0f622ec3b7a6c8dec3236ed039bb3dd7b0f61eec0e79edd9ec3767badc1bd376646c8dbb37064ef7591b2765af9996c177b0f620bbe6798cb5ec32d82ec8d9732d6e0cb996b2365b05db837265a2d996c176ecdda0b8b57eccb5bb32d⟩,
⟨64,3,[w 189,w 470,w 188,w 238],hints 0x269cbc9772f207cbc99703e0ac1582f3025fc1797f05e0bcbf81f05e0bcbf⟩,
⟨64,3,[w 545,w 189,w 188,w 238],hints 0x20acbc98f0560bcc097f05e0c41882f2fe07cbc98f03e684159e105e07c17⟩,
⟨64,4,[w 189,w 188,w 378,w 238],hints 0x81f56e07cde9732e66f55b97903e5cc0f82b31e0acd09732e6684c79770565cc159a103e07c151730560ac0f82b3405c4d082f2e60bcbf98f3025fcb997f05e63c1797f03e07c179bd05e0bc0f82f2fe6f4bf97f0560ac179a105e0bc1582f2fe684bf⟩,
⟨65,4,[w 358,w 249,w 288,w 463],hints 0x646e3191d118f11e288b8c70cc8e3c3236ece31bb4918f11e248b8c8fadda3c376922dc1bd376646c8dbb37064f24591b2765b1e196c8b71923245c78916cb5c632d916c8d9732d6e0cb996b2365b22db837265b24596d166ecdda8b49191ecb5bb32d⟩,
⟨66,3,[w 647,w 186,w 170,w 194],hints 0x1cbb23650ca19732e65ae4196b92826cb607b23666c8e09b92826e4a0bb2d⟩,
⟨66,3,[w 267,w 186,w 170,w 194],hints 0x1cbb23650ca191b8e646e3a0c39282ee4991b8e646e39e0b9281ee4996b2d⟩,
⟨66,4,[w 186,w 170,w 194,w 263],hints 0x646cd991c5d81f03e2eb36666c8e07b2372503dc941366d04e09c0f826e499b392826e39cbb92646c8dc938e65104d91b2865b03d96c1717b05e0bc0f82ecb45e32d82ec8d9732d71ccb996b2365b05dc739065b04d96c17724e4a0bc1382ecb5c932d⟩,
⟨67,3,[w 645,w 174,w 176,w 173],hints 0x1fecc8ac0ff601cd39a100e02c05807342adcc89a8ff6b4bfdad300e68c03⟩,
⟨67,3,[w 552,w 174,w 176,w 173],hints 0x1fed6883cff601cd09a100e02c05807342644c89a8ff6b4bfd9a300e68403⟩
]
def nb6 : Array Node := #[
⟨67,4,[w 158,w 174,w 176,w 173],hints 0x7f956dfe56098f31eb055b83cff263bfc80531e014d0ab734e684c79a100aadc029a0ff202c02ac1016013fc805342b04d018156eadcd498f31e6a55b9902fe63cc89a903a075697f8ff2b4c0e7fb351fe3fdad30560acd480500a6a4158075a601403⟩,
⟨68,3,[w 171,w 644,w 166,w 148],hints 0x2b4cba97b2f6024baabb011fe40480b3026040598101602cc080901602cc0⟩,
⟨68,3,[w 419,w 171,w 166,w 148],hints 0x1fe4baab6ff202cc09810160140580b302024baab7012b0c04ae301602405⟩,
⟨68,4,[w 171,w 393,w 166,w 148],hints 0x7f956dfe5609732e6b055b97aff25cbfc80931e0256a9732e6b54c79750125cc04186ff1fe404ac1012023fc80830ab056180b2e602cc0ab7302604b9981016adc05980ff1fe405ac101602bfc80b302b04c098101202405ad501602c0480b302b54c0⟩,
⟨69,2,[w 382,w 468,w 132],hints 0x6e52ae52b726ed2ae51b766f4de9bb4ae⟩,
⟨69,3,[w 77,w 61,w 382,w 132],hints 0x1bb4ab946dd9f54ab83cfa9f93766e52ae52b726f4de9bb4ae6e4fa862b72⟩,
⟨69,3,[w 537,w 77,w 61,w 132],hints 0x1f94ab8cefc9b94ab94adc9b93f27d8dc9bb4ab946dd9f53766f4de9bb4ae⟩,
⟨69,2,[w 588,w 78,w 61],hints 0x6f4fca0737a6e4fca07372956de9b937a⟩,
⟨69,3,[w 78,w 77,w 61,w 516],hints 0x1f940e81cfc8643726e52adb93f27d8dc9bb37681cfca073f26e52bdb94a3⟩,
⟨69,3,[w 689,w 78,w 77,w 61],hints 0x1b93f27d8dc9bb3f27d4dd9bd37a6ed2be55bf2884fca55b7294adca51b76⟩,
⟨69,3,[w 78,w 61,w 468,w 132],hints 0x1b94ab94adc9f64ab884fb1f93726ed2ae51b766f4de9bb4ae6ecfb062b76⟩,
⟨69,3,[w 550,w 78,w 61,w 132],hints 0x1f94ab8ccfc9bb4ab946dd9bb3f27d4dd9b94ab94adc9f63726f4de9bb4ae⟩,
⟨69,2,[w 643,w 77,w 61],hints 0x6f4fca1db7a6ecfca1db76956de9bb37a⟩,
⟨69,3,[w 78,w 77,w 61,w 642],hints 0x1f943b876fc9b9372876fca1dbf219add9bb4ab6ecfc9f537695cdd9bb4a5⟩,
⟨69,3,[w 161,w 78,w 77,w 61],hints 0x1b93f27d8dc9bb3f27d4dd9bd37a6ed2ba55bf283cfca52b72956dda51b76⟩,
⟨69,3,[w 78,w 77,w 61,w 640],hints 0x1f93f26e52ae52b726e519a213726ed2ae51b766ed19e0f3766f4de9bb4ae⟩,
⟨69,3,[w 269,w 78,w 77,w 61],hints 0x1b93f27d8dc9bb3f27d4dd9bd37a6ed2ba0f3f2956dca52b72956dda51b76⟩,
⟨69,4,[w 78,w 77,w 61,w 132],hints 0x7e4345f95879572aec38d083cfca55bf26e433db94af9572ae578ce94adca55b726e50edb90cc7e4fc865c3b7d8dc9f93726ec329bb4ae9572ae570c9946dda55b766ed039bb0c77e4fc86340e7d4dd9f937695cdc9bd37695ede9bb3726ed2ba57cae⟩,
⟨70,4,[w 283,w 35,w 453,w 434],hints 0x99b58266d65a91522b2d60acb336a44cd9515225454dac1542a6d489632a2b04a8951336544cfacb34e67ccd9592a2b2ca895558255568a91522b4560ad12aaa44aa9555965556899b336b4565ad12aa66caaad12a255caa99f2ae554a89555a267cd1⟩,
⟨71,4,[w 428,w 371,w 148,w 473],hints 0x99b58266d65a91522b2d60acb336a44cd91d5224756aac1582b5548a7123ab048e91d3364756aacb596b54cd97d23ab2c8e9195224653eac14fa9f54892f232b048c919336464c0acb302604cd923232b2c8c91923a464d3ad534e69c8e91b232b548c⟩,
⟨72,4,[w 292,w 425,w 421,w 253],hints 0x64716991c5d7f4fea2ec5a7fec8dfd32365b02596c177f4fea0bc097f6cb5fd32d82ec8d91b2d8bacb596b2365b05e2ec1765cfe99740581301602bfa80acba04b2e80ac8d91b2e8bacb99732365d0162ec0580acb596b2e82ecb99732d65d0160bc05⟩,
⟨73,3,[w 639,w 179,w 172,w 199],hints 0x1d6323650ca196b2e65ce99973a999acba64b23672c8e66ba999aea669b2e⟩,
⟨73,3,[w 267,w 179,w 172,w 199],hints 0x1d6323650ca191ba5646e96693a99a6ea591ba5646e95e23a9992ea59732e⟩,
⟨73,4,[w 179,w 172,w 199,w 362],hints 0x646cfd91d209933269033f672c8e64b23753325d4ccd67f33666cc999aea59fba999ae95d63a9646c8dd4ba565133591b2865d325974d31af34e69cc99a6cb86b32e9a6c8d96b2e74acb99732365d34dd2ba665d335974d3752ea669ccd9a6cb9d4b2e⟩,
⟨74,3,[w 218,w 241,w 187,w 479],hints 0x1ec40e81cf61eebdd81cf62073d891905e0bbf87e4f61e63d891705e0bc8b⟩,
⟨74,3,[w 593,w 218,w 241,w 187],hints 0x2073d879ef61f93d8798f6245bdd7ecfda3c3d87bef623ebdd91905e45c17⟩,
⟨74,4,[w 218,w 241,w 187,w 408],hints 0x7b0f89ec5608f11e2b03e27bef623c3d87ba369eec918f11e2488d98faf763c3dd92303a073dd7b0f61eec0e79f245ec3d882f1e20bc8b7c523245c7891705df1417916f99f94177b0f620bbe679922dec3d891724645c177baf760bc917ed22deebf6⟩,
⟨75,3,[w 46,w 638,w 108,w 106],hints 0x291d4caa548e92550a9d49293526a4953a7cd3bad53e67cd14ad53e67c4f8⟩,
⟨75,3,[w 649,w 46,w 108,w 106],hints 0x291d4caa548e7c53ea133e27c517a113e292550a9d49293526a4953a7ccf8⟩,
⟨75,3,[w 46,w 90,w 682,w 106],hints 0x291d4caa548e92550a9d49293526a4953a7d53ca813ea7c4f8a11422b54fa⟩,
⟨75,3,[w 680,w 46,w 90,w 106],hints 0x292550a9d4927c53ea313e27c5079f33e291d4caa548e93526a4953a7d4f8⟩,
⟨75,3,[w 46,w 90,w 108,w 679],hints 0x291d4caa548e92550a9d49293526a4953a7c4f8a3148ea0523a13492b5524⟩
]
def nb7 : Array Node := #[
⟨75,3,[w 677,w 46,w 90,w 108],hints 0x293526a4953a7c5179f53e27c5079f33e2a6523aa548ea8524a9d4927dcf8⟩,
⟨75,2,[w 46,w 449,w 150],hints 0xa4d542a95269f1542954f89f149aac4f8⟩,
⟨75,3,[w 46,w 449,w 90,w 106],hints 0x2a8550a9c38a91d4caa548e935269f14fa8c4f89f141e7ccf89f148eac4f8⟩,
⟨75,2,[w 418,w 466,w 46],hints 0xa0d3e2834f8a0d3e2834f8a4d54291d26⟩,
⟨75,3,[w 466,w 46,w 90,w 106],hints 0x2930e4a4f49a7c53ea313e27c506a0d3e291d52a9948ea7526a0d3e2834f8⟩,
⟨75,3,[w 46,w 150,w 90,w 108],hints 0x293526a4838aa6523aa548ea85249f145e7d4f89f141e7ccf89f1532954f8⟩,
⟨75,3,[w 418,w 46,w 90,w 108],hints 0x2918e4a475427c5179f53e27c506a0d3e291d52a4753292524a0d3e2834f8⟩,
⟨75,4,[w 46,w 90,w 108,w 106],hints 0xa474a291d52a99532a9528aa548ea6523a495329254e1cf542a754ca9d49073524a9d48e935241cb49a92523a4953871d4e9f03867c53da994fa9e8e09f73e2a64f89f037e7c516a4745e8b0de9f53e291cf89f03767c506a4941e830dc9f33e2924f8⟩,
⟨76,3,[w 236,w 676,w 209,w 229],hints 0x20ac028090129a40283f00a9ec1780501602c1680b05e9f40580b4fa9f405⟩,
⟨76,3,[w 399,w 236,w 209,w 229],hints 0x20ac0282b00a0140580b05a02d3ea7d0160ac0282b00a0bc178590169a405⟩,
⟨76,4,[w 236,w 209,w 229,w 404],hints 0x8050860154ea694d2a742180f00a9a40282f4d20bd3d1d54f69ed34a7b05c74c17a7b0560ac1780500a0bc158094f60140480b4d202d3e8434fa9f534a7d01610c05a7d00a0140582b01602c0280b4fa0ac1680b4f602d3e82f05e9f53da7d0160bc05⟩,
⟨77,3,[w 203,w 105,w 228,w 624],hints 0x2184307b10fe1fbd87b10fe1fbd8ad30d21a3f98710d21a5687e4f61ebbd8⟩,
⟨77,3,[w 609,w 203,w 105,w 228],hints 0x1ec4307bcf621ac358695a1f93d87aef6222c30ab2f61f1bd8ad30d2b4434⟩,
⟨77,4,[w 203,w 105,w 228,w 291],hints 0x8603b6185a0ab3566d00ec88b0c2acc307b0f91ec5a2ab3566d13e47c6f62acbd87b1681ec43f8610c21fda07bcf62183d88695661a5687c95a6b4559ad10d1f2434ad10c21ac34b410d61a4308695a2d0568868fbdf958d7b0f62c6bef7af0d1ec3d8⟩,
⟨78,3,[w 675,w 184,w 201,w 227],hints 0x1cbb23650ca19732e65ae4196b92b16cb6c0323680c8ec5b92b16e4ac6b2d⟩,
⟨78,3,[w 267,w 184,w 201,w 227],hints 0x1cbb23650ca191b8e646e3ac7392b1ae4991b8e646e39e3392b00e4996b2d⟩,
⟨78,4,[w 184,w 201,w 227,w 327],hints 0x646d0991da0b01602d0342680c8ec0323725601c958b68562ec5d80b16e49a1392b16e39cbb92646c8dc938e65162d91b2865b60196d8d1e1636c6d80b1acb477b2db1ac8d9732d71ccb996b2365b635c739065b62d96d8d724e4ac6d8bb1acb5c932d⟩,
⟨79,3,[w 168,w 512,w 221,w 190],hints 0x20b3ff7fcffd943ff820ca196b2d65d01602b2e80acb997405650cb997405⟩,
⟨79,3,[w 843,w 168,w 221,w 190],hints 0x196bff81ccb59740580acb996b2e65d015943ff81cca20bb2d854cb99432e⟩,
⟨79,4,[w 168,w 221,w 255,w 190],hints 0x6510ed9441a7f8ff20d43b7feca1fe32865b03996c177f8ff20bc0e7fccb5fe32d82eca19432d1e6cb596b2865b05c7941765cff19740581d01602bfc80acba0732e80aca19432e834cb99732865d0160d40580acb596b2e82ecb99732d65d0160bc05⟩,
⟨80,3,[w 224,w 226,w 217,w 674],hints 0x1bd3a9752de996b2d752de9d4b7a7aecb99739a65cde9bb32e664cb9973d8⟩,
⟨80,3,[w 673,w 224,w 226,w 217],hints 0x196b7a6eecb59737a6eccb996b2e65cf61e9b7a6f8de9d732d7b0cb9ec32e⟩,
⟨80,4,[w 224,w 226,w 217,w 272],hints 0x6f4df9bd4137a6f4e09b7e6f8de9e9b7a65a3d996c177a6f4e0b8f575ccb5e9b2d65aea596c176f4dea0bba96eecb5bd32d65cf4d973d86fcf61ec3d37b0cb9bf32e65ce49974056f4dea02b926eccb9bd32e7b0cb596b2e82ecb99732d65cf620bbd8⟩,
⟨81,3,[w 146,w 660,w 181,w 151],hints 0x191c7873cc8d9748c918cb996b2e65d231d24788f91f1b8b2364cc99bbb2e⟩,
⟨81,3,[w 992,w 146,w 181,w 151],hints 0x191c7873cc8dbbc78746dddbd3236eec8d9748c918cb996b2e65cdc647b2e⟩,
⟨81,3,[w 214,w 146,w 151,w 583],hints 0x23c3236f4c8d933266ef241c237765acb99737165d2319c32e65cdde47b2e⟩,
⟨81,3,[w 968,w 214,w 146,w 151],hints 0x1bbc788f8ddd9748c918cb99737791ecb9c3323646de99332665ccb597371⟩,
⟨81,4,[w 214,w 146,w 181,w 151],hints 0x646e31918fb8f11e07d38c70cc8e3c3236eee31bbc908f11e24838c8f8dde3c377920dc1bd377646c8dbbb7064d24191b2665d1e19748c71923246478918cb9c632e918c8d96b2e6e0cb99732365d231b837165d241970f96eeddc7c49091ecb9bbb2e⟩,
⟨82,3,[w 402,w 219,w 200,w 195],hints 0x1f93b8836fc997520762cb9973f2a98cba11bb8a46fcaa5bf2a40cba91b2e⟩,
⟨82,3,[w 671,w 219,w 200,w 195],hints 0x1f954883afc99752676acb9973f2a98cb9dc3b8a46fcaa43f2aa4cba91b2e⟩,
⟨82,4,[w 367,w 219,w 200,w 195],hints 0x7e508df954867ecfea44237eefc99fbf265ccfd975208474829033f672cba11b2e65d655975a07e4fcad0595a98cb9f932e1fd08e11d2367ecfe91c237703f59fbb8a4703a0c5527e4fcaa940e7d548df93f2aa4e95d652365ccba91ba564f5499732e⟩,
⟨83,3,[w 230,w 670,w 232,w 182],hints 0x20ac028090125ec0283900a5fc1780501602c1680b05e6040580b30260405⟩
]
def nb8 : Array Node := #[
⟨83,3,[w 399,w 230,w 232,w 182],hints 0x20ac0282b00a0140580b05a02cc09810160ac0282b00a0bc178570165ec05⟩,
⟨83,4,[w 230,w 232,w 182,w 363],hints 0x80507a014d097b2f66841e80d00a5ec0282f2f60bcbf2032fe5fcbd97f05c8041797f0560ac1780500a0bc158092fe0140480b2f602cc083d302604bd9810160f40598100a0140582b01602c0280b3020ac1680b2fe02cc082f05e604bf9810160bc05⟩,
⟨84,3,[w 669,w 233,w 139,w 149],hints 0x1b9c94766dcdbbd1376cdddbd37a6ef30a4648c916dce49373916dde48377⟩,
⟨84,3,[w 668,w 233,w 139,w 149],hints 0x1b9c8c902dcdbbc8c8fcdddbd37a6ef309dd48c916dce8b373916dde5fb77⟩,
⟨84,3,[w 207,w 667,w 139,w 149],hints 0x1c647e903205bac7e714dd5bd37a91923245bba91745a60c8b752dd5bbb77⟩,
⟨84,3,[w 827,w 207,w 139,w 149],hints 0x1bd47e706dea4648c916ee9d637a6e6de9bac7ea26dd66137a6eedddd4b75⟩,
⟨84,4,[w 207,w 233,w 139,w 149],hints 0x6e2e31b8c948f11e24a38c902dc63c3716eb2edbad138f11e289cbb8fcdd63c37520cdc5bd375928de9bab716ea4164a4c22091e24648b71923245c7891640dc63ba916e99d35166e2dc68b3a66e722db8b73916ea5d4cbf6eadd65fba96ef22dbab77⟩,
⟨85,3,[w 205,w 235,w 105,w 665],hints 0x1ec3e67ccf629332364711591bd87a6c8d96b2d7ccf61f33d8646ce991d21⟩,
⟨85,3,[w 402,w 205,w 235,w 105],hints 0x191bd87a6c8d96bd8798cb59732e65b4828f3d87c2f6293323a40c8dfcb2d⟩,
⟨85,4,[w 205,w 235,w 105,w 385],hints 0x7b0f91ec587a3d47ac3be47c2f628f3d864747991d207c949a9051e676c8df23236470ed91da07b0f62d043b7a6c8dec32365a42596d8da3d47ac69087f2cb68f32d65af9996d8d7b0f62c6be6798cb5ec32db1ac8d9732da40cb996b2365b63690521⟩,
⟨86,3,[w 838,w 180,w 175,w 239],hints 0x20b3fc7fcffa0240580b03e02c1797f0165dbfc80cff25fc1797f05e60405⟩,
⟨86,3,[w 664,w 180,w 175,w 239],hints 0x20b3fc7fcff9fe40e7f903a5fc1798105dfe40e7f903a16c1797705e02c05⟩,
⟨86,4,[w 180,w 175,w 239,w 406],hints 0x7f9021fe5609772eeb040880cff25dbfc82f2ee0bcbf8112fe5fcbb97f05e0441797f03a0b4177f8ff20bc0e7fd2fdfe3fe80b2ee02cc0219302604bb98101485c05980ff20240581d01602bfc80b3020740f80b2fe02cc082f05e604bf9810160bc05⟩,
⟨87,3,[w 211,w 663,w 191,w 204],hints 0x193d50a8ac9dbb550a86dd993b7a64f54aaa550aa954193b2564edc996b2d⟩,
⟨87,3,[w 494,w 211,w 191,w 204],hints 0x193d50a8ac9d96d50a88cb59732e65adc1bb550a86dd9bd3276ecc9eac32d⟩,
⟨87,4,[w 211,w 400,w 191,w 204],hints 0x64764d91da0aa1542d0593a8ac8ea83236ed5fdbb552aa1542a957fa86ddaa8376aa4dc1bd376646c8dbb37064f54991b2765b54d96d8daa1542c6d53a84cb6a832db1ac8d9732d6e0cb996b2365b635b837265a43d96d8d6ecddac690eab0cb5bb32d⟩,
⟨88,4,[w 14,w 8,w 661,w 12,w 11],hints 0x650f29e9b286eaf29e8375650de9944137d6f29f5bca650c999437265acb5bbb777aef61ec40f650c9d9437165ccb9bb3767b0fd9ecbd8⟩,
⟨88,5,[w 980,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650f99e53e6794c8db83236e4ea5bab776eef5dec3d881cc8db83236e2e49bab766ecf620bbd97ccf29f33ca646dc191b705b2dd488b7565acb59732e⟩,
⟨88,4,[w 14,w 8,w 681,w 13,w 12],hints 0x6f4c8d94328794c8de9b23794dd5e8375646cb596b7265add5bbb2d65af29e632d646cb99737165cdd5bb32e65cf61e532e65acb9973d9⟩,
⟨88,5,[w 14,w 8,w 717,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650f296e3ca226c8db83236e0e49bab926eacb5e53cc65ac8d96b2d6e0cb5baba965b05d96b2e7e4f299732365ccb9b832e6eae49973d865ccb5973d9⟩,
⟨88,5,[w 902,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650f99e53e6794c8db83236e4ea5bab776eecb9f93ca65cc8d9732e6e0cb9bab9265ccb197417794f99e53e671cc8dc7323724dd5c937565acb5ec32e⟩,
⟨88,5,[w 796,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650cb5e53cc65ac8d96b2d6e0cb5baba965af5dec3d881cc8db83236e2e49bab766eccb196bd881cf2a073ca74ac8dd2b23752dd5d4b7582ecb59732e⟩,
⟨88,5,[w 510,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53fc6eade991b75646cb5e53cc65ac8d96b2d6e4cb5bab7765af2a02bca81ec8db83236e2e4602b7565b05d96c05794ff1e53fc646dc191b70724dd596c1765b05d9732e⟩,
⟨88,5,[w 244,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646e49e53d0724dc191b28650cb5e53cc65ac8d96b2d6e4cb5c941765acb9ec3d865cc8d9732e6e0e45c932e65acb9973d881cf2a073ca6e0c8db83236eadd60bb2d82ecb602b2e⟩,
⟨88,5,[w 322,w 14,w 8,w 13,w 12,w 11],hints 0xc8e0737e646dd609c136eade991b28650cb60bc1765ac8d96b2d6e4cb5bab7765af5dec40e646dc191b70724dd5c937565afc996bd8794f2991b70646dc1c9375724dd596c1765b05d9732e⟩,
⟨88,5,[w 263,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650cb5e53cc65ac8d96b2d6e4cb5bab7765af5de532e646cb99737165cdd5bb32e65acb99741781cf2a2eb238bac8e09b75826dd60bb2d82ecb5ec32e⟩,
⟨88,4,[w 8,w 794,w 13,w 12,w 11],hints 0x646f29e9b236eaf29e83756f4c8d9432865cf61ec32e646cb99737165cdd5bb32e65af29e632d646cb596b7065add5bbb2d65ccb5973d8⟩,
⟨88,5,[w 14,w 793,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b75646cb5e53cc65ac8d96b2d6e0cb5bab7781cf2a073ca74ac8dd2b23752dd60bb2d65cf61ec32e646cb99737165cdd5bb32e65acb9973d865cb648db2e⟩,
⟨88,4,[w 14,w 8,w 13,w 792,w 11],hints 0x646f4dbf323752f4de83a96f4c8d943287d8f4de63d365acb591b7275305dbbb7765cf61ec32e646cb99737165cea5eeb2e7b0cb9973d8⟩,
⟨88,5,[w 14,w 8,w 13,w 891,w 12,w 11],hints 0xc8de53d3646f99e53e6794c8d74b2323aea5e53eb752dc191b28650dd5babe6794f99e53236e0c8db932d65aea60bb7765cf61ec32e646cb9973717b0cb9973d865cea602b2e7b0cb9973d8⟩,
⟨88,5,[w 615,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b75646f99e53e6794c8db83236e4e9e0bb7565cf61ec32e646cb99737165cdd5bb32e7b0cb9973d87ccf29f33ca646dc191b70752dd596b2d65cf61973d8⟩,
⟨88,5,[w 927,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646ea5e53eb752dc191b28650cb5e53cc65ac8d96b2d6e0e9dd4b2d65cf61ec32e646cb99737165cea602b2e65acb9973d87f8f29fe3ca6e0c8db83236eadd60bb2d80acba02b2e⟩
]
def nb9 : Array Node := #[
⟨88,4,[w 14,w 8,w 13,w 12,w 791],hints 0x646c8de9b706eaea5d4b756f4de9bac1365acb5e63cc75cdc1b9372752dd5d4b757aecb99740f71ccb99737165cdd5bb32e7b0cb9973d8⟩,
⟨88,5,[w 14,w 790,w 8,w 13,w 12,w 11],hints 0xdc1e53d36e0dd5e53d06eade9bd375826f99e53cc79905db8372752dd5d4b755d4f2890bca646c8dd4b75752dd596b2d65cf61ec32e71ccb99737165cdd5bb32e7b0cb9973d87b0cb9973d8⟩,
⟨88,4,[w 14,w 8,w 579,w 12,w 11],hints 0x646f41e9b236eaf41f5b756f4c8d9432865af41e632d64ccb596b7265add5bbb2d65cf61ec32e646cb9973a665cdd5bb32e65acb9973d8⟩,
⟨88,5,[w 14,w 8,w 13,w 12,w 587,w 11],hints 0xf99e53e6794c8de543b646dc191b75794f41baae96eadd491ba5646ca19432d794f9996c1765ac8d96b7265add5bbb2d65cf61ec32e7b0cb9973d8646cb9973a665cdd5bb32e65acb9973d8⟩,
⟨88,5,[w 831,w 14,w 8,w 13,w 12,w 11],hints 0xdc1e53d36e0dd5e53d06eade9bd375826cb5e53e665ac8596b7065add5bbb2d65cf61ec32e71ccb99737165cdd5bb32e65acb9973d87ccf29f33ca646c8e09b75826dd60bb2d7e4cb9f932e⟩,
⟨88,5,[w 789,w 14,w 8,w 13,w 12,w 11],hints 0xc8de543b646dd5e53d06eae9591b28650f99e53cc798c8591c17752dd5d4b7565cf61ec32e646cb9973a665cdd5bb32e7b0cb9973d8876f2a1dbca6e0c8dbaba96eaea596b2d880cba2032e⟩,
⟨88,4,[w 14,w 8,w 13,w 896,w 11],hints 0x646f29e9b236eaf29e83756f4c8d9432865af29e632d646cb596b7265add5bbb2d65cf61ec32e646cb99737165cdd5bb32e65acb9973d8⟩,
⟨88,5,[w 14,w 641,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650cb5e53cc646cb596b7265add5bbb2d7ccf297532324ec8e09b75826dd60bb2d65cf61ec32e646cb99737165cdd5bb32e65acb9973d865cfc9f932e⟩,
⟨88,4,[w 788,w 8,w 13,w 12,w 11],hints 0x646f99cd3236ecf99f5b766f4c8d943287cd05de63cc646dc591b72752dd9bbb7765cf61ec32e646cb99737165cdd9eeb2e65acb9973d8⟩,
⟨88,5,[w 14,w 8,w 13,w 12,w 11,w 787],hints 0xf29e5370646c8db83237cd17591b75752ea5bab757ccfadbab7a646ca19432d65af9a0bbcc646dc191b70752dd5d4b755b8cb99712965cf61ec32e646cb99737165cdd5bb32e7b0cb9973d8⟩,
⟨88,5,[w 342,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06eade991b28650f960bbca646dc191b70752dd5d4b7565cf61ec32e646cb99737165cdd5bb32e7b0cb9973d87ccf2991b70646dc1d4b75752dd596b2d65cf61973d8⟩,
⟨88,5,[w 718,w 14,w 8,w 13,w 12,w 11],hints 0xc8df345d646dd5f33eb6eade991b28650f95f332d646cb596b7265add5bbb2d65cf61ec32e646cb99737165cdd5bb32e65acb9973d8794f2a2eb238bac8e2f3758bcdd60bb2d7b0cb9ec32e⟩,
⟨88,5,[w 632,w 14,w 8,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53fc6eade9bab2365af29e632d646cb596c1765add5bbb2d65cf61ec32e646cb9973d865cdd5bb32e65acb9973d87f8f29fe3ca6e0c8e09b7582ecb60bb2d80acba02b2e⟩,
⟨88,5,[w 255,w 14,w 8,w 13,w 12,w 11],hints 0xdc1e537e6e0ff1e53d07a0de9b841365af29e632d74acb596b7265b05e0bb2d65cf61ec32e71ccb99737165d015eeb2e65acb9973d8876f2a1dbca646c8dbab7565b05d96c1765cf61973d8⟩,
⟨88,5,[w 14,w 8,w 253,w 13,w 12,w 11],hints 0xc8de53d3646dd5e53d06f4c8d943287f8f2a2eb238bac8e09b7565af29e632d646cb596b7265add5bbb2d65b05e0bb2d65cf61ec32e646cb99737165cdd5bb32e65d01602b2e65acb9973d8⟩,
⟨88,5,[w 14,w 8,w 13,w 12,w 11,w 774],hints 0xf29e53236e0dc191b237f8df991b756eaff209bd06e0c8db832365b05e0bb2d65aff1ff32d646cb596b7265b05e0bb2d65cf61ec32e65cf61ec32e646cb99737165d015eeb2e65acb9973d8⟩,
⟨88,5,[w 256,w 14,w 8,w 13,w 12,w 11],hints 0x10e62ebca6eaf29e8375826dd5bac1365af29e632d82ecb596c1765add5bbb2d65cf61ec32e7b0cb9973d865cdd5bb32e65acb9973d8876f2991b236eb04dbac1365b05d96c1765cf61973d8⟩,
⟨88,5,[w 272,w 14,w 8,w 13,w 12,w 11],hints 0x10e61db236eb04e09b756f4c8d9432865b05e0bb2d646cb596b7265add5bbb2d65cf61ec32e646cb99737165cdd5bb32e65acb9973d8794f2a2eb23826dd609b7582ecb60bb2d7b0cb9ec32e⟩,
⟨88,6,[w 14,w 8,w 13,w 12,w 11],hints 0x264c8e1db23263175e53ca5d51761dbd35d4c8de53235c4dd5fe3755c504de53ca26104dfe3d025edd5e537525d04db837a25add591b235d2dd5b83285d304d91b28258cb5f332d25705de53ca25505df33cc250cb5e532d24d05d91b2324acb5b832d248cb591b2d24505db8372240cb5d4b2d23f05dbab7523d05dd4b77238cb5bab2d234cb9e532e232f62073d85b8f61e53d85b8cba0732e5acf6191b235accb9b832e5accb991b2e5acf61b8371230cb9c932e22f015bab755b3015c93765b2cb9bab2e22cf6196b2d22acba0bb2e228cb996b2e224f620bbd8⟩,
⟨89,5,[w 784,w 118,w 136,w 138,w 114,w 126],hints 0xff25ccbd7f90565ccc782aff20abfcac505e5fcbf82f039fe3fe7fd0560bc1797f2e6604c0ab8ff2073fc81d3020ac1697f05e6041798f2e663cb97f9039fe40e8050096ec1753905e02c05⟩,
⟨89,5,[w 781,w 118,w 136,w 138,w 114,w 126],hints 0xff2b041e7f900a684d0804ff2014029a105e5fcbf82f039fe3fe7fd05601404809016add5c7f901602c0f80501602c1680b05e5fc059732e56d3fc580ff2684029a100a5fc1797f05e60405⟩,
⟨89,5,[w 118,w 780,w 136,w 138,w 114,w 126],hints 0xff25cd5b7f900a5ccbb804ff2014029a12e65fcbf9932fdfe3fe82b00a0ac02ab72e6adcb981cff20ac0282b00a0bc1780b302604057f901602cc080501602c1680b3026040580ab6951405⟩,
⟨89,5,[w 118,w 779,w 136,w 138,w 114,w 126],hints 0xff263d607f900a684d0804ff2014029a105e63cc981cff1ff3fe82b00a024049732e6b03fcac0ff16f40256900a5fc1780b302604057f901602c0f80501602c1680b05e6040580b30260405⟩,
⟨89,5,[w 118,w 136,w 778,w 138,w 114,w 126],hints 0x156e5ccbd97b31e5ccbb977342b04dd5db2e5614b97f8ff20140282f2fe5fc1797f05e0bcbf97f05e0bcbf97f05e0bcbf80b3026040598101602cc098101602cc098101602cc080b05e60405⟩,
⟨89,6,[w 118,w 136,w 138,w 114,w 126],hints 0x580ff2adbfc5855825ccb95db582adcbd5daff25cbfc56900a63c025853425ccb95e134263cbb5e100a5cc02569341fe3fc58100ab0402569009fe402271342b04d053905e5cc175692fe63cbf5392fe5ccbf26f05e63c175392fe0740e54505dfe3fc53905e073fe26d2fdfe3fe5392fe0ac1556905e014025bd05e0ac045bd2fe014045450165cc05581302adcc05453025ccc026b016adc05545301fe3fc581016074055b5015fe4055b53020740f539302014025390160ac05545016014052693020ac165450165fc055393020bc175bb3025fcc05bb0160bc05⟩,
⟨90,3,[w 84,w 271,w 25,w 9],hints 0x6f4c8d943288f0c8dd93238f0dde3f377656cb99737365cdde47b2e65d23245b2e⟩,
⟨90,4,[w 115,w 84,w 25,w 9,w 16],hints 0x191c7873cc8dbb4788fcdd9bd323650ca196c8b916cb595b2d65adcd96b7691ecb49d4787751e1d2b236e4c8dd4b766eeddd9732e⟩,
⟨90,3,[w 84,w 17,w 777,w 16],hints 0x19447e73aca23f3a48fcee99437a650dea40c8c918e919732e650dea45c8c⟩,
⟨90,4,[w 84,w 17,w 776,w 9,w 16],hints 0x6511f9cf3286ed44e3f376650de99413c8fce923f3ba650dc594372752dd9bbb778fd1f63f3a4650c9d9437165ccba47c8f⟩,
⟨90,4,[w 874,w 84,w 17,w 9,w 16],hints 0x6511f9cf3288fce923f3ba650dc59437265d2324632e650cb99737165acb9bb47e742dd9bd3286ecca1bb3a96eedde48b2e⟩,
⟨90,4,[w 84,w 259,w 25,w 9,w 16],hints 0x191d11764c8dbbd1376cdddbd323650ca23c478a22c8e8bb23a26dde8bb7765d2324632e656cb99737365cdde48b2e65d2324632e⟩,
⟨90,3,[w 17,w 585,w 9,w 16],hints 0x6511f9d232865d2324632e650cb99748c8fd3ea3f3c56513e99437365ccb597377⟩
]
def nb10 : Array Node := #[
⟨90,4,[w 84,w 17,w 103,w 9,w 16],hints 0x6511f9d23286ed1f9d0b766f4ca23f3a48fcee994517651835d4b766eeddd9748c918cb99432e65d23197376280cb996b2e⟩,
⟨90,4,[w 275,w 84,w 17,w 9,w 16],hints 0x6f51f9ceb7a8fce923f3ba756de9b937a65d2324632e778cb99737a65acb9bb47ea26dd9943286eedddd4b7665d23197376⟩,
⟨90,5,[w 84,w 17,w 25,w 9,w 16],hints 0x191ba46474463c478a22e91cf3238f0c8dbb4bb6ed44e3c478a272ee3f3768f0dd8a13716f4dd991b236ecdc594141646ca1504788f145dd23a4a2f1e23c13f748ee95032364745db8b71a2ec8d91e0d6e2dc9503a975345dbb376a2eea5bbe0f6ecddd9747865d231d248c9191e24632e748cba46323646cb9b8b2e65cc8d9748c6e2dc59713e65d301bb3769804f648b2e6eccb95013b65acba8bb2e⟩,
⟨90,5,[w 84,w 28,w 17,w 25,w 9,w 16],hints 0xc8e3c386646dd63c47e6eade991b286511e1c6478774c8db83236e4ea5bab776ef1e1c6478748c8db83236e2e49bab766ec4ee8b5178f0e323c38c646dc191b705b6dd555b7565acb59732e⟩,
⟨90,4,[w 115,w 17,w 25,w 9,w 775],hints 0x646e95d2b236ecea5d4b766f4c8d9432865b22e45b2d656cb596b7365add9d4b2d65ccb9d2b2374ac8dd4b76752dd9dd32d⟩,
⟨90,4,[w 115,w 271,w 17,w 25,w 9],hints 0x6f4c8d94328656cb596b7365add9d4b2d8f0c8dcf3238f0dda3f376916cb645b2d74ccb99732365cdd9d4b2e274cba4632e⟩,
⟨90,4,[w 115,w 17,w 103,w 9,w 16],hints 0x6511f9d23286ed1f9d0b766f4ca196c8b916cb595b2d65b22d96b76752cb59748c918cba4632e65cca197376752cba8bb2e⟩,
⟨90,4,[w 275,w 115,w 17,w 9,w 16],hints 0x6f51f9ceb7a65b22e45b2d74acb596b7a65d2324632e74ccb99737aa2ecb9bb47ea26dd99432865aea596b7665cea597376⟩,
⟨90,5,[w 115,w 17,w 25,w 9,w 16],hints 0x191ba46474463c478a22e91cf3238f0c8dbb4bb6ed44e3c478a272ee3f3768f0dd8a43716f4dd991b236ecdc594147646ca196c7865b22dd248b9171e245b2d748cb645b23656cb5b8b2d65ac8d96c8b6e2dcd96ba965b2fdbb37697eea5d4b2d6eccb59714665d2323c48c9185164632e8f0cba463a574ccb991b2e65ce959748c646c8d973a965d301bb376980ea5d4b2e6eccb95013ba2ecb996b2e⟩,
⟨90,4,[w 28,w 271,w 17,w 25,w 9],hints 0x6f4c8d94328646cb596b7265add5bbb2d8f0c8dc33238f0dd63f375916cb645b2d646cb99737165cdd5bb32e65acb99713a65d2323c32e⟩,
⟨90,5,[w 115,w 28,w 17,w 25,w 9,w 16],hints 0xc8e3c386646dd63c47e6eade991b28650cb645c8b65ac8d96b2d6e0cb5baba965b1e1c6478748c8db83236e2e49bab766eccb19693b2951e15847874ac8dd2b23752dd5d4b75a2ccb59732e⟩,
⟨90,5,[w 249,w 28,w 17,w 25,w 9,w 16],hints 0xc8e3c386646e4a3c47e724dc191b28650cb645c8b65ac8d96b2d6e4cb5c949065acba4648c65cc8d9732e6e0e45c932e65acb9975167191e1c64786e0c8db83236eadd68b32da2ccb66032e⟩,
⟨90,5,[w 139,w 28,w 17,w 25,w 9,w 16],hints 0xc8e3c39f646dd63c47e6eae3991b28650cb645c8b65ac8d96b2d720cb5bab7765b1e24648c718c8991c8c724dd5c937565b23196d167191e1c64786e0c8dbab926eae4a8b32da2ccb59732e⟩,
⟨90,5,[w 322,w 28,w 17,w 25,w 9,w 16],hints 0xc8e88b86646dd689b8a6eade991b28650cb645c8b65ac8d96b2d6e4cb5bab7765b1de4638c646dc191b70724dd5c937565b23196d178f11e191b70646dc1c9375724dd596c8b65b22d9732e⟩,
⟨90,5,[w 819,w 28,w 17,w 25,w 9,w 16],hints 0xc8e3c39f646dd63c47e6eade991b28650cb645c8b65ac8d96b2d6e4cb5bab7765b1de3c32e646cb99737165cdd5bb32e65acb9975167191e288b23a22c8e89b75a26dd68b32da2ccb64632e⟩,
⟨90,5,[w 28,w 259,w 17,w 25,w 9,w 16],hints 0xc8e88b86646dd689b8a6eade991b28650cb5c633d646cb596b7265add5bbb2d8f11e288b23a22c8e89b75a26dd645b2d65d2324632e646cb99737165cdd5bb32e65acb99713f65d2324632e⟩,
⟨90,5,[w 342,w 28,w 17,w 25,w 9,w 16],hints 0xc8e88b86646dd689b8a6eade991b286511da45b8c646dc191b70752dd5d4b7565d2324632e646cb99737165cdd5bb32e916cb9975178f11e191b70646dc1d4b75752dd596b2d65d2319748c⟩,
⟨90,3,[w 724,w 103,w 9,w 16],hints 0x19447e748ca1bbc7e742dddbd32865d2324632e656cb99748c65cdde7d32e⟩,
⟨90,4,[w 17,w 103,w 390,w 9,w 16],hints 0x6511f9d232865d2324632e650cb99748c6ed1f9d13766e2ca1bab2e65b22e45b2d650cb596c8b65ccb59715265adda7d32d⟩,
⟨90,4,[w 786,w 17,w 103,w 9,w 16],hints 0x6511f9d23286eb1f9d0b756f4ca196c8b916cb59432d65b22d96b756eecb59748c918cb99432e65d231bb32e65acb997517⟩,
⟨90,4,[w 256,w 28,w 17,w 103,w 16],hints 0x1bac7ea26dd596c8b916cb596b756eecb59748c918cb9973756eccb996b2e65d45dc6328650de9bab2865aca196c8b65cca19748c⟩,
⟨90,5,[w 28,w 17,w 103,w 9,w 16],hints 0x19438c6505563f47e560e31c63288fcca1bab8c6eb44e3f47ea26e31c53758fcdd555aab6f4dd59432865b1f996c8b71922e45c7e916cb5c632d916ca19432d560cb596b2865b22d55c8b65aea596d166eadd68b3a96eecb5bab2d65d1f99748c7192324647e918cb9c632e918ca19432e560cb99732865d232db48c65ce49971546eadd4a9b926eccb9bab2e28ecb596b2ea2ccb99732d65c5068b517⟩,
⟨90,4,[w 17,w 25,w 390,w 9,w 16],hints 0x6471e1cfb2365d2324632e646cb99748c6ed1e23f3766e2c8d943286eacb9bb32e65b22e45b2d646cb596b7365ccb59760f65adda4832d⟩,
⟨90,5,[w 28,w 17,w 103,w 25,w 9,w 16],hints 0xc8e3c38c6472ee3c47e8fcaad91b287191e1c64786e0c8dbab7565b22e45b2d646cb596c8b65b2fe4832d65b45a8b32d65d2324632e646cb99748c65d30248b2e65cb6cabb2e65acb997517⟩,
⟨90,5,[w 275,w 28,w 17,w 9,w 16],hints 0x1bd38c6f54463f47ea22e31c137a8fcde996c7e65b22dc648b9171fa45b2d718cb645ba5756cb5bd32d65ae9596c8b6f4de99747e65d231c648c9191fa4632e718cba4638e72ccb9bd32e65ce399748c6f4de8a432d65acba8b32e65ccb597142a2d45dbaaab6eb44e3f47ea26aae89b758fcdd5582ab650dd5bd3286eacb596ba9916dddd4b2d65add645b756eacb997392918dd9c932e65cdd646375⟩,
⟨90,5,[w 28,w 17,w 581,w 25,w 9,w 16],hints 0xc8e3c511646dd63c47e6f4c8d943289771e288b23a22c8e89b7565b22e45b2d646cb596b7265add5bbb2d65b2fe5fb2d65d2324632e646cb99737165cdd5bb32e65d3026032e65acb997517⟩,
⟨90,5,[w 28,w 17,w 25,w 818,w 9,w 16],hints 0xc8e3c3867191e288b236eb1e23f3756f4c8d943286eb44e89b7565b22e45b2d646cb596b7265b3de7bb2d65add5bbb2d65d2324632e646cb99737165d3e27c32e65cdd5bb32e65acb997517⟩,
⟨90,5,[w 256,w 28,w 17,w 25,w 9,w 16],hints 0x13ce88c786eb1e23f375a22dd5ba95565b22e45b2d916cb596c8b65add5bbb2d65d2324632e918cb99748c65cdd5bb32e65acb9975177191e191b236eb44dbad1365b22d96c8b65d2319748c⟩,
⟨90,6,[w 28,w 17,w 25,w 9,w 16],hints 0x560c8dc63232b94463c478561445c63862b6c8e3c323540dd65db7554144e3c47855744e5dc7e2b4dd63c375556565b837a560dd591b23556dd5b83282b055991b28540cb63c32d2a322dc648b54122e3c48b2a0cb5c632d54122d91b23560cb5b832d540cb591b2d55722db8372540cb5d4b2d5572fdbab755d72fdd4b775d6cb5bab2d29ecba3c32e29d231c648c5612323c48c560cb9c632e29b23191b23560cb9b832e5dccb991b2e5dd231b8371298cb9c932e557301bab755b7301c93765b6cb9bab2e29652596b2d540cba8b32e540cb996b2e28850e8b517⟩,
⟨91,5,[w 471,w 160,w 234,w 155,w 196,w 197],hints 0xf2a63be079504e66ccd826ff1e53d07a0f56684d07aaf61ec3d59a0f56013db7ab56e63cc8991351e53cb82733609cce82af560abd5ab731eadcc781cf2a09ccd8273360abd582af55ecbd9⟩,
⟨91,5,[w 160,w 234,w 155,w 196,w 627,w 197],hints 0x156e63d5b98f03a63c1e81cf29e541399b33609ccd82704e66c0e82704e66bd59a1341eacd07aaf566840e7aaf56683d5804f6deabd998f519eccd47b3039ecbcb7b3336003d982af55eb3d6⟩,
⟨91,6,[w 160,w 234,w 155,w 196,w 197],hints 0x558f2aadbca55952263cc7559522adbe0558f2a63bca5bb04e63c135bb3356eccd5bb33663ccd5bb04d6ec135bb335fe3fc5bb04de53ca5bb04dfe3d05bb335e53d0558f5663bd5559342adcd055934263cd0558f56adbd5559341e53d8558f56b03d8558f55e53d5559342b04d05baf5609bd55bb00ab2c025bb00a09bdb5baf56b2bd5558f66adbd955935263cc7559352adcc8558f6663bd95553520740e554f65e53ca2bef66073cb2bd351e53cb5baf6609bd95bb35266ccd5bb35209c005baf6666bd95595a60ac15558f65eabd5558f660abd65595a5eabd6⟩
]
def nb11 : Array Node := #[
⟨92,5,[w 898,w 45,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d3646dda4f38b6ecdd9ec3cf6ecde991b76646cb655caa65acb5ec3cc65acb99732d6e0cb5bb3f65b327977c9e81cf62073d874ac8dd2b2395cdda0bb2d⟩,
⟨92,5,[w 45,w 60,w 817,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d36472797649e5b2f99ec3e67b0c8d6fb2353b7864f4a3947039ec3ea7b0dc191b2764edd9bb417b1b27a0bbe67b0f99ec3236e0c8db932d65b2ba0bbf6⟩,
⟨92,5,[w 816,w 45,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d3646dda4f38b6ecdd9ec3cf6ecde991b7664705ec6c9e82ef99ec3e67b0c8db83236e4ea20bb7693ca764f2d97ccf61f33d8646dc191b7095cdd996b2d⟩,
⟨92,4,[w 45,w 815,w 60,w 55,w 41],hints 0x64727a32b236ed27a51b766f4c8d93b277b1279f03d87b0c8de9b237b0dd9e7b7665b2ae5532d65ccb996b7265adda56b2d65af61e632d⟩,
⟨92,5,[w 814,w 45,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d364790a4f4a3947039ec3ea7b0dc191b2764ecb655caa65acb5ec3cc65acb99732d6e0ea25732d5b32797649e2c8f615abd86e0c8db83236ecdda0bb2d⟩,
⟨92,4,[w 813,w 45,w 55,w 54,w 41],hints 0x7b1279f03d8647279c4323646f61e9b2365b2ae5532d65af61e632d65ccb996b726ed27a51b766ecf61e7b766f4c8d93b276eccb5fb32d⟩,
⟨92,4,[w 45,w 60,w 878,w 54,w 41],hints 0x7b1279f03d8647279c4323646f61e9b236ed27a51b766ecf61e7b766f4c8d93b2765b2ae5532d65af61e632d65ccb996b7265adda56b2d⟩,
⟨92,5,[w 488,w 45,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d3646dda4f4a36ecdd9ec3cf6ecde991b2764ecb655caa65acb5ec3cc65ccb996b7265adda56b2d5b327978c9e7ccf616fb232cec8cb337656adda0bb2d⟩,
⟨92,5,[w 45,w 60,w 55,w 54,w 812,w 41],hints 0x12797649e5b2f9a4f41e7ccf61ec32393ce2191b70646c8db83237cd17591b7693d28dbb3767baf75bb3767ccfa9bb37a646c9d93c17b1b27a0bb2d65af9a0bbcc646dc191b7095cdd9fb376⟩,
⟨92,5,[w 811,w 45,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d3646dda4f4a36ecdd9ec3cf6ecde991b2764f05ec6c9e82efca0bbd8646dc191b7095cdd9fb37693ca764f2d97ccf6191b70646dc25737695cdd996b2d⟩,
⟨92,5,[w 810,w 45,w 60,w 55,w 54,w 41],hints 0xf9a4f41e7ccc8e4f388646c8df345d646dda4f4a36ecdd9f33ea6ecde991b2764ecb655caa65afc9f332d65ccb996b7265adda56b2d5b32797649e7b0f622eb238bac8deeb767badda0bb2d⟩,
⟨92,5,[w 45,w 154,w 60,w 55,w 54,w 41],hints 0xf624f3e07b0c8e4f388646c8dec3d3646dda4f4a36ecdd9ec3cf6f4c8d93b275b327977c9e81cf622eb238bac8deeb7665b2ae5532d65af61e632d65ccb996b7265adda0bb2d65b05e0bb2d⟩,
⟨92,5,[w 45,w 60,w 55,w 54,w 678,w 41],hints 0xb664f29e93d03a4f41e81cf61ec32393ce2191b236e0dc191b2381cdf991bdd93d51deeb766ed039eebcf6e0c8db832365b2ae5532d65b05e0bb2d65b05e0bb2d65ccb996b7265af75fb32d⟩,
⟨92,6,[w 45,w 60,w 55,w 54,w 41],hints 0x5b2f616cbd85b35224f49e5b35214f3e05b2f624f3d85b2c8d6cb235b34824f49e5b34814f3885b2c8e4f32353cc8e1db2353b175ec3d853d1761dbd353ac8dec3235b2dd96cb765b32ba4f49e5b32b94f4a35b2dda4f37656adda0737656af75ec3d82daf76073cf2d8dd9ec37653af75b837a53cdd991b2353cdd9b832753af7591b275b2cb64f32d5b32a94ecab5b32aa4f4aa5b2cb56cb2d2d6cb5f332d2d505dec3d82d305df33cc2d0cb5ec32d53b05d91b2e53ccb5b832e5becb591b2d5bf05db83722cacb65732d2c705dbb3762c505e573f62c2cb5bb32d⟩,
⟨93,5,[w 471,w 185,w 192,w 159,w 162,w 183],hints 0x156e3accb8eb04e3ac7b82733609c1399b0563ac7882b3420ac159a104e0ac15acf2324648b99322e6f4958272fe09c8b82b2aa0ac8bab71d6adc7581f03e09ccd8273360acd082b3420bc17⟩,
⟨93,5,[w 185,w 192,w 159,w 162,w 807,w 183],hints 0x11d663c7598f03e3ac8481f37a07c138eb1ee09ccd82704e66c0f82704e66c158eb1e20acd082b0566840f82b0566841382b056b3c1798f1d60bc8b82f03e0bc9582705e0bccd82b05e0bcd0⟩,
⟨93,6,[w 185,w 192,w 159,w 162,w 183],hints 0x54d03eadc0f54d25e3ac7554d25eadc8454d03e3ac0f5b504e5cc135b53363ac755b53365cc7b5b504e3ac135b533607c0f5b504e4bc135b504e07c135b53364bccd54d0564f41554d3423ac7554d3424f47854d0563ac1554d34207c0f54d0564bc1554d05607c1554d3424bcd05b4b6a09c135b5056b2c155b505609c155b4b6ab2d6754d05e3ac1754d22e63c8c54d22e3ac8b54d05e63c1755522e07c0f55505e6f4172e105e07c172df22e6f48b5b522e09c135b505e66c175b505e09c175b522e66c8b54d22e0ac1554d05e6841754d05e0ac1754d22e6848b⟩,
⟨94,5,[w 912,w 29,w 30,w 38,w 43,w 27],hints 0xf2a3ac857952e63ac7b8f6ff1e53d07a131e3acc78eaf2ab03caac3336b2ccdacd22e4648cab8f2a9f3ca91923260491919232b548d98f1d663c75795581e556099b59666d657aef5dec3d8⟩,
⟨94,5,[w 29,w 30,w 584,w 38,w 43,w 27],hints 0xf2a3ac857952e63ac7b8f6ff1e53d07a11d6adc75ab6f2ab03caac1336b2ccdacaf5e3ac767aef29ebbd791cf5e023dc7af5a9ebbd89a71d5ec3ca7b0f6269bd880af75ec48c7b0f5dec48d⟩,
⟨94,4,[w 29,w 30,w 38,w 631,w 27],hints 0x79531e42bca97b216444887f8f29e83d07af21663bd7794f5debc8e7af011e73d77b121242bd8794f61ec4d37b1015eebd87aef61ec497⟩,
⟨94,5,[w 994,w 29,w 30,w 38,w 43,w 27],hints 0xf2a3ac857952e63ac7b8f6ff1e53d07a131e3acc78eaf2ab03caac3336b2ccdaccf6269c757b0f29ec3d89a6f6202bdd7b0f59ec56a8eb31e3acc757cf28ba3ca5493356f4cd7aef5e463d8⟩,
⟨94,4,[w 29,w 806,w 30,w 43,w 27],hints 0x7951d642bca7af1d63b3d7794f5debc8e9731d63dc7b7f8f29e83d0808f5dee3d77b1232463d879ef61ec48c7aef61ec48c7b101648bd8⟩,
⟨94,4,[w 29,w 805,w 30,w 38,w 27],hints 0x9731d63dc7b7af1d63b3d77af011ee3d77951d642bca794ff1e83d07aef29ebc8e9172324655c91930248c8c7aef59ebc8c7b0f61e548c⟩,
⟨94,5,[w 804,w 29,w 30,w 38,w 43,w 27],hints 0xf2a3ac857952e63ac7b8f6ff1e53d07a0f5e3ac767aef29ebbd791cf5e023dc7af22e4648cab8f2a9f3ca91923260491918f59ebc8c5931d5524752eef295f3ca2ed3356f4cdad4f5dec3d8⟩,
⟨94,5,[w 489,w 29,w 30,w 38,w 43,w 27],hints 0x14ca3ad328eb2e63ac7b8f7336b2d6599af5e3ac767af239ebbd791cf5e023dc7aef629f4757b0f25ec5607b1015eebd87aef61ec53e8eb4ca3ad32794f2a66d6599b596473d791cf5e463d8⟩,
⟨94,5,[w 803,w 29,w 30,w 38,w 43,w 27],hints 0xf2a3ac857952e63ac7b8f6ff1e53d07a0f5e3ac767aef29ebbd791cf5e023dc7af22e4648cab6f25e548c91930248c8c7af34debc8cab71d6adc75ac0f2ab2ccdacb336b53d7ad4f5dec3d8⟩,
⟨94,4,[w 851,w 29,w 30,w 43,w 27],hints 0x7951d642bca7af1d63b3d7794f5debc8e7b1232463d8794f61ec48c7aef61ec48c9731d63dc7b99af29e83d0acaf5dee3d7980f6248bd8⟩,
⟨94,5,[w 29,w 991,w 30,w 38,w 43,w 27],hints 0x14ca3ac8590b2e63ac7b8f7336b2d6599b31e3ac768ed23ab053891d5965f48e5931d570c75794f28bdccd5bd335ebbd77b1232463d8918f61ec48c7b1015eebd8918f61ec48c918f61ec48c⟩,
⟨94,4,[w 29,w 30,w 529,w 43,w 27],hints 0x7951ee42bca98f1ee66c7b7f8f29e83d07af1ee3b3d779cf5debc8e7af011ee3d77b1232463d8794f61ec48c7b1015eebd87aef61ec48c⟩,
⟨94,5,[w 29,w 30,w 38,w 43,w 983,w 27],hints 0x131e3acc78eaf2a3abe0795581e54b98eb1ee3dade99b334bebfc794f41e83d78eb31debc8e7aef29ebd387af011ee3d77b1232463d8918f61ec48c794f61ec48c7b1015eebd87aef61ec48c⟩,
⟨94,5,[w 802,w 29,w 30,w 38,w 43,w 27],hints 0x14ca3ac8590b2e63ac7b8f7336b2d6599af5e3acc77aef21ebd607af011ee3d77b1232463d8918f61ec48c7b1015eebd87aef61ec48c98f1d663c75794f2a66d6599b596473d79a6f6269bd8⟩,
⟨94,5,[w 602,w 29,w 30,w 38,w 43,w 27],hints 0xf2a3abe07952e63ac7b8f6ff1e53d07a131e3ac768ecf21e548e91d5965f48e7b1232463d8794f61ec48c7b1015eebd8918f61ec48ca651d699475ac0f2ab2ccdacb335ebbd7a7cf629f3d8⟩
]
def nb12 : Array Node := #[
⟨94,6,[w 29,w 30,w 38,w 43,w 27],hints 0x5c2f2a993ca5c35223ac755c3522994855c2f2a3abca5bcb7a5ccb95bd3363ac755bd3365cc7b5bcb863ac7b5bd335fe3fc5bd595e53ca5bd595fe3d05bd335e53d05c2f5e63bd75c323a3ac755c323a63c765c2f5e3abd7301239e53ca2fef5eb03d72fcf5de53d72f923ab048e5bcf5e66bd75bd012b2c045bd01266bdc5bcf5eb2bd75c2f623abd85c3232adc8c5c32323ac8c5c2f62adbd82f5231e53ca2f2f62b03d857cf61e53d857d232b048c5bcf6266bd85bd016b2c055bd01666bdd5bcf62b2bd82f1231ebbd72eaf62b53d82e6f61ebbd82e5232b548c⟩,
⟨95,5,[w 414,w 95,w 31,w 97,w 94,w 99],hints 0x103e4f4a681ec8e4f46a646c8e07b33646e4a4f4cd724e499b40f724e5d91b92646cb655caa65acb66f40f65acb99732d71ccb5c945f9cf27a73c9e81ecda07b36778c8dde323826e4a0bb2d⟩,
⟨95,5,[w 887,w 95,w 31,w 97,w 94,w 99],hints 0x103e4f4a681ec8e4f46a646c8e07b33646e4a4f4cd724e499b40f724e5d91b9264705e63c9e82f03e0bc179e0c8dc7323720ef60bb9293d31e4f4c766d03d9b40f646e3991b8e826e4996b2d⟩,
⟨95,5,[w 572,w 95,w 31,w 97,w 94,w 99],hints 0x16f64f4cb93cc8e4f46a646c8e2eb9a646e4a4f4a4724e4a09c13724e5d91b28650cb655caa65acb66f33565ccb996b9065ae4a09b2d5b92797449e81f03d5332359ac8e09b92826e4a0bb2d⟩,
⟨95,4,[w 95,w 868,w 97,w 94,w 99],hints 0x81f29265c0f6512923532865103dcd32872534e5239272504e09b92650e5d9441382f28a5241781f05e0bcf0650c999439065acb60bb92⟩,
⟨95,5,[w 801,w 95,w 31,w 97,w 94,w 99],hints 0x188e4f4cb93cc8e4f46a646c8e2eb9a646e4a4f4a4724e4a09c13724e5d91b2865105e63c9e82f0360bcde646e3991b8e826e4a0bb9293d31e4f4c781f03d91b8e646e395ab9230ae4996b2d⟩,
⟨95,5,[w 95,w 154,w 31,w 97,w 94,w 99],hints 0xcda4f4a666cc8e4f46a646c8e2eb33646e4a4f4a4724e499b39b72ec8d943285b92797449e81f03e2eb238bac8e09b9265b2ae5532d65b05e0bb2d65ccb996b9065ae4a0bb2d65b05e0bb2d⟩,
⟨95,5,[w 95,w 31,w 97,w 94,w 481,w 99],hints 0x131e4f4c793d03e4f4cb81ecda07b2393d1a991b2371ce3991b2381ee6991c1393d31e09b9272503e09b9b71cc8dc732365b2ae5532d65b05e0bb2d65b05e0bb2d65ccb996b9065b05e0bb2d⟩,
⟨95,6,[w 95,w 31,w 97,w 94,w 99],hints 0x5b903d6e40f5b92ce4f49e5b92cd534a65b903e4f40f5b8c8d6e3235b96824f49e5b96815346a5b8c8e4f32354cc8d9b32354d17607c0f54d1759b33354cc8e07b235b8e4a63b925b93364f49e5b933663ca45b8e4a4f39256ae4a07b9256b04d9b41331104e07c1330ee499b3925ab04dc73975aae4991b235aae49c73285ab04d91b285b8cb64f32d5b92aa63cab5b92aa4f4aa5b8cb663b2d54acb607b2d30d05e6f41754b05e07c17308cb66f32d54b05d91b2e54ccb5c732e54acb591b2d54d05dc739054acb609b2d30705dc939254b05e09c17304cb5c932d⟩,
⟨96,6,[w 389,w 391,w 340,w 164,w 397],hints 0x566f96993e55674de63cc75674de993f7566f9663be554504e63c13545336994cd54533663ccd54504e994135453360640c54504df2be554504e063e9545335f2be9566fbe63bef567342994d056734263cd0566fbe993ef567341f2be5566fbe9bbef566fbdf2bef5673429bcd0544fbe09bef545056b2c1554505609bf5544fbeb2bef544fca63bf254534eadcd354534e63cd3544fcaadbf254534df2be5544fca063f2544fc9f2bf254534e0640d544fca66bf254534e09c1354534e66cd3544fca09bf25454f9f7bef544fca0abf2544fc9f7bf25454fa0ac16⟩,
⟨97,4,[w 152,w 96,w 666,w 74,w 75],hints 0x64ec318730e794c31a830c7b0de1eab78624c4988b70622cb58a311622f29e8b116e0c31bb30c6f0dd9bc3d579edd98b311⟩,
⟨97,4,[w 152,w 411,w 74,w 75,w 81],hints 0x6e0f45e9b706f0f61ebb786e0de1bc3d7622f45a9b11624c4988b2d628c45bb3d179edd9b93766ecfd9bc3766f0f5d8b311⟩,
⟨97,4,[w 152,w 412,w 74,w 75,w 81],hints 0x1893d169ec49bc3d87aede19731261cc4988bd1868c45b8312622c5196b116ecf45e7b767ecc49853126f0dd9bc3d762cc45bb311⟩,
⟨97,5,[w 152,w 96,w 74,w 75,w 81],hints 0x18643b6190c9e53ca8650eda830c794c31bc3ca6f0f57213d87aaf29eab78c84de1eab2764ede18630c6f0c9d873d5618c3988bea6230d1e53ca868fa9e8b11794c44c6b0c624c45b8312622c318898c6e0dc188bef622cb5bc32d65afbd8a3116f0c45bb18b6ecf75e53ca7baa69e7b76794dd9eeb706e0dd98630c6ecdc1bb3dd618c33213786f0dd9eab766ecde1bc6427aaf56f0a9a62cdd988b11⟩,
⟨97,4,[w 856,w 96,w 120,w 75,w 81],hints 0x60cf2998b066ecf29e7b7668ac198630c622f29e6311624c4988b72622d3597b116f0f61eab786e0c1984b096ecde1bc3d56f0c458a311⟩,
⟨97,5,[w 411,w 96,w 74,w 120,w 75,w 81],hints 0xdc1e53d36e0dd9e53cf6ecdc1bb3767bade1ec3d56f0dc1bc3787aadd9bc3787aaf99e53cc79905db8372318dd9fb3767dede1ebb785a2f294d3ca60cc195eb76534dd8c7b785b2de188b11⟩,
⟨97,5,[w 96,w 74,w 120,w 75,w 727,w 81],hints 0xf99e53e6794c19e531a60cdc183376794f3dbb3dd6ecdd9eeb4560cc31863787b0f55bc3d56f0de1eab2360cc2584b766f0de1eab11794f9988c17622c1988b72622d358b311622cb58a311⟩,
⟨97,5,[w 783,w 96,w 74,w 120,w 75,w 81],hints 0xdc1e53d36e0dd9e53cf6ecdc1bb3767bade1ec3d56f0dc1bc3787aadd9bc3787aac45e53e6622c4988b70622d358b311622cb58a3117ccf29f33ca60cc195eb76534dd9f7b787dede20bb11⟩,
⟨97,5,[w 412,w 96,w 74,w 120,w 75,w 81],hints 0xc19e531a60cdd9e53cf6ecd158330c618de1ec3d56f0c8d83309612dd9bc3787aaf99e53cc798c498341731add9fb3767dede1ebb78876f2a1dbca6e0c19bb3dd6ecf75bc3d56f0f5588b11⟩,
⟨97,6,[w 96,w 74,w 120,w 75,w 81],hints 0x534c1a1db065350c1e53ca5350c21db1a534c19e5306534dda07376534f75e53ca534f76073cf534dd9e5376534f75a2b45534dd983306534dd9a2b0c534f758330c5b2de1e53785b2f556cbd85b2f55e53d55b2de16cb785b2f5591b235b2de1833065b2de191b095b2f55833095b2f55bb3765b2de16cb785b2de1bb3785b2f556cbd5534c45f331153505de53ca53505df33cc534c45e531132705d83312324c45b8312322c458331132105db8372534c44c7311534d35bb34d534d354d316534c45bb3115b2c45f7b115b2cb5bc32d5b2cb5f7b145b2c45bc311⟩,
⟨98,5,[w 414,w 76,w 31,w 89,w 144,w 85],hints 0x103e5ccbc81ed725cc6a6b8d7207b686b8e565ccd072ae563040f72ae5dae3956b8d92604bf6c8d922640f6c8d95b2b6471cd91cad6a9cf2e673cb981f37a07cde778d71de35c82ae560bb64⟩,
⟨98,4,[w 76,w 154,w 413,w 89,w 85],hints 0x6bf2f23535f72b34e5e3956bee5dafcd082b2f265c1582ad7dcd35f8c0e560bcba97905dafb5d6bee41b236482b05e0bd6a⟩,
⟨98,4,[w 800,w 76,w 31,w 144,w 85],hints 0x81f2e65e40f72f2e5cfb9772f055ccb976cb31db53656cb05db3b656cae5e0bb656b91aa5cb5c6b8da207b5c6bed7dc735c720d95ae365⟩,
⟨98,5,[w 76,w 31,w 413,w 89,w 144,w 85],hints 0x103e5ccbc81ed725cc6a6b8d7207b686b92e567cb953503d4d40f554d70cbb5c5b50565ccbb82b03e0ac1532ce39ae35f6bee55cac1798f2e60bc0f82f05e7835c71cd71c83646c90560bd6a⟩,
⟨98,5,[w 974,w 76,w 31,w 89,w 144,w 85],hints 0x103e5ccbc81ed725cc6a6b8d7207b686b8e565ccd072ae563040f72ae5dae3956b905e63cb982f03e0bc179e0d71c735c720efa0bb9597331e5ccc75a103d4d40f6b8e39ae38e82ae55b2364⟩,
⟨98,4,[w 424,w 76,w 154,w 89,w 85],hints 0x1afcbc8d4d7e0acbc9970560ab5f734d7db24c097ed91b2b656c8e39b241882ad91cacbc9a0e55cbb5f72ad7dcac159bce560bb64⟩,
⟨98,5,[w 424,w 76,w 31,w 89,w 144,w 85],hints 0x103e5ccbc81ed725cc6a6b8d7207b686b90565ccbb82b03e0ac15334e39ae35f6bed92604bf6c8d922640f6c8d95b2b6471cefa0ab6498f2e663cb99bd03e6f40f71cd71c735c72ae560bb64⟩,
⟨98,4,[w 76,w 154,w 31,w 89,w 829],hints 0x6b91762eb5c72b2f25db9572ed71afb5f81f03e2eb5c8bad72343956c905e0bb646cad95b23906c8e560bb646c905e0bb64⟩,
⟨98,5,[w 76,w 154,w 31,w 89,w 85],hints 0x1ae5b56b96825e4bcb416d63535c978d71cacc772b3425e4bc9a131e5db95978e566838e72ee55ae35c72ae39afcd06b8d7e07a9a81f37a5e4bc9bc67265c0f97903e07c5d81f6d5ae35cb6b175cd40f6b8d730d29a82b03dcab956c92f1b24bf98f3025fcbc97ed9263b6482ed71b2b6471cd95b235c6c905dc73906c8669b241772ae560b99682ed91cab646c903db24179bd05e0bc0f82ed926f364⟩,
⟨98,6,[w 76,w 31,w 89,w 144,w 85],hints 0x53503eadc0f53537a5ccb953537aadcbc53503e5cc0f5b4d716d35c5b56825ccb95b56816d46a5b4d725cb5c5b4d716d35c5b512607c0f5b51256d3685b4d7207b5c534e5663b955353425ccb953534263cbb534e565cb95534e5607b955350554d41553505607c15534e54ceb955b5055c73975b4e55ae35c5b4e55c735f5b5055ae35f534d925cb645352fe63cc05352fe5ccbf534d9263b64534d9207b6453505e6f41753505e07c17534d926f3645b505dae3655b4d91c73655b4d91ae3645b505dc7390336d920ab6433305dcab9533105e0ac1732ad91cab64⟩,
⟨99,4,[w 618,w 82,w 87,w 109,w 80],hints 0x81d5820f40e6b7469e135b6b7039e035b6c146de1b606c104a093606cad95b041282b56e2341581d0560ad6282ad6daf35e824d81b1362⟩,
⟨99,4,[w 799,w 111,w 82,w 87,w 80],hints 0x6b746a2c35b6c146e2cb606cad95b041282b56e23415776d6daf35e77ad81b136281d5820f40e81cd6db435b824d820936082b03a0ad62⟩
]
def nb13 : Array Node := #[
⟨99,5,[w 111,w 798,w 82,w 87,w 109,w 80],hints 0x103ab041e81d0f2adc448790ee0743c81d04ab1c2082503a0941287704a1e56b53f56d5b55b34103957c0e6b6d6db036082b56e2341581d0560ad6282b0fe1fc158250560ac3f82a67d4fc15⟩,
⟨99,4,[w 961,w 82,w 87,w 109,w 80],hints 0x81d5820f40e6b7469b5b5b6b7039b435b6c146db6b606c10ee073606cad95b056682b56e2341581d0560ad62776d6daf35e77ad81b1362⟩,
⟨99,4,[w 111,w 82,w 87,w 750,w 80],hints 0x81d5820f40e6b7469b5b5b6b7039b435b6c146db6b606c104a073606cad95b056b82b56e2341581d0560ad62776d6daf35e77ad81b1362⟩,
⟨99,5,[w 111,w 82,w 87,w 749,w 109,w 80],hints 0x103ab041e81d56d5b55b53f03957c0e346d6e8d36b6b6d6e073686b70f1adb60a36db5b0360877039b04126c0d6db056b82b56e2341581d0560ad6253f0560a9a2776d6daf35e77ad81b1362⟩,
⟨99,5,[w 158,w 111,w 82,w 87,w 109,w 80],hints 0x103ab041e81d0f2adc448790ee0743c81cd828db6d6c0d821dc0e6c0d95b043c82b56e2341581d0560ad6282b0fe1fc1577ad81b1362ab6adaada9f81d0ee0743b6b6d6e0936082b0fe0ac3f⟩,
⟨99,5,[w 748,w 111,w 82,w 87,w 109,w 80],hints 0x103ab041e81cd6e8d36b6b6d6e073686b704ab1c2082503a09412876d95adc1282b56e2341581d0560ad62776d6daf35e8250560ac3f53f56d5b55b87703a1dc0e878d6db036087f0561fc15⟩,
⟨99,6,[w 111,w 82,w 87,w 109,w 80],hints 0x53f03aadc0e53f58157d6053f582adc1e53f0394fc0e53ed6d4fb5b53f46aadd1a53f4695b36b53ed6eadb5b55ed6e1db5b55f0f20740e55f0f21db6855ed6e0735b53ed82adb6053f46d5b51b53f46eadb6d53ed814fb6055ed820736055f04a1dc1255f04a0741255ed821db6034d049adb6534ad821e365348d81adb6034304a1e41253f0554fc1553f662add5b53f6614fc4653f056adc1553ea7e0740e53f056b041553f0560741553eabeb056253f055ddbbb53f0fdadb5b53f0fdddb5e53f055adb5e53f0fddebbd53f055b036053f055deb6253f0fdb0362⟩,
⟨100,5,[w 747,w 215,w 220,w 202,w 216,w 163],hints 0x156e4f56093d31e4f4a4949336b2d6599af52a6c9e7a8f61ea5607a9005ed3d493d2aa554c99555a2b44aa955336b44aa7dcf51eb3d693d56e4f55b794f2a66d6599b596543d49555a255568⟩,
⟨100,5,[w 999,w 215,w 220,w 202,w 216,w 163],hints 0xf2a4f3e079531e4f4a4948ff1e53d07a127a544a8ab6f61e54a895133e564a893d2aa554c97ccf29e63cc955336b44aa9512aa554d1ab727aadc9eac0f2ab2ccdacb335ea3d4ad12aab44aa⟩,
⟨100,6,[w 215,w 220,w 202,w 216,w 163],hints 0x5c0f2aadbca5c15224f49e5c1522adbe05c0f2a4f3ca5c0b8263cc75c13364f49e5c133663ca45c0b824f4a4539335fe3fc539595e53ca539595fe3d0539335e53d05c0f524f3d45c12a2adca85c12a24f4a85c0f52adbd43532a1e53d8350f52b03d858ef51e53d458f2a2b04a8538f5266bd4539006b2c0153900666bda538f52b2bd45c0b824f49e5c12aa63caa5c12aa4f4aa5c0b8263cc95392a9f33e65395a1e53ca5395a1f33cc5392a9e53cc5392aab2caa5395a266ccd5395a2b2d685392aa66caa5395a1f73ee5392a9ea3d45392a9f73d65395a1ea3d6⟩,
⟨101,4,[w 407,w 98,w 18,w 10,w 7],hints 0x7a723244bd36ed232413766ecf4eb13766e1232893706e0f4e2eb707badda403786f0f61eab786f4de9bc3d56f1449b8378⟩,
⟨101,5,[w 407,w 18,w 23,w 10,w 7],hints 0x1e553179558a4648cac54c641bca918f29b84f46e144a4648ca253d23fb70918dc1b843b6e1175e53ca8bb0ede9b70794dc1bb50f6ed2b24648c95943e3cb76918dd9bb5626ecf75e53ca7bb589e7b76794dd9eeb706e0dd8d5b766ecdc1bb3dd53af754ea9d8ecde2463786f0f29bc3d5ac4f61eabca7aade2b13787aadc1b8378a24de1bc3706f0f56893d57aadd9bb378958de1bc3766f0f56563d5⟩,
⟨101,4,[w 98,w 949,w 18,w 10,w 7],hints 0x7a723244bd36ed232413766ecf4eb13766f1232403786f0f61eab786f4de9bc3d5abd2328948ca24f4eb13d3922dd9b8378⟩,
⟨101,3,[w 98,w 422,w 10,w 7],hints 0xa7d2324548c6f5232aeb7a6f4f61bdb7a6e12323cb706e0f75e7b70958de9b837a⟩,
⟨101,4,[w 98,w 19,w 10,w 423,w 7],hints 0x6ed23241376a6d2328848c7a6dd9bc48c900de1bd37a6f06b9bc3d56f6de1b848ca22dc248b766e0f75e7b70a24de1b8378⟩,
⟨101,4,[w 426,w 98,w 19,w 10,w 7],hints 0x1e9c8c914f4dbc48c900de1bc3d87aade1b848ca22dc1b83d37badc2893786e0de1bb48c904ddab03766f4de9bc3d56ecf75b8376⟩,
⟨101,4,[w 98,w 19,w 10,w 7,w 427],hints 0x918dd9e9b76ac0dd9e9c82914f4dbd37a6f0f55bc482abade1bc3d87aade1eeb766e120a3cb706e0f4e2eb70922de1b8378⟩,
⟨101,3,[w 98,w 19,w 429,w 7],hints 0x6ed232453766f1232403786f4de9bc5626e123248b70922dd9b8376922de1b8378⟩,
⟨101,4,[w 152,w 98,w 19,w 10,w 7],hints 0x1e9c8c912f4dbc48c900de1bc3d87aade1b848c922dc1b83d38badc248b786e0de2413766ecf4cd93766f4de9bc3d56ecf75b8376⟩,
⟨101,5,[w 98,w 19,w 18,w 10,w 7],hints 0x1e9d357a75824648cac14d644bd3918f4dbb50f6ec6ce4648c36343e41376918dd9bb5606ec6c1e9bd335f582b03767a6dd9bc4a56f06ae4648c53b29640378918de1bc3d36f0f56b03d87aaf4deab78ac0de1eab766f4de14eb7a6f0dd9bc3d553af55b855a6e14464648ca2356a88b70918dc1b85606e1175e9bd38bb5822eb707a6dc14ea9d7badc1bb376a226b6893706f0de1b829d6e1445bc378⟩,
⟨101,5,[w 19,w 746,w 18,w 23,w 10,w 7],hints 0xf2a46483794dc24647f6e0dc1e53d36e0dda464796ecdd9e53cf6e0dd9bb491ab5232ad48cac0f2a2eb708badc1eeb766f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d56f118230378⟩,
⟨101,4,[w 422,w 18,w 23,w 10,w 7],hints 0xa7d23241c8c6e1232403706e1175bf3707bb2323cbdd958f75e7bcf6e06b9b83dd6f1232aeb786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,4,[w 745,w 19,w 18,w 10,w 7],hints 0x87723244c3b6ed232413766ecf75e7b766f1232403786f0f55eab786f4de9bc3d56e123288b706e0f4e2eb707badd9b83767aade1b8378⟩,
⟨101,5,[w 19,w 18,w 23,w 10,w 423,w 7],hints 0x143e4650f9194c646510918f29e53709191fdb81b76e0dc14eb708badf9b83dd91943deeb766ed581eebcf6e06bdb83dd6f12323b37853ade1bc1b66f0f55eab786e0de1bc3d57aade1bc3d5⟩,
⟨101,5,[w 426,w 19,w 18,w 23,w 10,w 7],hints 0xf2a46483794dc24647f6e0dc1e53d36e0f764650f7bb16deebca6e06c1b83dd6f12323b3786f0f61eab786e0de1bc3d57aade1bc3d5a1f23287c8cac0f29b845d6e1175bb3766f0f55bc3d5⟩,
⟨101,4,[w 19,w 18,w 744,w 10,w 7],hints 0x7a72327b3d36e12323fb706e0f29e9b706ed2323cb766ecf4eb03766e0dd9bb3dd6f12323b3786f0f55eab786e0de1bc5126ecde1bc3d5⟩,
⟨101,5,[w 500,w 19,w 18,w 23,w 10,w 7],hints 0x14c646510918dc24647f6e0dc22eb7e6e0dda464796ed16eb03766e0dd9bb4916f12323b3786f0f55eab786e0de1bc3d56ecde1bc3d5a6323298c8c794f294eb70374dc1eeb767aade1eab78⟩,
⟨101,4,[w 743,w 18,w 23,w 10,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706ed2323cb766ecf29e7b766e0dd9bb3dd6f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,5,[w 19,w 742,w 18,w 23,w 10,w 7],hints 0xf2a46483794dc24647f6e0dc1e53d36e0dda464796ecf29e7b766e0dd9bb3dda1f232b03caac0f2a88b70a22dc248b766f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d56f06f14eb78⟩,
⟨101,4,[w 922,w 19,w 18,w 10,w 7],hints 0x7a73e27b3d36ed2463cb766ecf4e9cb766f13e27ab786f0f61eab786f4de9bc3d56e123288b706e0f4e2eb707badd9b8376a24de1b8378⟩,
⟨101,5,[w 19,w 18,w 23,w 10,w 7,w 427],hints 0x1232463caac1581e53caa1f441e51be6e0dc14eb70a22e25b8370794f4db83766ed43e48c79922f2a9cbca6e06c5b84917aade1bc3d56f143eaeb786f0f61eab786e0de1bc3d57aade1bc3d5⟩,
⟨101,4,[w 19,w 18,w 23,w 429,w 7],hints 0x79523241bca6e12323fb70876dc1b83d379f23248bcf6ecdd9e7bca6e06c9b83cf6f12323b3787b0de1bc5626e0de1bc3d57aade1bc3d5⟩
]
def nb14 : Array Node := #[
⟨101,4,[w 19,w 18,w 23,w 741,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706ed232433766ecf29e7b766e0dd9bb4916f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,5,[w 152,w 19,w 18,w 23,w 10,w 7],hints 0xf2a46483794dc24647f6e0dc1e53d36e143648c8c922f2a9cbca6e06cdb84916f12323b3786f0f61eab786e0de1bc3d57aade1bc3d5a1f230e0bca380f29b85116e1445bb3766f0f55bc3d5⟩,
⟨101,4,[w 728,w 18,w 23,w 10,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706ed2323cb766ecf29e7b766e0dd9bb3dd6f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,4,[w 19,w 18,w 943,w 10,w 7],hints 0x7951fe44bca6e12323fb706e0f29e9b706ed1fe413766ecf29e7b766e0dd9bb3dd6f11fe403786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,4,[w 19,w 18,w 23,w 591,w 7],hints 0x79523241bca6e120e44b706e0f29e9b706ed20e433766ecf29e7b766e0dd9bb3dd6f120eaeb786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,4,[w 19,w 822,w 18,w 23,w 7],hints 0x6e12323fb706ed2323cb766e0dd9bb3dd79523241bca794dc1e9b70794dd9e7b766f12323b3786e0de1bc3d56ecde1bc3d56f0f61eab78⟩,
⟨101,5,[w 947,w 19,w 18,w 23,w 10,w 7],hints 0xf2a87d10794dc288b896e0dc1e53d36e143687b766ecf29e7b766e0dd9bb3dd6f143eaeb786f0f61eab786e0de1bc3d56ecde1bc3d5919230e33ca38af294eb70388dc248b76386de14eb78⟩,
⟨101,4,[w 739,w 18,w 23,w 10,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706ed2323cb766ecf29e7b766e0dd9bb3dd6f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,4,[w 19,w 23,w 10,w 782,w 7],hints 0x6ed2323cb7679523241bca794dd9e7b766e12323fb706ecdc1bb3dd6e0f29e9b706f12323b3786ecde1bc3d56f0f61eab786e0de1bc3d5⟩,
⟨101,4,[w 547,w 19,w 23,w 10,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706f12323b3786f0f61eab786e0de1bc3d56ed2323cb766ecf29e7b766e0dd9bb3dd6f0dd9bc3d5⟩,
⟨101,4,[w 19,w 18,w 10,w 850,w 7],hints 0x6e12323fb7079523241bca794dc1e9b706ed2323cb766e0dd9bb3dd6ecf29e7b766f12323b3786e0de1bc3d56f0f61eab786ecde1bc3d5⟩,
⟨101,5,[w 19,w 18,w 23,w 554,w 10,w 7],hints 0xf2a46483a63232b03ca6e12323fb706e0f29e9b706e0a74e5b706ed2323cb766ecf29e7b766ec728e4b766e0dd9bb3dd6f12323b3786f0f61eab786f07214eb786e0de1bc3d56ecde1bc3d5⟩,
⟨101,5,[w 19,w 18,w 23,w 10,w 7,w 646],hints 0x1232463ca7954c6b04836e11762eb706e144688b706e11762eb706ecf75eeb766ed24648b766ecf75eeb766e0dd9bb3dd6f0f55eab786f14c6aeb786f0f55eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,5,[w 738,w 19,w 18,w 23,w 10,w 7],hints 0x14fab048c6e12323fb706e11762eb706ed2323cb766ecf75eeb766e0dd9bb3dd6f12323b3786f0f55eab786e0de1bc3d56ecde1bc3d5a63231e53ca8badc22eb707badd9eeb767aade1eab78⟩,
⟨101,4,[w 809,w 18,w 23,w 10,w 7],hints 0x79523241bca6e12323fb706e0f29e9b706ed2323cb766ecf29e7b766e0dd9bb3dd6f12323b3786f0f61eab786e0de1bc3d56ecde1bc3d5⟩,
⟨101,5,[w 737,w 19,w 18,w 23,w 10,w 7],hints 0x14fa98bca6e144688b706e0f29e9b706ed24648b766ecf29e7b766e0dd9bb3dd6f14c6aeb786f0f61eab786e0de1bc3d56ecde1bc3d5919232b03caa22dc288b70922dda48b7639ede14eb78⟩,
⟨101,6,[w 19,w 18,w 23,w 10,w 7],hints 0x3a0f2a98bca39d5824648c39b58298c83398f2a463ca53adc27a37053b4464648c53b4467a47f53adc24637053adc21db7053b175e53ca53b1761dbd353adc1e537038edda87b763852464648c37f24687c7937adda46376376ddab0376372f75e53ca370f76b03cf36add9e537653af75b837053add8da37653add9b837653af754ebdd53ade24eb7853a6b24648c53aa764ec7653ade24637853ade1e537853af56b03d853af55e53d553ade2b037853af55b837053ade288b7853ade1b837853af5688bd553af55bb37653ade248b7853ade1bb37853af5648bd5⟩,
⟨102,4,[w 403,w 15,w 107,w 22,w 21],hints 0x6ed0eeb13767690ee38c3b958dd989435668c498934e65ec4989388764c49bc44087ede1bd37a6f10fdbc3b470cde18a312⟩,
⟨102,5,[w 403,w 15,w 22,w 21,w 26],hints 0x21dc6a877521da3b4a911aa20c3b7690edbb3b46ed2b14f4ac958ed1c2b763a4dd9bb5626ed54a1dc3baa558a9d376876dd9893b462522dc448c916ed19bb12710c49895626250d21dc358695899a312876c49894ac624d35bb34e69b2b197b126ecc49bc3886f1539da3b4a9ce21c3378768de1bc43b6f10feb144087f0ee1fb78ac4de21fb766f4de25637a6f0dd9bc43f9590fd4f29e628de189312⟩,
⟨102,5,[w 736,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876ddaa93856ecdda1dd4b6ecde1abb866f0de22043f6f0de9bd37887ec4a4631e624c4a1ab1c624c49bb316624cb98a3126aee21abb88ac10eeb043b922dd95237853cde1a6b12⟩,
⟨102,4,[w 15,w 20,w 107,w 430,w 21],hints 0x6ed0eeb03769230ee27c3baa4dd9bc44087ede1bd37a6f10fdbc49170cde18b42f86cc598931262ce2247b1665ecbeb5316⟩,
⟨102,4,[w 15,w 20,w 22,w 763,w 21],hints 0x6af0ee27c3b6ed0ee9cb766ed24648b766f11021fb786f0d5dc33786f4de9bc43f6250d58e312625231ab312624d398b312624cb98a312⟩,
⟨102,5,[w 15,w 20,w 22,w 430,w 21,w 26],hints 0x10edabc41876d5d4f3573ad5821dd60876d5e48c913ab2461dd39876dd9bb3786aee19bc3788810fdbc43f6f0de21fc3f6f0de21fb4d710d59a6b4d876d55a6b12625245a6b1669ade2b534d⟩,
⟨102,4,[w 15,w 20,w 22,w 735,w 26],hints 0x876d5e20c3b6ed549c2b766ed0ee48b766f0d5dc33786f11021fb786f4de9bc43f69b225ab34d624c498e34d69cd39a6b7669ade2b534d⟩,
⟨102,4,[w 15,w 20,w 22,w 734,w 26],hints 0x876d5e20c3b6ed245c2b766ed0eea5b766f0d5dc33786f11021fb786f4de9bc43f6252321bb126250ed8e312624d398b312624cb98a312⟩,
⟨102,4,[w 15,w 20,w 22,w 926,w 21],hints 0x6af0ee20c3b6ed0eea5b766ed245c2b766f11021fb786f0d5dc33786f4de9bc43f6250d58e312624e218f312624d398b312624cb98a312⟩,
⟨102,5,[w 517,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876ddaa93856ecdda1dd4b6ecde1abb866f0de22043f6f0de9bd37887ed35c435669ad361db5569ad39a6b7669ade2b534d3b4d5d4f3573b30ecec43b922dd95237853cde189312⟩,
⟨102,3,[w 15,w 20,w 107,w 377],hints 0x922dda27b766f4de9bc5626f124632378624dd98b31262519627312624cb98a312⟩,
⟨102,4,[w 15,w 20,w 22,w 377,w 26],hints 0x876d5e20c3b6af246489dc6ecdda9cc3b6f0d5e32378880de1bc562700de1bc43f6252318f3126250d5a6b12624d3a17b12624cb98a312⟩,
⟨102,4,[w 15,w 918,w 20,w 22,w 26],hints 0x6ed24631b766f0d5e323786f4de9bc43f876d5e20c3b876dda9cb76880de21fb786252318f312624d398b312624cb98a3126250d58e312⟩,
⟨102,4,[w 379,w 15,w 20,w 107,w 21],hints 0x248c3b89f0edbc44087ede1bc49170cde1894356a6c4989388922c498932e628c49bb43b3b8dd9bb491710dd9bd37a6f10fd8b312⟩,
⟨102,5,[w 379,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876d5e48c913bf2461dd39876de1abb866f0de22043f6f10fdbc37887ec4a4631e624c4a1ab1c624d3a48b12624cb98a312710d5dc43573bd0eceec3b6ecdd9bc43f6f10fda6b12⟩
]
def nb15 : Array Node := #[
⟨102,4,[w 15,w 20,w 841,w 21,w 26],hints 0x876d5e20c3b6ed245c2b766ed0ee9cb766f0d5dc33786f11021fb786f4de9bc43f6252318f3126250bd8e312624d398b312624cb98a312⟩,
⟨102,4,[w 580,w 15,w 20,w 21,w 26],hints 0x876d5e20c3b6f0d5dc33786f11021fb786252318f3126250d58e312624cb98a3126ed245c2b766ed0ee9cb766f4de9bc43f69cc498b312⟩,
⟨102,4,[w 495,w 15,w 20,w 22,w 21],hints 0x6ed0eea5b766f11021fb786f4de9bc43f6250d58e312624d398b312624cb98a3126af0ee20c3b922dd9c2b766aede1c3378918c498f312⟩,
⟨102,5,[w 958,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876dda48b856ecdda1dd4b6ecde1abb866f0de22043f6f0de9bd37887ec4a4631e624c4a1db1c624d398b312624cb98a3123c6d5d4f357ac10ecf13763c2dd95237853cde21a312⟩,
⟨102,5,[w 15,w 20,w 22,w 21,w 797,w 26],hints 0xd5dc43577111a9abc4f89f0ee1db76922e15bb376923245bb376aa54e5bb3786aee19bc37887f0fdbc37887f0fdbc37a6f4de21fc34710d5e1a3126255821a31c868dda1b376868de2b5378⟩,
⟨102,5,[w 477,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876dda48b856ecdda1dd4b6ecde1abb866f0de22043f6f0de9bd37887f0d1c43578690d61a43b868dda1b376868de2b53786aee21abb88ac10ee48b76922dd95237853cde189312⟩,
⟨102,5,[w 733,w 15,w 20,w 22,w 21,w 26],hints 0x11a9abc4f89edda48b856ecddaa95396ecde1abb866f0de21fc3f6f0de9bd37887ec4a4631e6250d6b0312624d398b312624cb98a3128d4d5e353578770eea9376aa4dda1fb7887ede21a312⟩,
⟨102,5,[w 15,w 20,w 478,w 22,w 21,w 26],hints 0x10edabc41876dda48b856ecdda1dd398d4d5e35357ac10eea93766f0d5dc33786f11021fb786f4de9bc43f6f1182303786252318f3126250d58e312624d398b31262513226312624cb98a312⟩,
⟨102,4,[w 15,w 20,w 107,w 21,w 383],hints 0x876dda48b766af54a27c4f6f4de9bc2c56f10fdc03786f0d5dc3378624d398b3126250d1a9b12624e21ab312624cb98a312⟩,
⟨102,4,[w 15,w 20,w 22,w 21,w 732],hints 0x876d5e27c3b6ed245abb766ed0ee9cb766f0d5dc33786f11021fb786f4de9bc43f624e21ab3126250d58e312624d398b312624cb98a312⟩,
⟨102,5,[w 15,w 20,w 22,w 21,w 383,w 26],hints 0xd5d4f3573d51a9abc4f89f0ee1db57aa4d5cf4b766ed582a95396f0d5dc337853cde1bc2c56f10fe1fb7887ede1bc43f6252318f312624d35a6b126250d21a312624d35a6b12624cb98a312⟩,
⟨102,4,[w 325,w 15,w 20,w 107,w 21],hints 0x1abc3baa50edbc44087ede1bc35770cde189435638c49893886acc498932e628c4ab03766ed245abb766f4de9bc43f69cc498b312⟩,
⟨102,5,[w 325,w 15,w 20,w 22,w 21,w 26],hints 0x10edabc41876d5ea93573d916ea943b6f0d5dc33786f11021fb7887ede1bc43f6252318f3126250d58e312624d35a6b12624cb98a3126af1a9abc6aac10edbb3766f10fdbc43f69ac49a6b12⟩,
⟨102,4,[w 15,w 20,w 22,w 731,w 21],hints 0x6af0ee20c3b6ed0eeb03766ed245c2b766f11021fb786f0d5dc33786f4de9bc43f6250d58e3126252318f312624d398b312624cb98a312⟩,
⟨102,5,[w 730,w 15,w 20,w 22,w 21,w 26],hints 0x11a9abc4f89edda48b856ed16eb03766f0d5dc33786f10fe1fb786f4de9bc43f6252318f3126250d21a312624d398b312624cb98a3123dcd5d4f3578770eea937687ede21fb78868c4a1a312⟩,
⟨102,4,[w 934,w 15,w 107,w 22,w 21],hints 0x6ed0eeb13766af0ee27c3b922dd989435638c498934e62cc49895686acc49bc44087ede1bd37a6f10fdc337865cc498a312⟩,
⟨102,5,[w 15,w 20,w 107,w 22,w 21],hints 0x1bb5606ec7b21dc3b3d3582b0376876dd9abd606af1aa1dc3b8d558227b578770ed4f29e922d5dbb3766f10edbc43fac11021fc3b87ede2b037887edd9bd37853cde9bc3766f10fd4f43f6f0e21bc1f06aed5d4f38870cde1abb78625581894348770d61a560638c4a1db1262477d8934d6ecd39a69d562cc49bb312624d5d89568710e22b43576acc49c43126247498932d6f0cb996a9e628c49bc312⟩,
⟨102,6,[w 15,w 20,w 22,w 21,w 26],hints 0x53d0ee3543b53d521abb5753d5223544153d0edabc3b53cdd9abb7653d2454f49153d245abb8553cdd8f8b763deddab03763db54a1dc3b3d754ab05393d0dda1db7653cde1c437853d539abb5753d539c438653cde1abb7853cde21db7853d0feb044053d0fe1dc3f53cde2b037853d0fdbb37a53cde248b7a53cde1bb37853d0fe48c3f53cc49abb1253d22dc448c53d22dabb1e53cc49c43123cec4ab03123cd0d21dc353cb0d2b031c3c8c4a1db123c0c4a48b123b6d35bb34e3aed3648b163a8c49bb31253cc48e9b1253ccb5bc32e53ccb54f31453cc49bc312⟩,
⟨103,5,[w 69,w 67,w 68,w 71,w 959,w 72],hints 0xf8a3c3e28f0f8a3c3e28f0f31e645d8f110e2eb236473f22ebae7531e23f3a9582ea5d4aa1753179d83a98baea5d4ddf65d2324632e918cb99748c65cf61ec32e7b0cb9973d865cea5eeb2e⟩,
⟨103,4,[w 69,w 67,w 68,w 71,w 523],hints 0x7991e24b3cc646c8dda45d874f322ebcc8bcea5d4c5e752f31e93a98baea5d4eb87b0cb9973d865cf61ec32e7b0cb9973d865cea5eeb2e⟩,
⟨103,4,[w 69,w 67,w 68,w 71,w 582],hints 0x7991e24b3cc6471e1da323646f31d73237531e23f3a9752f31e93a9758c8d9432865d2324632e65cf61ec32e65acb9973a665cea5eeb2e⟩,
⟨103,5,[w 729,w 69,w 67,w 68,w 71,w 72],hints 0xf323c4967991763c4438bb0ea2ebcc7531e23f3a9752f31e93a98baea5d4e0c65d2324632e65cf61ec32e7b0cb9973d865cea5eeb2e3eb1e0fa4789f8f3191b23753179d4c5e65cf61973d8⟩,
⟨103,5,[w 69,w 67,w 740,w 68,w 71,w 72],hints 0xf323c496798c8e3c3b4646f31d732388d1e27e3cc9f8f3288b237531e23f3a9752f31e93a9758c8d9432875344e89ba965d2324632e65cf61ec32e65acb9973a665d3e27c32e65cea5eeb2e⟩,
⟨103,5,[w 69,w 67,w 68,w 71,w 72,w 865],hints 0x11e23c3cc92d259e63cc92d259e632364711a88bb4a22f327dbcc582ea5d4aa075344ddbba9752f31e93a9a22ea5d4de77b0cb9973d865d2324632e65cf61ec32e7b0cb9973d865cea5eeb2e⟩,
⟨103,4,[w 69,w 67,w 68,w 599,w 72],hints 0x7991e24b3cc75d1e288bae646c8dd73cc7531e23f3a97fcea5d4bd275aea5d4eb665d2324632e7aecb99748c664cb9973d865cea5eeb2e⟩,
⟨103,5,[w 662,w 69,w 67,w 68,w 71,w 72],hints 0xf323c4967993ce88c78a22f327dbcc7531e23f3a9752f31e93a9a22ea5d4e1565d2324632e65cf61ec32e7b0cb9973d865cea5eeb2e88d1e1503cc3f2f3191b2375344dd4d1365cf61973d8⟩,
⟨103,5,[w 842,w 69,w 67,w 68,w 71,w 72],hints 0xf324b4967993ce23323646f31d732375344ddbba9752f31e93a9758c8d9432865d2324632e65cf61ec32e65acb9973a665cea5eeb2e8f11e24b3cc92cf3288b23542ea5503a9918cba4632e⟩,
⟨103,5,[w 69,w 67,w 68,w 71,w 72,w 542],hints 0x11e23c3cc798f8a4b2a06471762eb2364744688b236471762eb2375317a2f3a975344e89ba975317a2f3a9758c8d9432865cf61ec32e65d2324632e65cf61ec32e65acb9973a665cea5eeb2e⟩,
⟨103,5,[w 259,w 69,w 67,w 68,w 71,w 72],hints 0xd05f13cc64744688b23646f31d732375344e89ba9752f31e93a9758c8d9432865d2324632e65cf61ec32e65acb9973a665cea5eeb2e8f11e24b3cca22c8e88b23a26ea689ba9918cba4632e⟩,
⟨103,6,[w 69,w 67,w 68,w 71,w 72],hints 0x3faf31f13cc54125a3c4783f9259f1496540f323c3cc3f6c8e233233f54463c4783f1446233b43eec8e3c323540c8e7e3233ed175e63cc3e71767e3ae540c8de6323540ea65dba954144e3c47854344e5dc7e542ea63c3a9540ea5ff3a9543179e63cc543179ff3d2540ea5e63a9542b05d2bac542ea591b23542ea5d2b28542a8591b28542cba3c32e5432323648c5432323c48c542cba3632e540cb9e632e542f628cbd8542f61e63d8540cba8cb2e542f6191b2d542cb9d2b2e542cb991b2e542f61d2ba6542cb950b2e543015d4ba954301550bdd542cb9d4b2e⟩,
⟨104,5,[w 141,w 116,w 147,w 773,w 121,w 177],hints 0xf9a464857cd56e4655b919039f340e7ccdca463896e4dc9f343b6e524db9376918e2dbb3767cd039bb4916ecdc9bb56b6f12323c3786f0fc9f7b787dede1bc3ef6e4de1bc3ef6ecde1bc3ef⟩,
⟨104,4,[w 158,w 257,w 141,w 116,w 121],hints 0x1bb3ec81cdd9bc3f27dede1bd37a6f0fbe463ec912fb246376904dda46378900de1b93ec81cdca48b7682ade1b93786e5232adb72⟩
]
def nb16 : Array Node := #[
⟨104,5,[w 158,w 141,w 116,w 147,w 121,w 177],hints 0xf9a464857cc8024647f9190edf33ec7d8dda4638b6ecdd9f340e6ecdbdbb4936f12323c3786f0fc9f7b787dede1bc3ef6ecde1bc3efab7232adc8c81cf9a073e66e4dca48b7682ade20ab78⟩,
⟨104,4,[w 257,w 772,w 116,w 147,w 121],hints 0x6e4f99f63726ecf99f53766e4dd9bb4ac6f0fc9f7b786e4de1bc3ef6ecde1bc3ef918f9a42be68fedca463768f4dda3c378⟩,
⟨104,5,[w 257,w 141,w 116,w 147,w 121],hints 0x1b943b6e4a8df33e65470edf63727ccdc9bb40e6eca8df33e6547039f53767ccdda48b726e4dd9003766ecdc9bb491553245bc3e66f0fbeb03f27def99f7b78ac0de1f7b726e4de331b786f0dc9bc3efcc6fbdf7b766ecde248b786f0dd9bc3ef922fbe465609194c9f33e6a6558242c8c7ccf9afcaa38ff231b93729192464655b6ecddaadc918f5231bb37691880a4649e6f0de24f6638f1231bc378⟩,
⟨104,6,[w 141,w 116,w 147,w 121,w 177],hints 0x546f9a993e65475824648c54758299485546f9a463e6546dc901b7254724e4648c54724d51c7f546dca46372546dca1db72547505f33e65475061dbec546dc9f3372546ddaadb765472464648c547246adc7a546dda46376546dda07376546a8df33e6546a8e073ea546dd9f3376553245b9372402dda49b763fedd9b937655324649c915bede24f3785bf4924648c5bf4924f4785bede2463785bede1f33785befbeb03f25befbdf33ef5bede2b03785befbdb93725bede249b785bede1b93785befbe49bef5befbdbb3765bede248b785bede1bb3785befbe48bef⟩,
⟨105,6,[w 293,w 44,w 164,w 42,w 65,w 62,w 39],hints 0x1e54757c0f2a09c758f704dfe3ca7a0f41eac758f0f55e53d57ab341eac027b6f560bc75a6505df33ca82705e0bccd7def55f7bd57e5232463f2794fc9e548c7e504e47bf27aafc9eac167e0fc9f941799322e45c75798f31e548b91704e5fc137aafbdeabefa7b05dec3d8⟩,
⟨105,7,[w 293,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x3caa64f2aa44758eb522994857951d5e541397304e66c758eb3365cc7b8271d609ccd7f8ff209bca79504dfe3d099af29e83d593cf56684758eb3424f4787ab1d5eacd0794f29ead607aaf55e53d59a1582683d5826f560156580500a09bdb7ab595eac178eb05eb44c798f5a23ac7582f31e0bad87ccf9a0bbca79505df33e640af29e52d882704e0bccd82f05e09c1753933666d687defbe0bbd57ab05df7befad0f55eabf28eafca4655b9192323ac8c7e556df948c794f29f940e7e4fc9e53ca91903a07bf299afca6041382730266c917e504df948c7aaf55f94157e4fc9eabd59190560b2f55eafc1f92f57e4bd60bc17c1d31e63ad28eb1d5694c798f83a3ac755eef29e52d87ccf99733ca794b61f33e653933666ad882704d6d4cd99ab6209c13c1cf55eaad27defbd693d57ab839f7bef5eabd645af582f05d7aaf57b0bd5f93d8⟩,
⟨105,5,[w 502,w 44,w 66,w 42,w 62,w 39],hints 0x7951d6443ca7ab1d63c3d5794f55eacd08eb22e45cc97ccf29e63cc7def55ebbd77b1232463d8794f61ec40f7aaf61ec4157b0fc9ecbd88271d63dc1381cf29e83d082af560abd582f05e09c8b826f6248bd8⟩,
⟨105,6,[w 44,w 937,w 66,w 42,w 65,w 62,w 39],hints 0x20747583d03a09c758f704e07413827335eac758f0f56073d57ab341eac027b6f563ac8b9173260740c81d22e09cbf82722df7bd57aef5e99475a651d5e53ca40f04d6d4137ab055eac15a7b22e0bc177b1232463d8918f61ec40f7b1015eebd87aaf61ec4157b0fc2463d87e4f61ec48c⟩,
⟨105,7,[w 160,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x3caa64f2aa44758eb522994857951d5e541397304e66c758eb3365cc7b8271d609ccd7f8ff209bca79504dfe3d099af29e83d593cf56684758eb3424f4787ab1d5eacd0794f29ead607aaf55e53d59a1582683d5826f560156580500a09bdb7ab595eae418eb1d645cc791722e3ac8bc8331e64c8b7ccf9a9ebca7954f5f33cc916f29e648b82704e5fccd97f2fe09c1391733645c8b7defbe553d57ab2a9f7bd7916f55ebbd88eaf6269d5b9a734e3ac757b156dec4d3794f29ec40e7b0f61e53d89a703a073d899af6202c1380b01666bdd7b104dec6417aaf55ec4157b0f61eabd8c830560aaf55eafc17ac8b916f617abd8c8356eadad28eb1d56955bab79063ac7541103a072f7794f297bc0e81ca89e53ca54504e09ada99b3356d413826a8a66ccdc830560aad27aaf556941582b905eabd55eabd60baf591705d7aaf57e4bd5ec3d8⟩,
⟨105,6,[w 380,w 44,w 164,w 66,w 42,w 65,w 39],hints 0x209c758f704deac758f0f55eac027b6f563ac8b91732609cbf82722df7bd57def560747583d03a09c0e827335f7bd57def560bc177b14fa3abd87b1015e7bd87aaf61ec4167b0fc9e5bd87b0fc9f93d8794f823abca7a0f41fe3ca9a0f55e53d5798f3245bca7ccf2a463d8⟩,
⟨105,7,[w 380,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x40ea6503ab04758eb5829941e81d1d60741397304e66c758eb3365cc7b8271d609ccd81d03a09e2482704e0741399b89266bd593cf56684758eb3424f4787ab1d5eacd081d039ead607aaf56073d59a1582683d5826f560156580500a09bdb7ab595eac178eb05e45cc791722e3ac8b82f31e0bc8b81d03a0bae682f05e0741791682a45c8b82704e0bccd82f05e09c1791733645c8b7defbe0bbd57ab05df7bd7916f55ebbd88eaf629f55ba7d4fa3ac757b156dec2f75eef25ec2f77b0bde0740e7b1335ec40582701602ccd7baf6209bd8a7cf55eabd882af61ec3d57b14fa0ac167b122dec3f282efc9f948b7b2f620bbd8c451d63aad2a654c9694758eb88a99532be6bdde52f381cf2b124cd99abce09c135e733666e2482704f114d09a0b49eabd55a5342686227aaf557ac8b916b620bc175b122e45af582f05edf2f7918bcdec3d8⟩,
⟨105,5,[w 698,w 44,w 66,w 42,w 62,w 39],hints 0x7951ee443ca7ab1ee3f3d5794f55eacd082f22e45c177d6f29e93d27def55ebbd77b1232463d8794f61ec48c7aaf61ec4157b0fc9ecbd88271ee66c137f8f29e83d0804f55edbd582f04e0bc8b80af61eebd8⟩,
⟨105,6,[w 771,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x1e547590af2a09c758f704dfe3ca7a0f41eac758f0f55e53d57ab341eac027b6f560bcc78eb05df33ca7ccf2a09c1782f335f7bd57def55ec48c918f61e53d87b1231ec4057baf61eabd87b1055ec4177b2f623acc78eb31df33ca7ccf29064135e704df7bd57def5645c177e4f62463d8⟩,
⟨105,7,[w 162,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x3caa64f2aa44758eb522994857951d5e541397304e66c758eb3365cc7b8271d609ccd7f8ff209bca79504dfe3d099af29e83d593cf56684758eb3424f4787ab1d5eacd0794f29eae597aaf55e53d59a1966683d5826f560156580500a09bdb7ab595eac178eb05e45cc791722e3ac8b82f31e0bc8b7ccf9a0bbca79505df33cc916f29e648b82704e0bccd82f05e09c1791733645c8b7defbe0bbd57ab05df7bd7916f55ebe598eb1d64655b9192323ac8ccb356eadaf75eef257bbca7952317bc8c919336464c082704e604cd92323209c13918f55eacab82b05655bd57ab2320ac159a722e45c8c82f05e4648b91934e0bc17cb356eadad28eb1d56955bab79663ac75b7cbde072f3794f2b2d413826bce66ccd5e704e09e5a99b3372cc1582ab49eabd55a50560ae597aaf5506c1782ebd645c8b5eb05e0baa291722ef9af77b0bce463d8⟩,
⟨105,7,[w 44,w 164,w 66,w 42,w 65,w 62,w 39],hints 0x3caa64f2aa44758eb522993e07951d5e541397304e66c758eb3365cc7b8271d609ccd7f8ff209bca79504dfe3d099af29e83d593cf56684758eb3424f4787ab1d5eacd0794f29eadc67aaf55e53d59a171a683d5826f560156580500a09bdb7ab595eadc68eb1d645cc791722e3ac8bb8d31e64c8b5b122d733ca794b996c3cc91704e09cbf99b2fe5fc1382722e66c8b916fbdf7caa7aaf56553ef7df22deabd5b8d4ca992d28eb1d569532a6571a3ac75cc8b61f32f3794f2ae3c13826bce66ccd5e704e09dc799b336e33ef7deb49eabd55a4fbdf7dc67aaf57152e682ebce45c177b11d5ec48cab723246475918f62adbd8918f29e53d8414f61ec3ca7b1232e0c8c7b1335ec40582701602ccd7baf6209bd8918f55eabd882af61ec3d57b12320ac167b122dec3f240afc9f948b7e4f62dfbd87b0a89ec3f25eafc9f92a27e4f617abd8⟩,
⟨105,6,[w 628,w 44,w 66,w 42,w 65,w 62,w 39],hints 0x1f347590af9a09c758f704e073e67d6fadeac758f0f55f33d57ab341eac027b6f560bcc78eb05df3417798f3209c1782f335f7bd57aef5e3acd38eb56df340e7cd03a66c139a704deac157ab05669c179a905e3acc78eb31de53ca7cd0394f4135e704deac157ab05645c17a7b05dec3d8⟩,
⟨105,7,[w 44,w 66,w 42,w 65,w 62,w 867,w 39],hints 0x5f88eb1d5694c798eb4a3ac75bf131e63be6a64f9ab04758eb582994857cd1d5f32d8c54f29f32f379504e5cc1399b1d63accd9731ee09c7582733579ccd8277ea09c135e704e66dfa99b3360740e826f99f341381cfae66be67d6f564f3d59a11d63acd093d1e1eac757ab341694d07ab7e1eabd55a4f56685f89a1341f33e67ab581eabd57ccf56685609a0f5609bd580559601402826f6dead657ab05e3ac17a7b31e63d3d8eb1d60bcc782eb633248b82ebce0bad87ccf9a0bad882eb996c3cca7b04e09c1799b05e0bc1382f4f666ccda7afbdf7c177aaf560bbef7af4f5eabd77b11d5ec48cab723246475918f62adbd89a6bd669bd85b0f61ec2f57b134d084d3918f99f33d881cf61ec3e67b12320740f7b1335ec40582701602ccd7baf6209bd8918f55eabd882af61ec3d57b12320ac167b14f5ec3f282efc9f953d7b2f620bbd8⟩,
⟨105,8,[w 44,w 66,w 42,w 65,w 62,w 39],hints 0x5a4f2a993ca5a55223ac755a5522994855a4f2a3abca5e704e5cc135e73363ac755e73365cc7b5e704e3ac135e7335fe3fc5e704de53ca5e704dfe3d05e7335e53d05a4f564f3d55a53423ac755a53424f4785a4f563abd55a5341e53ca5a4f56b03d55a4f55e53d55a5342b04d05e6f5609bd55e700ab2c025e700a09bdb5e6f56b2bd55a505e3ac175a522e63c8b5a522e3ac8b5a505e63c175f522df33e65f505de53ca42305df33cc41f22de53cc5e722e09c135e705e66c175e705e09c175e722e66c8b5a522df7bef5a505deabd55a505df7bd75a522deabd75a4f623abd85a5232adc8c5a52323ac8c5a4f62adbd841d231e53ca416f62073d85eef61e53d85ef2320740f5e6f6266bd85e701609c055e701666bdd5e6f6209bd85a5231eabd55a4f620abd85a4f61eabd85a52320ac16412f6245bd840cfca0bbf25eafca45bd95eaf620bbd8⟩,
⟨106,7,[w 562,w 178,w 156,w 157,w 167,w 123,w 169],hints 0x5bdab756e6f4758eb37aadccbb7b1d63ab06b82c1ad04758eb682e0c6a60d1d583306b82c1a24cde893126e0b9a60d37983392972e4a66c758eb3365cc7b7251d5c93929bce4a09dc382704e6f41372570dc94136b8d71c930660ce49ae30d826c1986b9593ce56684758eb3424f47872b1d5cab959bce560adc282b0566f41572b709cac15646c8dcab0660ce5591b0982ac1984dc2724e49cac4a72ae55c9395b8712a25b118eac4645cc791922e3ac8b62331d88b1154ac454d4de9bca694d31b916c198931171cc4988b0662322dc739062304d88b64724d91b241362ec45c931162305588b2d72acb596c15628c45cab115b956eadae88eb1d54d55bab6b723ac75cbaa9607af79bd03d7bc4989370583306b8312624af760cc1ae1c13826bf1c93925f904e09dc3724e4ae141582abe5cab955f30560adc272ae5713a9a82ebdd88b11⟩,
⟨106,7,[w 966,w 178,w 156,w 157,w 167,w 123,w 169],hints 0x40fab703e4bc758eb25eadc8481f1d607b06cbac1ad04758eb6832ec6a60d1d58330663ac1a24c0f81f1258eb1960d03d83392972e4a66c758eb3365cc7b7251d5c939281ee4a09b1d82704e07c13724c75c94136b8d71c930660ce49ae30d826c1986b9593ce56684758eb3424f47872b1d5cab9581ee560ab1d82b05607c1572ac75cac15646c8dcab0660ce5591b0982ac1984e5e724e49cac4a72ae55c9395cbf12a25b118eac4645cc791922e3ac8b62331d88a9a5350354d40f81ec4552b11916c198931171cc4988b0662322dc739062304d88b64724d91b241362ec45c931162305588b2d72acb596c15628c45cab115b8a696e2e88eb1d54d2a554cb723ac75b82a966f2f781f03d7bc5d8bb97583306cbb1762eaf760cc1b2fc5e8bcbf1c93925f917a2f65f724e4b2f4608c0be5cab955f31823065e72ae56faa9a82ebdd88b11⟩,
⟨106,8,[w 178,w 156,w 157,w 167,w 123,w 169],hints 0x5b903eadc0f53525e3ac7553525eadc845b903e3ac0f5eec197bb065ef6823ac755ef6817bc6a5eec1a3ab065eec198eb065ef12607c0f5ef1258eb195eec1a07b065f8e4a5cb925f93363ac755f93365cc7b5f8e4a3ab925f8e4a07b925f904d8ec135f904e07c135f8e498eb925ef04dae35c5eee49833065eee49ae30d5ef04d8330d5f2e564f3955f33423ac755f33424f4785f2e563ab955f2e5607b955f30558ec155f305607c155f2e558eb955ef05591b235eee55833065eee5591b095ef055833095f2be5c93925f2e56253955f2e55c93955f2bf22544b5b8c463ab1154d22e63c8c54d22e3ac8b5b8c4663b11428c4607b1153505e6f41753505e07c17426c466f3115ef05d833125eec45c73125eec45833115ef05dc73905f8c4609b115f8d91c93645f8d9209b175f8c45c93115f2c460ab115f2cb5cab2d5f2cb60ab145f2c45cab11⟩,
⟨107,6,[w 40,w 33,w 24,w 57,w 770,w 48,w 37],hints 0x1e547590af2aadc75ab71d6073ca81cf29a2c756aed15a2bca6a4d15833066ed1d5c5b766ecf29e7b767badd9bb3dd68add98630c6f11d63c3786f0f61eab787aade1bc3d574ad15a3b476ecde1bc3d562323245b11622f29e631182ec4588c8b68ac4588b72622d358b311622cb58a311⟩,
⟨107,7,[w 313,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3caa64f2aa44758eb522994857951d5e5306534c1a88c758eb446d835760d1d583306876c1a183ca7950c21db1a60cf2983376ab6dda91c758eb48eadb8b6ed1d5bb37681cdd9eebca794f76073cf6ecf29bb3dd68ad15bb30660cdd9a2b457bac198337893cde2924758eb4924f4786f11d5bc378794de1ead607b0f55e53d56f1581bc3d5646c8dbc30660cde191b097aac1984bd56ecdd9bc5a96f0de1bb3787ab6a5eab118eac4645dd391922e3ac8b622a6988b117ccc461a3ca7950d1f33cc622f2988c8b60cc4988b70624c4583311916dc1b8311552c454d3766eca694d316622fbd88b2d6f0cb596bef628c45bc3115b356eadae58eb1d572d5bab6b663ac755b703a072e7794f2973c0e81cb6de53ca5c8d15a2abd60cc190b34568ab7d83306c8caa648af66ecddad4c1582abd9bc3785ed0560ada96f0de309a9a69abd988b11⟩,
⟨107,6,[w 40,w 969,w 33,w 24,w 57,w 37],hints 0x60ca69835118eb1d688eec6aec1a3ab066ed56dbb4918eb1d648d5b8f4dda3ab76922d15a2b7660cc19bb3456192458330c6f1279bc5248eb1d69249e8f0de23ab787aac8d91b7860cc19bc323612f55833097aadd9bb378922de1bc3766f0f5648bd57954c9e55488eb1d6a453290af2a3abca7950c1e543b60cc1a1dc30634f2983306794b6de540e6ecdda072db79ef29bb376ac0f55ec3ca6f0de1e53d57ab581bc3786231d588c8bdd723245c75916c454d311916c19893116e0c4988b0662322db837262324588b4d6ecd35a6c9162cc45bb311622fbd88b2d6f0cb596bef628c45bc311622f9988c34794f2a1a3e6798c45e5311⟩,
⟨107,7,[w 769,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3caa64f2aa44758eb522994857951d5e5306534c1a88c758eb44727b5760d1d583306876c1a183ca7950c21db1a60cf2983642ab756e48c758eb246adc7ac851d63d49181d0394d3ca794a6a073ea922f29e549168ad1554b0660ca69a2b0c922c198637893cde2924758eb4924f4786f11d5bc378794de1ead607b0f55e53d56f1581bc3d5646c8dbc30660cde191b097aac1984bd595cf55bc4916f0de2573787ab245eab118eac4645e3691922e3ac8b622a6988b117ccc461a3ca7950d1f33cc622f2988c8b60cc4988b70624c4583311916dc1b829a534d294d491922c4554b11622fbd88b2d6f0cb596bef628c45bc3115fea697fae58eb1d572aa953cbfe3ac755b6aa50c2e7794f2973a9a534b6de53ca5c8dc1b82df60cc1954b706e0b9183306b52aa5bb2f6922ddb233786f0bd9eabd55ecde1bc6467aaf56f2a9a69abd988b11⟩,
⟨107,6,[w 420,w 401,w 40,w 33,w 24,w 48,w 37],hints 0x7a71d642bd36ed1d5c2b766ecf4e073766f11d63c3786f0f61eab786f4de9bc3d56253e18f312624f4d8c312624d398b312624cb983b126e11d6903706e0f4e073707badda0ab786e0de1b8312688c498361e8eac198331a7ccc1983376686c1984b09646c1a0bb1260cd1799306⟩,
⟨107,7,[w 420,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3caa64f2aa44758eb522994857951d5e537053cdc2904758eb482e73886e11d5b8370876dc22ebca7951761dbd36e0f29b8376ab6dda48c758eb246adc7a6ed1d5bb37681cdd9eebca794f76073cf6ecf29bb3dd6e0dc1bb21a6ecdd9b83767baa79eeb7893cde2924758eb4924f4786f11d5bc378794de1ead607b0f55e53d56f1581bc3d56e0dc1bc6176f0de1b83787ab85deabd56ecdd9bc4916f0de1bb3787ab245eab118eac467be729ef3de3ac75622aa588b117ccc461a3ca7950d1f33e6622f2988b02604c4988b02622c09b837062324588b4d6ecd35a6c9162cc45bb311622fbd88b2d6f0cb596bef628c45bc3115b31d63aaffce4bfd7fc758eab6554ad95b6f99f32e5794f2973be67ccb6de53cabd2c09832f66e0c1954c91922a69bb37653524648abd6ecddb0bbef7debd9bc3785ecfbdf7e176f0de2d7b0282ebd988b11⟩,
⟨107,6,[w 768,w 40,w 33,w 57,w 48,w 37],hints 0x7954cde55488eb1d6a453390ef2a3abca60ca69835118eb1d688ee96aec1a3ab0660d0ed83432794f2a1943b634c19e53066f1279bc5248eb1d69249e8f0de23ab786f0f29bc3d5dcaf61eabca7aade372b787aac8d91b7860cc19bc323612f55833096231d588c8bdcd23245c75916c454d311622f9988c34794f2a1a3e6798c45e5311916c19893116e0c4988b0662322db8372622fbd88b2d6f0cb596bef628c45bc3116eca69bb4918eb1d648aa38f4dda3ab766ecb6dbb3dd794f29eea9a79edd9e53767bad15a2b7660cc19bb345618f758330c922de1bc3767aadd9bb3786f1245eabd56ecd35a6c91622c4648b4d62cdd988b11⟩,
⟨107,6,[w 40,w 33,w 24,w 57,w 939,w 48,w 37],hints 0x1e54757c0f2a99475a651d5f33ca876f2a18475ddb0c21dbca634c69833066ed1d63d3766ecf29e7b767badd9bb3dd7badd9bb3dd6f11d63c3786f0f61eab787aade1bc3d57aade1bc3d56ecde1bc3d562323245b11622f29e631182ec4588c8b860c4588c8b622d358b311622cb58a311⟩,
⟨107,7,[w 840,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3caa64f2aa44758eb522993e07951d5e5306534c1a88c758eb446e235760d1d583306876c1a183ca7950c21dbd360cf2983376ab6dda48c758eb246adc7a6ed1d5bb3765b6dd9eebca794f754d3cf6ecf29bb3dd68ad15bb30660cdd9a2b0c7bac198637893cde2924758eb4924f4786f11d5bc378794de1eadc07b0f55e53d56f1701bc3d5646c8dbc30660cde191b097aac1984bd56ecdd9bc4916f0de1bb3787ab245eab118eac4645ddc91922e3ac8b622a6988b115b6c456dbca794b6d4d3cc916c19893116e0c4988b0662322db837262324588b4d6ecd35a6c9162cc45bb311622fbd88b2d6f0cb596bef628c45bc3115b34ca992ff8eb1d57fd32a64b663ac75cb8b6df32f6794f2981430860b6d8330643b0c21830260cc194d2db438b6dbb376534b6d4d2db6ecddae03ef7debd9bc3785ecfbdf7dc06f0de3132db82ebd988b11⟩,
⟨107,7,[w 767,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3e6a64f9ab04758eb582994857cd1d5f3306534c1a88c758eb4473035760d1d5833065b6c1a183e67cd0c14d31a60cf9983376ab6dda48c758eb246adc7a6ed1d5bb37681cdd9eebe67ccf76073ea6ecf99bb3dd68ad15bb30660cdd9a2b0c7bac198637893cde2924758eb4924f4786f11d5bc3787ccde1ead607aaf55f33d56f1581bc3d5646c8dbc30660cde191b097aac1984bd56ecdd9bc4916f0de1bb3787ab245eab118eac4645e3f91922e3ac8b622a6988adb534f956dbe67ccc456db11916c19893116e0c4988b0662322db837262324588b4d6ecd35a6c9162cc45bb311622fbd88b2d6f0cb596bef628c45bc3115feb6d7fadb8eb1d572adb53cbfe3ac75b80b6de52f67ccf297245d8bac09833066051762eadb60cc194d3dd7bab6dbb376534f75eeadb6ecddb2e3d57aabd9bc3785ecf55eae5c6f0de2fa2db82ebd988b11⟩,
⟨107,6,[w 722,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x1e547590af2983475710c19833ca634c19bb475716dd9bb3ca79edd9a1b066ecc19bc4758f0de1bc3d87aade191b06612c25bb3786f0f560bd688eb05df33ca7ccf298337060cdcab237682edd9f7b787dede23ad5b8eb56df33ca7ccf298334560cdc372376922dd9f7b787dede188b11⟩
]
def nb17 : Array Node := #[
⟨107,7,[w 401,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x3caa64f2aa44758eb522994857951d5e5306c5cc1b174758eb8baec5d860d1d583306876c1a183ca7950c21db1a60cf2983376ab6dda91c758eb48eadb8b6ed1d5bb37681cdd94d3ca794a6a0740e6ecf29bb2e4534d0dbb29a6ecb91833066f1279bc5248eb1d69249e8f0de23ab786f0f29bc3d5ac0f61eabca7aade2b03787aac8d91b7860cc19bc323612f55833097aadd9bb378c3ade1bc3766f0f570ebd56231d588c8bc3d23245c75916c4717311622f9988c17794f2a0bbe6798c45e531182ec1989311434c4988b0662305f0fc17622aa588b4d6ecd35a6a9a62cc45bb311622fbd88b2d6f0cb596bef628c45bc3115f756eade2e8eb1d71755bab6bee3ac755b703a072e5794f2973c0e81cb6de53cabe0a69a2af660cc1adcae47babd9bb376c3b0560aaf66f0de17b41582b875bc37844105e0bb02622c458141782eaf588b11⟩,
⟨107,7,[w 766,w 40,w 33,w 24,w 57,w 48,w 37],hints 0x43ba650eecac758eb656994428771d61db06ce8c1a88c758eb446eeb5760d1d5832db5c90b96dc3b876c196db066ed56dbb4918eb1d648d5b8f4dda3ab766ecb6dbb3dd876f75eea9a7badda1db767bad15a2b7660cc19bb345618f758330c6f1279bc5248eb1d69249e8f0de23ab786f10edbc3d5ccef55eac3b7aade333b787aac8d91b7860cc19bc323612f55833097aadd9bb378922de1bc3766f0f5648bd56231d588c8bcd123245c75916c473a311622b6d88c1787705e0ba9a82ec461db1182ec19893116e0c4988b0662305db837262324588b4d6ecd35a6c9162cc45bb311622fbd88b2d6f0cb596bef628c45bc3115f74ca996748eb1d73a532a64bee3ac75b98b6de52f6876f2afeadb860bd983306534f75eeadb6ecdd94d3dd7bab6dbb376ccef55eaaf66f0de17b3d57ab99dbc37859d05e0bb02622c458141782eb6d88b11⟩,
⟨107,8,[w 40,w 33,w 24,w 57,w 48,w 37],hints 0x5f6f2a993ca5f75223ac755f7522994855f6f2a3abca5f6c197db065f74463ac755f7445803575f6c1a3ab06444c1a1db065350c1e53ca5350c21db1a53cc19e53065f6ddaadb765f72463ac755f7246adc7a5f6dda3ab76534dda07376534f75e53ca534f76073cf534dd9e5376534f75a2b45442dd983306534dd9a2b0c53cf758330c5ecde24f3785ed4923ac755ed4924f4785ecde23ab785ecde1e53785ecf56b03d85ecf55e53d55ecde2b03785ecf5591b235ecde1833065ecde191b095ecf55833095ecf55bb3765ecde248b785ecde1bb3785ecf5648bd55f6c463ab115f722d7fc8c5f722e3ac8b5f6c457db1143ec45f331153505de53ca53505df33cc43cc45e531153d05d83312436c45b8312604c458331153d05db8372432c4648b11534d35bb34d534d3648b1642ec45bb3115ecc45f7b115eccb5bc32d5eccb5f7b145ecc45bc311⟩,
⟨108,8,[w 765,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370560d4463ac75a23c15abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35f7c9e7df6963ac75b4b27a3c3ef8eafbed2bca794fbeb03ef7def29e529aac1581f7b23647c1583306e0ac8d84bef60cc25f7b756eb09da5b4b84edd5babef696d2d88c7562322e63c8b9171d645b1198ec4588be662305de53ca82ef99f3311794c460bb0660cc45b8311622c1988c176e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef62305ed2b2982efbdf7b115bcc4589475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c49893ef624f62d2b2a7b0fbdec3125a6c49ec311622c49a6b12624c45893d869ad397dcc798eb4a3ac755a531e63afb8eb1d57cbca794b4df33e65a6f29e52f97ccf9981b706e1c1583306e0adc1b830360cc197b3756eabcda5b4b5e6dd5baaf6696d2f4aaf56f0c0df7b78e0305e0be57622c46f8c1765ba6d88b11de6f61ec650624c4af53d865da6989312⟩,
⟨108,8,[w 208,w 474,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298367660d4463ac75a239d9abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35cac9e72b3423ac759a127a3c3958eae55cabca72af56b03d57aaf29eab95ac0e55eab23646e558330672ac8d84bd560cc25eab756eae55a5b4b72add5babd5696d2da747569d45e63cc7a2f1d63ab4e98ed39a73e669d05de53ca82ef99f334e794d3a0bb0660cd39b834e69cc19834176e0dc94d34b696d39bab4e69cd2da729a6eaddda73ef69d05dcab9582efbdeb34e72ad398947562523263c8c9191d64631298ec49893e66250d5e53ca86af99f3312794c4a4630660cc49a2b12624c198948c68ad19895a8625301a5b4b9816a248b12696c49893ef6256a1cab2a5ecfbdf7b1272ac4b965a8622c49a73127b0a69ec4d38eb1d669da59a6f623abd89a703a073d8794f61ec40e7b134de53ca7b0dc1b8c4060cc1a203706e0f61833067b0dd5bb405696d2e02b756eaf61a5b4bcf0a69bcbd872ade5ec4177b0bd5a734e5eb05e0bbd869cd3ad460e65cf6189312⟩,
⟨108,9,[w 474,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x534f2a993cab4b5223ac75b4b52299485534f2a3abcab54c1ad5306b554463ac75b55446d5357b54c1a3ab06b54c1a1db06b550c1e53cab550c21db1ab54c19e5306b4ed2e5cb4bb4b3363ac75b4f3365cc7b534d2e3ab4bb4ed2dfe34b53504de53cab4f04dfe3d0534d2de534bb5504da2b45b54d2d83306b54d2da2b0db5504d8330db4ade24f378b4b3423ac75b4b3424f478b4ade23ab78b4ade1e5378534f56b03d5b4af55e53d5534de2b0378b54f5591b23b54de183306b54de191b09b54f5583309b4af55bab75b4ede1a5b4bb4ede1bab4c534f55a5b4c534d363ab4db4b45a63cc7b4b45a3ac75534d3663b4d534d35f334d53505de53ca53505df33e6534d35e534db5505d83306b54d35b834db54d3583306b5505db8372534a69a5b4bb4ed35bab4db4ed35a5b4d534a69bab77536d35f7b4db4b05dbc378b4b05df7bef536d35bc34d534f623abd8b4b34eadcd3b4b34e3ac75534f62adbd853534de53ca534f62073d8534f61e53d853534e0740eb54f6183306b55101a2b45b5510183306b54f61a2b45534f61c9392b4f015a5b4bc33015c9376c32f61a5b4b534895cab95b4af61bc378b4af61cab79534a69bc3795eaf617abd85eabd5a6b4d5eabd57ab4e5eabee3ac755eabd663cc75eab4a3ac755eabd663cc75eaa69f33e65eabd5e53ca5eaa69f33e65eabd5e53cab54c0d83306b556a9a2b45b556a983306b54c0da2b455eac157ab05b4ebcda5b4bb4ebcd7aaf35eabd5a5b4b5ea891f7bef5eabd5bc3785eabd9f7bef5eabd5bc3785eb91d7ab11b4ebcda6b115eaa697ab12b4ebcdec312⟩,
⟨108,8,[w 2,w 92,w 3,w 210,w 5,w 6,w 0,w 4,w 1],hints 0x7951d5f03ca60d1d5abb0660cf29e9b066971d63db4b696f29e834b68ac1986b0d6f11d63c3786f0f55eab78646c1984b096ead2da634c8eb71a3aa9a794a69e52fa60cdc183370696dd5a5b7572ade1cab7862322e45b11622f29e6306622c45b83116c8c5d88b1165ac5188b4d6234ca3ad328eaf99e543060d0c18341369704da5bef6f0fbdbc2f76070d188b12919231893127e4f2989306624c49a3312696e498931265cc55893d8624c458934e624fc9f9312⟩,
⟨108,8,[w 2,w 3,w 764,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298369660d4463ac75a23a59abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f14923ac75a4927a4f3788eade1bc3ca6f1182b04608c0f29e5378ac0de347b23646de1833066f0c8d91e8f60cc1af03756eade1a5b4b6f0dd5bc2d8696d2d7dc9e93cb4a3ac755a527a4f2fb8eb1d56a3ca794be6b05605f2f29e52d4ac158181b23647a5983306d2cc8d91b0360cc1954392725885a5b4bbe4e49c92d8696d2f862f572ac0dbc3786231d588c8b98f22e45c75916c4663b11622f9988c34794f2a1a3e6798c45e5311916c19833116e0c4588b0662322db8370622d2d88b4d6ead35a6b4b62ec45bab11622b6188b2d6f0cb596de065ac45bc311623a6988b2dc40cb596ec765ac46dd3116251d58948cab723246475918c4aadb12624f29893f281cfc9f93ca794c4a073127e4c198331268ac4989306624fc9a2b46624e49894c0696d2e60392724c49a5b12624b818932e6f0cb9975e065cc49bc312625a6d8932ec30cb9976be65cc4ad8b125eac4588b1269ac4989311624bd5a6b4e⟩,
⟨108,8,[w 2,w 3,w 921,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298369f60d4463ac75a23a7dabb068eac198343b60d0c1e53ca8610ed8d306794c19bacb96eb48a3ac75a452e65cb758eadd5babfc6eb179e53ca8bcff1fe375794dd6f1b4568add5833066ead15a2de360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade2f1b786f0dd5bc3d55b0f557dcb9972bfe3ac755a52e65cafb8eb1d56a3fc7f8bf1e53ca5f8ff1fe2d4794f2981b4568ba7d83306d3ed15a2b0360cc1b8d2f5696c0dbab4b5bae55caaf66f0de17b39572ab61bc3786231d588c8b98f22e45c75916c4663b11622f9988c34794f2a1a3e6798c45e5311916c19833116e0c4588b0662322db8370622bf588b646ead91b25e36c8c45bab11622fbd88b2d6f0cb596bef628c45bc311623a8588b64c56d35b26c86c8c46e4b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b466256cd894c06eadd6605b36ecc49bab12624e558932e6f0cb99739562ac49bc312625a8d894c0c51016606c0980c4ae2b127b0c4588b125eac4989311624f617ab4e⟩,
⟨108,8,[w 2,w 3,w 904,w 5,w 6,w 0,w 1],hints 0xd54c1b55306d214463ac75d5544755357d20c1a3ab06d20d2e5cb4bd1d3363ac75d213365cc7b534d2e3ab4bd2104da2b45d54d2d83306d54d2da2b0dd2104d8330d5e8de24f3785e93423ac755e93424f4785e8de23ab78d20f5591b23d54de183306d54de191b09d20f5583309b84f55bab75d20de1a5b4bd20de1bab4c5b0f55a5b4c5e8f2a993ca5e95223ac755e9522994855e8f2a3abcad20f2a183cad550ed83306d550ee1831ad20f29833065e8f2a09bcad20ff1a5b4bd20ff209bd05a8f29a5b4b5c7581eabd5b84f29bc378b84f29eabd55a9581bc3785b0c463ab11d1d22e63c8bd1d22e3ac8b5a8c4663b11d2122d83306d54c45b8311d54c4583311d2122db83725b0c45a5b11d20d35bab4dd20d35a5b17538c45bab115b0c45f7b11b84cb5bc32db84cb5f7b14550c45bc311b82c45f33115f50d1e53ca5f50d1f33cc5f4c45e5311534c4a3ab12d1d232adc8cd1d2323ac8c534c4aadb12d20fc983306d54c49a2b12d54c4983312d20fc9a2b46534c49c9312d21301a5b4be51301c9376e50c49a5b12538c49cab12b84cb9bc32eb84cb9cab15534c49bc3125a8c49e5312534fca073d8544fc9e53cab82c4a073125eb34d88b115eac49a6b12d54c4988b125eb34da6b4e⟩,
⟨108,7,[w 274,w 2,w 210,w 5,w 6,w 0,w 4,w 1],hints 0x7951d642bca60d1d5abb0660cf298d3066971d63db4b696f29e834b68ac1986b0d6f11d63c3786f0f55eab78646c1984b096ead2da634c82f6363ac1779505de52f460cdc183370696dd5a5b7572ade1cab7862523246312624f65e531260cc4989346624d2dc9312624cb98ab127b0c4988c8b916c4588bca798c4583311622dc188b6462ec4588b2d628c45a6b11624c458934e⟩,
⟨108,8,[w 2,w 3,w 210,w 70,w 5,w 6,w 0,w 4,w 1],hints 0x29947590b215834756aec1983430634c19a5c758f6d2da5c13826d2da2b0661ac35bc4758f0de1bc560702c8d83309612dd5a5b4c69978a3ade08eaf29e545d60d1758341369704da5bd56f11d5694755e5582ead605e8c19b83066e0d2dbab4b6eae55bc3956f0bd17caf55e8c4645c8b622c461a31c622c1988b116e0c45b2317622c4596b14622c4515ad8622d3588b12919231893127e4fc989306624c49a3312696e498931265cc55893127e4fc9893d8624c458934e⟩,
⟨108,9,[w 2,w 3,w 210,w 5,w 6,w 0,w 4,w 1],hints 0xbc4f2a993cabc15223ac75bc152299485bc4f2a3abcabccc1af3306bcd4463ac75bcd446f3357bccc1a3ab06bccc1a1db06bcd0c1e53cabcd0c21db1abccc19e5306bc4d2e5cb4bbc13363ac75bc73365cc7bbc4d2e3ab4bbc6d2dfe34b53504de53cabc704dfe3d0534d2de534bbcd04da2b45bccd2d83306bccd2da2b0dbcd04d8330dbc4de24f378bc53423ac75bc53424f478bc4de23ab78bc4de1e5378534f56b03d5bc4f55e53d5458de2b0378bccf5591b23bccde183306bccde191b09bccf5583309bc4f55bab75bc6de1a5b4bbc4de1bab4c5b0f55a5b4cbc4bca3ac755eab497aad25eabd63ac75bc4bc97aaf25eabd1e53ca5eac117ab045eabd5e53ca5eabd17aa2abccc0d83306bcd799b8370bcd79983306bccc0db83705eabd5a5b4bbc6c15bab75ca4c15a5b4b5ea8a5bab755eabd5cab955eabd9bc3785eabd5cab955ea8a1bc3785b0c463ab11bc122e63c8bbc122e3ac8b534c4663b115b0c45f33115350d1e53ca5b10d1f33cc44ec45e5311bcd22d83306bccc45b8311bccc4583311bcd22db83705b0c45a5b11bc6d91bab64bc6d91a5b17538c45bab115b0c45f7b11bc0cb5bc32dbc0cb5f7b14550c45bc3115eabd70a34dbccc4581b11534c4a3ab12bc1232adc8cbc12323ac8c534c4aadb12534c49e5312534fca073f2534fc9e53ca534c4a07312bccfc983306bccc49a2b12bccc4983312bccfc9a2b46534c49c9312bc7301a5b4bca5301c9392ca4c49a5b12538c49cab12bc0cb9bc32ebc0cb9cab15534c49bc3125eabd723bd8bccc4981b125eabd588b115eac497ab125eabd57ab4e⟩,
⟨108,8,[w 2,w 3,w 751,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370d60d4463ac75a23c35abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35cac9e72b3423ac759a127a4f3958eae55cabca72af56b03d57aaf29eab95ac0e55eab23646e558330672ac8d91bd560cc19eab756eae55a5b4b72add5babd5696d2d7949e93d8423ac75c2127a4f2f28eb1d738be67ccb4de53ca5a6f99f35d5794f2981b23647c3583306e1ac8d91b0360cc1b2c3756eabcda5b4b5e6dd5badbc696d2f4d2d36f0c0dcab786231d588c8b98f22e45c75916c4663b11622f9988c17794f2a0bbe67ccc45e531182ec19833116e0c4588b0662305db8372622d2d88b4d6ead35a6b4b62ec45bab11622b6188c1772ae560be10628c45cab11623c3188c17c40cb60becf82ec46dd3116251d58948cab723246475918c4aadb12624f29893f281cfc9f93ca794c4a073127e4c198331268ac4989306624fc9a2b46624e49894c0696d2e60392724c49a5b12624e558932ec20cb99739565cc4969b126259418932eddccb9975ea65cc4b4ab12536c4588b1269ac49893116256a1a6b4e⟩,
⟨108,9,[w 762,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc20f2a993cac1d5223ac75c1d52299485c20f2a3abcac28c1b0a306c294463ac75c294470a357c28c1a3ab06c28c1a1db06c290c1e53cac290c21db1ac28c19e5306c20d2e5cb4bc1d3363ac75c233365cc7bc20d2e3ab4bc22d2dfe34b53504de53cac2304dfe3d0534d2de534bc2904da2b45c28d2d83306c28d2da2b0dc2904d8330dc20de24f378c213423ac75c213424f478c20de23ab78c20de1e5378534f56b03d5c20f55e53d5534de2b0378c28f5591b23c28de183306c28de191b09c28f5583309c20f55bab75c22de1a5b4bc20de1bab4c5b0f55a5b4cc20d363ab4dc1d45a63cc7c1d45a3ac75c20d3663b4d5b0d35f334d53505de53ca5b105df33e6534d35e534dc2905d83306c28d35b834dc28d3583306c2905db83725b0a69a5b4bc22d35bab4dc22d35a5b4d534a69bab775b0d35f7b4dc2105dbc378c2105df7bef550d35bc34dc20c4a3ab12c1d232adc8cc1d2323ac8cc20c4aadb12534c49e5312534fca073f2c02fc9e53cac02c4a07312c28fc983306c28c49a2b12c28c4983312c28fc9a2b46534c49c9312c23301a5b4bbd7301c9392bd6c49a5b12534c49cab12c20cb9bc32ec20cb9cab15534c49bc312534b0d4d3105eac497ab125eabd5a6b4dc20bca63cc7c1cb4a3ac75c1cb4a63cc7c20bca3ac75534c11e53ca5b0a69f33e6534a69e53cac02c11f33e6c28c0dc738ec2985183306c29851c738ec28c0d83306534c15c9392c22bcda5b4bc22bcdc9392bd6c15a5b4b5348b9cab95c20bc9bc378c20bc9cab955b0a69bc3785eb7997ab11c28c0da6b115eb6a97abd8c28c0d89312⟩,
⟨108,7,[w 2,w 260,w 3,w 145,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a64758f6d31a63ca7f8d31a2b0661ac360ac7598f055fe3ca7f8f29b830668ec19bab4c62322e45b11622f29e631160cc4588b70622d358bb11622eaa0ab117ab1d63c3d5794f55eac0e646c1984b097aad31edb4c6f0de182bd565ac458a31162523246312624f61ec312610c4989346624d3202b1262501602b12622c498934e624cb9ec312⟩,
⟨108,7,[w 2,w 260,w 3,w 70,w 6,w 0,w 4,w 1],hints 0x29947590b21583475768c1983430634c19a64758f6d31a6413826d31a3b0661ac360ac75c83055e53ca82ac1a2eb06826d320ab4c62322e45b116230d18e31160cc4588b70622d358bb116230520ab116f11d63c3786f1589c0b78646c1984b096ead31bc34c6f0f558237865ac458a31162523246312624f61ec312610c4989347624d31bb312624f61ec312622c498934e624cb9bcb12⟩,
⟨108,8,[w 2,w 260,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371260d4463ac75a23c49abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc360ac9e82b90e3ac75c8727a4f4158eb05721bca795056b041582af29e5231ac158a0ab23647c4983306e24c8d91c1560cc1b21b756eb055a5b4b82add5a6230696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d35bab4d69ad2d8bb116eac4588c15622cb721b2d65b05596b115f0c457949e93d90e3ac75c8727a4f2f28eb1d57a3ca7958e20740ec0cf29e52f481d03981b23647c4983306e24c8d91b0360cc194db756eb885a5b4bbe4dd5baad8696d2f4daf86f0c0e0ab78deccb596e57622c46f8b2d65ba5588b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624b81893d882af61ec64362ac4a0ab127b0c4588b1269ac4989311624f61a6b4e625c31893d8c30cb9ec6c47b0c4ad8b12⟩,
⟨108,8,[w 313,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836a360d4463ac75a23a8dabb068eac198343b60d0c1e53ca8610ed8d306794c19bacb96eb3363ac7599b2e63db758eadd5babfc6eb179e53ca8bcff1e8375794dd666b4568add5833066ead1586ccd60cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade3223786f0dd5bc3d5536f5588c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188a9b622d91bab646c99118bb116eac4588bef622cb5bc32d65afbd8a3116f0c4589475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1589392625015bab6180ae49bb3126eac4989395624cb9bc32e65ce558ab126f0c49ec311622c494d312624c45893d8b5cf617955bab6bfe3ac755a556eadaf28eb1d57a40e81cc11e53ca60903a072f4794f2981b4568ba8d83306d46d15a2b0360cc1b8f29b696c0dbab4b5f10560aaf26f0de17941582abe1bc378e06b75a6b03622c47602dd980c0d89312⟩,
⟨108,8,[w 2,w 761,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371e60d4463ac75a23c79abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e65cb4b8ead2da5bfc69704de53ca826ff1fe34b794d2e09b4568ad2d83306696d15a5c1360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eaba9752de1a5b4b6f0ea5a63d5696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d93223496c8d2da5b11536c4588bef622cb5bc32d65afbd8a3116f0c45794b9972b4a3ac755a52e65caf28eb1d57a3fc7f98f5e53cac12ff1fe2f4794f2981b5c6b9c7983306e3cd71ae30360cc1b51a9b6eac0da5b4b5bcde1bc2f27aaf55793786f0b61eabd5deed91b2665622c46fe36469ba7588b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b4562594989405696d2e02e5280ac49a5b12624e558932e6f0cb99739562ac49bc3127b0c4588b12534c4989311624f63273d8625c6989405c5101602ec580ac4ae2b12⟩,
⟨108,8,[w 131,w 441,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298367960d4463ac75a239e5abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bcc9e6f34963ac75a4b27a4f3798eade5bcbca6f3056b041582af29e5379ac0de60ab23646de5833066f2c8d91c1560cc1b21b756eade5a5b4b6f2dd5a629a696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d91bab646c8d2d8b3116eac4588c15622cb5bcb2d65b05589b116f2c45ec49e7b134e3ac759a727a4f3d88eaf6269bca794f62073d87b0f29ec4d381d039ec32364710183306880c8d91bd860cc19ec392725015a5b4b80ae49bb3d8696d2f9629a72af61bcb797b0cb596ad8622c456c32d65af6188b1162556d8948c8eb2324655b918c4a3ab1262503989435794f2a1ac0e81cc49e5312918d15a331260cc498934562523183306624d2d894c06eadd66034b696c49bab12625055892f26f2c557941582ac49bcb12cf1915a7312622c4af129b65cc49ec312⟩,
⟨108,8,[w 131,w 208,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x7954c9e55488eb1d6a453290af2a3abca60dcb1835118eb1d688f2c6aec1a3ab0660d0ed83430794f2a1843b634c19e53066972e5a5ccd8eb1d666cb98f6d2e3ab4b696ff1a5c13794f2a09bfc7a0d2de534b826d15a2b4b60cc19a5b4561b04d8330d72b279cacd08eb1d66849e8f0e563ab9572af29cabd5ac0f55eabca7aae56b03957aac8d91b9560cc19cab23612f55833097aadd5bab95696d2dcab756eaf55a5b4b6231d588c8b98f22e45c75916c4663b11622f9988c34794f2a1a3e6798c45e5311916c19833116e0c4588b0662322db8370622d2d88b646ead91b234b62cc45bab11622fbd88b2d72acb596bef628c45cab117b190dec4d38eb1d669e419a6f623abd89a703a073d8794f61ec40e7b134de53ca7b0dc1b8c4060cc1a203706e0f61833067b0dd5bb405696d2e02b756eaf61a5b4bcf2a69bcbd872ade5ec29b7b0bd588b115eaa71963d8622c458955b6252323ac8c91956e463128eac498940e6250d5e53ca86b03a07312794c4a4634568cc4983312624d158948c60cc198934b625301bab75980d2da5b126eac498929b624bc9cab955e590d9531272ac4b3b5a869cc4988b12624bd5892f27b0cb979643e66c49ec312⟩,
⟨108,8,[w 83,w 131,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x7951d642bca60d1d5abb0660cf298d3066971d63db4b696f29f5b4b68ac1986b0d6f11d63c3786f0f55eab78646c1984b09752d2da634c62322e45b11622f29e631160cc4588b706c0d2d88b1165ac5188bd89a71d5ec3ca7b0f620730668ac19a2bd8697015a5b956f0de5bcb10622f62adc75ab71d6073ca81cf29a2b0668ac19a5e52696a6e0ab7882ade33bb11624c4a63c7598f1d5fe3ca7f8f29b83066e0c19bab4b6f0f55bc3d56c8c4602bd880af6182b03⟩,
⟨108,7,[w 131,w 2,w 5,w 268,w 6,w 0,w 4,w 1],hints 0x7951d642bca60d1d5abb0660cf298d3066971d63db4b696f29f5b4b68ac1986b0d62322e45b11622f29e631160cc4588c8b622d918bb117ab1d63c3d5794f55ead62646c1984b09752d2da634c65ac458a3117b134e3abd8794f61ec40e60cd15833457b0d2dfb34b622c4188bd87aaf61ec41582f1d6adc1781cf2a0bbca68ac19a2b0669705da5b7769ac460abd582ef5589312⟩,
⟨108,8,[w 131,w 2,w 3,w 145,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7f8d2da2b0661ac35eac758f0f55e53d57ab58191b06612c25eab4b69931e3acc78eaff1e53fc794dc18337060cdd5a5b786f0c4645c8b622c45e53cc622c1988b116e0c45b2317622c4596b14622c454da38622f6269c757b0f29ec3d881cc19a2b0668af61a5c05696f55ec3d8534f6202c057b0c4188bd8ab71d6adc7581cf2a073ca68ac19a2b066976f1a5a9b460f55793d55b0bd97b2f869ac4589312⟩,
⟨108,8,[w 131,w 2,w 3,w 70,w 5,w 6,w 0,w 4,w 1],hints 0x29947590b215834756aec1983430634c19a5c758f6d2da5c13826d2da2b0661ac35bc4758f0de1bc560702c8d83309612dd5a5b4c69990e3ae418eaf29e545d60d1758341369704da5bd56f0c4645c8b622c461a31c622c1988b116e0c45b2317622c4596b14622c454daa2622f6269c757b134dec3d89a6c19a2b0668ae49a5b76696e55bc3796f334dec3d89a6c4188bd8ab71d6adc75ac1756b02f468ac19a2b06696dd5a5b75462de1793785e8be57caf469ac4589312⟩,
⟨108,9,[w 131,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc86f2a993cac835223ac75c8352299485c86f2a3abcac8ec1b23b06c8f4463ac75c8f44723b57c8ec1a3ab06c8ec1a1db06c8f0c1e53cac8f0c21db1ac8ec19e5306c86d2e5cb4bc833363ac75c893365cc7bc86d2e3ab4bc88d2dfe34b53504de53cac8904dfe3d0534d2de534bc8f04da2b45c8ed2d83306c8ed2da2b0dc8f04d8330dc86de24f378c873423ac75c873424f478c86de23ab78c86de1e5378534f56b03d5c86f55e53d5474de2b0378c8ef5591b23c8ede183306c8ede191b09c8ef5583309c86f55bab75c88de1a5b4bc86de1bab4c472f55a5b4cc86c463ab11c8322e63c8bc8322e3ac8bc86c4663b11544c45f33115350d1e53ca5350d1f33cc536c45e5311c8f22d83306c8ec45b8311c8ec4583311c8f22db837046ec45a5b11c88d91bab64c88d91a5b17536c45bab11536c45f7b11c86cb5bc32dc86cb5f7b14536c45bc311c86f623abd8c8334eadcd3c8334e3ac75c86f62adbd853534de53ca534f62073d8ba0f61e53d8ba134e0740ec8ef6183306c8f101a2b45c8f10183306c8ef61a2b45534f61c9392c89015a5b4bb67015c9376b66f61a5b4b5448d9cab95c86f61bc378c86f61cab795348d5bc379534b0d4d3105eabd588b115eaf617abd8c86bcaadd5bc82b4a3ac75c82b4aadd5bc86bca3ac75586bd20740eba0c11e53ca534c120740e536bd1e53cac8ec0da2b45c8f91d83306c8f91da2b45c8ec0d833065448d1a5b4bb66c15bab75c88c15a5b4b5368cdbab755368ca0ac15c86bc9bc378c86bca0ac15536be1bc3785eb6a97ab4dc8ec0d88b115eb7997ab12c8ec0dec312⟩,
⟨108,8,[w 2,w 3,w 876,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c760d4463ac75a23b1dabb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f14923ac75a4927a3c3788eade1bc3ca6f0fbeb03ef7def29e5378ac0de1f7b23646de1833066f0c8d84bef60cc25f7b756eade1a5b4b6f0dd5a63ef696d31794758eb78af02d2bc51d63aaf2bc4bcb363ca794be56c2f95f2f29e55d05b174181b0660db1db8370d8ec19833036e0dc32934b696bcdbab755e6d2da5db36eadd7863ef72b881bc378be2fbdf7e966f0de196c7565b2aa63caa9551d63ab2d98ecb596be665ab4de53ca5a6f99e632d794cb65530660ccb5b832d65ac19834aa6e0dc196b4b65baedbab75d76d2da5b2d6eacb6f13ef7decb5bc32d65afbd8a5e26f0c5169e9a622cb581b116251d58948cab723246475918c4aadb12624f29893f281cfc9f93ca794c4a073127e4c198331268ac4989306624fc9a2b46624e49894c0696d2e60392724c49a5b12624fbd8932e6f0cb9973ef62ac49bc3125b191dec312e70c49895e662578b48e915b0cb596b125b0c498932d625792f23d9⟩,
⟨108,8,[w 760,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836f660d4463ac75a23bd9abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a4f3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d91bd560cc19eab756eade1a5b4b6f0dd5a63d5696d3196c7565b2aa63caa9551d63ab2d98ecb596be665ab4de53ca5a6f99e632d794cb65530660ccb5b832d65ac19834aa6e0dc196b4b65bb8dbab75dc6d2da5b2d6eacb721c15652cb5bc32d65b05596e436f0de189475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c4989395624f61bc3787b0e558ab126f0c49ec32d65ac497ab12624cb5893d85eaf61794758eb90e4f49ec871d63aaf293d27b3640e81cbe5e53ca5f303a075d0794f2981b0660dbd991b23decc1983303646c8f2934b696bcdbab755e6d2da5db36eadd78941582b881bc378be3055f7e9b6f0de34aaf5622c0d96b11de2c49896477b0f62f3312625cddec32e⟩,
⟨108,9,[w 441,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5e55223ac755e5522994855e4f2a3abcab62c1ad8b06b634463ac75b63446d8b57b62c1a3ab06b62c1a1db06b630c1e53cab630c21db1ab62c19e53065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bb5ad2dfe34b5a704de53cab5b04dfe3d0534d2de534bb6304da2b45b62d2d83306b62d2da2b0db6304d8330d5e4de24f3785e54923ac755e54924f49e5e4de23ab785e4de1e53785e5056b04155e5055e53ca5e4de2b0378b6305591b23b62de183306b62de191b23b63055833065e4bc9bab755e4de1a5b4b5e4de1bab4c5e4a69a5b4c5e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b11534c45f33115a705de53ca5a705df33cc534c45e5311b6305d83306b62c45b8311b62c4583311b6305db8372534c45a5b11b5ad35bab4db5ad35a5b17534c45bab115e4c460ab115e4cb5bc32d5e4cb60ab2d5e4c45bc3115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb12534c49e53125a70d60740ec710d5e53cac70c4a07312b6323183306b62c49a2b12b62c4983312b63231a2b46534c49c9312b5b301a5b4bc43301c9392c42c49a5b125e4c494d3125e4bc9bc3785e4bc9793155348d588b11534c49a6b12534c4988b12534a69a6b4e5e4bca4f49e5e4bca3ac755e4bca4f49e5e4bca3ac755a6c11e53ca5a6a6a0740e5f2be5e53cac70c120740eb62c0d91b23b636c583306b636c591b23b62c0d83306534c15c9392b5abcda5b4bb5abcdc9392c42c15a5b4b5e59414d395b62c0dbc3785348f596b2d5a6a6988b115348f196b2d5a6bd588b115e58617932eb62c0d89312⟩,
⟨108,7,[w 2,w 92,w 381,w 5,w 6,w 0,w 4,w 1],hints 0x7951d5f03ca60d1d5abb0660cf29e9b066971d63db4b696f29e834b68ac1986b0d72b1d63c39572af55eab95646c1984b096eed2da634c62322e45b11622f29e631160cc4588b90622d358bb11622cb58a31182f1d6994177ccf2a0bb06860c1a09b4b82ed2df7b957dee561a31162523246312624fc9e531260cc4989346624d2dc9312624cb989b12622c498934e624fc9f9312⟩,
⟨108,8,[w 2,w 3,w 381,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836cf60d4463ac75a23b3dabb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35cac9e72b3423ac759a127a3c3958eae55cabca72af56b03d57aaf29eab95ac0e55eab23646e558330672ac8d84bd560cc25eab756eae55a5b4b72add5a63d5696d31794758eb84263cc7c211d63aaf298f31d7a3e67cd8cde53cac02f99f32f4794f2981b0660db3dc738ed9ec198330371ce397b34b697865c9392bd6d2da5af6724e4b4d3ef6f1881cab78be2fbdf7f0d72ae560bc7582f63663cc7b1b1d63ac1798f05d6c3e67cd05de53ca82ef99f323f794f2a0bb0660db3db8370d9ec19834176e0dc96c34b69705dbab7582ed2da5a9c6eaddf083ef7df05dcab9582efbdf7e1072ae557af0c62305d81b116251d58948cab723246475918c4aadb12624f29893f281cfc9f93ca794c4a073127e4c198331268ac4989306624fc9a2b46624e49894c0696d2e60392724c49a5b12624e558932e82acb99739562ac4a0ab12c21ccf99b12c28c49896d1624bd6d53d85eabd59631282ec49892f5624bd60bc17⟩
]
def nb18 : Array Node := #[
⟨108,8,[w 795,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370160d4463ac75a23c05abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5bc3d5696d2e0bc7582f63663cc7b1b1d63ac1798f05d4e3e67cd05de53ca82ef99f329b794f2a0bb0660dc05b8370e02c19834176e0dc94e34b69705dbab7582ed2da5a9b6eadded33ef75505dbc37882efbdf7da66f0de189475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c4989395624f61bc32a7b0e55bcb126f0c49ec29b7b0c4a0bb12625849893d882ef61794758eb69a63cc7b4d1d63aaf298f31d7a3e67cd8cde53cac02f99f32f4794f2981b0660dc05b8370e02c19833036e0dc17b34b697865bab75bd6d2da5af66eadd782bef7df881bc378be2fbdf7e956f0de34daf8622c0e0bb11c28c49897397b0cbb613126256a9ec3d8⟩,
⟨108,8,[w 208,w 2,w 92,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e54757c0f29834756aec19833ca7a6c19a5c758f6d2da5bca7a0d2da2b0661ac35cac758f0e55cabd57aae5591b06612c25bab4b6ead2d88c8b916c4588bca798c1988b116e4c45a6b17622c4596b146234ca3ad328eaf99e543060d0c18341369704da5bef72afbdcac17622c4a4648c624c4a1abca624c198931268cc49a5b92624ca9cab12622c498934e6250d61ab12ba51d718c755e8f2ae83ca6e0c19b83066ead2dbab4b6f0de14db1147ec457a2fe5f2bd197312⟩,
⟨108,9,[w 208,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5e55223ac755e5522994855e4f2a3abcaca0c1b28306ca14463ac75ca144728357ca0c1a3ab06ca0c1a1db06ca10c1e53caca10c21db1aca0c19e53065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bc9ad2dfe34b53504de53cac9b04dfe3d0534d2de534bca104da2b45ca0d2d83306ca0d2da2b0dca104d8330d5e4e564f3955e53423ac755e53424f4785e4e563ab955e4e55e53955e4f56b03d55e4f55e53d55e4e56b0395ca0f5591b23ca0e5583306ca0e5591b09ca0f55833095e4f55bab755e4e55a5b4b5e4e55bab755e4f55a5b4b5e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b11538c45f331153505de53ca53505df33cc484c45e5311ca105d83306ca0c45b8311ca0c4583311ca105db8372538c45a5b11c9ad35bab4dc9ad35a5b17538c45bab115e4c45f7b115e4cb5cab2d5e4cb5f7b145e4c45cab115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb12534c49e53125350d60740ebab0d5e53cabaac4a07312ca123183306ca0c49a2b12ca0c4983312ca1231a2b46534c49c9312c9b301a5b4bb79301c9392b78c49a5b125e4bc97932a5e4bc9cab955e4c497f3125448d988b11534c49a6b12538c4988b12534895a6b4e5e4bc9792f25e4bca3ac755e4bc97f2d25e4bca3ac755f2bd20740ebaac11e53ca5fcc120740e5fcbd1e53caca0c0db8370ca194183306ca1941b8370ca0c0d833065ecbd9bab75b78c15a5b4bc9ac15bab755fcbf9a5b4b5e56c54d378ca0c0dcab785389060bc175c0bd588b115389020bc175c0be188b115e57a97932eca0c0d89312⟩,
⟨108,7,[w 443,w 24,w 2,w 3,w 5,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19bc4758fcde1bc3d57aade19430661ec3d88c8b916c4588bca7a4c4583311622dc188b2d628c458948c918c49893d87b0c4983312624d158932e62ac4988b12624d35d4c75772ea5d4bca826ea5a2b0668ac19bc3956f0e55a6b1169ac4602b127251d63db92724f29e839268ac1986b0d6f0e49bc3d569ac458bb116c2c49c9312696d2d82b92⟩,
⟨108,8,[w 24,w 2,w 153,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19c94758f6e49c93ca7a0e49a2b0661ac35bc47593cde1bc3d57aade191b06646c19c93786f0f5588c8b916c4588bca7ccc4583311622dc188b4d62ec4588b7862927a3ac9e8eaf99e53e6794c8d8332360c911c92f3724fbdbc32d622c4a4648c624c49ec3d8624c198931268ad85c9312624cb997312622c498934d624cb997312ab71d6adc7581cf2a073ca68ac19a2b06696d2dbc3956f0e55a6b1169ac457c2a2534be202b12⟩,
⟨108,7,[w 396,w 24,w 2,w 3,w 5,w 0,w 4,w 1],hints 0x1e547b910f2986c7b6aec3586bca6ccc35eac7b8fcf55e6bd57ab5899430d61ec3d88c8b916c4588bca7a4c4586b11622dc188b2d628c458948c918c49893d87b0c4986b12624d158932e62ac4988b12624d35a5c7b6b2d2da5bca826d2da2b0d696c35a5ba9698d31a6b1169ac4602b127251ee66b92724f29e83926e0c35b830d6f0de20bb11722c49c93126ead2d82b4b⟩,
⟨108,8,[w 93,w 24,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19c94758f6e49c93ca7a0e49a2b0661ac35f7c758f0fbde53ef79558991b06612c25c9415724fbd88c8b916c4588bca7ccc4583311622dc188b4d62ec4594bef622c4a4648c624c49ec3d8624c198931268ad85c9312624cb98ab12622c498934dab71d6adc7581cf2a073ca68ac19a2b06696d2e0abef82afbda6b1169ac4602b1298f1d663c75794f99e53e66e0c19b8306724bcdc92466f0de196b117b0c49ec312536b614d2f5⟩,
⟨108,7,[w 83,w 24,w 254,w 3,w 5,w 0,w 4,w 1],hints 0x7951ee443ca61b1edabb0d61af29b330d6f11ee3f3786f0f55eab78650c3587b0f62322e45b11622f29e931161ac4588b70622cb58a31162523246312624f61ec31261ac4989345624cb98ab12622c49893d86971ee69b4b696f2a02b4b68ac35a5b0d696de5a634c692c45a5b11696c4a02b127251ee66b92724f29e83926e0c35b830d6f0e49bc3d562ec45c8b126ecd2e02b4b⟩,
⟨108,7,[w 24,w 2,w 456,w 3,w 5,w 0,w 4,w 1],hints 0x7951ee443ca61b1edabb0d61af29b330d6f11ee523786f1009e5378650c359430d62322e45b11622f29e931161ac4588b70622cb596b117251ee52392724f41e5392650c359430d7aade196b1165ac458948c918c49893d87b0c4986b12624d158932e65cc4988b12624d358932e65cc49a5c7b6b2d2da5bca826d2da2b0d696c35a5b746f0d2da6b1169ac45a5b926ead2e02b12⟩,
⟨108,8,[w 83,w 24,w 2,w 3,w 5,w 0,w 4,w 1],hints 0x7954d1e55488f71eea4534910f2a3dbca61bcc186d118f71ee88f306aec363db0d61b0ed86c33794f2a19c3b6ccc35e530d6f1291bc4d08f71ee684a48fcde23db786f0f29bc3d5ac0f55eabca7aade2b03787aaca19437861ac35bc32861ef5586b0f6231ed88c8b98f22e45c7b916c4663b11622fad88c34794f2a1a3eb7a4c45e5311916c3586b116e0c4588b0d62322db8370622fbd88b2d6f0cb596bef628c45bc3116251ed8948cab72324647b918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c3586b1268ac498930d624f61a2b45624e558932e6f0cb99739562ac49bc3127b0c4588b12534c4989311624f614d3d869756da5d138f71ee89d5b6b2d2e3db4b697039a5c13794f2a09c0e826d2de534b826d15a2b4b61ac35a5b4569704d86b0d696de1a5ba972ae55d4b78698d2dcab4c534a69a4b4b622c45a5a9a696a6d88b11d6994a02b4b624c49c94c77253363dc7b99b31e66b928f6e49c93fc724a69e53ca534ff1e8392794e4a66b706e0e4986b0d724dc1b84cd61ac3524b786f0e49eab92724de1bc2467aaf575baf362ee4988b1160b949c8b92624c49c9248724c1589312724a6dbab05696d2d82e52e2ce49a5b4b⟩,
⟨108,7,[w 24,w 2,w 3,w 5,w 268,w 0,w 4,w 1],hints 0x7951ee443ca61b1edabb0d61af29b330d7253363db92724f29e839261ae4986ccd7ab1ee3f3d579af55ead62650c3587b0f6f0de1c93d582f28a3dc177d6f29f5bca61ac9986b72622c45f7bd57def558948c918c49893d87b0c4986b12624d15c9312624f618932e62ac49ec312624e4da5c7b6b2d2da5bca826d2da2b0d696c35bab4b696e49a5ba9698d320bb4b696dde02b12⟩,
⟨108,8,[w 24,w 2,w 3,w 145,w 5,w 0,w 4,w 1],hints 0x7954d1e55488f71eea4534910f2a3dbca61b9f986d118f71ee88e7e6aec363db0d61b0ed86c33794f2a19c3b6ccc35e530d7ab279ead4e8f71eea749e8f0f563dbd5c98f29e6bd5ac0f55eabca7aaa6ab05607aac8d9243f61ac361fb23612f5586b0d72531dc94cd8f71ee66cc7948e4a3db92724ff1c929a794f294d3fc7a0e49e539299adc1b839261ac35c937065133586b0de5ebcdbc3927aade188c7b62322e63c8b9171ee45b1198ec4588be662305de53ca82ef99e6311794c460bb0d61ac45b8311622c3588c176e0dc988bef622cb5eab2d65afbd8a3117aac4588a4662305dc939282e92e0bb11724c458947b625232adc8c9191ee46312ab6c49893ca624f62073d87b0f29ec31281cc49ec30d61ac49a2b12624c35893d868ad15893d5624cbb2632e65cf558ab12534c49893926256f182b915ece49c931260ac49ec311622c49a6b12624c45893d869ad35a5d5b69744e3dc7ba2756dacb4b8f6d2da5c0e697129e53ca89503a0734b794d2eb2b4568ad2d86b0d696d15a5d6561ac35a5a9a696bc9eabd55e5931a634b7aad31a5b05696bc9c9375b78c178e34b724d2d4d34d69ad2d88b11696d35a6a9b622c4759dbc80ad2d89312⟩,
⟨108,9,[w 24,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc98f2a993cac975223ac75c9752299485c98f2a3abcacc2c1b30b06cc34463ac75cc344730b57cc2c1a3ab06cc2c1a1db06cc30c1e53cacc30c21db1acc2c19e5306c98e4a5cb925e73363ac755e73365cc7bc98e4a3ab925e6e49fe3925e6a69e53ca5e6bcdfe3d05e6e49e5392cc3335a2b45cc2e4983306cc2e49a2b0dcc33358330dc98de24f378c993423ac75c993424f478c98de23ab78c98de1e5378534f56b03d5c98f55e53d5534de2b0378cc2f5591b23cc2de183306cc2de191b09cc2f5583309c98f55c93925e6de179b78c98de1c93785e6f55263d5c98c463ab11c9722e63c8bc9722e3ac8bc98c4663b11534c45f331153505de53ca53505df33cc534c45e5311cc305d83306cc2c45b8311cc2c4583311cc305db83725e6c45253115e6d35c934d5e6d3579b175e6c45c931148ec45f7b11c98cb5bc32dc98cb5f7b1448ac45bc311c98c4a3ab12c97232adc8cc972323ac8cc98c4aadb12534c49e5312534f62073d8bb4f61e53d8bb4c4a07312cc2f6183306cc2c49a2b12cc2c4983312cc2f61a2b4560ac1582b6160ac15c939260ac4982b12534c49cab12c98cb9bc32ec98cb9cab15534c49bc312534f6188b11534c49a6b12534c4988b12534f61a6b4dc98bcaadd5bc96b4a3ac75c96b4aadd5bc98bca3ac755f8bd20740ebb4c11e53ca534c120740e534bd1e53cacc2c0da2b45cc398583306cc3985a2b45cc2c0d8330660b71582b4bcc2c0dc934b534a69bc378c98bc9cab95c98bc9bc378534bf9cab95534a69a6b4d534bd588b11534a69a6b4d5348cd88b1160b7dd82c05cc2c0d89312⟩,
⟨108,8,[w 2,w 3,w 826,w 5,w 6,w 0,w 4,w 1],hints 0x1f35327cd5823ac75ac14ca42be68eaf99836cc60d4463ac75a23b31abb068eac19836cc60d0c1f33e6861b318d3067ccc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704df33e6827039f5b4b7ccd2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3e66f0f56b03d57aaf99eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d31794758eab496c2d25a51d63aaf25b0bcb383e67cdd0b36742da8f99e55d45b0f2981b0660db31b8370d98c19833036e0dc32934b696bcdbab755e6d2da5db36eadd56c39572abc9bc3785e4e55caaa86f0de188c7562322e63c8b9171d645b1198ec4588be66237dafb3e55a6f99f33115b0c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d91bab646c8d2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c4569f4569ac4581b116251d58948cab723246475918c4aadb12624f99893d881cf61ec3e67b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b92724c49a5b12624e558932e6f0cb99739562ac49bc3127b191dec312d58c49895e6624f637abd87b0c4588b125b0c4989311624f632db4e⟩,
⟨108,8,[w 2,w 913,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914c9f03ca8eaf29836fb60d4463ac75a23bedabb068eac198343b60d0c1e53ca8610ede9b06794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d3188c7562322e63c8b9171d645b1198ec4588c0e622be9e53ca5f5039e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d91bab646c8d2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c4579532a64bfe3ac755a54ca992f28eb1d73840e7cdd25e53cadb503a075d4794f2981b4568bbed83306df6d15a2b0360cc1b2934b696bcdbab755e6d2da5db36eadd57c3ef7debc9bc3785e4fbdf7af86f0de39eaf569ac0d88b117b11d5ec4d3ab734e69c758eaf62adbd89a6f29e53d881cf61ec3ca7b134e0740e7b0c198343568ad161ab0660cf61a2b457b0e49c9405696d2e02b926ecf61a5b4b86ae55cabd86f0de1ec3956f30d5bc3797b0c4588bf25eac41f9311622f617abd87b191dec3f2ddefc9f95e6624f6352b12⟩,
⟨108,7,[w 93,w 2,w 3,w 270,w 6,w 0,w 4,w 1],hints 0x20747890b03984c786aec2584c0e662c25a5c788fcd2da5c13826d2da2b0961ec3df7c785a4fbde53ca7df589b830968ec25bab4b698d3188c8b916c4588c3481cc4584b11622dc188b4d660c4588baa7dec458948c918c49893d87b0c4984b12624d218934b724c49893d862ac4988b12624d39cac789a0e55cac0e738e55b83096e0c25bab4b6ead2dbc378df8e558a311728c49cab12⟩,
⟨108,7,[w 2,w 92,w 3,w 270,w 5,w 6,w 0,w 1],hints 0x60d1d5abb066971d63db4b68ac1986b0d72b1d63c395646c1984b096ead2dbab4b7951d5f03ca6e0c19b83066ead2dbab4b6f0de188c8b916c4583311622dc988b4d62ec4588b2d628c4588bca798c460747590b03a07306634c1a09b4b826d2eb039581ce55f33ca81cf2a0bb116252324631260cc4989346624d2dc9312624ca9cab12624f6197312622c498934e624fc9f9312⟩,
⟨108,8,[w 2,w 3,w 270,w 5,w 6,w 0,w 4,w 1],hints 0x20753281d5823ac75ac14ca42c0e8eb0398370f60d4463ac75a23c3dabb068eac198370f60d0c20740e861c3d8d30681cc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704d4d41382703a09b4b534d2e09b4568ad2d83306696d1586c1360cc35cac9e72b3423ac759a127a3c3958eae55cac0e72ab4eb0560c6103a07395ac0e5668323646e558330672ac8d84cd060cc27183756eae55a5b4b72add5baa9a696d2d796305e58c23ac75c61889692f28eb1d739c0e795d2ab03cadb703a075d9ac158181b706e1c3d83306e1edc1b830360cc1b2c3756eabcda5b4b5e6dd5badbc696d2f9f2d36f0c0dcab786231d588c8b98f22e45c75916c4663b1162303988c1753505e0bc0e82ec4528b1182ec19833116e0c4588b0662305db8372622d2d88b4d6ead35a6b4b62ec45bab1162294188b2d72acb596e30628c45cab11622b6188c175f105e0bad882ec457c3116251d58948cab723246475918c4aadb12625755893d881cf61ec5d57b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b92724c49a5b12624e55893d8c60ca9ec39572ac4969b12625941893d8de0f61ec5ea65cc4b533127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,8,[w 212,w 2,w 153,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x20747583d039834756aec198340e6a4c19a5c758f6d2da5c13826d2da2b0661ac35bc47593cde1bc3d57aade191b06646c19bab4b6f0d2d88c8b916c4588c3481cc4583311622dc188b4d62ec4588b7862927a3ac9e8eb03ab040eac0c8d8332360cea5a5ba9696fbdbc32d622f629f4757b0f25ec40e60cd1583345724d2dc934b72ade1cab78622d3588b4d7b0fc9f93d88eb4ca3ad32794f298334560cd15c934b724d2dcab7872ade188b4d622d357c2d3550bd589312⟩,
⟨108,8,[w 212,w 93,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x20747583d039834756aec198340e6a4c19a5c758f6d2da5c13826d2da2b0661ac35f7c758f0fbe073ef7df58991b06612c25bab4b698d3188c8b916c4588c3481cc4583311622dc188b4d62ec4594bef622f629f4757b0f25ec40e60cd1583345724d2dc934b7def61ec416622d3588b4d98f1d663c755e903969c0e6e0c19b83066ead2dbab4b6f0de196b117b0fc9ec3f28eb4ca3ad32794f298334560cd15c934b724d2d283ef5e4fbd88b4d622d35893125b0b4d4dad3⟩,
⟨108,8,[w 212,w 2,w 92,w 3,w 5,w 6,w 0,w 1],hints 0x18368360d4463ac75a23a0dabb068eac19a5cb96973363ac7599b2e63db4b8ead2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d3188c7562322e63c8b9171d645b1198ec4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c460753281d5823ac75ac14ca0f40e8eb03a0743081da0d83306d070c1a940e60cc194d413827039a5b4b81d04e09af4696d2eb03ef7df039bc37881cfbdf7d606f0de36faf482f03988b117b11d5ec53eab74fa9f4758eaf62adbd87b0c198343568ad161ab0660cf61a2b457b0e49c9405696d2e02b92724f61a5b4b86ae55cabd86f0de1ec39572b0d5bc3787b0c4588bf269ad35f9311622f61a6b4d7b1741ec3f281cfc9f966c7e4f62073d87951d5e5548a64f82a44758eaf2a993ca794c198343b68ad161db0660cf29a2b45794e49c93fc696d2dfe392724f29a5b4b4a2e55cabca6f0de1e539572aa69bc378794c4588ad869ad356c311622f29a6b4d5e99b1f33ca81cf2b415d0624f29ec312⟩,
⟨108,9,[w 212,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc6103a9940e5e95823ac75c455829941ec6103a3ac0ec64c1b19306c654463ac75c6544719357c64c1a3ab06c64c1b19306c650c20740ec650c319352c64c1a07306c60d2e5cb4bc453363ac75c493365cc7bc60d2e3ab4bc48d2e0734b5a704d4d413c4904e074135e8d2d4d34bc6504da2b45c64d2d83306c64d2da2b0dc6504d8330dc60de24f378c613423ac75c613424f478c60de23ab78c60de2073785a6f56b03d5c60f56073d55e8de2b0378c64f5591b23c64de183306c64de191b09c64f5583309c60f55bab75c48de1a5b4bc60de1bab4c534f55a5b4cc60c463ab11c4522e63c8bc4522e3ac8bc60c4663b115e8c46073115a705d4d4175a705e074175e8c452ab11c6505d83306c64c45b8311c64c4583311c6505db8372534c45a5b11c48d35bab4dc48d35a5b17534c45bab114a8c45f7b11c60cb5bc32dc60cb5f7b144a6c45bc311c60f623abd8c454faadd3ec454fa3ac75c60f62adbd8608c11823c9608f61823d8608c120740ec64f6183306c650d5a2b45c650d583306c64f61a2b45534f61c9392c49015a5b4bc15015c9392c14f61a5b4b5350d5cab95c60f61bc378c60f61cab955a70d5bc378534f6188b11534fc9a6b4d534fc988b11534f61a6b4dc60bca3ac75c44b4a99532c44b4a3ac75c60bca99532609801823cac64c0e073cac64c0d83306c658c9a2b45c658c983306c64c0da2b45534c15c9392c48bcda5b4bc48bcdc9392c14c15a5b4b534949cab95c60bc9bc378c60bc9cab955a6a69bc37853493d88b115a6a69a6b4d53493988b115a6bd5a6b4d60973d82312c64c0dec312⟩,
⟨108,8,[w 123,w 2,w 153,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7a0d2da2b0661ac35bc47593cde1bc3d57aade191b06646c19bab4b6f0d2d88c8b916c4588bca7ccc4583311622dc188b4d62ec4588b7862927a3ac9e8eaf99e53e6794c8d8332360cea5a5ba9696fbdbc32d622c4a4648c624f25e531260cc4989346624d2dbb312624cb997312622c498934e624cb997312ab71d6adc7581cf2a24b06892c1a09b4b826d2e303788c0de226311898c457c2f4534bd1ec312⟩,
⟨108,8,[w 93,w 123,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7a0d2da2b0661ac35f7c758f0fbde53ef79581191b06612c25bab4b698d3188c8b916c4588bca7ccc4583311622dc188b4d62ec4594bef622c4a4648c624f25e531260cc4989346624d2dbb312624cb98ab12622c498934eab71d6adc7581cf2a24b06892c1a09b4b826d2e0abef82afbe26311898c45ec31298f1d663c75794f99e53e66e0c19b83066ead2dbab4b6f0de196b119a6c4a69b125e8b4d4d2f4⟩,
⟨108,9,[w 123,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xcd4f2a993ca5e95223ac755e952299485cd4f2a3abcacd6c1b35b06cd74463ac75cd744735b57cd6c1a3ab06cd6c1a1db06cd70c1e53cacd70c21db1acd6c19e5306cd4d2e5cb4bcb33363ac75cb53365cc7bcd4d2e3ab4bcb4d2dfe34b5e904de53cacb504dfe3d05e8d2de534bcd704da2b45cd6d2d83306cd6d2da2b0dcd704d8330dcd4de24f378cd53423ac75cd53424f478cd4de23ab78cd4de1e53785e8f554d3d5cd4f55e53d55e8de17a378cd6f5591b23cd6de183306cd6de191b09cd6f5583309cd4f55bab75cb4de1a5b4bcd4de1bab4c534f55a5b4ccd4c463ab11cb322e63c8bcb322e3ac8bcd4c4663b115e8c45f33115e905de53ca5e905df33cc5e8c45e5311cd705d83306cd6c45b8311cd6c4583311cd705db8372534c45a5b11cb4d35bab4dcb4d35a5b17534c45bab114b0c45f7b11cd4cb5bc32dcd4cb5f7b144aec45bc311cd4c4a3ab12cb3232adc8ccb32323ac8ccd4c4aadb12608c11823c9608c11e53ca608c4982312cd723183306cd6c49a2b12cd6c4983312cd7231a2b46534c49c9312cb5301a5b4bbb7301c9376bb6c49a5b12534c49cab12cd4cb9bc32ecd4cb9cab15534c49bc31253534d88b11534c49a6b12534c4988b1253534da6b4ecd4bcaadd5b5e8bd23ac755e8b4aadd5bcd4bca3ac7560973d8240ecd6c0de53cacd6c0e24c49cd79ad83306cd79ae24c49cd6c0d833065e8a6a09c13bb6c15a5b4bcb4c1609c135e8bd1a5b4b5e8a6a0ac15cd4bc9bc378cd4bca0ac155e8bd1bc3785e8a6a0bc175e8bd188b115e8a6a0bc175e8bd188b11609801823d8cd6c0d89312⟩,
⟨108,8,[w 2,w 3,w 759,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836be60d4463ac75a23af9abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5bc3d5696d2d794758eb78aadd5bbc51d63aaf2ab756d7a3ca794c12b0560608f29e52f4ac158181b0660daf9a2b45d7cc198330368ad1551392724c15a5b4b60ae49c92a2696d2f8639572b861bc378bd4e55cae966f0de188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d35bab4d69ad2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c45a6e1469ac479cb1162379988b4dd24d359747565d2aeadcab9571d63ab2eab6cb9973ca65cfca073f27e4f29e532e81ccb9f930660ccb9a2b2e65cc19833f268ad159739265d3b1a5b4b9d8e49c932e696cbaf139572acb9bc32e65ce558ade26f0c557c69b624cb981b12536c4588b2e69acb997311623849a6b4d⟩,
⟨108,8,[w 443,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371760d4463ac75a23c5dabb068eac198343b60d0c1e53ca8610ed8d306794c19d4cb97534a63ac75a532e6523a98eaea5d4bfc75304de53ca826ff1f5ba9794ea609b4568aea583306752d159441360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eaba9752de32ab786f0ea5bc3d5caaf5588c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188ba9622d36dc34d69aea5a6b11536c4588bef622cb5bc32d65afbd8a3116f0c4589475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989244625015d4ba980bc1a02b12752c4989395624cb9bc32e65ce558ab126f0c49ec311622c49a6b12624c45893d869ad39794b99739563ac75cab2e65caf28eb1d57a3fc7f8b4de53ca5a6ff1fe2f4794f2981b4568bc5d83306e2ed15a2b0360cc1b4f2f8696c0dd4b4be26de1bc6697aaf56ffb786f1a91eabd5e08d35a6e65622c46fe34d69ba8988b1160b01602aa2624c496f40580ac1589312⟩,
⟨108,8,[w 2,w 153,w 3,w 5,w 273,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7a0d158330d61b56e3ad5b8eaff1e544960d12583413696de23ac9e6f0de1eabd56f0c8d8332360cdd5a5b78696de2014026f0c4645c8b622c45e53e6622c1988b116e0c45a6b17622c462644c622c45bc31493d1d64f4757ccf29f33ca646c1991b06752d2dd4b4b5e8be14d2f47dede196b1162523246312624f61ec31260cc4989346624d2dbb31262501602b12624cb997312622c498934e624cb997312⟩,
⟨108,8,[w 165,w 2,w 153,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c1a09c7597304dfd413794d158334560cde23ac9e6f0de1eabd56f0c8d8332360cf55bc3787aac4645c8b622c45e53e6622c1988b116e0c45a6b4d622c45bc31493d1d64f4757ccf29f33ca646c1991b0682712a09c4a7dede196b1162523246312624f61ec31260cc4989346625015eeb12624cb997312622c498934e624cb9973129731d65cc757f8f29a2b0668ac19a5b4b6f0f55bc3d569ac45a6b115f0b4d542f8980c4a60312⟩,
⟨108,9,[w 2,w 153,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5e55223ac755e5522994855e4f2a3abcab74c1add306b754463ac75b75446dd357b74c1a3ab06b74c1a1db06b750c1e53cab750c21db1ab74c19e53065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bb70d2dfe34b4bb04de53cab7104dfe3d04b8d2de534bb7504da2b45b74d2d83306b74d2da2b0db7504d8330d5e4de24f3785e53423ac755e53424f49e5e4de23ab785e4de1e53785e4f56b03d55e4f55e53d55e4de2b0378b74f5591b23b74de183306b74de191b23b74f55833065e4f55bab755e4de1a5b4b5e4de1bab785e4f55a5b4b5e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b11550c45f33115370d1e53ca5510d1f33e6536c45e5311b7522d83306b74c45b8311b74c4583311b7522db8370550c45a5b11b70d35bab4db70d35a5b17536c45bab115e4c457c3115e4bc9bc3785e4bc9793145e4bca4f49e5e4bca3ac755e4bca4f49e5e4bca3ac755f0bd1f33e65f0be1e53ca5f0a69f33e65f0bd1e53cab74c0d91b23b756e983306b756e991b23b74c0d833065f096dd4ba9b70bcda5b4bb70bcdd4ba95f0be1a5b4b5e595d7c3efb74c0dbc3785e58817932db74c0d88b115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb124aec49e53124a6f62073d8b56f61e53d8b56c4a07312b74f6183306b74c49a2b12b74c4983312b74f61a2b4648ac49c9312b71015a5b4bb59015c9376b58c49a5b125e4c49cab125e4cb9bc32e5e4cb9cab2e5e4c49bc312536f6188b11550c49a6b12550c4988b12536f61a6b4e5f0c497c3125f0cb94d32e5f0cb92d32e5f0c497ab12⟩,
⟨108,8,[w 2,w 758,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c460d4463ac75a23b11abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35cac9e72b3423ac759a127a3c3958eae55cabca72af56b03d57aaf29eab95ac0e55eab23646e558330672ac8d84bd560cc25eab756eae55a5b4b72add5a63d5696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d35bab4d69ad2d8bb116eac4588bef622cb5cab2d65afbd8a31172ac45794758eb90eadd5bc871d63aaf2ab756d7a3ca794c120740e608f29e52f481d03981b0660db11a2b45d88c198330368ad154db756eac15a5b4b60add5baaa2696d2f4db956f18620ab78bd4e55caf1282b05723b11623cd1a6b4dda2c4588daa69ad35ec4757b134eadcd39a71d63abd8ab6f6269bca794f62073d87b0f29ec4d381d039ec30660d101a2b45880c19833d868ad15ec392725015a5b4b80ae49bb3d8696d2f21b9572af620abd87b0e55bce4382ade5ec311622bd5a6b2c5eac4588bd869ad357af0c624f6181b12⟩,
⟨108,8,[w 396,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836a460d4463ac75a23a91abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e63db4b8ead2da5bfc69704de53ca826ff1f5b4b794d2e09b4568ad2d83306696d1586c1360cc35eac9e7ab53a3ac75a9d27a3c3d58eaf572abca794f56b03d57aaf29eaaa0ac1589eab236470fd8330687ec8d84bd560cc25eaba9753055a5b4b82aea5a63d5696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d372b34d69ad2d8bb115fac4588bef622cb5eab2d65afbd8a3117aac4589475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989246625015a5b4b80ba7202b12696c49893d5624cba0ab2e65cf558ab1282ac49ec311622c49a6b12624c45893d869ad39794c798f9563ac75cab31e63af28eb1d57a3fc7f8bf5e53ca5a6ff1fe2f4794f2981b706e1a9183306d48dc1b830360cc1b8fafd6eac0da5b4be26bf5bc3037aade364afd82ec0d88b1160b01602af5624c497ac0580ac1589312⟩
]
def nb19 : Array Node := #[
⟨108,7,[w 2,w 3,w 465,w 70,w 6,w 0,w 4,w 1],hints 0xa651e242c856131e1da3096130c198b096eb1e25db756eb179bfb7568ec25a3b097ab1e1f13d5794f55eab097bcc25eab7582add5bc478976de1bc381ac4de1a3b0968ec25a634c6f0f560137862322e45b116230d19a311612c4588b70622d35a6b11622f55ebb11622d35a6b1162523246312624f61ec312612c4989348624dd5bb312624f61ec312624de5cab12622c498934e⟩,
⟨108,8,[w 2,w 3,w 465,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371f60d4463ac75a23c7dabb068eac198343b60d0c1e53ca8610ed8d306794c19bacb96eb3363ac7599b2e65cb758eadd5babfc6eb179e53ca8bcff1e8375794dd666b4568add5833066ead15a2ccd60cc19eac9e7ab53a3ac75a9d27a3c3d58eaf56dbbca794f56b03d57aaf29eaa61ac1589eab236470fd8330687ec8d84bd560cc25eab756eb056dbb7482add5babd5b6ef55794b99736de3ac75b6f2e65caf28eb1d57a40e81cb4de53ca5a703a072f4794f2981b4568bc7d83306e3ed15a2b0360cc1b522fd696c0dbab4be0f0560ae697aaf56ffc156f1a79eab786231d588c8b98f22e45c75916c4663b11622f9988c34794f2a1a3e6798c45e5311916c19833116e0c4588b0662322db8370622bf588b4d6ead35a6e5669ac45bab11622fbd88b2d7aacb596bef628c45eab11623c6d88b4dc56d35a6ed069ac46e4b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624e49894056eadd602b926ecc49bab12624f558932e82acb9973d562ac4a0ab12624a6d894c060b302602dd980c4982b127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,7,[w 165,w 93,w 2,w 3,w 70,w 6,w 0,w 1],hints 0x184c85768c2609c8591104da3b0968ec25e54857c0f29e53097a6c25e53fa7eaf2988c8b916c4584b11622dc188b4d69ac4588bca7dec458948c918c4984b12624d21894057bac49893d87b0c4988b12624d39bc4859a0de1b83096f0c262f3786f104dbc3d5794de18a3116f0c49bcb1297b2165dc8568ec25a3b09698d31fe3ca69ac45a6b11980c4a603126f0e05bc562⟩,
⟨108,8,[w 93,w 2,w 3,w 70,w 6,w 0,w 4,w 1],hints 0x5e54ca995628f11e2b153290abca3c485613a2d84d128f11e28968b768c263c309613a2d84c30ac50c21868b662c26b13096992eda64cd8f11e266cbb8fcd323c34c699589a64134c704e09d62826d330234c826d1da3b4c612c25a634761f04d84b0f7debc9f7af28f11e1796045a4fbe3c3efe5cbc9e53efac4f29f7c5d7dfcb584b09d171762ebef612c25f7c137df055a634c82b04dfabef698d3188c7862322e63c8b9171e245b1198ec4588d626230d14dc348695899a311c08c4645b09612c45b8311622c2588c8b6e0dc188b4c622d35bab4d69ad31983116eac4588bef6238117c3edc08fbdf7b11c08c4589478625232adc8c9191e246312ab6c4989604624f62b13d87b1a19ec312ac4c49ec309612c49a3b12624c25893d868ed2189392625015a634c80ae49bb312698c49893ef624f620abd87b0fbdec31282ac49ec311622c49a6b12624c45893d869ad39bc4c76f13423c4789a131e683788f0de1bc6046f1812b1562c08a6dc0b78ac4de2683706e0de184b096f0dc1bc4d0612c2530b756eade1a634c6f0dd5bc2a0698d31bc6046f1811f7bd5c08be3883787dede3592f2628de188b116f0f61bc395624c49cabd86f2de189312⟩,
⟨108,8,[w 93,w 2,w 3,w 5,w 273,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7a0d158330d61b56e3ad5b8eaff1e544960d12583413696fbe3ac787def29f7bcac08c8d83309612dd5a5b4c698fbe0ac157dec4645c8b622c45e53e6622c1988b116e0c45a6b17622c462644c622ca5f7b1162523246312624f61ec31260cc4989346624d2dbb31262501602b12624cb98ab12622c498934e98f1d663c75794f99e53e66e0c19b83066ead2dbab4b5e8b614d2f46f0de196b117b0c49ec312⟩,
⟨108,8,[w 165,w 93,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c1a09c7597304dfd413794d158334560cfbe3ac787def29f7bca4c6c8d83309612fbe0abf57dec4645c8b622c45e53e6622c1988b116e0c45a6b4d622ca5f7b1162523246312624f61ec31260cc4989346625015eeb12624cb98ab12622c498934e98f1d663c75794f99e53e66e0c19b83068bd04e2f4136f0de196b117b0c49ec3129731d65cc757f8f29a2b0668ac19a5b4b5b0fbd793ef69ac45a6b11980c4a603125b0b4d4dafd⟩,
⟨108,9,[w 93,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5e55223ac755e5522994855e4f2a3abcacaec1b2bb06caf4463ac75caf4472bb57caec1a3ab06caec1a1db06caf0c1e53cacaf0c21db1acaec19e53065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bcacd2dfe34b4cd04de53cacad04dfe3d04cad2de534bcaf04da2b45caed2d83306caed2da2b0dcaf04d8330d5e4fbe4f3ef5e4bca3ac755e4bca4f4785e4fbe3abef5e4bc9e53ca5e4fbeb03ef5e4fbde53ca5e4992b0562caefbd91b23caf95d83306caf95d91b09caefbd833095e4fbdbab755e5055a5b4b5e5055bab4c5e4fbda5b4c5e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b115b0c45f33115370d1e53ca5b10d1f33e6536c45e5311caf22d83306caec45b8311caec4583311caf22db83705b0c45a5b11cacd35bab4dcacd35a5b17536c45bab115e4bc9793295e4bc9f7bef5e4c457c3115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb124b0c49e53124a8f62073d8c90f61e53d8c90c4a07312caef6183306caec49a2b12caec4983312caef61a2b4648ec49c9312cad015a5b4bc93015c9376c92c49a5b125e4c49f7b125e4cba0ab2e5e4cb9f7b155e4c4a0ab12536f6188b115b0c49a6b125b0c4988b12536f61a6b4e5e4bca63cc75e4bca3ac755e4bca63cc75e4bca3ac75536bd1e53ca5b0a69f33e6536a69e53ca5b0bd1f33e6caec0db8370caf95d83306caf95db8370caec0d83306536989bab75cacbcda5b4bcacbcdbab755b0981a5b4b5e56e97c378caec0df7b785e57c57932dcaec0d88b11536a69ec3d85b0bd58931253697dec3d85b0a6989312⟩,
⟨108,8,[w 2,w 3,w 757,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c060d4463ac75a23b01abb068eac198343b60d0c1e53ca8610ed8d306794c19bacb96eb3363ac7599b2e63db758eadd5babfc6eb179e53ca8bcff1e8375794dd666b4568add5833066ead1586ccd60cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade2f1b786f0dd5bc3d5552f55794758eab496ead25a51d63aaf25babc97a3ca794c116eb04608f29e52f45babd181b0660db01b8370d80c19833036e0dc38d3926978a1bab4bbeee49c969f6eadd57f39572abc9bc3785e4e55caafe6f0de188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188e52622d91bab646c978d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c456ee1469ac479db1162379988e52d27a4f5cc758eb302adcc09811d63aeb9ab7572603ca794a6a0740ee42f29e54c081d03e6030660db01a2b45d80c19834c068ad1b29392725301bab75980e49c96526eadd66039572b3b1bc3789d8e55cacc06f0de16eea362530181b125bac4588cc05bb3026031162385b0b34e⟩,
⟨108,7,[w 452,w 2,w 3,w 70,w 6,w 0,w 4,w 1],hints 0x29947590b21583475768c1983430634c19a5c758fcd2da5c4a75ed2da3b0661ec3e0ac75b69055e53ca82ac1a2eb06822d2e0ab4b62322e45b116230d18e31160cc4588b70622d358bb116230520ab1162523246312624f61ec31260cc4989348624d2dbb312624f61ec312622c498934e6f11d63c3786f1589c0b78646c1984b096ead2da634c6f0f577537865ac458a31165cc498ab12⟩,
⟨108,8,[w 452,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370760d4463ac75a23c1dabb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc697129e53ca894ff1e834b794d2e66b4568ad2d83306696d1586ccd60cc360ac9e82b6de3ac75b6f27a4f4158eb056dbbca795056b041582af29e5269ac158a0ab23647c1d83306e0ec8d91c1560cc1adbb756eb055a5b4b82add5bae56696d2d88c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d35bab4d69ad2d8bb116eac4588c15622cb6dbb2d65b05596b115f0c4589475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c4989427624cba0ab2e65d09d9731282ac49ec311622c49a6b12624c45893d869ad397949e93d6de3ac75b6f27a4f2f28eb1d57a3ca794b4e0740e5a6f29e52f481d03981b23647c1d83306e0ec8d91b0360cc1b8fb756eb8bda5b4bbfedd5baea4696d2f4f2f86f0c0e0ab78df4cb596e57622c46f8b2d65bce988b11be4cb9972fe624c497f32e65d88589312⟩,
⟨108,8,[w 83,w 2,w 213,w 3,w 5,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298367b60d4463ac75a239edabb068eac198343b60d0c1e53ca8610ed8d306794c19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc2588c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188bef622cb5bc32d65afbd8a3116f0c45a5cb969744e3ac75a272e63db4b8ead2da5c0e69704de53ca827039f5b4b794d2e09b4568ad2d83306696d1586c1360cc35a5c15696ea5bc378753055a634b6f0d3398af3692d2d88b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624e558932e6f0cb99739562ac49bc3127b0c4588b125b0c4989311624f614d3d8624a6d894c0696d2e60652922c49a5b126eb31dbaccd8eb1d666cc799add63ab756eaff1bac5e794f2a2f3fc7a0dd5e537599adc1b837560cc19bab706eb33583306536de1bc3757aadd5bab786f0bf5eabd5d6abcd8bb75622c46e4e65606dd5a5b4b6eb015bab92624c49c94056ecdd589312⟩,
⟨108,8,[w 2,w 213,w 3,w 145,w 5,w 0,w 4,w 1],hints 0x7954c9e55488eb1d6a453290af2a3abca60d9f1835118eb1d688e7c6aec1a3ab0660d0ed83430794f2a1843b634c19e53067ab279ead4e8eb1d6a749e8f0f563abd5b6ef29e6bd5ac0f55eabca7aaa82b05607aac8d91c3f60cc1a1fb23612f55833096eb31dbaccd8eb1d666cc799add63ab756eaff1bac5e794f2a2f3fc7a0dd5e537599adc1b837560cc19bab706eb33583306cf4bcdbc3757aade188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b06616c45b8311622c1988c8b6e0dc188bef622cb5eab2d65afbd8a3117aac4588afd622b61bab755b0b61bbb116eac45a5cb969744e3ac75a272e63db4b8ead2da5c0e697129e53ca89503a0734b794d2eb2b4568ad2d83306696d1586d6560cc35a5ad8696bc9eabd55e56dda634b7aad31a5afd696bc9bab755e56df5034b6ead2f3eaf369ad2d88b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624f558932eb6ecb9973d562ac494d312624e49894056eadd602b926ecc49bab127b0c4588b125b0c4989311624f614d3d8624a6d894c0696d2e602a9922c49a5b12⟩,
⟨108,8,[w 2,w 213,w 3,w 70,w 5,w 6,w 0,w 4,w 1],hints 0x29947590b215834756aec1983430634c19bac75972dd5bac5e8bcdd5a2b0668ac19bc4758f0de1bc560702c8d83309612dd5bc3785416de3adb48eaf29e545d60d1758345e6eb179babd56f0c4645c8b622c461a31c622c1988b116e0c45bab17622cb58a311622a6d4e3119731d65cc75ac1722b02f468ac19a2b06696d2d34b785e4de17a2e2538bd1a6b1162523246312624f61ec31260cc4989346624dd5bb312624cb98ab12624f61ec312622c49893d862530260312⟩,
⟨108,9,[w 2,w 213,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xb6ef2a993cab695223ac75b6952299485b6ef2a3abcab92c1ae4b06b934463ac75b93446e4b57b92c1a3ab06b92c1a1db06b930c1e53cab930c21db1ab92c19e5306b6edd65cb755e73363ac755e73365ccb9b6edd63ab755e6dd5fe3755e7179e53ca5e7179fe3d05e6dd5e5375b93335a2b45b92dd583306b92dd5a2b45b9333583306b6ede24f378b6f3423ac75b6f3424f478b6ede23ab78b6ede1e5378534f56b03d5b6ef55e53d54dade2b0378b92f5591b23b92de183306b92de191b09b92f5583309b6ef55bab755e6de179b78b6ede1bab785e6f55363d5b6ec463ab11b6922e63c8bb6922e3ac8bb6ec4663b11538c45f33115350d1e53ca5350d1f33cc536c45e5311b9322d83306b92c45b8311b92c4583311b9322db83705e6c4535b115e6bcdbab755e6bcd79b17536c45f7b11b6ecb5bc32db6ecb5f7b14536c45bc311b6ebca5ccb9b68b4a3ac75b68b4a5ccb9b6ebca3ac75538bd20740e534be9e53ca534a6a0740e536bd1e53cab92c0da2b45b9372583306b93725a2b45b92c0d833065e799535b4bb92c0dbab4b5369aa0ac15b6ebc9bc378b6ebca0ac15536be1bc3785e78ad79b4db92c0d88b11b6ec4a3ab12b69232adc8cb692323ac8cb6ec4aadb12534c49e5312534f62073d8b64f61e53d8b64c4a07312b92f6183306b92c49a2b12b92c4983312b92f61a2b465e6c49c93125e7015bab75b67015c9376b66c49bab12538c49cab12b6ecb9bc32eb6ecb9cab15534c49bc312536f6188b11534c494d312538c4988b12534f614d3d8536c4919b1253530182cc0539301344c0b66c4982b12⟩,
⟨108,8,[w 2,w 254,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c560d4463ac75a23b15abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab92724de1a5b4b6f0e49a63d5696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d91c93496c8d2d8bb11724c4588bef622cb5bc32d65afbd8a3116f0c45794758eab4aadd5b5ff1d63aaf2ab756d7a3ca794c120740e608f29e52f481d03981b0660db15a2b45d8ac198330368ad1751b926eb8a1a5b4bbeee49c971e696d2d7f3786f0bca0ac155e4de1bc2fe82b05723b11623cd6d9f35da4c4588daa5ead3602c7580b34eadcd39a71d63ac05ab701669bca7950160740580af29e54d381d03a02b0660db15a2b45d8ac198340568ad16d9b92725015a5b4b80ae49bb5b3696d2d4e39572b015bc37880ae55bca9a6f0de602b11622bd57ab635eac4588c055eb0157af1a62501581b12⟩,
⟨108,8,[w 83,w 2,w 254,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e547590af29834756aec19833ca634c19a5c758f6d2da5bca7d6d2da2b0661ac35bc4758f0de1bc3d57aade191b06612c25d4b4b698d3188c8b916c4588bca798c4583311622dc1a4b4b622c4596b146231d6adc75ab6f2a073ca81cc19a2b0668aa6da5eb4696de20ab7882ac4729311cef01669c7580af2a02bca81cc19a2b0668a921a5c05696e55bc3796f2c456c31180ac49894c78eb31e3abfc794ff1e537060cdc183392696de1eab787aad9188ef46070157adb3⟩,
⟨108,8,[w 2,w 456,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371360d4463ac75a23c4dabb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e63db4b8ead2da5bfc69704de53ca826ff1f5b4b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a4f3788eade1bc3ca6f100ab0402804f29e5378ac0de201323646de1833066f0c8d91c0260cc1b2aba96e8de1a5b4b6f0ea5bc5b8696d2d88c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc188b4b622d36dc34d69ad2d8bb11536c4588ad8622cb5bc32d65b95596b116f0c457949e93d9563ac75cab27a4f2f28eb1d57a3ca794b4dfe3fc5a6f29e52f47f8ff181b23647c4d83306e26c8d91b0360cc1b8bba97538bda5b4bbfeea5bae9e696d2f522fd7aac0dbc378c40cb596f3c622c4765b2d65b6e988b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b4662492589405696d2e02f0280ac49a5b12624e558932e6f0cb99739565cc49bc3127b0c4588b1269ac4989311624f61a6b4e624bf98932ebe4cb9972fe65cc4b10b12⟩,
⟨108,8,[w 83,w 2,w 3,w 483,w 5,w 6,w 0,w 4,w 1],hints 0x1fe475a64ff1834756aec19833fc6fcc19a5c758f6d2da5c137f8d2da2b0661ac35bc4758f0de1bc3d57aade191b06612c25d4b4b698d3299475a651d5e53ca860c1a18306826d2e09b4b7aade1eab7862322e45b11622ff21a31160cc4588b70692d2d88b1165ac5188b118690d188b12919231893127b0f6189306624c49a33126970158931265cc55893127b0f6189311624c49ec4c78eb31e3aafd7f8bd1b83066e0c19bab4b6f0f55bc3d5dbac0da6b1180ac4a02b12⟩,
⟨108,8,[w 83,w 2,w 92,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x7951d5f03ca60d1d5abb0660cf29e9b066971d63db4b696f29fe34b68ac1986b0d6f11d63c3786f0f55eab78646c1984b09752d2da634c62322e45b11622f29e6306622c45b8349696c4588b2d628c4699475a651d5f33ca860c1a18306826d2e09b4b7dede1f7b78868c458948c918c49893d87b0c4983312624d198934b80ac498932e62ac4988b12624f61893f27e4c4a63c7598f1d5fe3ca7f8f29b83066e0c19bab4b6f0f55bc3d569ac471530380ac4a02b12⟩,
⟨108,7,[w 2,w 3,w 5,w 756,w 6,w 0,w 4,w 1],hints 0x7f91d642bfc60d1d5abb0660cff18d3066971d63db4b69704de834b68ac1986b0d98f1d663c75794f29fe5606e0c19b83066ead2e09b4b6f11d63c3786f100a01378646c1984b09752d2da634c7aade1bc6ea62322e45b11622ff20bb1160cc4588b70622d25a5b1162305da6b11622cb58a31162523246312624f61ec31260cc4989346624d2deeb12624f61ec312624cb98ab12622c49893d8⟩,
⟨108,7,[w 274,w 83,w 2,w 5,w 6,w 0,w 4,w 1],hints 0x7951d642bca60d1d5abb0660cf298d3066971d63db4b696f29fe34b68ac1986b0d6f11d63c3786f0f55eab78646c1984b09752d2da634c62523246312624f61ec31260cc4989346624d2e02b12624cb98ab1282f1d663c177f8f29fe3ca6e0c19b83066ead2dbc3d56f0f5602b1280ac4988c8b916c4588bca798c4583311622dc188b49696c4588b2d628c4589311624f61a6b11⟩,
⟨108,8,[w 83,w 2,w 3,w 70,w 5,w 6,w 0,w 4,w 1],hints 0x29947590b215834756aec1983430634c19a5c758f6d2da5c13826d2da2b0661ac35bc4758f0de1bc560702c8d83309612ea5a5b4c6999563ae548eaf29e545d60d1758341369704da5bd56f0c4645c8b622c461a31c622c1988b116e0d25a5b11622cb58a3116229d56c31162523246312624f61ec31260cc4989346624d2e02b12624cb98ab12624f61ec312622c49893d898f1d663c755e95814d5606e0c19b83066ead2dbc2f26f0a817a2fd4e8bd1a6b1180ac4a02b12⟩,
⟨108,9,[w 83,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xcaaf2a993caca95223ac75ca952299485caaf2a3abcaccac1b32b06ccb4463ac75ccb44732b57ccac1a3ab06ccac1a1db06ccb0c1e53caccb0c21db1accac19e5306caad2e5cb4b5e744e3ac755e744e5cc7bcaad2e3ab4b5e6d2dfe34b5e704de53ca5e704dfe3eb5e6d2de534bccb04da2b45ccad2d83306ccad2da2b0dccb04d8330dcaade24f378cab3423ac75cab3424f478caade23ab78caade1e5378534f56b03d5caaf55e53d54ecde2b0378ccaf5591b23ccade183306ccade191b09ccaf5583309caaf55d4ba95e6de1a5b4bcaade1d4b4c5e6f55a5b4ccaac463ab11ca922e63c8bca922e3ac8bcaac4663b115b0c45f33115350d1e53ca5b10d1f33cc4e6c45e5311ccb22d83306ccac45b8311ccac4583311ccb22db83705e6bcd79b495e6bcda5b4b5e6c4535b115b0c45f7b11caacb5bc32dcaacb5f7b14550c45bc311caac4a3ab12ca9232adc8cca92323ac8ccaac4aadb12534c49e5312534f62073d8ca2f61e53d8ca2c4a07312ccaf6183306ccac49a2b12ccac4983312ccaf61a2b465e6c49253125e7015a5b4bca501729405ca4c49a5b12538c49cab12caacb9bc32ecaacb9cab15534c49bc31246ef6188b115b0c494d3125b0c4988b12534f614d3d8caabca63cc75fab4a3ac75ca8b4a63cc7caabca3ac754e4bd1fe3fc5faa69e53ca534a69fe3fc5fabd1e53caccac0db8370ccb99583306ccb995b8370ccac0d833065e772535b75ccac0da5b4b5509c5bc378caabc9eabd5caabc9bc3785fa981eabd55e77f179b4dccac0d88b11534c1602c055fabd5893124e09be02c05ca4c1589312⟩,
⟨108,8,[w 2,w 3,w 702,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c160d4463ac75a23b05abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f554d3d57aaf29eab785e8de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d31794758eab49512d25a51d63aaf2534bcb923ca7958cb3640ec00f29e56aa5e9aa981b0660db05a2b45d82c198330368ad154d392724c15a5b4b60ae49c929a696d2d7f39572abc9bc3785e4e55caafe6f0de188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c45a6e1469ac47a4b1162379988b4dd28d35f94757e54faadd3ea7d1d63abf2ab6fcb363ca794fcb363f27e4f29e566ccd903df930660d0d5a2b4586ac19833f268ad15f9392725ae9a5b4be12e49c93f2696d2e1ab9572afc9bc3787e4e55cac356f0de17a6ae624fc981b12536c4588bf269ad35f9311623895a6b4d⟩,
⟨108,8,[w 982,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370a60d4463ac75a23c29abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35f7c9e7df74a3ac75ba527a4f3ef8eafbee93ca794fbeb03ef7def29e52f4ac1581f7b23647c2983306e14c8d91bef60cc19f7b756eb055a5b4b82add5babef696d2d88c7562322e63c8b9171d645b1198ec4588d606230d1e53ca869581e6311794c4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef622cb6e932d65afbd96b115f0c4589475625232adc8c9191d646312ab6c49893ca624f62b03d87b0f29ec312ac0c49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c49893ef624cba0ab2e65cfbd9731282ac49ec311622c49a6b12624c45893d869ad397949e93d74a3ac75ba527a4f2f28eb1d794bca7958f2b0560c10f29e56afac0f9981b23647c2983306e14c8d91b0360cc1971b756eabcda5b4b5e6dd5baad8696d2f53af46f0c0df7b78dfccb596e57622c46f8b2d65bcfd88b11c0ccb9972fe624c497f32e65d8e189312⟩,
⟨108,8,[w 594,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371860d4463ac75a23c61abb068eac198343b60d0c1e53ca8610ed8d306794c1a09cb98275963ac75acb2e65cc138eb04ee3bfc7f904de53ca826ff1fe2f4794f2a09b4568b12983306894d15a2c1360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f554d3d57aaf29eab785e8de1eab23646de1833066f0c8d84bd560cc25eac137aade2253786f104dbc3d5894f5588c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc988c13622d36e3b4d69b04da6b11536c4588bef622cb5bc32d65afbd8a3116f0c4589475625232adc8c9191d646312ab6c49893ca624f614d3d87b0f29ec312e10c49ec30660cc49a2b12624c19893d868ad198929a62501609c0580bc2602b12826c4989395624cb9bc32e65ce558ab126f0c49ec311622c49a6b12624c45893d869ad39794b9972b4a3ac755a52e65caf28eb1d7953fc7f9901e53cac16ff1fe6b0794f2981b4568bc6183306e30d15a2b0360cc1b542f4696c0e09b4b5bcde1bc2f27aaf55793786f0b61eabd5e00d35a6e65622c46fe34d69bd0188b11c1301602a9a624c494d40580b8f589312⟩,
⟨108,8,[w 2,w 92,w 3,w 145,w 5,w 6,w 0,w 4,w 1],hints 0x1e54757c0f29834756aec19833ca7a6c19a5c758f6d2da5bca7f8d2da2b0661ac35eac758f0f55e53d57ab8ed91b06612c25eab4b69931e3acc78eaff1e53fc794dc18337060cdd5a5b786f0c4645c8b622c45e53cc60cc4588b72622d358bb11622cb58a311622a6d66311a651d6994757ccf2a18306860c1a2534b894d2df7bd57def556c2f4568bd20bb1162523246312624f61ec31260cc4989346624d2e02b12624cb98ab1262501602b12622c498934e624fc9f9312⟩,
⟨108,8,[w 280,w 2,w 92,w 3,w 5,w 6,w 0,w 1],hints 0x18368460d4463ac75a23a11abb068eac19a5cb96973363ac7599b2e63db4b8ead2e09b4568ad2d83306696d1586c1360cc35eac9e7ab53a3ac75a9d279efbd58eaf55eab236470fd8330687ec8d91bd560cc19eab756eb009a5b4b804dd5babd5696d2d88c7562322e63c8b9171d645b1198ec4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef622cb5eab2d65afbd96b117aac4579532a655823ac75ac14ca42af28eb216b0430861a1183306d090c18d56060cc194d413827581a5b4bac104e09af4696d2eb03ef7debc9eabd55e4fbdf7d607aaf57702f482f58188b116251d58948cab723246475918c4aadb127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624f558932e82acb9973d565cc4a0ab127b0c4588b1269ac4989311624f61a6b4e624bd1893f2ac0fc9f929a7e4c4ab0312795279e55488eb1d6a449e93cf2a3abca794c8d91c3b60cc1a1db23646f2983306794dd5babfc696d2dfe3756eaf29a5b4bd10bd1bc3ca7aade1e532d65ac0588b11602cb596bca622c457a66e7ccf2ab03cab84cb9973ca624c49e532e65ca6989312⟩,
⟨108,9,[w 2,w 92,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xba4f2a993ca5e95223ac755e9522993e0ba4f2a3abcaba8c1aea306ba94463ac75ba9446ea357ba8c1a3ab06ba8c1a1db06ba90c1e53caba90c21dbd3ba8c19e5306ba4d2e5cb4bb8d3363ac75b8f3365cc7bba4d2e3ab4bb8ed2dfe34b5e904de53cab8f04dfe3d05e8d2de534bba904da2b45ba8d2d83306ba8d2da2b0dba904d8330dba4de24f378ba53423ac75ba53424f478ba4de23ab78ba4de1e53785e8f553e3d5ba4f55e53d55e8de17a378ba8f5591b23ba8de183306ba8de191b09ba8f5583309ba4f55bab75b8ede1a5b4bba4de1bab4c4f6f55a5b4cba4c463ab11b8d22e63c8bb8d22e3ac8bba4c4663b115e8c457a3115e8bd1e53ca5e8bd180bccba922d83306ba8c45b8311ba8c4583311ba922db83724e6c45a5b11b8ed35bab4db8ed35a5b17536c45bab11536c45f7b11ba4cb5bc32dba4cb5f7b14536c45bc311ba4bca995325e8bd23ac755e8b4a99532ba4bca3ac755e99c17a3e6ba8c0de53caba8c0e18430ba975183306ba975218430ba8c0d833065e89ea09c13b8ebcda5b4bb8ebce09c135e8bd1a5b4b5e89e5f7befba4bc9bc378ba4bc9f7bef5e8bd1bc3785e98dd7a417ba8c0d88b11ba4c4a3ab12b8d232adc8cb8d2323ac8cba4c4aadb125e8c49e53125e8f612abd8ba0f61e53d8ba0c4ae8312ba8f6183306ba8c49a2b12ba8c4983312ba8f61a2b46534c49c9312b8f015a5b4bba3015c9376ba2c49a5b12484c49cab12ba4cb9bc32eba4cb9cab15534c49bc312536f6188b11534c49a6b1244ec4988b12534f61a6b4e5e8c497a3125e8fc9823f25e8fc93c3f2ba0c4982312⟩,
⟨108,8,[w 2,w 3,w 755,w 5,w 6,w 0,w 4,w 1],hints 0x1f35327cd5823ac75ac14ca42be68eaf998369860d4463ac75a23a61abb068eac198369860d0c1f33e6861a618d3067ccc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704df33e6827039f5b4b7ccd2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a4f3788eade1bc3e66f0b4eb0560c06f99f3378ac0de268323646de1833066f0c8d91cd060cc1b01b756eade1a5b4b6f0dd5bc2d8696d2d7949e93d80e3ac75c0727a4f2f28eb1d739be6795cfeb03cada6f99f35d9ac158181b23647a6183306d30c8d91b0360cc19713a9752bcda5b4b5e6ea5d4ad8696d2fa5b017aac0dbc3786231d588c8b98f22e45c75916c4663b11622f9988c17b9105e0bbe6798c4580b1182ec19833116e0c4588b0662305db8370622d2d88b4d6ead35a6b4b62ec45bab11622b6188c176f0de20be03628c45bc311623abd88c17c40cb60beca82ec46dd3116251d58948cab723246475918c4aadb12624f99893d881cf61ec3e67b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624e558932e6f0cb99739565cc49bc3126257558932e534cb99767165cc4969b127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,9,[w 2,w 3,w 5,w 6,w 0,w 4,w 490,w 1],hints 0xc06bca3ac75bf0b4a63cc7602b4a3ac75c06bca63cc7c06f9a993e65e95823ac75bf158299485c06f9a3abe65f4beb1bbcac0af9981bcac0ac1b02b06c0b4463ac75c0b44702b57c0ac1a3ab06c0adc302b70c0ac1981b06c0ac1b02b06c0adc181b70c0ac1b02b06c0b0c1f33e6c0b0c302b1ac0ac19f3306c06d2e5cb4bbf13363ac75bf53365cc7bc06d2e3ab4bbf4dd579b75602d2d4d34bbf4d2d79b4b534dd54d375bf4d2e0734b5a704df33e6bf504e073eb5e8d2df334bc0b04da2b45c0ad2d83306c0ad2da2b0dc0b04d8330dc06de24f378c073423ac75c073424f478c06de23ab78c06de179378602f554d3d5c06f55793d5534de13f378c06de1f33785a6f56b03d5c06f55f33d55e8de2b0378c0af5591b23c0ade183306c0ade191b09c0af5583309c06f55bab75bf4de1a5b4bc06de1bab4c5b0f55a5b4cc0705e3ac17bf14f663cc7bf14f63ac75c0705e63c175e8bd338311c0b05d81b115e8bd1f33e65f505d7d4175e8bd180bccc0b05d83306c0b0d1b8370c0b0d183306c0b05db83705b10d1a5b4bbf505dbab75bf505da5b4b5350d1bab755b10d1f7befc0705dbc378c0705df7bd75510d1bc378c06c4a3ab12bf1232adc8cbf12323ac8cc06c4aadb1253534d824d3602c494d312c02c498231253534d4d4d35e8c49f33125a6f62073d8c02f61f33d8c02c4a07312c0af6183306c0ac49a2b12c0ac4983312c0af61a2b46534c49c9312bf5015a5b4bc05015c9376c04c49a5b12534c49cab12c06cb9bc32ec06cb9cab155a6c49bc312534f621a3d85b0c4a0bb125b0c4a1a312534f620bbd8⟩,
⟨108,8,[w 2,w 3,w 455,w 6,w 0,w 4,w 1],hints 0xc6af2a993cac095223c478c5352299485c6af2a3c3cae20c2788309dd544a3c478e2144b883b4c6ac263c309e20c261db09dd50c1e53cae210c21db31dd4c25e5309c6ad325db4cc533363c478dd53365dc7ec6ad323c34cdd4d31fe34c5a704de53cadd504dfe3d0c08d31e534cdd504da3b47e20d3184b09e20d31a3b0fdd504d84b0fc6ade263b78c533423c478c5334263cd0c6ade23c378c6ade1e53785a6f56b13d55a6f55e53d5c08de2b1378dd4f55b8370e20de184b09e20de1b8378dd4f5584b09534f55bab75dd4de1a634cdd4de1bab78534f55a634cc6ac463c311c5322e63c8bc5322e3c48bc6ac4663b11c08c46b1311e2105de53ca5f505eb1417c08c45e5311dd505d84b09e20c45b8311e20c4584b11dd505db8370534c45a6311dd4d35bab4ddd4d35a6330534c45bab115f0c45f7b115f105dbc378c6b05df7b14c08c45bc311c6ac4a3c312c53232adc8cc532323c48cc6ac4aadb12c08c49e53125a6f62b13d8df8f61e53d8df8c4ab1312dd4f6184b09e20c49a3b12e20c4984b12dd4f61a3b48534c49c9312dd5015a634cdfb015c9376dfac49a6312534c49cab12534f61bc3785a6f61cab795a6c49bc312534f6188b11534c49a6b12534c4988b12534f61a6b4e⟩
]
def nb20 : Array Node := #[
⟨108,8,[w 2,w 3,w 455,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371060d4463ac75a23c41abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc371ac9e93d8d63ac75c6b27a3c6358eb1e31abca794b4eb0560c6af29e5604ac158b1ab23647c4183306e20c8d84eea60cc271ab756ebba9a5b4bc6add5a629a696d31794c798f8d63ac75c6b31e63af28eb1d739bca795d2eb03e6db8f29e55d9ac158181b706e1c4183306e20dc1b830360cc19713756eabcda5b4b5e6dd5baad8696d2f9faf86f0c0f7e3786231d588c8b98f22e45c75916c4663b1162358188c17794f2a0bd6082ec45e531182ec19833116e0c4588b0662305db8370622d2d88b4d6ead35a6b4b62ec45bab11622be188c17c6aca60be3582ec457c31162395d88c17df305e0bdf165ac4753b116251d58948cab723246475918c4aadb12624f29893d8ac0f61ec3ca7b0c4ab03127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624a698932ec6acb99763562ac4969b12625755893d8534f61ec6717b0c4969b127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,8,[w 458,w 2,w 3,w 70,w 5,w 6,w 0,w 1],hints 0x18368960d4463ac75a23a25abb068eac19a5cb96973363ac7599b2e63db4b8ead2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade268323646de1833066f0c8d84cd060cc271ab756eade1a5b4b6f0dd5a629a696d31e56357955223ac75a90bd1f03ca8eaf29e545d7950ed83306877175e9bca60cc19e5413794ff1a5b4b7f904de83ca696d2f702f47aaf29bc37882f1d60bd3d98f31e9ec758eb05e63c1782ec19834346e0dc21a30660d05db8370868d2da5c176eadd60bb4b6970d1bab75868a6e1a4176f0de20be3582f0d1bc378868bd1f2c17794f2a0bafa82f0d1e53ca6251d58948cab723246475918c4aadb127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624e558932e6f0cb99739562ac49bc312624f29893d8c66f61ec3ca7b0c4b19b127b10d1ec31282ec4989434624f620bbd85e51d642d6098f216b04758eabca63cc7ac0c19836896e0dc36f30660d581b8370534d2da5d606eadd6b034b697721bab75ac1722b12f26f0de1796355e5581bc378c07721f3560794f2b442f46235820bb11ac0c49895d57b0f62eab12625581ec3d8⟩,
⟨108,9,[w 458,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc6af2a993ca5e95223ac75c53522993e0c6af2a3abcac6ec1b1bb06c6f4463ac75c6f4471bb57c6ec1a3ab06c6ec1a1db06c6f0c1e53cac6f0c21dbd3c6ec19e5306c6ad2e5cb4bc533363ac75c553365cc7bc6ad2e3ab4bc54d2dfe34b5a704de53cac5504dfe3d05e8d2de534bc6f04da2b45c6ed2d83306c6ed2da2b0dc6f04d8330dc6ade24f378c6b3423ac75c6b3424f478c6ade23ab78c6ade1e53785a6f554d3d5c6af55e53d55e8de141378c6ef5591b23c6ede183306c6ede191b09c6ef5583309c6af55bab75c54de1a5b4bc6ade1bab4c534f55a5b4cc6b05e3ac17c534f663cc7c534f63ac75c6b05e63c175e8bd17d3e55f505d7d4175e8bd1e53cac6f05d83306c6f0d1b8370c6f0d183306c6f05db83705350d1a5b4bc5505dbab75c5505da5b4b5350d1bab755370d1f7befc6b05dbc378c6b05df7bd75370d1bc378c6ac4a3ab12c53232adc8cc532323ac8cc6ac4aadb125e8c49e53125a6f614d3d8c66f61e53d8c66c4b19b12c6ef6183306c6ec49a2b12c6ec4983312c6ef61a2b46534c49c9312c55015a5b4bc69015c9376c68c49a5b12534c49cab12c6acb9bc32ec6acb9cab155a6c49bc312534f621a3d8534c4a0bb12534c4a1a312534f620bbd8c6abca3ac755f4bea63cc75f4b4a3ac75c6abca63cc75f58157d3e6c6ec0de53cac6ec0d83306c6f8ddb8370c6f8dd83306c6ec0db83705f4a69a5b4bc54bcdbab75c54bcda5b4b5f4be9bab755f4a057d280c6abc9bc378c6abc97d2f25f4be1bc3785e97517a311c6ec0e0bb115f4a6989312c66c11ec3d85f4c11893125f4bd5ec3d8⟩,
⟨108,8,[w 2,w 754,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c660d4463ac75a23b19abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d3188c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588bef622cb5bc32d65afbd8a3116f0c45794758eab4aadd5b5a51d63aaf2ab756f573ca7958ca0740ec00f29e572781d03981b0660db19a2b45d8cc198330368ad154d392724c15a5b4b60ae49c929a696d2d7f39572abc9bc3785e4e55caafe6f0de323b11623cd9a6b4dda8c4588daa69ad35ec4757b1542add50aa11d63abd8ab6f62e83ca794f62073d87b0f29ec5d081d039ec30660d101a2b45880c19833d868ad15ec392725015a5b4b80ae49c93d8696d2d4e39572af61bc3787b0e55caa9a6f0de1ec311622bd5a6b4d5eac4588bd869ad357a724624f6181b12⟩,
⟨108,8,[w 2,w 872,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1f35327cd5823ac75ac14ca42be68eaf998371560d4463ac75a23c55abb068eac198371560d0c1f33e6861c558d3067ccc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704df33e6827039f5b4b7ccd2e09b4568ad2d83306696d1586c1360cc35eac9e7ab53a3ac75a9d27a4f3d58eaf57373e678ef56b03d57aaf99eaaf4ac1581eab236470fd8330687ec8d91bd560cc19eab756eb009a5b4b804dd5babd5696d2d88c7562322e63c8b9171d645b1198ec4588be66230d17d3e5868f99f33115e8c4645b0660cc45b8311622c1988c8b6e0dc988b4b622d35bab4d69ad2d8bb116eac4588ad8622cb5eab2d65b9b996b117aac457949e93d9ba3ac75cdd27a4f2f28eb1d7913e67cd8f2b0560c10f99e56a7ac0f2981b23647c5583306e2ac8d91b0360cc1971b756eabcda5b4b5e6dd5baad8696d2f57af46f0c0deab78c40cb596f4b622c4766b2d65b6e988b116251d58948cab723246475918c4aadb12624f99893d881cf61ec3e67b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624f558932e8c0cb9973d565cc4a303127b0c4588b1269ac4989311624f61a6b4e624bf98932ec0ccb9972fe65cc4b1c312⟩,
⟨108,8,[w 2,w 753,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298372060d4463ac75a23c81abb068eac198343b60d0c1e53ca8610ed8d306794c1a2f4b98bd6863ac75b432e65cc5e8eb17b3240e7f5179e53ca8bd03a072f4794f2b3234568b179833068bcd15a2e6460cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eac5e7aade3323786f1179bc3d55b0f5588c7562322e63c8b9171d645b1198ec4588be66230d1e53ca868f99e6311794c4645b0660cc45b8311622c1988c8b6e0dc988afd622d362f34d69b991a6b118bcc4588bef622cb5bc32d65afbd8a3116f0c45794b9972b4a3ac755a52e65caf28eb1d791c0e81d901e53cac17039fe6a8794f2981b4568bc8183306e40d15a2b0360cc1b582f4696c0e2f34b538de1bc2f27aaf55793786f0b61eabd5c56d35a6f4c622c476734d69b72588b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624a69894058bd01602f147bac4a2f312624e558932e6f0cb99739562ac49bc3127b0c4588b1269ac4989311624f61a6b4e624a69894c0c13302602dd980c4b1eb12⟩,
⟨108,9,[w 752,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xcdcf9a993e65e95823ac755e958299485cdcf9a3abe6ce0c1b38306ce14463ac75ce144738357ce0c1a3ab06ce0c1b38306ce10c1f33e6ce10c33831ace0c19f3306cdcd2e5cb4bcc53363ac75cc93365cc7bcdcd2e3ab4bcc8d2e0734b5e904df33e6cc904e073eb5e8d2df334bce104da2b45ce0d2d83306ce0d2da2b0dce104d8330dcdcde24f378cdd3423ac75cdd3424f478cdcde23ab78cdcde1f33785e8f56b03d5cdcf55f33d55e8de2b0378ce0f5591b23ce0de183306ce0de191b09ce0f5583309cdcf55bab75cc8de1a5b4bcdcde1bab4c5b0f55a5b4ccdcc463ab11cc522e63c8bcc522e3ac8bcdcc4663b115e8bd17d3e55e8bd1f33e65e8c457a311ce122d83306ce0c45b8311ce0c4583311ce122db83725b0c45a5b11cc8d35bab4dcc8d35a5b17538c45bab115b0c45f7b11cdccb5bc32dcdccb5f7b14550c45bc311cdcc4a3ab12cc5232adc8ccc52323ac8ccdcc4aadb125e8c49f33125e8f62073d8cd8f61f33d8cd8c4a07312ce0f6183306ce0c49a2b12ce0c4983312ce0f61a2b46534c49c9312cc9015a5b4bcdb015c9376cdac49a5b12538c49cab12cdccb9bc32ecdccb9cab15534c49bc312544f6188b115b0c49a6b125b0c4988b12534f61a6b4ecdcbc97a2f25e8bd23ac755e8b497a2d2cdcbca3ac755e97517a3cace0c0df33cace0c0e2ec5dce19c183306ce19c22ec5dce0c0d833065e8a1a2f45ecc8bcda5b4bcc8bce2f45e5e8bd1a5b4b5e8a15eabd5cdcbc9bc378cdcbc9eabd55e8bd1bc3785e98157a417ce0c0d88b115e8c11ec3d85e8bd1893125e8a11ec3d8cd8c1189312⟩,
⟨108,8,[w 2,w 3,w 5,w 268,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836c960d4463ac75a23b25abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e63db4b8ead2da5bfc69704de53ca826ff1f5b4b794d2e09b4568ad2d83306696d1586c1360cc35794758eb7baf6ad2bdd1d63aaf2bdcbc97a3e67ccb4de53ca602f99f32f4794f2981b0660db256c2d7d92c1983303d92c0f8db4b6978aef7b75bf8d2da5ea0bdda81eac9e7ab53a3ac75a9d27a3c3d58eaf56f73ca794f56b03d57aaf29eaaa0ac1589eab236470fd8330687ec8d84bd560cc25eaba9753055a5b4b82aea5a63d5696d31eae206f0fbf9e3787df7c5f7bd5d2ef560bc7582f63663cc7b1b1d63ac1798f05d6c3e67cd05de53ca82ef99f32cc794f2a0bb0660db25b8370d92c19834176e0dcaf7b4b69705ef7c1782ed2da5def5b0ddd7eea462305d81b11bdcfbdf7c177aaf560bbef7df7b9eabd56251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b4662492d89405696d2e02ebf80ac49a5b127b0bd5ec312bd6c49892f5624f630cbd8624f558932e82acb9973d562ac4a0ab127b08e1ec31282ec49892d8624f620bbd8⟩,
⟨108,8,[w 890,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836f860d4463ac75a23be1abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc697129e53ca894ff1e834b794d2e66b4568ad2d83306696d1586ccd60cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d320bc7582f63663cc7b1b1d63ac1798f05d6c3e67cd05de53ca82ef99f329b794f2a0bb0660dbe1b8370df0c19834176e0dcb0e34b69705dbab7582ed2da5e1c6eadd70dbef75505dbc37882efbdf7e1b6f0de189475625232adc8c9191d646312ab6c49893ca624f62073d87b0f29ec31281cc49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c4989395624cb9bc32e65ce558ab126f0c49ec29b7b0c4a0bb12624b61893d882ef61794758eb86e63cc7c371d63aaf298f31d7a3e67ccbe9e53ca5f4f99f32f4794f2981b0660dbe1b8370df0c19833036e0dc38eb4b6978adbab75bf8d2da5ea26eadd7873ef7df881bc378be2fbdf7f3a6f0de34f2f8622c0e0bb11bd6c49892f67b0f617b312625865ec3d8⟩,
⟨108,8,[w 2,w 3,w 145,w 70,w 6,w 0,w 4,w 1],hints 0x5e54ca995608f11e2b053290abca3c485613a1d84d118f11e288e876aec263c309613a1d84c30ac10c218687662c26b03096992e5a65158f11e28acb98f6d323c34c699581a644ab9712a255606a8d32e5b4cacad15a2b4c612c25a634561b59584b0d7aabc9ead4e8f11e2a763b7c4f563c3d5cfebc9e53d5ac0f55eac5d7ab0fd84b0987f175ef3d5612c25eae3b7aabcda634c5e772dedbd5698d31bc4c76f13423c4789a131e5db788f0de1bc63b6f18eeb0560c76a69c0b78ac0de2683706e0de184b096f0dc1a3cd0612c27462f26eade1a634c6f0bcdbc63b7aaf56e5af3d32de1eab786231e188c8b98f22e45c78916c4663b1162358188c1753505e0bd6082ec471db1182ec2584b116e0c4588b0962305db8372622d3188b4db96d35a6b4c660c4550311622fbd88c177aaf560bbef7aec45eab11622a8188c176f0de20baa082ec45bc3116251e18948cab723246478918c4aadb126258ed893d8ac0f61ec6807b0c4ab03127b0c2584b1268ac4989309624f61a2b46624a6989405698d3202e8180ac49a6312624f55893d8b76f61ec3d57b0c4addb12624e55894056f0de202b956f2c49bc3127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,9,[w 2,w 3,w 145,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5e55223ac755e5522994855e4f2a3abcab9ac1ae6b06b9b4463ac75b9b446e6b57b9ac1a3ab06b9ac1a1db06b9b0c1e53cab9b0c21db1ab9ac19e53065e4d2e5cb4b5e544e3ac755e544e5cc7b5e4d2e3ab4b5e6d2dfe34b5e7129e53ca5e7129fe3fc5e6d2de534bb9b595a2b45b9ad2d83306b9ad2da2b0db9b5958330d5e4f564f3d55e553a3ac755e553a4f4785e4f563abd55e4bc9e53ca5e4f56b03d55e4f55e53d55e4a2ab0560b9af5591b23b9b0fd83306b9b0fd91b09b9af55833095e4f55793d55e4bcda5b4b5e4bc97934c5e4bca63cc75e4bca3ac755e4bca63cc75e4bca3ac75568bd1fe3fc5b0a69e53ca534a69fe3fc5b0bd1e53cab9ac0db8370b9b73583306b9b735b8370b9ac0d833065e59a579375b9ac0da5b4b5e58bd79b78b9ac0deab785e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b115b0c45f331153505de53ca5b105df33cc4f6c45e5311b9b05d83306b9ac45b8311b9ac4583311b9b05db83725e6c45a5b115e6d3579b4d5e6d35a5b175e6c45363115e4c45f7b115e4cb5eab2d5e4cb5f7b145e4c45eab115b0c45303115b105d44c175b105d444175b0c457c3115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb12534c49e5312534f62073d8b76f61e53d8b76c4a07312b9af6183306b9ac49a2b12b9ac4983312b9af61a2b465e6c49263125e7015a5b4bb79016de405b78c49a5b125e4c49eab125e4cb97932e5e4cb9eab155e4c494d3125b0c497f31253501582c055ed0157b405b78c4982b12472f6188b115b0c49a6b125b0c4988b12534f61a6b4e⟩,
⟨108,8,[w 2,w 3,w 5,w 651,w 6,w 0,w 4,w 1],hints 0x1f35327cd5823ac75ac14ca42be68eaf99836ca60d4463ac75a23b29abb068eac19836ca60d0c1f33e6861b298d3067ccc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704df33e6827039f5b4b7ccd2e09b4568ad2d83306696d1586c1360cc35794758eb80e63cc7c071d63aaf298f31f92be67958dd7d3cac0af99f36abc07aad81b0660db29b8370d94c19833036e0dc17eb4b696bcdbab755e6d2da5a9c6eadd5bc49e6f13423ac759a127a3c3788eade1bc3e66f0fbeb03ef7def99f7b78ac0de1f7b23646de1833066f0c8d84bef60cc25f7b756eade1a5b4b6f0dd5a63ef696d31bc6206f0fbfa5bd57df7c5f7b78d30de20bc7582f63663cc7b1b1d63ac1798f05d7a3e67cd05d7d41782ef99e62f45e8f320bb0660db29b8370d94c19834176e0dc16c34b69705dbab7582ed2da5a9c6eadd57a6af62305d81b11c06fbdf7c176f0de20bbef7af80dbc3786251d58948cab723246475918c4aadb12624f99893d881cf61ec3e67b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b129a6bd669b12c02c49892f562534f19cd3624e558932e6f0cb99739562ac49bc3127b0a89ec31282ec49892d8624f620bbd8⟩,
⟨108,8,[w 274,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836f960d4463ac75a23be5abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eab756eade1a5b4b6f0dd5a63d5696d320bc7582f63663cc7b1b1d63ac1798f05d7a5607cb05de53ca82f5820baf4794f2a0bb0660dbe5b8370df2c19834176e0dc13ab4b69705dbab7582ed2da5a9b6eadd71aaf87db05dbc37882f8d60be356f0de189475625232adc8c9191d646312ab6c49893ca624f62b03d87b0f29ec312ac0c49ec30660cc49a2b12624c19893d868ad1989392625015a5b4b80ae49bb312696c4989395624cb9bc32e65ce558ab126f0c49ec29b7b0c4a0bb126248ad893d882ef61794758eb8d663cc7c6b1d63aaf298f31f93560ac18dde53cac0b581f36ad794f2981b0660dbe5b8370df2c19833036e0dc16c34b696bcdbab755e6d2da5ae26eadd7882f8e21881bc378be38d5f7f3f6f0de353af4622c0e0bb11c02c49892f97b0f617cb126258cdec3d8⟩,
⟨108,8,[w 976,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371960d4463ac75a23c65abb068eac198343b60d0c1e53ca8610ed8d306794c1a09cb982762e3ac75b172e65cc138eb04ee5d607f504de53ca82758209af4794f2a09b4568b179833068bcd15a2c1360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eac137aade31d3786f104dbc3d5c74f5588c7562322e63c8b9171d645b1198ec4588be662305de53ca82ef99e6311794c460bb0660cc45b8311622c1988c176e0dc988c13622d362f34d69b04da6b118bcc4588bef622cb5bc32d65afbd8a3116f0c4589475625232adc8c9191d646312ab6c49893ca624f62b03d87b0f29ec312ac0c49ec30660cc49a2b12624c19893d868ad198929a62501609c0580bc2deeb12826c4989395624cb9bc32e65ce558ab126f0c49ec311622c49a6b12624c45893d869ad39794b99738ea3ac75c752e65caf28eb1d795d60ac1901e53cac17581fe6b1794f2981b4568bc6583306e32d15a2b0360cc1b54af4696c0e09b4be22de1bc6697aaf56ffb786f1d05eabd55bcd35a6afd622c456c34d69ab8988b11c13302602f9624c497ccc09818f589312⟩,
⟨108,8,[w 165,w 2,w 3,w 70,w 5,w 6,w 0,w 1],hints 0x18368a60d44642c85a23a29abb0690ac1a09cb982759642c85acb2e64441390b04e09b4568b12983306894d15a2c1360cc19bc49e6f134242c859a127a3c37890ade268323646de1833066f0c8d84cd060cc271d413826de2253786f104dbc5cb895129e563a79552242c85a90bd1f03ca90af29e545d7950ed83306877175e9bca60cc19e5413794bce253fa5e704e09bca894f2b712f47aaf29bc37862321588c8b98f22e45c85916c4663b1182ec19833116e0c4588b0662305db837262304d88b4d8bcd35a6c1369ac462f31162298d88b2d6f0cb596e3a628c45bc311622f9988c17794f2a0bbe6798c45e53116252158948cab723246485918c4aadb127b0c198331268ac4989306624f61a2b46624a698940582701602e857bac4a09b12624e558932e6f0cb99739562ac49bc312624f29893d8c7af61ec3ca7b0c4b1eb127b0c4588b1269ac4989311624f61a6b4e5e52e65ed6090b216b04b9972bca42c85ac0d15a2e8a60cc1b70b4568b58183306d1abd1a5d60826d2eb03786f0bcb1d3815e4de1bc5605a758303e667f9581e53ca536d35a6d60622c46b034d69b72188b11ac1302605d5624c4aeacc098158189312⟩,
⟨108,9,[w 2,w 3,w 70,w 5,w 6,w 0,w 4,w 1],hints 0x5e4bca995325e55823ac755e5582994855e4bca3ac85bb2c1aecb06bb34463ac75bb3446ecb57bb2c1a3ab06bb2c1aecb06bb30c2b0430bb30c2ecb1abb2c1ab03065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bb96d2eb034b5e904d47c13b9704eb04135e8d2d7a34bbb304da2b45bb2d2d83306bb2d2da2b0dbb304d8330d5e4de24f3785e53423ac755e53424f4785e4de23ab785e4de1793785e4bd2b05605e4bc979381bb334191b23bb2de183306bb2de191b09bb3341833095e4bc9bab755e4de1a5b4b5e4de1bab4c5e4a29a5b4c5e4bc9792f25e4bca3ac755e4bc97a2d25e4bca3ac755e59cd793cabb2c0eb03cabb2c0e2ec5dbb376583306bb37662ec5dbb2c0d833065e8a3a09c13b96bcda5b4bb96bce09c135e8bd1a5b4b5e58f17a3d5bb2c0dbc3785e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b115e8c46b03115e905d414175e905eb04175e8c457a311bb305d83306bb2c45b8311bb2c4583311bb305db83724ecc45a5b11b96d35bab4db96d35a5b174dac45bab115e4c45323115e4cb5bc32d5e4cb5793145e4c45bc3115e8c457a3115e905d46c175e905d464175e8c457a3115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb125e8c497a3125e8f62b03d8baaf62eabd8baac4ab0312bb2f6183306bb2c49a2b12bb2c4983312bb2f61a2b46534c49c9312b97015a5b4bbad015c9376bacc49a5b125e4c49cab125e4cb9bc32e5e4cb9cab155e4c49bc3125e8c497a3125e8f61823d85e8f617cbd8baac4982312474f6188b11534c49a6b12458c4988b12534f61a6b4e⟩,
⟨108,8,[w 2,w 3,w 721,w 5,w 6,w 0,w 4,w 1],hints 0x1f35327cd5823ac75ac14ca42be68eaf99836cd60d4463ac75a23b35abb068eac19836cd60d0c1f33e6861b358d3067ccc19a5cb96973363ac7599b2e63db4b8ead2da5c0e69704df33e6827039f5b4b7ccd2e09b4568ad2d83306696d1586c1360cc35eac9e7ab53a3ac75a9d27a3c3d58eaf57373e678ef56b03d57aaf99eae6fac1589eab236470fd8330687ec8d84bd560cc25eab756eb009a5b4b804dd5a63d5696d31794758eb9bb312f4cdd1d63aaf2cdcbcb383e67cdd0f37743daaf99e55d4602f2981b0660db362ec5dd9ac19833038bb1757eb4b696bce2f45e5e6d2da5a9a8bd17b57bef6f1881eab78be2fbdf7f157aaf5596c7565b2aa63caa9551d63ab2d98ecb596be665b7eefdbe5602f99f332d602cb65530660ccb5b832d65ac19834aa6e0dc996b4b65baf1bab75d78d2da5b2d6eacb7373ef7decb5eab2d65afbd8a66e7aac5180f4b622cb581b116251d58948cab723246475918c4aadb12624f99893d881cf61ec3e67b0c4a073127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624f558932e82acb9973d562ac4a0ab127b1741ec3125f2c498966c624f617cbd87b0cb596b125b0c498932d624f614d3d8⟩,
⟨108,8,[w 2,w 785,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836fe60d4463ac75a23bf9abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb96973363ac7599b2e63db4b8ead2da5bfc69704de53ca826ff1e834b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a4f3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d91bd560cc19eab756eade1a5b4b6f0dd5bc3d5696d2d96c7565b2aa63caa9551d63ab2d98ecb596d6065abe9e53ca5f5581e632d794cb65530660ccb5b832d65ac19834aa6e0dc996b4b65bb9dbab75dced2da5b2d6eacb6e93ef652cb5bc32d65afbd96dd26f0de1794758eb74a4f49eba51d63aaf293d27b385607cdd19e53cadaf582b05d4794f2981b0660dbf991b23dfcc1983303646c8d6c34b696bcdbab755e6d2da5ae36eadd7853ef7df881bc378be2fbdf7ea76f0de39faf8622c0d96b116251d58948cab723246475918c4aadb12624f29893d8ac0f61ec3ca7b0c4ab03127b0c198331268ac4989306624f61a2b46624e4989405696d2e02b926ecc49a5b12624e558932e6f0cb99739565cc49bc3127b0cb596b12534c498932d624f614d3d865d741973125eac498966c624cb97ab2e⟩,
⟨108,9,[w 280,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4bca995325e55823ac755e5582994855e4bca3ac85c78c1b1e306c794463ac75c794471e357c78c1a3ab06c78c1b1e306c790c2b0430c790c31e31ac78c1ab03065e4d2e5cb4b5e53363ac755e53365cc7b5e4d2e3ab4bc5ad2eb034b5a704d4d413c5b04eb04135e8d2d4d34bc7904da2b45c78d2d83306c78d2da2b0dc7904d8330d5e4f564f3d55e553a3ac755e553a4f49e5e4f563abd55e4bc9793c75e4f55793d55e4bd2b0560c78f5591b23c790fd83306c790fd91b23c78f55833065e4f55bab755e5009a5b4b5e5009bab755e4f55a5b4b5e4c463ab115e522e63c8b5e522e3ac8b5e4c4663b115e8c46b03115a705d4d4175a705eb04175e8c453e311c7905d83306c78c45b8311c78c4583311c7905db8372534c45a5b11c5ad35bab4dc5ad35a5b17534c45bab115e4c45f7b115e4cb5eab2d5e4cb5f7b2d5e4c45eab115e4c4a3ab125e5232adc8c5e52323ac8c5e4c4aadb125e8c494d3125a6f62b03d8c70f631c3d8c70c4ab0312c78f6183306c78c49a2b12c78c4983312c78f61a2b46534c49c9312c5b015a5b4bc73015c9376c72c49a5b125e4c49eab125e4cba0ab2e5e4cb9eab2e5e4c4a0ab12534f6188b11534c49a6b12534c4988b12534f61a6b4e5e4bca4f49e5e4bca3ac755e4bca4f49e5e4bca3ac755e5821793cac78c0eb03cac78c0d91b23c798f183306c798f191b23c78c0d833065c6a69bab75c5abcda5b4bc5abcdbab755a6a69a5b4b5e57657a378c78c0deab785c6a4996b2d5a6a6988b115c6a4596b2d5a6be188b115f2be59732ec70c11893125c6c119732e5a6a6989312⟩,
⟨108,9,[w 2,w 3,w 5,w 273,w 6,w 0,w 4,w 1],hints 0xbaef2a993ca5e95223ac755e952299485baef2a3abcabbcc1aef306bbd4463ac75bbd446ef357bbcc1a3ab06bbcc1a1db06bbd0c1e53cabbd0c21db1abbcc19e5306baed2e5cb4b5e73363ac755e73365cc7bbaed2e3ab4b5e6d2d79b4b5e6bd1e53ca5e6bcd79bd0bbd335a2b45bbcd2d83306bbcd2da2b0dbbd3358330dbaebcaadd5b5e8bd23ac755e8b4aadd5bbaebca3ac755e79d579bfcbbcc0de53cabbcc0e24c49bbd77983306bbd77a24c49bbcc0d833065e79017a413bbcc0da5b4bbaede24f378baf3423ac75baf3424f478baede23ab78baede1e53785e8f554d3d5baef55e53d55e8de17a378bbcf5591b23bbcde183306bbcde191b09bbcf5583309baef55bab755e6de1a5b4bbaede1bab4c5e6f55a5b4cbaede1793785e90094d402baf009794025e8de17a378baec463ab11b9522e63c8bb9522e3ac8bbaec4663b115e8c45f33115e905de53ca5e905df33cc5e8c45e5311bbd05d83306bbcc45b8311bbcc4583311bbd05db83725e6c45a5b115e6d35bab4d5e6d35a5b175e6c45bab115e8c457a3115e905d4d4175e905d4d4175e8c457a3114cac45f7b11baecb5bc32dbaecb5f7b144b8c45bc311baec4a3ab12b95232adc8cb952323ac8cbaec4aadb125e8c49e53125e8f614d3d8bb4f61e53d8bb4c4aed312bbcf6183306bbcc49a2b12bbcc4983312bbcf61a2b465e6c49c93125e7015a5b4bbb7015c9376bb6c49a5b125e8c497a3125e9015824055e90157e405bb4c4982312534c49cab12baecb9bc32ebaecb9cab15534c49bc312534f6188b11534c49a6b12534c4988b12534f61a6b4e⟩,
⟨108,8,[w 2,w 3,w 864,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf29836ce60d4463ac75a23b39abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e63db4b8ead2da5c0e69704de53ca827039f5b4b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f56b03d57aaf29eab78ac0de1eab23646de1833066f0c8d84bd560cc25eaba9752de1a5b4b6f0ea5a63d5696d31794758eab496c2d25a51d63aaf25b0bcb383e67cdd11e53cadacf99f35d4794f2981b0660db3a2ec5dd9cc19833038bb1775834b6978ae2f375bf8d2da5f208bd1796c3786f0bc9eabd55e4de1bc2a87aaf55a6c7569b2fe63cbf97f1d63ab4d98ed35a6be669b7f9e53ca602f99f334d794d365fb0660cd35b834d69ac19834bf6e0dcb3234b696d362f34d69ad2d8be648bcc5da6bef69baf5bc378d7afbdf7b4d6f0d357ef4c622d3581b116251d58948cab723246475918c4aadb12624f29893d881cf61ec3ca7b0c4a073127b0c198331268ac4989306624f61a2b46624a6989405696d2e02ec37bac49a5b12624e558932e6f0cb99739562ac49bc3127b1741ec312bd6c498966c624f630cbd87b0d91b231269ac4989364624f61a6b4e⟩,
⟨108,8,[w 2,w 979,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298370060d4463ac75a23c01abb068eac198343b60d0c1e53ca8610ed8d306794c19bacb96eb3363ac7599b2e65cb758eadd5babfc6eb04de53ca826ff1e8375794dd609b4568add5833066ead15a2c1360cc19bc49e6f13423ac759a127a3c3788eade1bc3ca6f0f554d3d57aaf29eab78536de1eab23646de1833066f0c8d84bd560cc25eab756eade2253786f0dd5bc3d5894f55a6c7569b2fe63cbf97f1d63ab4d98ed35a6be669abe9e53ca5f4f99f334d794d365fb0660cd35b834d69ac19834bf6e0dcae3c13692d35bab4d69b04da6dc76eadd5a6bef69bba1bc378dd0fbdf7b4d6f0d35794758eabfe5ccb95a51d63aaf29732e7383e67cdd1de53cadb0f99f35d4794f2981b0660dc01a2b45e00c198330368ad178c4138278adbab75bf904da5ea86ead2d7c3ef7debc9bc3785e4fbdf7af86f0de3a02fa622c0da6b116251d58948cab723246475918c4aadb12624f29893d8534f61ec3ca7b0c4b793127b0c198331268ac4989306624f61a2b46624e49894056eadd602b926ecc49bab12624e558932e6f0cb99739562ac49bc3127b0d91b231269ac4989364624f61a6b4e7b1741ec312bd6c498966c624f630cbd8⟩,
⟨108,8,[w 2,w 3,w 824,w 5,w 6,w 0,w 4,w 1],hints 0x1e55327955223ac75a914ca42bca8eaf298371160d4463ac75a23c45abb068eac198343b60d0c1e53ca8610ed8d306794c19a5cb969744e3ac75a272e63db4b8ead2da5d6069704de53ca82758209b4b794d2e09b4568ad2d83306696d1586c1360cc35bc49e6f13423ac759a127a4f3788eade1bc3ca6f0b4eb0560c74f29e5378ac0de268323646de1833066f0c8d91cd060cc1b1d4136e8de1a5b4b6f104dbc5cb696d2d7949e93d8ea3ac75c7527a4f2f28eb1d739bca795d22b03fcdb2f29e55d9ac158181b23647c4583306e22c8d91b0360cc1b8cc138278bda5b4bbff04dbaea9696d2fa0ad37aac0dbc3786231d588c8b98f22e45c75916c4663b11622f9988c17794f2a0bbe6798c45e531182ec19833116e0c4588b0662305db8372622d2d88b4d8bcd35a6b4b62ec462f311622b6188b2d6f0cb596e3a65ac45bc311622b6188b2d5f0cb596ad865ac457c3116251d58948cab723246475918c4aadb12624f29893d8ac0f61ec3ca7b0c4ab03127b0c198331268ac4989306624f61a2b46624a6989405696d2e02eff7bac49a5b12624e558932e6f0cb99739565cc49bc3126257558932ebe4cb99767165cc4b10b127b0c4588b1269ac4989311624f61a6b4e⟩,
⟨108,9,[w 165,w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0xc74f2a993ca5e95223ac75c5952299485c74f2a3abcac80c1b20306c814463ac75c8144720357c80c1a3ab06c80c1a1db06c810c1e53cac810c21db1ac80c19e5306c7504e5cc135e75963ac755e75965ccb9c7504e3ac135e6bcd79bfa5e704d79c135e6bd1e53cac8104da2b45c8112983306c81129a2b45c8104d83306c74de24f378c753423ac75c753424f478c74de23ab78c74de1e53785a6f554d3d5c74f55e53d55e8de147b78c80f5591b23c80de183306c80de191b09c80f5583309c74f5609bd55e6de225378c74de209b785e6f56253d5c74c463ab11c5922e63c8bc5922e3ac8bc74c4663b115e8c45f33115a705de53ca5a705df33cc5e8c45e5311c8105d83306c80c45b8311c80c4583311c8105db83725e6c4609b115e6d362f34d5e6d3609b4d5e6c462f3114ccc45f7b11c74cb5bc32dc74cb5f7b144bac45bc311c74c4a3ab12c59232adc8cc592323ac8cc74c4aadb125e8c49e53125a6f614d3d8c7af61e53d8c7ac4b1eb12c80f6183306c80c49a2b12c80c4983312c80f61a2b465e6c494d3125e701609c05c7d0171f3ddc7cc4a09b12534c49cab12c74cb9bc32ec74cb9cab155a6c49bc312534f6188b11534c49a6b12534c4988b12534f61a6b4ec74bca5ccb9c58b4a3ac75c58b4a5ccb9c74bca3ac755e782d79bfcc80c0de53cac80c0da2b45c8190183306c81901a2b45c80c0d833065e77797a34bc80c0e09b4b5c4a5dbc378c74bc9eabd5c74bc9bc3785a6a69eabd5534a59a6b4d5a6a6988b11534a55a6b4d5a6be988b115f8c16604c0c7ac1189312534c12604c0c7cc1589312⟩,
⟨108,10,[w 2,w 3,w 5,w 6,w 0,w 4,w 1],hints 0x5e4f2a993ca5a55223ac755a5522994855e4f2a3abca606c1981b066074463ac7560744581b57606c1a3ab06606c1a1db066070c1e53ca6070c21db1a606c19e53065e4d2e5cb4b5a53363ac755e73365cc7b5e4d2e3ab4b5e6d2dfe34b53104de53ca5e704dfe3d0528d2de534b60704da2b45606d2d83306606d2da2b0d60704d8330d5e4de24f3785e53423ac755e53424f4785e4de23ab785e4de1e5378526f56b03d55e4f55e53d5520de2b0378606f5591b23606de183306606de191b09606f55833095e4f55bab755e6de1a5b4b5e4de1bab4c516f55a5b4c5e4c463ab115a522e63c8b5a522e3ac8b5e4c4663b1150ec45f331150705de53ca4ff05df33cc4fac45e531160705d83306606c45b8311606c458331160705db83724eec45a5b115e6d35bab4d5e6d35a5b174dcc45bab114cec45f7b115e4cb5bc32d5e4cb5f7b144bcc45bc3115e4c4a3ab125a5232adc8c5a52323ac8c5e4c4aadb124b2c49e53124acf62073d8608f61e53d8608c4a07312606f6183306606c49a2b12606c4983312606f61a2b4649ac49c93125e7015a5b4b60b015c937660ac49a5b12486c49cab125e4cb9bc32e5e4cb9cab1547cc49bc312476f6188b1145ec49a6b1245ac4988b1244cf61a6b4e⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<320 then
  if i<160 then
   if i<64 then
    if i<32 then
     nb0[(i-0)]?
    else
     nb1[(i-32)]?
   else
    if i<96 then
     nb2[(i-64)]?
    else
     if i<128 then
      nb3[(i-96)]?
     else
      nb4[(i-128)]?
  else
   if i<224 then
    if i<192 then
     nb5[(i-160)]?
    else
     nb6[(i-192)]?
   else
    if i<256 then
     nb7[(i-224)]?
    else
     if i<288 then
      nb8[(i-256)]?
     else
      nb9[(i-288)]?
 else
  if i<480 then
   if i<384 then
    if i<352 then
     nb10[(i-320)]?
    else
     nb11[(i-352)]?
   else
    if i<416 then
     nb12[(i-384)]?
    else
     if i<448 then
      nb13[(i-416)]?
     else
      nb14[(i-448)]?
  else
   if i<576 then
    if i<512 then
     nb15[(i-480)]?
    else
     if i<544 then
      nb16[(i-512)]?
     else
      nb17[(i-544)]?
   else
    if i<608 then
     nb18[(i-576)]?
    else
     if i<640 then
      nb19[(i-608)]?
     else
      nb20[(i-640)]?
def fastViews : Fast.Table View := ⟨109,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨665,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 109 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn64 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn80 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn160 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 160 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn176 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 176 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 192 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn208 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 208 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn224 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 224 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn240 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 240 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn256 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 256 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn272 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 272 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn288 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 288 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn304 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 304 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn320 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 320 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn336 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 336 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn352 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 352 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn368 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 368 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn384 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 384 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn400 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 400 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn416 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 416 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn432 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 432 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn448 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 448 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn464 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 464 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn480 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 480 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn496 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 496 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn512 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 512 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn528 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 528 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn544 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 544 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn560 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 560 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn576 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 576 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn592 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 592 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn608 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 608 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn624 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 624 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn640 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 640 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn656 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 656 9 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mn2 cn48
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mn3 cn64
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mn4 cn80
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mn5 cn96
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mn6 cn112
theorem mn8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 16 mn7 cn128
theorem mn9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 160 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 16 mn8 cn144
theorem mn10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 176 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 160 16 mn9 cn160
theorem mn11 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 192 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 176 16 mn10 cn176
theorem mn12 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 208 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 192 16 mn11 cn192
theorem mn13 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 224 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 208 16 mn12 cn208
theorem mn14 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 240 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 224 16 mn13 cn224
theorem mn15 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 256 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 240 16 mn14 cn240
theorem mn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 272 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 256 16 mn15 cn256
theorem mn17 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 288 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 272 16 mn16 cn272
theorem mn18 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 304 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 288 16 mn17 cn288
theorem mn19 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 320 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 304 16 mn18 cn304
theorem mn20 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 336 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 320 16 mn19 cn320
theorem mn21 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 352 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 336 16 mn20 cn336
theorem mn22 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 368 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 352 16 mn21 cn352
theorem mn23 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 384 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 368 16 mn22 cn368
theorem mn24 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 400 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 384 16 mn23 cn384
theorem mn25 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 416 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 400 16 mn24 cn400
theorem mn26 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 432 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 416 16 mn25 cn416
theorem mn27 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 448 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 432 16 mn26 cn432
theorem mn28 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 464 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 448 16 mn27 cn448
theorem mn29 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 480 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 464 16 mn28 cn464
theorem mn30 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 496 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 480 16 mn29 cn480
theorem mn31 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 512 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 496 16 mn30 cn496
theorem mn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 528 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 512 16 mn31 cn512
theorem mn33 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 544 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 528 16 mn32 cn528
theorem mn34 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 560 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 544 16 mn33 cn544
theorem mn35 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 576 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 560 16 mn34 cn560
theorem mn36 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 592 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 576 16 mn35 cn576
theorem mn37 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 608 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 592 16 mn36 cn592
theorem mn38 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 624 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 608 16 mn37 cn608
theorem mn39 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 640 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 624 16 mn38 cn624
theorem mn40 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 656 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 640 16 mn39 cn640
theorem mn41 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 665 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 656 9 mn40 cn656
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 665 = true := mn41
def rootViewIdx : Nat := 108

end SignedProjection

abbrev W128 := BitVec 128

def pt128 (m : ℕ) : X := fun i : Fin 7 => m.testBit i.val

def proj128 (f : F) : W128 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 128 => f (pt128 m.val))).cast
    List.length_ofFn

theorem proj128_getLsbD (f : F) (m : ℕ) :
    (proj128 f).getLsbD m = if m < 128 then f (pt128 m) else false := by
  simp only [proj128, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 128 <;> simp [hm]

def norm128 (w : W128) : W128 := if w[0] then ~~~w else w

theorem norm128_not (w : W128) : norm128 (~~~w) = norm128 w := by
  unfold norm128
  cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm128_const (b : Bool) : norm128 (proj128 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm128_zero : norm128 0 = 0 := by decide
theorem norm128_allOnes : norm128 (BitVec.allOnes 128) = 0 := by decide

theorem signedOps128_zero_bit (a b z : W128) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj128_not (f : F) : proj128 (fun x => !f x) = ~~~(proj128 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm]

theorem proj128_and (a b : F) : proj128 (comb true a b) = proj128 a &&& proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

theorem proj128_or (a b : F) : proj128 (comb false a b) = proj128 a ||| proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

def Holds128 (S : Finset W128) (w : W128) : Prop :=
  norm128 w = 0 ∨ norm128 w ∈ S

theorem holds128_comb (S : Finset W128) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds128 S (proj128 a)) (hb : Holds128 S (proj128 b)) :
    Holds128 S (proj128 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds128 (insert z S) (proj128 (comb t a b)) := by
  have h128 : ∀ (x y : W128) (hx : norm128 x = 0 ∨ norm128 x ∈ S) (hy : norm128 y = 0 ∨ norm128 y ∈ S),
      (norm128 (if t then x &&& y else x ||| y) = 0 ∨ norm128 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm128 (if t then x &&& y else x ||| y) = 0 ∨
        norm128 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W128, norm128 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm128 at hu
      cases h : u[0]
      · simp [h] at hu; exact Or.inl hu
      · simp [h] at hu
        have := congrArg (~~~ ·) hu
        simpa using Or.inr this
    rcases hx with hx0 | hxm
    · rcases hz_all x hx0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show (0 : W128) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W128) &&& y = 0 from BitVec.zero_and]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (BitVec.allOnes 128 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm128_allOnes
        · change norm128 (BitVec.allOnes 128 &&& y) = 0 ∨ norm128 (BitVec.allOnes 128 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W128) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W128) = 0 from BitVec.and_zero]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (x ||| BitVec.allOnes 128) = 0
          rw [BitVec.or_allOnes]; exact norm128_allOnes
        · change norm128 (x &&& BitVec.allOnes 128) = 0 ∨ norm128 (x &&& BitVec.allOnes 128) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm128 x ∨ x = ~~~(norm128 x) := by
      unfold norm128; cases h : x[0] <;> simp
    have ey : y = norm128 y ∨ y = ~~~(norm128 y) := by
      unfold norm128; cases h : y[0] <;> simp
    generalize hu_eq : norm128 x = u at hxm ex
    generalize hv_eq : norm128 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm128_not, norm128_zero, norm128_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm128, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W128) (hz : z ∈ SignedProjection.signedOps u v) : norm128 z = z := by
        unfold norm128; simp [signedOps128_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W128) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm128 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm128 (if t then x &&& y else x ||| y) = 0 ∨
            norm128 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj128 (comb t a b) = if t then proj128 a &&& proj128 b else proj128 a ||| proj128 b := by
    cases t
    · exact proj128_or a b
    · exact proj128_and a b
  rw [hc]
  exact h128 (proj128 a) (proj128 b) ha hb

theorem holds128_of_av {s : Set F} {S : Finset W128} (hS : ∀ g ∈ s, Holds128 S (proj128 g))
    {f : F} (hf : Av s f) : Holds128 S (proj128 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm128_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj128_not]; simpa [Holds128, norm128_not] using hS u hu

theorem prog_to_build128 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W128, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds128 S (proj128 g)) →
      norm128 (proj128 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm128 (proj128 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds128_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds128_of_av hS ha
    have hhb := holds128_of_av hS hb
    rcases holds128_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps128_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars128 : List W128 :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#128,
   0xcccccccccccccccccccccccccccccccc#128,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#128,
   0xff00ff00ff00ff00ff00ff00ff00ff00#128,
   0xffff0000ffff0000ffff0000ffff0000#128,
   0xffffffff00000000ffffffff00000000#128,
   0xffffffffffffffff0000000000000000#128]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem target_norm : norm128 (proj128 target) = 0xfca8eca8fc88a888fca8e0a0fc880000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfca8eca8fc88a888fca8e0a0fc880000#128 : W128) &&
      SignedProjection.vk v == 10 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_10 : ¬ CoreSigned.build SignedProjection.signedOps (0xfca8eca8fc88a888fca8e0a0fc880000#128 : W128) 10 vars128.toFinset := by
  have shape : rootMatches128 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches128, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches128, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low11_target : Low 11 target := by
  intro k p
  by_contra hlt
  have hk : k ≤ 10 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm128 (proj128 target)) k vars128.toFinset := by
    apply prog_to_build128 p vars128.toFinset
    · intro u hu
      simp only [vars128, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [target_norm]; decide
  rw [target_norm] at hb
  exact no_target_10 (SignedProjection.pad_build hk hb)

theorem filter_lt_of_exists (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    (gs.filter fun g => !isNot g).length < gs.length := by
  induction gs with
  | nil => simp at h
  | cons a rest ih =>
    rcases h with ⟨g, hg, hnot⟩
    by_cases ha : a.op = .not
    · have hna : (!isNot a) = false := by simp [isNot, ha]
      simp only [List.filter_cons, hna, Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hne : g ≠ a := fun e => ha (e ▸ hnot)
      have lt := ih ⟨g, (List.mem_cons.mp hg).resolve_left hne, hnot⟩
      have hna : (!isNot a) = true := by
        cases a with | mk op ins => cases op <;> simp_all [isNot]
      simpa [List.filter_cons, hna] using Nat.succ_lt_succ lt


theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 12 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hnot := has_not_gate ⟨gs, o⟩ hF hev
  have hlt := filter_lt_of_exists gs hnot
  have hlegal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (hF g hg).1, (hF g hg).2⟩
  obtain ⟨k, hk, p⟩ := toProg gs hlegal o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = target := by
    funext x
    rw [← hev x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h11 := low11_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_97069__k12_aux

theorem PEqualNP.Outside.V_meta_97069__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073752615988414426104144068607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073752615988414426104144068607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97069__k12_aux.upper, PEqualNP.Outside.V_meta_97069__k12_aux.lower⟩
