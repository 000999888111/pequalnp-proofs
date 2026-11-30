import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95277__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (6755283984200976839896934824258385783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [5, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 9]⟩,
    ⟨.and, [3, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [13, 12]⟩,
    ⟨.and, [0, 4]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 11 :=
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

abbrev Word := BitVec 64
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
abbrev V64 := BitVec 64

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 64) (qq : q < 64)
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
abbrev View := Word × Fin 64 × Word × List Word × Nat × (Nat → Nat)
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
  | 0 => mismatch g ws (val % 64) ((val/64)%64)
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
def labelsBlock0 : Array Nat := #[
  1,
  3,
  5,
  9,
  13,
  17,
  21,
  25,
  29,
  33,
  37,
  41,
  45,
  49,
  53,
  57
]
def labelsBlock1 : Array Nat := #[
  61,
  65,
  69,
  73,
  77,
  81,
  85,
  89,
  93,
  97,
  101,
  105,
  109,
  113,
  117,
  121
]
def labelsBlock2 : Array Nat := #[
  125,
  129,
  133,
  137,
  141,
  145,
  149,
  153,
  157,
  161,
  165,
  169,
  173,
  177,
  181,
  185
]
def labelsBlock3 : Array Nat := #[
  189,
  193,
  197,
  201,
  205,
  209,
  213,
  217,
  221,
  225,
  229,
  233,
  237,
  241,
  245,
  249
]
def labelsBlock4 : Array Nat := #[
  253,
  257,
  261,
  265,
  269,
  273,
  277,
  281,
  285,
  289,
  293,
  297,
  301,
  305,
  309,
  313
]
def labelsBlock5 : Array Nat := #[
  317,
  321,
  325,
  329,
  333,
  337,
  341,
  345,
  349,
  353,
  357,
  361,
  365,
  369,
  373,
  377
]
def labelsBlock6 : Array Nat := #[
  381,
  385,
  389,
  393,
  397,
  401,
  405,
  409,
  413,
  417,
  421,
  425,
  429,
  433,
  437,
  441
]
def labelsBlock7 : Array Nat := #[
  445,
  449,
  453,
  457,
  461,
  465,
  469,
  473,
  477,
  481,
  485,
  489,
  493,
  497,
  501,
  505
]
def labelsBlock8 : Array Nat := #[
  509,
  513,
  517,
  521,
  525,
  529,
  533,
  537,
  541,
  545,
  549,
  553,
  557,
  561,
  565,
  569
]
def labelsBlock9 : Array Nat := #[
  573,
  577,
  581,
  585,
  589,
  593,
  597,
  601,
  605,
  609,
  613,
  617,
  621,
  625,
  629,
  633
]
def labelsBlock10 : Array Nat := #[
  637,
  641,
  645,
  649,
  653,
  657,
  661,
  665,
  669,
  673,
  677,
  681,
  685,
  689,
  693,
  697
]
def labelsBlock11 : Array Nat := #[
  701,
  705,
  709,
  713,
  717,
  721,
  725,
  729,
  733,
  737,
  741,
  745,
  749,
  753,
  757,
  761
]
def labelsBlock12 : Array Nat := #[
  765,
  768,
  769,
  772,
  773,
  776,
  777,
  781,
  784,
  785,
  788,
  789,
  793,
  797,
  800,
  801
]
def labelsBlock13 : Array Nat := #[
  805,
  808,
  809,
  813,
  817,
  821,
  825,
  829,
  832,
  833,
  836,
  837,
  841,
  845,
  849,
  853
]
def labelsBlock14 : Array Nat := #[
  857,
  861,
  865,
  869,
  873,
  877,
  881,
  885,
  889,
  893,
  896,
  897,
  900,
  901,
  904,
  905
]
def labelsBlock15 : Array Nat := #[
  909,
  913,
  917,
  921,
  925,
  929,
  933,
  937,
  941,
  945,
  949,
  953,
  957,
  961,
  965,
  969
]
def labelsBlock16 : Array Nat := #[
  973,
  977,
  981,
  985,
  989,
  993,
  997,
  1001,
  1005,
  1009,
  1013,
  1017,
  1021,
  1025,
  1029,
  1033
]
def labelsBlock17 : Array Nat := #[
  1037,
  1041,
  1045,
  1049,
  1053,
  1057,
  1061,
  1065,
  1069,
  1073,
  1077,
  1081,
  1085,
  1089,
  1093,
  1097
]
def labelsBlock18 : Array Nat := #[
  1101,
  1105,
  1109,
  1113,
  1117,
  1121,
  1125,
  1129,
  1133,
  1137,
  1141,
  1145,
  1149,
  1153,
  1157,
  1161
]
def labelsBlock19 : Array Nat := #[
  1165,
  1169,
  1173,
  1177,
  1181,
  1185,
  1189,
  1193,
  1197,
  1201,
  1205,
  1209,
  1213,
  1217,
  1221,
  1225
]
def labelsBlock20 : Array Nat := #[
  1229,
  1233,
  1237,
  1241,
  1245,
  1249,
  1253,
  1257,
  1261,
  1265,
  1269,
  1273,
  1277,
  1281,
  1285,
  1289
]
def labelsBlock21 : Array Nat := #[
  1293,
  1297,
  1301,
  1305,
  1309,
  1313,
  1317,
  1321,
  1325,
  1329,
  1333,
  1337,
  1341,
  1345,
  1349,
  1353
]
def labelsBlock22 : Array Nat := #[
  1357,
  1361,
  1365,
  1369,
  1373,
  1377,
  1381,
  1385,
  1389,
  1393,
  1397,
  1401,
  1405,
  1409,
  1413,
  1417
]
def labelsBlock23 : Array Nat := #[
  1421,
  1425,
  1429,
  1433,
  1437,
  1441,
  1445,
  1449,
  1453,
  1457,
  1461,
  1465,
  1469,
  1473,
  1477,
  1481
]
def labelsBlock24 : Array Nat := #[
  1485,
  1489,
  1493,
  1497,
  1501,
  1505,
  1509,
  1513,
  1517,
  1521,
  1525,
  1529,
  1533,
  1536,
  1537,
  1540
]
def labelsBlock25 : Array Nat := #[
  1541,
  1544,
  1545,
  1549,
  1552,
  1553,
  1556,
  1557,
  1561,
  1565,
  1568,
  1569,
  1573,
  1576,
  1577,
  1581
]
def labelsBlock26 : Array Nat := #[
  1584,
  1585,
  1589,
  1593,
  1597,
  1600,
  1601,
  1604,
  1605,
  1609,
  1613,
  1616,
  1617,
  1621,
  1625,
  1629
]
def labelsBlock27 : Array Nat := #[
  1633,
  1637,
  1641,
  1645,
  1649,
  1653,
  1657,
  1661,
  1664,
  1665,
  1669,
  1672,
  1673,
  1677,
  1681,
  1685
]
def labelsBlock28 : Array Nat := #[
  1689,
  1693,
  1697,
  1701,
  1705,
  1709,
  1713,
  1717,
  1721,
  1725,
  1729,
  1733,
  1737,
  1741,
  1745,
  1749
]
def labelsBlock29 : Array Nat := #[
  1753,
  1757,
  1761,
  1765,
  1769,
  1773,
  1777,
  1781,
  1785,
  1789,
  1793,
  1796,
  1797,
  1800,
  1801,
  1805
]
def labelsBlock30 : Array Nat := #[
  1808,
  1809,
  1812,
  1813,
  1817,
  1821,
  1824,
  1825,
  1829,
  1832,
  1833,
  1837,
  1840,
  1841,
  1845,
  1849
]
def labelsBlock31 : Array Nat := #[
  1853,
  1857,
  1860,
  1861,
  1865,
  1869,
  1873,
  1877,
  1881,
  1885,
  1889,
  1893,
  1897,
  1901,
  1905,
  1909
]
def labelsBlock32 : Array Nat := #[
  1913,
  1917,
  1921,
  1924,
  1925,
  1928,
  1929,
  1933,
  1937,
  1941,
  1945,
  1949,
  1953,
  1957,
  1961,
  1965
]
def labelsBlock33 : Array Nat := #[
  1969,
  1973,
  1977,
  1981,
  1985,
  1989,
  1993,
  1997,
  2001,
  2005,
  2009,
  2013,
  2017,
  2021,
  2025,
  2029
]
def labelsBlock34 : Array Nat := #[
  2033,
  2037,
  2041,
  2045,
  2049,
  2053,
  2057,
  2061,
  2065,
  2069,
  2073,
  2077,
  2081,
  2085,
  2089,
  2093
]
def labelsBlock35 : Array Nat := #[
  2097,
  2101,
  2105,
  2109,
  2113,
  2117,
  2121,
  2125,
  2129,
  2133,
  2137,
  2141,
  2145,
  2149,
  2153,
  2157
]
def labelsBlock36 : Array Nat := #[
  2161,
  2165,
  2169,
  2173,
  2177,
  2181,
  2185,
  2189,
  2193,
  2197,
  2201,
  2205,
  2209,
  2213,
  2217,
  2221
]
def labelsBlock37 : Array Nat := #[
  2225,
  2229,
  2233,
  2237,
  2241,
  2245,
  2249,
  2253,
  2257,
  2261,
  2265,
  2269,
  2273,
  2277,
  2281,
  2285
]
def labelsBlock38 : Array Nat := #[
  2289,
  2293,
  2297,
  2301,
  2304,
  2305,
  2308,
  2309,
  2312,
  2313,
  2317,
  2320,
  2321,
  2324,
  2325,
  2329
]
def labelsBlock39 : Array Nat := #[
  2332,
  2333,
  2336,
  2337,
  2341,
  2344,
  2345,
  2349,
  2352,
  2353,
  2357,
  2361,
  2365,
  2368,
  2369,
  2372
]
def labelsBlock40 : Array Nat := #[
  2373,
  2377,
  2381,
  2385,
  2389,
  2393,
  2397,
  2400,
  2401,
  2405,
  2409,
  2413,
  2417,
  2421,
  2425,
  2429
]
def labelsBlock41 : Array Nat := #[
  2432,
  2433,
  2436,
  2437,
  2441,
  2445,
  2449,
  2453,
  2457,
  2461,
  2464,
  2465,
  2469,
  2473,
  2477,
  2481
]
def labelsBlock42 : Array Nat := #[
  2485,
  2489,
  2493,
  2497,
  2500,
  2501,
  2505,
  2509,
  2513,
  2517,
  2521,
  2525,
  2529,
  2533,
  2537,
  2541
]
def labelsBlock43 : Array Nat := #[
  2545,
  2549,
  2553,
  2557,
  2561,
  2565,
  2569,
  2573,
  2577,
  2581,
  2585,
  2589,
  2593,
  2597,
  2601,
  2605
]
def labelsBlock44 : Array Nat := #[
  2609,
  2613,
  2617,
  2621,
  2625,
  2629,
  2633,
  2637,
  2641,
  2645,
  2649,
  2653,
  2657,
  2661,
  2665,
  2669
]
def labelsBlock45 : Array Nat := #[
  2673,
  2677,
  2681,
  2685,
  2689,
  2693,
  2697,
  2701,
  2705,
  2709,
  2713,
  2717,
  2721,
  2725,
  2729,
  2733
]
def labelsBlock46 : Array Nat := #[
  2737,
  2741,
  2745,
  2749,
  2753,
  2757,
  2761,
  2765,
  2769,
  2773,
  2777,
  2781,
  2785,
  2789,
  2793,
  2797
]
def labelsBlock47 : Array Nat := #[
  2801,
  2805,
  2809,
  2813,
  2817,
  2820,
  2821,
  2825,
  2829,
  2833,
  2836,
  2837,
  2841,
  2845,
  2848,
  2849
]
def labelsBlock48 : Array Nat := #[
  2853,
  2856,
  2857,
  2861,
  2864,
  2865,
  2869,
  2873,
  2877,
  2881,
  2884,
  2885,
  2889,
  2893,
  2897,
  2901
]
def labelsBlock49 : Array Nat := #[
  2905,
  2909,
  2912,
  2913,
  2917,
  2921,
  2925,
  2929,
  2933,
  2937,
  2941,
  2944,
  2945,
  2948,
  2949,
  2952
]
def labelsBlock50 : Array Nat := #[
  2953,
  2957,
  2961,
  2965,
  2969,
  2973,
  2977,
  2981,
  2985,
  2989,
  2993,
  2997,
  3001,
  3005,
  3009,
  3013
]
def labelsBlock51 : Array Nat := #[
  3017,
  3021,
  3025,
  3029,
  3033,
  3037,
  3041,
  3045,
  3049,
  3053,
  3057,
  3061,
  3065,
  3069,
  3073,
  3077
]
def labelsBlock52 : Array Nat := #[
  3081,
  3085,
  3089,
  3093,
  3097,
  3101,
  3105,
  3109,
  3113,
  3117,
  3121,
  3125,
  3129,
  3133,
  3137,
  3141
]
def labelsBlock53 : Array Nat := #[
  3145,
  3149,
  3153,
  3157,
  3161,
  3165,
  3169,
  3173,
  3177,
  3181,
  3185,
  3189,
  3193,
  3197,
  3201,
  3205
]
def labelsBlock54 : Array Nat := #[
  3209,
  3213,
  3217,
  3221,
  3225,
  3229,
  3233,
  3237,
  3241,
  3245,
  3249,
  3253,
  3257,
  3261,
  3265,
  3269
]
def labelsBlock55 : Array Nat := #[
  3273,
  3277,
  3281,
  3285,
  3289,
  3293,
  3297,
  3301,
  3305,
  3309,
  3313,
  3317,
  3321,
  3325,
  3329,
  3332
]
def labelsBlock56 : Array Nat := #[
  3333,
  3337,
  3341,
  3345,
  3348,
  3349,
  3353,
  3357,
  3360,
  3361,
  3365,
  3368,
  3369,
  3373,
  3376,
  3377
]
def labelsBlock57 : Array Nat := #[
  3381,
  3385,
  3389,
  3393,
  3396,
  3397,
  3401,
  3405,
  3408,
  3409,
  3413,
  3417,
  3421,
  3424,
  3425,
  3429
]
def labelsBlock58 : Array Nat := #[
  3433,
  3437,
  3440,
  3441,
  3445,
  3449,
  3453,
  3456,
  3457,
  3460,
  3461,
  3465,
  3469,
  3473,
  3477,
  3481
]
def labelsBlock59 : Array Nat := #[
  3485,
  3489,
  3493,
  3497,
  3501,
  3505,
  3616,
  3624,
  3632,
  3648,
  3664,
  3680,
  3696,
  3712,
  3720,
  3744
]
def labelsBlock60 : Array Nat := #[
  3752,
  3972,
  3976,
  4098,
  4102,
  4106,
  4110,
  4114,
  4118,
  4122,
  4126,
  4130,
  4134,
  4138,
  4608,
  4616
]
def labelsBlock61 : Array Nat := #[
  4624,
  4640,
  4648,
  4656,
  4668,
  4672,
  4676,
  4688,
  4704,
  4736,
  4744,
  4800,
  4868,
  4872,
  4884,
  4896
]
def labelsBlock62 : Array Nat := #[
  4904,
  4932,
  4960,
  4996,
  5000,
  5056,
  5060,
  5376,
  5380,
  5392,
  5396,
  5408,
  5424,
  5440,
  5444,
  5456
]
def labelsBlock63 : Array Nat := #[
  5472,
  5488,
  5508,
  5572,
  5640,
  5648,
  5680,
  5696,
  5712,
  5728,
  5744,
  5768,
  6404,
  6432,
  6440,
  6448
]
def labelsBlock64 : Array Nat := #[
  6468,
  6492,
  6496,
  6512,
  6528,
  6532,
  6596,
  6624,
  6696,
  6704,
  6748,
  6752,
  6768,
  6784,
  6788,
  6792
]
def labelsBlock65 : Array Nat := #[
  6816,
  6824,
  6848,
  6852,
  6880,
  7040,
  7044,
  7048,
  7536,
  7556,
  7620,
  7720,
  7792,
  7808,
  7816,
  8068
]
def labelsBlock66 : Array Nat := #[
  8980,
  8992,
  9000,
  9008,
  9024,
  9028,
  9056,
  9088,
  9092,
  9096,
  9120,
  9152,
  9156,
  9216,
  9232,
  9236
]
def labelsBlock67 : Array Nat := #[
  9248,
  9264,
  9280,
  9296,
  9308,
  9312,
  9328,
  9344,
  9348,
  9352,
  9356,
  9376,
  9408,
  9488,
  9492,
  9584
]
def labelsBlock68 : Array Nat := #[
  9600,
  9604,
  9664,
  9668,
  9744,
  9776,
  9856,
  9864,
  9920,
  10500,
  10536,
  10628,
  10656,
  10692,
  10720,
  11312
]
def labelsBlock69 : Array Nat := #[
  11376,
  11424,
  11456,
  11488,
  12936,
  12968,
  12992,
  12996,
  13024,
  13252,
  13328,
  13392,
  13424,
  13440,
  13500,
  13504
]
def labelsBlock70 : Array Nat := #[
  13508,
  13536,
  13764,
  14788,
  14816,
  15016,
  15472,
  15584,
  4259846,
  4259850,
  4325382,
  4325386,
  4329478,
  4329482,
  4390918,
  4390922
]
def labelsBlock71 : Array Nat := #[
  4395014,
  4399110,
  4456458,
  4456490,
  4460554,
  4464650,
  4464682,
  5308422,
  5308426,
  5373958,
  5373962,
  5378054,
  5378058,
  5439494,
  5443590,
  5443594
]
def labelsBlock72 : Array Nat := #[
  5447686,
  5505034,
  5509126,
  5509130,
  5509162,
  5513226,
  6356998,
  6357002,
  6422534,
  6422538,
  6426630,
  6426634,
  6488070,
  6488074,
  6492166,
  6496262
]
def labelsBlock73 : Array Nat := #[
  6553610,
  6553642,
  6557706,
  6561798,
  6561802,
  6561834,
  7405574,
  7405578,
  7471110,
  7471114,
  7475206,
  7475210,
  7536646,
  7540742,
  7540746,
  7544838
]
def labelsBlock74 : Array Nat := #[
  7602186,
  7606282,
  7606314,
  7610378,
  4631760906,
  4640215046,
  4644208646,
  4644208650,
  4644274186,
  4644278278,
  4644405258,
  4648402954,
  4648472586,
  5575344138,
  5577441290,
  5642522630
]
def labelsBlock75 : Array Nat := #[
  5643571206,
  5704388614,
  5704454150,
  5704519690,
  5706555398,
  5707603974,
  5708644362,
  5710741514,
  5710815238,
  5712707594,
  5712842758,
  5712908298,
  5715001354,
  5716049930,
  5716901898,
  5716971526
]
def labelsBlock76 : Array Nat := #[
  5717102602,
  5717106698,
  5719064582,
  5719068682,
  5719199754,
  5720047626,
  5720113158,
  5720113162,
  5720244234,
  5721096202,
  5721165830,
  5721227270,
  5721231366,
  5723258886,
  5723258890,
  5723262982
]
def labelsBlock77 : Array Nat := #[
  5723328518,
  5724241926,
  5724307466,
  5724381190,
  6778261514,
  6786584582,
  6790713350,
  6792806406,
  6793854982,
  6793854986,
  6794838026,
  6797000714,
  6798049290,
  7852920838,
  7852986374,
  7861239818
]
def labelsBlock78 : Array Nat := #[
  7861440522,
  7865434118,
  7865434122,
  7865499658,
  7865503750,
  7865630730,
  7866482698,
  7869628426,
  7869693958,
  7869698054,
  7869698058,
  7869767686,
  7871795206
]
def labelsGet (i : Nat) : Option Nat :=
  if i < 624 then
    if i < 304 then
      if i < 144 then
        if i < 64 then
          if i < 32 then
            if i < 16 then
              labelsBlock0[(i - 0)]?
            else
              labelsBlock1[(i - 16)]?
          else
            if i < 48 then
              labelsBlock2[(i - 32)]?
            else
              labelsBlock3[(i - 48)]?
        else
          if i < 96 then
            if i < 80 then
              labelsBlock4[(i - 64)]?
            else
              labelsBlock5[(i - 80)]?
          else
            if i < 112 then
              labelsBlock6[(i - 96)]?
            else
              if i < 128 then
                labelsBlock7[(i - 112)]?
              else
                labelsBlock8[(i - 128)]?
      else
        if i < 224 then
          if i < 176 then
            if i < 160 then
              labelsBlock9[(i - 144)]?
            else
              labelsBlock10[(i - 160)]?
          else
            if i < 192 then
              labelsBlock11[(i - 176)]?
            else
              if i < 208 then
                labelsBlock12[(i - 192)]?
              else
                labelsBlock13[(i - 208)]?
        else
          if i < 256 then
            if i < 240 then
              labelsBlock14[(i - 224)]?
            else
              labelsBlock15[(i - 240)]?
          else
            if i < 272 then
              labelsBlock16[(i - 256)]?
            else
              if i < 288 then
                labelsBlock17[(i - 272)]?
              else
                labelsBlock18[(i - 288)]?
    else
      if i < 464 then
        if i < 384 then
          if i < 336 then
            if i < 320 then
              labelsBlock19[(i - 304)]?
            else
              labelsBlock20[(i - 320)]?
          else
            if i < 352 then
              labelsBlock21[(i - 336)]?
            else
              if i < 368 then
                labelsBlock22[(i - 352)]?
              else
                labelsBlock23[(i - 368)]?
        else
          if i < 416 then
            if i < 400 then
              labelsBlock24[(i - 384)]?
            else
              labelsBlock25[(i - 400)]?
          else
            if i < 432 then
              labelsBlock26[(i - 416)]?
            else
              if i < 448 then
                labelsBlock27[(i - 432)]?
              else
                labelsBlock28[(i - 448)]?
      else
        if i < 544 then
          if i < 496 then
            if i < 480 then
              labelsBlock29[(i - 464)]?
            else
              labelsBlock30[(i - 480)]?
          else
            if i < 512 then
              labelsBlock31[(i - 496)]?
            else
              if i < 528 then
                labelsBlock32[(i - 512)]?
              else
                labelsBlock33[(i - 528)]?
        else
          if i < 576 then
            if i < 560 then
              labelsBlock34[(i - 544)]?
            else
              labelsBlock35[(i - 560)]?
          else
            if i < 592 then
              labelsBlock36[(i - 576)]?
            else
              if i < 608 then
                labelsBlock37[(i - 592)]?
              else
                labelsBlock38[(i - 608)]?
  else
    if i < 944 then
      if i < 784 then
        if i < 704 then
          if i < 656 then
            if i < 640 then
              labelsBlock39[(i - 624)]?
            else
              labelsBlock40[(i - 640)]?
          else
            if i < 672 then
              labelsBlock41[(i - 656)]?
            else
              if i < 688 then
                labelsBlock42[(i - 672)]?
              else
                labelsBlock43[(i - 688)]?
        else
          if i < 736 then
            if i < 720 then
              labelsBlock44[(i - 704)]?
            else
              labelsBlock45[(i - 720)]?
          else
            if i < 752 then
              labelsBlock46[(i - 736)]?
            else
              if i < 768 then
                labelsBlock47[(i - 752)]?
              else
                labelsBlock48[(i - 768)]?
      else
        if i < 864 then
          if i < 816 then
            if i < 800 then
              labelsBlock49[(i - 784)]?
            else
              labelsBlock50[(i - 800)]?
          else
            if i < 832 then
              labelsBlock51[(i - 816)]?
            else
              if i < 848 then
                labelsBlock52[(i - 832)]?
              else
                labelsBlock53[(i - 848)]?
        else
          if i < 896 then
            if i < 880 then
              labelsBlock54[(i - 864)]?
            else
              labelsBlock55[(i - 880)]?
          else
            if i < 912 then
              labelsBlock56[(i - 896)]?
            else
              if i < 928 then
                labelsBlock57[(i - 912)]?
              else
                labelsBlock58[(i - 928)]?
    else
      if i < 1104 then
        if i < 1024 then
          if i < 976 then
            if i < 960 then
              labelsBlock59[(i - 944)]?
            else
              labelsBlock60[(i - 960)]?
          else
            if i < 992 then
              labelsBlock61[(i - 976)]?
            else
              if i < 1008 then
                labelsBlock62[(i - 992)]?
              else
                labelsBlock63[(i - 1008)]?
        else
          if i < 1056 then
            if i < 1040 then
              labelsBlock64[(i - 1024)]?
            else
              labelsBlock65[(i - 1040)]?
          else
            if i < 1072 then
              labelsBlock66[(i - 1056)]?
            else
              if i < 1088 then
                labelsBlock67[(i - 1072)]?
              else
                labelsBlock68[(i - 1088)]?
      else
        if i < 1184 then
          if i < 1136 then
            if i < 1120 then
              labelsBlock69[(i - 1104)]?
            else
              labelsBlock70[(i - 1120)]?
          else
            if i < 1152 then
              labelsBlock71[(i - 1136)]?
            else
              if i < 1168 then
                labelsBlock72[(i - 1152)]?
              else
                labelsBlock73[(i - 1168)]?
        else
          if i < 1216 then
            if i < 1200 then
              labelsBlock74[(i - 1184)]?
            else
              labelsBlock75[(i - 1200)]?
          else
            if i < 1232 then
              labelsBlock76[(i - 1216)]?
            else
              if i < 1248 then
                labelsBlock77[(i - 1232)]?
              else
                labelsBlock78[(i - 1248)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 11)) % 2048)).getD 0
def viewsBlock0 : Array View := #[
  ⟨0xff00ff,⟨0,by decide⟩,0xec00c8,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],5,hints 0x80314618c5322314618c579e314618c5322314618c5⟩,
  ⟨0xff00ff00ff00ff,⟨0,by decide⟩,0xfc00f800ec00c8,[0xaa00aa00aa00aa, 0xcc00cc00cc00cc, 0xf000f000f000f0, 0xff000000ff0000, 0xff00ff00000000],6,hints 0x786314618c5322314618c579e314618c5322314618c585c314618c5322314618c579e314618c5322314618c5⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xeeeceac8,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],6,hints 0x786314618c5322314618c54cc314618c5322314618c579e314618c5322314618c54cc314618c5322314618c5⟩,
  ⟨0xff00ff0000ff00ff,⟨0,by decide⟩,0xfe00fa0000ec00c8,[0xaa00aa0000aa00aa, 0xcc00cc0000cc00cc, 0xf000f00000f000f0, 0xff00000000ff0000, 0xff00ff0000000000],6,hints 0x786314618c5322314618c579e314618c5322314618c5892314618c5322314618c579e314618c5322314618c5⟩,
  ⟨0x5555555555555555,⟨0,by decide⟩,0x5454505044444040,[0x4444444444444444, 0x5050505050505050, 0x5500550055005500, 0x5555000055550000, 0x5555555500000000],3,hints 0x2650c8996082650c899679e650c89967a4650c899685c650c8996862650c899679e650c89967a4650c8996⟩,
  ⟨0xf0f0f0f0f0f0f0f,⟨0,by decide⟩,0xe0c0a080e0c0a08,[0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000, 0xf0f0f0f00000000],3,hints 0x2314618c54cc314618c579e314618c54cc314618c5084314618c54cc314618c579e314618c54cc314618c5⟩,
  ⟨0x3333333333333333,⟨0,by decide⟩,0x3230323022202200,[0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000],4,hints 0x869c9f72724cc9c936a727d49c9f72724cc9c936a7285c9c9f72724cc9c936a727d49c9f72724cc9c936a72⟩,
  ⟨0xffff0000ffff,⟨0,by decide⟩,0xfaf80000eac8,[0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000],4,hints 0x88314618c5322314618c54cc314618c5322314618c585c314618c5322314618c54cc314618c5322314618c5⟩,
  ⟨0xff00ff00ff00ff00,⟨8,by decide⟩,0xfe00fa00ee00ea00,[0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000],4,hints 0x8a9c9dc27276e9c9dc2728109c9dc27276e9c9dc27289e9c9dc27276e9c9dc2728109c9dc27276e9c9dc272⟩,
  ⟨0xffffffff00000000,⟨32,by decide⟩,0xfefcfaf800000000,[0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000],4,hints 0x8d0a61442986f0a6144298970a61442986f0a6144298a90a61442986f0a6144298970a61442986f0a614429⟩,
  ⟨0xff00ffff00ff00,⟨8,by decide⟩,0xfc00f8ee00ea00,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],6,hints 0x2669c9dc27276e9c9dc2728109c9dc27276e9c9dc2725249c9dc27276e9c9dc2728109c9dc27276e9c9dc272⟩,
  ⟨0xffffffffffffffff,⟨0,by decide⟩,0xfefcfaf8eeeceac8,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],8,hints 0x76a314618c5322314618c54cc314618c5322314618c579e314618c5322314618c54cc314618c5322314618c585c314618c5322314618c54cc314618c5322314618c579e314618c5322314618c54cc314618c5322314618c5⟩
]
def viewsGet (i : Nat) : Option View :=
  viewsBlock0[(i - 0)]?
def nodesBlock0 : Array Node := #[
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf800f8, 0xff0000],hints 0x322f3df7191194f55ea8ca18630c653d57d4f3df7bcf18a315f799119032065196⟩,
  ⟨0,3,[0x700070, 0xaa00aa, 0xcc00cc, 0xff0000],hints 0x186f54f90c318af3df78c518631462996322f3df719132830c650c3322315f78c5⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0088],hints 0x322f3df719118630c6d194322650ca0da18a315f7bcf7dc645f79911b0650cb196⟩,
  ⟨0,3,[0x770000, 0xaa00aa, 0xcc00cc, 0xf000f0],hints 0x186650650c318a645f78c51863146299679e645f71917aa30c6d0c379e315f78c5⟩,
  ⟨0,4,[0x880088, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee322651eabd5328644ca1947aafa9e7bef79efb8c8bef322fbcca196008f3c01bcf0046440019118630c628c5⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xe000e0, 0xff0000],hints 0x322f3df7191186f546d0c3186650650c318af3df50c518a645f70c518631462996⟩,
  ⟨0,3,[0xe000e, 0xaa00aa, 0xcc00cc, 0xff0000],hints 0x186f84d28c318af3df78c518631462996322fb9e79911863286199418afbc62991⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xee0000, 0xf000f0],hints 0x79e645f7191186650650c3186f546d0c318a645f70c518af3df50c518631462996⟩,
  ⟨0,3,[0xee, 0xaa00aa, 0xcc00cc, 0xf000f0],hints 0x186788650c318a645f78c518631462996322fb8c8bcf18665061bd518afbc62bcf⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xee00ee, 0xf000f0, 0xff0000],hints 0x645e7bee322f3c04bcf0106440399100c30df08da18630cf10ca186650618c579efa8628c5322fb862bef18a30c62996⟩,
  ⟨0,4,[0x220022, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee322651eabd5328644ca1947aa315e7bea18a314c8bee18a304629947d4f3df53cf7dc645f719118630df78c5⟩,
  ⟨0,4,[0x440044, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee32230df08da18630cf10ca186fa9e7bef79efb8c8bef32230461bef79efa9e7bea322fb8c8bee32830c628c5⟩,
  ⟨0,3,[0xa000a0, 0xcc00cc, 0xfa00fa, 0xff0000],hints 0x62bcf7d431461bd534e30c628c318af59f53cf7def3cee8c53c430c650c3⟩,
  ⟨0,4,[0xa000a0, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bea32230dea8da18630cca194186315e7bea18a314c880d186314629947d4f3df53cf7dc644f10c33c430df78c5⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xfa00fa, 0xff0000],hints 0xfa9e7bea79efa9e7bee79e644c88c37aa36861bd518630dea8c332832861bea79efbde78c518afb9f780d18665061996⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff000a],hints 0x322f3df719132830c61994186650ca0c318a315f7bcf3ba645f799118665061996⟩
]
def nodesBlock1 : Array Node := #[
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xf50000],hints 0x322f3df5191186f55ea8c3186650650c318af3df78c518a645f78c518631462996⟩,
  ⟨0,4,[0xa000a, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bea32230dea8da18630cca194186fa9e7bef79e775f799118665061996022f3c083cf7dc64461994186650628c5⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0050],hints 0x322645f73cf186650ca0c3186650650c318af3df78c518a775f78c518631462994⟩,
  ⟨0,3,[0xaa00aa, 0xaf0000, 0xcc00cc, 0xf000f0],hints 0x186650650c379e645f71917aa30c6d0c318a645f70c51863146299618af3df50c5⟩,
  ⟨0,4,[0x500050, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0xfa9e7bee79e30dea8da18630cca0ca186315e7bea18a775f70c518631462994028f3c09bcf322644ca0c332830df78c5⟩,
  ⟨0,3,[0xaa0000, 0xcc00cc, 0xf000f0, 0xff00aa],hints 0xc88c57dc314628c318a6586199419430dee8c57dc645f79917c230c6d0c3⟩,
  ⟨0,4,[0xaa0000, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee32230deabd518630cca0ca186315e781618a645f70c5186314629967d4f3df71917dc645f08c37c230df78c5⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000, 0xff00aa],hints 0xf3de79917dcfb8c89917dcfb8c899418630cca0c37aa368618c3328328618c518afa9f78167dc645f799118665061994⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000fa, 0xff0000],hints 0x322f3df7191186f55ea8c332230c61bd57baf3df7bcf18a315f799118632061996⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf00050, 0xff0000],hints 0x322f3df7191186f54f90c3186650ca0c318af3df78c518a645f78c518631462994⟩,
  ⟨0,4,[0xaa, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee32230deabd518630cca0ca186f75f7bcf7dc645f7991186650619947d4f3c0d19103264461994186650628c5⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf500f0, 0xff0000],hints 0x322f3df7191186f54d28c3186650650c318af75f78c518a645f78c518631462996⟩,
  ⟨0,3,[0xa000f0, 0xaa00aa, 0xcc00cc, 0xff0000],hints 0x186f546d0c318af3df50c518631462996322f3df719132830c650c3322315f70c5⟩,
  ⟨0,4,[0x550000, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645f73ee32230dea8da18630cca0ca186f75f50c518a645f70c51863146299679ef3c0e991038645ea8c37aa30df78c5⟩,
  ⟨0,3,[0xcc00cc, 0xea00ea, 0xf000f0, 0xff0000],hints 0x7d4f3df73cf18af3df78c518a645f78c5186f546d0c3186658650c318a30c62bd6⟩,
  ⟨0,3,[0x2a002a, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df7191186f546d0c3186650650c318af3df78c518a645f78c518631462996⟩
]
def nodesBlock2 : Array Node := #[
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff00c0],hints 0x322645f73cf1866506d0c3186694650c318af3df78c518afbdf78c518631462bd6⟩,
  ⟨0,3,[0x3f0000, 0xaa00aa, 0xcc00cc, 0xf000f0],hints 0x186650650c318a645f78c51863146299679e645f71917aa30c6d0c379e315f78c5⟩,
  ⟨0,4,[0xaa00aa, 0xc000c0, 0xcc00cc, 0xf000f0, 0xff0000],hints 0xfa9e7bee79e30dea8da18630df70ca044f3c10bcf322644ca0c318af3df78c518afbdf78c518631462bd618a0800f8c5⟩,
  ⟨0,3,[0xa800a8, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df5191328f59eb194322650650ca18af3df78c518a645f78c518631462996⟩,
  ⟨0,3,[0x540054, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df7191186f846c0c3186650650c318afbde78c518afbcc88c532c314628c3⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xfc0000],hints 0x322f3df5191186f55e78c3186650650c318af3df78c518a645f78c518631462996⟩,
  ⟨0,3,[0xfc, 0xaa00aa, 0xcc00cc, 0xf000f0],hints 0x322650650ca18a645f78c53c431462996322fb8c8bcf18630cca3d518afbc62bcf⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xfc00fc, 0xff0000],hints 0xf3c13bcf04c645e7bea322fb8c89947d4f3cca0c3186644ca0ca18af3df78c504a3146282418a645f78c53c431462996⟩,
  ⟨0,4,[0xc000c, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0xfa9e7bee79e651f53cf328634ca3ee18af3df78c518afbdf78c53c43146299679efa9e7bea322644618c318afbc62bef⟩,
  ⟨0,4,[0x300030, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bea32230dea8da186634c88c318af3df78c518a645f78c518631462bd67d4f3df53cf7dc644ca0c37de315f78c5⟩,
  ⟨0,3,[0xcc00cc, 0xee00aa, 0xf000f0, 0xff0000],hints 0x322fb9f719118af3df78c518a645f78c5186f586d0c3186650650c318a30c62996⟩,
  ⟨0,3,[0x2200aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df7191186f546d0c3186650650c318af3df78c518a645f78c518631462996⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xfc00f0, 0xff0000],hints 0x322f3df7191186f406d0c3186650650c318afbdf78c518a645f78c518631462996⟩,
  ⟨0,3,[0x3000f0, 0xaa00aa, 0xcc00cc, 0xff0000],hints 0x186f546d0c318af3df78c518631462996322f3df719132830c650c3322315f78c5⟩,
  ⟨0,4,[0xaa00aa, 0xcc0000, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645f73ee32230df50da186650650c379ef3c1719105a645ea8c318afbdf78c518a645f78c51863146299618a0b0158c5⟩,
  ⟨0,3,[0xaa0088, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df719132cf546d196322658cb3d518af3df78c518a645f78c518631462996⟩
]
def nodesBlock3 : Array Node := #[
  ⟨0,3,[0x550044, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df7191186f546d0c3186788640c318afbde78c518afbcc88c532c314628c3⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf000c0, 0xff0000],hints 0x322f3df7191186f546d0c3186650c88c318af3df78c518a645f78c518631462bd6⟩,
  ⟨0,3,[0xf000c, 0xaa00aa, 0xcc00cc, 0xff0000],hints 0x328f546d19418af3df78c53c431462996322fb9e799118630cc899418afbc62991⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000, 0xff00cc],hints 0xfa9e78333226441919179efb8c88c3186f3dea8da322fb8c8bd50623146283018af3df78c518a645f78c57c231462bd6⟩,
  ⟨0,4,[0xcc, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645f73ee322f51eabea322fb8c8bd518afbdf78c518a645f78c57c231462bd679ef3cc8bee322fb8618c318afbc62bef⟩,
  ⟨0,4,[0x330000, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x645e7bee322f51e78c3186650650c318af3df78c518a645f78c5186314629967d4f3df71917dc645ea8c37de315f78c5⟩,
  ⟨0,3,[0xaa00aa, 0xcc00cc, 0xf00000, 0xff00f0],hints 0x1f4191186650650c3186fb9eb8c318a645f78c518afbdf78c518631462996⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf00000, 0xf000f0, 0xff0000],hints 0x645e78377d4f3df7191186f546d0c3186650650c3186fe1fc0c318af3df78c518a645f78c518afbdf78c518631462996⟩,
  ⟨0,4,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000, 0xff00f0],hints 0xf3de7991322fa9f7037186650ca0c3186f55ea8c3186650ca0c318afbdf78c518afbdf78c518afbdf78c518631462996⟩,
  ⟨0,3,[0xaa00fa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x7d4f3df73cf186f546d0c3186658640c318af3df78c518a645f78c518631462bd6⟩,
  ⟨0,3,[0xaa000a, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df7191186f546d0c3186658cb0c318af3df78c518a645f78c518631462996⟩,
  ⟨0,4,[0xf0, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0xfa1f73cf186f546d0c3186650ca0c318af3df78c518afbdf78c5186314629967d4f3cc899132830cca0c30763141d0c5⟩,
  ⟨0,3,[0xaf00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322fb9f7191186f586c0c3186650650c318af3df78c518a645f78c518631462996⟩,
  ⟨0,3,[0xa000aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x322f3df5191186f59eb0c3186650650c318af3df78c518a645f78c518631462996⟩,
  ⟨0,4,[0xf0000, 0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0xfa1f5191186f55ea8c3186650650c318afbdf78c518a645f78c51863146299679ef3df71917aa30dea8c307c3141e8c5⟩,
  ⟨0,5,[0xaa00aa, 0xcc00cc, 0xf000f0, 0xff0000],hints 0x7e645f5191078fb9e7bcf072fb9f53ee070645e799106c30de78c306af55f53d5068f55e78da05e30df50c305430cc88c3052651f7194050650c88ca04630df70c303c315f50c5036fbde7bcf030fbdf53ef02e315e78c502a315f70c5024fbcc899101efbdf73ef01c314c88c5018fbc618c3016314ca0c5014314618c500afbcca196⟩
]
def nodesBlock4 : Array Node := #[
  ⟨4,3,[0x4444444444444444, 0x5050505050505050, 0x5555000055550000, 0x5555555500000000],hints 0x7a50c607bd23230e9df191322f4a291913290c609194328f59ea99432c658ca3d5⟩,
  ⟨5,3,[0xa0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c, 0xf000f000f000f00, 0xf0f00000f0f0000],hints 0x4ccf3d3fa66186f546d0c3186999ec0c318af3d438c518a9c9390c518631462a72⟩,
  ⟨6,4,[0x2222222222222222, 0x3030303030303030, 0x3300330033003300, 0x3333000033330000, 0x3333333300000000],hints 0x7d50ba19bea4cd0b9492664ccfa93fa667dd0ea1bbee7d4fb9f743770899936a6d4e50ba17a724e4fbdf7a724e09c9393ef4e4e393c272⟩,
  ⟨7,4,[0xaaaa0000aaaa, 0xcccc0000cccc, 0xf0f00000f0f0, 0xff000000ff00, 0xffff00000000],hints 0x4cd0b9492663230dcdd991322999369911870a0760c3186998d00c3186650650c318b0a4770c518a9c9390c518a6453c0c518631462996⟩,
  ⟨8,4,[0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000],hints 0x81113e08c0876f145e03b776f02229bb777113e0a3b877102e05bb876eee1dc40b4e51314d2724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨9,4,[0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000],hints 0x89715226c4b86f1521e43786f12e1dc3785115a1642885112e2c4288510de1cc2885315227429853132264298530de1c4298510a614c4c⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf800f8f800f800, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a4a093b877102e05bb876eee1dc40b4e50c5482724e500943a724e4c053c2724e4c113aa72⟩,
  ⟨10,4,[0x70007070007000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c08770a49e0bb877102e05bb84e50a5482724e500943a724e4c053aa7276ea49d4bb776f0221e3b7770edddc40b71c9c93c272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0088ff008800, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a4a093b877102e05bb876eee1dc40b4e50c5482724e4c0543a724e4e393c2724e4ee13aa72⟩,
  ⟨10,4,[0x77000077000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a4a0b3b876eee1dc40b4e50a5482724e4e393c2724e4c053aa72810a4a02c08810ede1e3b7816ee205bb88049c943a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff88008800],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770c758ebb877102e05bb876eee1dc40b4e4c05482724e500943a724e4e393c2724e4ee13aa72⟩,
  ⟨10,4,[0x77007700000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252502202c08524eddd4bb7524ee18ebb88629c948272⟩,
  ⟨10,5,[0x88008888008800, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76eee149412770ee205c0b770edddc3b88169ca18a904e49ca012874e49c9c72784e49c9dc275098a4825a9209502024c08090edc23bb7850ee180a72⟩,
  ⟨10,3,[0x33003300000000, 0xee00eeee00ee00, 0xf000f0f000f000, 0xff00aaff00aa00],hints 0x7169d620a754e49c93abb876eee1dc3128629d60b27582cede0fbb7862ee20b3b8⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb74e50a6022724e4e393c2727710160b3b876eee1dc4286029c93aa72⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xee00eeee00ee00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x180c2980ac05dbc05832edddbb01882c0543c3180aa1d3927260213ddbb9d76ea1c2740582d05980c284ea9d5dbc3776f0a1dc3b8⟩
]
def nodesBlock5 : Array Node := #[
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xee00eeee00ee00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x1dbc08878edddc40b816ee1dbbb877102d3abfe09c9d53ab8b8829d53927263b0220b40863aedde0bb7862ee18ebb88629d58ea75⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xee0000ee000000, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7810a4a02c08810ede21bb7770a498ebb876eee1dc42877102e043b84e50a5482724e4e393c2724e500827a724e4c053aa72⟩,
  ⟨10,4,[0xee0000ee00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7816a4a06c0b76f071dbc0b6030a602301602eddffb01804c053aa758110154940876f0dddbc08770ee20440b4e49c980c02⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xee00eeee00ee00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76ea4a18a9286302029c080a4ede1bbb786e1454931d63b0222cc08850ede1bbb7850ee1dc301852a4980b0181014180b0176f10580a724e50a180a75⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0022ff002200, 0xff00ff00000000],hints 0x8110c602c0876f0160cbb776f02220bb77710160b3b877102e05bb876eee1dc40b6030a602b014e49c943b01602ede01b015fcc0580bb8⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xdd0000dd000000, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb781101607c08810ede1e3b77710158ebb876eee1dc40b77102e05bb84e50a6022724e4e393c2724e502143a724e4c053aa72⟩,
  ⟨10,4,[0x22002222002200, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x6030a602b0176f0160cbb776ec0620b0177101615bb8602bf980bb876eee1dc31250f0c602a874e49c9cebb7806ede143b8⟩,
  ⟨10,5,[0x22002222002200, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76eee149412770ee205c0b770edddc3b8816c0614a92602c0604057602c05dbc41602bf980bb85250c5494310ad0202ac08882ede20bb7850ee139272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf400f0f400f000, 0xff00ff00000000],hints 0x76f0160cbb77710160b3b876eee1dc4284e50a6022724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x44000044000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb77710160b3b876eee1dc4284e50a6022724e4e393c2724e4c053aa7281101607c08810edc2cbb7816ee027a72⟩,
  ⟨10,4,[0x4400004400, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb781701606c0b76f071dbc0b4e50da022724e4e393c2724e4bfa142728110162a40876f0dddbc08770ee180a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff44004400],hints 0x80d02204405868edddbba976f0221e3b7770ee18eb1d8110360442876eef5dbc284e50a580a724e500943a724e4e393c2724e4bfa14a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xbb00bb00000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b777102e05bb876eee1dc40b52502202c08524eddd4bb7524ee18ebb84e500943a724e4e393c2724e4c053aa724e50a548272⟩,
  ⟨10,4,[0x33003300000000, 0x44004444004400, 0xaa00aaaa00aa00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b74e5009892724e4e398227277102e05bb876eee1dc40b4ea9c98ec0882d0218ebb7782ede18a726369ca093b8⟩,
  ⟨10,5,[0x44004444004400, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76e1794931d63b0222cc08850ede1bbb78509ca18a904e49ca012874e49c9c72784e4bfa142720baa482e29281016e0405a76f0dddbc37770ee180a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xec00ecec00ec00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49df3b776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e2d3c2724e4c053aa72⟩
]
def nodesBlock6 : Array Node := #[
  ⟨10,4,[0x4c004c4c004c00, 0xaa00aaaa00aa00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49e0bb776f0221e3b74e50a5482724e500943a724e4e393c272770a498ebb877102e05bb876eee1dc40b6029c93aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00a0ff00a000, 0xff00ff00000000],hints 0x810a4a02c0876ea49df3b776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e4e3943a724e4edd3c2724e4c053aa72⟩,
  ⟨10,4,[0x5f00005f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea4a0cbb7770a498ebb876eee1dc40b4e50a5482724e4e393c2724e4c053aa72810a4a02c08810ede1e3b7816ee205bb88049c943a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffa000a000],hints 0x810a4a02c0876eea5d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e4e39482724e500943a724e4edd3c2724e4c053aa72⟩,
  ⟨10,4,[0x5f005f00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252502202c08524eddd4bb7524ee18ebb88529c948272⟩,
  ⟨10,5,[0xa000a0a000a000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493be76eede0443c76eee14931d770ee205c0b770edddc3b88169ca14a904e49ca012874e49c9dba784e4c053aa720caa48322920c702031408882edc30bb80c0ee1c7272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00c8cc00c800, 0xf000f0f000f000, 0xff00ff00000000],hints 0x86d0160cc1977101606bb876eee1dc40b4e50da022724e4e393c2724e4c0614272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00faff00fa00, 0xff00ff00000000],hints 0x81115202c0886d0160cc1976eedddc40582cee2053b877019dddbb877102dc743680ae393927273ae393c27871cee21438e⟩,
  ⟨10,4,[0x5000005000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb77710160b3b876eee1dc40b4e50a6022724e4e393c2724e4c053aa7281101607c08878ede05bb8816ee143a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xfa00fa00000000, 0xff0000ff000000],hints 0x52502202c0876f02221bb776ea49d4bb777102e05bb8770a498ebb876eee1dc40b4e500943a724e50a5492724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xfa00fa00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x86f0221ac0877102e05bb8816ee1dc40b71d021d138e852e393c27871cee214b8e80b0220340876eede18a9277102ddc40b4e49c9c7429⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xfa00fafa00fa00, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810a4835a920d41a6040688110c5493a975310604443810edddbbb8524c75dc3b881702ddc40b770ee205c0b770ee205b8e862a49c738e810e89c72724e5105c727871cee21438e⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff000aff000a00, 0xff00ff00000000],hints 0x8110c602c0876f0160cbb776f02220bb77710160b3b877102e05bb876eee1dc40b71d0c602b8e4e49c943b8e710e39c73b771cee21438e⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xf50000f5000000, 0xff00ff00000000],hints 0x81101607c0876f015d4bb776f0221e3b77710160b3b877102e05bb876eee1dc40b4e50a6022724e502143a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xa000a0a000a00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493be76eede0443c76eee14931d770ee205c0b770edddc3b8816e3a18a9271ce3a043a271ce21c73b771cee21438e5250c5494310dd02036c08882ede143b8850ee139272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0050ff005000, 0xff00ff00000000],hints 0x810a4a02c0886ca49d4ba976eede1e408770a498ebb8814ee1dc428776ee1dc40b4e50a5482724e5009c72724e4e21ffa724e4c053aa72⟩
]
def nodesBlock7 : Array Node := #[
  ⟨10,4,[0xaa00aaaa00aa00, 0xaf0000af000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a498ebb876eee1dc40b810a4a02c08810ede1e3b7816ee205bb84e50a5482724e4e393c2724e4c053aa724e500943a72⟩,
  ⟨10,5,[0x50005050005000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110c5493a975310604443810ee14931d770ee205c0b77102ddc3b88169ca14a904e49ca012874e4e2220a724e4c053aa72862a4a18a920e30203840876eedddc40b77102dc7272⟩,
  ⟨10,4,[0x55000055000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832edddc40582cee1dbbb877102d394298089c93938e4f09c9393014ea9ca0440581f022043b7878ede05bb8816ee143a72⟩,
  ⟨10,5,[0xaa0000aa000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10214940f810edd493a976eede0443c76eee14931d770ee205c0b770edddc3b88169ca14a904e49ca042874e4e393c2724e4c053aa7280ca4a032920e7022313b78c4ede2cbb88b2ee201272⟩,
  ⟨10,4,[0x55000055000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x1394298089c9dbc05832eddc72724f09c9dc40582cee180a724ea9c9dbbb877102d43c0587ea1e0427250eeddcebb750eee1893b8⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000, 0xff00ffaa00aa00],hints 0x218a874e49c943c088110a60240876ee7601bb776f0160cbb776f0221c3b7770c4a143b87710160b3b877102e05bb876eee1dc40b⟩,
  ⟨10,3,[0xcc00ccee00ee00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x4eb0a60ba7576f0dddf3b77169d61c2757710a20b3b84e49c93abb876eee1dc312⟩,
  ⟨10,4,[0xaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x8110a607c0876f0dddf3b776f0221c3b77710a2073b877102e05bb876eee1dc40b80aa1d3927273aede01bb7624ee03bbb8⟩,
  ⟨10,2,[0xaa00aaaa00aa00, 0xfc00f8fc00f800, 0xff00ffcc00cc00],hints 0x770edddc4194e4c113aa724e4c053c272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f8fc00f800, 0xff00ff00000000],hints 0x76f0160cbb77710143cbb876eee1dc4394e50da022724e4c053c2724e4c113aa72⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc0088cc008800, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x1dc3b777106605bb8810edc3cbb74e4ee13aa724e4e393c2724e4c060b272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0088cc008800, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832edddc4050f6ee1dbbb87710e60440581f022043b70f4ede05bb84e50da022724e4e393c2724e4ee13aa724e4c0427a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ffcc00cc00],hints 0x80b02204436868edddbc1976f02220bb7770ee20440d8101eddbbbd76f05943c3180aa1d3927273aede01bb750f0ae0b287⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00],hints 0x76f02220bb777102e05bb876eee1dc40b4e49c9cebb7806edd893b809cee218c0880b02202bb7832ede0b3b8862a1e02a87⟩,
  ⟨10,4,[0xf000a0f000a00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc0583cedddc40582cee1dbbb877102dc743680ae39c438e71ceddc73b8850e3a0443680b02220bb7816ee205bb84e49c943b8e⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x20440581115218c318a901602c08863021dbc3176f0de02c0586f0c60cbb780aedddb87f76f106044088821a220bb7810edddc07e7710a202c058501f60b3b880aee1dc40877102c2dc0b81702205bb80f8ee205bb776eee21bbb8770edddc40b86f02d43c0550e1e218c310ed01602a87862a1c3a8734e4a1e0427250f105ceba276eeddd1441806a1ddbbb750f0a189057770ee028428850a1ddc3b8⟩
]
def nodesBlock8 : Array Node := #[
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0xa4a18a928630194940580b022043b7524ea5dbbb7883105dbbb78bf10ddbbb8524c75dc3b881702ddc3b881702ddc3b7770ee205c02862a4a012724e41d601287804ede01bb7804ee2143b8⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff00aa00, 0xff00ff00000000],hints 0x20443180b021dbc05832edddbc08882edddc40582cee1dc40b816ee1dbbb877102d43c3180aa1d3927273aede01bb7624ee2143b8⟩,
  ⟨10,5,[0xaa0000aa00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10214940f810edd493a976eede0443c76eee14931d770ee205c0b770edddc3b881700a18a9280500601408804ede01bb7804ee2143b85250c54943110502220bb7882ede143b8850ee139272⟩,
  ⟨10,4,[0x8800cc8800cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede05c0581b02ddbc1c76f02d394298089c93938e4f09c9393016029ca044058a9021dbc3776f021dc3b86029c980a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xf500f0f500f000, 0xff00ff00000000],hints 0x20440581f0221b40586d015dbbb77710160b3b8814ee1dc428776ee1dc40b4e50a6022724e4e39c72724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0x55000055000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x868edddbc19770ee1dbbbd76f059393016029c93938e4f09c9393016029ca2e408811016043b7878ede06c0881105943a72⟩,
  ⟨10,4,[0x33003300000000, 0x55000055000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x76eee1dc40b4e4e393c2724e4c053aa72810ede1e3b7816ee205bb850e9ca02bb7832ede0b3b88629ca0227280b0221b408⟩,
  ⟨10,5,[0x55000055000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc3176f0de02c0586f0c60cbb780aedddc0877710a202c0585021a0b3b880aee205bb776eee21bbb8770edddc40b86f02d394054e50a618c29853016022728629c9394414e4e39dbb8e71d1053c27276e9c9394284e4c05dc3016030a13aa727709ca0445c81115202c058a917207c0880b0220445f8101a5dbbb710b17e1e40876eedc4240b817021dc3b881102e0585a770ee04107550f02139272⟩,
  ⟨10,5,[0x55000055000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10194940580aedd493a976eede2fc4376eee14931d770ee205c0b770edddc3b88169ca14a904e50043aa724e4e393c2724e4c053aa728b8a4a2e2928110222fbb78beede05bb8816ee201272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaff000000, 0xff00ff00000000],hints 0x810a4a02c0876f0160cbb776f02220bb77710160b3b877102e05bb876eee1dc40b4e50c5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x550000ff000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a498ebb876eee1dc40b4e50a5482724e4e393c2724e4c053aa72810a4a02c08810ede1e3b7816ee205bb88049c943a72⟩,
  ⟨10,5,[0xaa00aa00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102218c0f810ede1bbbe76eede0443c76eee214428770ee205c0b770edddc3b88169ca18a904e500943a724e4e393c2724e4c053aa72524a4845c0811502220bb7882ede143b8850ee214a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000, 0xff00ffaa00aa00],hints 0x10c5494088a915204408525016043b786f0dddbbb7524ea5dbbb78110f1dbbb88510a1dc3b8524c75dc3b881702ddc3b7770ee205a724e4a4a14a908530203b408852ede1c3b7850ee214bb8⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00ccee00ee00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x8110c607c0876f0dddf3b776f0221e3b77710a18ebb877102e05bb876eee1dc40b4eb0a58fa754eaff83ba754eae2e1c2754e49c93abb8⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cc44004400, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810c760b40876ec75e0bb776f0221e3b7770c76143b877102e05bb876eee1dc40b4e50a58da724e5009892724e4e39822724e4ee13aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0fa00fa00, 0xff0000ff000000, 0xff00ff00000000],hints 0x8110c607c0876f0ddd4bb776f0221e3b77710a2143b877102e05bb876eee1dc40b4f10a614a784f0ffe01a784e49c93c3b7608c1214a78⟩
]
def nodesBlock9 : Array Node := #[
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f050005000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810ea60cc0876eea5df3b776f0221e3b7770ea5e0bb877102e05bb876eee1dc40b4e50a5d3a724e5009cea724e4edd3c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff00aa00, 0xff00ff00000000],hints 0x8110c602c0876f0dddf3b776f0221e3b77710a2143b877102e05bb876eee1dc40b50f0a614a874e49c943c0873aede01bb7624ee214bb8⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff000055000000, 0xff00ff00000000],hints 0x81101607c0876f0160cbb776f0221e3b77710160b3b877102e05bb876eee1dc40b4e50a6022724e502143a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xaa00aa00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102218c0f810ede1bbbe76eede0443c76eee214428770ee205c0b770edddc3b881708a14c318530203c408852ede1c3b7850ee214bb8524a4849c0812502048bb7120edc47bb811cee139272⟩,
  ⟨10,5,[0x55005500000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76eee14931d770ee205c0b770edddc3b8817089492724e500943a724e4e393c2724e4c053aa72862a4a2a4088a90221bbb786eede2b3b88acee214a72⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xea00eaea00ea00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c08868a49d4ba986f0221e4084e50a5482724e500943a724e4e393c272816a498ec0b81502e05c288170de0640b6029c93aa72⟩,
  ⟨10,4,[0x2a002a2a002a00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00c0ff00c000, 0xff00ff00000000],hints 0x810a4a02c08868a49d4ba976eede1e408816a498ec0b770ee205c28776eee0640b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x3f00003f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a498ebb876eee1dc40b4e50a5482724e4e393c2724e4c053aa72810a4a02c08810ede1e3b7816ee205bb88049c943a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffc000c000],hints 0x810a4a02c0876eeddd4ba983d0221e408770ee18ec0b81502e05c28816ef60640b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x3f003f00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252502202c08524eddd4bb7524ee18ebb88529c948272⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xc000c0c000c000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110d1493a97530de0443c81102d4931d81702a05c0b85102e1bc0c136a484d2921330204c40876eedddc3b84e50a5482724e500943a724e4e393c2724e4c053aa724e425c4b272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xfc00fcfc00fc00, 0xff00f0ff00f000, 0xff00ffcc00cc00],hints 0x770edddc405770eeddc29276f075dbb1d4e4c0580a724e4e39c72724e4c0580a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xf000f0f000f000, 0xfc00fcfc00fc00, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x20e3b8810ee1dc40b770a4a0440d810c75dc3b7771031dbc0813aedddebb74e4c0580a724e500943a724e4c0580a724e4e39c7272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x76f0160cbb77710158ebb876eee1dc4284e50a6022724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00fcfc00fc00, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x1dba9280aede1b29286ca49dbc3776e27ddc29213aee1dbbb87710e5ddbb84e50a5482724e4e39c72724e4c0580a724e4c0580a72⟩
]
def nodesBlock10 : Array Node := #[
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xfc0000fc000000, 0xff00ff00000000],hints 0x81101607c0876f015d4bb776f0204fbb77710158ebb877102e043b876eee1dc40c4e50a6022724e5021d12724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xfc0000fc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb777101606bb876eee1dc40b4e50a6022724e4e39c72724e4c0580a7281101618c0876f0dddbc0877102ddc40b6029c980a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xfc00fcfc00fc00, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110c54943152502051408142edd493be76eede040a076f0dddbbb8524279dc3b8839021dc40b770edddc40c4e50a5482724e500943a724e4c0580a724e4e39c72724e4c0580a72⟩,
  ⟨10,3,[0xae00aaae00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb77710160b3b876eee1dc4284e50a6022724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xc00000c000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb77710158ebb876eee1dc4284e50a6022724e4e393c2724e4c053aa7281101607c0813eede05bb88109c852272⟩,
  ⟨10,4,[0xc00000c00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x86d0160cc1977101606bb876cee1dc40b4e50a6022724e4e393c2724e4c0580a728110162a40876eede143b86029c980a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff0c000c00],hints 0x80d02204405868a49dbbb786f0221e40877102d8ebb8771072043b876cee1dc31d4e4c0580a724e500943a724e4e393c2724e4c0580a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xf300f300000000, 0xff0000ff000000],hints 0x52502202c0876f0221e3b776ea49d4bb777102e05bb8770a498ebb876eee1dc40b4e500943a724e50c5482724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xc000c0c000c00, 0xaa00aaaa00aa00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x838ee2043b8770ed9dc3a983b022244084e4c0580a724e500943a724e4e393c272816ee20440d810c75dbbb76029c980a72⟩,
  ⟨10,5,[0xc000c0c000c00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110d1493a97530de0443c810ee1490a9770ee20e408770ed9dc4374e50a5482724e500943a724e4e393c2724e4c0580a72150a4853a9281029a040a576eede05bb86029c980a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0030ff003000, 0xff00ff00000000],hints 0x810a4a02c0876ea49df3b776f0221e3b7816a498ec0b81502ddc3b876eed9dbc0b4e50a5482724e4e39c72724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xcf0000cf000000, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea4a0cbb7810a4a02c08810ede1e3b7770a498ebb876eee1dc40b77102e05bb84e50a5482724e4e393c2724e500943a724e4c053aa72⟩,
  ⟨10,4,[0x30003030003000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x76ea4a02bb7776a498ebbb76eed9dbc284e50a5482724e4e39c72724e4c053aa7286ca4a1b29286eedddc3b871c9c9c7272⟩,
  ⟨10,5,[0x30003030003000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493be76eede040ad76f02d4931d81702a05c0b850ed9dbc0b4e50a5482724e500943a724e4e39c72724e4c053aa72862a4a18a9215902055c0886eedddc3b871c9c9c7272⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x21b3b776f065393016029c93938e4f09c9dc3b876eef5dbc166029c980a72⟩,
  ⟨10,3,[0x33003300000000, 0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000],hints 0x13938e4f09c9dbbb87710dd80a724ea9ca02bb7832ede1b2728089ca0b3b8⟩
]
def nodesBlock11 : Array Node := #[
  ⟨10,4,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0d9dbc3780b0161bc36832ede02bb74e50153942986d0a614c058089ca1b2724e51053938e76ee39c74414f09c9dba727702c1dc42880b016140af82cee202bb8850edddbbb886eee1dc3b77710a21bc28770c0580c284e49ca143014eaee139272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede0443680b022043b7882edddc40582cee1dbbb87710a1dc40b810ee202c3680b0da20bb7882edd39272850ee2143b8⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x76f0160cbb74e50a6022724e4e393c2727710158ebb876eee1dc4286029c93aa72⟩,
  ⟨10,3,[0x3000f03000f000, 0xcc00cccc00cc00, 0xee00aaee00aa00, 0xff00ff00000000],hints 0x4e50a6022727710160fbb86029c93aa7276f0160cbb771c9c93c272770edddc428⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ffcc000000],hints 0x76f0160cbb74e5022022724e4e393c27277105a0b3b876eee1dc4166029c93aa72⟩,
  ⟨10,3,[0x3300ff00000000, 0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000],hints 0x4e4e393c27276eee1dc4286029c93aa7280aede0cbb78529ca0227280aee20b3b8⟩,
  ⟨10,4,[0xcc0000cc000000, 0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb74e50a6022724e4e393c2727710158ebb876eee1dc4286029c93aa7216d0145ac05168edc59bb78109ca2bbb8⟩,
  ⟨10,3,[0x2200aa2200aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x76f0160cbb77710158ebb876eee1dc4284e50a6022724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x2200aa2200aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0160cbb77710158ebb876eee1dc4288110160bc08810edc5c3b7816ee1394298089c93938e4f09c9393014ea9c827a72⟩,
  ⟨10,4,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc0000cc000000, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede05c0581b02e05bb7812edd394298089c93938e4f09c93940b8ae9c9dc40563aee1dbbb87710a2043b86029c93aa72⟩,
  ⟨10,4,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede05c0581b02ddbc1c76f02d394298089c93938e4f09c9393016029ca044058a9021dbc3776f021dc3b86029c980a72⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ffcc00cc00],hints 0x21b3b776f065dc3b876f075dbb1d4e4c0580a724e4e393c2724e4c0580a72⟩,
  ⟨10,3,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000],hints 0x1dbbb87710dd3938e4f09c9393014ea9ca02bb7832edd8ebb886c9ca02272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x76f0d9dbc3780b0161bc36832ede02bb77702f5dc42880b016140bc63aee202bb8850edddbbb886eee1dc3b77710a21bc284e50153942986d0a614c058089ca1b2724e51053938e76ee39c74414f09c9dba724e50a139301770c0580c284ea9c9dc272⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ffcc000000],hints 0x76f0220cbb77710258ebb876eee1dc4284e50a6022724e4e393c2724e4c053aa72⟩,
  ⟨10,3,[0x3300ff00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000],hints 0x76eee1dc4284e4e393c2724e4c053aa7280aede0cbb780aee18ebb88529ca02272⟩
]
def nodesBlock12 : Array Node := #[
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x76f0160cbb77710158ebb876eee1dc4281810145fc05810ede04bb84e50a6022724e4e393c2724e4c053aa724e42e059a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xfc00f0fc00f000, 0xff00ff00000000],hints 0x20440581f0221b40586d015dbbb77710158ebb8816ee1dc428850ee1dc4094e50a6022724e4e39c72724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0x3000f03000f000, 0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xff00ff00000000],hints 0x7710158ebb88110160f408816ee1394298089c9393014ea9c9394081689c9dbc05832edddc3b77710a04fbb771c9c93c272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc000000],hints 0x76f0160cbb77710158ebb876eee1dc4288110220f3b717eede06bb84e50a6022724e4e393c2724e4c053aa724e505c5aa72⟩,
  ⟨10,4,[0x3300ff00000000, 0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x76eee1dc428810edc603b7816ee13938e4f09c9393014ea9c93940816c9ca02bb7832ede02bb863aee207c088529ca02272⟩,
  ⟨10,3,[0x3300ff0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x76f071dbc0b4e4e393c2724e4c0580a7276f0d9dbc08770ee20440b6029c980a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x21b3b776f065dc3b876eef5dbb1d197022043b7178ede06c084e4c0580a724e4e393c2724e4c0580a724e502057a72⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0033cc000000],hints 0x76f0220cbb777102e043b876eee1dc40d4e5022022724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x1dbbb87710de043b717aede05bb84e4e393c2724e4c053aa724e50205827280aede0cbb763aee066c0886c9ca02272⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc3676f0de02c0586f0da0cbb780aedddc0cf7710a202c058503318ebb880aee2143b776eee21bbb8770edddc42886f0a2040c981115202c058a831e07c0880b022040c6810295dbbb71883085f40876eedc5d8ba817021dc3b84e50153942986d0a614c058089ca1b2724e51053938e76ee39c74414f09c9dba724e50a139301770c0580c284ea9c9dc2724e4169390b98110205b8b21629ca04272⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xee00aaee00aa00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x80ca4a02c0576ea49d4bb776f17e1e3b74e50a5482724e500943a724e4e393c272770a498ebb877115dde3b876eee1dc4286029c93aa72⟩,
  ⟨10,4,[0x2200aa2200aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0fc00f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x80ca4a02c0576ea49d4bb776f0221e3b7770a498ebb8771026063b876eee1dc4284e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x3000f03000f000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c08770a498ebb877102e05bb84e50a5482724e500943a724e4c053aa7276ea49d4bb776f0221e3b7770edddc40b71c9c93c272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffcc000000],hints 0x81102202c0576ea49d4bb776f07a1e3b777102d8ebb8771035de3b876eee1dc4284e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x3300ff00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f0221e3b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252502202c08524eddd4bb7524ee18ebb88529c948272⟩
]
def nodesBlock13 : Array Node := #[
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10194940580aedd493a976eede2fc3c76eee14931d770ee05d3bc76eee1dc4281aea486b2928110206abb71a8ede05bb84e50a5482724e500943a724e4e393c2724e4c053aa724e434c69272⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ccff00cc00, 0xff00ff00000000],hints 0x1019494065250214940f8102ee043b7524ea5dbc3776eede1bbb781117ddbc0b52504a05bb877102205bbc76f071dbc0b4e50a5482724e4c0580a724e500a012724e4e393c2724e4c0580a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xaa00eeaa00ee00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede05c0581b02ddbc1c76f02e0440f80b021dbc3776f021dc3b881102d80c2980ac0580bb7882c06143014ea9d539272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0000cc000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832edddc40563aee1dbbb87710a20440581f022043b713eede05bb84e50a6022724e4e393c2724e4c053aa724e502027a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xf000fcf000fc00, 0xff00ff00000000],hints 0x20440586d021dbc0583cede1bbb777101606bb8816ee1dc40b76eee1dc40b4e50a6022724e4c0580a724e4e39c72724e4c0580a72⟩,
  ⟨10,4,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff0000cc00],hints 0x86cedddbc1981701606c0b76f071dbc0b4e4c0580a724e4e393c2724e4c0580a72811021dbc3776f0dd8ec0b6029c980a72⟩,
  ⟨10,4,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff003300000000],hints 0x76f0160cbb781701606c0b76f071dbc0b4e50da022724e4e393c2724e4c0580a728a9021dbc3776f021dc3b86029c980a72⟩,
  ⟨10,4,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x21b3b776f06605c0b76f075dbc0d4e4c0580a724e4e393c2724e4c0580a7219b021dbc3776f0218ec086029c980a72⟩,
  ⟨10,4,[0xcc0000cc00, 0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x1dbc1c76f02d3938e4f09c9393016029ca02bb7832ede06c0b86c9ca0227276f0dddbc08770ee180a726029c865c08⟩,
  ⟨10,5,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc3676f0de02c0586f0da0cbb780aede058e281715a02c058ac38606c0b80b02e05bb776f0721bc1c838edddbc0b86f02d394054e50a61b4298530160227286c9c9394414e4e39dbb8e71d1053c27276e9c9394594e4c0605b0160316580a728169ca040e081115202c058a837e2a40880b022043b776e29a1bc371bcedddbc0886f0206e8ba77102205bb8810c058085b4e49c86e30160302139272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff0000cc00],hints 0x80ca4a04408868edddbba976f1521e3b7770ee18ec0b81502e05b1d76f071dbc0b4e4c0580a724e500943a724e4e393c2724e4c0580a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff003300000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50c5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xcc0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10194940580aedd493a976eede2fc3c76f02d4941281702a058ba76f071dbc0b4e50a5482724e500943a724e4e393c2724e4c0580a721caa4872292811021dbc3776f0dddc3b86029c980a72⟩,
  ⟨10,5,[0x33000033000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10214940f810edd493a976eede0445f76eee14931d77102a043b876eee1dc4284e50a5482724e500a012724e4e393c2724e4c053aa7280ca4a032921bb0222fbb78beede05bb88049ca01272⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x1dbc08878edddc40b816ee1dbbb877102d3940250e9c93938e4f09c9393014ea9c94940880b021493b7752edd8ebb88629c948272⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cc00000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76eee14931d77102e05bb876eee1dc40b1d0a4a2a4088a902223bb788eede143b84e50a5482724e500943a724e4e393c2724e4c053aa724e50a614a72⟩
]
def nodesBlock14 : Array Node := #[
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x205bb8816ee1dc3b777102ddbc08878edd393014ea9c93940250e9c93938e4f09c9493b863b02206c0863aedddebb78249c98da72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00f0ff00f000, 0xff00ffcc00cc00],hints 0x86d0220440586ca4a1b29276eedddc3b88110360431d63b1204eb1d4e4c0580a724e4e39c72724e4e39c72724e4c0580a72⟩,
  ⟨10,4,[0xf00000f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x86cedddbc19770ee1dbc1d76ec75393016029c93938e4f09c9393016029ca034088110161e3b781b0220431d8049c943a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0c000c000, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x83502204419868edddbc08878ede05c0b8110360431d76eef5dbb1d4e4c0580a724e5009cea724e4ede1c2724e4c0580a72⟩,
  ⟨10,4,[0xf000f0c000c00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x8bd02204436770ee20440d810c75393016029c93940273a9c9393016029c9d4bb776f0f2043b763aedddbbbd6029c980a72⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaee00aa00, 0xff00ffcc00cc00],hints 0x1393016029ca1b3b776f065c72724f09c9dc3b86029c980a7276eef5dbc16⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000cc000000, 0xff00ffcc00cc00],hints 0x80d0221b3b776f065dbc08878edddc3b88110360431d76eef5dbb1d4e4c0580a724e5020792724e4e393c2724e4c0580a72⟩,
  ⟨10,4,[0xff0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ffcc00cc00],hints 0x8bcedddbc1a81702ddbbbd76ec75393016029c93938e4f09c9393016029ca02c0876f0f1dbc0863b0220440d6029c980a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x7a40680d0214940881101a040f352501478c31868edd493b776f0c5db8f0524ea5db8ef76f17e044088be3b61e3b7810edc758e8770c75493b863b022044121c303609408810c746631d63aedddb8a986eef44f3b776ec761bb1d4e4a4939301862c0580a926029ca18a724e42193940281100a0107d50e9ca042724e51053938e76ee39c74414f09c9dba724e4c7539301824c0580b1d6029ca09272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0c000c000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810ea60cc0876eea5df3b776f0221e3b7816ea58ec0b81502e05c28770ee1dbc0b4e50a5d3a724e5009cea724e4ede1c2724e4c053aa72⟩,
  ⟨10,4,[0xf000f0c000c00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff0000ff000000, 0xff00ff00000000],hints 0x8110d207c087710a18ebb8771071ddbb84e50a58fa724e5009cea724e4c0580a7276eea61bbb776f0f2043b7816ee1dbbb86029c980a72⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00aaee00aa00, 0xff00ff00000000],hints 0x4e50a60227276f0160cbb771c9c93c2727710160b3b86029c93aa7276eee1dc428⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000cc000000, 0xff00ff00000000],hints 0x81101607c0876f0160cbb776f0221e3b77710158ebb877102e043b876eee1dc4284e50a6022724e50207c2724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xff0000cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76f0dddf3b78170a18ec0b76f071dbc0b4e50a58fa724e4e393c2724e4c0580a728110162a40876f0f1dbc08770ee20440b6029c980a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000, 0xff00ffcc00cc00],hints 0xa49490fa8110207cc088a903e040f776eedc7b3b786eef9dbbb78110f1dbbb87703ae1431d81115a0442876f0dddbc284e4c0580a724e50a58fa724e500943a724e4e393c2724e4c0580a72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ffcc00cc00],hints 0x2034088110161a3b776eea5dbc08878edddc3b88110360431d76eef5dbb1d4e4c0580a724e500943a724e4e393c2724e4c0580a72⟩
]
def nodesBlock15 : Array Node := #[
  ⟨10,5,[0xcc00cc00, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c76f1161429281115a0442876f0dddbc284e50a5482724e500943a724e4e393c2724e4c0580a721f8a4a04454811151dbc3776f0dddc3b86029c980a72⟩,
  ⟨10,4,[0x33003300000000, 0xbb00bbaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f022213b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252102202408520eddd3bb7636ee218a72⟩,
  ⟨10,4,[0x33003300000000, 0x880088aa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x76f022213b777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa728630221b408870ede1c3b7824ee148272⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0033ff000000],hints 0x76f0221bbb777102e05bb876eee1dc40b4e500943a724e4e393c2724e4c053aa7252502202bb7832ede06bb886c9ca02272⟩,
  ⟨10,3,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0ff00f000],hints 0x1dbbb87710dd3938e4f09c9393014ea9c9493b7832edd8ebb886c9c948272⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc0000ff000000, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x76eee1dc40b810edc80bb7816ee205bb84e4e393c2724e4c053aa724e500943a72524eddd4bb763aee202c088629c948272⟩,
  ⟨10,2,[0x33003300000000, 0xee00eaee00ea00, 0xf000f0f000f000],hints 0x4e4e398227282d0e60fc1f86c9ca0aa72⟩,
  ⟨10,3,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00c0cc00c000, 0xf000f0f000f000],hints 0x1dbbb877102d3938e6089c9393b82069ca02c3983306606bb886c9ca02272⟩,
  ⟨10,4,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00f0ff00f000],hints 0x76eede053b8770411ddbb877102d3938e71c9c93938e71c9c9393014ea9c94940880b0214943686ca498ebb886c9c948272⟩,
  ⟨10,4,[0xf00000f000000, 0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000],hints 0x76eee1dc40b4e4e393c2724e4c053aa72524ede0cbb763aee21b2725209ca1e3b7816ee205bb88049c943a72810a4a02c08⟩,
  ⟨10,5,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000],hints 0x1db90676f17e044088be4161e3b7810edddc40877102c7140b81702205bb819eee205bb776eee21bbb8770edddc40b86f02d390874e500a044028041f943a728109c9394414e4e39dbb8e71d1053c27276e9c93905e4e4c05dc3016021453aa727709c94910252501a0440880c40202a92811021494375250c5dbbb78630ddd4a9276eedc7e0eb63aa49dc3b88623fe18a924e49c9490fe5210c539272⟩,
  ⟨10,4,[0xbb00bbaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a420240876ea41d3bb776f022213b7770a418dbb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0x880088aa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x8110c607c0876f0e1df3b776f022213b77710c6093b877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0033ff000000, 0xff00ff00000000],hints 0x810a4a02c0876f0160cbb776f0221bbb777101606bb877102e05bb876eee1dc40b4e50a6022724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xfc00f0ff00f000, 0xff00ff00000000],hints 0x76ea4a0cbb7770a498ebb876eee1dc4284e50a5482724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc0000ff000000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a498ebb876eee1dc40b810a4a02c08810edc85bb7816ee205bb84e50a5482724e4e393c2724e4c053aa724e500943a72⟩
]
def nodesBlock16 : Array Node := #[
  ⟨10,5,[0x33003300000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10222a40f810ede1bbbe76eede0443c76f11475bb877102e05bb876eee1dc40b4e50a58fa724e500943a724e4e393c2724e4c053aa72524a48864082150221bbb786eede143b82129c884272⟩,
  ⟨10,4,[0xf00000f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dba92832edddc29263aee1dbbb877102d394295209c93938e4f09c9393014ea9ca0429280b0221e3b7816ee205bb88049c943a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf00000f0000000, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976eede0443c8b8a4a2e29221d0222fbb7770a498ebb877102e05bb876eee1dc40b7710720e3b84e50a5482724e500943a724e4e393c2724e50620c2724e4c053aa72⟩,
  ⟨10,4,[0x55005055005000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x21b405833065dc40582cee1ddbb877102d394298089c9393888829c9393014ea9ca0440581f021dbbb7879021dc40a7710a1c7272⟩,
  ⟨10,3,[0xcc00cccc00cc00, 0xee00eaee00ea00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x86d0160cc194e50a6022724e4e393c2722070160b4168510de1cc286029c93aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00c0cc00c000, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x21b4058330648240563b016144378730a20440581f021dbbb713f021dc3b84e50a6022724e4e393c2724e4c053aa724e502088a72⟩,
  ⟨10,4,[0xf00000f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x1dba92832edddc29263aee1dbbb87710a1394295209c93938e4f09c9393014ea9ca0d29286aa4a043b7816ee1ddbb88049c9cea72⟩,
  ⟨10,3,[0xaa00aaaa00aa00, 0xfc00fccc00cc00, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x76ea4a0cbb7770a498ebb876eee1dc4284e50a5482724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f000000000, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x76ea4a0cbb786ca4a1bbb7770a498ebb876eee1dc4287711208a3b84e50a5482724e4e393c2724e510a21a724e4c053aa72⟩,
  ⟨10,4,[0xf000f00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x1dbc3486cedddc428850ee1dbbb87710a1394298529c93938e4f09c9393014ea9c9492928a8ede1bbb7850ee2143b88529ca14a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x204436811151492928a90da02c085250208b43686d0f1492928790da1b115524a488990e76f0f2043b7770415dc428524a4a140ed63aee1493b8851022053b814cee1dc4087710a0894288162b5ddbb8878ee1dc0a077102e1e40b4e4a493942986d0a614a925209ca1b2724e44413938e810e39c706871c9ca042724e510d3938e878e39c744371c9ca1e2724e50a139301770c0580c284ea9c9dc272⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x10c54943152501949436525022044315250c5493b776e44e2fc3c770a498ebb8850ee1dc42877102e05bb8816ee1dc40b4e50a5482724e4e39c72724e500a012724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00f0ff00f000, 0xff00ff00000000],hints 0x20429280b0221b29286ca49dbbb7770a498ebb8814ee1dc428776ee1dc40b4e50a5482724e4e39c72724e4e39c72724e4c053aa72⟩,
  ⟨10,5,[0xf00000f000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110c54943152506e2fc08770a498ebb877102e05bb8816ee1dc40b4e50a5482724e500943a724e4e39c72724e4c053aa72862a4a18a92233021dbbb777102ddc40b71c9c9c7272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xaf00aaaf00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832edddc40582cee1dbbb877102e0443680b022043b7882ede05bb8816ee143c3680aa1dcebb7882edd893b8850ee139272⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xc000ccc000cc00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc05832ede05c0581b02ddbc3776f02e044058a9021dbc3776f021dc3b84e50a6022724e4e393c2724e4c0580a724e4c0580a72⟩
]
def nodesBlock17 : Array Node := #[
  ⟨10,5,[0xf00000f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x1dbc3676f0dd4929286f0da0cbb7524edddc1067710a1492928503bd8ebb8524ee205bb776eee21bbb8770edddc40b86f02d392924e50a61b429852a494827286c9c9394414e4e39dbb8e71d1053c27276e9c9394284e4c05dc3016030a13aa727709ca04406811151492928a901a02c085250208c913879021dbbb723902e05c08770ee20440b816295dc3b881100a010694e49c88dc0250f02139272⟩,
  ⟨10,5,[0xf00000f000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x101949436524edd493a976f06c89bb7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500a012724e4e393c2724e4c053aa7280ca4a032928110222fbb7816ee205bb88049ca01272⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xf000f0f000f000, 0xfa00faaa00aa00, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c084e50a5482724e500943a7276ea49d4bb776f02221bb771c9c93c272770a498ebb877102e05bb86029c93aa7276eee1dc40b⟩,
  ⟨10,4,[0xa000aaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f022213b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xf000f0f000f000, 0xfc00fccc00cc00, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c08770a498ebb877102e05bb876ea49d4bb776f0208a3b7770edddc40b4e50a5482724e500943a724e4c053aa724e4e393c272⟩,
  ⟨10,4,[0xc000ccc00cc00, 0xaa00aaaa00aa00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f022243b74e50a5482724e500943a724e4e393c272770a498ebb877102e05bb876eee1dc40b6029c93aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00f0ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xf0000ff000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00ff00000000],hints 0x76ea49d4bb7770a498ebb876eee1dc40b4e50a5482724e4e393c2724e4c053aa72810a4a02c08810ede1e3b7816ee205bb88049c943a72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f000000000, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102149405810edd493a976f0208abb7862a48924082470221bbb7770a498ebb877102e05bb876eee1dc40b77048890bb84e50a5482724e500943a724e4e393c2724e44808fa724e4c053aa72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000, 0xff00fff000f000],hints 0xa49494088a9152044088630da043b776f0c61bba986f0221e408816ee1dc40b7710a2143b877102e05bb8816ee1dc40b4e4e39c72724e50a614a724e500943a724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff00f000, 0xff00ff00000000],hints 0x810a4a02c08868a4a1ba9276eede1e408770a498ebb8814ee1dc428776ee1dc40b4e50a5482724e4e39c72724e4e39c72724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff00000f000000, 0xff00ff00000000],hints 0x810a4a02c0876ea4a0cbb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xf000f000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x1021494058110d21ba9286f0221e408770a498ebb877102e05bb8816ee1dc40b4e50a5482724e500943a724e4e39c72724e4c053aa72862a489440824f021dbbb777102ddc40b71c9c9c7272⟩,
  ⟨10,5,[0xf000f00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x102218c368110d218bb776f0208b3b77710a2143b877102e05bb876eee1dc40b4e50a614a724e500943a724e4e393c2724e4c053aa72524a4a2a4088a90221bbb7850ee2143b88529ca14a72⟩,
  ⟨10,4,[0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00aaaa00aa00, 0xff00ff00000000],hints 0x4e50a548272810a4a02c088049c943a7276ea49d4bb771c9c93c27276f022213b7770a498ebb86029c93aa7277102e05bb876eee1dc40b⟩,
  ⟨10,4,[0xaaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a02c0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩
]
def nodesBlock18 : Array Node := #[
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff000000000000, 0xff0000ff000000, 0xff00ff00000000],hints 0x10214940580ca4a2a40876ea49d4bb776f0222fbb776f17e2fbb7770a498ebb877102e05bb877115a2b3b876eee1dc40b4e50a5482724e500943a724e44b095a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000, 0xff00ffff000000],hints 0xa494940881101a2a40576f0de1bbb776f0de1bbb776f1521e3b777102e05bb87710a2143b877102e05bb876eee1dc40b4e500a012724e50a614a724e500a012724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0ff00f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x548a4a1b29276ea49d4bb776f0221e3b7770a498ebb877102dddbb876eee1dc4284e50a5482724e5009cea724e4e393c2724e4c053aa72⟩,
  ⟨10,4,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f00000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x810a4a0cc0876ea49d4bb776f0221e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500943a724e4e393c2724e4c053aa72⟩,
  ⟨10,5,[0xff000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0xa922a29276ea49d4bb776f1521e3b7770a498ebb877102e05bb876eee1dc40b4e50a5482724e500a012724e4e393c2724e4c053aa7280ca4a04408260edc97bb7816ee205bb88049ca01272⟩,
  ⟨10,5,[0xff00000000, 0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0xa920340876f0de1bbb776f0222fbb77710a2143b877102e05bb876eee1dc40b4e50a614a724e500943a724e4e393c2724e4c053aa72524a4a2a40886eede1bbb7850ee2143b88529ca14a72⟩,
  ⟨10,6,[0xaa00aaaa00aa00, 0xcc00cccc00cc00, 0xf000f0f000f000, 0xff0000ff000000, 0xff00ff00000000],hints 0x265022034082631514929225d1520340525b02149408254ede18bb72530dd4929224d0de18ba924aedd493b723cedc8ebb723517e0440823117c8bc3c21eede043b721aee083bb81fb0a1492921f70a07ab1d1d2ee1493b81ceee2043b81cd02c71c0b1b702e0440b1b2ee0683b815d02ddbbb7154ee21bbb8146ee1dbbb813902e1bc0b12a9c9492721290a618c2911b0a5492901189ca18a721129c84427210700a04402103008402870e89ca042720e49ca20a720dee39dbb8e0d8e3a20a780cc9c9dba720be9ca142720b0c05dc3010a8c061427509a9c9dc272⟩,
  ⟨11,5,[0xf8f8f8f8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf8f8f8f8f8f8f8f8, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf4fe999f53cf7d4f3dc2266708998653d57aa32865266340329ea8ca194f55393cf7de9c9332724e4fbd3938e71c9c8640c8194659f53cf7d4f3dc2266708998c8991194f54653d571c9c9c7272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf8f8f8f8f8f8f8f8, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c372690de1bc2e3766465c991322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191194f246545685d0822b3c97b632a170ca194f3c653d57d4f55eabcf7aa329f50ca194f24653b84cc999dc3c9340329330ca7aa644618ca7dc30c65191194f55f73d54e50f93944c85d0ba2643e85e9ca172724e4fa9393ef79ef3df7bea7de9c9e7a727de9993327278e9c9392664e4fbde3bef4e4fb862b8e322315c73ee4f09c8c89914e4328643c9328321e48ca1949c8ca196⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf8f8f8f8f8f8f8f8, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf4fe999f53cf7d4f3dc2266708998ca3d57aa650ca266340650618c3328f55393cf7de9c9332724e4fbc628c571c9c8f119432c659f53cf7d4f3dc2266708998c8991328f54650ca71c9c9c7272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf8f8f8f8f8f8f8f8, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173cc85cf15f53cf7d4f3dc226670899a1713685d2e5f53cf7d4f3dc2266708998c89913290b9ed994328f55ea994328998d019418630cca3d57aa650650ca4e50ba17a724e4f3df7a724cc9c9393ef18a315c72724e4e39c72723c4650cb196⟩,
  ⟨11,6,[0x7070707070707070, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a66186f2461c2885d0a2143c940630e170c3186f3c61bd57d4f55eabcf3e430df50c3186f2461bb84cc999dc3c934030d330c318b0f862c2985d0a614c3e40a316170c518afa862bef79ef3df7bea7de315e78c518a99862a7278e9c9392664e4315e38c54e430c618c5328314628c318a9c8ca1963230b8c8c377910de1bc2e376645e4191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da645331917dc650ca19118630cc8994194fb8618c3322e38c8bee18a315f738e4f0644628c5⟩,
  ⟨11,6,[0x7070707070707070, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173c885cf21f53cf7d4f3dc226670899861c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf7de31462a724e4314629dd71c314618c518a65a173cc85cf21f53cf7d4f3dc2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff88ff88ff88ff88, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3c61c2863a30c61bcf61430cc8c37376644c8bcf7dc644c88c319430cca42e87c650ca3d57aa65061bb8186650c8994328f54cb42287c658cb3d67ac658628c51866593a99632c64467196⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff88ff88ff88ff88, 0xffff0000ffff0000],hints 0x1333cf4fe999f53cf7d4f3dc2266708998ca3d57aa650618c3340651ea994328f55393cf7de9c8628c54e4fbd3938e71c9c86719432c659f53cf7d4f3dc2266708998c8991328f54ca3d571c9c9c7272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff88ff88ff88ff88, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c372770de1bc2e3766465f191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191328f24ca45685d0ba2b3c97b665217194328f3cca3d57d4f55eabcf7aa651f519432921061bb84cc30ddc4a2340651331947aa644c89947dc650ca191328f55f73d54e50f93944c85d08a2643e85e9ca172724e4fa9393ef79ef3df7bea7de9c9e7a727de99862a72796315392664e4fbde3bef4e4fb93938e322645c73ee4f09c8c89914e4f24670d13286506893a32c9c8ca196⟩
]
def nodesBlock19 : Array Node := #[
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff8888ffff8888],hints 0x1333cf4fe999f53cf7d4f3dc2266708998618c31b4650ca2663406506d194328368628c57de9c9332724e4fbd3938e71c9c93919432c659f53cf7d4f3dc2266708998c8991328368ca0da71c9c9c7272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff8888ffff8888, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c3727b0de1bc2e37664664991322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191328f24ca42c85d096163c97b665217194328f3c618da7d430c6d3cf1b4651f5194328f24ca3b84cc999dc3c9340651331941b4644c89947dc650ca191328369f70da4e50f93944c85d0ba2643e85e9ca172724e4fa862bef79e315f7bea7de9c9e7a727de9993327278e9c9392664e4fbde3bef4e4fb93938e322645c73ee4f09c8c89914e4369393c9328651e48da32c9c8ca196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff8888ffff8888, 0xffffffff00000000],hints 0x22dc2e8b70ba2dc2e8b70b9e7bcf4cd0b9492664cd002002664cd002002663230dcdd991322fb9f7191322fb9f7191322999369913290b9ed99418630dea994328f546d194328998d0194322650ca3d54e50ba17a7218a315f7a724e4fbdf7a724cc9c9393ef4e46453c1914e4650cb196⟩,
  ⟨11,5,[0xf0f0f0f0, 0x7777000077770000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c226670899861a6634030c6199432830c62a724e431462b8e71c314618c518a659e7a664fe999e7bea7d4f3dea8c31b430de78c57de315c2266708998c899132830cca0c371c315c70c57d4f3df53cf⟩,
  ⟨11,6,[0x7777000077770000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd13d3344b85d0ba25c4f52499a172663230b8c8c372810de1bc2e3766466d191322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c97c630e170c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e7c8316170c518a99862a7278e9c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19679f16de7c5485d0ba2a45b7b4f3e173cf79f001e7c084cc99a044004fef3d3326679efb9e7bea322645f53ee7dcf3cc89917d4f55eabcf18630de7bd51b4fa8618c379efbde7bea18a315f53ef7def3c628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff88888888],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c377990de1bc2e376645e4191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191329288618ec85c30c764841d865217194328f3cca3d57d4f55eabcf7aa651f5194328f24ca3b84cc999dc3c9340651331947aa644c89947dc650ca191328f55f73d54e50f8628ee85c3147743e1dc9ca172724e4fa9393ef79ef3df7bea7de9c9e7a727de9993327278e9c9392664e4fbde3bef4e4fb93938e322645c73ee4f09c8c89914e43b1390ee328650770ec32c9c8ca196⟩,
  ⟨11,5,[0x6666666666666666, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa663230dcdd991322f3df71913229993699118309c750c1182f586c0c11829a0670c1182658640c11863b2140c3186369ea8c3186ee1330c3186328ca0c332c30c628c5⟩,
  ⟨11,6,[0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da644ca42e87c650ca3d57aa650ca3b84cc650c8994328f54cb42e87c658cb3d67ac658cb2684cc6593a99632c645391961870a0760c3186f3c6d0c31869989d0c3186644650c328630c628c5⟩,
  ⟨11,5,[0x88888888f8f8f8f8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa667d4f3df53cf708999c2266328f55ea994328998d01947aa650650ca4e4f3df7a724cc9c9393ef4e4e39c72723c4650cb1967d4f3df53cf708999c22663226461743718630cca3d518a315c7272⟩,
  ⟨11,6,[0xf0f0f0f0, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11331947aaf54ca1944cc680ca3d5328651eaa7279efbd392664e49c9f7a7271ce3939272328658a03cf27af3e49a66276999e443726d0dc618c318a315f53cf7d4f3dc2266708998c8991328f54ca3d571c9c9c727285cf30a2c2e⟩,
  ⟨11,7,[0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461b94686f0de171bb3231a4c89917d4645f73cf79efb9f53ee322f3cc8991708645dba664cceddc226d322998c89947926522b42e85d159e4bdb3290b8ca19479e651eabea7aaf55e7bd5328fa8ca194792651dc2664ccee1e49a0328998ca3d5322644ca3ee328650c89947aafb9eaa7287c9ca2642e85d1321f42f4e50b9392727d49c9f7bcf79efbdf53ef4e4f3d393ef4cc999393c74e49c9332727def1df7a727dc9c9c7191322e39f72784e4644c8a727929c9e4994328f24a219678af25e2bcc85d0b9e63c9284f261742e794f24a0bc979ef3c9fbc927cf29e7bcf788f25e23cb4cc999e5bc9278f2533266272f249c3c93226449bbc926af24c8991792f2461bcd32830e43bc918af35390c5⟩,
  ⟨11,6,[0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da644ca42e87c650ca3d57aa650ca3b84cc650c8994328f5462c291dc31462bcf7d431462b014cc314629917dc314608c51863b2140c3186369f08c3186f1d330c3186328f10c379a30ccb0c5⟩,
  ⟨11,5,[0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef4861c2863a30c61be161430c62c2963e31462bd27d4314618c518af59f744185cfb9f53d27dcf48cb0c319430cc88c53d90ba179ec3d8f45e91ec18665061bef18a33862bd87dc7b182304⟩,
  ⟨11,6,[0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa6618b0a4770c518af3df50c518ac05330c57dd106173ee7d4f3df73cf70899936a6d322315c742e85ee39c73ef79ee393338e4ccfbc62a7218af25f738e4f09e061c281d830c61be11b430c61a6629230c628c318a9d46199619430cca0c3⟩,
  ⟨11,4,[0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x18b0a60b8c51870a20b0c318a30c629963230ddf9191322315f70c532c30ccb0c33d909a179ec18a338629ec18665061bef322798c8be2⟩,
  ⟨11,5,[0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x62c297c83153342e80a999808c54cc314c8c377e4644c88c57dc314c8a663d2645c742e85ee3862a7218ae393338e4ccfbcc8b8e322a1c61c287c630c628c318a65861a6629630c6199632c30cca0c3⟩
]
def nodesBlock20 : Array Node := #[
  ⟨11,5,[0xa0a0a0a0a0a0a0a, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd21870a18e8c3186f85850c33230dde1191322f49f519132c30ccb0c33d90ba179ec3d8f45e91ec18665061bef322798c8bd818b0a58f8c518af48a58c5186314629967dc314670c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c3740a644c8bcf7d4644c8a663d2645c742e85ee39c73ef79ee393338e4ccfbcc8b8e3230dc61c281d830c61be11b430c61a6629a30c6199632c30cca0c318b0a4770c518af3ca60c518ac05330c57dc315390c518631462996⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3777c645e943681ef49e91917dc64461c281d830c6199419430c61bd51b430d394365209c9391914d6645393d27d49c8619941866513329287c999369917086453327f7d499861994186650628c5⟩,
  ⟨11,5,[0xeeee0000eeee, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3777c64461c2881a30c619e219430d80c36808c05809917dc64461b011869a13329287c9993699170864461bd5186998628c57a503e1f3d2322fb8c8bd218665061bd54e49c980bd24ccfa93327f⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0xf4a18c0f7a46461bbbe322645e93ee3230fa18c3e862f48a83d229e6461b99186e30e140ec18630df08da18630cf10ca18665061b01862c7d80b017a4fa980b01322fb8c8a724e430d80a684cca4a1f2664cc9fdf52664da645c219192c99861bc7186998628c5⟩,
  ⟨11,5,[0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x62c2963e315f542e8b6fa9e90c51870a18e8c318a30c62996186f59850c33230dddf191322315f70c5322fb9f71913c430c650c33410ba1f1a018a338629a0340fbdf79a018665061bef322668c8be2⟩,
  ⟨11,6,[0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x18b0a4770c57d50ba2dbea79e3153342e524999808c54cc315333ea4fe998c8c37376644c88c57dc314c8bee7dc644c8a664da645f7c2e87cfbc62a7218af29f53ef7dea1d334024ccfbcc8bef32300861c281d830c628c318a65861bd61b430c61a662a430c619e219430cca0c3⟩,
  ⟨11,5,[0xaaaa0000aaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba0bbd21870a18e8c3186f59eb0c33230dddf191322f49f71913c430c650c33410ba1f1a0340f45e91a018665061bef322668c8be218b0a58f8c57d4314618c518a65862991882314670c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7c8f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da645f7c2e87cfbde7bef79ef29334024ccfbcc8bef32300861c281d830c61bd67ac30c61a662a830c619e219430cca0c318b0a4770c57d431462b014cc31462991882315390c518631462996⟩,
  ⟨11,4,[0xeeeeeeeeeeeeeeee, 0xfaf8faf8faf8faf8, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd2195082188ca194f59eb0ca18b0a5e10c518af49f70c518631462bd660908e17b04608f45e9304190320653ef18a79862bd8⟩,
  ⟨11,4,[0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffaa88ffffaa88, 0xffffffff00000000],hints 0x18b0a60b8c532d0961899618a30c629963230dddf191322315f70c532c644cb30a34109a179a018a338629a032c650cb3ef322668c8be2⟩,
  ⟨11,5,[0xaa88aa88aa88aa88, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd232d0ba1899632cf59eb1963230dddf191322f49f719132c644cb3d63410ba179a0340f45e91a032c650cb3ef322668c8bd818b0a58f8c518af48ab8c5186314629912ac314670c5⟩,
  ⟨11,5,[0x5544554455445544, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef4861c2863a30c61be161430cc8c3777c644c8bd27dc644f10c319430cd042e85e680d03d17a4680618c1186fbcc899a322f6062b1f85231462bea7a4314cb0c518afb8c88c5340314628ce⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xeeee0000eeee0000, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x1870a18e8c33230dddf1913c430c650c33410ce1f1a018665061ca6322668c8c377a50ce07bd27c230d850c37a4645f71917a268062c2963e314618c518a658629917dc314670c518af49f50c5⟩,
  ⟨11,5,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x1870a18e8c33230dddf1913c430c650c37a30ce1f3d1186f5461ce1322fd8c8bd318b0a58f8c51863146299618a645f70c57be315e940f87cf4861b0a186f84c8bee322f48d01a018afa862bd2⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x186f85850c37d4f49f53d23c430cf10c3340f45e91a018665061cb67b0680d03d818af49f50c51863146299618b0de208c519c315f53d27d4f48f10c33c430cc8991340f60d03d885c3161f0c5⟩
]
def nodesBlock21 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e945b7a51561742e8ab16e07bd285cf4861c4f1870a21742885113d8e8c385c30c61bd2186f85f53e17c2f49850c37d430cc8c2e3230dcae43786f0b9df19195a644c8bea322fb9e93d27dcfa9f71917a4645f71e23c4644618c3322788653ee18630cd043e3411621742e8b10fa1f1a085c680d03d2340f60adbd17b0f49e91a02b4681e20c3186681e399434030c61bc48ef2d9ec1913226821b99a340644c8bd886ef6062c3e18b0a6174298530f98f8c585c31462bea18a551e93d22a4fa9f50c57a4314ac8c3186315e38c518a30c6295878e65862bee18a534c8991292fb9f70c5322315e4bc919c314d00c5⟩,
  ⟨11,4,[0xaa88aa88aa88aa88, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230e1df1917a50da07bd27a4645f799132d0da09996322658cb3d632cf59eb19618b0a5480c518a645368c518af493f8c518631462996⟩,
  ⟨11,5,[0xaa88aa88aa88aa88, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd23230dddf191322f49f71917df0c617bef7a4fbde915e322fbcc8c3832d0c60999632cf59eb196322658cb3d632865862c2952431462bd24fe314629914da315390c518631462996⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffffcccccccc],hints 0x18630cd0266334644c8bee708644c8a6d7a2681e91a07d49993fa667a4645f719119c31462a724cc31462c1318a6453c0c518af49f50c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53d27a4fa8618c363a999333ea4fe999f7191322fb8c8bd27dc645c21913229b4d01a087d0b9e94107a4581334124cd2d8c8c373230de1f0c518a9a062bd27d4315330c518b04c629917dc315390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x133433524998c8c3777c645c21913229b5e943381ef49f52664fe999e91917dc644d04332c0680618c3322668c8bee340f45e91a018b0a58f8c54cc3146295e18a6453c0c518af49f50c519c31462a72⟩,
  ⟨11,5,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x133433524998c8c3777c645c21913229b5e8c33820f44618c3322fb8c8bd318b0a58f8c54cc31462bef18a645f78c57be31462a687a503e1f3d24cc9fd333ea322fb8c8bd2340681e93d118a9c862bd2⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319186eef8c89917a4fb8c8b8432264536c3e85d0fa173d22c6f48b126679699a5b19186e6461bcad85c586173d27d4f49f50c3186645f71917dc680d00c5852c7c628c57a4fa862a6618a314af8c5322fb862a7218af2462a68⟩,
  ⟨11,5,[0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53cf79efa9f7191322fb8c8bcf7dc644618c379efa9e7bea322fb8c8bee4e431462a7218af3d3e8c518a645358c54e431462a724cca4a1f2664cc9fde7a663229b4c8a664cd0498ea6618a9c862a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x133433524999f7191322fb8c8a664da645f53cf79efa9e7a664fe999e79917dc644618c363a998b0266322fb8c8bee79efa9e7bea4e431462a7218a9c9390c518a6453c0c518af3df50c54e431462a72⟩,
  ⟨11,5,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x133433524999f7191322fb8c8a664da644618c381a99a08266322fb8c8bee7de31462bef18ac05330c518a645f78c57de31462bef7d4f3de7bea4cc9fd333cf322fb8c8bcf7d4f3de7bea18a9c862bcf⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd333ee322645f719179efb8c89914cc9b4c8c3e85d0fa173cf2cef3cb32662ca99a4119186e6461b8c3186f3df53cf7d4c75331614cc645f71917dcf6c7643e18a316170c579efa8628c5602998628c5322fb862a7218a3b062c4a⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xe0e0e0e0e0e0e0e0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1743786ef21f53cf7d4f3dc226670899a1f42e87d0b9f53cf7d4f3dc2266708998c89911870a0760c3186f546d0c3186999ec0c3186788f10c3186650f10c318b0a4770c518af3df50c518a9c9390c518b0dd3c0c518ae39e48c518631462996⟩,
  ⟨11,5,[0xfefe0000fefe, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0b949266323104dd991322999369911870a1ec8c3186998d00c3186650650c318b0a4770c518ac05330c518a6453c0c51863146299679ef6a173cf4cc9fd333cf322fb8c8bcf18636861bd518a9c862bcf⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfefefefefefefefe, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173cc85cf15e796a79ef29333cb4ccf10c8c41376644c8bcf7dc644c8a664da6461b9911870a0760c3186f846d0c3186998d00c37aa30c6199419430c62c291dc31462bcf7de31462b014cc315390c518a6453c0c518631462996⟩,
  ⟨11,6,[0xe0e0e0e0e0e0e0e, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1743786f37df53cf7d4f3dc226670899861c281d830c61be11b430c61a6634030c6199432830c62c291dc31462bcf7de31462b014cc31462b8e71c314618c518a659e2c2e7990b9e7bea79efa9333844cce10c89911866506199418a9c862b8e⟩
]
def nodesBlock22 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff1010ffff1010, 0xffffffff00000000],hints 0x79f0f9ed3cf4cd0cd492664ccf3d3fa663230c8dd991322f3df7191322999369911870a0760c3186f54ca0c3186999fb0c3186634650c318b0a4770c518af3dc70c518a9c9390c518a645f78c518631462996⟩,
  ⟨11,6,[0x1010101010101010, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c41376644c8bcf7dc644c8a664da64461c281d830c61bd51b430c61a667b030c6198d19430c62c291dc31462bcf7d431462a724e4314629917dc314618c518a65a1743e85d0f9e53cf2daf3de226679699a1b99132830dc70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53cf7d4f3c61be11b430c619e23c430c62bcf4fa31462b8e71c314618c518a6593327f79e999333847089986199418699862a7218a9c9f53cf7d4f3cc89913c430cf10c371c315c70c5708999c2266⟩,
  ⟨11,6,[0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f171e7c548630c62a45c7b4f3e18bcf3230c4c8c372df0de1bc3137664671191322fa8c8bee79ef3df73ea7dc645e799118738861c288630a2141651d830e188c3186f3c61be17d4f85f0bcf1b430df50c3186644619e27dc788f119119430df70c318b0f862c298630a614c3e520316188c518afa862c0279ef3e013ea4fa315e78c518afb862b8e322645c73ee4d6314c88c54e430c618c5770314628c318a9c9dc1964cd0f93344b862a4a25c3e87c99a18a664ccf3d334008109fe003cf79e99a042664cc644c8b8476e9b5c2191322999dba664cc30c61bcb7706525b8c3186999dc26692231462a664e49c9330c518b1cd39272⟩,
  ⟨11,5,[0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230dcdd99179f0d9ed3cf79e645f71911870a0760c3186788650c3186f846d0c318b0a5480c518a645358c518af3df50c5186314629964cca4a1f2663229b4c8a664cc9fde7a6618665061a6618a9c862a72⟩,
  ⟨11,5,[0xeeee0000eeee, 0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230dcdd9911870a2068c3186788650c318b0a6020c518a645f70c5186314629964cca4a1f2663229b4c8a66186f5461a6618a99862b0179ef6a1f3cf322fb8c8bcf186ee061be118a9c862bcf4ccf3d3327f⟩,
  ⟨11,6,[0xee00ee00ee00ee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf862f69e799186e6ecc899179efb8c8c3e8630fa18bcf2e4f3cb899186e6461b8c38503b0618c37c2368618c33c432861bb8186316148ee18a315e7bea18a314c8bee18a9c8628c318a6593329287c9993327f79e998c8a6d32299a53a66186f1c61a6618a99862b01⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c2266708999e7a664fe999e7bea7d4f3c61a6634030c6199432830c61bd51b430c62a724e431462b8e71c31462bcf7d4314618c518a659c2266708998c89917d4f3df53cf32830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd1413344b8670ce25c5052499a19a663230ccc8c372e90de1bc3337664655991322e10c8bb74cc999dbb844da6453319179ef29e7c548670ce2a3ca7b4f3e19bcf79f001e7c084cc99a044004fef3d3326679efb9e7bea322645f53ee7dcf3cc89911872ac61c288670a2141661d830e198c318729861bb84cc999dc16234030d330c3186644619947dc650ca19119430df70c3186f3c61be17d4f55f0bcf1b430df50c318b0f862c298670a614c3e1dc316198c518a99862a7229e9c9392664e4316530c518afb862b8e322645c73ee4f0314c88c518afa862bca79ef3de53ea7d4315e78c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeee0000eeee0000, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x266866a493319186e6ecc89914cc9b4c8c3e8670fa19a662e299a5319186e6461bbcf866f69e7bcf4cc9fd333cf322fb8c8ce779e30e140ec18630d3315a18630cf10ca186650618c37c2368618c58523b8628c5602998628c5322fb862a7218a315e7bea18a30c62996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffeeeeffffeeee, 0xffffffff00000000],hints 0x21f42e87d0b9e7c2e7b4f3e73bcf4cd0b949266796999333c44ccf3d3fa663230dcdd99186e644c8c37322f3df7191322999369911870a0760c332830c61bd51b430c61a667b030c619e219430c62c291dc315390c518af3df78c518ac05330c518a645f78c518631462996⟩,
  ⟨11,5,[0xf0f0f0f0, 0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c226670899861a667a230c619e23c430c62b014cc31462bef7de314618c518a6593327f4ccf3de7bea7d4f3c61994186f5462a7218af3dc2266708998c89913c430cf10c37de315f78c57d4f3df53cf⟩,
  ⟨11,6,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd1413344b8670ce25c5052499a19a663230ccc8c372f10de1bc3337664673991322e10c8bb74cc999dbb844da6453319118739c61c288670a2141677b230e198c318738461c0b4cc99a059637a230d330c3186644619e27dc788f119119430df70c318b0f862c298670a614c3e1dc316198c518a99862b012a0c0580a664cc316708c518afb862bef322645f7bee7de314c88c57de30c618c57aa314628c318afbdea99679f0f9e7c54866f6a2a43e87cf3e19bcf79e999334088009fe042664ccf3e003cf79e644c8bea7dcfb9f5191322f3df73cf7d430c61bcf7aa651e78c3186fa9eabd579e31462bea7de9c9f50c518af3df7bcf⟩,
  ⟨11,6,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x266866a493319186e6ecc89914cc9b4c8c3e8670fa19a662e499a7099186e6461b8c38503b0618c34cc56c618c33c432861bd5186316148ee18a31580a6618a314c8bee18afbc628c318a659e7bda87cf3d3327f4ccf3cc8bee322f3de53cf18636861be118afa862bcf⟩,
  ⟨11,6,[0xeeee0000eeee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x22dc2e8670cd3342e52499933400800998c8c37376644c8bee7dc644c8a664da64461c281d830c61bd57aa30c61a667b030c619e219430c62c291dc31462bef7de31462b014cc314629917de314618c518a65a1f42e87d0b9e7bcf4cd00133400322fb8c8bee18665061bd518a9c862bef⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11333cf2f0f3cba2662de99a49c4186f1061b8c37c2368618c34cc570618c33c478861994186315e7bea18a31580a6618a3161bc4118a9c8628c318a659f53cf7d4f3dc2266708998c899185d0fa1f42e3c430cf10c385c3161f0c5⟩
]
def nodesBlock23 : Array Node := #[
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461b97c86f0de171bb3231e0c89917d4645f73cf79efb9f53ee322f3cc8991708645dba664cceddc226d322998c8bc587d0f9e642e85cf321f43e78b0ba173ca79ef3cbd97a2f25dde7bcf7945d8babc44cc999e59732e0f2d332667891dde216e322644b643786e5acc89912d30de1b8c38f030e1442e8510a0b40ec1870b8618c379e30df0bea7c2f85e78da186fa8618c38ee30e3ba664cd1dcb215d186998618c332230cf13ee3c4788c88ca186fb86194890e65061bcd1863161f0c58530ba14c2987c3b862c2e18a315f50c52aaf3de79537d4fa862bcf18a315330c560254580b014cc99862c7718a315f70c529c644c894a7dcfb86299118af25e4a7218af3462bc918630c6294818af24a2196⟩,
  ⟨11,6,[0x2020202020202020, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf7d431462a724e4314629914f0314618c518a6521f42e87d0b9f53cf7d4f3dc2266708999f71913c430dc70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf2f2f2f2f2f2f2f2, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173cc85cf15f53cf7d4f3d333cb4ccf11f744185cfb9f53cf7dcf3dc22664da9b4c89913290b9ed994328f55ea994328998d01947aa650618c33b6650ca3d518b0a4770c518af3df78c518ac05330c518a9c9c70c518ae393c0c518231462996⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0202ffff0202, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0ba02a66708999333843230ddf9191322f3df7191322998ce9913290b9f1994328f54618c3328998d0194322650650ca18b0a4770c518a9c9f78c518ac05330c518a645c70c518231462996⟩,
  ⟨11,6,[0x202020202020202, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a644ca42e7b6650ca3d57aa650ca266340650c899419432862c291dc31462bcf7de31462b014cc3146299171c314608c518a659e2c2e7990b9e53cf300f3d333844cce11f719118630d390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffd0d0ffffd0d0, 0xffffffff00000000],hints 0x79f0f9ed3cf4cd0cd492664ccf3d3fa667dd0ca19bee322645f73cf70899936a6d1870a0760c3186650ca0c3186998d00c3186650650c318b0a4770c518af3dc70c518a9c9390c518ae21f78c518631462994⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xd0d0d0d0d0d0d0d0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f744185cfb9f53cf7dcf3dc22664da9b61743e85d0f9e53cf304f3de2266796998c89911870a0760c3186f546d0c3186998d00c3186650650c3186650ca0c318b0a4770c518af3df50c518a9c9390c518ae21f70c518af25c70c518631462994⟩,
  ⟨11,5,[0x22002200220022, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53d27a4fa9f7191322fb8c8bd27dc644ca1947a4fa9e93ea322fb8c8bee4e431462a7218af493e8c518a645358c54e431462a724cca4a1f2664cc9fdf52664da645c219163a999f78c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0x22002200220022, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53d27d4f48ca3d57aa651ea994328f5462bd24fa31462b8e71c314608c518a6513327f7d499933384708998618c37de315f53d27d4f48c8991328f54ca3d571c315c70c5708999c2266⟩,
  ⟨11,6,[0x22002200220022, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a5171e94558630c62ac5c81ef4a18bd23230c4c8c3730b0de1bc3177c64673191322fa8c8bee7a4f49f73ea7dc645e9191329398ca4568630c62b18482465218994328f48ca3d57d4f55eabd27aa651f51947aa644c89947dc650ca191328f55f73d518b0f862c298630a614c3e520316188c518afa862c027a4f4a013ea4fa315e90c518afb862b8e322645c73ee4d6314c88c54e4f1c608c532831462bc718a9c8ca1944cd0f93344b862a4a25c3e87c99a18a664ccfa9334007a49fe003ea7d4999e92664ccfb936b84322645c23ee708998c899196ef2c61a6632830de3bcb7de998628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff2222ffff2222, 0xffffffff00000000],hints 0x21f42e87d0b9f542e8b6fa9e7bcf4cd0b949266796999333c44ccfa93fa663230dcdd991322fb9f7191322fb9f7191322999369913290b9ed994328f54618c3328f55ea994328998d0194322650ca3d518b0a4770c518a9c9f78c518afbdf78c518ac05330c518a645f78c518231462994⟩,
  ⟨11,6,[0x222200002222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da644ca42e7b6650ca3d51b4650ca266340650c8994328f5462c291dc31462bcf7de31462b014cc314629917de314608c518a6521f42e87d0b9f53cf4cd001334008826462099118630d390c5⟩,
  ⟨11,6,[0x2222222222222222, 0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da64460c271d430460bcf1b030460afe19c30460991190304ca42e7b6650ca3d57aa650ca266340650c8994328f54628c51863b2140c3186369f08c3186f1d330c3186328f10c34e430ca18c3⟩,
  ⟨11,6,[0x2222222222222222, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99862c291dc31462bcf7d431462b014cc315f744185cfb9f53cf7dcf3dc22664da9b4c88c53290b9ed994328f55ea994328998f619418a30462bd57aa650640c871d0ba17b8e71cf3df7b8e4cce39333ef4e4315f738e4f09e0618c3⟩,
  ⟨11,5,[0x2222222222222222, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x62c297c83153342e80a999808c54cc314c8c377e4644c88c57dc314c8a663d2644ca424856650628c118a650ca2663d8650c8994328361c742e85ee39390c57de3153338e4ccfbdc419171c644618c3⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0x2222222222222222, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa663230dd02991322f3df5191322998f49913290b9ed994328f55ea994328998f6194322650ca3d571d0ba17b8e71cf3df7b8e4cce39333ef710645c719118630c62c291dc31462bcf31631462b014cc315f70c51823146299418a9c9e48c5⟩
]
def nodesBlock24 : Array Node := #[
  ⟨11,6,[0x2222222222222222, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x62c291dc315f542e8b6fa9e78c54cd0b949266602315330c54ccfa93fa663230dcdd991322315f70c5322fb9f7191322999369913290b9f299418a30462994328f546c194328998d0194322650ca3d57df0ba1f3ef4e4315f53ef7dea1d334024ccfbdf71917de644618c3⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0x2222222222222222, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9f23cf4cd0b9492664ccf3de92663230dcdd991322f3df7191322999369913290b9f2994328f55ea994328998d0194322650ca3d57df0ba1f3ef7d2f3df7bcf4cd009333ef7dc645f799118630c62c291dc315f50c518ac05330c518a646208c51823146299418a9c9e50c5⟩,
  ⟨11,6,[0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319186eef8c89917a4fb8c8b84322645369a085d160d01a07a2f48d0194328644cd1917dc31614b1f18a315e93ea18a998628c578e314c8bee18a338629a087d0ba1f42e7d4f49f53d24ccf2d333c77dc645f719195a681390c5⟩,
  ⟨11,6,[0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd333ee322645f719179efb8c89914cc9b4c8994328f3df53cf7d5049334584cc645f71917dd0f8628c585c315e7bea18a31580a6618a314c8bee18a3a862bdb87d0ba1f42e7d4f3df53cf4cc611334827dc645f71911d83b1390c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11331947aaf54ca1944cc680ca3d5328651ea8c579efa8628c5602998628c586f104628c118a651f53cf7d4f3d331854cd24e20c378830dc618c34e4315f53cf7d4f3dc2266708998c8991328f54ca3d585c3161f0c585d0fa1f42e⟩,
  ⟨11,7,[0x2222222222222222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461b99586f0de171bb32321cc89917d4645f73cf79efb9f53ee322f3cc8991708645dba664cceddc226d322998c899490e6522b42e85d158c9bdb3290b8ca19479e651eabea7aaf55e7bd5328fa8ca19490c651dc2664ccee0c91a0328998ca3d5322644ca3ee328650c89947aafb9ea8c587c31614c2e8530a61f0ee18b0b8628c57d4314c83cf79e639f53ea18af3c628c54cc31580bc7602c053326618af1c628c57dc314c6191322629f73ee18a64462bc93123046294818af24ca19478b0fa1f3cc85d0b9e643e87cf161742e794fa9f518879ef3cc3bea7d4f29e7bcf788999333cb78e619e5a664ccf11e3bc4306fb9f7181322644bfbee7dc5f8c89918f052061bcd32830de4bc94e4f34628c5⟩,
  ⟨11,5,[0xf4f40000f4f4, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ba02a6632311df9191322998ce9911870a1ec8c3186998d00c3186650ca0c34e50ba17a724cc9c9393ef3ba645c71911863046199679ef6a173cf708999c2266322fb8c8bcf32830cca0c371c9c8628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf4f4f4f4f4f4f4f4, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173cc85cf15e799879ef29c2266708998c8c47376644c8bcf7d4644c8a6633a645f71911870a0760c3186f846d0c3186998d00c3186650ca0c3186650ca0c34e50ba17a724e4f3df7a724cc9c9393ef4e4e38628c53ba645c719118630461996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xb0b0b0b0b0b0b0b0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c47376644c8bcf7d4644c8a6633a64461c281d830c61bd51b430c61a667b030c6198d32230e173cc85cf21f53cf7d4f3dc2266708999f71913c430cca0c318b0a4770c518af3df78c518a9c9390c518a645c70c518631462a7218ae39c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff44ff44ff44ff44, 0xffff0000ffff0000],hints 0x1333ea4fe999f53d27d4f49c226670899861bd11b430c6199434030c619e23c430d393d27de9c93327218a3153938e71c9c8618c11869c9f53d27d4f49c2266708998c89913c430cf10c371c9c9c7272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff44ff44ff44ff44, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a516de945585d0ba2ac5b81ef4a173d24cd13d3344b85d0ba25c4f52499a172664ccf49334007d4faa003d24fe999f52663230b8c8c373390de1bc2e77c64662991322fa8c8bee7a4f49f73ea7dc645e91917dce11c21914cc644c8b84322fb93326d186f2461c2885d0a2143c91d830e170c3186f4861be17d4f45f0bd21b430df50c3187210619a04cc650d04a234030d330c3186644619e27dc788f119119430df70c34e50f93944c85d0ba2643e63e9ca172724e4fa9393ef7a4f49f7bea7de9c9e92727de999332728e69c93926618afbe488c54e4fb93938e322645c73ee4f09c8c89914e430c61b01340305808c31869c8d0272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff4444ffff4444, 0xffffffff00000000],hints 0x22dc2e8b70b9e7c2e7b4f3df53cf4cd0b9492664cd002002664ccf3de92663230dcdd99186e644c8c37322f3df7191322999369911870a0760c3186651ea8c3186f55ea8c3186999ec0c3186788650c34e50ba17a724e4fbc628c54e4f3df7a724cc9c9393ef4e46453c19118630461a72⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff44444444],hints 0x1f53d27a4fa9f7191322fb8c8bd27dc644619941d830c61be11b430c619e219430d394316029c9393d24fa9c9391914d664461afe1869c93329287c9993327f7d49993699170864461c12186999f7a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff44444444],hints 0x7d516df53cf85cf3de7c5b79efaa173ea4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a667dd0b9f7191798644c8c2e322fb9e43ee322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da6453319118728861c2885c652144841d830e170c3186f3c61be17d4f85f0bcf1b430df50c3186f2461c144cc99a0a3c98b030d330c3186644619e27dc788f119119430df70c34e50f93942985d0a614c3e18a9ca170c54e4fa9393ef79ef3df7bea7de9c9e7a727de999332723429c9392664e4fbe68bef4e4fb93938e322645c73ee4f09c8c89914e430c61c297b6306148c31869c9eda72⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0xf4a18c0f7a46461bbbe322645e93ee32230e140ec18630df08da18630cf10ca1869ca18a904e49c9e927d4e49c8c8a6b322bf861a7291b0c4d0c317a4fa9e93ea322fb8c8bee32830d80a724cca4a1f2664cc9fdf52664da645c2191186f1c61a667de9ca3ba66⟩,
  ⟨11,5,[0xf0f0f0f0, 0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x61be161430df53d27d4f48f10c33c430c673d27de338618c1186fbc671ec3d8338d03d17a4680ca0c37b0680d03d818a315f53d27d4f48f10c33c430cc89913d8338f60ce340f60d03d8⟩
]
def nodesBlock25 : Array Node := #[
  ⟨11,6,[0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a516de945585d0ba2ac5b81ef4a173d218713c61c2885d0a21444f63a30e170c3186f4861be17d4f85f0bd261430df50c33230b8c8c373490de1bc2e77c64657191322fa8c8bee7a4f49f73ea7dc645e91917dc788f119118630cc89e2194fb8618c319d0f86742a85d0861543e85e33a170ce19cfa8673ef7a4f49f7bea7de339e90ce7de30c618ce78e304670c3186fbde3bef19cfb8f31ec322644f63ee608338c8991340f24d045885d0ba2c3c98b0682171a0340f48d03d87d4f45ec3d27a4681f51a08d0f24ca1a018630dec191322681f719a340644c8bd87dcfba56bc918a680670c5⟩,
  ⟨11,5,[0x44444444f4f4f4f4, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa66322f3df5191322998ce991186f846d0c3186998d00c3186650ca0c34e4f3df7a724cc9c9393ef3ba645c71911863046199679f0cde7c2e708999c2266322fb8c8c3732830cca0c371c9c8628c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11330c37c2368618c34cc690618c33c478861a7279efbd392664e49c9f7a7271ce39390c11869c9e7bea79efaa49a6633899a23c3788f0dcca0c318a315f53cf7d4f3dc2266708998c89913c430cf10c371c9c9c727285cf30d442e⟩,
  ⟨11,7,[0x4444444444444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461b9a986f0de171bb32325cc89917d4645f73cf79efb9f53ee322f3cc8991708645dba664cceddc226d322998c88c379230e1442e8510a1e48ec1870b8618c379e30df0bea7c2f85e78da186fa8618c379230de4a664cd259e49a6186998618c332230cf13ee3c4788c88ca186fb861a7287c9ca2642e85d1321f42f4e50b9392727d49c9f7bcf79efbdf53ef4e4f3d393ef4cc999391a34e49c9332727df259f7a727dc9c9c7191322e39f72784e4644c8bc9312305e48c31869c9e4a7278af25e2bcc85d0b9e63c9344f261742e794f3de7bc97d4fa8cfbcf79ef29f53ea788f25e23cb4cc999e5bc933cf2533266336644c8bc97dcfb8cc991322f25f73ee792f24ca3cd18630e3c3c918af35390c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830dc742e85ee39c73cf7dee39c226671c998ee9913c430ccb0c318b0a4770c518af3d438c518a9c9390c54f0314618c518a651e68c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xecececececececec, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd23c50b9491e23c4fa93f9e23230dddf191322f49f51913c4644650ca3410ba1f1a0340f45e91a018630cf1266322668c8bd818b0a58f8c518af49f50c53c43146299618a6453c0c519c31462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xecececececececec, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4789e79e24cc789491e24ccf3d3fa663c4644650ca322f3df5191322998ce99118630cf142e79ef65e78ec708999c2266322fb8c88ec3c43146299618af3df50c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,5,[0xecec0000ecec, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ce02a663230ddf9191322998ce9913c50cdec9e23c4999e89e2322788650ca18b0a4770c518a9c9390c518a6453c0c53c43146299679ef6a1f3cf708999c2266322fb8c8bcf18630cf13d518a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xecececececececec, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a6461f42e87d0b9e79af79ef29c2266708998c8bee3230dcf142e35c788f13ea79e788f126635a788c89e2194328618c318b0a4770c518af3df50c518a9c9390c518a6453c0c54e431462a723c431462996⟩,
  ⟨11,6,[0x5050505050505050, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99861c281d830c61bd51b430c61a6634030c62c291dc31462bcf7d431462a724e4314618c518a651f742e882fb9f53cf7dcf3dc22664da9b4f10c319430cee8c53230dcdd991322f3e1e191322998ce99132830cca0c34f0315e6991⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffa0a0ffffa0a0, 0xffffffff00000000],hints 0x21f42e87d0b9f542e8b6fa9e7bcf4cd0b9492664cce11c22664ccfaa002663230dcdd991322fb9f7191322fb9f7191322998ce9911870a0760c3186788f10c3186f55ea8c3186998d00c3186650ca0c318b0a4770c518ae39f78c518afbdf78c518a9c9390c518a6453c0c518631462994⟩,
  ⟨11,6,[0xa0a00000a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf7de31462a724e4314629914f0314618c518a6521f42e87d0b9f53cf708999c2266882644f10c33c430dc70c5⟩,
  ⟨11,5,[0x5a5a5a5a5a5a5a5a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa661870a0760c3186f546d0c3186998d00c33bb0e1029dd3baf3df69dd3ba9ad331dd186320619943230dcdd991322f3df71913229b533191186328619e218a3153c191⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8bb74cc64461c281d830c61bd51b430c61a6634030cc88c3186f553c4388709e13c3cf7d49e135a6b4cd0e0628c5186320619947dd0ba20bee7d4f3df73cf70899936a6d368644f10c319430dc7278⟩,
  ⟨11,5,[0x5a5a5a5a5a5a5a5a, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa663bb0e1029dd3baf3df69dd3ba999359dd1870a0760c3186f546d0c3186998d00c3186650640c318b0a4770c518af3df78c518a9c9390c518a6453c0c5186314629e2⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99862c291dc31462bcf7d431462a724e43153c4388709e13c3cf7d49e1c22664d69acc88c51870a0760c3186f546d0c3186998d00c318a30c62a72186650640c371d0ba17b8e71cf3df7b8e708999c726636c315f72783c430ccb0c3⟩
]
def nodesBlock26 : Array Node := #[
  ⟨11,6,[0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319186eef8c89917a4fa8c8b84322645331a085d160d01a07a2f48d00c3186644cd1917b031614b1f18a315e93ea18a998628c578e314c8a7819c31462a7287d0ba1f42e7d4f49f53d2708999c22667dc645e49a035a681c70c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd3342e322645e419179efa8c89914cc674c88c3186f3df53cf7d4c75334584cc644dc1911d89c8628c54e4315e7bea18a3153927218a314c8a784e431462a7287d0ba1f42e7d4f3df53cf708999c22667dc645e48ec35c3b1c70c5⟩,
  ⟨11,7,[0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461bbc886f0de171bb322f20c89917d46462fbcf79f17df53ea322f3cc8991708645dba664cceddc219d322998c88c38d630e1442e8510a0dd0ec1870b8618c379e30deabea7aaf55e78da186fa8618c38d430ddc2664ccee0dc9a0186998618c332230cca437328650c89941870dc618c587c31614c2e8530a61f0ee18b0b8628c57d4316013cf79f009f53ea18af3c628c54cc315393c74e49c93327218af1c628c5362314d61913226dcdaa784e430c618c5328314628c318a9c8ca19478b0fa1f3cc85d0b9e643e87cf161742e794fa9f51b379ef3cd93ea7d4f29e7bcf788e11c23cb4cc999e5b84708f11332669326c5f73cd322645e49e23c45f8618c3360788f13c918630e449ac71cf34628c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8bb74cc64461c281d830c61bd51b430c61a6634030cc88c3186f55c742e85ee39c73cf7dee393338e4ccfbcee991186650619967dd0ba20bee882f3df73cf4da9b53338479a644618ca1866513c278⟩,
  ⟨11,6,[0x5050505050505050, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99862c291dc31462bcf7d431462a724e4315f744185cfb9f53cf7dcf3dc22664da9b4ee8c51870a0760c3186f546d0c3186998d00c318a30c62a72186650650c371d0be1738e71cf3df7b8e7de999c726679a3153c27832c30cca0c3⟩,
  ⟨11,5,[0xfafafafa, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53d27dcf4861bd51b430c6199419430dc73d2730e39f738e4d69ac619941866513327f7d499936a6d70899861994186651f7a667d4f49f53d2322645f7437186f5461bd54e49c9c74314cd0f933292⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0xf4a18c0f7a50c4dfc3191afa9e93ea7a4fba20c317dcfa9e93ee7a4644c88c38503b0618c37aa36861bd518630dea8c332832861b8e8630f9c738e7a4e61c72724e4fb9c726b186650619944cca4a1f2664cc9fdf526693099936a6d70899861994186651f7a66⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xfafafafafafafafa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1ef0ca79e329330ca340329333cf4fe998618c3194fb9e7bee79e80dc22664da9b465191194f5cc8bcf7d4644c8bb74cc645f7191322f6c640c8194659c73cf7dee393338e4ccfbdf738e4f09e0628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfafafafafafafafa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa667dd106173ee79efb9e7c4170899936a6d32311cdd991322f3df5191322edd331917dc644c8bc9195080e08ca194f79e78ca194998d00ca18630cc88ca194f5dc742e85ee39c73cf7dee393338e4ccfbdf738e4f09e0628c519032065196⟩,
  ⟨11,6,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c47376644c8bcf7d4644c8bb74cc64461c2840630c61bd53e430c61a667b030cc88c3186f55c742e85ee39c73cf7dee393338e4ccfbc628c5186f546198f7dd106173ee7d4f3df73cf70899936a6d86e644650c371cfb93c278⟩,
  ⟨11,6,[0x3232323232323232, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c41376644c8bcf7dc644c8a664da645eac2e7b6f55e7bd57aafa9eaa667b0998c898d322f5462c291dc31462bcf7de31462b014cc314629914f0314608c518ae3a173cc85cf15f53cf7d4f3d333cb4ccf11f71917dc644618c34e4315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfac8fac8fac8fac8, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd24cd0b9492664ccf493fa667dd0de1bbee7d4f49f73d232264536a6d3410ba091a0340f55ea9a018630cd02667aa680d03d571d0ba17b8e71cf49f7b8e18a315333ef7dce393c2783d87b1eb1a0⟩,
  ⟨11,5,[0xfafafafa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x1333ea4fe999f53d27dcf49c22664da9b4d03d17a4680618c37b0680d03ee71cf49f7b8e4cce39333ef7dce393c2783d87b2149a07d4f49f53d24cca493342e322645f7437340f60d03d818a315c7429⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3342e38d0ba3fbea7a4fa9e9266796998e2bee8830b9f73ea7a4fb9e93844cc9b53699132268217458340681e8bd234030c61bd8340681ec3d8340681f738e85d0bdc738e7a4fbdc726671c999f78c518afb9c72783d87b0a49a0⟩,
  ⟨11,5,[0xfa00fa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53d27a4fa9f73b776efb9dbbd27dcedc618c37a4fa9e93ea76efb9dbbee4e4c0580a724e4f493ea724e4e393c2724e4c0580a724cca4a172664cc9fdf5266322645c22664cd0498ea6618a31533272⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafac8c8c8c8, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa6685cf3e19bcf85c999492667d4f3df73cf70899936a6d322646173ee79ef55eabea7aa999ec26618630c763d57aafb9ebbd54e4f3df7a724cc9c9393ef18a31617a724e4e393c2724e4f553aa72⟩
]
def nodesBlock27 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd3342e7990b8e4bea79efa9e7a6639099a413ee8830b9f73ea79efb9e7b844cc9b53699132230c61bcf7d4f3df531d4cd161333db1d83b1eda037dc705f738e85d0bdc738e79efbdc726671c999f78c518afb9c727871cf6c7638e⟩,
  ⟨11,5,[0xf0f0f0f0, 0xfa00fa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53d27d4f4861bd51b430c6199432830d393d24fa9c93938e71c9c8619941866593327f7d499933384708998619a0186998628c54cc9c9f53d27d4f49dbbb732830cca0c371c9c9c7272708999c2266⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x999e7a7f4ccfa9e7bea79e998e5a66926fa9e7bea79ee11333844cd0de1b8c37aa368618c34cc68061bd518630dea8c332865061b8e79efbdc726671c999f78c518b105c7438186650619967d4f3df53cf708999c22669130b9f73ee32830cca0c371d0bdc742e⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccfeccfeccfeccfe, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef48c8c4177c644c8bd27dc6453329285c9993327f7a4998c8a6d32299861c2863a30c61be161430c6199419430cd00c318b0a5480c518af493e8c518a6453c0c54e431462a7218631462996⟩,
  ⟨11,6,[0xfa00fa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a516de945585d0ba2ac5b81ef4a173d276f0b9dbc4139710620c2e77cede71bb776efa9dbbee7a4f49f73ea7dcedde93b718738c61c2885d0a2141c81d830e170c3186f4861bd57d4f55eabd21b430df50c3186edc619947dc650ca3b719430df70c34e50f93944c85d0ba2643e5209ca172724e4fa9393ef7a4f49f7bea4fa9c9e92724e4fb93938e76ee39c73ee4f09c9dba724e430c61b01328651808c31869c8ca1964cd0b93344b89ea4a25c2e85c99a27a664ccfa9334007a49fe003ea7d4999e92664ccfb8c8b8476e645c23ee708999dba664cc30c61bcb770680e68c3186999dc266922fbc62a664e4315333ef4cd1cd39272⟩,
  ⟨11,5,[0xfafafafa, 0xfa00fa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x7d4f49f73d2186f546d0c3186650650c371cf49f7b8e7dce393c278186650619964cc9fdf52664da9b5c226618668061a667de9993338e7d4f49f53d276eeddf7441186f5461bd54e49c9c742e4cd0b933292⟩,
  ⟨11,6,[0xfa00fa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de942e39f0ba71bea7a4fa9e93ee8830b9f73ea7a4fb9e93b776e30e140ec18630dea8da186f54618c37aa30cca0ca186e3a1742f71ce39e93ef71c9c9393ee71c9e0619941866593329285c9993327f7d499a542664da9b5c226618668061a667de9993338e⟩,
  ⟨11,5,[0x3333323233333232, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ecbcf4cd0b9492664ccf3d3fa66323104dc191322f3df7191322998cd19118b0a4750c518af3df78c518ac04670c518a6453c0c51863b2140c3186369ea8c3186681330c3186328ca0c332c314618c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffafafffffafa, 0xffffffff00000000],hints 0x2173cc85cf15f542e866fa9e7bcf4cd0b949266796999333c44ccfa93fa667dd106173ee322645f53ee7dd105c22664da9b461c281d830ce88c3186f2461bd51b430c61a6634030c6199419430dc742e85ee38628c571cfbdf7b8e4cce39333ef7dce393c27818665061996⟩,
  ⟨11,6,[0xfafa0000fafa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4999f744185cfb9fa3cf7dcf3dc22664da9b461c281d830c61bd57aa30c61a6634030c6199419430dc742e85ee39c73cf7dee393338e4ccfbdf738e4f09e06199418665a1745b85d16df53cf4cd0013340032264620bee186f5461bd518a315c73ef⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfefefefe, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf4fe998c8bcf7dc644c8a664da645e7c3379f0b9332924cd0b8c8c373230dc61be11b430c61a6634030c6199419430dea8c318af3df78c518ac05330c518a6453c0c54e431462c2e18631462996⟩,
  ⟨11,6,[0xfafafafa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4cd0213340079ef3e004084fe999e7a6686efa9f53ee79ef3df73ea7dd0dde7bcf7dce11c24514cc99a28b844dafb93326d186f3c61bd57d4f55eabcf1b430df50c31873a061bb84cc999dc1c634030d330c318711c619947dc650ca44719430df70c371cfa9c73ef79ef3df7bea7dee39e7b8e7de9993338e37ee39c72664ccfbe743ef852fb9f738e86ee39c73ee4f10a61ba7871c30c61c29328652148c3186e38ca19685cfa9f545b79ef3e2dbea7d50b9e7bcf85c9993344f896a4a27a664cd0ba25c2e8ecfb8c8c2e86e646173ee7dd2561bc3785c30c61bcc7aaf54ea0c31870b9eabd585ce3862c3e8523161f38e71d0ba14c29⟩,
  ⟨11,6,[0xfafafafa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7a6639e99a743ea79efb9e7b844cc9b536c377dc30dea8da18630d331a0186f54618c37aa30cca0ca186e39e7bef71c999c72667df0a5c73ee71c9e061994186659f53cf7d4f3d332924cd0b9e2c2e7dd0b9f7441186f5461bd571d0bdc742e⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333c585d0b9e61d63aaf321742e78b1e9e2bca7d4fa8e9bcf79e749f53ea794f3de7bc44cc999e59d039cf2d332667891e5e23ee85cfba209cc8831061742e7dd1e9f74417d4fa9f73cf79efb9f53ee882f3de7bee708e123ca664cd1e5c226d7dc999369bd912645f73cd32230e3d0c38510ba144283943b061c2e18630de78c37aafa9eabd579e36861bea18630e3c8c3770999333b838e68061a66186f54e23d5186f24618c32d630deabc97aa30ce18c3328fb8ca19438432861bee186e3a1f38e8f50ba1747a87d0bdc742e71ce39f538e7def3de7bef7d4fbdc73cf71cfbd3326671c701c738e4cc999f7c797de6fa4c8c571cf34629be7dcfb9c71bd71c6dcdaa7871c30c6198a328650a50c3186e38ca196⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcececececececece, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd21870a18e8c3186f85850c33230dddf191322f49f51913b630cc88c33410ba2c1a0340f45e91a018665061b84322668c8bee18b0a58f8c518af49f78c518631462bd618a645c70c519c314629a0⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcececececececece, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a645e2c2e7990b9e7bea79efa9333844cce10c8c37322fb861c281d830c61be11b430c61a663b030c619db32230cca0c318b0a4770c518af3df78c518ac05330c518a645c70c54e431462b8e18631462a75⟩
]
def nodesBlock28 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x1e942e81ef493342e80a999c22664cce10c8c377e4644c8bd27dc645c2191322998d042e8b0680d03d17a4680618c3322668c8bee71d0ba17b8e18a315f7b8e4cce39333ef3ba645c71913d87b0a59a0⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffffcccccccc],hints 0x1f53cf79efa93342e80a999c22664cce11f7191322fb8c8bcf7dc644c8a6633a644618c379efa9e7bea82c99a2c266322fb8c8bee71d0ba17b8e18a315f7b8e4cce39333ef3ba645c719171d0adf1b8e⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a],hints 0x1c22664cce11f53cf7d4f3dc2266708998ca0c318665061a6634030c6199432830c628c57dee393338e4ccfbd43b8e71ca1c61994186659f53cf7d4f3dc2266708998c899132830cca0c371ca1dc7287⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f80a99a17266709021c226679e999334084cce11e7b843230b8c8c373bd0de1bc2e7e464667191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb8433a6453319118733861c2885d0a2141dc7c630e170c3328f3cca0c37d430c61bcf186651f519418730861bb84cc999dc1da34030d330c3186644619947dc650ca19132830df70c371d0f9c744e85d0ba2743e85ee3a1738e71cfa862bef79e315f7bea7dee39e7b8e7de9993338e78ee39c72664ccfbde3bef50efb8eeb8e322645c73ee71ca1cc899171c30c6198b328650a60c3186e38ca196⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffff0a0a0a0a],hints 0x79f0b9ed3cf70899933384708999333843230ddf7191322f3df5191322998ce99132830c6199432830c61994186998d00c3186650ca0c371ca1e17b8e71cf3df7b8e4cce39333ef3ba645c719118665061996⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x3cf85cf69e7a6685d015333844cc999c219186e6ecc899179efa8c89914cc674c88c3850f8c6199418630cca0c34cc680618c332865061b8e85d0bdc738e79efbdc726671c999f79dd71c6446199418665a6742e3c30b9e53cf4cce11333847dc6446199418665143b8e⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff0a0affff0a0a, 0xffffffff00000000],hints 0x22dc2e8b70ba2dc2e8b70b9e7bcf4cd0b949266708999333844cd0013fa663230dcdd991322fb9f7191322fb9f7191322998ce9911870a0760c332830c61994186f546d0c3186998d00c3186650ca0c371d0ba17b8e18a315f7b8e71cfbdf7b8e4cce39333ef3ba645c719118665061996⟩,
  ⟨11,6,[0xa0a00000a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a6633a64461c281d830c61bd57aa30c61a6634030c6199432830dc742e85ee39c73cf7dee393338e4ccfbcee99171c64461994186659e2c2e7990ba673cf4cce113338488264461994186650628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x13342e80a999e942e81ef49f52667a4998c8c3777c645c21913229b4c8bd27d4644d042e8b0680618c3340f45e91a0322668c8bd818b0a60b8c54cc31462bef18af49f78c518a6453c0c519c31462a72⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00],hints 0x79e9b5e926d3229b4ce991322f3e199911869b5ec0c3186f55ea8c3186650c88c318a9c9390c518af3df78c518a6461c0c518631462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x13342e80a999f53cf79efa9e7a667a499a171913227a0c8a664da644c8bcf7d4644618c382c99a2c26679efa9e7bea3226e0c8be34e431462a7218a9c9390c518af3df78c518a6453c0c54e431462a72⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00],hints 0x1e7a667a4999c2266708999f53cf7d4f3c61a6634030c61bd57aa30c6199432830c62a724e431462bcf7de31462b8e71c314618c518a659c2266708999f53cf7d4f3cc899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd13d3344b85d0ba25c4f80a99a1726679f16de7c5485d0ba2a45b7b4f3e173cf79ef29e7c084cc99a043ca7a4f3d332663230b8c8c373d70de1bc2e3766466d991322e10c8bb74cc999dbb844da64533191322fa8c8c5f79ef3e2fbea7d4645e799118736c61c2885d0a2141ea7c630e170c318735c61bb84cc999dc1e734030d330c3186f3c61bd57d4f55eabcf7aa30df50c31866446199486e650ca19119430e1b8c318b0f862c2985d0a614c3e7c8316170c518a99862a7278e9c9392664e4315e38c518afa862bef79ef3df7bea7de315e78c518b10462b8e322645c74414f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00, 0xffffffff0a0a0a0a],hints 0x7089993338479f0b9ed3cf79e999e92663230dcdd991322998ce991322f3df519132830c61994186998d00c3186f55ea8c3186650ca0c318a315f238e4cce39333ef71cf3df7b8e3ba645c719118665061996⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f50000f5f50000, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x26685d015333cf85cf69e7bcf4ccf493319186e6ecc89914cc674c899179efa8c88c3850f8c618c34cc680618c37aaf54618c332865061b8e85d0bdc726671c999f7b8e79efbdc71dd71c6446199418665a6dc2e3dd0b9333844cce12673cf88264461994186650628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff0a0a0a0a],hints 0x1e942e81ef49c22664cce11333ea4fe998c8c377dc644c8bd27d4645c2191322998d042e8b0680d03d17a4680618c3322668c8bd818a3158fb8e71cf49f7b8e4cce39333ef3ba645c71913d87b18f9a0⟩
]
def nodesBlock29 : Array Node := #[
  ⟨11,5,[0x3333333302020202, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf4fe998c8bcf7d4644c8a6633a644ca3d57aa650ca266340650c899419432862bcf7de31462b014cc3146299171c314608c518a65a173cf866f3d333844cce121b9917dc644618c34e4316178c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff0a0a0a0a],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf70913dc226685c9993344f4cce12173844cd0213340079ef3e004084fe999e7a663230b8c8c3792b0de1bc2e7dc6463b191322fa8c8c5f79ef3e2fbea7d4645e7991322e10c8bb74cc999dbb8433a645331913287c4ca0c385c30c61bcc18665217194186f3c61bd57d4f55eabcf1b430df50c318733461bb84cc999dc1f034030d330c31866446199486e650ca19132830e1b8c371d0f8628ee85c3147743e1dce3a1738e71cfa9c73ef79ef3df7bea7dee39e7b8e7de9993338e78ee39c72664ccfbde3bef1dd104eeb8e322645c744171c3b8c899171c30c618ee328650770c3186e38ca196⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff0a0a0a0a],hints 0x3cf85cf69e7b844cc999c226679e9fd3319186e6ecc899179efa8c89914cc674c899418630cca0c37aa368618c34cc680618c332865061b8e85d0bdc738e79efbdc726671c999f79dd71c64461994186659e2c2e3dcf3cf0bcf4cce1133384882644619941866507738e⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99861c281d830c61bd51b430c61a6634030ceec2e40a774eebcf7da774eeb884cc77461994186650c8c37376644c8bcf878644c8a6633a644ca0c332830dc71917dd0ba20bee882f3df73cf4da9b5333841863286199418a314da191⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0x5050505050505050, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998eec4040a774eebcf7da774eea663d277461c281d830c61bd51b430c61a6634030c6199432830dc742f85ce39c73cf7dee39f7a6671c998c899132c30cca0c318b0a4770c518af3d438c518a9c9390c57dc314618c518a650db0c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319186eef8c89917a4fa8c8b84322645331a085d160d01a07a2f48d00c3186644cd1917b0e3a1742f71ce39e93ef71c999c72667de775c71913d87b0a69a08ff0b8f842e3cef48ed3d24cce11333847dc645e49a03b0680628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f5f5f5c4c4c4c4, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa6679efa9e7bea85c99a18a66322f3df7191322999369917dc644c8bee186f846d0c318699a2c0c3186651ed8c3186fb8650c34e4f3df7a724cc9c9393ef4e50b8628c53ba6453c19118630461a72⟩,
  ⟨11,5,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa66322f3e19991322998ce991186f546d0c3186999ec0c3186650c88c371cf3df7b8e4cce39333ef3ba64617991186f5461b8e3d0f3df73cf4da9b533384882644618ca186f54628c5⟩,
  ⟨11,6,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd3342e322644fc99179efa8c89914cc674c88c3186f3df53cf7d4c75334584cc644dc1911d8e3a1742f71ce39e7bef71c999c72667de775c719171cf6c7638e3f10b9e642e3d4f3cee3cf4cce11333847dc644763db1d8f6c628c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x999e7a7f4ccfa9e7bea79ee11333844cc30dea8da18630d331a018630cca194186e39e7bef71c999c72667df101c7437186650619963d6f3cef3cf4cce11333848830dc61994186650628c57d4f3df53cf708999c2266322644ca0c332830dc742f71d0ba3d42e⟩,
  ⟨11,7,[0xa0a0a0a0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461b9fb86f0de171bb323224c89917d46462fbcf79f17df53ea322f3cc8991708645dba664cceddc219d322998c88c391230e1442e8510a0fd0ec1870b8618c379e30deabea7aaf55e78da186fa8618c391030ddc2664ccee0fb9a0186998618c332230cca437328650c89941870dc61b8e87ce3a44c2e85d2261f42f71d0b9c738e7d4e39f7bcf79efbdf53ef71cf3dc73ef4cc999c73c771ce39332667def1df79f63ea775c71bd71c6b0c899171c30c6198c328650a70c3186e38ca19678b225e2bcc85d0b9e61f43e6f161742e7947bcf69e579ef3cf21e33bef29e7bcf788999333cb708e11e5a664ccf11c23848f46f5f73cd322645e48c3186604ca1943b230c61bc9328652359ac18af35c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xdcdcdcdcdcdcdcdc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4651e79944cc650d01944ccf3d3fa66328644ca3d7322f3df71913229993699118630cca43e79efa9e7bea63a99a2c266322fb8c8bee3c03146299418af3df50c518a9c9390c518a645f70c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xdcdcdcdcdcdcdcdc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c41376644c8bcf7dc644c8a664da6461743e85d0f9e7bea79efa9e2266796998c8bee322fb8ca42e3fa650ca3ea79e650ca266340650c8994328f5c618c318b0a4770c518af3df50c518a9c9390c518a645f70c54e431462a723c031462994⟩,
  ⟨11,5,[0x3310331033103310, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e943181ef48c8c3077c644c8bd27dc64461c2863a30c61bd561430c6198d19430c62c2963e31462bd2730314629914d6314618c518a6593343e524999333d24fe999331914da644ca0c34e4315390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff50ff50ff50ff50, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53cf79efa93343e524999333cf4fe999f719d33afb8cebcf7dc674c89914da9b4618c379efa9e7bea63a99a2c26633afb8cebee4e431462a7218af3dcc0c518a9c9390c518a775358c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff50ff50ff50ff50, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f171e7c548630c62a45c7b4f3e18bcf4cd0c53344b87d0fa25c3152499a1f2664cd0213340079ef3e004084fe999e7a6633b0c4cec417910c220c31862675e419d33afa8cebee79ef3df73ea7dc675e799d7dce10c899d4cc644ceb844dafb93326d18731c61c288630a2142001d830e188c3186f3c61bd57d4f55eabcf1b430df50c31867fc619944cc650ca3cb32830d330c3186674619947dc650ca19d19430df70c318b0f862c298630a614c3e1dc316188c518afa862c0279ef3e013ea730315e78c518a99862a728e69c9392664e4316488c518afb862b8e33a775c73ee4d6314ce8c54e430c618c5328314628c318a9c8ca194⟩
]
def nodesBlock30 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff50ff50ff50ff50, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x79f0f9ed3cf4cd0f9492664ccf3d3fa667dd0d61b3ee33a675f73cf70899936a6d1870a0760c3186650ca0c3186650ca0c3186650650c318b0a4770c518af3dc70c518a9c9390c518a775f70c518631462994⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff50ff50ff50ff50, 0xffffffff00000000],hints 0x4cd0f94926633b0c21b19d32264536a6d1870a0760c3186650ca0c3186650650c379f0d9ed3cf79e9993fa6679e675f719d7aa30c6d0c318b0a4770c518a9c9390c518a775358c51863146299418af3df50c5⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff50ff50ff50ff50, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf862f69e7a6687ca493326679e9fd333ee8830c5f73ea79efb9e7b844cc9b5368c38503b0618c37aa368618c3328650618c3328328618c58523b8628c579efa8628c54e49c8629dd7dc314618c518a65218c3e8630f9023cf404f3e6ca6633a674ca0c332830dc70c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x1e943e81ef49f743586cfb8c89917dcf4861c281d830c6199432830c6199419430d394365209c9393d271c9c9393887dc9c8619941866513329287c9993327f7d499936a6d70899861994186650628c5⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffffcccccccc],hints 0x328328ca0ca4cc328d00ca4cc644ce99118630c653ee322fb8c8a0370899936a6d1943146299418a645c70c518a9c9390c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffff00000000],hints 0xc8c3e7f6645334335249993319133a645f7432866fb8c8bee323105c22664da9b4654204103286519432832865266340328618c318b0a5028c518a645c70c518a9c9390c54e431462a7219431462994⟩,
  ⟨11,5,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffff00000000],hints 0xc8c3e7f6645334335249993319133a64461c2840630c6198d32230c61a667f230c62c2940a3146299171c31462a724e4314618c518a9c9f7432866fb9f51917dc645c22664da9b4650c3710315f78c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x1e943e81ef4933433524999333ea4fe999f7432866fb8c89917dcf49c22664da9b4d04338b0681e91a0340fa8618c37f2680d03d318b0a58f8c518af49c70c54cc31462bef18a775f78c519c31462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffffcccccccc],hints 0x1f53cf79efa933433524999333cf4fe999f7432866fb8c89917dcf3dc22664da9b4618c379efa9e7bea63a99a2c266406fb9043ee4e431462a7218af3dc70c518a9c9390c518a775f78c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x79f0cde7c5487d0fa2a4337b4f3e1f3cf4cd1413344b8670ce25c5052499a19a664cd0213340079ef3e004084fe999e7a667dd0cdf74417910ca20c33866fb9e43ee882fa8c8bee79e645f73ea7dd105e7bcf7dce11c24534cc99a29b844dafb93326d18734861c288670a21420c1d830e198c3186f3c619947d4650ca3cf32830df50c318731861bb84cc999dc20b34030d330c3186828619947dc650ca20919430df70c318b0f862c298670a614c3e1dc316198c518afa862bef79ef3df7bea71c315e78c518a99862a7240e9c9392664e4316630c518afb862bef878775f7bee7de3161e0c54e430c618c5328314628c318a9c8ca194⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x3cf87cf69e7a66866a493326679e9fd333ee8830cdf73ea79efb9e7b844cc9b5368c38503b0618c3328650618c34cc680618c3328328618c58523b8628c579efa8628c54e49c8629dd7dc314618c518a65219c3e8670f9e53cf98c99901266878fb8ca0c332830df78c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff5050ffff5050, 0xffffffff00000000],hints 0x21743e85d0fa2dc2e8670cde7bcf4cd0b9492664cd002002664cd002002667dd106173ee322645f7441882fb9f744170899936a6d1870a0760c3186650ca0c3186f55ea8c3186998d00c3186650650c318b0a4770c518afbdc70c518afbdf78c518a9c9390c518a775f78c518631462994⟩,
  ⟨11,6,[0x505000005050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f744185cfb9f53cf7dcf3dc22664da9b461c281d830c61bd51b430c61a6634030c6199419430c62c291dc31462bcf7de31462a724e4314629dd7de314618c518a6521743e85d0fa693cf788999e5a66322644ca0c332830dc70c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3783c64461c281d830c6199419430de943681ef49e91917dc645ea8c31b430d394365209c9391914d664461994186651393d24fa9c93329287c99936991708644619941866513327f7d4998628c5⟩,
  ⟨11,4,[0xaa88aa88aa88aa88, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230e20f19132d0da09196322658cb3d67a50da07bd27a4645f79917ac659eb19618b0a5480c518a645368c51863146299618af493e8c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x133433524998c8c3783c645c21913229b4d04338b0680618c3322668c8bee7a50ce07bd27d49993fa667a4645f71917a2681e91a018b0a58f8c54cc31462a1218a6453c0c519c31462a7218af49f50c5⟩
]
def nodesBlock31 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x133433524999f7191322fb8c8a664da644618c363a99a2c266322fb8c8bee7d4f3de7bea79e9993fa6679e645f71917d4f3de7bea4e431462a7218a9c9390c518a6453c0c54e431462a7218af3df50c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd1413344b8670ce25c5052499a19a663230ccc8c377910de1bc337f6645e4191322e10c8bb74cc999dbb844da6453319118737061c288670a2142141d830e198c318736061bb84cc999dc21334030d330c3186644619947dc650ca19119430df70c379ef29e7c548670ce2a3ca7b4f3e19bcf79f001e7c084cc99a044004fef3d3326679efb9e7bea322645f53ee7dcf3cc89917d4f55eabcf18630de7bd51b4fa8618c318b0f862c298670a614c3e1dc316198c518a99862a724229c9392664e43166c0c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19618afa862c0279ef3e013ea7d4315e78c5⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xafaf0000afaf0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x266866a49333ee8830cdf73844cc9b5368c38503b0618c34cc680618c332832861bcf866f69e7bcf4cc9fd333cf7d4fb9e7bd5186368618c58523b8628c54e49c8629dd7dc314618c518a65062bcf7d431619c3e8670fa6c266408998c899132830cca0c39a4f3dc70c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0xf4a18c0f7a4fba20c317dcfa9e93ee7a430e140ec18630dea8da18630cca0ca1869ca18a904e49c9e927d4e4e21f7272186650619948630fa18c3e422f4903bd2322644ca0c332830dc72724cca4a1f2664cc9fdf52664da9b5c22661866506199418a3163ca66⟩,
  ⟨11,5,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7bc329e78ca4cc328d00ca4ccf3d3fa6618630c653ee79efb9e7a0370899936a6d1943146299418af3df50c518a9c9390c54e431462a72328328ca0ca322f3d04191322998ce991370645c70c5⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f744185cfb9e7bee79f105c22664da9b465420430328653de79e32865266340328618c318b0a5028c518af3df50c518a9c9390c54e431462a72194314629943230f8dd991322f3d04991322998ce99186e644ca0ca328329c70c5⟩,
  ⟨11,6,[0x3030303030303030, 0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa661870a1018c3186f54f90c3186999ec0c318b0a5028c518af3df50c518a9c9390c518631462a723230f8dd991322f3d05191322998ce99131a30cc88c371c315f744185cfb9f53cf7dcf3dc22664da9b4650c3710315f70c57dc645e4991⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xaf8caf8caf8caf8c, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd27dd0de1bbee7d4f49f73d23290c62c194328f45e919431a650ca3ee4cd0c5492664ccfa93fa664cce10c899118630dec19418b0a58f8c518af49f78c518a775f78c519c314629964cc31462bef⟩,
  ⟨11,5,[0x5050505050505050, 0xaa88aa88aa88aa88, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd27dd10618bee7d6f49f73d23290c609194328f59eb1947ac650ca3d618b0a5480c518af493e8c518a775368c5186314629947df0be18bef424f49f7bd2322644cb196328f59c70c5⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd333ee8830b9f73ea7a4fb9e93844cc9b5369a085d160d01a07a2f48d00c3186f60d01a07dc31614b1f18a315e93ea18a998628c5438775f70c519c31462a7285d0fa1743e426f4905bd2436999e5a66322644d03d8340f61c70c5⟩,
  ⟨11,6,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd333ee8830b9f73ea79efb9e7b844cc9b5368c3186f3df53cf7d4c75334584cc80df72187dc9c8628c54e4315e7bea18a3153927218a775f70c54e431462a7285d0fa1743e428f3d063cf90499900266322645e48ec3fa3b1c70c5⟩,
  ⟨11,7,[0x5050505050505050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333ee85cfba20bc88831061742e7dcf21f74417d4fa9f73cf79efb9f53ee882f3de7bee708e124c2664cd261c226d7dc999368c393230e1442e8510a10f0ec1870b8618c379e30deabea7aaf55e78da186fa8618c393030ddc2664ccee10e9a0186998618c343430cca3ee3286510c8ca186fb8618c587c31614c2e8530a61f0ee18b0b8628c57d4316013cf79f009f53ea18af3c628c54cc315392174e49c93327218b260629f63ea774df3ee7dc314d88c54e430c618c5328314628c318a9c8ca19478b0ba173cc87d0f9e642e85cf161f43e7948590aa1079ef3d07a0e41af29e7bcf789261e23cb4cc999e5a06402f11332668d66c4c8bcd7dc645e49943285b8618c33fc650ca3c918630e3d1be71cf34628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4f49e93ea7dc644c8bee322f49f71914cca4a1f2664cc9fde92663229b4c8a6618630de93ea7a4fa8c8bee322fba092664e431462a7218af493e8c518a645358c54e431462a724e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccee0000ccee0000, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230dddf1914cd0161f2663229b4c8a667a50da07bd27a4645f71914fe99861c2863a30c619e219430cca0c3186f85850c318b0a6020c518a645358c54e431462a7218af49f50c518631462996⟩,
  ⟨11,5,[0xccee0000ccee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0x3230dddf1914ff0da1f27f3230dcc8b941870a18e8c3186788650c37aa30c62c29808314629914d6315390c518a9c8618c518a659e940f87cf48c8bee322f4933266186c2861be118a9c862a72⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x7d4f49f53d24cc9fde92664cce11c2266186f85850c3186788f10c332830c62bd24fa31462b8e71c315390c518a9c8618c518a659f53d27d4f48c8991708999c22663c430cf10c371c315c70c5⟩
]
def nodesBlock32 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e945c7a515618c318ab17207bd2862f48c8c313230dd11c3786f0c5df19196e644c8bea322fb9e93d27dcfa9f71917a46453343e4cd12e18a928970fa1f266862999333d24cd0011127f800f49e926644299933191322e121ba6d708644c8a6686e99861cb71870a218c288508818e8c386230c61bd2186f85f53e17c2f49850c37d430c61991186789f71e23c4644650c37dc30de5bcb32830d330c318b0f862c298630a614c3e520316188c518afa862c027a4f4a013ea4fa315e90c518afb862b8e322645c73ee4d6314c88c54e4999390c578e31462a6618a9c9e3a724e430c618c578e314628c318a9c9e3996⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccee0000ccee0000, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3777c645e943681ef49e91917dc64461c281d830c6199419430c61bd51b430d394368089c9391914d6645393d27d49c8619941866513340587c999369917086453327f7d499861994186650628c5⟩,
  ⟨11,5,[0xccee0000ccee, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3777c64461c2881a30c619e219430d394368089c9391914d664461b011869c93fc3687c9fd3f99172864461bd5186bd4628c57a503e1f3d2322fb8c8bd218665061bd56029c980a724cc999f527f⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcceecceecceeccee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de919186eef8c89917a4fb8c8c3e8630fa18bd244cf491299186e6461b8c38503b0618c37c2368618c33c4328619941869ca18a904e49c9e927d4e49c8c8a6b3229c980b014e430d808c34e50fa18c3e862fa9e93ea7a4fb8c8bee322999330c3796bd4628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcc44cc44],hints 0x1f53d27a4fa9f7191322fb8c8bd27dc644619941d830c61be11b430c619e219430d393016029c9393d24fa9c9391914d664461b011869c93329287c9993327f7d49993699170864461c12186999f7a72⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcc44cc44cc44cc44, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de919186eef8c89917a4fb8c88c38503b0618c37c2368618c33c432861c8d8628a218bd27d4f49f51917dc645f71941869ca18a904e49c9e927d4e49c8c8a6b32230d808c34e49c980b014e49994943e4cc9993fbea4cc9b4c8b84322f2c61a6696e999f7a72⟩,
  ⟨11,5,[0xf0faf0fa, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53d27dcf4861bd51b430c6199419430d393d24fa9c93938e71c9c861994186651c23d27d4e11f7384708dfc61994186651f7a727d4f49f53d2322645f7437186f5461bd571c9c9c72724cc999c2292⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf0faf0faf0faf0fa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de94314550c646bea7a4fa9e93ee8830c5f73ea7a4fb9e919132230e140ec18630dea8da186f54618c37aa30cca0ca1869ca18a904e49c9e927d4e49c9c738e4e49c9c738e4e430cca0c3328e1218c3e708e11e93ea708999333ee708dfc61994186651f7a72⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfffff050fffff050, 0xffffffff00000000],hints 0x1e943e81ef49f743586cfb8c89917dcf4861c281d830c6199432830c6199419430d394365209c93938e71c9c93938e71c9c8619941866513329287c9993327f70899936a6d72899861994186650628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xfaf00000faf0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3783c64461c281d830c6199419430d394365209c9391914d664461994186651e943681ef49e91917dc645ea8c31b430de92724fa9c93329287c9993699170864461994186650628c54cc9fdf5266⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf050f050f050f050, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de93ee8830c5f73ea7a4fb9e943187d0c61f22d7a48b1e919132230e140ec18630dea8da18630cca0ca18630cca1941869ca18a904e49c9e927d4e49c9c738e4e49c9c738e4e430cca0c33289994943e4cc9993fbea4cc9b5f726670899861994186650628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffff00aaffff00aa, 0xffffffff00000000],hints 0x43e8630fa18bea863171f53d27a46461bbbe322645f73ee322645f73ee32230e140ec186650618c332830dea8da18630cca0ca1869ca18a904e49ca014024e49ca013ea4e49c8c8a6b32230cca0c332900218c3e800999333ea800ff1f71917dc64461994186651f7a72⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff550000ff550000, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea863171f545c86317218bd27a46461bbbe322645f73ee3226462fc5f32230e140ec18630dea8da18630deabd518630cca0ca1869ca18a904e49ca013ea4e49ca014024e49c8c8a6b32230cca0c33289994943e4cc9fdf52668009993699170864461994186650628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x10fa18c3e862faa18c5c7d4f49e919186eef8c89917dcfb8c89917dcfb8c88c38503b06199418630cca0c37aa368618c332832861c028630fa012724e4faa0127d7dc645f7191186650619944cca4a1f2669389993327f7d49993699170864461994186651f7a66⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0xfaa18c5c7d46461bbbe322645f73ee32230e140ec18630dea8da18630cca0ca1869ca18a904e4ff5f52724e464535991186650619948b90c62e4317a4f4a2f9918be645ea8c37aa30e012724cca4a1f2664cc9fdf52664da645c21911866506199418a3163ea66⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xc0eac0eac0eac0ea, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd27dd0de1bbee7d4f49f73d21870a0760c3186f546d0c3186788650c34cca4a1f2664cc9fdf5266322645c226618665061a664e50c5482724e4f493ea724e4e3935a72186c046199618a31533272⟩
]
def nodesBlock33 : Array Node := #[
  ⟨11,5,[0xaa00aa00aa00aa, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e943181ef49f743786efb9f53d27dcf49394315209c9393d24fa9c8c89914d69c861c281d830c61bd51b430c619e219430cca0c31869c93329287c9993327f7d499936a6d708998628c5186f5461996⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffc0c0ffffc0c0, 0xffffffff00000000],hints 0x1e943181ef49f743786efb8c89917dcf4861c281d830c619941b430c61bb919430d394315209c9393d24fa9c93938e4d69c861b011869c93329287c9993327f7d499936a6d70899861bd5186998628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0x3f3f00003f3f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c3783c64461c281d830c6199419430d394315209c9391914d664461994186651e943181ef49e91917dc645ea8c31b430de92724fa9c93329287c9993699170864461994186650628c54cc9fdf5266⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffc0c0c0c0],hints 0x1e943181ef48c899177cfb9f53d27dcf48619941d830c61bd51b430c61bee19430d394315209c9393d24fa9c93938e4d69c861b011869c93329287c9993327f7d499936a6d70899861bd5186998628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de93ee86f0ddf73ea7a4fb9e90c38503b0618c37aa368618c37dc32a46c3146f0c51b3d246af48c899132830d394315209c9393d24fa9c93938e4d69c861b011869c9393c74689c93329287c9993327f7d499936a6d70899861bd5186999333cb466998628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4651e919418630cca48d7a5035e90ec328644650ca322f49f51917dc644f11943c4651393d24fa9c9393016029c93919171c644f11943c46513327f7d49993338470899933191708644628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xffffffff00000000],hints 0x1e943181ef48c8c3777c644c8bd27d464461c281d830c61bd57a430c6199419430d394318089c9393d27309c9391914d6644619941866513340587c999333d27d49993699170864461994186650628c5⟩,
  ⟨11,5,[0xfcfc0000fcfc, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000],hints 0xc8c477e4644ca43181a650c8994194329394318089c93919171c644f11943c46513340587c99933191708644f11943c4650628c57a503e18bd2322fb8c8bd218630cca3d56029c980a72708999c2266⟩,
  ⟨11,5,[0xfcfcfcfc, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0xc8bd27d4644ca3ea7a4650c8994194329393d24fa9c93919171c644f11943c46513327f7d499933191708644f11943c4650628c57a503de9431322fb8c8c3718630cca4286029c980a72708999c2266⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de94314790c646bd2476f491d19188eef8c89917a4fa8c8bee32265218a39328651f53d232830c61991328329394315209c9393d24fa9c9393016029c93919171c644f11943c46513329287c9993327f7d49993338470899933191708644f11943c4650628c5⟩,
  ⟨11,5,[0xcae0cae0cae0cae, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd27dd0de1bbee7d4f49f73d21870a18e8c3186f85850c3186650650c318b0a5480c518af493e8c518a775358c5186314629944cca4a1f2664cc9fde92664da9b4c89911866506199418a9c862a72⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff0c0c0c0c],hints 0x1f53d27a4fa9f7437322645f53d27dcf48618c31d8650ca3ea7a4650c6994328fb9393016029c9393d24fa9c93938e4d69c8f11943c46513329287c9993327f7d499936a6d708998f11943c4650628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f51947a4650ca18d328fb9f53d27dcf48f11943c4651393d24fa9c93938e4d69c8618c37a4fa9e93ea32264580a726029c8f11943c46513327f7d499936a6d708998628c54cd0498ea66⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de93ee86f0ddf73ea7a4fb9e9194862900ca1947d4f48ca18d328fb9394315209c9393d24fa9c93938e4d69c8f11943c465246c3147f0c5e93ea7a4fa8c899118630d80a726029c93329287c9993327f7d499936a6d708998f11943c4650628c54ccf2d1f266⟩,
  ⟨11,5,[0x30303030, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0xc8bd27d464461bd51b430c6198d32230d393d24fa9c93919171c64461b011869c93327f7d49993319170864461bd5186998628c57d4f49f53d27dc644ca0c371c9c9c7272708999c2266⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de919188eef8c89917a4fa8c88c38503b0618c37aa3686198d32230d394315209c9393d24fa9c93919171c64461b011869ca18a42863235f53d27d4f49f719132830dc727271c9c93329287c9993327f7d49993319170864461bd5186998628c54cce11c2266⟩
]
def nodesBlock34 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccee00aaccee00aa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d50c61b3ea3230dddf191322fb9f71914cca4a1f2664cc9fdf52664da645c21911870a0760c3186f846d0c3186650650c332830c619944e50c5482724e50093ea724e46453599118a3153327218665061994⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f543186cfa8c8c3777c644c8bee7dc645394315209c9393d24fa9c9391914d664461c281d830c61be11b430c6199419430cca0c31866513329287c9993327f7d499936991708644628c518665061994⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f543186cfa8c8c3777c644c8bd27dc64461c281d830c61bd31b430c6199419430d394315209c9394024fa9c9391914d6644619941866513329287c9993327f7d49993699170864461994186650628c5⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0x3030f0f03030f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e943183cf4861c281d830c61bd51b430d394315209c9393d24fa9c861994186650c8c3777c644c8bd27dc644ca0c319430cc8a724d66453329287c9993327f7d499861994186650628c54da645c2191⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccc0000],hints 0x1e93d281efa8c8c3777c644c8bee7dc64461bd51d830c61bea1b430c6199419430d394315209c9394024fa9c9391914d6644619941866513329287c9993327f7d49993699170864461994186650628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8630d9f519186eef8c89917dcfb8c88c38503b0618c37d43686199419430e46c314910c5e93d248e645231917aa30d394315209c9394024fa9c9391914d664461994186651393c748a9c93329287c9993327f7d49993699170864461994186651333cb488998628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x45c86317218bd286303de93ea7a46461bbbe3230dcc899186e645e93ee322f5618c127aa30c61bd27aa368c8bee322f55394315209c9393016029c9393d28049c9391914d6645393016029c93329287c99933400800999333d280099936991708645333d57c2998628c5⟩,
  ⟨11,5,[0xaaccee00aaccee, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d50c61b3ea3230dddf191322fb9f71911870a18e8c3186f55850c3186788650c318b0a5480c518af813e8c518a645358c5186314629964cca4a1f2664cc9fde92663229b4c8a6618665061a6618a9c862a72⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff0000cccc],hints 0x1f54317a4f49f7191322fb8c8bee7dc644618c31d8f55e8bd57aafa8c8bee322f55393016029c9394024fa9c9391914d6645393016029c93329287c9993327f7d499936991708645333d57c2998628c5⟩,
  ⟨11,6,[0xcccc0000cccc, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8630d9f519186eef8c89917dcfb8c8bd5863049eabd17aafa8c8bee322f55394315209c9394024fa9c9391914d6645393016029c93329287c9993327f7d499936991708645333d57c2998628c591b0c5264317a4f48c8bee322fb8618c36029c980a7279699925a66⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de919186eef8c89917a4fb8c88c38503b061bd17a430c6199419430d394315209c9393d28049c9391914d6644619941866522e4318b90c5f53d27dc645f71917aa30e012728049c93329287c999333d28009993699170864461994186650628c54cd00200266⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x7d4f49f73d2862f4a1b3d232264461bd51b430c61bee19430c6199491a30d393d24fa9c93938e4d69c93943187c9c861b011869c93327f7d499936a6d7089993343187c99861bd5186998628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d5171f53d2862f49e945c7a4faa18bea7dd0c5f7191484644c8c31322fb927bee322fa8c8bee7a4f49f73ea7dc645e919191b234618ec86230c763d27a5049f53ea824f49e90ec7d4fa876191322901f73ee472644c88ec7dcfb93943e4e4c0618b016030f980a728629c9393ea4e5009e93d2804fa93ea727a49c9393ee4e4e38c899171cfb935a72322645390ec4e4c06093016023b180a728249c93343e4cd12e18a928970fa1f266862999333ea4cd001e927f800fa9f52667a4999333ee4dae10c8991708fb9c2266322645330ec4cc612094124403b18ea6682499a37c8218a999390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf0fa00aaf0fa00aa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50c607bd24cca4a1f2664cc9fdf52663230dddf191322f49f71913229b5c21911870a0760c3186f546d0c332830c61994186650650c34e50c5482724e4f493ea7218a315332724e46453599118665061994⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de919186eef8c89917a514a2e4318b90c5f53d27dc64461c281d830c61bd51b430c6199419430c61bf87f030d394315209c9393d24fa9c9391914d6645394188309c8619941866513329287c9993327f80099936991708645333cb4a299861994186650628c5⟩,
  ⟨11,5,[0xfffff0f0, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53ee7dd0dc61bd57aa30c6199432830d394027309c93938e71c9c861994186651334007d49993338470899861994186650628c57a4f49f5431322645f743732830cca0c371c9c9c7272708999c2266⟩
]
def nodesBlock35 : Array Node := #[
  ⟨11,6,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x4314a70c646bea8630d9f53d27a4fba2fc317dc644c8bea7dd14861c281d830c6199432830c61bd57aa30c6199432830d394315209c93938e71c9c9394027309c93938e71c9c8619941866513329287c99933384708999334007d49993338470899861994186650628c5⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d286303de93ee8bf0c5f73e87dcf4861c281d830c61bd51b430c6199432830d394315209c9393d24fa9c93938e71c9c8619941866513329287c9993327f8009993338470899861994186650628c586317218c5c7d4f48c899132830cca0c371c9c9c7272708999c2266⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff0f0f0000],hints 0x1e93d281efa8c8c377dc644c8be87d464461bd57aa30c61bd57aa30c6199419430d394028049c9394027309c9391914d66446199418665133400800999334007d49993699170864461994186650628c5⟩,
  ⟨11,6,[0xaa00aa00aa00aa, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8630d9f519186eef8c8be87d464461c281d830c61bd57aa30c6199419430d394315209c9394027309c9391914d66446199418665246c314ad0c5e93d27dc645ea8c37aa30e012728049c93329287c999334007d49993699170864461994186650628c54cd00200266⟩,
  ⟨11,5,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x322f49f51917a50d9e9431322fb8c8c37328fa9e9194322650650ca18630d393d24fa9c93919171c645393016029c8f11943c46513327f7d49993319170864533384708998f11943c4650628c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x86efa9f545f7a4f4a2fbea7d50dde93d2186f4861bd57d4f55eabd21b430df50c318711c6199486e650ca44732830e1b8c34e4fa9394027a4f4a013ea4fa9c9e92724e51053938e86ee39c744171c9ca1ba724e430c61b01328651808c31869c8ca1944ccfa9334007a49fe003ea7d4999e92664cd1053338486ee11c244170899a1ba664cc30c61985328651118c3186998ca1948df24c62a664e431618bea7d5171e93d28b8fa9f54317a4f4a46c8d3230c61b991862650ca24218630d2c1943290c4618c3862e39c743e4e49ca1f38e71d0c539272862e11c243e4cc99a1f3847090c533266⟩,
  ⟨11,7,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x91af4a2e3d291b15618c3191b1562e40f91af4a18bd291a6461899191b0dd2cc3791b0de18bbe91a646469914ae645f51914aafb9e93d24a8fb9f53ee4a4645e919191a30e468c391b0a218c2891b0a1280ec91a30e188c349c30de90c349af55f53d5494f55e90da49230df50c348630cc88c3482651f719447a650c88ca47030df70c391a9ca1f27278f13218c3191b1321f29078e9ca18a724649c9f527278f009e93d2463009f527d78e9c9e927242e9c9f727278ee38c8991380e39f726b78e9c8c89913469c8618c378ec04ca1942a2c04618c378e9c8ca19491a99a1f2668e712e18a9291b12e1f43e79699a18a66460999f5266797001e927f45f001f53ea796999e926645c999f726d796e10c8991456e11f7384796998c8991452998618c3796618ca19444e890618c3796998ca19478f1bde20c58e6999390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xeeeecccceeeecccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd24cd0b9492664ccf85852663230dddf191322f49f7191708644c8a6d3410ba2c1a0340f45e91a018630cd0266322668c8bd818b0a58f8c518af49438c54cc31462bd618a6453c0c519c31462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeecccceeeecccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da645e2c2e7990b9e7bea79ef2a00266800998c8c373230ddf0c2e7ccf85e7be11b4369f0a664b6998c8bee322f84618c318b0a4770c518af3d438c518a9c9390c518a6453c0c54e431462a724e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafaf0f0fafaf0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a499a173cc85cf15f53cf7d4f3dc2266708999f746285cfb9f53cf7dcf3dc2266708998c89911870a0760c3186f55ea8c3186998d00c3186650ca0c3186650ca0c318b0a4770c518af3df78c518a9c9390c518ae39c70c518ae39c70c518631462996⟩,
  ⟨11,6,[0x5050f0f05050f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f746285cfb9f43cf7dcf3dc226670899861c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf50e31462a724e431462b8e71c314618c518a65a173cc85cf21e53cf7d4f3dc2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffffaaaa0000],hints 0x1e7c2e7d4f3d333ea4fe99a042664ccf48c8bee7dc644c8bcf7dc644c8a664da64461be11b430cca0c318665061a6634030c6199419430df7bef7d4a1c628c54cc9f5333c77dc645f719118665061994⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffaaaa0000],hints 0x1e93ea81ef4933400800999334007a4998c8bee7dc644c8bd27dc645c21913229b4d042e8b0680d03d17a4680618c3322668c8bee18afbd8f8c518af49438c54cc31462bc718a6453c0c519c31462a72⟩,
  ⟨11,5,[0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffaaaa0000],hints 0x1333ea4fe998c8bee7dc644c8a664da645eabe17c2f55eaa667a2998c8bee322f5462bef7d431462a724e4314629914f0315390c518a9c9e7bea8a8f3de9266810998c8bee322f3c618c318a9c862a72⟩,
  ⟨11,5,[0x3333333322220000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf7a4998c8bcf7dc644c8a664da64461bd57aa30c61a6634030c6199419430c62bcf50e31462a724e4314629914f0314618c518a659f53cf866f3e00266800999f71917dc645f08c37de316178c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffffaaaa0000],hints 0x1e7c547d4f3d333ea80099933384708999f53ee7dcf20c8991708999c2266186f85f08c3186650ca0c3186998d00c3186650ca0c318afbdf50c518ae39c70c518a9c9390c518ae39c70c518631462996⟩
]
def nodesBlock36 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffaaaa0000],hints 0x79f16de7c5485cfaa2a45b7b4f3e173cf4cd13d3340085d0020044f80099a172664cd0213340079ef3e004087a4999e7a663230b8c8bee798fb9f742e7dc645e4191322f28c8bee79ef3df72637dc645e7991322e10c8bb74cc999dbb844da6453319118698861be185cf85f0bcc7c230e170c3186f3c61bd54c2f55eabcf7aa30de50c318732c61bb84cc999dc26034030d330c3186644619947dc650ca19119430df70c318b0f862c2985cfbe14c3e1dc316170c518af2862c0779ef3e03a5f50e315e78c518a99862a7278e9c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0x5555aaaa5555aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0b9492663230dcdd991322999369911870a0760c3186998d00c3186650650c37bb0b9f23dd4cc9f5333e07ba645f71911866506199479f0b9ed3cf4cc9fd333d279e645f51911866506199418a315f7bcf⟩,
  ⟨11,6,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e52499a042664ccf48c8c37376644c8bcf7dc644c8a664da64461c281d830cca0c318665061a6634030c6199419430d43c2e87ca1c628c54cc9f5333c77dc645f7191186650619947d50b92fbea4cef3df52664fe999f71917dc645f08c31b430df7bef⟩,
  ⟨11,6,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca4933266800f493319186eef8c89917a4fb8c8b84322645369a085d160d01a07a2f48d00c3186644cd1917dc31614b1f18a315e92874cc31462bc718a6453c0c519c31462a728ff0b93042e7d4f4a00266800999f71917dc645e49a04b6681f78c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xaaaaccccaaaacccc, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0cd492663230dcdd991322999369911b5095ec8da614999e8a663227c8c88da79ef6a2a3cf7a49993fa66322fa8c8bcf18630c6d3d518b0a5f20c518a9c9390c518a6453c0c54e431462a724e431462a72⟩,
  ⟨11,6,[0xcccc0000cccc, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x133433524998c8c37376644c8a664da645eac337b2f55eaa667a2998c8bee322f5462c291dc31462a724e4314629914f0315390c518a9c9f54334c2fa9f52664fe999f71917dc645f0bd57c2f55f78c579ef6a2a3cf7a499a04266322fb8c8bcf18630c62a7218a9c9363cf⟩,
  ⟨11,5,[0x5555ffff4444cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa66322f3df71913229993699179ef85e7bea7c299a2c266322fb8c8be118af3df78c518a9c9390c518a6453c0c54e431462a7279efa9e7bea85c99949266322fb8c8bee18630c763e118a9c862a72⟩,
  ⟨11,6,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45b79ef3e19a6685ca493326679ef49333ee322645f719179efb8c89914cc9b4c88c3186f3decbcf1d8c75334584cc645f71917dc9c8628c54e4315e7a8718a9c9390c518a6453c0c54e431462a724df0b9e642e7d4f3e00266800999f71917dc645f30ec7cc3b1f78c5⟩,
  ⟨11,5,[0x5555f0f05555f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ce02a667dd0c9f93ee708999c22661870a1f18c3186998d00c3186650ca0c318b0a5f20c518a9c9390c518ae39c70c51863146299679f151ed3cf708999c2266322645f53cf32830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x1e7c547b4f3d3343352499933384708999f7432866fb8c8991708999c22661870a0760c3186650ca0c3186998d00c3186650ca0c318b0a4770c518ae39c70c518a9c9390c518ae39c70c5186314629967d50cd31bea4e6f3df5266800999f73ea7dd0f1f08c37c230df78c5⟩,
  ⟨11,5,[0xaaaa0000fafaf0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3de92667d4f3df73cf708999c2266186f55ea8c3186998d00c3186650ca0c318af3df78c518a9c9390c518ae39c70c5186314629967d4f3df53cf708999c2266322645f743732830cca0c371c315c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679ef493343779f0c9e7b844cce11330c37aaf54618c34cc680618c3328650618c579ea1c62a724e431462b8e71c314618c518a659f53cf80099a002668c50de314377c230df08c37de31619bcf8b6f3dc2266708998c899132830cca0c371c315c70c585cf313b42e⟩,
  ⟨11,7,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f002043d24ccf3d3319185c6461ba7786f0de171bb3231c8c8991794645f73cf79efb93a3ee322f3cc8991708645dba664cceddc226d322998c88c38e430e1442e8510a1388ec1870b8618c379e30deaa6e7aaf55e7bd5186f28618c38dc30ddc2664ccee1351a0186998618c332230cca3ee328650c88ca186fb8618c587c31614c2e8530a61f0ee18b0b8628c5794315e53cf79ef2934a8718a99862a7278e9c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19678af29e2bcc85d0b9e63ca4caf2a1742e794f29f53cd79ef3de2400800f2d33266797002003ca4cc9992f3ee7dcf28c89914bafb9f73ca322645e4be17c2f28618c34b8f85f0bca18630e483ca7def34628c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e52499a042664ccf48c8c37376644c8bcf7dc644c8a664da64461c281d830cca0c318665061a6634030c6199419430df7c2e87cfbdeebcf4cd009333ef7dc645f7991186650619947d50ba1f3ea79af3d3327f4ccfaa209917d46446199418665143bef⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccaa88ffccaa88, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d50c619bea4cd0c5492664ccf493fa663230dddf191322fb9f7191322999369913290c62c194328fa9dd19418630dec194322650ca3ee7df0c617bef7d8fbdf7a8718a315333ef7dc645f79917de650cb196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x43e85d0fa173ea85d16df53d27a499a172924ccf2d332664f6999f527f4cc6461bbbe322645f73ee322645f73ee322e10c89914da68217458340681ec3d8340681f53d834030c61991334645f73ef85d0f9f78c518afa9f7a874cd009333ef7dc645f79917de680a91a0⟩
]
def nodesBlock37 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x7d50ba2dbea79f0b9ed3cf7d4f3de7bc94cd0b9492664ccfa93fa66810999333d23230dcdd9917d4644c8c37322f3df7191322999369911b5095ed8da18630de78da1b46ad852667b0998c89f2322369f7c2e87cfbdf53ef7dea1c628c54cd009333ef7dc645f79911b03606d3d6⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xccccaaaaccccaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0cd492663230dcdd991322999369911870a1f18c3186998d00c3186650650c379f0cded3cf4cc9fd333d279e645f5191186650619947df0ce1f3ef4cd009333ef7dc645f79911866506199418a315f53cf⟩,
  ⟨11,6,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e52499a042664ccf48c8c37376644c8bcf7dc644c8a664da64461c287c630cca0c318665061a6634030c6199419430df7c2e87cfbc628c54cd009333ef7dc645f7991186650619947d50ba2dbea500f3df52664fe999f71917dc6446d0c37defa9f7a87⟩,
  ⟨11,5,[0x3333222233332222, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x79c651e79944cc650d01944ccf3d3fa66328644ca3ee322f3df7191322999369911823146299418af3df78c518ac05330c518a645f78c587c650618c37d4f3df53cf4cd1613331d7dc645f71914e4315f78c5⟩,
  ⟨11,6,[0x3333222233332222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da644ca42e504650ca3ce79e650ca266340650c8994328fb862c291dc31462bcf7de31462b014cc314629917de314608c518a6521f42e87d0b9f53cf7d4f3d333cb4ccf11f71917dc644618c34e4315f78c5⟩,
  ⟨11,5,[0xff00aa00ff00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f5408810fa9f7191322fb8c8bee7dc644618c3810faa043ea322fb8c8bee4e4c0580a724e4fbdf7a724e4645359914e4c0580a724cca4a1f2664cc9fdf52664da645c21914cd1618ea6618a31533272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffffcccccccc],hints 0x43e85d0fa173ea85d16df53cf79e99a172924cca1133266904999f527f4ccfb8c89917dc645f73ee322645f73ee3226453326d32230c61a821d83b1e4be37d4f6df531d4cd161331917dc645f73ef85d0f9f78c518afa9f7a874cd009333ef7dc645f79917def94763ef⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e80a99a042664ccf48c8c37376644c8bcf882644c8a664da64461c287c630cca0c318665061a6634030c6199419430dcc42e87ce60628c54cc9f5333c77e0645cc19118665061994⟩,
  ⟨11,5,[0xf0faaaa0f0faaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ce02a663230ddfd991322999369911870a1f18c3186998d00c3186650650c37df0ce1f3ef4cc9f5333ef7ce645f79911866506199479f0cded3cf4cd021333d279e645f71911866506199418a315f53cf⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e80a99a042664ccf48c8c37376644c8bcf882644c8a664da645f542e8b6fa9443cf7d4999432667dc64461c287c630cca0c318665061a6634030c6199419430c61bea7f030df7c2e87cfbc628c54cc9f5333ef73a645f79917d4fbdf7a8718665061994⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0ba02a66810999333d27dd17df93ee7e8f3df73cf708999c22661870a1f18c332830c61994186998d00c3186650ca0c37df0ba1f3ef18a3153327d4ccfbdf73ef7dea1c61994186651f545b85cfaa673cf7d4f3dc2266708998c899132830cca0c3744fbdf53ef⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0a0a0f0f0a0a0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a6461f42e87d0b9f53cf7d4f3dc2266708999f71911870a0760c3186f546d0c3186998d00c3186650ca0c3186788f10c318b0a4770c518af3df78c518a9c9390c518a6453c0c518ae39f78c518631462994⟩,
  ⟨11,6,[0xf0f0a0a0f0f0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe998c8c37376644c8bf47d4644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830dc742e85ee39c73ef7dee393338e4ccfbcee99171c64461994186659e2c2e7990b9e7bcf99cfa9333844cce11f71911866506199418a3160138e⟩,
  ⟨11,5,[0xf0f0f0f0, 0xff00aa00ff00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f54087d502061bd51b430c6199432830d393ef7de9c93938e71c9c8619941866513327f7d49993338470899861994186650628c54cc9c9f54087d5020c899132830cca0c371c9c9c7272708999c2266⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa],hints 0x3cf79ea3533266926999f527f4cd0de20c4186efaa2fbea86ee11333844cc650618c332830dea8da18630d331a018630cca19418631462bea7dea1d334024ccfbe013ef7df008619941866521743e87d0b9f545b7d50b9c2266708998c899132830cca0c37df009f7c02⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccffcceeccffccee, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e943181ef48c8c3777c644c8bd27dc6453329287c9993327f7a4998c8a6d32299861c2863a30c61bd561430c619e219430cca0c318b0a5480c518af49f78c518a645358c54e431462a7218631462996⟩
]
def nodesBlock38 : Array Node := #[
  ⟨11,6,[0xff00aa00ff00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d516df54658630c632c5b81efaa18bea3230c4c8c3751b0de1bc3177c64672991322fa8c8bee810fb9f73ea7dc6460419118739461c288630a2142841d830e188c318702061bd57d4f55eac081b430df50c3186644619947dc650ca19119430df70c34e50f93944c8630c62643e5209ca18a724e4fa9393ef810fbdf7bea7de9ca042724e4fb93938e322645c73ee4d69c8c89914e430c61b01328651808c31869c8ca1944cd0f93344b862a4a25c3e87c99a18a664ccfa9334008109fe003ea7d499a042664ccfb936b84322645c23ee708998c89914cc30c61bcb328651478c3186998ca194922fbc62a664e4315333ef4cd1cd39272⟩,
  ⟨11,6,[0xff00aa00ff00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x43e8630fa18bea86316df54087d46461bbbe322645f73ee322645f73ee32230e140ec186650618c332830dea8da18630cca0ca186fbe18c3e7de9c9393ea7dea1df71917de644619941866513329287c99a552664cc9fdf52664da645c2191186650619947de99933402⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x3c587d0f9e642e85cf321f43e78b0ba173ea8b6faa40c2e85d2062dc5b7d50b9f527a920f3df53cd79e99a27a668970ba1744b89ea493342e4cca4de5a914ccf113326679699a3ebc478899a3ea66800fa9f54008fa9fd333ea4cc6461719186ea3a1bc3785c6ecc8c81322645461917dc841f73ee3a4fb8c8a8b322645f51917dca29f73ee7d4fb8c8a89322645c219176e999333b77089b4c8a6632230e408c38510ba1442850a3b061c2e18665141994186f24618c32ee30cca3c932830d408c37aafa9eabd54fc36861bea18630e3e8c3770999333b84f868061a6618630cc88c3328fb8ca19432232861bee186fbe1f3ef8c90ba1746487d0f9f7c2e7def29e50c57def3462bca7d4fa9f7a7a7def2934a877de9993340246300a012664ccfbe3ebef804fb9f73ef322645f7bee7df008c89917de30c6198e328650a98c3186fbcca194⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccceeeecccceeee, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd21870a18e8c3186f71e90c33230dddf191322f49f71913c430c650c33410ba1f1a0340f45e91a018665061c00322668c8bee18b0a58f8c518af49f78c51863146299618a645f78c519c314629a0⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcccceeeecccceeee, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da6461f42e87d0b9e7ce779efa9334004cd000c8bee322fb861c281d830c61bdc79e30c61a6652a30c619e219430cca0c318b0a4770c518af3df78c518ac05330c518a645f78c54e431462bef18631462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf0f0fafaf0f0fafa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a499a173cc85cf15f53cf7d4f3d334004cd0021744185d2f1f53cf7d4f3dc22664da9b4c89911870a0760c3186f55ea8c3186998d00c37aa30c61bd5186650650c371d0ba17b8e71cf3df7b8e4cce39333ef18a315c7402804e393c27818665061996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f05050f0f05050, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1744185cf2220bcf886f3dc22664da9b61743e85d0f9f53cf9a4f3de2266796998c89911870a0760c3186f546d0c3186998d00c3186650650c3186650ca0c318b0a4770c518af3df78c518a9c9390c518a775f78c518afbdc70c518631462994⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e524998c8c37376644c8a664da64461c281d830c61a6634030c6199419430deec2e7c8f75333fd4ccf81ee9917dc64461994186651e7c2e7b4f3de7a667a4999e7991878645ea8c37aa30df7bcf7d50ba1f3ea4cc9fd333ea882645f51911866506199418a31533bcf⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca4933266800f493319186eef8c89917a4fb8c8b84322645369a085d160d01a07a2f48d00c3186644cd1917dcfbe1743e7def81f7bd24cd009333ef7dc645f79917de680aa1a087d0ba1f42e7d4f49334004cd00220991882645e49a052a680628c5⟩,
  ⟨11,5,[0xaaaa0000aaaa, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x133433524998c8c37376644c8a664da645e7c337c8f3d334024ccf49e79917de64461c281d830c61a6634030c6199419430cca0c3186651f543387cfa93327f4ccfaa209917d4644628c518665061994⟩,
  ⟨11,5,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x133433524998c8c377f6644c8a664da64461c281d830c61a6634030c6199419430df7c3387cfbd334024ccfbdee9917de64461994186651f543387cfa93327f4ccfaa209917d464461994186650628c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x133433524998c8c37376644c8a664da64461c281d830c61a6634030c6199419430de7c337b4f3de7a667a4999e799153a645ea8c37df0ce1f3ef4cd009333ef7dc645f7991186650619947baf3d4e3cf7d50ce1f3ea4cc9fd333ea882645f519118665061994500f3c628c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0cd492663230dcdd991322999369917ab0cdecbd57aa999e8a66322fb8c8bd57df0ce1f3ef4cd009333ef7dc645f79917c2f55eb3d679ef6a2a3cf7a499a04266322fb8c8bcf18630de7bef7baf3df543387cfa93327f4ccfaa209917d4645f53d57b8f54628c57d4f3e73bcf⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45b79ef3e19a6685ca493326679ef49333ee322645f719179efb8c89914cc9b4c88c3186f3decbcf1d8c75334584cc645f71917dcfbe1743e7def75f7bcf4cd009333ef7dc645f79917def94763ef87d0ba1f42e7d4f3d334004cd00220991882644763db1d8f6c628c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x79f151ed3cf4cd0cd492664cce11c22667dd0ca19bee322645c226670899861c281d830c6199432830c61a6634030c6199432830df7c3387cfbdeebcf7def3d334024ccfbdf73ef7df00861994186651f543387cfaa693cf7d4f3d334004ccfaa21bee7d4fb861994186650628c5⟩,
  ⟨11,6,[0xaaaa0000aaaa, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x133433524998c8c377f6644c8a664da64461c281d830c61a6634030c6199419430df7c3387cfbd334024ccfbdf39917de64461994186651e7c337b4f3de7a667a4999f71917aa30dea8c379ef76013cf7d50ce1f3ea4cd001333ea882645f51911866506199418a315443cf⟩
]
def nodesBlock39 : Array Node := #[
  ⟨11,6,[0xf0f0f0f0, 0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679ef493343779f0c9e7b844cce11330c37aaf54618c34cc680618c332865061bdd7def3d334024ccfbe013ef7df00861994186651f53cf4cd001334008830de20c371866506199418a31619bcf8b6f3dc2266708998c899132830cca0c37df009f7c0285d0fa1f42e⟩,
  ⟨11,7,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f002043d24ccf3d3319185c6461baa386f0de171bb323240c8991544645f73cf79efb950bee322f3cc8991708645dba664cceddc226d322998c88c392030e1442e8510a1500ec1870b8618c379e30deaa9f7aaf55e7bd5186a78618c391830ddc2664ccee14d9a0186998618c332230cca3ee328650c88ca186fb861bef87cfbe3242e85d1921f43e7df0b9f7bca532f75f7a7a7def29e7bcf7de9993340278f00a012664ccfbde3bef804fb9f73ef322645f7bee7df008c89917de30c61990328650aa8c3186fbcca19478b0fa1f3cc85d0b9e643e87cf161742e9029e9f53cd79ef3de22664ccf2e00400796999333c48010014c441882794c899152f106209b3322645e48c3186620ca19452c30c61bc9328651e53ca18af35f78c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xddddccccddddcccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da6462dc2e8b70b9e7bea79efa9e2266796998c8bee322fb9eac2e7b6f55e7bd57aa6adeaa667b0998c8bee322f54618c318b0a4770c518af3df50c518a9c9390c518a6453c0c54e431462a724e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf5f5f0f0f5f5f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe99a173cc85cf15e7bcf7d4f29c226670899a1745f85d2f5f545f7d50f1c2266708998c89911870a0760c3186f546d0c3186998d00c3186650ca0c3186650ca0c318b0a4770c518af75f78c518a9c9390c518ae39c70c518ae39c70c518631462996⟩,
  ⟨11,6,[0xa0a0f0f0a0a0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1745f85cf21f53cf7d4f3dc226670899861c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf7d431462a724e431462b8e71c314618c518a65a1745b85d16df53cf7d4f3dc2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0x3311330033113300, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef48c8c3777c644c8bd27dc64461c2863a30c61bce61430c6199419430c62c2963e31462bd24fa314629914f0314618c518a6593342e524999333d24fe999331914da644d00c34e4315390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff55ff00ff55ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53d27a4fa93342e524999333cf4fe999f7191322fb8c8bd27dc644c8a664da644618c37a4fa9e93ea63a99a09266322fb8c8bee4e431462a7218af493e8c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff55ff00ff55ff00, 0xffff0000ffff0000],hints 0x1333cf4fe999f53d27d4f49c226670899861bd51b430c61a6634030c6199432830c62bd24fa31462a724e431462b8e71c314618c518a659f53d27d4f49c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff55ff00ff55ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a5171e945585d0ba2ac5c822f4a173d24cd13d3344b85d0ba25c4f52499a172664ccf49334007d4f3e003d24fe999f52663230b8c8c375570de1bc2e37664664191322fa8c8bee7a4f49f73ea7dc645e9191322e10c8bb74cc999dbb844da6453319118732061c2885d0a2142aa1d830e170c3186f4861bd57d4f55eabd21b430df50c3186aa461bb84cc999dc3cb34030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862c027a4f4a013ea4fa315e90c518a99862a728e69c9392664e4316488c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0xaa88ffccaa88ffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d50ba1b3ea3230dddf191322fb9f71913410ba091a0340f55ea9a0322668c8bd518b0a58f8c518af81f78c518a6453c0c519c31462a724cd0b9492664ccfa93fa66322e10c8a6d18630cd026618a99862bef⟩,
  ⟨11,5,[0x5555000055550000, 0xaa88aa88aa88aa88, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d90c62e3ec3230e1df191322fb9f719132d0c60919632cf55ea996322658cb3d518b0a5480c518af813f8c518a645368c5186314629967df0c62e3ef7a4f4a301917de645eb1967aa65a010c5⟩,
  ⟨11,6,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea85d16df526685ca49332667d49fd3319186eef8c89917dcfb8c8b84322645369a085d160d01a07d4f60d00c3186644cd1917dc31614b1f18af81f50c54cc31462aae18a6453c0c519c31462a728b70ba2dc2e7a4f4956a6679699a2f9918be645ec1a07b0681f78c5⟩,
  ⟨11,6,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x1f542e8b6fa93342e524999333ea4fe998c8c37376645f51913230dcc8a664da6446d4257b6368618c3614999ec2663227c8c88da18b0a5f20c54e431462a7218a9c9390c518a6453c0c54e431462a7279f0b9ed3cf4d8f3de7a667a4999e79918be645ea8da7aa369f78c5⟩,
  ⟨11,6,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea85d16df526685ca49332667d49fd333ee322645f71917dcfb8c89914cc9b4c88c3186f8df53db7d4c75334584cc645f71917dc9c8628c54e4f75f50c518a9c9390c518a6453c0c54e431462a728b70ba2dc2e79ef3e4126655499a2f9918be645ed8ec7b63b1f78c5⟩,
  ⟨11,6,[0xf0f00000f0f0, 0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e80a999f745f7e4fb9c226670899861c287c630c61a6634030c6199432830c62c297c831462a724e431462b8e71c314618c518a659e7c2e7b4f3de7a667a4999e7bee8bef3dea8c37aa30df78c57d516e173ea708999c2266322644ca0c332830dc70c571c31539bcf⟩,
  ⟨11,6,[0xf0f0f0f0, 0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x2667d49fd333ea8befaa1bb844cce11330c37aa368618c34cc680618c332865061bdd7d431462a724e431462b8e71c314618c518a659e7bcf92699955a668bf0de2fc377aa30dea8c37de315f545b7d50b9c2266708998c899132830cca0c371c315c70c585d16e2dc2e⟩
]
def nodesBlock40 : Array Node := #[
  ⟨11,7,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8b6fa9e542e85d2822dc5b7d50b9f526689e99a25c2e85d12e27a924cd0b93326679499a003ea7d50024e27f4ccfa93319185c6461bab386f0de171bb323280c89917d4645f72b27dcfb9f53ee322f28c8991708645dba664cceddc226d322998c88c394030e1442e8510a1588ec1870b8618c379430deabea7aaf55580da186fa8618c393830ddc2664ccee1579a0186998618c332230cca3ee328650c88ca186fb8618c587c31614c2e8530a61f0ee18b0b862bca532f75e53ea7d4315e50c518a99862a724649c9392664e43164e0c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19678b16e2dbcc85d0b9e645b8b6f2a1742e794f29e7bcd7d4f3de23ca788f2d33266796f29563ca4cc9995445f8bef28c899154f17e2fbca322645e4bd57aaf28618c354cf55eabca18630e40bca7def34628c5⟩,
  ⟨11,5,[0xea00ea00ea00ea, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e943181ef49f743786efb9f53d27dcf49394315209c9393d24fa9c93938e4d69c861c281d830c61bd51b430c6199619430d808c31869c93329287c9993327f7d499936a6d708998628c5186f5461a66⟩,
  ⟨11,6,[0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a667dd0b9f74377910de1bc2e86efb9e43ee86efa9f53ee79ef3df73ea7dd0dde7bcf7dce11c24514cc99a28b844dafb93326d18b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7256a9c9392664e4316588c518afb862b8e86e645c73ee4f03161b8c5186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4f55eabcf1b430df50c3186f2461c0b4cc99a05bc97b030d330c3186f24619967dc658cb3c919430df70c37aa314628c34e430c618c518af5539272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f743786efb9f53cf7dcf3dc22664da9b61f42e87d0b9f53cf7d4f3d333cb4ccf10c89917dd0dc61c281d830c61bd51b430c61a667b030c619e219430cca0c3186f561f42e87d0b9f53cf7d4f3d332344cd2c5f74377dd0dc628c5186f5461996⟩,
  ⟨11,6,[0x2a2a2a2a2a2a2a2a, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c377910de1bc2e40a645e4191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4f55eabcf1b430df50c3186f2461bb84cc999dc3c93d830d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7278e9c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0x2a2a2a2a2a2a2a2a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da64461c281d830c61bd51b430c61a6634030c6199419430e1f42e87d0b9f53cf7d4f3d333c74ccf1cee9917dc644619941866521f42e87d0b9f53cf7d4f3d333cb4ccf1df71917dc64461994186650628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffc0ffc0ffc0ffc0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a6633b0b8cec377910de1bc2e86e675e419d33afa8cebee79ef3df73ea7dc675e799d7dce10c899d4cc644ceb844dafb93326d186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4f55eabcf1b430df50c3187210619a04cc650d04a234030d330c3186674619a07dc668d019d19430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a727969c9392664e4315e38c518afb862b8e33a7a5c73ee4f0314ce8c54e430c618c5340314628c318a9c8d0272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffc0c0ffffc0c0, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a667dd0b9f74377910de1bc2e86efb9e43ee86efa8c8bee79e645f73ea7dd0dde7bcf7dce11c24514cc99a28b844dafb93326d186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4651eabcf1b430df50c3186f2461c0b4cc99a05bc97b030d330c3186f24619ab7dc694d5bc919430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7246a9c9392664e43165f8c518afb862b8e86ee39c73ee4f03161b8c54e430c618c57aa314628c318a9c9eaa72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffc0c0ffffc0c0, 0xffffffff00000000],hints 0x22dc2e8b70ba2dc2e8b70b9e7bcf4cd0b9492664cd002002664cd002002667dd0de1bbee322645f743786efb9f743770899936a6d1870a0760c3186651ea8c3186f55ea8c3186999ec0c3186fb8650c318b0a4770c518afbdf78c518afbdf78c518a9c9390c518ae393c0c518631462a72⟩,
  ⟨11,6,[0x3f3f00003f3f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd13d3344b85d0ba25c4f52499a172663230b8c8c377910de1bc2e7f6645e4191322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c91d830e170c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518a99862a7246c9c9392664e43166b0c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19679f16de7c5485d0ba2a45b7b4f3e173cf79f001e7c084cc99a044004fef3d3326679efb9e7bea322645f53ee7dcf3cc89917d4f55eabcf18630de7bd51b4fa8618c379efbde7bea18a315f53ef7def3c628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffc0c0c0c0],hints 0x1e799435665133194340651333cf4fe99861c2832830c61bd51b430c61a6670830c65191328328653cf7a0328652665f4329f70c318a650cb0c518af3df78c518a9c9390c518631462a7218ae38640c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffc0c0c0c0],hints 0x79f16de7c5485d0ba2a45b7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a667dd0b8c89bb798644ddc2e376fb9e43ee376fa9f53ee79ef3df73ea7dc6ede7bcf7dce11c23c04cc999e03844dafb93326d18728861c2885c652144841d830e170c3186f3c61bd57d4f55eabcf1b430df50c3186f2461c0b4cc99a05bc97b030d330c31866ec61bc97dcfb95f1bb19430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7246e9c9392664e4316650c518afb862b8e376e39c73ee4f0314dd8c54e430c618c57aa314628c318a9c9eaa72⟩,
  ⟨11,5,[0x3c3c3c3c3c3c3c3c, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0b9492664ccf3d3fa661950e4dc0ca194f3cd28ca194998cd0ca18b0a4770c518af3df78c518a9c9390c518a634640c51870a0760c3186f546d0c3186999c20c3186650650c318a30c62994⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99861c281d830c61bd51b430c61a6670830c65439840328653cf7a0328652665f4329f70c33290b95f194328f3cd5994328998d019458030cc88ca18b0a4770c518af3df78c518a9c9390c518631462a7218ae38640c518a650cb0c5⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333ee85cfba1bbc886f0de174377dcf21f74377d4fa9f73cf79efb9f53ee86ef3de7bee708e1228a664cd145c226d7dc999368c379230e1442e8510a1e48ec1870b8618c379e30deabea7aaf55e78da186fa8618c379230e05a664cd02de4bd8186998618c379230de4bee7dcb05e48ca78af25e2bcc85d0b9e63c957ef261742e794f255ebc979ef3d5e3c9576f29e7bcf788f25e23cb4cc999e5bc9574f2533266936f24c8bcd7dc645e4bc9328f34618c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a724709c9392664e4316360c518afb862b8e86ee39c73ee4f03161b8c54e430c618c57aa314628c318a9c9eaa7218af2462bc9572ae1e4ab756c315e48c5⟩,
  ⟨11,6,[0xa8a8a8a8a8a8a8a8, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a644ca42e7b6650ca3d57aa650ca266340650c89941943293942e87c9c9393cf7d49c9332724e4f1d391914f0644f11943c46521f42e87d0b9f53cf7d4f3dc2266708999f7191792644618c33c4650628c5⟩
]
def nodesBlock41 : Array Node := #[
  ⟨11,6,[0x5454545454545454, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c41376644c8bcf7dc644c8a664da64461c281d830c61be11b430c61a6634030c6199419430d3942e87c9c9393cf7d49c9332724e5375391917dc644618c11866521743e85d0f9e7bea79efa9e2266796998c8bee322fb8ca0c332830c628c5⟩,
  ⟨11,6,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99861c281d830c61bd51b430c61a6670830cc8c47376644c8bcf7d4644c8a6633a644c68c318b0a4770c518af3df78c518a9c9390c518631462a7218a645c70c5328f2217194328f3df5194328999c219479a30c650ca32c314f10c5⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xffccffccffccffcc, 0xffffffffcccccccc],hints 0x18630cd02667a2681e91a07d4999e9266334644c8c0c708644c8a6d322f49f519119c31462a724cc31462bef18af49f78c518a6453c0c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f51a07a4680ca194340999333ea4fe998d03d83411fde94107a4b19c2266708998d0191323030c8bd27d4645c2191322999f71914e431462a7218af49f78c54cc31462bef4e431462a7218a645c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x13342e80a999e942e81ef49f52667a4998c8c3777c645c21913229b4c8bd27d4644d042e58c680618c3340f45e91a0322668c8c0c18b0a58f8c54cc31462bef18af49f78c518a6453c0c519c31462a72⟩,
  ⟨11,5,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x13342e80a998c8c477e4645c2191322998d042e820680ca194322680c8bd118b0a58f8c54cc31462bef18a645c70c54e431462a727a503e173d2708999c2266322fb8c8bd2340f48d03d118a9c862a72⟩,
  ⟨11,5,[0xfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x1333ea4fe998c8bd27d4645c2191322998d03ea7a4680ca194322680c8c0c18af49f78c54cc31462bef18a645c70c54e431462a727a503de942e708999c2266322fb8c8c37340f60d042e18a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3342e5950ba3fbd2592f49643844cce113319188eef8c89917a4fa8c8b84322645333ee322682172c7340681f53d2340650ca3d8340644d040c18b0a58f8c518af49f78c54cc31462bef4e431462a7218a645c70c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffffcccccccc],hints 0xca191194329e81947ae651e79914cc650d01944cc644ce9914ccfaa0026618630cca3ee322fb8c88ec7d4fb9f70ec708999c22663c43146299618a645c70c518afbdf78c518a9c9390c54e431462a72⟩,
  ⟨11,5,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7ae651e79944cc650d01944ccf3d3fa6618630cca3ee79efb9e78ec708999c22663c43146299618af3df78c518a9c9390c54e431462a72328644650ca7d4644c8a6633a644dc191322315c70c5⟩,
  ⟨11,4,[0xfafafafaeaeaeaea, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7a0329e78ca4cc32a060ca4ccf3d3fa6618630c653ee79efb9e7a0370899936a6d19031462a7218af3df78c518a9c9390c54e431462a72⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xfffff0f0ffffc0c0, 0xffffffffcccccccc],hints 0x328328c88ca4cc32a060ca4cc644ce99118630c653ee322fb8c88ec70899936a6d19031462a7218a645f78c518a9c9390c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0c0c0c0c0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7a0329e78ca4cc32a060ca4ccf3d3fa6618630c653ee79efb9e78ec70899936a6d328328c8bcf59e644c8a6633a644dc19119031462a7218af3df78c518a9c9390c54e431462a7218a645670c5⟩,
  ⟨11,5,[0xf0f0f0f0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f519479e65133194340651333cf4fe998ca18d328fb9e7bee79e3b1c22664da9b4f10c518a65862bcf7de31462a724e4315390c518a9c8650ca322fa9e7991322999db9911d8644c8bee18a9c862991⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x4cc650d019418630cca4ac708999c22667d4651e799479e999e92667b2f3cca191194328c8a6633a644dc191322f3df51913c43146299618a9c9390c54e431462a7218af3df78c518a645c70c5⟩,
  ⟨11,5,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x4cc650d0194328f54ca4ea708999c2266328644650ca322998ce9917dc644f10c518a65862a724e4315390c518a9c86299171c314ca3cf328fa9c2266708998763cf322fa8c8bcf18a9c862a72⟩
]
def nodesBlock42 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53f87d4f3cca19479efe1e7bea328651333b84cd12cca194896ee0d0266328651334084cd001e7bcf8010213fa6679e999e29941863b1e40c31d8650ca3c58f8f14763cf79ef6d69bd97b6f3de78ec5a43b07638470905133266828e11c20ec4cc99968994328645e4191322650652d0790328c8bea322b35e7bcf598fa9f519179e644c8b84322edd3326676ee10ce9914cc645e4bc97dc644761914e4788f10c5328314629e218a9c8ca19618afa862bef79ef3df7bea7de315e78c518a99862a724729c9392664e4316578c54e43b1390c57b6314628ec18a9c9eda7218a86062b8e322645c71c171c314c88c5⟩,
  ⟨11,4,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xfcfc0000fcfc0000, 0xff00ff00ff00ff00],hints 0x79e9b5e926d3229b4ce991322f3e199911869b6060c3186f55e78c3186650c88c318a9c9390c518af3df78c518a6461c0c518631462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccf3d3fa6679efb9e7ad570899936a6d322f3e19991322998ce99186e644653d079e32865266818328618c3194650c88ca18af3df78c518a9c9390c54e431462a7218a646178c519031462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x13342e80a999f53cf79efa9e7a667a499a19191322b54c8a664da644c8bcf7d4644618c363a9996326679efa9e7bea3226e0c88ec4e431462a7218a9c9390c518af3df78c518a6453c0c54e431462a72⟩,
  ⟨11,5,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x13342e80a999f7191322fb8c8a6633a644ca19481a99a08266322fb8c8bee4e431462a7218a9c9390c518a645c70c54e431462a727d4f3de7bea708999c2266322fb8c8bcf7d4f3de7bea18a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd3342e7990b9e2bcf5b0f3d6bb844cce113342e3226456b19179efa8c89914cc674c8bee322650ca3cf7d4f3df54af4ccb1d330ec1d8645e4c394e431462a7218af3df78c518a9c9390c54e431462a7218a645c70c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x32311cdd9917d50ba19bea79e6453342e5249993319133a645333ea800999f745f85cfb8c8bee322f29f53ee7dd0f1c2266708998ca42e598650c8994194328ca3d07ae650ca266340650618c318b0a4770c518a645c70c518afbdf78c518a9c9390c54e431462a723c431462996⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7f6f3d3342e524999333cf4fe999f745f85cfb9e7bee79ef29c2266708998ca42e59a650ca3d779e650ca266340650618c318b0a4770c518af3df78c518a9c9390c54e431462a723c43146299632311cdd9917d4644c8a6633a6461b991328644650ca322315c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xff00ff00ff00ff00],hints 0x1e7a667a4999c2266708999f53cf7d4f3c61a6634030c61bd579e30c6199432830c62a724e431462bcf7de31462b8e71c314618c518a659c2266708999f53cf7d4f3cc899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c2266708998ca266340651ea994328f5462a724e431462b8e71c314f10c518a659c2266708999e7bea7d4f3c618c3328f5462a7218a9c9c2266708998c8991328f54ca3d571c315c70c57d4f3df53cf⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x999e7a7f4ccf3d6ebcf5b8e11333844ccfa9e7bea79ee11333844cd0de1b9947d4f3cca1944cc680ca0c318711cca43918af3df78c518a9c9390c54e431462a7218ae39c70c53c4314629967d4f3df53cf708999c22669170b8c8991328f20ca42e71c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd13d3344b85d0ba25c4f80a99a1726679f16de7c5485d0ba2a45b7b4f3e173cf79ef29e7c084cc99a043ca7a4f3d332663230b8c8c375b90de1bc2e37664656191322e10c8bb74cc999dbb844da64533191322fa8c8bca79ef3de53ea7d4645e79911872b061c2885d0a2142d71d830e170c31872a461bb84cc999dc2c834030d330c3186f3c61bf87d4f55fc3cf79e30df50c31866446199486e650ca19119430e1b8c318b0f862c2985d0a614c3e1dc316170c518a99862a724749c9392664e4316548c518afa862bef79ef3df7bea7de315e78c518b10462b8e322645c74414f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0xfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xff00ff00ff00ff00],hints 0x79e999e9266322998ce991322f3df5191328998d0194328fa9e7994322650650ca18a9c9390c518af3df78c518a645c70c53c431462996708999c226679ef69e7c2e3226ecc8c3718630cca42818a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfc0000fcfc0000, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x26685d0153342e5c10ba563844cce11333cf85cf69e7bcf4ccf49334ea79e646239bb3226453319d3230dcc899179efa8c899485cb48ca1944cc680ca0c3186651f53cf328644ca0ca18b0a4770c518a9c9390c54e431462a7218af3df78c518a645c70c53c431462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffffcfcfffffcfc, 0xffffffff00000000],hints 0x2173cc85cf15e7c2e7b4f3e753cf4cd0b9492664cce11c22664ccf3de926632311cdd99186e644c8bcf7dc644c8a6633a644ca42e7b6650618c3328f546d194328998d0194322650650ca18b0a4770c54e431462a7218af3df78c518a9c9390c518a645c70c53c431462996⟩,
  ⟨11,6,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd13d3344b85d0ba25c4f80a99a172663230b8c8c475bb11e23c2e7e464675191322e10c8bb74cc999dbb8433a645331913293a8ca45685d0ba2b2d87b265217194329390ca3b84cc999dc2c9340651331947aa644c89947dc650ca191194f55f70ca18b0f862c2985d0a614c3e1dc316170c518a99862a724769c9392664e4316720c518afb862b8e322645c73ee71c314c88c54e4788f10c5328314629e218a9c8ca19679f0b9e7c548b6f6a2a42e85cf3e2dbcf79ee11c24084cc99a04384708f3d3326679e644c8bea7dcfb9f5191322f3df73cf7d465061bcf7aa30de7994328fa9eabd579e31462bea4e49c9f50c518af3d39272⟩
]
def nodesBlock43 : Array Node := #[
  ⟨11,5,[0xfcfcfcfc, 0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x322998ce991328998d0194322650650ca18a9c9390c518a645c70c53c431462996708999c2266322fa8c8bcf328f3cca3ea18a9c862a72708999c2266322fb8c8c47328f54ca42e18a9c862a7279f0b9e7bda⟩,
  ⟨11,6,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x26685d0153342e5c90ba753844cce113319188e6ecc89914cc674c8bee322652172d3328651331a0328f54ca19132832862c291dc31462a724e4315390c518a9c86299171c314f10c518a659e7bda85cf3dc2266708999e53cf322fa8c8bcf328f3cca3ea18a9c862a72⟩,
  ⟨11,6,[0xfcfc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x22dc2e8b70b93342e524999334004fe998c8c47376644c8bee7dc644c8a6633a644ca42e7b6650ca3d57aa650ca266340650c899419432862c291dc31462bef7de31462a724e43146299171c314f10c518a65a1745b85d16de7bcf708999c2266322fb8c8bee18630cca3d518a9c862a72⟩,
  ⟨11,6,[0xfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4cd0213340079ef3e004084fe999e7a66322fa8c8c5f79ef3e2fbea7d4645e7991322e10c8bb74cc999dbb8433a64533191328f3cca3f87d4fa9fc3cf79e651f51943293a4ca3b84cc999dc2ca34065133194850644c899486e650ca1911950a21b8ca18afa862bef79ef3df7bea7de315e78c518a99862a724789c9392664e4316748c518b10462b8e322645c744171c314c88c54e4788f10c5328314629e218a9c8ca19685cf3de7c5b8a8f6a2dbcf79f0ba2a42e85ce11c244f4cc99a27b847090b9332668ec644c8c2e86efba171913232561bc3785c65061bcc85030e3e1943290ba1442885c31462c3e4e49ca1f0c518b0b939272⟩,
  ⟨11,6,[0xfcfcfcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333cf5c8f3d703844cce113319179efa8c89914cc674c8c37322651f53cf328651331a03290a0ca19132832862bcf7de31462a724e4315390c518a9c86299171c314f10c518a659e7bda79f0b9c2266708999e2c2e3226ecc8c47328f20ca42e18a9c862a72⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333c585d0b9e62e85cef321742e78b1f1e2bca79ef3d732e55c6b89e7bcf794b856fbc4708e11e5a664ccf2dc23847889993319185c64623ade88f11e171bb3231f0c89917d46456dbcf79eb69f53ea322f3cc8991708645dba664cceddc219d322998c8bc9792fb8c8bcd3226523e1948f90ba1747c5b2b50ca42e328651e79947f0fa9f53f879ef3cca3ea3286523d994770999333b8596680ca266328b164d8c3328f3461ac5322644ca3c9328b05e48ca18b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7247a9c9392664e43163d8c54e4b11390c53023146296b18a9c961a7218a86462b8e322645c71c271c314c88c54e4788f10c5328314629e218a9c8ca196⟩,
  ⟨11,5,[0xaeae0000aeae, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0cd492667dd0de1bbee70899936a6d1870a1ec8c3186998d00c3186650650c318b0a4770c518ac05330c518a775f78c51863146299479ef6a1f3cf4cc9fd333cf79efb8c89911866506199418a9c862bcf⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xaeaeaeaeaeaeaeae, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f743786efb9f53cf7dcf3dc22664da9b461c281d830c61be11b430c61a6634030c6199419430e1f42e87d0b9e7aea79ef29333cb4ccf11f74373226446199418665062c291dc31462bcf7d431462b014cc314629dd7dc314618c518a651390c5⟩,
  ⟨11,6,[0xa2a2a2a2a2a2a2a2, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da644ca42e7b6650ca3d57aa650ca266340650c8994328f5462c291dc31462bcf7d431462b014cc314629917dc314608c518a6521f42e87d0b9f53cf7d4f3d333cb4ccf1df71917dc644f119418630d390c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff0cff0cff0cff0c, 0xffff0000ffff0000],hints 0x1333ea4fe999f53d27d4f49c2266708998ca3d17a4650618c3340651ec194328f6062bd27de315330c518afbc62b8e71c314f10c518a659f53d27d4f49c2266708999dbbb7328f60ca3d871c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff0cff0cff0cff0c, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a516de945585d0ba2ac5b81ef4a173d24cd13d3344b85d0ba25c4f52499a172664ccf49334007d4faa003d24fe999f526676f0b9dbc375db0de1bc2e77cede61bb776efa9dbbee7a4f49f73ea7dcedde93b77dce11c23b74cc999dbb84322fb933191328f24ca45885d0ba2c3c98b065217194328f48ca3f87d4f45fc3d27a4651f519432921061bb84cc30ddc4a2340651331947b0edcc69947dc650ca3b7328f61f73ee18b0f862c2985d0a614c3e63e316170c518afa862bef7a4f49f7bea7de315e90c57de999330c579631462a6618afbde3bef18afb862b8e76ee39c73ee4f0315db8c54e4788f10c5328314629e218a9c8ca196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff0c0cffff0c0c, 0xffffffff00000000],hints 0x22dc2e8b70b9e7c2e7b4f3df53cf4cd0b9492664cd002002664ccf3de92667dd0de1bbee86efb8c89917e8f3df73cf70899936a6d3290b9ed99418630dea994328f546d194328998d019431a650ca3d518b0a4770c54e431462a7218af3df78c518a9c9390c518ae393c0c53c431462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff0c0c0c0c],hints 0x7d516df53cf85cf3de7c5b79efaa173ea4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a667dd0b9f743792b0de1bc2e322fba3b19186efa9f53ee79ef3df73ea7dd0dde7bcf7dce11c24514cc99a28b844dafb93326d329288618ec85c30c764841d865217194328f3cca3f87d4fa9fc3cf79e651f5194328f24ca3b84cc999dc3c9340651331941d911cc69947dc650ca4473283b1f73ee4e50f9390c585c31462c3e18a9ca1727218afa862bef79ef3df7bea7de315e78c518a99862a7247e9c9392664e4316678c518afb862b8e86ee39c73ee4f03161b8c54e4788f10c5328314629e218a9c8ca196⟩,
  ⟨11,6,[0xc0c0c0c0c0c0c0c, 0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c6c46370634c6bcf34a634c6a6633463462c291dc31462bcf7de31462a724e43146298d31e314ca3c885c650ca3cf7d4650ca266708651f719432c314f10c51870a0760c3186f546d0c3186999ec0c332230c628c318a9c9600c3⟩,
  ⟨11,6,[0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4fe1f53cf328651e7bf879efa8ca1944ccee13344b32865225bb8340998ca1944cd0213340079ef3e004084fe999e7a667dc650ca1b8790634dc194328fb9e43ee370fa9f53ee79ef3df73ea7dc6e1e7bcf7dce11c23bf4cc999dfb844dafb93326d4e4788f10c5328314629e218a9c8ca19618afa862bef79ef3df7bea7de315e78c518a99862a724809c9392664e4316580c518afb862b8e370e39c73ee4f0314dc0c58daf24618ec32830c763cf79ef6df53ea7b6f3de78ec7d4fa8763c963b05133266828f262c0ec4cc99a3e3c93223b1f71917b6314628ec4e49c8760c518af6d39272⟩,
  ⟨11,6,[0xf0f0f0f0, 0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x999e7a7f4ccfa9e7bea79ee11333844cc651f53cf328651331a0329118ca43718af3df78c518a9c9390c518ae39c70c53c43146299679efa9e7bea92699976a6688f0dc618c318a9c862a727d4f3df53cf708999c22667dcfb8ca3c83290b9c70c571c3163e42e⟩
]
def nodesBlock44 : Array Node := #[
  ⟨11,7,[0xc0c0c0c0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333ee85cfba1baf386f0de174377dd22df74377d4fa9f73cf79efb9f53ee86ef3de7bee708e1228a664cd145c226d7dc99936994792651e4c2e85d22de4af23290b8ca19479e651fc3ea7d4fe1e7bcf328fa8ca194792651dc2664ccee1e49a0328998ca2f1792634ca3c9328f25f73ee18b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a724829c9392664e4316450c518afb862b8e86ee39c73ee4f03161b8c54e4788f10c5328314629e218a9c8ca19678af25e2bcc85d0b9e63c95e0f261742e794f3de7bc97d4fa977bcf79ef29f53ea788f25e23cb4cc999e5bc95dcf25332668f8f24c8bcd7dc645e4bc9186f34ca0c35d831462bc94e49c9758c518af2539272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xbabababababababa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c41376644c8bcf7dc644c8a664da64461c281d830c61bd51b430c61a667b030c6198d19430e173cc85cf15f53cf7d4f3d333cb4ccf11f71917dc64461bd5186651c742e85ee39c73cf7dee393338e4ccfbdf71914f0644619e0186e38628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff8a8affff8a8a, 0xffffffff00000000],hints 0x79f0b9ed3cf4cd0ba02a66708999333843230ddf9191322f3df7191322998ce9911870a1f18c332830c61994186998d00c3186650ca0c371d0ba17b8e18a315f7b8e4cce39333ef710645c719118665061996⟩,
  ⟨11,6,[0x8a8a8a8a8a8a8a8a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7d4644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830dc742e85ee39c73cf7dee393338e4ccfbdc419171c64461994186659e2c2e7990b9e53cf5eef3d333844cce11e49917dc64461994186650628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff3030ffff3030, 0xffffffff00000000],hints 0x2173cc85cf15f542e866fa9e7bcf4cd0b9492664cce11c22664ccfaa0026632311cdd991322fb9f7191322fb9f7191322998ce9911870a0760c3186f54ca0c3186f55ea8c3186999ec0c3186634c88c318b0a4770c518ae39c70c518afbdf78c518a9c9390c518a645c70c518631462a72⟩,
  ⟨11,6,[0x303000003030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c47376644c8bcf7dc644c8a6633a64461c281d830c61bd51b430c61a667b030c6198d32230c62c291dc31462bcf7de31462a724e43146299171c314618c518a9ca1745b85d16df53cf708999c226686e644ca0c371c315c70c5⟩,
  ⟨11,5,[0x30303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x1333ea4fe998c8bd27d4645c2191322999e93d17a4fa8618c3322668c8bd818af49f78c54cc31462bef18a645c70c519c31462a727d4f49f53d2708999c22667dc644d01a071c315c70c5⟩,
  ⟨11,6,[0x30303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4cd0213340079ef3e004084fe999e7a66322fa8c8c5f79ef3e2fbea7d4645e7991322e10c8bb74cc999dbb8433a64533191186f3c61bd57d4f55eabcf1b430df50c31873b061c0b4cc99a05afc7b030d330c318664461bc886e635e419132230e1b8c318afa862bef79ef3df7bea7de315e78c518a99862a724849c9392664e4316760c518b10462b8e322645c744171c314c88c54e430c618c57aa314628c318a9c9eaa7285cfa9f545b79ef3e2dbea7d50b9e7bcf85ce11c244f4cc99a27b847090b933266790f31f742e3226463e3cc3290b8618c385ce39c743e18a3161f38e71d0b8628c5⟩,
  ⟨11,6,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319188eef8c89917a4fa8c8b84322645333d885d161ec3d27a2f49f50c3186668c8bd818b0a58f8c518af49f78c54cc31462bef18a645c70c519c31462a7285cbf21747f7d4f49f53d2708999c22667dc644d01a071c315c70c5⟩,
  ⟨11,6,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685ca493326679e9fd3342e322645e419179efa8c89914cc674c88c3186f3df53cf7d4c75334584cc6e0c88ec4e431462a7218af3df78c518a9c9390c518a645c70c54e431462a7285cf32173c87d4f3df53cf708999c22667dc6463e0ec71c315c70c5⟩,
  ⟨11,6,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0xc8c47376645f542e866fa9e79914cd0b9492664cc644ce9914ccfaa002661870a0760c3186634c88c3186f54d28c3186999fc8c318b0a4770c518a645c70c518afbdf78c518a9c9390c518631462a727dd17e173ee86e645f53ee7dd0f1c2266708998ca0c371c315c70c5⟩,
  ⟨11,6,[0xf0f00000f0f0, 0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f0b9fdbcf4cd0b9492664ccf3d3fa661870a0760c3186f546d0c3186999fc8c318b0a4770c518af3df78c518a9c9390c518631462a727dd17e173ee7d0f3df73cf708999c226632830dc70c571c314c8c47376645f5191322998ce99131a30cc88c3322315c70c5322fb9e5191⟩,
  ⟨11,7,[0x3030303030303030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c64623bc888f11e171bb322f20c89917d464581bcf79ec09f53ea322f3cc8991708645dba664cceddc219d322998c88c393630e1442e8510a1800ec1870b8618c379e30deabea7aaf55e78da186fa8618c393430e05a664cd02d7fbd818699861af17926356299132230de48c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a724869c9392664e43164d0c518a86862b8e322645c71c371c314c88c54e430c618c57aa314628c318a9c9eaa7278b0ba173cc790bf5e642e85cf15e43c5794fa9f52fb79ef3d7cbea7d4f29e7bcf788e11c23cb4cc999e5b84708f1133266792f25f73cd3226463e2c5328f34618c35f0e39c716e18a3157b38e71c5f8628c5⟩,
  ⟨11,5,[0xaa88aa88aa88aa88, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d4f49e93ea7dc644c8bee322f49f7191328651e93ea7a4fa8c8bee322fb9f7c3185efbdf63d27def49f71917de645f7c12826fbd33431524999333d24fe999331914da6453331d96c998628c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaa88aa88aa88aa88, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x7d4f49f53d2328f55ea9947aa650ca3d57d8f49f7bd2882fbdf7c387de650cb1964ccf493fa664cce11c226618630e5b19418a315f53d27d4f48c8991328f54ca3d57df0bdf7c31708999c2266⟩,
  ⟨11,6,[0xaa88aa88aa88aa88, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e945c7a515618c318ab17207bd2862f48c8c313230dd83c3786f0c5df191948644c8bea322fb9e93d27dcfa9f71917a4644ca4a432915a18c318acc1a09194862650ca3d2328f55f53d57aaf49ea9947d4651ea991322651f7194328644ca3d57dcf55f7c3e7def1e18c319490fa17bef862fbd573ea7d8fbde93d27defa9f7bc77a4f490e3ee7dcfbcc89917defb9f7bc7322645f7bc77def1cca1942bef1ccb3ef328659333c74cd12e18c31896f1d49266862999333c74cd001e93d2800f1d3fa667a4999333c74cce10c8991708f1d36a66322645333c7186f1cca0c396cf1e5b266328651e5bcb18a999f78c5⟩
]
def nodesBlock45 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfaf8faf8faf8faf8, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef4936c2e8629b536bea7a49b4c8c3777c644c8bd27dc64536991322fb8d042e8b0680d03d17a4680650ca322668c8bee4f10ba17a784f0f49f7a784da9ad36bef18a3153c191608c10ab278⟩,
  ⟨11,5,[0x5070507050705070, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef493342e752999333ea728998d042e8b0680d03d17a4680618c318b0a5e10c518af49f78c54cc31462bef3cc31462a723230dddf191322f49f71917dc644c8a6d334644c8bee3223153c0c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffaa88ffffaa88, 0xffffffff00000000],hints 0x1e942e81ef493fc2e8629fd332664fefa8c8c3777c644c8bd27dc645ca1913229fcd042e8b0680d03d17a4680ca194322668c8bee7df0ba17bef18a315f7bd24fa9f53fbef7dc645f79917de680ab9a0⟩,
  ⟨11,5,[0x5577000055770000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x13342e80a998c8c3777c645c21913229b4d042e8b0680618c3322668c8bee18b0a60b8c54cc31462bef18a6453c0c519c31462a727a50ba07bd27d49993fa667a4645f71917a2681e91a07a4315f78c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffaa88aa88],hints 0x1e942e81ef49332665250c5e93ea7a4fa8c8c3777c644c8bd27dc645f7191322fb8d042e8b0680d03d17a4680ca194322668c8bee18a3158fbef7d4f49f7bd27dea41f8bef7dc645f79917de6818f9a0⟩,
  ⟨11,6,[0xaa88aa88aa88aa88, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de944f85d0c618bd27d4f49f519186eef8c89917a4fb8c8bee322645f71a085d160d01a07a2f48d0194328644cd1917dcfbe1742f7defa9e93ef7a4fbde5bf17dc645f79917de680ac1a08ff0b98742e61af49863d24cc99985991612645e49a0788680628c5⟩,
  ⟨11,6,[0x5544554455445544, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd3319186eef8c89917a4fb8c8b84322645369a085d160d01a07a2f48d00c3186644cd1917dcfbe1742f7defa9e93ef7a4991333ef7dc645f79917de680ac9a089f0ba27c2e7a4fa9e93ea78e998c8bee322fb8d03c4340f24628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x45b85d16e173d285d03de93ea7a499a172924cc99a004004cc99a003d24cc6461bbbe3230dcc899186e645e93ee322e10c89914daf62174587b0680d03d27b0ef1eaa66322fb8c8bee18b0a58f8c54e431462a7218af49f78c54cc31462bef18a6453c0c54e431462a72⟩,
  ⟨11,5,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1e89a07a4680618c3340999334007a4998cd191322fb8c8bd27dc645c21913229b4670c518a9c862bd27de315330c518afbc629914f03162d9a07b0681f53d280099a002667dc645f71917de315f78c5⟩,
  ⟨11,6,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca4933266800f493319186eef8c89917a4fb8c8b84322645369a085cc4cd03d17a4680618c3322668c8bee18b0a58f8c518af49f78c54cc31462bef18a6453c0c519c31462a728b70ba2dc2e7d4f4a00266800999f71917dc645ec1a07de315f78c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x4ccfa93fa667d4f49f73d270899936a6d85cf4a19bd285c99a18a66322645e93d17a4fa8618c37b0fba063ee3406823fbd818af49f78c54cc31462bef18ae393c0c518b0ba178c519c31462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7d516df53d285cf49e945b7a4faa173ea4cd13d3344b85d0ba25c4f52499a172664ccf49334007d4faa003d24fe999f52667dd0b9f71915f8644c8c2e322fb98abee322fa8c8bee7a4f49f73ea7dc645e91917dce11c21914cc644c8b84322fb93326d8ff288d045885c68189bd27a5161f53ea8b0f49e93c97d4faa4148463b161332668b0644c8bc97dcfb963991323161f73ee4e50f9390c585c31462c3e18a9ca1727218afa862bef7a4f49f7bea7de315e90c57de999330c530831462a6618afbd833ef18afb862b8e322645c73ee4f0314c88c54e4f25390c58b03146296118a9ca2c272⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xfffff0c0fffff0c0, 0xffffffff00000000],hints 0x1e942e81ef493342e524999333844fe999f743786efb8c89917dcf49ca2664da9b4d042e8b0681e91a0340fa8618c37f2680d03d318b0a58f8c518ae39c70c54cc31462bef18ae39c70c519c31462a72⟩,
  ⟨11,5,[0xf3f00000f3f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffffffff00000000],hints 0x13342e524998c8c3783c645c21913229b4d042e8b0680618c3322668c8bee18b0a58f8c54cc31462bef18a6453c0c519c31462a727a50ba07bd27d49993fa667a4645f71917a2681e91a07a4315f78c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0c0f0c0f0c0f0c0, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332667d49fd333ee86f0ddf73ea7a4fb9e93ee4cc9b627c2e89f0b98c3d262ef49c2266322644d042e8b0680d03d17a4680618c37b0680d03ee7b0680d03d818b0a58f8c518af49f78c54cc31462bef18ae39c70c518ae39c70c519c31462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff0f0c0f0c],hints 0x1f53d27a4fa933266524e11c23ea7a4e11f7437322645f53d27dcf49c237f708fb8d03d87b0680d03d17a4680ca1947b0680d03ee71c31462b8e18af49f78c570831462bef18ae39c70c519c31462a72⟩
]
def nodesBlock46 : Array Node := #[
  ⟨11,6,[0xf0c0f0c0f0c0f0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de938485d0c5c23847d4f49c23ee86f0ddf73ea7a4fb9e937f708fb8d042e8b0680d03d17a4680ca1947b0680d03ee18b0a58f8c518af49f78c570831462bef18ae39c70c519c31462a728ff0b98d42e7a4fa9e93ea4cc998c89917b0681ec1a018ae3862b8e⟩,
  ⟨11,5,[0xf0cffcc0f0cffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd23230dddf191322f49f71913410ba2c1a0340f45e91a0322668c8bee18b0a58f8c518af49f78c518a6453c0c519c31462a724cd0b9492664ccfa93fa66322e10c8a6d18630cd026618a99862bef⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332668009fd3319186eef8c89917a50f1c21913229b62dc2e8b70b9f53d263c999e5a667dc644d042e8b0680d03d17a4680618c3322668c8bd8340fe9fd1a018b0a58f8c518af49f78c54cc31462bef18a6453c0c518afbdf78c519c31462a72⟩,
  ⟨11,5,[0x3333303033333030, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a50ba07bd21870a18e8c3186f39e90c332311ddf191322f49f719131a30cc88c318b0a58f8c518af49f78c518631462bef18a645c70c5341162171a0340f49f51a070830cca0c37dc644d0191340314f60c5⟩,
  ⟨11,5,[0xfffff0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x1333ea800999f53ee7dd0ddc2266708998d03ea7b0680618c37f2680d03ee18afbdf78c54cc31462bef18ae39c70c519c31462a727a4f49f542e708999c2266322645f7437341160d042e71c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x42e6450ba3fbea85d0cdf53d27a499a172924cc999c23844cc999f54004ccfba2fc2e7dc644c8bea7dd0f1c2266708998d042e8b0681909a0340f24d03ea7b0680618c37f2680d03ee18b0a58f8c518ae39c70c518afbdf78c54cc31462bef18ae39c70c519c31462a72⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3d285d03de926685ca49332668009fd333ee8bf0b9f73e87dcf49c2266708998d042e8b0680d03d17a4680618c37f2680d03ee18b0a58f8c518af49f78c54cc31462bef18ae39c70c519c31462a7285d16e1745b7d4f49c2266708998c8991340f60d03d871c315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff0f0f0000],hints 0x1e93d281efa933400800999333ea800998c8c377dc644c8be87d4645c21913229b4d03d87b0680d03ea7b0680618c3322668c8bd818b00a010c518afbdf78c54cc31462bef18a6453c0c519c31462a72⟩,
  ⟨11,6,[0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea85d0cdf526685ca49332667d50013319186eef8c8be87d4645c21913229b4d042e8b0680d03ea7b0680618c3322668c8bd818b0a58f8c518afbdf78c54cc31462bef18a6453c0c519c31462a728ff0b992c2e7a4f4a00266800999f71917b0681ec1a0804316010c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x4ccfa93fa66322f49f5191708644c8a667a50cde942e708999c2266322fb8c8c37340fa9e91a0328650c89a0323031ec1a018af49f78c54cc31462bef18a645c70c54e431462a724e431462a72⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000],hints 0x4ccf49334007d4faa003d24fe999f526686efa9f545f7a4f4a2fbea7d50dde93d286ee11c24474cc99a23b847090dd33266340f48d03d87d4f45ec3d27a4681f51a0927278619a04cc30dec4477b06821b9a034111cd03d886ef6062bea18afbde93d27defa9f78c57a4315f7a664cc314c28c518a99862bef60efbc62c4118ae3a1bb8e71d105c70c586e315391a419c314d00c518a57062a723409ca173ea7d516de93d28b6fa9f542e7a4f4a1738470913d3326689ee11c242e4cc99a3fc7f3230ba1b99185c680d02fc7b0f61939a03410b9ec3d885ce39c743e18a3161f38e71d0b8628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffcc0000ffcc0000, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea85d0cdf526685ca49332667d49fe3342e8cd0b9e93d2800998c8c3777c644c8bee7dc645c21913229b4c8c678ce644d042e8b0680d03ea7b0680618c3340f61ec1a0322668c8bee18b0a58f8c518afbdf78c54cc31462bef18b00a010c518a6453c0c519c31462a72⟩,
  ⟨11,6,[0xffcc0000ffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea85d0cdf540085d13e003fc800fa8c8c3777c644c8bee7dc645f7191322fb8d042e8b0680d03ea7b0681ea9a0322668c8bee18b0a58f8c518afbdf78c57de31462bef18a6453c0c519c31462a7289f0ba27c2e7a4f4933266322fb8c8bee340f60d03d818afbc62bef⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccffccffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x8fef4a2dbd28ff1561742e8ff1562dc0f8fef4a173d279699a27a668ff12e1742e94512e27a928fe99a17266796999e9266655001f53ea797001e927f652999f52668fe646171918ff0dd944378ff0de173be8fe6463f99164c645f5191648fb9e93d2646fb9f53ee640645e9191638fb9c238479664533191796645c2191632fb93326d8fe6823f9a07931621742e8ff1618b458792682171a0628681e91a0792f61f53d1622f61e93d2792681f51a0788f124f0c3944681330c35fef60c8991792681f719a596680c8991792f61f73ee8fe3161f0c58ff0a6174298ff0a61f31f8fe316170c555e315f50c5536fbde93d24f8fbdf53ef4d4315e90c5620fbd33266796314c30c5796315330c561efbd843ef43a315f70c53eee38c899138ee39f7278372314c88c57929c8d30ce324314d00c52c8314ae8c57929c8d0272⟩,
  ⟨11,5,[0xee00aa00ee00aa, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f543186cfa8c8c3777c644c8bee7dc645394315209c9394024fa9c9391914d664461c281d830c61bd61b430c6199419430cca0c31866513329287c9993327f7d499936991708644628c518665061994⟩,
  ⟨11,5,[0xf0f00000f0f0, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e80a999f745f7e4fb9c226670899862c297c831462a724e431462b8e71c31461c287c630c61a6634030c6199432830c628c318a659f543385cfa9c2266708998c899171c315c70c532830cca0c3⟩
]
def nodesBlock47 : Array Node := #[
  ⟨11,5,[0xf0f0f0f0, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333ea4fe999f545f7d50ddc226670899862bcf7de31462a724e431462b8e71c31461bd61b430c61a6634030c6199432830c628c318a659f54337d50b9c2266708998c899171c315c70c532830cca0c3⟩,
  ⟨11,6,[0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d516df53ca85d0ba59c5b866faa173ea4cd13d3344b85d0ba25c4f52499a172664ccf29334007d4faa004b24fe999f52663230b8c8c3765d0de1bc2e37664659991322fa8c8bee65afb9f73ea7dc645e5191322e10c8bb74cc999dbb844da6453319118b0f862c2985d0a614c3e1dc316170c518afa862bef538f3df7bea7de315e50c518a99862a726589c9392664e4316590c518afb862b8e322645c73ee4f0314c88c5186f2461c2885d0a2143c91d830e170c3186f2861bd67d4f59eb3c91b430df50c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c3328314628c34e430c618c518a65139196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xeeeeaaaaeeeeaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe998c8c37376644c8bee7dc644c8a664da6461f42e87d0b9e7bcf7d4f29333cb4ccf11f71917dc64461c281d830c61be11b430c61a6634030c6199419430cca0c31866521f42e87d0b9f529c7d4f29332454cd2c9f71917dc644628c518665061994⟩,
  ⟨11,5,[0xf0f0f0f0, 0x2222aaaa2222aaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf4fe999f53cf7d4f3dc226670899861bd51b430c61a6634030c6199432830c62bcf7de31462a724e431462b8e71c314618c518a659f53cf7d4f3dc2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0x2222aaaa2222aaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7c8f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c376630de1bc2e3766466a191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4f55eabcf1b430df50c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7278e9c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0x2222aaaa2222aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da64461c281d830c61bd51b430c61a6634030c6199419430e1f42e87d0b9eebcf7d4f3d333c74ccf1df71917dc644619941866521f42e87d0b9f53cf7d4f3d333cb4ccf1df71917dc64461994186650628c5⟩,
  ⟨11,5,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e80a999e7c547e4f3dc226670899861c281d830c61a6634030c6199432830c62c291dc31462a724e431462b8e71c314618c518a659f543385cfa9c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0xfcfcf0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333ea4fe999f54547d50ddc226670899861bd01b430c61a6634030c6199432830c62bef7de31462a724e431462b8e71c314618c518a659f54337d50b9c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d516df53ca85d0ba5dc5b866faa173ea4cd13d3344b85d0ba25c4f52499a172664ccf29334007d4faa004ba4fe999f52663230b8c8c3766b0de1bc2e3766465d991322fa8c8bee668f3df73ea7dc645e5191322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c91d830e170c3186f2861bd77d4f41ebbc91b430df50c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef53afbdf7bea7de315e50c518a99862a7248c9c9392664e43165d0c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333ea4fe999e7bcf7d50ddc226670899861bea1b430c61a6634030c6199432830c62bef7de31462a724e431462b8e71c314618c518a659f54337d50b9c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcf0f0fcfcf0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe99a173cc85cf15e7bcf7d4f29c226670899a1733785d2edf53347d4f29c2266708998c89911870a0760c3186fa86d0c3186998d00c3186650ca0c3186650ca0c318b0a4770c518afbdf78c518a9c9390c518ae39c70c518ae39c70c518631462996⟩,
  ⟨11,6,[0x3030f0f03030f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f16de7c5485d0ba2a45b7f6f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a66186f2461c2885d0a2143c91d830e170c3186f3c61bd57d4f55eabcf1b430df50c3186f2461bb84cc999dc3c934030d330c318b0f862c2985d0a614c3e1dc316170c518afa862bef79ef3df7bea7de315e78c518a99862a7248e9c9392664e43166a8c54e430c618c5328314628c318a9c8ca1963230b8c8c377910de1bc2e376645e4191322fa8c8bee79ef3df73ea7dc645e7991322e10c8bb74cc999dbb844da645331917dc650ca19118630cc8994194fb8618c3322e38c8bee18a315f738e4f0644628c5⟩,
  ⟨11,6,[0x3030f0f03030f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a173c885cf21f53cf7d4f3dc226670899861c281d830c61bd51b430c61a6634030c6199432830c62c291dc31462bcf7de31462a724e431462b8e71c314618c518a65a173cc85cf21f53cf7d4f3dc2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccff00ffccff00, 0xffff0000ffff0000],hints 0x1333cf4fe999f53d27d4f49c226670899861bd11b430c61a6634030c6199432830c62bd27de31462a724e431462b8e71c314618c518a659f53d27d4f49c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccff00ffccff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7a516de945585d0ba2ac5b866f4a173d24cd13d3344b85d0ba25c4f52499a172664ccf49334007d4f3e003d24fe999f52663230b8c8c376770de1bc2e37664660191322fa8c8bee7a4f49f73ea7dc645e9191322e10c8bb74cc999dbb844da64533191186f2461c2885d0a2143c91d830e170c3186f4861bd87d4f45ec3d21b430df50c318721061bb84cc999dc4a234030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef7a4f49f7bea7de315e90c518a99862a727969c9392664e4315e38c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccc0000],hints 0x7d516de7bda85cf3ded45b7b4faa173ea4cd13d3344b85d0ba25c4f52499a172664cd045334007d4faa004114fe999f52663230b8c8c377990de1bc2e376645e4191322fa8c8bee7b4fb9f73ea7dc645ed191322e10c8bb74cc999dbb844da6453319118728861c2885cf56144841d830e170c3186f6861bdb7d4fa9edbda1b430df50c3186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518afa862bef7b4fbdf7bea7de315ed0c518a99862a724909c9392664e4316660c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca196⟩
]
def nodesBlock48 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccf0f0ccccf0f0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ba02a667dd17df93ee708999c226679f0cded3cf708999c2266322645f53cf1870a0760c3186998d00c3186650ca0c3186650ca0c318b0a4770c518a9c9390c518ae39c70c518ae39c70c518631462996⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e80a999f745f7e4fb9c226670899861c281d830c61a6634030c6199432830de7c2e7b4f3de7a667a4999e7bee668f3dea8c318b0a4770c518a9c9390c518ae39c70c51863146299618af3d968c57d50ce173ea708999c2266322644ca0c332830d9f3cf71c315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccc0000fcfcf0f0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccfa93fa667d517df5437708999c2266186fa86d0c3186998d00c3186650ca0c379ef3df542e708999c22663226461743732830cca0c318afbdf78c518a9c9390c518ae39c70c51863146299618ae39c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x2667d49fd333ea8befaa1bb844cce11330c37d436861a6634030c6199432830de7bcf9269999da667910dd9bc377aa30c62bef7de31462a724e431462b8e71c314618c518a65862b3165c315f54337d50b9c2266708998c899132830cca0c385cf31a042e71c315c70c5⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8b6fa9e542e85d1d22dc337d50b9f526689e99a25c2e85d12e27a924cd0b93326679499a003ea7d50023827f4ccfa93319185c6461bb4186f0de171bb3231d0c89917d4645f733f7dcfb9f53ee322f28c8991708645dba664cceddc226d322998c88c379230e1442e8510a1e48ec1870b8618c379430de53ea7d4f29e48da186f2461bb84cc999dc3c934030d330c3186644619947dc650ca19119430df70c378af29e2bcc85d0b9e63ca67af2a1742e794f29e7bcd7d4f3de23ca788f2d33266796f299e3ca4cc9999d3ca672f28c8991670f299b3ca322645e4bca7aaf34618c318b0f862c2985d0a614c3e1dc316170c518afa862bef53cfbdf7bea7de315e50c518a99862a724929c9392664e4316380c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19618af2862bca666cc9e533065e315e50c5⟩,
  ⟨11,6,[0xaaaa8888aaaa8888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da644ca42e7b6650ca3d51b4650ca266340650c8994328f553942e85e9c9393cf50e9c9332724e4f1d391914f06453919432c659e2c2e7990b9f53cf792f3e00266800999f71917dc644618c37c2650628c5⟩,
  ⟨11,6,[0x5555444455554444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da64461c281d830c61bd51b430c61a667b030c619e219430d3942e85e9c9393cf7d49c9332724e5379391914f0644618c11869ca2dc2e8b70b9e7bea79efa9e2266796998c8bee322fb8ca0c37aa30c628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffffcccccccc],hints 0x45b85d16e1745b79ef3e173ea79e99a172924cc99a004004cc999e7bd24ccfb8c89917dd0dcc899186e645e7bee3226453326d322f55ea8ec1d8f3dedc2c82499a2c266322fb8c8bee4e431462a724e431462a7218af3df78c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffccccffffcccc, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x79f151ed3cf7d50ba19bea79efa9e7bc94cd0b9492664cce11c22664ccfaa002667dd17e173ee322645f53ee7dd0f1c2266708999eac2e7b6f55e7bd51b4368618c37aa999ec26634a695ebbd518b0a4770c518ae39c70c54e431462a7218a9c9390c518ae39c70c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0ccccf0f0cccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ba02a663230ddfd9913229993699179ef6a19bcf7a499a04266322fb8c8bcf7ab0b9ecbd57aa999e8a663226acc8bd518630de7bd518b0a4770c518a9c9390c518a6453c0c54e431462a724e431462a72⟩,
  ⟨11,6,[0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea800998c8c377f6645f51913230dcc8a664da645eac2e7b6f54618c37aa999ec2663226acc8bd518b0a4770c54e431462a7218a9c9390c518a6453c0c54e431462a7279f0b9ed3cf68ef3de7a667a4999f71917aaf3c6d0da79e316010c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0c0c0f0f0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1743786ef221bbcf878f3dc22664da9b62dc2e8b70b9f53cf792f3de2266796998c89911870a0760c3186f546d0c3186999ec0c3186fe0650c3186651fc0c318b0a4770c518af3df78c518a9c9390c518ae393c0c518afbdf78c518631462a72⟩,
  ⟨11,6,[0xf0f0c0c0f0f0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a499a1743786f381f53cf7d4f3dc22664da9b4ca42e7b6650ca3d51b4650ca266340650c6994328f5462c291dc31462bcf7de31462a724e431462b8e4f0314f10c518a659e2c2e7990b9e7bea79efaa00266800998c899118630dea99418a9c862a72⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc],hints 0x3ea79e99a004004cc999e7bd24cd0de23c4786f0dde7c5f79ee11333844cc30c61bcf7aa369eaa667b0999eabf87f0f55390c518a9c862bcf7de31462a724e431462b8e71c315390c518a9ca1745b8b70ba173cf8b6f3dc2266708998c89917f0f55fc3d571c315c70c5⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffccccffffcccc, 0xffffffff00000000],hints 0x3c58b716de642e85cf322dc5b78b0ba173cf8b6f3e2a42e85d1522dbda79f0b9e7bc9792fa9e7bcd79e99a27a668970ba1744b89ea493342e4cc999e5a66800f1200400797001333c44cc99a04266800f3de7c00810f49333cf4cc6461719186ed2e1bc3785c6ecc8c833230dda5437322becc89915c46461bb4986e645a41917dcf3de7bee68cfb8c8bcf322645c219176e999333b77089b4c8a66322f5641bd58ad0ba1745668af6deac2e7aaf29e50c37aaf3461bca79ef3deabc97aaf29e48da7ab1f9eac0b4cc99a05b117b0f55332667aa644c8bf87dcfb9fc191322f55f73d518b0f862c2985d0a614c3e1dc316170c54e4d11390c53103146297718a9c9a1a7218aac062bef79ef3df7a7e7de315e78c518a99862a724949c9392664e43163f0c518afb862b8e322645c73ee4f0314c88c54e4f85390c57aa31462be118a9c9eaa72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xaaaaeeeeaaaaeeee, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe998c8c37376644c8bee7dc644c8a664da64461c281d830c61bd51b430c61a667b030c619e219430e1f42e87d0b9f54e779ef3d333cb4ccf10c8c373230dc61994186f5462c291dc31462bdd7d431462b014cc314629917dc314618c518a659390c5⟩
]
def nodesBlock49 : Array Node := #[
  ⟨11,6,[0xaaaa2222aaaa2222, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da644ca42e7b6650ca3d57aa650ca266340650c8994328f5462c291dc31462bcf7d431462b014cc314629917dc314608c518a6521f42e87d0b9f53cf7d4f3d333cb4ccf1df71917dc645f099418630d390c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf0f0fcfcf0f0fcfc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe99a173cc85cf15f54ea79ef3dc2266708998c8c47376644c8bf47d4644c8a6633a645f71913290b9ed994328f55ea994328998d019418630cca3d5322650650ca18b0a4770c518afbdf78c518a9c9390c54e431462a7218a645c70c53c431462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f03030f0f03030, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c47376644c8bcf7d4644c8a6633a646173cc85cf21f53cf7d4f3dc2266708999f71911870a0760c3186f546d0c3186999ec0c3186634c88c3186fe0ca0c318b0a4770c518af3df78c518a9c9390c518a645c70c518ae39c70c518631462a72⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ffccff00ffcc, 0xffff0000ffff0000],hints 0x1333ea4fe999f54087d5021c2266708998d03d57aa680618c3340999ea9a0340f5462bef7de315330c518afbc62b8e71c314670c518a9c9f54087d5021c2266708998c8991340f54d03d571c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ffccff00ffcc, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x7d516df546585d0ba32c5b81efaa173ea4cd13d3344b85d0ba25c4f52499a172664cd021334007d4faa004084fe999f52663230b8c8c376a30de1bc2e77c64662191322fa8c8bee810fb9f73ea7dc646041917dce11c21914cc644c8b84322fb93326d340f24d045685d0ba2b3c97b6682171a0341020d03d57d4f55eac087aa681f51a07ab210619a04cc30cd04a2340f55332667aa644c89a07dc668d0191322f55f73d518b0f862c2985d0a614c3e63e316170c518afa862bef810fbdf7bea7de316040c57de999330c579631462a6618afbde3bef18afb862b8e322645c73ee4f0314c88c54e4f84670c534031462be118a9c8d0272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff0000cccc],hints 0x7d516df545485d0ba2a45b79efaa173cf4cd13d3344b85d0ba25c4f52499a172664cd195334007d4faa004654fe999f52667dd0b9f7191798644c8c2e322fb9e43ee322fa8c8bee8a8fb9f73ea7dc6462a191322e10c8bb74cc999dbb844da645331917ab288618ec85c30c764841d8f56173d51d9151e73d57d4f55eac547aa3b1f53ea7aaf25eac0b4cc99a05bc97b0f55332667aa644c8bf87dcfb9fc191322f55f73d54e50f9390c585c31462c3e18a9ca1727218afa862bef8a8fbdf7bea7de3162a0c518a99862a724989c9392664e4316680c518afb862b8e322645c73ee4f0314c88c54e4f85390c57aa31462be118a9c9eaa72⟩,
  ⟨11,5,[0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffffffff00000000],hints 0x13342e80a998c8c37376644c8a664da645eac2e7b2f55eaa667a2998c8bf8322f5462c291dc31462a724e4314629914f0315390c518a9c9e7bda8a8f3de9266810998c8c37322f3c618c318a9c862a72⟩,
  ⟨11,6,[0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e80a998c8c37376644c8a664da645f542e866fa9f52666a8999f71917ab0b9ecbd57aa999e8a66322fe0c8bd57aafa9fc3d518b0a4770c518a9c9390c518a6453c0c518afbdf78c54e431462a7279ef6a2a3cf7a499a042663230dcc8bcf68ef3c618c318a9c862a72⟩,
  ⟨11,6,[0xcccc0000cccc, 0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0ba02a667dd17df93ee708999c22667ab0b9ecbd57aa999e8a667aafb9ebbd518b0a4770c518a9c9390c518ae39c70c54e431462a727d50ce173ea708999c2266322645f53d57eaf55c70c571c315e7bda8a8f3de9266810999e7bee7e8f3c618c318a9c862a7279efaa753cf⟩,
  ⟨11,5,[0xccccf0f0fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccfa93fa66322fd1f5191322998ce991328f55ea994328998d0194322650650ca18afbdf78c518a9c9390c518a645c70c53c4314629967d50cde7bcf708999c2266322fb8c8c3718630cca3d518a9c862a72⟩,
  ⟨11,6,[0xf0f0f0f0, 0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x2667d49fd333ea8befaa1bb844cce11333ce7aafa9eaa667b0999eabf87f0f5462bef7de31462a724e431462b8e71c315390c518a9c9e7bcf926999a8a6688f0de23c3718630c62a7218a9c9f54337d50b9c2266708998c89917f0f55fc3d571c315c70c585cf31abc2e⟩,
  ⟨11,7,[0xcccc0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8b6faa4942e85d24a2dc337d50b9f526689e99a25c2e85d12e27a924cd0b93326691c99a003ea7d50024727f4ccfa93319185c6461bb5886f0de171bb323248c89917d4645f73567dcfb9f53ee322d54c8991708645dba664cceddc226d322998c8bd5792f562b42e85d159e4bdb7ab0b9eabca792f39eabc97aaf29f53ea7aaf25eac0b4cc99a05bc97b0f55332667aa644c8bf87dcfb9fc191322f55f73d518b0f862c2985d0a614c3e1dc316170c518afa862bef53efbdf7bea7de315370c518a99862a7249a9c9392664e4316470c518afb862b8e322645c73ee4f0314c88c54e4f85390c57aa31462be118a9c9eaa7278af25e2bcc85d0b9e63c96a6f261742e906f25e7bcd7d4f3de23c9788f2d33266796f25a93c94cc999a8191322f25f73ee69e644c8bc97dcfb9e53ca186f35ea8c369c31462bc94e49c9a68c518af2539272⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xbbbbaaaabbbbaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a664da64461c281d830c61bce1b430c61a6634030c6199419430e1f42e87d0b9f53cf7d4f3d333cb4ccf11f71917dc64461994186651f7c2e87cfbdf53cf7def3d334024ccfbdf71917de64461994186650628c5⟩,
  ⟨11,6,[0x8888aaaa8888aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a664da64461c281d830c61bd57aa30c61a6634030c6199419430df7c2e87cfbdf4bcf7def3d334024ccfbdf71917de644619941866521f42e87d0b9e53cf7d4f3d334004cd0022099188264461994186650628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf3f3f0f0f3f3f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a499a173cc85cf15f53cf7d4f3dc2266708999f745f85cfb9f53cf7dcf3dc2266708998c89911870a0760c3186f39e78c3186998d00c3186650ca0c3186650ca0c318b0a4770c518af3df78c518a9c9390c518ae39c70c518ae39c70c518631462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xc0c0f0f0c0c0f0f0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f745f85cfb9f43cf7dcf3dc226670899861c281d830c61bd51b430c61a6634030c6199432830e1745b85d16de53cf7d4f3dc2266708998c899132830cca0c318b0a4770c518af3df78c518a9c9390c518ae39c70c51863146299618ae39c70c5⟩
]
def nodesBlock50 : Array Node := #[
  ⟨11,6,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45b79ef3e1726685ca493326679ef49333ee322645f719179efb8c89914cc9b4c88c3186f65e78ec63a99989a66322fb8c8bee4e431462a7218af3df78c518a9c9390c518a6453c0c54e431462a728b70ba2dc2e7d4f3e00266800999f71917dc645ed8ec7de315f78c5⟩,
  ⟨11,6,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x1e7c547b4f3d3342e52499933384708999f745f85cfb8c8991708999c22661870a0760c3186650ca0c3186998d00c3186650ca0c318b0a4770c518ae39c70c518a9c9390c518ae39c70c5186314629967d50ba19bea67cf3df5266800999f73ea7dd0f1ea8c37de315f78c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679ef493343779f17de7b844cce11333ce79e30c61a6634030c6199432830c62bcf7de31462a724e431462b8e71c314618c518a659f53cf80099a002668bf0de2fc377aa30df78c57de316173cf8b6f3dc2266708998c899132830cca0c371c315c70c585d16e2dc2e⟩,
  ⟨11,7,[0x3333000033330000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f002043d24ccf3d3319185c6461bb6086f0de171bb323284c8991794645f73cf79efb9afbee322f3cc8991708645dba664cceddc226d322998c88c394230e1442e8510a1af0ec1870b861bca792f39e53cf79e30de50c318727461bb84cc999dc31434030d330c3186644619947dc650ca19119430df70c318b0f862c2985d0a614c3e1dc316170c518af2862bef79ef3df7a817de315e78c518a99862a7249c9c9392664e43164e8c518afb862b8e322645c73ee4f0314c88c54e430c618c5328314628c318a9c8ca19678b16e2dbcc85d0b9e645b8b6f2a1742e794f29f53cd79ef3de2400800f2d33266797002003ca4cc999aebee7dcf28c89916b8fb9f73ca32264641bca7aaf34618c36b6fbdf7bca18a315ad3ef7def28628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffff8888, 0xffffffffcccccccc],hints 0x1f53cf79efa93342e80a999333cf4fe999f7191322fb8c8bcf7dc644c8a664da644ca19479efa9e7bea82c99a2c266322fb8c8bee4e50ba17a7218a315f7a724cc9c9393ef4e46453c1914e50adf1a72⟩,
  ⟨11,5,[0x5555000077770000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x13342e524999f7191322fb8c8a664da644618c382c99a2c266322fb8c8bee4e431462a7218a9c9390c518a6453c0c54e431462a727d4f3de7bea79e9993fa6679e645f71917d4f3de7bea79e315f78c5⟩,
  ⟨11,6,[0xaaaaaaaa88888888, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685d0c53326679e9fd333ee322645f719179efb8c89914cc9b4c8994328f3df53cf7d4c75334584cc645f71917dc9ca1742f4e4f3df7a724cc9c9393ef4e46453c1914e4f6c7627287d0b9b1bcf6c4f3e25a6689699a20991882644763db1d8f6c628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff55ff55ff44ff44, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53d27a4fa93342e524999333ea4fe999f7191322fb8c8bd27dc645c21913229b4618c37a4fa9e93ea63a99a09266322fb8c8bee4e4c0580a724e4f49f7a724cc9c8628c54e46453c1914e4c0580a72⟩,
  ⟨11,6,[0x5555555544444444, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526687ca493326679e9fd333ee322645f719179efb8c89914cc9b4c88c3186f3df53cf7d4c75334584cc645f71917dd0f61f2724e4f3df7a724cc9c9393ef4e46453c1914e4f6c7627285d0b9e7bea79efaa412666ca998c8bee322fb9ed8ec7b63b0628c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xfcfcccccfcfccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7f0f3de79ab4ccfe1fd2664ccf3d3fa6618630dfc42e79efa9e78ec63a99a2c2667f0644c8bd7322f3e1e191322999369917dc644c88ec4e431462a7218af3df78c518a9c9390c54e431462a7218a6453c0c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x22e3cf79f0b93342e524999333cf4fe99a17191322f20c8bcf878644c8a664da644618c379ef65e78ec63a99a2c2663226e0c88ec4e431462a7218af3dcc0c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45b79ef3e1726685ca493326679e9fd3342e322645e419179f0f0c8a664da6462dc2e8b70b9f53cf904999b42667dc644618c379ef65e78ec63a99a2c2663226e0c88ec1d8f25b38ec4e431462a7218af3df78c518a9c9390c518a6453c0c518afbdf78c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0ccccc0c0],hints 0x79ef3e19bea4cd0ba18a664ccfa93fa66322646173ee7d4fb9f743c70899936a6d186651ed8c3186fa86d0c318699a2c0c3186fb8650c318b0ba178c518afbdf78c518a9c9390c518ae393c0c518631462a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffffcccccccc],hints 0x42e7990b9b53ea85d0cdf53cf79e99a172924cc999c23844cc999f54004ccfba2fc2e7dc644c8bea7dd0f1c2266708998618c31d8f6ded8ec1d8fa9edbea63a99a2c2661d8fb9663ee4e431462a7218ae39c70c518afbdf78c518a9c9390c518ae39c70c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xccccfcfcccccfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x7ea651e79944cc650d01944ccf3d3fa66328644650ca322f3df7191322998ce99118630cca45b79ef65e7bea708999c2266322fb8c8bee3c43146299618af3df78c518a9c9390c518a645c70c54e431462a72⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45b79ef3e1726685ca493326679e9fd333ee8bf0b9f73e87dcf3dc2266708998618c379ef65e78ec63a99a2c2661d8fb966bee4e431462a7218af3df78c518a9c9390c518ae39c70c54e431462a7285d16e1745b7d4f3dc2266708998c89917923b1b60ec71c315c70c5⟩
]
def nodesBlock51 : Array Node := #[
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xf0f0ffffc0c0cccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4ccfa93fa6685cfa9e7bcf85c99949266322fb9f7191322999369917dc644c8bee79cf55eabea7aa999ec26618630c763d5322fb8c8bd518afbdf78c518a9c9390c54e431462a7218a6453c0c54e431462a72⟩,
  ⟨11,5,[0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4dafaa0026d322faa199913229b4ce991186f55ea8c31869b5ec0c3186650c88c318afbdf78c518a9c9390c518a6461c0c518631462a7279ef3df726d8009b62f9917aa30dea8c3804315f70c5⟩,
  ⟨11,6,[0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea85d0cdf526685ca49332667d50013342e322645b7be87d4644c8a664da644618c31d8fa9edbea63a99a2c2663226e0c88ec4e431462a7218afbdf78c518a9c9390c518a6453c0c54e431462a726dd0b9e642e79ef3e00266800999f71917b63b1ed8ec804316010c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1334084cd001e7bcf8010213fa6679e999b7bea7d4fb9e7bcf7dcfa9f73c879ef3df7384708f213326694ae1136bee4cc9b6173c885d16de7bcf8b6f2219c2e79ef3e173c885d13d3326689ef2218c2e4cc999e63cc3230b9f7191186f3c61bd57d4f55eabcf1b430df50c318729461c0b4cc99a05b157b030d330c3186f2061bc87dcfb9e42d619430df70c3186f2061bc885c651e43c578a30e170c318afa862bef79ef3df7bea7de315e78c518a99862a7249e9c9392664e4316528c518afb862b8e3f2e39c73ee4f0315e40c518b0f862bc885d0b9e443e85e316170c54e430c618c57aa314628c318a9c9eaa72⟩,
  ⟨11,5,[0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafafafaeaeaeaea, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53cf79efa93342f524999333cf4fe999390c518a9c862bcf7de31462a724e4315f7438870fb9f53cf7dcf3dc22664da9b4c88c54f0314618c379efa9e7bea63a99a2c26618a9c862a72406fb9673ee⟩,
  ⟨11,5,[0xa0a0a0a2a2a2a2a, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53cf79efa93342e524999333cf4fe999f7191322fb8c8bcf7dc644c8a664da644618c379efa9e7bea63a99a2c266322fb8c8bee4e431462a7218af3df78c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0fff0ffc0ffc0, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x1f53cf79efa93342e524999333cf4fe999f719d33afb8cebcf7dc674c89914da9b4618c379efa9e7bea63a99a2c26633afb8cebee4e431462a7218af3df78c518a9c9390c518a7a53c0c54e431462a72⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0ffffc0c0, 0xffffffffcccccccc],hints 0x1f53cf79efa933433524999333cf4fe999f7432866fb8c89917dcf3dc22664da9b4618c379efa9e7bea63a99a2c2661d8fb967bee4e431462a7218af3df78c518a9c9390c518ae393c0c54e431462a72⟩,
  ⟨11,5,[0xf0f00003f3f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffffcccccccc],hints 0x13342e524999f7191322fb8c8a664da644618c363a99a2c266322fb8c8bee4e431462a7218a9c9390c518a6453c0c54e431462a727d4f3de7bea79e9993fa6679e645f71917d4f3de7bea79e315f78c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df5266896a493326679e9fd333ee798fcdf53cf7dcf3dc22664da9b61742e6ecf3dbabcf904999ba266322644618c379efa9e7bea63a99a2c2661d8fb9683ee1d8f25e28ec4e431462a7218af3df78c518a9c9390c518ae393c0c518adcdb90c54e431462a72⟩,
  ⟨11,6,[0xf0f0f0f0c0c0c0c, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea79ef3df526685d0c53326679e9fd3342d85cfb9f53cf7dcf3dc22664da9b4ca19479efa9e7bea63a99a2c2661d8fb968bee4e431462a7218af3df78c518a9c9390c518ae393c0c54e431462a727910b9e7bea79efaa25a66896998c89911d8f14763c918a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000cccc0000, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x3ea85d0ce2dc2e79ef3d3342e524999333ea4fe999334638c6999f7191322fb8c8bee7dc644c8c5f8be644c8a664da644618c31d8fa9edbea1d8f6ded8ec63a99a2c266322fb8c8bee4e431462a7218afbdf78c518b192320c518a9c9390c518a6453c0c54e431462a72⟩,
  ⟨11,6,[0xffff0000cccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x45a8b6fa93344b896999333ea4fe999f7191322fb8c8bee7dc644c8a664da645eabd51d8fa9edbea63a99a2c266322fb8c8bee4e431462a7218afbdf78c518a9c9390c518a6453c0c54e431462a7285d0b9e7bcf89699a25a66322fb8c8bee1d8f6c763db18a9c862a72⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffffcccccccc],hints 0x6f4faa2dbea798f3e173cf798f3e2dbcf6f2faa173ea90499a27a6679912e1742e90912e27a9290499a1726690499a04266905001e7bcf9050020427f904999e7a666f0fba173ee7986457e991798646171916eefb9b8bee6e0645f51916dafb9e7bcf6d6fb9f53ee6d2645e7991904645c2191904edd33266904eddc226d9046453319178af15e28c39083b2170c36bc3b1e7bcf792f6df53ea68af6de7bcf7923b1f53ea9043b24131d793051332669050518b4587923b1332666003b0c8991792bc9f73ee5b2b50c89917923b1f73ee6cc9ca1f272798316170c57983161f0c56c89ca17272562315f50c5540fbde7bcf50afbdf53ef4e2315e78c5904315330c59049c9282729049c933272904316410c543c315f70c53f4e38c8991394e39f7278374314c88c57929c876272326315ed8c52d0314760c57929c9eda72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfafaaaaafafaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a1f42e87d0b9f53cf7d4f3d333cb4ccf10c8c37376644c8bcf7dc644c8a664da644c8bee7dc64461c281d830c61bd51b430c61a6634030cca0c31866506199419430df7c2e87cfbdf53cf7def3d334184ccfbc628c57dc645f799118665061994⟩,
  ⟨11,6,[0xa0aaaaa0a0aaaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf878644c8a664da64461c281d830c61bd51b430c61a6634030c6199419430df7c2e87cfbdf4bcf7def3d334184ccfbdf69917de644619941866521f42e87d0b9e53cf7d4f3d333cb4ccf1e209917dc64461994186650628c5⟩
]
def nodesBlock52 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfcfcccccfcfccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe99a2dc2e8b70b9e7bea79ef29e2266796998c8c37376644c8bcf878644c8a664da645f71913230ddfc42e6cefe1e7bf879e6adfc2667f4998618c3322fe0c8bd718b0a4770c518af3df78c518a9c9390c54e431462a7218a6453c0c54e431462a72⟩,
  ⟨11,5,[0x3330330033303300, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e942e81ef48c8c3777c644c8bd287864461c2863a30c61bd561430c6199419430c62c2963e31462bd2730314629914f0314618c518a6593342e524999333d24fe999331914da644d00c34e4315390c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x1e7c547b4f3d3342e5249993338470899a1943285cf20c8991708999c22661870a0760c3186650ca0c3186998d00c3186650ca0c318b0a4770c518ae39c70c518a9c9390c518ae39c70c518631462996⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xfff0ff00fff0ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x79f171e7c5485d0ba2a45c7b4f3e173cf4cd13d3344b85d0ba25c4f52499a172664cd0213340079ef3e004084fe999e7a663230b8c8c377910de1bc2e376645e4191322f28c8c6179ef3e30b81878645e7991322e10c8bb74cc999dbb844da6453319118730461c2885d0a2143681d830e170c3186f3c61bd56a8f55eabcf1b430de50c3186e0061bb84cc999dc3cb34030d330c31866446199486e650ca19119430e1b8c318b0f862c2985d0a614c3e1dc316170c518af2862bef79ef3df7a86730315e78c518a99862a727969c9392664e4315e38c518b10462b8e322645c74414f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,5,[0xf0ff0f00f0ff0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x4cd0b9492667d10c9f93e8708999c22661870a0760c3186998d00c3186650ca0c318b0a4770c518a9c9390c518ae39c70c51863146299679f0cded3cf708999c2266322645f73cf32830cca0c371c315c70c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x1e7c547b4f3d3342e5249993338470899a1943285cf20c8991708999c22667d50ba19bea706f3df5266702999f73ee1870a0760c3186650ca0c3186998d00c3186650ca0c3186fa8d58c318b0a4770c518ae39c70c518a9c9390c518ae39c70c518afbdf78c518631462996⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f00000f0f00000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d3319185c6461bbc886f0de171bb322f20c8991794645e53cf79ef29c2c3c322e10c8bb74cc999dbb844da6453319178b16e2dbcc85d0b9e645b8b6f2a1742e794f29f53cd79ef3de23ca788f2d33266796f29c13ca4cc99a4a3ca7dcf34c89911871d461c2885d0a2143691d830e170c3186f3c61bd56aaf55eabcf1b430de50c31871c461bb84cc999dc32034030d330c31866446199486e650ca19119430e1b8c3186f2861bf8792fe1fc37e7f030de50c318b0f862c2985d0a614c3e1dc316170c518af2862bef79ef3df7a897de315e78c518a99862a724a49c9392664e4316388c518b10462b8e322645c74414f0314c88c518af2862bef6fafbdf7b7c7de315e50c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0xaaaaa0a0aaaaa0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7dc644c8a6633a64461c281d830c61bd57aa30c61a6634030c6199432830c62c291dc31462bcf7d431462a724e4314629914f0314618c518a6521f42e87d0b9f53cf7d4f3dc2266708999f71917dc644f10c33c430dc70c5⟩,
  ⟨11,6,[0x5555505055555050, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe999f744185cfb9f53ee7dd105c22664da9b461c281d830c61bd51b430c61a6634030c6199419430c62c291dc31462bdd7d431462a724e4314629dd7dc314618c518a6521743e85d0f9e7bcf9a4fa9e2266796998c89918befb8ca0c332830dc70c5⟩,
  ⟨11,6,[0x3333303033333030, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c47376644c8bcf7dc644c8a6633a64461c281d830c61bce79e30c61a6664230c6198d32230c62c291dc31462bcf7de31462a724e43146299171c314618c518a9ca173cc85cf15f53cf7d4f3dc2266708999f71917dc644ca0c371c315c70c5⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x1e7c547b4f3d3342e52499933384708999f745f85cfb9f43cf708999c22661870a0760c3186650ca0c3186998d00c3186650ca0c318b0a4770c518ae39c70c518a9c9390c518ae39c70c5186314629967d50ce173ea79af3dc226670899a1e3ee32830cca0c371c315c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0],hints 0xf3de7a66708e11332667d50013343786efaa2fc32708999c2266186650ca0c3186f55ea8c3186998d00c3186650ca0c318ae39c70c518afbdf78c518a9c9390c518ae39c70c5186314629969470b9f54337d50b9c2266708999f73ee32830cca0c371c315c70c5⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfffffcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf7a4998c8bcf7dc644c8a6633a645e7c3379f0b9c2266708998c8c373230dcca3d51b4650ca266340650c8994194328618c318af3df78c518a9c9390c518a645c70c54e431462a723c431462996⟩,
  ⟨11,6,[0xfffff0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x4cd195334007d4faa00465800999f526686efa9f53ee8a8fb9f73ea7dd0de2a4377dce11c24514cc99a28b84708fb93326618715061bd57d4f55eac547aa30df50c31873ac61bb84cc999dc32234030d330c318711c619947dc650ca44732830df70c318afa862bef8a8fbdf7bea7de3162a0c518a99862a724a69c9392664e4316758c518afb862b8e86ee39c73ee71c3161b8c54e430c618c5328314628c318a9c8ca19685cfa9e7c5b8a8f3e2dbea7d50ba2a42e85ce11c244f4cc99a27b847090b9332668ecfb8c8c2e86e646173ee7dd2561bc3785c650ca3cc18630dc79943290b8618c385ce39c743e18a3161f38e71d0b8628c5⟩,
  ⟨11,6,[0xfffff0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0],hints 0x4547d4999c23844cc999f54004cd0ddf73ea7dd0f1c22667089986199432830c61bd57aa30c61a6634030c6199432830c62b8e71c31462bef7de31462a724e431462b8e71c314618c518a659e2c2e7d50cdf542e708999c22667dd0b9f745f32830cca0c371c315c70c5⟩,
  ⟨11,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xfffff0f0fffff0f0, 0xffffffff00000000],hints 0x3c585d0b9e6391720f321742e78b215e2bea8b6faa42c2e85d2162dc337d50b9f538c928f3df53cd79e99a27a668970ba1744b89ea493342e4cc999e5a66708f11c2384796e11333c44cc99a40266800fa9f5400901001333ea4ccfba173ee8bee362fc5f85d0b9f74857dcf29e51917dcf34c8bca7d4fa9f738c7dcf29c2c3c7dce11c24674cc99a33b84708fb93326618721461c2885d0a21436b1d830e170c3186e2861994792650ca2e232830de48c3186d7c61bd57d4f55eab467aa30df50c318720061bb84cc999dc32334030d330c3186c08619947dc650ca2da32830df70c318b0f862c2985d0a614c3e1dc316170c518ae2462b8e3cae39c71d271c315c38c518afa862bef542fbdf7bea7de3153a0c518a99862a724a89c9392664e4316400c518afb862b8e8bee39c73ee71c3162f8c54e430c618c5328314628c318a9c8ca196⟩
]
def nodesBlock53 : Array Node := #[
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xaaaafafaaaaafafa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe999f744185cfb9f53cf7dcf3dc22664da9b461c281d830c61bd51b430c61a6634030c6199419430e1745b85d16df53cf7d4f3d333cb4ccf10c89917dd17c61bd5186f55c742e85ee39c73cf7d4e393338e4cd2d1f738e4f09e061994186658628c5⟩,
  ⟨11,6,[0xaaaa0a0aaaaa0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c37376644c8bcf7dc644c8a6633a64461c281d830c61bd51b430c61a6634030c6199432830dc742e85ee39c73cf744e393338e4ccf1cee99171c64461994186659e2c2e7990b9f53cf99cf3d333844cce11f71917dc64461994186650628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccfcfcccccfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf4fe998c8c47376644c8bcf7dc644c8a6633a6461745b85d16de7cea79efa9c2266708998c8bee322fb8ca42e6d8650ca3f579e650ca266340650c8994194328618c318b0a4770c518af3df78c518a9c9390c518a645c70c54e431462a723c431462996⟩,
  ⟨11,6,[0xf0f00000f0f0, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x13342e524999f445d7e4fa1c226670899861c281d830c61a6634030c6199432830c62c291dc31462a724e431462b8e71c314618c518a659e7c2e7b4f3de7a664fe999f73cf7aa30c6d0c379e315438c57d50ce173ea708999c2266322644ca0c332830dc70c571c315c1bcf⟩,
  ⟨11,7,[0xf0f00000f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3cf8b6f3e2a42e85d1522dbda79f0b9e7a6689e99a25c2e85d12e27a924cd0b93326681099a003cf79f0020427f4ccf3d333ee85cfba2fbc88bf17e1742e7dcf21f73ca72efa1f738c7dcf29e7bcf7dce11c24674cc99a33b84708fb93326618725061c2885d0a21436d1d830e170c3186f3c61bd56acf55eabcf1b430d9f8c318723c61bb84cc999dc32434030d330c3186c0c619947dc650ca2db32830df70c318b0f862c2985d0a614c3e1dc316170c518aac862bef79ef3df7a8a7de315e78c518a99862a724aa9c9392664e4316478c518afb862b8e8bee39c73ee71c3162f8c54e430c618c5328314628c318a9c8ca19678b0ba173cc8b716de642e85cf162dc5b90ae31f53cd79ef3de2384708f2d33266796e11c23c44cc999e53ca322f35f7191792650ca2fb18630dcb194328f24618c372ae39c721018a315c9b8e71c6cc628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xafafaaaaafafaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1f542e866fa93342e524999333ea4fe998c8c37376644c8bee7dc644c8a664da64461c281d830c61bd51b430c61a6634030c6199419430e1f42e87d0b9e7bcf7d4f29333cb4ccf11f71917dc644619941866520142e87d009f54027d4a1d334024cd2d5f71917dc64461994186650628c5⟩,
  ⟨11,6,[0xa0a0aaaaa0a0aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7d4644c8a664da64461c281d830c61bd57aa30c61a6634030c6199419430e0142e87d009eebcf7d4f3d334024ccf1e01191806644619941866521f42e87d0b9f53cf7d4f3d334004cd001f719188264461994186650628c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xcfcfcccccfcfcccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1e7c2e7b4f3d3342e524999333cf7a4998c8c37376644c8bcf7d4644c8a664da645e2c2e7990b9e7bea79efaa00266800998c8c37322fb9eac2e7b6f55e7bd51b4369eaa667b0998c8bf7322f54618c318b0a4770c518af3df78c518a9c9390c518a6453c0c54e431462a724e431462a72⟩,
  ⟨11,5,[0x3333333303030000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1333cf7a4998c8bcf7d4644c8a664da64461bce79e30c61a6634030c6199419430c62bcf7de31462a724e4314629914f0314618c518a65a173cf866f3e0026680099a1b9917dc645ea8c3804316010c5⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff0f0f0000],hints 0x7d516de7bda85cf3ded45b7b4faa173ea4cd13d3340085d0020044f80099a172664cd045334007d4faa00411800999f52663230b8c8c3792b0de1bc2e7dc6463b191322fa8c8c5f7b4fa22fbea7d4645ed191322e10c8bb74cc999dbb844da64533191186e7861bd585cf55eabcc7aa30e170c3186f6861bd57d4f55eabda7aa30df50c318734c61bb84cc999dc32534030d330c31866446199486e650ca19119430e1b8c318b0f862c0285d00a0143e804316170c518afa862bef7b4fbdf7bea7de315ed0c518a99862a724ac9c9392664e4316698c518b10462b8e322645c74414f0314c88c54e430c618c5328314628c318a9c8ca196⟩,
  ⟨11,6,[0xf0f0f0f0, 0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x999f54004cd175f5437708999c2266186f55ea8c3186998d00c3186650ca0c318afbdf78c518a9c9390c518ae39c70c51863146299679ef3e0026680099a2fc377aa30dea8c3804316010c57d50cdf542e708999c2266322644ca0c332830dc70c571c31642c2e⟩,
  ⟨11,7,[0xf0f00000f0f0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3ea8b6fa9e542e85d28e2dc337d50b9f526689e99a25c2e85d12e27a924cd0b93326679499a003ea7d50024fc004ccfa93319185c6461bba086f0de171bb32328cc8bca72efa1e53ea7d4645e5191322e10c8bb74cc999dbb844da6453319118728c61c2885d0a2143701d830e170c3186f2861bd57d4f55eab487aa30df50c318727c61bb84cc999dc32634030d330c31866446199486e650ca19119430e1b8c318b0f862c2985d0a614c3e1dc316170c518afa862bef544fbdf7bea7de315e50c518a99862a724ae9c9392664e43164f8c518b10462b8e322645c74414f0314c88c54e430c618c5328314628c318a9c8ca19678af29e2bcc85d0b9e63ca73ef2a1742e794f29e7bcd7d4f3de2400800f2d33266797002003ca4cc99a42bca7dcf34c8991792f55eabca18630dce3d57aaf28618c373700a013ca18a315cd402804f28628c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaa00aa00fa00fa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000],hints 0x1f53d27d4f4861bd51b430c6199432830d393d24fa9c93938e71c9c8619941866593327f7d499933384708998619a0186998628c54cc9c9f53d27d4f49dbbb732830cca0c371c9c9c7272708999c2266⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xaaaaaaaafafafafa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11330c37aa368618c34cc680618c332865061bea79efa9e7a6674699a49c4186f1061b8c37aa30deab8e79efbdc726671c999f7c4171ce3a1b8c332830ccb0c518afa9e7bea79ee11333844ccfb9f719418665061c2e85ce3a1f43d⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffff0a0a],hints 0x1c22664cce11f53cf7d4f3dc2266708998ca0c318665061a6634030c6199432830c628c57dee393338e4ccfbd43b8e71ca1c61994186659f53cf7d4f3dc2266708998c899132830cca0c371ca1dc7287⟩,
  ⟨11,5,[0xf0f0f0f0, 0x55550000f5f50000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c226670899861a6634030c6199432830c62a724e431462b8e71c314618c518a659e7a667a4999e7bea7d4f3dea8c37aa30de78c57de315c2266708998c899132830cca0c371c315c70c57d4f3df53cf⟩
]
def nodesBlock54 : Array Node := #[
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaa0a0a0a0a, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11330c37aa368618c34cc680618c332865061b8e79efbdc726671c999f7c4171ce3a1b8c332830ccb3a679ee95e7a66708999c244186f1061b8c332830cca0c518afa9e7bea79ee11333844cc644c899418665061c2f71d0ba1f42e⟩,
  ⟨11,5,[0xaaaaaaaaaaaaaaaa, 0xcccc0000fcfc0000, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x322998ce991708999c22663230dcc8c37328998d0194322650650ca18630de7a667a4999e79917d464619bcf7d4651e799418a9c9390c518a645c70c54e431462a723c43146299618af3df78c5⟩,
  ⟨11,5,[0xcccc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x322998ce991708999c2266322fb8c8c37328998d0194322650650ca7aa65062a724e43146299171c315390c518a9c8f10c518a659c2266708998c8bea322f3e173cf328f3cca3ea18a9c862a72⟩,
  ⟨11,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x1334084cd001e7bcf8010213fa6679e998c8bea32317de7bcf8befa9f519179e644c8b84322edd3326676ee10ce9914cc646173cf79f16dd5c338b6f3de7c2e7550ba1738470913d3326689ee11c242e4cc999e41913230ba1bbee85c644c8bc886f0dcca3cf328fe1f53ea7f0f3de79947d4650ca4b8328ee133266770c9cd01944cc651e41913226521b994328644653c886e329e63cc186652170c318afa862bef79ef3df7bea7de315e78c518a99862a724b09c9392664e43165c0c518b10462b8e322645c744171c314c88c54e50f9390c585c31462c3e18a9ca172724e4788f10c5328314629e218a9c8ca196⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccc0000fcfc0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c226670899861a6634030c6199432830de7a667a4999e7bea7d4f3dea8c379e30c62a724e431462b8e71c314618c518a65862bcf7de315c2266708998c899132830cca0c37d4f3df53cf71c315c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xcccc0000fcfc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00],hints 0x1c2266708998ca266340651ea994328f5462a724e431462b8e71c314f10c518a659c2266708999e7bea7d4f3c618c3328f5462a7218a9c9c2266708998c8991328f54ca3d571c315c70c57d4f3df53cf⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xccccccccfcfcfcfc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11333cf75cf3dd6b844cce113344786f11e1b9947d4f3cca1944cc680ca4473286521b8c3186315e7bef18a3153927218a315c738e18a9c8628c54e4788628c532cfa9e7bea79ee11333844cc644c8c2e85c651e644471c315c70c5⟩,
  ⟨11,5,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffccffccff0cff0c, 0xffff0000ffff0000],hints 0x1333ea4fe999f53d27d4f49c2266708998ca3d17a4650618c3340651ec194328f6062bd27de315330c518afbc62b8e71c314f10c518a659f53d27d4f49c2266708999dbbb7328f60ca3d871c315c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccc0c0c0c0c, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x26679e9fd333ea79efa9e7b844cce11331947d4f3cca1944cc680ca4473286521bbcf7d4f3df54934ccec13344786f11e1b8c3186315e7bef18a3153927218a315c738e18a788628c532c9c8628c54e4fa9e7bea79ee11333844ccfb9f73cc3290ba3e42e71c315c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff0000fffff0f0],hints 0x3cf79e999c23844cc999f54004cd0de2fc5f86efaa2fbea86ee11333844cc30cca19418630deabd518630d331a018630cca194186315c738e18a315f7bef18a3153927218a315c738e18a30c628c532d0ba173ea8b7169c2266708999f73ee32830cca0c371c315c70c5⟩,
  ⟨11,6,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff00000f0f0000, 0xffff0000ffff0000],hints 0x3cf79e999f54004cc99a004004ccfaa2fbea86f0de2fc5f86ee11333844cc30deabd518630deabd518630d331a018630cca194186315f7bef18a3160140218a3153927218a315c738e18a30c628c532d0cdf542e8b70b9c2266708998c899132830cca0c371c315c70c5⟩,
  ⟨11,7,[0xf0f0f0f0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000],hints 0x92699a04266927001e7bcf9270020427f926999e7a667410ddf53ea79117de7bcf71b17df53ea7910dde7bcf9270ddc238479114533266927145c23847910dd332666c030de78c36b0f55f53d5696f55e78da68230df50c392630e498c3926ee133266926ee1941a092630d330c379030e238c35e66521b9945bc6522399479030e1b8c3566315f50c5546fbde7bcf51cfbdf53ef4ee315e78c5926315330c59269c92ca729269c933272926316498c5790316208c53f6e3a1bb8e398e3a20b8e7903161b8c53529c8618c332a314ca0c52f8314618c528c9c8ca1967670b9f53ea79916de7bcf76516df53ea7990b9e7bcf9270b9c238492b13d3326692713dc23847990b933266790f15e299192b0ba1b9917630b8ca194798bf4618c375eeb0ca1947990b8618c37510b9c738e7990f8628c57490f9c738e7990b8628c5⟩,
  ⟨11,8,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x78af3e2dbcf78b1521742e78b1522dbda78af3e173cf78c99a27a6678d12e1742e79b12e27a9279a99a1726678899a04266789001e7bcf7890020427f788999e7a6678a6461719178b0ddda43778b0de171bb78a645e2991742645f5191732fb9e7bcf724fb9f53ee70c645e7991788645c2191788edd33266788eddc226d7886453319178a30de28c378b0a21742878b0a1bd8ec78a30e170c36c230de78c36b2f55f53d5698f55e78da68430df50c378830de20c3788ee133266788ee1959a078830d330c360a30cc88c35e8651f71945d2650c88ca58430df70c378a3161f0c578b0a61742978b0a61f0ee78a316170c5568315f50c554afbde7bcf528fbdf53ef4f2315e78c5788315330c57889c92d2727889c933272788315e20c543e315f70c53f8e38c89913aee39f7278378314c88c53549c8618c332e314ca0c52fa314618c528e9c8ca196⟩
]
def nodesGet (i : Nat) : Option Node :=
  if i < 432 then
    if i < 208 then
      if i < 96 then
        if i < 48 then
          if i < 16 then
            nodesBlock0[(i - 0)]?
          else
            if i < 32 then
              nodesBlock1[(i - 16)]?
            else
              nodesBlock2[(i - 32)]?
        else
          if i < 64 then
            nodesBlock3[(i - 48)]?
          else
            if i < 80 then
              nodesBlock4[(i - 64)]?
            else
              nodesBlock5[(i - 80)]?
      else
        if i < 144 then
          if i < 112 then
            nodesBlock6[(i - 96)]?
          else
            if i < 128 then
              nodesBlock7[(i - 112)]?
            else
              nodesBlock8[(i - 128)]?
        else
          if i < 176 then
            if i < 160 then
              nodesBlock9[(i - 144)]?
            else
              nodesBlock10[(i - 160)]?
          else
            if i < 192 then
              nodesBlock11[(i - 176)]?
            else
              nodesBlock12[(i - 192)]?
    else
      if i < 320 then
        if i < 256 then
          if i < 224 then
            nodesBlock13[(i - 208)]?
          else
            if i < 240 then
              nodesBlock14[(i - 224)]?
            else
              nodesBlock15[(i - 240)]?
        else
          if i < 288 then
            if i < 272 then
              nodesBlock16[(i - 256)]?
            else
              nodesBlock17[(i - 272)]?
          else
            if i < 304 then
              nodesBlock18[(i - 288)]?
            else
              nodesBlock19[(i - 304)]?
      else
        if i < 368 then
          if i < 336 then
            nodesBlock20[(i - 320)]?
          else
            if i < 352 then
              nodesBlock21[(i - 336)]?
            else
              nodesBlock22[(i - 352)]?
        else
          if i < 400 then
            if i < 384 then
              nodesBlock23[(i - 368)]?
            else
              nodesBlock24[(i - 384)]?
          else
            if i < 416 then
              nodesBlock25[(i - 400)]?
            else
              nodesBlock26[(i - 416)]?
  else
    if i < 656 then
      if i < 544 then
        if i < 480 then
          if i < 448 then
            nodesBlock27[(i - 432)]?
          else
            if i < 464 then
              nodesBlock28[(i - 448)]?
            else
              nodesBlock29[(i - 464)]?
        else
          if i < 512 then
            if i < 496 then
              nodesBlock30[(i - 480)]?
            else
              nodesBlock31[(i - 496)]?
          else
            if i < 528 then
              nodesBlock32[(i - 512)]?
            else
              nodesBlock33[(i - 528)]?
      else
        if i < 592 then
          if i < 560 then
            nodesBlock34[(i - 544)]?
          else
            if i < 576 then
              nodesBlock35[(i - 560)]?
            else
              nodesBlock36[(i - 576)]?
        else
          if i < 624 then
            if i < 608 then
              nodesBlock37[(i - 592)]?
            else
              nodesBlock38[(i - 608)]?
          else
            if i < 640 then
              nodesBlock39[(i - 624)]?
            else
              nodesBlock40[(i - 640)]?
    else
      if i < 768 then
        if i < 704 then
          if i < 672 then
            nodesBlock41[(i - 656)]?
          else
            if i < 688 then
              nodesBlock42[(i - 672)]?
            else
              nodesBlock43[(i - 688)]?
        else
          if i < 736 then
            if i < 720 then
              nodesBlock44[(i - 704)]?
            else
              nodesBlock45[(i - 720)]?
          else
            if i < 752 then
              nodesBlock46[(i - 736)]?
            else
              nodesBlock47[(i - 752)]?
      else
        if i < 816 then
          if i < 784 then
            nodesBlock48[(i - 768)]?
          else
            if i < 800 then
              nodesBlock49[(i - 784)]?
            else
              nodesBlock50[(i - 800)]?
        else
          if i < 848 then
            if i < 832 then
              nodesBlock51[(i - 816)]?
            else
              nodesBlock52[(i - 832)]?
          else
            if i < 864 then
              nodesBlock53[(i - 848)]?
            else
              nodesBlock54[(i - 864)]?
def fastViews : Fast.Table View := ⟨12,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨877,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 12 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_64 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_80 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_160 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 160 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_176 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 176 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_192 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 192 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_208 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 208 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_224 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 224 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_240 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 240 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_256 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 256 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_272 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 272 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_288 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 288 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_304 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 304 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_320 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 320 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_336 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 336 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_352 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 352 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_368 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 368 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_384 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 384 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_400 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 400 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_416 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 416 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_432 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 432 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_448 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 448 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_464 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 464 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_480 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 480 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_496 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 496 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_512 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 512 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_528 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 528 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_544 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 544 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_560 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 560 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_576 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 576 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_592 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 592 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_608 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 608 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_624 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 624 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_640 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 640 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_656 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 656 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_672 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 672 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_688 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 688 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_704 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 704 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_720 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 720 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_736 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 736 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_752 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 752 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_768 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 768 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_784 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 784 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_800 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 800 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_816 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 816 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_832 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 832 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_848 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 848 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_864 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 864 13 = true := by decide +kernel
theorem mergeNodes_1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 checkNodes_0 checkNodes_16
theorem mergeNodes_2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mergeNodes_1 checkNodes_32
theorem mergeNodes_3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mergeNodes_2 checkNodes_48
theorem mergeNodes_4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mergeNodes_3 checkNodes_64
theorem mergeNodes_5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mergeNodes_4 checkNodes_80
theorem mergeNodes_6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mergeNodes_5 checkNodes_96
theorem mergeNodes_7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mergeNodes_6 checkNodes_112
theorem mergeNodes_8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 16 mergeNodes_7 checkNodes_128
theorem mergeNodes_9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 160 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 16 mergeNodes_8 checkNodes_144
theorem mergeNodes_10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 176 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 160 16 mergeNodes_9 checkNodes_160
theorem mergeNodes_11 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 192 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 176 16 mergeNodes_10 checkNodes_176
theorem mergeNodes_12 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 208 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 192 16 mergeNodes_11 checkNodes_192
theorem mergeNodes_13 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 224 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 208 16 mergeNodes_12 checkNodes_208
theorem mergeNodes_14 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 240 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 224 16 mergeNodes_13 checkNodes_224
theorem mergeNodes_15 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 256 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 240 16 mergeNodes_14 checkNodes_240
theorem mergeNodes_16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 272 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 256 16 mergeNodes_15 checkNodes_256
theorem mergeNodes_17 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 288 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 272 16 mergeNodes_16 checkNodes_272
theorem mergeNodes_18 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 304 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 288 16 mergeNodes_17 checkNodes_288
theorem mergeNodes_19 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 320 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 304 16 mergeNodes_18 checkNodes_304
theorem mergeNodes_20 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 336 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 320 16 mergeNodes_19 checkNodes_320
theorem mergeNodes_21 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 352 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 336 16 mergeNodes_20 checkNodes_336
theorem mergeNodes_22 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 368 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 352 16 mergeNodes_21 checkNodes_352
theorem mergeNodes_23 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 384 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 368 16 mergeNodes_22 checkNodes_368
theorem mergeNodes_24 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 400 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 384 16 mergeNodes_23 checkNodes_384
theorem mergeNodes_25 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 416 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 400 16 mergeNodes_24 checkNodes_400
theorem mergeNodes_26 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 432 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 416 16 mergeNodes_25 checkNodes_416
theorem mergeNodes_27 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 448 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 432 16 mergeNodes_26 checkNodes_432
theorem mergeNodes_28 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 464 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 448 16 mergeNodes_27 checkNodes_448
theorem mergeNodes_29 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 480 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 464 16 mergeNodes_28 checkNodes_464
theorem mergeNodes_30 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 496 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 480 16 mergeNodes_29 checkNodes_480
theorem mergeNodes_31 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 512 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 496 16 mergeNodes_30 checkNodes_496
theorem mergeNodes_32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 528 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 512 16 mergeNodes_31 checkNodes_512
theorem mergeNodes_33 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 544 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 528 16 mergeNodes_32 checkNodes_528
theorem mergeNodes_34 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 560 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 544 16 mergeNodes_33 checkNodes_544
theorem mergeNodes_35 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 576 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 560 16 mergeNodes_34 checkNodes_560
theorem mergeNodes_36 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 592 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 576 16 mergeNodes_35 checkNodes_576
theorem mergeNodes_37 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 608 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 592 16 mergeNodes_36 checkNodes_592
theorem mergeNodes_38 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 624 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 608 16 mergeNodes_37 checkNodes_608
theorem mergeNodes_39 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 640 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 624 16 mergeNodes_38 checkNodes_624
theorem mergeNodes_40 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 656 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 640 16 mergeNodes_39 checkNodes_640
theorem mergeNodes_41 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 672 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 656 16 mergeNodes_40 checkNodes_656
theorem mergeNodes_42 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 688 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 672 16 mergeNodes_41 checkNodes_672
theorem mergeNodes_43 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 704 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 688 16 mergeNodes_42 checkNodes_688
theorem mergeNodes_44 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 720 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 704 16 mergeNodes_43 checkNodes_704
theorem mergeNodes_45 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 736 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 720 16 mergeNodes_44 checkNodes_720
theorem mergeNodes_46 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 752 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 736 16 mergeNodes_45 checkNodes_736
theorem mergeNodes_47 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 768 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 752 16 mergeNodes_46 checkNodes_752
theorem mergeNodes_48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 784 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 768 16 mergeNodes_47 checkNodes_768
theorem mergeNodes_49 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 800 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 784 16 mergeNodes_48 checkNodes_784
theorem mergeNodes_50 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 816 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 800 16 mergeNodes_49 checkNodes_800
theorem mergeNodes_51 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 832 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 816 16 mergeNodes_50 checkNodes_816
theorem mergeNodes_52 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 848 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 832 16 mergeNodes_51 checkNodes_832
theorem mergeNodes_53 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 864 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 848 16 mergeNodes_52 checkNodes_848
theorem mergeNodes_54 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 877 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 864 13 mergeNodes_53 checkNodes_864
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 877 = true := mergeNodes_54
def rootViewIdx : Nat := 11

end SignedProjection

abbrev W64 := BitVec 64

def pt64 (m : ℕ) : X := fun i : Fin 7 =>
  match i.val with
  | 0 => m.testBit 0
  | 1 => m.testBit 1
  | 2 => true
  | 3 => m.testBit 2
  | 4 => m.testBit 3
  | 5 => m.testBit 4
  | _ => m.testBit 5

def proj64 (f : F) : W64 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 64 => f (pt64 m.val))).cast
    List.length_ofFn

theorem proj64_getLsbD (f : F) (m : ℕ) :
    (proj64 f).getLsbD m = if m < 64 then f (pt64 m) else false := by
  simp only [proj64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 64 <;> simp [hm]

def norm64 (w : W64) : W64 := if w[0] then ~~~w else w

theorem norm64_not (w : W64) : norm64 (~~~w) = norm64 w := by
  unfold norm64
  cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm64_const (b : Bool) : norm64 (proj64 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm64_zero : norm64 0 = 0 := by decide
theorem norm64_allOnes : norm64 (BitVec.allOnes 64) = 0 := by decide

theorem signedOps64_zero_bit (a b z : W64) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj64_not (f : F) : proj64 (fun x => !f x) = ~~~(proj64 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm]

theorem proj64_and (a b : F) : proj64 (comb true a b) = proj64 a &&& proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

theorem proj64_or (a b : F) : proj64 (comb false a b) = proj64 a ||| proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

def Holds64 (S : Finset W64) (w : W64) : Prop :=
  norm64 w = 0 ∨ norm64 w ∈ S

theorem holds64_comb (S : Finset W64) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds64 S (proj64 a)) (hb : Holds64 S (proj64 b)) :
    Holds64 S (proj64 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds64 (insert z S) (proj64 (comb t a b)) := by
  have h64 : ∀ (x y : W64) (hx : norm64 x = 0 ∨ norm64 x ∈ S) (hy : norm64 y = 0 ∨ norm64 y ∈ S),
      (norm64 (if t then x &&& y else x ||| y) = 0 ∨ norm64 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm64 (if t then x &&& y else x ||| y) = 0 ∨
        norm64 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W64, norm64 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm64 at hu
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
          rw [show (0 : W64) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W64) &&& y = 0 from BitVec.zero_and]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (BitVec.allOnes 64 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm64_allOnes
        · change norm64 (BitVec.allOnes 64 &&& y) = 0 ∨ norm64 (BitVec.allOnes 64 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W64) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W64) = 0 from BitVec.and_zero]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (x ||| BitVec.allOnes 64) = 0
          rw [BitVec.or_allOnes]; exact norm64_allOnes
        · change norm64 (x &&& BitVec.allOnes 64) = 0 ∨ norm64 (x &&& BitVec.allOnes 64) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm64 x ∨ x = ~~~(norm64 x) := by
      unfold norm64; cases h : x[0] <;> simp
    have ey : y = norm64 y ∨ y = ~~~(norm64 y) := by
      unfold norm64; cases h : y[0] <;> simp
    generalize hu_eq : norm64 x = u at hxm ex
    generalize hv_eq : norm64 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm64_not, norm64_zero, norm64_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm64, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W64) (hz : z ∈ SignedProjection.signedOps u v) : norm64 z = z := by
        unfold norm64; simp [signedOps64_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W64) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm64 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm64 (if t then x &&& y else x ||| y) = 0 ∨
            norm64 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj64 (comb t a b) = if t then proj64 a &&& proj64 b else proj64 a ||| proj64 b := by
    cases t
    · exact proj64_or a b
    · exact proj64_and a b
  rw [hc]
  exact h64 (proj64 a) (proj64 b) ha hb

theorem holds64_of_av {s : Set F} {S : Finset W64} (hS : ∀ g ∈ s, Holds64 S (proj64 g))
    {f : F} (hf : Av s f) : Holds64 S (proj64 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm64_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj64_not]; simpa [Holds64, norm64_not] using hS u hu

theorem prog_to_build64 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W64, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds64 S (proj64 g)) →
      norm64 (proj64 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds64_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds64_of_av hS ha
    have hhb := holds64_of_av hS hb
    rcases holds64_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps64_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars64 : List W64 :=
  [0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64,
   0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64]

def f1 : F := rs 2 true target

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1_norm : norm64 (proj64 f1) = 0xfefcfaf8eeeceac8#64 := by decide +kernel

def rootMatches64 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfefcfaf8eeeceac8#64 : W64) &&
      SignedProjection.vk v == 8 &&
      (SignedProjection.vs v).toFinset == vars64.toFinset

theorem no_f1_8 : ¬ CoreSigned.build SignedProjection.signedOps (0xfefcfaf8eeeceac8#64 : W64) 8 vars64.toFinset := by
  have shape : rootMatches64 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches64, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches64, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low9_f1 : Low 9 f1 := by
  intro k p
  by_contra hlt
  have hk : k ≤ 8 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f1)) k vars64.toFinset := by
    apply prog_to_build64 p vars64.toFinset
    · intro u hu
      simp only [vars64, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [f1_norm]; decide
  rw [f1_norm] at hb
  exact no_f1_8 (SignedProjection.pad_build hk hb)

theorem nsmp1 : ¬ Smp 2 true target :=
  good_at (i := 2) (c := true) (f := target) 10 0 3 (by decide +kernel)

theorem low10_target : Low 10 target :=
  one 2 true nsmp1 low9_f1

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


theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 11 ≤ t := by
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
  have h10 := low10_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_95277__k11_aux

theorem PEqualNP.Outside.V_meta_95277__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6755283984200976839896934824258385783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6755283984200976839896934824258385783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95277__k11_aux.upper, PEqualNP.Outside.V_meta_95277__k11_aux.lower⟩
