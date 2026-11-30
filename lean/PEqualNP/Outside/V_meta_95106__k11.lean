import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95106__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (23038614059762742757125590073443571551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [7, 9]⟩,
    ⟨.and, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [2, 13]⟩,
    ⟨.and, [0, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [16]⟩], 17⟩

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
  57,
  61
]
def labelsBlock1 : Array Nat := #[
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
  121,
  125
]
def labelsBlock2 : Array Nat := #[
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
  185,
  189
]
def labelsBlock3 : Array Nat := #[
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
  249,
  253
]
def labelsBlock4 : Array Nat := #[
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
  313,
  317
]
def labelsBlock5 : Array Nat := #[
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
  377,
  381
]
def labelsBlock6 : Array Nat := #[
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
  441,
  445
]
def labelsBlock7 : Array Nat := #[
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
  505,
  509
]
def labelsBlock8 : Array Nat := #[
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
  569,
  573
]
def labelsBlock9 : Array Nat := #[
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
  633,
  637
]
def labelsBlock10 : Array Nat := #[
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
  697,
  701
]
def labelsBlock11 : Array Nat := #[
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
  761,
  765
]
def labelsBlock12 : Array Nat := #[
  769,
  773,
  777,
  781,
  785,
  789,
  793,
  797,
  801,
  805,
  809,
  813,
  817,
  821,
  825,
  829
]
def labelsBlock13 : Array Nat := #[
  833,
  837,
  841,
  845,
  849,
  853,
  857,
  861,
  865,
  869,
  873,
  877,
  881,
  885,
  889,
  893
]
def labelsBlock14 : Array Nat := #[
  897,
  901,
  905,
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
  957
]
def labelsBlock15 : Array Nat := #[
  961,
  965,
  969,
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
  1021
]
def labelsBlock16 : Array Nat := #[
  1025,
  1029,
  1033,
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
  1085
]
def labelsBlock17 : Array Nat := #[
  1089,
  1093,
  1097,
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
  1149
]
def labelsBlock18 : Array Nat := #[
  1153,
  1157,
  1161,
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
  1213
]
def labelsBlock19 : Array Nat := #[
  1217,
  1221,
  1225,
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
  1277
]
def labelsBlock20 : Array Nat := #[
  1281,
  1285,
  1289,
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
  1341
]
def labelsBlock21 : Array Nat := #[
  1345,
  1349,
  1353,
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
  1405
]
def labelsBlock22 : Array Nat := #[
  1409,
  1413,
  1417,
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
  1469
]
def labelsBlock23 : Array Nat := #[
  1473,
  1477,
  1481,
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
  1533
]
def labelsBlock24 : Array Nat := #[
  1537,
  1541,
  1545,
  1549,
  1553,
  1557,
  1561,
  1565,
  1569,
  1573,
  1577,
  1581,
  1585,
  1589,
  1593,
  1597
]
def labelsBlock25 : Array Nat := #[
  1601,
  1605,
  1609,
  1613,
  1617,
  1621,
  1625,
  1629,
  1633,
  1637,
  1641,
  1645,
  1649,
  1653,
  1657,
  1661
]
def labelsBlock26 : Array Nat := #[
  1665,
  1669,
  1673,
  1677,
  1681,
  1685,
  1689,
  1693,
  1697,
  1701,
  1705,
  1709,
  1713,
  1717,
  1721,
  1725
]
def labelsBlock27 : Array Nat := #[
  1729,
  1733,
  1737,
  1741,
  1745,
  1749,
  1753,
  1757,
  1761,
  1765,
  1769,
  1773,
  1777,
  1781,
  1785,
  1789
]
def labelsBlock28 : Array Nat := #[
  1793,
  1797,
  1801,
  1804,
  1805,
  1808,
  1809,
  1812,
  1813,
  1816,
  1817,
  1821,
  1824,
  1825,
  1828,
  1829
]
def labelsBlock29 : Array Nat := #[
  1832,
  1833,
  1836,
  1837,
  1840,
  1841,
  1844,
  1845,
  1849,
  1853,
  1857,
  1861,
  1864,
  1865,
  1868,
  1869
]
def labelsBlock30 : Array Nat := #[
  1872,
  1873,
  1876,
  1877,
  1881,
  1885,
  1889,
  1893,
  1897,
  1901,
  1905,
  1909,
  1913,
  1917,
  1921,
  1925
]
def labelsBlock31 : Array Nat := #[
  1928,
  1929,
  1932,
  1933,
  1936,
  1937,
  1940,
  1941,
  1944,
  1945,
  1949,
  1953,
  1957,
  1961,
  1965,
  1969
]
def labelsBlock32 : Array Nat := #[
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
  2029,
  2033
]
def labelsBlock33 : Array Nat := #[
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
  2093,
  2097
]
def labelsBlock34 : Array Nat := #[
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
  2157,
  2161
]
def labelsBlock35 : Array Nat := #[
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
  2221,
  2225
]
def labelsBlock36 : Array Nat := #[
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
  2285,
  2289
]
def labelsBlock37 : Array Nat := #[
  2293,
  2297,
  2301,
  2305,
  2309,
  2313,
  2317,
  2321,
  2325,
  2329,
  2333,
  2337,
  2341,
  2345,
  2349,
  2353
]
def labelsBlock38 : Array Nat := #[
  2357,
  2361,
  2365,
  2369,
  2373,
  2377,
  2381,
  2385,
  2389,
  2393,
  2397,
  2401,
  2405,
  2409,
  2413,
  2417
]
def labelsBlock39 : Array Nat := #[
  2421,
  2425,
  2429,
  2433,
  2437,
  2441,
  2445,
  2449,
  2453,
  2457,
  2461,
  2465,
  2469,
  2473,
  2477,
  2481
]
def labelsBlock40 : Array Nat := #[
  2485,
  2489,
  2493,
  2497,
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
  2541,
  2545
]
def labelsBlock41 : Array Nat := #[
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
  2605,
  2609
]
def labelsBlock42 : Array Nat := #[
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
  2669,
  2673
]
def labelsBlock43 : Array Nat := #[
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
  2733,
  2737
]
def labelsBlock44 : Array Nat := #[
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
  2797,
  2801
]
def labelsBlock45 : Array Nat := #[
  2805,
  2809,
  2813,
  2817,
  2821,
  2825,
  2829,
  2833,
  2837,
  2841,
  2845,
  2849,
  2853,
  2857,
  2861,
  2865
]
def labelsBlock46 : Array Nat := #[
  2869,
  2873,
  2877,
  2881,
  2885,
  2889,
  2893,
  2897,
  2901,
  2905,
  2909,
  2913,
  2917,
  2921,
  2925,
  2929
]
def labelsBlock47 : Array Nat := #[
  2933,
  2937,
  2941,
  2945,
  2949,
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
  2993
]
def labelsBlock48 : Array Nat := #[
  2997,
  3001,
  3005,
  3009,
  3013,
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
  3057
]
def labelsBlock49 : Array Nat := #[
  3061,
  3065,
  3069,
  3073,
  3077,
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
  3121
]
def labelsBlock50 : Array Nat := #[
  3125,
  3129,
  3133,
  3137,
  3141,
  3145,
  3149,
  3153,
  3157,
  3161,
  3165,
  3169,
  3173,
  3177,
  3596,
  3600
]
def labelsBlock51 : Array Nat := #[
  3608,
  3620,
  3624,
  3628,
  3632,
  3636,
  3656,
  3660,
  3664,
  3668,
  3720,
  3724,
  3728,
  3732,
  3736,
  3748
]
def labelsBlock52 : Array Nat := #[
  3752,
  3760,
  3864,
  3884,
  3892,
  3916,
  3924,
  3980,
  3992,
  4098,
  4102,
  4106,
  4110,
  4114,
  4118,
  4122
]
def labelsBlock53 : Array Nat := #[
  4126,
  4130,
  5644,
  5648,
  5656,
  5672,
  5676,
  5680,
  5704,
  5708,
  5712,
  5716,
  5728,
  5736,
  5744,
  5768
]
def labelsBlock54 : Array Nat := #[
  5772,
  5776,
  5784,
  5800,
  5828,
  5832,
  5836,
  5912,
  5932,
  5964,
  5972,
  5992,
  6028,
  6036,
  6040,
  6400
]
def labelsBlock55 : Array Nat := #[
  6404,
  6420,
  6432,
  6436,
  6440,
  6444,
  6448,
  6452,
  6464,
  6468,
  6476,
  6480,
  6484,
  6492,
  6496,
  6512
]
def labelsBlock56 : Array Nat := #[
  6532,
  6548,
  6560,
  6564,
  6596,
  6612,
  6624,
  6924,
  6956,
  6988,
  6996,
  7016,
  7024,
  7052,
  7080,
  7124
]
def labelsBlock57 : Array Nat := #[
  7444,
  7476,
  7508,
  7536,
  7704,
  7784,
  7792,
  7820,
  7828,
  7832,
  7848,
  7884,
  9996,
  10004,
  10008,
  10020
]
def labelsBlock58 : Array Nat := #[
  10024,
  10028,
  10060,
  10068,
  10124,
  10128,
  10132,
  10136,
  10148,
  10152,
  10160,
  10164,
  10192,
  10196,
  11020,
  11044
]
def labelsBlock59 : Array Nat := #[
  11052,
  11056,
  11084,
  11112,
  11144,
  11148,
  11156,
  11160,
  11172,
  11176,
  11212,
  11240,
  11820,
  11888,
  11928,
  11944
]
def labelsBlock60 : Array Nat := #[
  11948,
  11952,
  11956,
  11984,
  11988,
  12184,
  12212,
  12244,
  13848,
  13928,
  13976,
  13992,
  14000,
  14024,
  14028,
  14032
]
def labelsBlock61 : Array Nat := #[
  14036,
  14048,
  14056,
  14064,
  14232,
  14292,
  14312,
  14676,
  14704,
  14756,
  14768,
  14788,
  14800,
  14804,
  14816,
  14832
]
def labelsBlock62 : Array Nat := #[
  15308,
  15336,
  15764,
  15796,
  15828,
  15856,
  16112,
  4325386,
  4325402,
  4325410,
  4329502,
  4390922,
  4390930,
  4390934,
  4390938,
  4399114
]
def labelsBlock63 : Array Nat := #[
  4399130,
  4456466,
  4456470,
  4468754,
  4468758,
  5373962,
  5373978,
  5439498,
  5439506,
  5439510,
  5439514,
  5447690,
  5447706,
  5505042,
  5505046,
  5517330
]
def labelsBlock64 : Array Nat := #[
  5517334,
  6422554,
  6422562,
  6488074,
  6488082,
  6488086,
  6488090,
  6496266,
  6496282,
  6553618,
  6553622,
  6565906,
  6565910,
  7471130,
  7475230,
  7536650
]
def labelsBlock65 : Array Nat := #[
  7536658,
  7536662,
  7536666,
  7544842,
  7544858,
  7602194,
  7602198,
  7614482,
  7614486,
  4430364698,
  5503057930,
  5503057946,
  5570232338,
  5570232342,
  5637406742,
  5650001942
]
def labelsBlock66 : Array Nat := #[
  5707603994,
  5707673618,
  5707673622,
  5715984410,
  5719064602,
  5720113178,
  5720244242,
  5720244246,
  5723324434,
  5723324438,
  5724373010,
  5724373014,
  6780366870,
  6781345818,
  6781415442,
  6781415446
]
def labelsBlock67 : Array Nat := #[
  6789726234,
  6792806426,
  6792937494,
  6793855002,
  6793986066,
  6793986070,
  6797066258,
  6797066262,
  6798114834,
  6798114838
]
def labelsGet (i : Nat) : Option Nat :=
  if i < 544 then
    if i < 272 then
      if i < 128 then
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
              labelsBlock7[(i - 112)]?
      else
        if i < 192 then
          if i < 160 then
            if i < 144 then
              labelsBlock8[(i - 128)]?
            else
              labelsBlock9[(i - 144)]?
          else
            if i < 176 then
              labelsBlock10[(i - 160)]?
            else
              labelsBlock11[(i - 176)]?
        else
          if i < 224 then
            if i < 208 then
              labelsBlock12[(i - 192)]?
            else
              labelsBlock13[(i - 208)]?
          else
            if i < 240 then
              labelsBlock14[(i - 224)]?
            else
              if i < 256 then
                labelsBlock15[(i - 240)]?
              else
                labelsBlock16[(i - 256)]?
    else
      if i < 400 then
        if i < 336 then
          if i < 304 then
            if i < 288 then
              labelsBlock17[(i - 272)]?
            else
              labelsBlock18[(i - 288)]?
          else
            if i < 320 then
              labelsBlock19[(i - 304)]?
            else
              labelsBlock20[(i - 320)]?
        else
          if i < 368 then
            if i < 352 then
              labelsBlock21[(i - 336)]?
            else
              labelsBlock22[(i - 352)]?
          else
            if i < 384 then
              labelsBlock23[(i - 368)]?
            else
              labelsBlock24[(i - 384)]?
      else
        if i < 464 then
          if i < 432 then
            if i < 416 then
              labelsBlock25[(i - 400)]?
            else
              labelsBlock26[(i - 416)]?
          else
            if i < 448 then
              labelsBlock27[(i - 432)]?
            else
              labelsBlock28[(i - 448)]?
        else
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
    if i < 816 then
      if i < 672 then
        if i < 608 then
          if i < 576 then
            if i < 560 then
              labelsBlock34[(i - 544)]?
            else
              labelsBlock35[(i - 560)]?
          else
            if i < 592 then
              labelsBlock36[(i - 576)]?
            else
              labelsBlock37[(i - 592)]?
        else
          if i < 640 then
            if i < 624 then
              labelsBlock38[(i - 608)]?
            else
              labelsBlock39[(i - 624)]?
          else
            if i < 656 then
              labelsBlock40[(i - 640)]?
            else
              labelsBlock41[(i - 656)]?
      else
        if i < 736 then
          if i < 704 then
            if i < 688 then
              labelsBlock42[(i - 672)]?
            else
              labelsBlock43[(i - 688)]?
          else
            if i < 720 then
              labelsBlock44[(i - 704)]?
            else
              labelsBlock45[(i - 720)]?
        else
          if i < 768 then
            if i < 752 then
              labelsBlock46[(i - 736)]?
            else
              labelsBlock47[(i - 752)]?
          else
            if i < 784 then
              labelsBlock48[(i - 768)]?
            else
              if i < 800 then
                labelsBlock49[(i - 784)]?
              else
                labelsBlock50[(i - 800)]?
    else
      if i < 944 then
        if i < 880 then
          if i < 848 then
            if i < 832 then
              labelsBlock51[(i - 816)]?
            else
              labelsBlock52[(i - 832)]?
          else
            if i < 864 then
              labelsBlock53[(i - 848)]?
            else
              labelsBlock54[(i - 864)]?
        else
          if i < 912 then
            if i < 896 then
              labelsBlock55[(i - 880)]?
            else
              labelsBlock56[(i - 896)]?
          else
            if i < 928 then
              labelsBlock57[(i - 912)]?
            else
              labelsBlock58[(i - 928)]?
      else
        if i < 1008 then
          if i < 976 then
            if i < 960 then
              labelsBlock59[(i - 944)]?
            else
              labelsBlock60[(i - 960)]?
          else
            if i < 992 then
              labelsBlock61[(i - 976)]?
            else
              labelsBlock62[(i - 992)]?
        else
          if i < 1040 then
            if i < 1024 then
              labelsBlock63[(i - 1008)]?
            else
              labelsBlock64[(i - 1024)]?
          else
            if i < 1056 then
              labelsBlock65[(i - 1040)]?
            else
              if i < 1072 then
                labelsBlock66[(i - 1056)]?
              else
                labelsBlock67[(i - 1072)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 11)) % 2048)).getD 0
def viewsBlock0 : Array View := #[
  ⟨0xaaaaaaaaaaaaaaaa,⟨1,by decide⟩,0xaa808880aa808080,[0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000],4,hints 0x71ce19c96f271ce19c96e671ce19c96fc71ce19c976071ce19c96f271ce19c96e671ce19c96fc71ce19c9⟩,
  ⟨0xff00ff00ff00ff00,⟨8,by decide⟩,0xea00c800ea00c000,[0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000],4,hints 0x2df99a335664ccd9a3356e6df99a335664ccd9a335760df99a335664ccd9a3356e6df99a335664ccd9a335⟩,
  ⟨0xf0f0f0f000000000,⟨36,by decide⟩,0xe0c0c08000000000,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],5,hints 0x82e9dd33a777ce9dd33a7794e9dd33a777ce9dd33a7⟩,
  ⟨0xf0f0f0f0,⟨4,by decide⟩,0xe0c0c080,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],5,hints 0x102724e39c9660724e39c96a8724e39c9660724e39c9⟩,
  ⟨0xffffffff00000000,⟨32,by decide⟩,0xeac0c88000000000,[0xaaaaaaaa00000000, 0xcccccccc00000000, 0xf0f0f0f000000000, 0xff00ff0000000000, 0xffff000000000000],6,hints 0x696e9dd33a7748e9dd33a776ae9dd33a7748e9dd33a7794e9dd33a7748e9dd33a776ae9dd33a7748e9dd33a7⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xeac0c080,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],6,hints 0x698724e39c9386724e39c9660724e39c9386724e39c96a8724e39c9386724e39c9660724e39c9386724e39c9⟩,
  ⟨0xcccccccccccccccc,⟨2,by decide⟩,0xc8c0c880c8c0c080,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],6,hints 0x2a4724e19c9660724e19c96a8724e19c9660724e19c9760724e19c9660724e19c96a8724e19c9660724e19c9⟩,
  ⟨0x5a5a5a5a5a5a5a5a,⟨1,by decide⟩,0x4a4048004a404000,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],6,hints 0x448cd199b34660cd199b356a8cd199b34660cd199b35760cd199b34660cd199b356a8cd199b34660cd199b35⟩,
  ⟨0xff00ff00ff00ff0,⟨4,by decide⟩,0xac008800ac00080,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],6,hints 0x5c6724e39c93a4724e39c96a8724e39c93a4724e39c9760724e39c93a4724e39c96a8724e39c93a4724e39c9⟩,
  ⟨0xffffffffffffffff,⟨0,by decide⟩,0xeac0c880eac0c080,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],8,hints 0x65a724e39c9386724e39c9660724e39c9386724e39c96a8724e39c9386724e39c9660724e39c9386724e39c9760724e39c9386724e39c9660724e39c9386724e39c96a8724e39c9386724e39c9660724e39c9386724e39c9⟩
]
def viewsGet (i : Nat) : Option View :=
  viewsBlock0[(i - 0)]?
def nodesBlock0 : Array Node := #[
  ⟨0,4,[0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000],hints 0x6e6ec1c1b736f2ed5dab796fcdf9bcbb5386e90f91c3386da4ef1c3386d0ce91c338ee98fb1c738eda8f11c738ed10eb1c7392724e3bb8⟩,
  ⟨1,4,[0xaa00aa00aa00aa00, 0xcc00cc00cc00cc00, 0xf000f000f000f000, 0xff000000ff000000, 0xff00ff0000000000],hints 0x6e6ec1c1b73664ec1a0332664dcdbbb32668ee1dc334668dcdbab34664cd19a3b86fcee5dcb7e6fadf9bf3b9686cc999b33688cd19ab35⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf080f08000000000, 0xf0f0000000000000],hints 0x77cf29f23be756f3de7bab74ce99d5bcf7c6f29f2bca74ee9df2bbe754ea9d5bc2⟩,
  ⟨2,3,[0x7000700000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0f0000000000000],hints 0x74cf3de3ba674ef29f2ba774ce9dd3bc277cf29f23be782e99d5ba677ce9df2ba7⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0808000000000],hints 0x77cf29f23be74ce99d6bc1780f05e0bad74ee9df2bca7c8ef9f2bbe758f05e13c2⟩,
  ⟨2,3,[0x7070000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000],hints 0x74cf05d5ba674eef9f2ba774ce9dd3bc2794ef9f23be79ee99d6ba6794e9df2ba7⟩,
  ⟨2,4,[0x8080808000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477cf05e7bcf782f01e0bc179ef8de53e5794f91df3e577cf95e0bc200af28023ca006ef8013be74ce99d3ba7⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xe000e00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf05d5ba674ef29f1ba774eef9f23a774ce9dd3bc2⟩,
  ⟨2,3,[0xe000e000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0f0000000000000],hints 0x74cf55e1ba674ef29f2ba774ce9dd3bc277cf91e53be74ceadd33c174ef95d3bbe⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xe0e0000000000000, 0xf000f00000000000],hints 0x794ef9f23be74cf05d5ba674cf3dd6ba674eef9f23a774ef29f1ba774ce9dd3bc2⟩,
  ⟨2,3,[0xe0e000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000],hints 0x74cf19d5ba674eef9f2ba774ce9dd3bc277cf91df3ca74cf05d33cf74ef95d3bca⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xe0e0e0e000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477cf28053ca012ef8043be00ee99eabad74ce99e33ab74cf05d33a7794f8dd3ba777cf91d3be574ee99d3bc2⟩,
  ⟨2,4,[0x2020202000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477cf05e7bcf782f01e0bc179ee9de53e374ee9ddf3e474ee95d3bc17c6f29f1bca7c8ef9f23be74ce99f2ba7⟩,
  ⟨2,4,[0x4040404000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477ce99eabad74ce99e33ab74cf8de53e5794f91df3e577ce95d33e5794f8de53e377cf91df3e4782e99d3ba7⟩,
  ⟨2,3,[0xa000a00000000000, 0xc0c0c0c000000000, 0xf0a0f0a000000000, 0xf0f0000000000000],hints 0x1d3bca7c6e9dd33cf788e99d3ba674ef41f1bca7caf29e2ba778ce99d5ba6⟩,
  ⟨2,4,[0xa000a00000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e377ce99e7bad74ce99e0bc174ce9de53e374ee9ddf00e74ce9dd3bc17c6f29f1bca7c8ef9e33a678ce99f2ba7⟩
]
def nodesBlock1 : Array Node := #[
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0a0f0a000000000, 0xf0f0000000000000],hints 0xf8de53e3794f8de53e4794ef9df3a679eeb5d33cf74ce99e7ba6782eadd33e3794f95e53a774ef91f280e74cf05d33c2⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f000a000000000],hints 0x77cf29f23be782e99d33c174cf05e0ba674ee9df2bca78aef9f2bbe74cf05d33c2⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf050000000000000],hints 0x77cf29f1bbe74cf3de7ba674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,4,[0xa000a000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e377ce99e7bad74ce99e0bc174cf8de53e5794f15f2bbe74cf05d33c2024f2808bca7c8ef9d33c174cf05d3ba7⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0500000000000],hints 0x77cef9f23ca74cf05e0ba674cf05d5ba674ef29f2ba774ef15f2ba774ce9dd3bc1⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xa0f0000000000000, 0xc0c0c0c000000000, 0xf000f00000000000],hints 0x74cf05d5ba6794ef9f23be79ee99d6ba674eef9f23a774ce9dd3bc274ef29f1ba7⟩,
  ⟨2,4,[0x5000500000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xf8de53e4794e99e7bad74ce99e0bab74ce9de53e374ef15f23a774ce9dd3bc102af280a3ca77cef9e0ba6782e99f2ba7⟩,
  ⟨2,3,[0xa0a0000000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0a0a000000000],hints 0x1df3a77c8e9dd3ba674ef09d33c1756e99ea3a77c8ef9f2bbe7aae99d6ba6⟩,
  ⟨2,4,[0xa0a0000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477ce99e7bcf74ce99e0bab74ce9de501774eef9f23a774ce9dd3bc27c6f29f23be7c8ef9eaba67aae99f2ba7⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000, 0xf0f0a0a000000000],hints 0xf29e53be7c8f91df3be7c8f91df3c174ce99e0ba679eeb5d33a6782eadd33a774ef8df28177c8ef9f2bbe74cf05d33c1⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f0a000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3de7ba6780e99d33cf7a8f29f2bca74ee9df2bbe74cea9d33c2⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000500000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3de3ba674cf05e0ba674ef29f2ba774eef9f2ba774ce9dd3bc1⟩,
  ⟨2,4,[0xa0a000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477ce99e7bcf74ce99e0bab74cf51f2bca7c8ef9f2bbe74cf05d33c17c6f280dbbe034ef9d33c174cf05d3ba7⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf050f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3de1ba674cf05d5ba674ef51f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xa000f00000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0f0000000000000],hints 0x74cf3dd6ba674ef29f1ba774ce9dd3bc277cf29f23be782e99d5ba677ce9df23a7⟩,
  ⟨2,4,[0x5050000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9f23e477ce99e7bad74ce99e0bab74cf51f1ba774eef9f23a774ce9dd3bc2794f280f3be03aef9e7ba679ee99f2ba7⟩
]
def nodesBlock2 : Array Node := #[
  ⟨2,3,[0xc0c0c0c000000000, 0xe0a0e0a000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x7c6f29f23ca74ef29f2ba774eef9f2ba774cf3dd6ba674cf09d5ba674ee99d3bd0⟩,
  ⟨2,3,[0x20a020a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0c00000000000],hints 0x77cef9f23ca74cf05d6ba674cf0dd5ba674ef29f2ba774ef95f2ba774ce9dd3bd0⟩,
  ⟨2,3,[0x30f0000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000],hints 0x74cf05d5ba674eef9f2ba774ce9dd3bc2794ef9f23be79ee99d6ba6794e9df2ba7⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc000c00000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xf8de53e4794e99e7bad74ce99f23ab046f28113ca77cef9e0ba674ef29f2ba774ef95f2ba774ce9dd3bd074e084103a7⟩,
  ⟨2,3,[0xa080a08000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f1bbe782f41e83c1780f05d5bab74ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0x5040504000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf55d63a674cf05d5ba674ef95e53a774ef95df3a7784e9dd3ba6⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0c0000000000000],hints 0x77cf29f1bbe74cf3de53a674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xf0c000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000],hints 0x77cf05d5bab74eef9f2ba778ce9dd3bc277cf91df3ca74ce99e0bcf74ef95d3bca⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0c0f0c000000000, 0xf0f0000000000000],hints 0xf28143ca04eef9e53e377cf91df3c17c6f29e0ba674cef9e0bab74ef29f2ba704ce9dd382574eef9f2ba778ce9dd3bc2⟩,
  ⟨2,4,[0xc000c000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xf8de53e4794f05f1bca782f01e0be474ef29f2ba774ef95f2ba778ce9dd3bc2794f8de53e377cef9d33a674ef95d3be5⟩,
  ⟨2,4,[0x3000300000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e377ce99e7bad74cf01df3a674ef29f2ba774eef9f2ba774ce9dd3bd07c6f29f1bca7c8ef9e0ba67cae9df2ba7⟩,
  ⟨2,3,[0xc0c0c0c000000000, 0xe0e0a0a000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf91f23be74ef29f2ba774eef9f2ba774cf41d6ba674cf05d5ba674ee99d3bc2⟩,
  ⟨2,3,[0x2020a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0c0f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf31d6ba674cf05d5ba674ef95f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0x3000f00000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0f0000000000000],hints 0x74cf3dd6ba674ef29f2ba774ce9dd3bc277cf29f23be782e99d5ba677ce9df2ba7⟩
]
def nodesBlock3 : Array Node := #[
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0000000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9f23e477ce99f1bad74cf05d5ba6794f2817bbe05cef9e7ba674ef95f2ba774eef9f2ba774ce9dd3bc274e0b4163a7⟩,
  ⟨2,3,[0xa0a0808000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be784f3dd6bc2780f09e13cf74ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0x5050404000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf19d53a674ef95e53a774ef95df3a7784e9dd3ba6⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000c00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf05df3a674ef29f2ba774eef9f2ba774ce9dd3bd0⟩,
  ⟨2,3,[0xf000c000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf0f0000000000000],hints 0x782f3dd6bc174ef29f2ba778ce9dd3bc277cf91e53be74ce99df3c174ef95d3bbe⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000, 0xf0f0c0c000000000],hints 0xf8de503477cef819bbe794f91df3a674cf29e7bad77cf91df3cf064e9dd383174ef29f2ba774eef9f2ba77aae9dd3bd0⟩,
  ⟨2,4,[0xc0c000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9f23e477cf39e7be377cf91df3cf74ef95f2ba774eef9f2ba77aae9dd3bd0794f29df3e477cf91d33a674ef95d3be5⟩,
  ⟨2,4,[0x3030000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e53e477cf39e53a674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc27c6f29f23be7c8ef9e7ba67cae9df2ba7⟩,
  ⟨2,3,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000000000000000, 0xf0f0f00000000000],hints 0x1f13be74cf05d5ba674cf91e9ba674eef9f2ba774ef95f2ba774ce9dd3bc2⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000000000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xef9e50387c6f29f23be74cf3dd6ba674cf05d5ba674cf99f33a674ef29f2ba774eef9f2ba774ef95f2ba774ce9dd3bc2⟩,
  ⟨2,4,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000, 0xf0f0f00000000000],hints 0xf29e53be77cf8df203874cf05e0ba674cf3de7ba674cf05e0ba674ef95f2ba774ef95f2ba774ef95f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xa0a0f0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x7c6f29f23ca74cf3dd6ba674cf09d53a674ef29f2ba774eef9f2ba774ce9dd3bd0⟩,
  ⟨2,3,[0xa0a000a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f23be74cf3dd6ba674cf09e13a674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,4,[0xf00000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xf89f23ca74cf3dd6ba674cf05e0ba674ef29f2ba774ef95f2ba774ce9dd3bc27c6f29df3be782e99e0ba6078e9c1dba7⟩,
  ⟨2,3,[0xa0f0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf91f23be74cf41d63a674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩,
  ⟨2,3,[0xa000a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x77cf29f1bbe74cf41e83a674cf05d5ba674ef29f2ba774eef9f2ba774ce9dd3bc2⟩
]
def nodesBlock4 : Array Node := #[
  ⟨2,4,[0xf0000000000000, 0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0xf89f1bbe74cf3de7ba674cf05d5ba674ef95f2ba774eef9f2ba774ce9dd3bc2794f29f23be79ee99e7ba607ee9c1f3a7⟩,
  ⟨2,5,[0xa0a0a0a000000000, 0xc0c0c0c000000000, 0xf000f00000000000, 0xf0f0000000000000],hints 0x80ef9f1bbe07af91e53ca074f91f1be4072ef9e53be06ee99e53a606cf3df1bcf06af3de53ad060e99f1ba6056e99df3a6054f05f23c1052f05df3ab048e99f23a603ee9df1ba7038f95e53ca032f95f1be5030e9de53a702ce9df23a7026f95df3be020f95f23e501ee9ddf3a701af95d33a6018e9de0ba7016e9dd33a700cf95e0bc2⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf080f080, 0xf0f00000],hints 0x660d51c93303acd69ad1d638e71ceb35a722d51c9b54392725c9b303a8750eb335⟩,
  ⟨3,3,[0x70007000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f00000],hints 0x38ed69a31c7392d51c99c938e724e4b35660d51c933066871ceb1c7660725c99c9⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f08080],hints 0x660d51c933038e71cf1334666cd19a1e2392725c9b54724cc1c9b303c0cd19ab35⟩,
  ⟨3,3,[0x70700000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000],hints 0x38ecd0eb1c7392cc1c99c938e724e4b356a8cc1c93306b471cf11c76a8725c99c9⟩,
  ⟨3,4,[0x80808080, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa392660cd1ad35a668ccd9a3346b4e45aa3936a8e4998393660e4d9a33508ad5022354086cc02133038e71ce49c9⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xe000e000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ecd0eb1c7392d51c89c9392cc1c91c938e724e4b35⟩,
  ⟨3,3,[0xe000e0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f00000],hints 0x38eda99c1c7392d51c99c938e724e4b35660e49aa33038e758e3b34392e4ce4b30⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xe0e00000, 0xf000f000],hints 0x6a8cc1c933038ecd0eb1c738ed68f11c7392cc1c91c9392d51c89c938e724e4b35⟩,
  ⟨3,3,[0xe0e0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000],hints 0x38ed10eb1c7392cc1c99c938e724e4b35660e499835438ecd0e3b5a392e4ce4b54⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xe0e0e0e0, 0xf000f000, 0xf0f00000],hints 0xcc1aa392660d5025354092cc02433008e71db51e238e71da21d638ecd0e39c96a8e44e49c9660e48e4b9339271ce4b35⟩,
  ⟨3,4,[0x20202020, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa392660cd1ad35a668ccd9a3346b4725aa39139272598392392714e4b34722d51c8b54724cc1c933038e71dc99c9⟩,
  ⟨3,4,[0x40404040, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39266071db51e238e71da21d638ee45aa3936a8e4998393660714e3b936a8e45aa391660e499839266871ce49c9⟩,
  ⟨3,3,[0xa000a000, 0xc0c0c0c0, 0xf0a0f0a0, 0xf0f00000],hints 0xe4b54722724e3b5a67271ce49c7392d6dc8b54726d51a11c968871ceb1c7⟩,
  ⟨3,4,[0xa000a000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39166071dad1e238e71d9a33438e725aa3913927259804e38e724e4b34722d51c8b54724cc1a21c768871dc99c9⟩
]
def nodesBlock5 : Array Node := #[
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0a0f0a0, 0xf0f00000],hints 0xe45aa3916a8e45aa3926a8cc1981c76b4788e3b5a38e71dad1c7668758e3b916a8e4daa1c9392e49c984e38ecd0e3b35⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f000a0],hints 0x660d51c933066871ce3b3438ecd19a1c7392725c9b54684cc1c9b3038ecd0e3b35⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0500000],hints 0x660d51c8b3038ed69ad1c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,4,[0xa000a0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39166071dad1e238e71d9a33438ee45aa3936a8d09c9b3038ecd0e3b350a4d5028b54724cc0e3b3438ecd0e49c9⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f05000],hints 0x660cc1c935438ecd19a1c738ecd0eb1c7392d51c99c9392d09c99c938e724e4b34⟩,
  ⟨3,3,[0xa0a0a0a0, 0xa0f00000, 0xc0c0c0c0, 0xf000f000],hints 0x38ecd0eb1c76a8cc1c93306b471cf11c7392cc1c91c938e724e4b35392d51c89c9⟩,
  ⟨3,4,[0x50005000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xe45aa3926a871dad1e238e71d9a1d638e725aa391392d09c91c938e724e4b340aad502a354660cc19a1c766871dc99c9⟩,
  ⟨3,3,[0xa0a00000, 0xc0c0c0c0, 0xf000f000, 0xf0f0a0a0],hints 0x1981c9724724e49c7392cd4e3b343ac71db39c9724cc1c9b306d471cf11c7⟩,
  ⟨3,4,[0xa0a00000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39266071dad35a38e71d9a1d638e725aa057392cc1c91c938e724e4b35722d51c9330724cc1b51c76d471dc99c9⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000, 0xf0f0a0a0],hints 0xd51aa330724e4998330724e499833438e71d9a1c76b4788e39c7668758e39c9392e45c9857724cc1c9b3038ecd0e3b34⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f0a0, 0xf0f00000],hints 0x660d51c933038ed69ad1c766671ce3b5a6ced51c9b54392725c9b3038e750e3b35⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf0005000, 0xf0f00000],hints 0x660d51c933038ed69a31c738ecd19a1c7392d51c99c9392cc1c99c938e724e4b34⟩,
  ⟨3,4,[0xa0a0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39266071dad35a38e71d9a1d638ed9dc9b54724cc1c9b3038ecd0e3b34722d502db300b4cc0e3b3438ecd0e49c9⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf050f000, 0xf0f00000],hints 0x660d51c933038ed699c1c738ecd0eb1c7392d9dc99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0xa000f000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f00000],hints 0x38ed68f11c7392d51c89c938e724e4b35660d51c933066871ceb1c7660725c91c9⟩,
  ⟨3,4,[0x50500000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1c939266071dad1e238e71d9a1d638ed9dc89c9392cc1c91c938e724e4b356a8d502f3300bacc1ad1c76b471dc99c9⟩
]
def nodesBlock6 : Array Node := #[
  ⟨3,3,[0xc0c0c0c0, 0xe0a0e0a0, 0xf000f000, 0xf0f00000],hints 0x722d51c9354392d51c99c9392cc1c99c938ed68f11c738ecd4eb1c739271ce4b5b⟩,
  ⟨3,3,[0x20a020a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f0c000],hints 0x660cc1c935438ecd0f11c738ece0eb1c7392d51c99c9392e4dc99c938e724e4b5b⟩,
  ⟨3,3,[0x30f00000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000],hints 0x38ecd0eb1c7392cc1c99c938e724e4b356a8cc1c93306b471cf11c76a8725c99c9⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc000c000, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xe45aa3926a871dad1e238e71dc91d60c6d5031354660cc19a1c7392d51c99c9392e4dc99c938e724e4b5b392184301c9⟩,
  ⟨3,3,[0xa080a080, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c8b30668d6dadb34666cd0eb1d6392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0x50405040, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933038eda8f01c738ecd0eb1c7392e4daa1c9392e4d981c966a724e49c7⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0c00000],hints 0x660d51c8b3038ed69aa1c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0xf0c0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000],hints 0x660cd0eb1d6392cc1c99c9688724e4b35660e499835438e71d9a35a392e4ce4b54⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0c0f0c0, 0xf0f00000],hints 0xd50343540cecc1aa391660e4998334722d519a1c738ecc19a1d6392d51c99c90cc724e4865392cc1c99c9688724e4b35⟩,
  ⟨3,4,[0xc000c0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xe45aa3926a8cd1c8b54668ccd9a392392d51c99c9392e4dc99c9688724e4b356a8e45aa391660cc0e39c7392e4ce4b93⟩,
  ⟨3,4,[0x30003000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa39166071dad1e238eccd981c7392d51c99c9392cc1c99c938e724e4b5b722d51c8b54724cc19a1c7726725c99c9⟩,
  ⟨3,3,[0xc0c0c0c0, 0xe0e0a0a0, 0xf000f000, 0xf0f00000],hints 0x660e49c9330392d51c99c9392cc1c99c938ed6cf11c738ecd0eb1c739271ce4b35⟩,
  ⟨3,3,[0x2020a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf0c0f000, 0xf0f00000],hints 0x660d51c933038ed5cf11c738ecd0eb1c7392e4dc99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0x3000f000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f00000],hints 0x38ed68f11c7392d51c99c938e724e4b35660d51c933066871ceb1c7660725c99c9⟩
]
def nodesBlock7 : Array Node := #[
  ⟨3,4,[0xa0a0a0a0, 0xc0c00000, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1c939266071dc89e238ecd0eb1c76a8d5037b300dccc1ad1c7392e4dc99c9392cc1c99c938e724e4b353921b4361c9⟩,
  ⟨3,3,[0xa0a08080, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933066ad68f1335666cd59ab5a392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0x50504040, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ed10ea1c7392e4daa1c9392e4d981c966a724e49c7⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000c000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ecd1981c7392d51c99c9392cc1c99c938e724e4b5b⟩,
  ⟨3,3,[0xf000c0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f00000],hints 0x668d68f1334392d51c99c9688724e4b35660e49aa33038e71d98334392e4ce4b30⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000, 0xf0f0c0c0],hints 0xe45aa074660cc039b306a8e49981c738ed51ad1e2660e499835a0e4724e4871392d51c99c9392cc1c99c96d4724e4b5b⟩,
  ⟨3,4,[0xc0c0, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1c9392660d65ad391660e499835a392e4dc99c9392cc1c99c96d4724e4b5b6a8d5198392660e48e39c7392e4ce4b93⟩,
  ⟨3,4,[0x30300000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xcc1aa392660d65aa1c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35722d51c9330724cc1ad1c7726725c99c9⟩,
  ⟨3,3,[0xa0a0a0a0, 0xc0c0c0c0, 0xf0000000, 0xf0f0f000],hints 0x1c833038ecd0eb1c738ee49af1c7392cc1c99c9392e4dc99c938e724e4b35⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf0000000, 0xf000f000, 0xf0f00000],hints 0xcc1aa078722d51c933038ed68f11c738ecd0eb1c738ee59cb1c7392d51c99c9392cc1c99c9392e4dc99c938e724e4b35⟩,
  ⟨3,4,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000, 0xf0f0f000],hints 0xd51aa330660e45c907838ecd19a1c738ed69ad1c738ecd19a1c7392e4dc99c9392e4dc99c9392e4dc99c938e724e4b35⟩,
  ⟨3,3,[0xa0a0f0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x722d51c935438ed68f11c738ecd4ea1c7392d51c99c9392cc1c99c938e724e4b5b⟩,
  ⟨3,3,[0xa0a000a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c933038ed68f11c738ecd59a9c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,4,[0xf000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xe41c935438ed68f11c738ecd19a1c7392d51c99c9392e4dc99c938e724e4b35722d519833066871d9a1c70f87243d9c9⟩,
  ⟨3,3,[0xa0f0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660e49c933038ed6cf01c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩,
  ⟨3,3,[0xa000a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x660d51c8b3038ed6dad9c738ecd0eb1c7392d51c99c9392cc1c99c938e724e4b35⟩
]
def nodesBlock8 : Array Node := #[
  ⟨3,4,[0xf00000, 0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0xe41c8b3038ed69ad1c738ecd0eb1c7392e4dc99c9392cc1c99c938e724e4b356a8d51c93306b471dad1c70fe7243f1c9⟩,
  ⟨3,5,[0xa0a0a0a0, 0xc0c0c0c0, 0xf000f000, 0xf0f00000],hints 0x100cc1c8b300fae49aa3540f4e49c8b920f2cc1aa3300ee71daa1c70ecd69c8b5a0ead69aa1e20e071dc89c70d671d981c70d4cd1c93340d2cd1981d60c871dc91c70be725c89c90b8e4daa3540b2e4dc8b930b0725aa1c90ac725c91c90a6e4d983300a0e4dc939309e725981c909ae4ce39c70987259a1c9096724e39c908ce4d9a335⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc80cc80cc80cc80, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed59f330660d51c4b303a4e85a01d23a4d6dac1d238670ce9358716ee5dcb8b710d51c5b54392725c5b303a0740e9333⟩,
  ⟨6,4,[0x4c004c004c004c00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354386e91a39c3386d6da29c3392e9da41c9392d51c59c938e724e4b33660ed59f330660d51c4b3066a70ce91c3660725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8080cccc8080, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed59f330660d51c4b30664e89a033238670cef33266acd5991de716ee5dcb8b392725c5b54712cc1c5b303b8cc999b33⟩,
  ⟨6,4,[0x4c4c00004c4c0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f330386e91b61c3386cd4e91c3392e9db71c9392cc1c59c938e724e4b336a8ec1b13546a8cc1c4b306b670cef1c36a8725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc80808080],hints 0x6a8ec1b1354660ed59f330660d51c4b3038670cf9332664d6dac33266acd599358392724fc38b710d51c5b54712cc1c5b30716cc999b33⟩,
  ⟨6,4,[0x4c4c4c4c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51b135476acc19f33076070cf91c3772724fc1c9⟩,
  ⟨6,5,[0x8080808080808080, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa389660cc9d8340664cc9adb58664cd59ab326b0e2ddcbb9716e21aa38b6a8e259838b660e2d9933310eec0433b010ad5042354106cc04133038670ce49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc800c800c800c800, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed59f330660d51c4b30386e90f91c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c41c9392cc1c49c938e724e4b33⟩,
  ⟨6,4,[0xc800c800c800c8, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354386e919d1c3386da59b1c3392e9cfc1c9392d51c59c9386724e4b35660cf9dab30660e25aa330386748e1b35392e2ce4b30⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc8c80000c8c80000, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f3306a8ec1b13546a8cc1c4b30386e90f91c3386cd4e91c3386d6cef1c3392e9cfc1c9392cc1c49c9392d51c41c938e724e4b33⟩,
  ⟨6,4,[0xc8c80000c8c8, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f330386e91af9c3386d0ce91c3392e9cfc1c9392cc1c59c9386724e4b336a8d89d8354660e2598354386cc8e1b5b392e2ce4b54⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc8c8c8c800000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30760d51b135476acc19f330386d6cef1c3386cd4e91c3386e90f91c3392d51c59c9392cc1c59c9392e9cfc1c938e724e4b33⟩,
  ⟨6,4,[0xc8c8c8c8, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386da4ef1c3386d0ce91c3392d51c41c9392cc1c49c9386724e4b336a8d89aa3b0660cf9983b5386cc8e1ba4392e2ce4ba7⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc8c8c8c8c8c8c8c8, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa389660ec0473b011ad5046354116cc04533011270dd21f238670db49de38670da19d2386cc8e19c974e7e0e49c96a8e20e49c9660e24e4b8b39270ce4b33⟩
]
def nodesBlock9 : Array Node := #[
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0808cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x808080800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d504835476acc1dab303e470ddc9c9⟩,
  ⟨6,4,[0x8080808, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30664d6dac33266acd599358392d51c41c9392cc1c49c938e724e4b32710d51c4354712cc1c4b3038670dc59c9⟩,
  ⟨6,5,[0x808080808080808, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa389660cc9d8340664cc9adb58664cd59ab326b0725d39f8392725aa3883927259838939271ce4b32760249d8091710d51c4354712cc1c4b3038670dc59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc40404040],hints 0x710d51aa388712cc198389660d51c4b30386cc8f91c3386da4ef1c3386d0ce91c3716e9ce49c9710d51c5b54712cc1c5b3038e71ce1b8b⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8c8ccccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0x8c8c8c8c00000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3760d504ab5476acc1dab3074870cf91c3392d51c59c9392cc1c59c938e724e4b33392e9ddc9c9⟩,
  ⟨6,5,[0x4040404040404040, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa38966070dd21f238670db49de38670da19d2386e2ddcbb9716e21aa38b6a8e259838b66071ce1b8b12cec04a3b06a8e21aa388660e259838966470ce49c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc8c0c8c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8800cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8800880000000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d504cb5476acc1d81c313070ddc9c9⟩,
  ⟨6,4,[0x88008800, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4330386d6cef1c3386cd5991c3392d51c41c9392cc1dc9c938e724e4b32710d51c4354712cc1a19c368670dc59c9⟩,
  ⟨6,4,[0x8800880088008800, 0xc0c0c0c0c0c0c0c0, 0xcc88cc88cc88cc88, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x1aa3b06c4d50e4ba767c724e4b54710724e1ba467670ce1b5b66e70ce49c7392d65c5bb9772e2dc4354716d51a11c968670ce91c3⟩,
  ⟨6,5,[0x8800880088008800, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1df33e660cc1aa38866070dd21f238670dad9de38670d9ab32386725d39f8392725aa3883927259809c38e724e4b3276026dd809a710d51c4354712cc1a19c368670dc59c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc88cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc88cc8800000000, 0xcccc0000cccc0000],hints 0x760d504f354660d51c4b30660ed5dab30386d6cef1c3386e90f91c3386cd4e91c3392d51c59c9392e9ddc9c9392cc1c59c938e724e4b33⟩
]
def nodesBlock10 : Array Node := #[
  ⟨6,4,[0xcc88cc88, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x710d51c4b54386d6cef1c3386cc8e91c3710d51c5b54712e2dc5ba7386cc8e1b33710d51c4354660cc1c4bb5386d60e1b58392725c5ba7⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc88cc88cc88cc88, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8ec0503b013ee21aa3886a8e25dabb5712e21aa3896a8cc1981c37487c8e19c36b6778e1b5838670dac1c3664748e1b8b772ee5c5b886a8e2daa1c9392e25c589c386cc8e1b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0088cccc0088, 0xcccccccc00000000],hints 0x6a8ec1b1354660ef9c6b30660d51c4b30386e91b61c366470ce1b32386cd5991c3716ee5dcb8b392725c5b54684cc1c5b30386cc8e1b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc440000cc440000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed59f330660d51c4330386e91b61c3386d6dac1c3386cd4e91c3392e9db71c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00880088],hints 0x6a8ec1b1354660ed5c4b30660d51c433066470ce1b32386d6cef1c3386cd5991c3392724fc38b710d51c5b54684cc1c5b30386cc8e1b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc44cc4400000000, 0xcccc0000cccc0000],hints 0x760d51b1354660d51c4b30660ed59f330386d6cef1c3386ec1a01c3386cd4e91c3392d51c59c9392ee4fc1c9392cc1c59c938e724e4b33⟩,
  ⟨6,5,[0x88008800880088, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1df33e660cc1aa38866070dd21f238670dad9de38670d9ab32386e2ddcbb9716e21aa38b6a8d09c5b30386cc8e1b3314aec0523b0146d5051354712cc0e1b32386cc8e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc4400cccc4400, 0xcccccccc00000000],hints 0x6a8ec1b1354712ed5dab89660cc1c4b54386e90f91c3386cc9991c3386cc8e91c3392e9cfc1c9392d51c59c9392d09c59c938e724e4b32⟩,
  ⟨6,4,[0x8888888888888888, 0x88cc000088cc0000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed5ccb30386e90f91c3386cd4e91c36a8ec1b13546a8cc1c4b306b670cef1c3392e9cfc1c9392cc1c49c938e724e4b33392d51c41c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc44004400],hints 0x6a8ec1b1354660cc19f389710d51c4b54386cc9991c3386d6cef1c3386cc8e91c3392e9dc59c9392d51c41c9392d09c49c938e724e4b32⟩,
  ⟨6,4,[0x8888888888888888, 0x88cc88cc00000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3760d51b135476acc19f33074870cf91c3392d51c59c9392cc1c59c938e724e4b33392e9cfc1c9⟩,
  ⟨6,5,[0x4400440044004400, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8e25dabb5712e21aa3896a870dd21f238670dad9de38670d991d2386725d39f8392725aa388392d09c49c938e724e4b32154ec054bb0150d5053b54660cc1991c366470dc59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc88880000],hints 0x6a8e21b1354660e25c4b30660d51c4b30386da5b49c3386d6dac1c3386cd4e91c3392e2cfc1c9392d51dd9c9392cc1c49c938e724e4b33⟩,
  ⟨6,4,[0x4444cccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51b135476acc19f33074870cf91c374e724fc1c9⟩,
  ⟨6,5,[0x8888000088880000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa38966070dd21f238670dadb5838670d9a9d2386725d39f8392725aa3bb392cc1c49c938e724e4b3315aec0563b0710d51c4b30712cc1b49c36d270dc59c9⟩,
  ⟨6,3,[0x8888888888880000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc8888],hints 0x1981c9712724e49c7392ccce1b353a470db39c9712cc1c5b306d270cef1c3⟩
]
def nodesBlock11 : Array Node := #[
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc8888, 0xcccccccccccc0000],hints 0x1aa3547102c198389712cc198389712cc0e1b583bc70d991c3386cc8e1b353a470dc438b7162bce49c9712cc1c5b30386cc8e1b32⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc888800000000],hints 0x6a8ec058354660ed5dab30660d51c4b30386e90f91c3386d6cef1c3386cd4e91c3392e9dd81c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcccc8888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660e25c4b30386d60ef1c3386cd4e91c3710e2dc5ba7712cc1c5b30386cc8e1b326a8d51c43b0712cc1c4b30386cc8e1b32392725c5ba7⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc8888cccc8888, 0xcccccccc00000000],hints 0xec059bb0164e21d80b1710d51aa33076acf998330712e2598330712e25981c37487c8e1b3238670d991c36b0778e19c366a748e1b8b7c2ec1c59c9392e21c5bbb712cc1c5b30386cc8e1b32⟩,
  ⟨6,4,[0x888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33160d51dab3076acc1d21c33e470dd39c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc004400, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6da29c3386cd5991c3392d51c59c9392cc1c59c938e724e4b32⟩,
  ⟨6,4,[0x8888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6dac1c3386cd4e91c36ced51c5b54712cc1c5b30386cc8e1b32710d505b330760cc0e1b32386cc8e49c9⟩,
  ⟨6,5,[0x888800008888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa38966070dd21f238670dadb5838670d9a9d2386e2df0bb0716d9dc5b54712cc1c5b30386cc8e1b327602ddd80b5710d51dab3076acc0e1b32386cc8e49c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc44cc00cc44cc00, 0xcccccccccccc0000],hints 0x660d51c4b30386d619b1c3386cd4e91c3392d9dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc44cc00cc44cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x710ec05cb88660ed59f330660d51c4b30386e90f91c3386d619b1c3386cd4e91c3392e9cfc1c9392d9dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8800cc008800cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1ccb54386e90f91c3386d6cef1c3392e9cfc1c9392d51c41c938e724e4b33660ed59f330660d51c4b3066a70ce91c3660725c49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc44440000],hints 0x6a8d51b1388660ed59f330660e25c4b30386d61ac1c3386d60ef1c3386cd4e91c3392e9dc59c9392d9dc41c9392cc1c49c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0x8888cccc00000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3760d51b135476acc19f33074870cf91c3392d51c59c9392cc1c59c938e724e4b33392e9cfc1c9⟩,
  ⟨6,4,[0x4444000044440000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x660e25c4b30386d60ef1c3386cd4e91c3392d9dc41c9392cc1c49c938e724e4b336a8d51ccb30172cc1ac1c36b070dc59c9⟩,
  ⟨6,5,[0x4444000044440000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xe21d80be710cc1dab3e660cc1c4b8966070dd21f238670dac1de38670d9a9d2386725d39f8392d9dc41c9392cc1c49c938e724e4b3317aec05e3b06a8d505db30174cc1ac1c36b070dc59c9⟩
]
def nodesBlock12 : Array Node := #[
  ⟨6,4,[0x88888888, 0x8888888800000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470dd3b54766d51d3b30772cc1d31c374e70ce4b54716724e4b30716724e39c9392ccdd81c9⟩,
  ⟨6,4,[0x88888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470dc4354710d51c4b30712cc0e1b32386cc9c4354710d51c4b30712cc0e1b32386cc8e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc8c8c8c8c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc1aa3886a8e2198389660e25aa3886a8e2198389660e24e19c3392d51c59c9392cc1c59c9716724e4b8b716724e4b8b⟩,
  ⟨6,4,[0x44004400cc00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354710d50e1b5b3bc70ce1b3266470ce4b54716724e4b8b716724e39c9392ccdc4354710d519833066470d991c3716725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc0000],hints 0x660e21983896a8d51c4b88712cc1aa330386d50e1b58710d6dac3543bc70dc41c3386cc0e1b32712cd5993303a470dc49c3392e20e4b8b6a8d51c5b88716725aa1c9392e24e4b8b660cc1c5b89716725981c971670ce39c9664724e49c3392e2d99333⟩,
  ⟨6,4,[0x8888888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51dab3071acc1d21c36d870dd99c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc8888cccc0000],hints 0x1aa354660e25c4b30660e25c4b30386d61ac1c3386d61ac1c3386cd4e91c3392e2dc59c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x44440000cccc0000, 0x8888888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00],hints 0x386cd4e91c3392cc1c59c938e724e4b3376acc1dab3074870cf91c374e725aa330712cc1ad9c33bc70daa1c971672458354⟩,
  ⟨6,5,[0x8888888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198388660e25aa354712e21c4b306a8cc0e1b54386d61c435b6b0d50ef1c371070ce1b30386cc9c4b35664cc0e91c371270ce4b88392e2daa354716e21c59c96a8724e4b89392e2d98330716e25c59c9660725c59c338e725991c939270ce4b8b664ccdd80c77602d5aa35418c314623b06a8d5061bb576aec198330760ed5da89a660cc1d83a4748244e19c3184e90f93b038670c608c074eec0e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed5c6b30660d51c4b30386e91b61c3386d6cef1c3386cd4e91c3392eccfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x44440000cccc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f330386e90f91c3386cd4e91c3392e9cfc1c9392cc1c59c938e724e4b336a8ec1b13546a8cc1c4b306b670cef1c36a8725c59c9⟩,
  ⟨6,5,[0x8888888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51e53626a8cc1dab3e660cc1aa38966070dd23a438670dad9de38670d9a9d2386724601f8392d51c59c9392cc1c59c938e724e4b33760ec065354192d51dab3076acc1d21c374870dd39c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000, 0xcccccccc88888888],hints 0x305d8354710e21aa354760f29aa330712e259833076aed5983306a8e259833238670d991c37487c8e19c36b6778e19c366a748e19c9392ec1d39f8710d51c4354712cc1c4b30386cc8e1b32⟩,
  ⟨6,4,[0x8888888800000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470ce4b54716724e4b30716724e39c9392ccdd8354160d51dab3076acc1d21c33e470dd39c9⟩,
  ⟨6,3,[0xc0c00000c8c8, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00],hints 0x386d0ce91c3392cc1c59c9386724e4b33660e2598354386cc8e1b5b392e2ce4b54⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0c8c8c8c8, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc1aa0ce6a8ec1983b5660ed4e1b693bc70ce1b433a470d991c3392d51c41c9392cc1c49c9716724e4bb9386724e4b33⟩
]
def nodesBlock13 : Array Node := #[
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00cccc4400],hints 0x660cc1c4b54386cc9991c3386cc8e91c3392d51c59c9392d09c59c938e724e4b32⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0044004400, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354712d51d83541a0d5198330386d6cef1c3386cc8e91c3386cc9991c3392d51c41c9392d09c49c9392ee5c59c938e724e4b32⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc0000cccc8888],hints 0x1aa354660e25c4b30660e25c4b3066470ce1b32386d60ef1c3386cd4e91c3392725c5ba7710e2dc5ba7712cc1c5b30386cc8e1b32⟩,
  ⟨6,5,[0x88888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198388660e25aa354712e21c4b306a8cc0e1b54386d61c435b6b0d50ef1c371070ce1b30386cc9c4b35664cc0e91c371270dd3b88710f85aa3547c2e21c43a76a8d51d3b89712ee598330772e25c4ba7660cc1dc9c3386e9d9933274e70ce1bb9664cc9d83887102ddaa3541a4e21c43b06a8d5068b89712ec198330760e25c489b660cc1d81c33862499933219e70ce1bb0664cc8668c0392ec1d39c9⟩,
  ⟨6,5,[0x88888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51e53626a8cc1dab3e660cc1aa38966070dd23a438670dad9de38670d9a9d2386e79d38c0710d51c4354712cc1c4b30386cc8e1b32760ec1c4354710d51c4b30712cc0e1b32386cc8e49c9⟩,
  ⟨6,5,[0x4444444400000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83ca6a8cc1dabb5660cc1aa38966070dd21f238670dad9de38670d9a9d2386e79d81c9392d51c59c9392cc1c59c938e724e4b3319aec1e5354794d51df33077ccc1df9c377e70dd39c9⟩,
  ⟨6,4,[0xc0c0c0c0c0c0c0c0, 0xc888c888c888c888, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354712ed5dab89710d51c4b54392e9cfc1c9392d51c59c9392cc1c59c9386e90f91c3386d6cef1c3386ccce91c339271ce4b59⟩,
  ⟨6,4,[0x888088808880888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed5a4330660d51c4b30386e90f91c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xccccc000ccccc000, 0xcccccccc00000000],hints 0x6a8ec1b1354712ed5dab89660cc1c4b54386e90f91c3386cc8ef1c3386cd8e91c3392e9cfc1c9392d51c59c9392e2dc59c938e724e4b59⟩,
  ⟨6,4,[0xccc00000ccc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed5ccb30386e90f91c3386cd4e91c3392e9cfc1c9392cc1c59c938e724e4b336a8ec1b13546a8cc1c4b306b670cef1c36a8725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccc000c000],hints 0x6a8ec1b1354660cc19f389710d51c4b54386cc8f91c3386d6cef1c3386e24e91c3392e9cfc1c9392d51c59c9392e2dc59c938e724e4b59⟩,
  ⟨6,4,[0xccc0ccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51b135476acc19f33074870cf91c374e724fc1c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc000c000c000c000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8e25dabb5712e21aa3896a870dd21f238670dad9de38670dc49d21b6ec06d3b01b2d506c354660cc1991c3392e9cfc1c9392d51c59c9392e2dc59c938e724e4b5939235c6b1c9⟩,
  ⟨6,4,[0x8880888088808880, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ef99f330660d51c4330664ec1a0332664d6dacb3266acd4e91d2392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x4440444044404440, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ee19f330660d51c4b3038ee98f81c738eda8ee1c738ecc8e91c73927e1d39c9392e2daa1c9392e2d981c9666724e49c7⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xccc00000ccc00000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed59f330660d51c4330386e90f91c3386d6daa1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩
]
def nodesBlock14 : Array Node := #[
  ⟨6,4,[0xccc00000ccc0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ef9c6b30664ec1afb32660cc8e91d2392e9cfc1c9392cc1c59c9686724e4b336a8d89d8354660e259835438670d9935b392e2ce4b54⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xccc0ccc000000000, 0xcccc0000cccc0000],hints 0x760d51b1354660d51c4b30660ed59f330386d6cef1c3386e91a01c3386cd4e91c3392d51c59c9392e9cfc1c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xccc0ccc0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4330664e21aa332660cc8e91d2392d51c59c9392cc1c59c9686724e4b336a8d89aa3b0660e25983b538670d993a43927e0e4ba7⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xccc0ccc0ccc0ccc0, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8ec0713b01c2d50703541becc1df33e660cc1aa388660e2598332760d0199332710d51991c3386cc1991d2392e9cfc1c9392d51c59c91bc724e48dd392cc1c59c9686724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00c000c0],hints 0x710d51aa388712ed598330710d51c4b5438670cf9332664e21aa33266acd599389716724e4b8b392d51c59c9392e2dc59c9686724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc0ccccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc0ccc0c00000000, 0xcccc0000cccc0000],hints 0x760d5072b54660d51c4b30660ed5dab30386d6cef1c3386ec0f91c3386cd4e91c3392d51c59c9392ee5dc9c9392cc1c59c938e724e4b33⟩,
  ⟨6,5,[0xc000c000c000c0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8e25dabb5712e21aa3896a8cc9d8340664cc9c4354664cd599389392e9cfc1c9392d51c59c9392e2dc59c9686724e4b331ccec0723b06a8e21aa388660cc0e19c3392e2ce4b8b⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0c00cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc000c0000000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d507435476acc1a01c3772725dc9c9⟩,
  ⟨6,4,[0xc000c00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4330386d6cef1c3386cd5981c3392d51c59c9392cc1c59c938e724e4b59710d51c4354712cc1991c3716725c59c9⟩,
  ⟨6,5,[0xc000c000c000c00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1df33e660cc1aa38866070dd21f238670dad9de386cd5981c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b597603a9d80e9710d51c4354712cc1991c3716725c59c9⟩,
  ⟨6,3,[0xc0c0c0c0c0c0c0c0, 0xc8c88888c8c88888, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x660e25c4b30392d51c59c9392cc1c59c9386d64ef1c3386cd4e91c339271ce4b33⟩,
  ⟨6,4,[0xc0c0c0c0c0c0c0c0, 0xc8c88888c8c88888, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x710ec076388660ed59f330660e25c4b30392e9cfc1c9392d51c59c9392cc1c59c9386e90f91c3386d64ef1c3386cd4e91c339271ce4b33⟩,
  ⟨6,4,[0x808888808088888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b7354660ed59f330660d51c4b30386e90f91c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xccc0cc00ccc0cc00, 0xcccccccccccc0000],hints 0x660d51c4b30386d54ef1c3386cd4e91c3392e2dc59c9392cc1c59c938e724e4b33⟩
]
def nodesBlock15 : Array Node := #[
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xccc0cc00ccc0cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x710ec077b88660ed59f330660d51c4b30386e90f91c3386d54ef1c3386cd4e91c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc00cc000c00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1ccb54386e90f91c3386d6cef1c3392e9cfc1c9392d51c59c938e724e4b33660ed59f330660d51c4b3066a70ce91c3660725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccc0c00000],hints 0x6a8d51b1388660ed59f330660e25c4b30386d60f91c3386e20ef1c3386cd4e91c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc0ccccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51b135476acc19f33074870cf91c374e724fc1c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c00000c0c00000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x660e25c4b30386e20ef1c3386cd4e91c36a8d51ccb301decc1ac1c3392e2dc59c9392cc1c59c938e724e4b33392db8761c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c00000c0c00000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xe21d80f4710cc1dab3e660cc1c4b8966070dd21f238670dc41de386cd4e91c31e6ec0793b06a8d5078b301e0cc1ac1c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b333923b8769c9⟩,
  ⟨6,3,[0x8888888888888080, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30666d6cef33366acd599b58392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00c000, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd5981c3392d51c59c9392cc1c59c938e724e4b59⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccccccc0c0],hints 0x710d51d83306603dd98354712cc0e19c36a8d60ef1de660e2598358760724e48f6392d51c59c9392cc1c59c96d2724e4b59⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0c0ccccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc0c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b331f2d51dab3076acc0f91c3772725dc9c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccc0c0ccccc0c0, 0xcccccccc00000000],hints 0x3e9d80f8760d51d83626a8e21aa33076acf9983b5660cc1dab306a8e2598358760d95ac1c3386d51ac1de660e2598358392e9cfc1c9772724e4bb9392d51c59c9392cc1c59c96d2724e4b59⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc0000c0c0],hints 0x710ec1aa354712cc198389660e25c4b3038670cf93586b6d6dac388660e2598358716724e4b8b392e2dc59c9392cc1c59c96d2724e4b59⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc0c0c00000000],hints 0x6a8ec07cb54660ed5dab30660d51c4b30386ec0f91c3386d6cef1c3386cd4e91c3392ee5dc9c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc0c00000c0c0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x198389712cc1adb5b6b0e2198389660d60e4b8b716724e4b30716725b49c9392d647cb886a8d5198389660e24e19c3392e2ce4b8b⟩,
  ⟨6,5,[0xc0c00000c0c0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xe21d80fe710cc1dab3e660cc1c4b89660d61d83656b0d6dac388660e2598358392e9cfc1c9392e2dc59c9392cc1c59c96d2724e4b591faec07e3b06a8d5198389660e24e19c3392e2ce4b8b⟩
]
def nodesBlock16 : Array Node := #[
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc0c0c0000],hints 0x6a8e21b1354660e25c4b30660d51c4b30386e91ac1c3386d6daa1c3386cd4e91c3392e2dc59c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc0c0cccc00000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30760d51b135476acc19f330386d6cef1c3386cd4e91c3386e90f91c3392d51c59c9392cc1c59c9392e9cfc1c938e724e4b33⟩,
  ⟨6,5,[0xc0c00000c0c0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa38966070dd21f2386d6daa1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33202ec0803b0710d51c4b30712cc1ac1c3716725c59c9⟩,
  ⟨6,4,[0xc0c0c0c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470ce4b54716724e4b30716724e39c9392ccdd83541f2d51dab3076acc0f91c3772725dc9c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c000000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83ca6a8cc1dabb5660cc1aa38966070dd81f2386d6cef1c3386cd4e91c3206ec1e5354794d51df33077ccc1d21c3392e9dd39c9392d51c59c9392cc1c59c938e724e4b33392e9dd39c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc8080],hints 0x660d51c4b3038670cef33266acd5991de392725c5b54712cc1c5b303b8cc999b33⟩,
  ⟨6,4,[0x8888888880808080, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc19935b6b0cc99ab35664d61c4354716d51c4b30716cc1c5b32666ccdd835420ad51dab3076acc0e19c33e4cc8e49c9⟩,
  ⟨6,4,[0xc0c0c0c00000000, 0x8888888888888888, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccc0c0c0c0],hints 0x1ad9c33bc70d9a9c33a470d98354712cc0e39c9392ccce4b54716724e4b30716725d81c33e4d51afb543e4cc19d330680724f81c9⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00ccccc000],hints 0x660cc1c4b54386cc8ef1c3386cd8e91c3392d51c59c9392e2dc59c938e724e4b59⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00c000c000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354712d51d8354210d5198330386d6cef1c3386e24e91c3386cc9a01c3392d51c59c9392e2dc59c9392ee5dc9c938e724e4b59⟩,
  ⟨6,4,[0xcccc0000c0c0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198389712cc1adb5b6b0e2198389660d60e4b8b716724e4b30716725b49c9392d65aa354660e259838938670cf9358392e2ce4b8b⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccc0c0c0c0],hints 0x1c410a710d51d83546a83e1aa388760e21c4bb0712cc075330660ec198389212e2598388660e25aa354712e21c4b306a8cc0839033867c9d81c33e4d51aa365710e21b2b546a87c9c43883e4cc198340712e25a03306607c9c4b89716ec1c59c9124724e4bb0392e2c8338b392e20e4b8b6a8d51c5b88716725aa1c9392e24e4b8b660cc1c5b89716725981c97167c9c59c9680724e49f2392e2da038b⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000, 0xccccccccc0c0c0c0],hints 0xec1d83886a8d51c4354794d89aa389660cc1c4b3076acf9983306a8e25981c338641dd21f26a8e21aa388660e2598389716724e4b8b392e9cfc1c9392d51c59c9392cc1c59c9716724e4b8b⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xccccccccc0c0c0c0],hints 0x1c43546a8e21c4b30660e2598354712cc0e19c36a8e21aa388660e2598389716724e4b8b392d51c59c9392cc1c59c9716724e4b8b⟩,
  ⟨6,5,[0xc0c0c0c0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83ca6a8cc1dabb5660cc1aa389660e71d23b06a8e21aa388660e2598389392e9dd39c9392d51c59c9392cc1c59c9716724e4b8b21aec1aa3886a8e2198389660e24e19c3392e2ce4b8b⟩,
  ⟨6,4,[0x8080808088888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470dc4354710d51c4b30712cc0e1b32386cc9c4354710d51c4b30712cc0e1b32386cc8e49c9⟩
]
def nodesBlock17 : Array Node := #[
  ⟨6,4,[0x8888888888888888, 0xc000c000cc00cc00, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354710d50e1b5b3bc70ce1b3266470dc4354710d519833066470d991c3392d51c59c9392e2dc59c938e724e4b33392e2dc59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0c0ccccc0000],hints 0x660e21983896a8d51c4b88712cc1aa330386d50e1b58710d6dac3543bc70dc41c3386cc0e1b32712cd5993303a470dc49c3392e20e4b8b6a8d51c5b88716725aa1c9392e24e4b8b660cc1c5b89716725981c971670ce39c9664724e49c3392e2d99333⟩,
  ⟨6,4,[0xc0c0c0c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0c0ccccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51dab3071acc1af9c3772725c71c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc0c0ccccc0000],hints 0x1aa354660e25c4b30660e25c4b30386d61ac1c3386d61ac1c3386cd4e91c3392e2dc59c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xc0c0c0c00000000, 0x8888888888888888, 0xc0c00000cccc0000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00],hints 0x386cd4e91c36a8cc1c4b306b670cef1c3392cc1c59c938e724e4b33392d51c59c976acc1dab303e470c7cb54772725dc9c9⟩,
  ⟨6,5,[0xc0c0c0c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198388660e25aa354712e21c4b306a8cc0e1b54386d61c435b6b0d50ef1c371070ce1b30386cc9c4b35664cc0e91c371270ce4b88392e2daa354716e21c59c96a8724e4b89392e2d98330716e25c59c9660725c59c338e725991c939270ce4b8b664ccdd81147603e9aa35422644888bb06a8d50883b576aec198330760ed5da8e9660cc0869073e4ec0e19c321eee5dcbb0392725d83b9772244e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0c0ccccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ed5c6b30660d51c4b30386e71af9c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c00000cccc0000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f330386e90f91c3386cd4e91c36a8ec1b13546a8cc1c4b306b670cef1c3392e9cfc1c9392cc1c59c938e724e4b33392d51c59c9⟩,
  ⟨6,5,[0xc0c0c0c00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51e53626a8cc1dab3e660cc1aa389660e70839c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33760ec08bb5422cd51dab3076acc1d21c3772725dc9c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccccc000000],hints 0x6a8e21b1354660e259f330660d51dd330386e55ca9c3386d6cef1c3386cd4e91c3392e2dc59c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcccccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33760d51b135476acc19f33074870cf91c374e724fc1c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8cc1dab3e660cc1aa3ba234ec08cbb0710d51c4b30386e90f91c3386d6cef1c3386cd4e91c3386e55ca9c3392e9cfc1c9392d51c59c9392cc1c59c9392e2dc59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc000000, 0xcccccc00cccccc00],hints 0x1c3b30386cd4e91c3386e25ae9c3392cc1c59c9392e2dc59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00cccccc00, 0xcccccccccccc0000],hints 0x1aa354710475c438971247198330386d61ac1c3386cc9991c3386cc9991c3392e2dc59c9392e2dc59c9392e2dc59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccc0000000000],hints 0x6a8ec08eb54660ed5d8330660d51c4b30386ec1a01c3386d6cef1c3386cd4e91c3392ee5dc9c9392d51c59c9392cc1c59c938e724e4b33⟩
]
def nodesBlock18 : Array Node := #[
  ⟨6,4,[0xcccccc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x710e25c4bb5386d61ac1c3386cc9991c3392e2dc59c9392e2dc59c938e724e4b336a8d51c43b0660cc1c4bb566470d991c3716725c59c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccc00cccccc00, 0xcccccccc00000000],hints 0xec0903b023ee21d811e710d51aa3897c0ec1c4b30660e21c4bba386e90f91c3386cc9991c3386d61ac1c3386cc9991c3392e9cfc1c9392e2dc59c9392e2dc59c9392e2dc59c938e724e4b33⟩,
  ⟨6,4,[0xcc0000000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b3323ad51dab3076070da01c3772725dc9c9⟩,
  ⟨6,3,[0x8888888888880088, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x660d51c4b30386d6cef1c3386cd5999c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x70ed51c4b54386d6cef1c3386cc9991c3392d51c59c9392e2dc59c938e724e4b33710d519833066470d991c3246725d81c9⟩,
  ⟨6,5,[0xcc000000cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83626a8e25f03b0712e1dc4b54386e90f91c3386d6cef1c3386cc9991c3392e9cfc1c9392d51c59c9392e2dc59c938e724e4b33760491d8122710d519833066470d991c3772725dc9c9⟩,
  ⟨6,3,[0x88cc888888cc8888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x660e25c4b30386d64ee1c3386cd4e91c3392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x88cc888888cc8888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x710ec093388660ed59f330660e25c4b30386e90f91c3386d64ee1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8800888888008888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b7354660ed59f330660d51c4330386e90f91c3386d6dac9c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00cc0000],hints 0x6a8d51b1388660ed5c4b30660e1dc4330386d61ac1c3386d61ac1c3386cd4e91c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc00cccc00000000, 0xcccc0000cccc0000],hints 0x760d51b1354660d51c4b30660ed59f330386d6cef1c3386e90f91c3386cd4e91c3392d51c59c9392e9cfc1c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcc000000cc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x660e1dc4330386d61ac1c3386cd4e91c3392e2dc59c9392cc1c59c938e724e4b336a8d51c4b306b070dac1c36dc724931c9⟩,
  ⟨6,5,[0xcc000000cc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xe21d812b710cc1dab3e660e1dc4330386e90f91c3386d61ac1c3386cd4e91c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b33254ec094bb06a8d51c4b306b070dac1c3250724939c9⟩,
  ⟨6,4,[0x88008888888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470dc4354710d51c4b30712cc0e1b32386cc9c4354710d51c4b30712cc0e1b32386cc8e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xccc0ccc0c0c0c0c0, 0xcccc0000cccc0000],hints 0x1aa3886a8e2198354712cc1c4b30660e25aa3886a8e20e19c3660e2598389392d51c59c9716724e4b8b392cc1c59c9716724e4b8b⟩,
  ⟨6,4,[0xcc00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcccc0000cccc0000],hints 0x1dab54764d50e1b5b3bc70ce1bb577e70ce4b54716724e4bb9772724e39c9392ccd98354712cc1d833066a70ce91c3660725c59c9⟩
]
def nodesBlock19 : Array Node := #[
  ⟨6,4,[0xcc00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354710d50e1b5b3bc70ce1b3266470ce4b54716724e4b8b716724e39c9392ccdc4354710d519833066470d991c3716725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00cccc0000],hints 0x660e21983896a8d51c4b88712cc1aa330386d50e1b58710d6dac3543bc70dc41c3386cc0e1b32712cd5993303a470dc49c3392e20e4b8b6a8d51c5b88716725aa1c9392e24e4b8b660cc1c5b89716725981c971670ce39c9664724e49c3392e2d99333⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcccccc00cccc0000],hints 0x660d51c4b30760d51d9330386d6cef1c3386cd4e91c3386efdcd1c3392d51c59c9392cc1c59c9392ee5c71c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccc00cccc0000],hints 0x1aa354660e25c4b30660e25c4b30386d61ac1c3386d61ac1c3386cd4e91c3392e2dc59c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcc0000cccc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcc00cc00cc00cc00],hints 0x76acc0e1b353a470ce1bb068070ce4b30716724e4bb9772724e39c9392ccdaa330712cc08eb546b670cef1c36a8725c59c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198388660e25aa354712e21c4b306a8cc1d8134760489aa3542664c898bb06a8d509812f76aec198330386d50e1b58710d6dac3543bc70dc41c3386cc0e1b32712cd5993303a470dc49c33863a4e1bbf760ec1df92e68070dd81c3392e20e4b8b6a8d51c5b88716725aa1c9392e24e4b8b660cc1c5b89716725981c9392ec0e4bb925aee5dcbb07727244d1c971670ce39c9664724e49c3392e2d99333⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccc00cccc0000, 0xcccccccc00000000],hints 0x6a8ec1b1354660ec99f330660d51c4b30386e90f91c3386d6cef1c3386cd4e91c3392e9cfc1c9392d51c59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0xcc0000cccc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccc00000000],hints 0x660ed59f330386e90f91c3386cd4e91c3392e9cfc1c9392cc1c59c938e724e4b336a8ec1b13546a8cc1c4b306b670cef1c36a8725c59c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51e53626a8cc097b3e660d51c4b30760ec09bb5426cd51dab30386e90f91c3386d6cef1c3386cd4e91c3386efddf9c3392e9cfc1c9392d51c59c9392cc1c59c9392ee5dc9c938e724e4b33⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000, 0xcccccccccc00cc00],hints 0x4c1d8354710e21aa354760f29aa330660ec1dab3e710d51c4354386cc9991c3386e91d21c3386d6cef1c3386cc9991c3392e2dc59c9392e9dd39c9392d51c59c9392e2dc59c938e724e4b33⟩,
  ⟨6,3,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc8888cccc0088],hints 0x660d51c4b3066470ce1b32386cd5991c3392725c5b54684cc1c5b30386cc8e1b33⟩,
  ⟨6,4,[0x8888888800880088, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354710cc0e1b5b3bc70ce1b3566470dc4354716d51a1330716cc0e1b32386ccdd8354274d51dab30712cc0e1b32386cc8e49c9⟩,
  ⟨6,3,[0xc0c00000ccc0, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00],hints 0x660cc8e91d2392cc1c59c9686724e4b33660e259835438670d9935b392e2ce4b54⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc0c0c0c0ccc0ccc0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354710cc1aa13c6a8ec198389660ed5993886a8cc9983323a4748e19c3392d51c59c9392cc1c59c9772724e4bb9686724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc1d835423ad51dab30386d6cef1c3386cd4e91c3386ec1a01c3392d51c59c9392cc1c59c9392ee5dc9c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccc0000cccccc00],hints 0x1aa354660cc1c4bb5710e25c4bb5386cc9991c3386d61ac1c3386cc9991c3392e2dc59c9392e2dc59c9392e2dc59c938e724e4b33⟩
]
def nodesBlock20 : Array Node := #[
  ⟨6,5,[0xcc00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1dab88710f81aa3547c0e21c43b56a8d50e1b54386d61c435b6b0d50ef1c371070ce1bbe386cc9dab32664ef9991c376a70ce4b88392e2daa354716e21c59c96a8724e4bb5392e2ddf38b716ed5c59c977c725c59c338e725991c939270ce4b8b664ccdd8388710491aa35427ee21c43b06a8d509f12f660ec1dab30760cc9990ea38670c9eb32664ec0e19c3276e2dc5bb0392725d838b71626ce49c9⟩,
  ⟨6,5,[0xcc00cc00, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51e53626a8eb9da92f710d51c4354386e90f91c3386d6cef1c3386cc9991c3392e9cfc1c9392d51c59c9392e2dc59c938e724e4b33760ec1c4354710d519833066470d991c3716725c59c9⟩,
  ⟨6,5,[0xcc00cc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d83ca6a8eb9d8330660d51c4b30386e91d21c3386d6cef1c3386cd4e91c3392e9dd39c9392d51c59c9392cc1c59c938e724e4b3327cec1e5354794d51dab3074870dd21c374e725d39c9⟩,
  ⟨6,4,[0xcccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470ce4b54716724e4b30716724e39c9392ccdb135476acc19f33074870cf91c374e724fc1c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc000000000000, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xd51d8362286ec1e5354660ed59f330660d51c4b30660f81f0330386e90f91c3386d6cef1c3386f35e69c3386cd4e91c3392e9cfc1c9392d51c59c9392f85f09c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888880000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b6b070ce1b353a470ce4b5415e724e4b30712724e39c9392ccdc4354160d51c4b30712cc1b49c36d270dc59c9⟩,
  ⟨6,4,[0xc0c0c0c0c0c0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b6a870ce1b353a470ce4b54716724e4b30716724e39c9392ccdc43541f2d51c4b30712cc1ac1c3716725c59c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc000000, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354238cc1c435423ad51c4b30386d6cef1c3386cd4e91c3386e55ca9c3392d51c59c9392cc1c59c9392e2dc59c938e724e4b33⟩,
  ⟨6,4,[0xcccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccccccccccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470ce4b54716724e4b30716724e39c9392ccdd83546c4cc1c6b3074870daf9c36c4725b71c9⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccccccc0000],hints 0xa41436a8d89d8354660ec198389248e25c4bb0712cc0a3b306604ad983896c4e25c491e712cc1b1330386518e1b58760d61ac0f86b070dd81c3386d88e1b581fcd61ac3626b070c7a1c3386cc0e1b32712cd5993303a470dc49c3392ec0e4b8b16ee2dc5bb0716724a29c93922f8e4b8b6c4e2dc58b1716725b11c9392e24e4b8b660cc1c5b89716725981c971670ce39c9664724e49c3392e2d99333⟩,
  ⟨6,5,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000, 0xcccccccccccc0000],hints 0xec1d83546a8521e5362660e25c4b30660ed5dab30660e25c4b30386d61ac1c3386e91d21c3386d61ac1c3386cd4e91c3392e2dc59c9392e9dd39c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccccccc0000],hints 0x1aa354660e25c4b30660e25c4b30386d61ac1c3386d61ac1c3386cd4e91c3392e2dc59c9392e2dc59c9392cc1c59c938e724e4b33⟩,
  ⟨6,5,[0xcccc0000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xf21e53b0660ed59f330660e25c4b30386e90f91c3386d61ac1c3386cd4e91c3392e9cfc1c9392e2dc59c9392cc1c59c938e724e4b33296ec1aa354712cc1c4b306b070dac1c3716725c59c9⟩,
  ⟨6,4,[0x8888000088888888, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc0e1b5b3bc70ce1b353a470dc4354710d51c4b30712cc0e1b32386cc9c4354710d51c4b30712cc0e1b32386cc8e49c9⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xc0c0ccccc0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198354712cc1aa3886a8e2198389660e25aa3886a8e2198389660e24e19c3392d51c59c9392cc1c59c9716724e4b8b716724e4b8b⟩,
  ⟨6,4,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc000000cc00cc00, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x1c4354710d51c4354710d5198330386d6cef1c3386cc9991c3386cc9991c3392d51c59c9392e2dc59c9392e2dc59c938e724e4b33⟩
]
def nodesBlock21 : Array Node := #[
  ⟨6,5,[0xcccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000],hints 0x198388660e25aa354712e21c4b306a8cc0e1b54386d61c435b6b0d50ef1c371070ce1b30386cc9c4b35664cc0e91c371270ce4b88392e2daa354716e21c59c96a8724e4b89392e2d98330716e25c59c9660725c59c338e725991c939270ce4b8b664ccca59486c4ec1aa35429eed5dabb0660cc1d83b567c48998330760e91d20fa38670ca73a43e4ec0e19c329ae9dd3bb0392725d83a73f02d4e49c9⟩,
  ⟨6,5,[0xcccc00000000, 0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0xf20a4354660ed5dab30660d51c4b30386e91d21c3386d6cef1c3386cd4e91c3392e9dd39c9392d51c59c9392cc1c59c938e724e4b33760ec1e535476acc1dab3074870dd21c374e725d39c9⟩,
  ⟨6,6,[0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000],hints 0x2a2d50a8354298f29d83b0294f28a4b62288d51d8354284cc1d8330282ed4a03b5272ed5d833e270cc09ab30258cc1c433024ae25aa354242e25c4389236cc1aa33023070c8a9c321ce91d83a4218e90859f220870dd81c320470daa1c31fed61c435b1f6d61aa1de1ea70dc41c31d670d981c31cecc9c4b351c6cc9981d21b870dc49c31aa725d81c91a8e9c69ba7198e9dd81f8196724641c917e725c41c9170e2daa354168e2dc438b15c725aa1c9156725c49c914ce2d98330142e2dc4b8b13a725981c912ee2ce19c7126725991c911e724e19c9110e2d99333⟩,
  ⟨7,3,[0x4848484840404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bd3306a8dd5aa376660de99837b668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a40404040],hints 0x6e6d51aa3736f2cc198379660d51bcb30666ccdb337f6a8dcdaa376660de59837b668cd1dc1536a8dcdaa375660de59837a67edfdc638c⟩,
  ⟨7,4,[0x1a1a1a1a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51c1b5476acc1dab30760ccdb3333770cd1dc334⟩,
  ⟨7,4,[0x4040404040404040, 0x4848484800000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f4cc1aa3756a8dd99837a660deddc3546c4d51dcb3067ccc1dc38c762e319a35a6b4cd198334668d6999b34668ee0a9b34⟩,
  ⟨7,5,[0x4040404040404040, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660dfdd83d86fed51b9b546eccc1bcb306f6ec1dc3b82acd51b9b546eacc1bcb306f4ee1bfb8c2aaec0aa3b06a8dcdaa373660de598379666ccd9a334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5858585800000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30760d51b135476acc19f330666d65acb33660ccd99b59666ec1b3333668d69ad334660cd19a35a668ee1d8334666cd19a38c⟩,
  ⟨7,4,[0x58585858, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c6a8dcdaa373660de598379666dfd99bb0668ee19a3b8⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5858585858585858, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660ec0acbb02b0d51b9b546e6cc1bcb306f2ccdd8366666ccdacb59666cc199b336b2dfd99b34782ec19a3346b4d699a330668cd1ad3b8668ccd9a38c⟩,
  ⟨7,3,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a08085a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x808080800000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d50adb5476acc1dab306ccccddc334⟩,
  ⟨7,4,[0x8080808, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb306a8dcdaa376660de59837b668d69ad334660cd19a35a662cd19a37f710d51c4354712cc1c4b30666ccca9b34⟩,
  ⟨7,5,[0x808080808080808, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660dfdd83d86fed51b9b546eccc1bcb306f6cd1e0bb0668cd1ad35a668cc19a3346b4cc59a37f760575d815c710d51c4354712cc1c4b30666ccddc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a105a105a105a10, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee19e334668dcd9c334660cd19a35a666cd19a37b⟩
]
def nodesBlock22 : Array Node := #[
  ⟨7,4,[0x4848484848484848, 0x4a004a004a004a00, 0x5050505050505050, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354666ec1b3333666d65acb33660ed59f330660d51bcb30666cc199b596b4ee1dc35a6aed69ad375666cc599bb8668cd19835a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a10105a5a1010, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30666ec1b3333666d65acb33660ccd99b596b4ee1b0b5a6a8d699a334660de59835a666cc599b76⟩,
  ⟨7,4,[0x4848484848484848, 0x4a4a00004a4a0000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a5a5a00000000],hints 0x660ed59f330666ec1b3333660ccd99b596a8ec1b13546a8cc1bcb306b2ccdacb33668ee1dc334660cd19a37a666cd19a3b8668d69aa334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a10101010],hints 0x6a8ec1b1354660ed59f330660d51bcb30666dfdb3333666d65acb33660ccd99b59760ee19a3346a8dcdaa375660de59837a666cc599bb8⟩,
  ⟨7,4,[0x4848484848484848, 0x4a4a4a4a00000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59760d51b135476acc19f330760ccdb3333668d69ad334660cd19a35a666cd19a38c668ee1dc334⟩,
  ⟨7,4,[0x1010101010101010, 0x4848484800000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bd330666d6dacb3366acd599b59770d51b1354772cc19f330770ccdb3333668d69ad3346b4cd19a330718cd1e0b34⟩,
  ⟨7,5,[0x1010101010101010, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660ccdd8366666ccdacb59666cc199b336b2ec1dc3b82cad51b9b546eacc1bcb306f4cc599bb82c8ec0b1bb02c4d50b0b542c0cc0afb306feccd9a334⟩,
  ⟨7,3,[0x4848484848484848, 0x5850585050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,3,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a48005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4800480000000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d50b435476acc1d83332ceccddc334⟩,
  ⟨7,4,[0x48004800, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x6fcd51bcb54666d65acb336b2ccd99b596a8d69ad3736b4de5bd35a666d6999b7f710d51c4354660cc199b59666d659a334⟩,
  ⟨7,5,[0x4800480048004800, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8de5edbb06f2df9aa3796a8ccdd8366666ccdacb59666d6599b336b2d69e7bb06b4d51ad35a6e6d69bcb7a666d6999b7f7605a9d8169710d51c4354660cc199b59666d659a334⟩,
  ⟨7,4,[0x4848484848484848, 0x5040504050405040, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bdb30666ec1b3333666d65acb33660ccd99b59668ee1dc334668dcdaa334660cd19a37b666cd19a38c⟩,
  ⟨7,4,[0xa080a080a080a08, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51b9b30668ee1dc334668d6dad33466acd59a35a666d99d8333666d65acb336b2ccd99b30718cd199b34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a4800005a480000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51b9b30666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69aa334660cd19a37a666cd19a38c⟩,
  ⟨7,4,[0x5a4800005a48, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a5a5a00000000],hints 0x660ed5c0330666ec1b3333660ccd99b59668ee1b0b34660cd19a35a666cd19a38c6a8d89d8354660df998354666d6599b59668d699a35a⟩
]
def nodesBlock23 : Array Node := #[
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a485a4800000000, 0x5a5a00005a5a0000],hints 0x760d51b1354660d51bcb30660ed59f330666d65acb33666ec1b3333660ccd99b59668d69ad334668ee1dc334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a485a48, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51b9b30666d65acb33660ccd99b59668dcdaa334660cd19a37a666cd19a38c6a8d89aa3b0660de5983b5666d9999bb0668d699a3b8⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a485a485a485a48, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8ec0b8bb02e0d50b7b542dccc1dab3e660cc1aa373660de598333760d9999b336b2d659996d666cccb6330666ccdacb34770ee19a3346e6d519a35a668cc19a37a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00480048],hints 0x6e6d51aa3736f2ed5983306fcd51bcb54666d65acb33666d65acb336b2ccd99b59668d69dc334668dcdaa33465ecd19a379666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a125a1200000000, 0x5a5a00005a5a0000],hints 0x760d51c1b54660d51bcb30660ed5d8330666d65acb33666ec1ec333660ccd99b59668d69ad334668ee1dc334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x48004800480048, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8de5edbb06f2df9aa3796a8ccdd8366666ccdacb59666d6599b336b2cd1dc3b8668cd1b9b54668cbd9a379666cd19a38c2e8ec0b9bb06a8dcdaa373660cc1acb336b2ccdad334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a12001200],hints 0x6a8dcdb9b54660de59f330660d51b9b30666dfdbfb33666d65acb33660ccd99b596b4ee19a3346a8d69ad373660cbd9835a666d6999b7f⟩,
  ⟨7,4,[0x4848484848484848, 0x485a485a00000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59760d51b135476acc19f330760ccdb3333668d69ad334660cd19a35a666cd19a38c668ee1d8334⟩,
  ⟨7,5,[0x1200120012001200, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa373660ccdd8366666ccdacb59666cc199b336b2d69e7bb06b4d51ad35a6e6cbd9835a666d6999b7f2eeec0bb3b06e6d51b9b546f2cc1bfb336feccd9a334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a48480000],hints 0x6a8d51b1373660e25c4b30660df9bcb30666d65acb33666d65acb33660ccd99b59668d69dc334668dcdbab34660cd19a379666cd19a37f⟩,
  ⟨7,4,[0x12125a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51b135476acc19f330760ccdec333770cd1dc334⟩,
  ⟨7,5,[0x4848000048480000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xdcdd83836e6cc1dab3e660cc1bf379660ccdd8366666ccdacb59666cc199b336b2cd1dc3b8668cd1b9b75660cd19a379666cd19a37f2f4ec0bcbb06a8d51c4b30712cc1acb336b2ccdad334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050404050504040, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30666ec1b3333666d65acb33660ccd99b596b4ee1dc35a6a8d69ad376660de59835a668cd199b8c⟩,
  ⟨7,4,[0xa0a08080a0a0808, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30668f059fb34668d6dad33466acd59a35a666d99d8333666d65acb336b2ccd99b30718cd199b34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a0048005a004800, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30666ec1b3333666d65acb33660ccd99b596b4f3dd835a6aed69ad375668cd19835a666d6999b8c⟩,
  ⟨7,4,[0x5a0048005a0048, 0x4848484848484848, 0x5050505050505050, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1c0354666ec1b3333666d65acb33668ee59e334668d69ad33466acd59a38c660cf9dab30660df9aa3306b2ccd983336b4cd198334⟩
]
def nodesBlock24 : Array Node := #[
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a484800000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee1d8334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a5a4848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b596a8d69ad375660de59835a666d6999b8c6a8dcdaa3b0660cf9983b5666d9999bb0668cd1ad3b8⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a48485a5a4848, 0x5a5a5a5a00000000],hints 0xec0c0bb0300d51d83626a8dcdaa33076acf99817f660cc0bf3306a8de598333760d999997d666cccbe3336b2d6599b30666ccdacb5a79eec1ad334668d51ad375660de59835a666d6999b8c⟩,
  ⟨7,3,[0x4848484848484848, 0x5050585850505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x484800000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c6c4d51dab3067ccc1d8333306ccddc334⟩,
  ⟨7,4,[0x4848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660df9bcb30666d65acb33660ccd99b596a6d69ad373660de59835a666d6999b8c6a8d5198379660de599b59666d659a334⟩,
  ⟨7,5,[0x484800004848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xdcdd83836e6cc1dab3e660cc1bf379660ccdd8366666ccdacb59666cc199b336b2d69e7bb06b4d4dad373660de59835a666d6999b8c760615d81846a8d5198379660de599b59666d659a334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a12120000],hints 0x6a8dcdb1354660de5bcb30660d51bcb30666dfdbfb33666d65acb33660ccd99b59668ee1ad334668d4daa334660cd19a379666cd19a37f⟩,
  ⟨7,4,[0x4848484848484848, 0x48485a5a00000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59760d51b135476acc19f330760ccdb3333668d69ad334660cd19a35a666cd19a38c668ee1dc334⟩,
  ⟨7,5,[0x1212000012120000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660ccdd8366666ccdacb59666cc199b336b2cd1dc3b8668d4daa334660cd19a379666cd19a37f310ec0c3bb06e6d51bcb306f2cc1bfb336feccdad334⟩,
  ⟨7,4,[0x48484848, 0x4848484800000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d65dc35477ad51dcb30770cc1dc333762ccd9a35a6b4cd198334668d6999b34668e31d8334⟩,
  ⟨7,4,[0x48484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d65aa3736a8dcd98379660de599b7f666dfdaa3736a8dcd98379660de599b7f666dfd9a334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5858585850505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc1aa3736a8dcd98379660de5aa3736a8dcd98379660de599b33668d69ad334660cd19a35a770cd19a1536cccd19a3b1⟩,
  ⟨7,4,[0x120012005a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1b9b546e6d5199b596b2ccdacb33666d659a35a6b4cd1ad334668d6999b34668e31b9b546e6d5198330666d6599b59668d699a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a48485a5a0000],hints 0x1aa354660de5bcb30660de5bcb30666d65acb33666d65acb33660ccd99b59668d69ad334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x4848484800000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198373660de5aa3546f2dcdbcb306a8cc199b54666d65b9b596b2d51acb336e6ccdacb30660ccdbcb33666cc199b596f2d659a354668d69b9b5a6b4d51ad3346e6cd1ad330660cd1bcb34668cc19a35a6f2d68b2b33666cd1bfb34668ccd9a1566fee31d83ca760611aa35431cf29b13b06a8d50c6bb576aec198330760ed59f169660cc1d83ce76057199b33318f39b33b0666cccc598a770ec19a334⟩
]
def nodesBlock25 : Array Node := #[
  ⟨7,5,[0x4848484800000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51e53836a8cc1dabb5660cc1aa379660ccde73ce666ccdacb59666cc199b336b2cd0c5341668d69ad334660cd19a35a666cd19a38c760ec1e5354794d51dab3076acc1e733379cccddc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000, 0x5a5a5a5a48484848],hints 0x62dd83736a8d51b9b54760d89aa379660cc1bcb3076acf9983306a8de59837f666ccdbfb33760d9999b336b2d6599b30666ccdacb34668ec1dc3416a8dcdaa373660de598379666dfd99b7f⟩,
  ⟨7,4,[0x4848484800000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d659a35a6b4cd198334668d6999b34668e31d83546c4d51dab3067ccc1d83336ccccddc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5050505058585858, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc1aa3736a8dcd98379660de599b596b2ccd98333666d65bfb33668d69ad334660cd19a35a770cd19a3b8666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a0012001200, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546e6cc1b9b546e6d51bcb30666d65acb33660ccd99b59666dfdbfb336a8d69ad373660cbd9835a6b4ee19a334666d6999b7f⟩,
  ⟨7,3,[0xa0a00000a0a0808, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30668d6dad33466acd59a35a666d65acb336b2ccd99b30718cd199b34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a00005a5a4848],hints 0x1b9b5467ccc1983b5660d51bcb3032accd99bb0666d65acb33660ccd99b59668cd1ad3b86a8d69ad375660de59835a666d6999b8c⟩,
  ⟨7,5,[0x48484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198373660de5aa3546f2dcdbcb306a8cc199b54666d65b9b596b2d51acb336e6ccdacb30660ccdbcb33666cc199b596f2d65dc3546a8f3db9b7379ed51aa3b86e6dcde7b30660ee1bcb79770cc1983cf6f2de5dc333666f05bfb7f782ccd99bb86fedfdd83546a8615b9b7332cd51aa3b06e6dccca330660ec1bcb79760cc19816a6f2de5d8333666575bfb7f326ccd99bb06fedfcc918a668ec1dc334⟩,
  ⟨7,5,[0x48484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51e53836a8cc1dabb5660cc1aa379660ccde73ce666ccdacb59666cc199b336b2ebddc18a6a8dcdaa373660de598379666dfd99b7f760ec1aa3736a8dcd98379660de599b7f666dfd9a334⟩,
  ⟨7,5,[0x1212121200000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660ccdd8366666ccdacb59666cc199b336b2ebdd8334668d69ad334660cd19a35a666cd19a38c324ec1ecb547b2d51edb307b6cc1efb337beccddc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a50005a5a5000, 0x5a5a5a5a00000000],hints 0x6a8ec1b13546f2ed5dab79660cc1bcb546b2ec1b3359666ccdacb7366ecddbdb59668ee1dc3346a8cd19a375670cd19a35a6b2cd19a376⟩,
  ⟨7,4,[0xa5a00000a5a0000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a5a5a00000000],hints 0x660ed5ccb30666ec1b3333660ccd99b59668ee1dc334660cd19a35a666cd19a3b86a8ec1b13546a8cc1bcb306b2ccdacb336b4cd1ad334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50005000],hints 0x6a8ec1b1354660cc19f3796fcd51bcb54666ccdb33596a8d65acb736b2de5bdb596b4cd19a35a668d69ad3346b4cd19a35a6b2cd19a3b8⟩,
  ⟨7,4,[0xa5a0a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51b135476acc19f330760ccdb3333770cd1dc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5000500050005000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8de5dabb56f2df9aa3796a8d65d83666b2d51acb596e6d65bcb7b33aec0ce3b0336d50cd354660cc199b33668ee1dc334668d69ad3346b4cd19a35a6b2cd19a3b86b4cd19a35a⟩,
  ⟨7,4,[0x4840484048404840, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ef99f330660d51bd330666ec1ec333666dcdaa333660ccd99b7b668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩
]
def nodesBlock26 : Array Node := #[
  ⟨7,4,[0x1210121012101210, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ee59f330660d51b9b30666ec1b2333666d6dacb3366acd599b59668ee1dc334668d69ad3346b4cd19a330718cd19a333⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5000005a500000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51b9b30666ec1ec333666d65aa333660ccd99b7b668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a5000005a50, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a5a5a00000000],hints 0x660ef9c0330666ec1b0333660ccd99b59668ee1dc334660cd19a35a666cd19a38c6a8d89d8354660df998354666d6599b59668d699a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a505a5000000000, 0x5a5a00005a5a0000],hints 0x760d51b1354660d51bcb30660ed59f330666d65acb33666ec1ec333660ccd99b59668d69ad334668ee1dc334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a505a50, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51b9b30666dcdaa333660ccd99b7b668d69ad334660cd19a35a666cd19a38c6a8d89aa3b0660de5983b5666d6599bb0668ee19a3b8⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a505a505a505a50, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8ec0d23b0346d50d1354342cc1df33e660cc1aa373660de598333760f6199b336e6d5199b59666cc199b7b668ee1dc334668d69ad334340cd19a19f660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00500050],hints 0x6e6d51aa3736f2ed5983306fcd51bcb54666d65b3333666dcdaa33365cccd99b79668d69ad334668d69ad3346b4cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a0a5a0a00000000, 0x5a5a00005a5a0000],hints 0x760d51c1b54660d51bcb30660ed5dab30666d65acb33666ec1b3333660ccd99b59668d69ad334668ee1dc334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x50005000500050, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8de5dabb56f2df9aa3796a8ccdd83d8666ccdb9b54666cb999b79668ee1dc334668d69ad3346b4cd19a35a666cd19a38c34eec0d33b06a8dcdaa373660cc1acb336b4cd1ad334⟩,
  ⟨7,4,[0xa000a0000000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51c1b5476acc1ec333770cd1dc334⟩,
  ⟨7,3,[0x4848484840484048, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb306a8d65acb76660cb998359668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0xa000a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51b9b306a8d65acb73660cb998359668d69ad334660cd19a35a6b2cd19a3b86e6d51b9b546f2cc199b33354cd1d8334⟩,
  ⟨7,5,[0xa000a000a000a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1df33e660cc1aa373660d65d83666b2d51acb596e6cb998359668ee1dc334668d69ad334660cd19a35a6b2cd19a3b87606add81a96e6d51b9b546f2cc199b33770cd1dc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a505a005a505a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6e6ec1c1b73660ed59f330660d51bcb30666ec1ee333666d59bdb33660ccd99b79668ee1dc334668d699c334660cd19a37a666cd19a37b⟩,
  ⟨7,4,[0xa005a000a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1ccb54666ec1cdb33666d65acb33668ee1dc334668d69ad334666cd19a3b8660ed59f330660d51bcb30666cc199b59668cc19a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50500000],hints 0x6a8d51b1373660ed59f330660df9bcb30666d65b3333666dcdbb333660ccd99b79668d69ad334668d69ad334660cd19a35a666cd19a3b8⟩
]
def nodesBlock27 : Array Node := #[
  ⟨7,4,[0xa0a5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51b135476acc19f330760ccdb3333770cd1dc334⟩,
  ⟨7,3,[0x4848484840404040, 0x5050000050500000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x19837e6f4cc1aa354736cc1bdb30668d69ad33466acd59a35a668d69ad334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050000050500000, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x6e6ccdbb333666cc199b79660df9bcb306b2ccdaa354736cc1ee330666cd19a1b1668d69ad334660cd19a35a668d69ad334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050000050500000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xdcdd83836e6cc1dab3e660cc1bf379660ccdd81b2666ccdb9b76660ccd99b79360ec0d7bb06a8d50d733035acc1acb33668ee1dc334668d69ad334660cd19a35a666cd19a3b8668d69ad334⟩,
  ⟨7,3,[0x4848484848484040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb306a8d65acb76660de598359668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,3,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005000, 0x5a5a00005a5a0000],hints 0x660d51bcb306acd65acb76666ccd98359668d69ad334660cd19a35a6b2cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a5a5a5050],hints 0x6e6d51d83306606d5983546f2cc199b336a8d65acb76660de598359760cd19a1b4668d69ad334660cd19a35a6b2cd19a38c⟩,
  ⟨7,3,[0x4848484848484848, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0xa0a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c706d51dab3076acc0dbb33770cd1dc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a50505a5a5050, 0x5a5a5a5a00000000],hints 0x6e1d81b6760d51d83626a8dcdaa33076acf9983b5660cc1dab306a8de598359760d99acb33666d51acb76660de598359668ee1dc334770cd19a3b8668d69ad334660cd19a35a6b2cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00005050],hints 0x6e6ec1aa3546f2cc198379660df9bcb30666ccdb33596a4d65acb73660de5983596b4cd19a35a668d69ad334660cd19a35a6b2cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a0a0a00000000],hints 0x6a8ec1c1b54660ed5dab30660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x505000005050, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xdcdd83836e6cc1dab3e660cc1bf379660d65d83666b2d49acb73660de598359668ee1dc334668d69ad334660cd19a35a6b2cd19a38c376ec0dd3b06a8d5198379660de599b33668d699a35a⟩,
  ⟨7,4,[0x4a4a48484a4a4848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bd330666ec1b2333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4040484840404848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ed59f330660d51bd330666ec1ec333666d49aa333660ccd99b7b668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a0a0a0000],hints 0x6a8dcdb1354660de5bcb30660d51bcb30666ec1acb33666d49aa333660ccd99b79668ee1dc334668d69ad334660cd19a35a666cd19a3b8⟩
]
def nodesBlock28 : Array Node := #[
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x50505a5a00000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30760d51b135476acc19f330666d65acb33660ccd99b59666ec0dbb33668d69ad334660cd19a35a668ee1dc334666cd19a38c⟩,
  ⟨7,3,[0xa0a00000a0a0000, 0x4848484840404040, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f4cc19a35b6b4cd19ab35668d69bb3546f6cc1bd330718cd1acb34⟩,
  ⟨7,4,[0xa0a00000a0a0000, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x1a93336a8ccd99b30666de5983546f2cc199b346687059a35a6b4cd198334668d68dbb336b2ccdb9b546f2cc1bcb307b0cd1b2334⟩,
  ⟨7,5,[0xa0a00000a0a0000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa379660ccdd81c2666d49aa333660ccd99b79668ee1dc334668d69ad334660cd19a35a666cd19a3b8380ec0dfbb06e6d51bcb306f2cc1acb3337ccd0deb34⟩,
  ⟨7,4,[0xa0a0a0a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d659a35a6b4cd198334668d6999b34668e31d8354706d51dab3076acc1b3333770cd1dc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505000000000, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83836a8cc1dabb5660cc1aa379660ccdd8366666d65acb33660ccd99b5938cec1e5354794d51df33077ccc1e7333668ee1dc334668d69ad334660cd19a35a666cd19a38c668f05e0b34⟩,
  ⟨7,4,[0x4848484840404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660dd59837a6a8d51bd3756f4cc1aa330382d51aa38c6eadd5c63546a86c5bab766cccc19838c6f4de9c6330660d99bd37b668d519a35a6ead69ad3546b4cd1bab346b4cc1983346f4cd19a330668d69bd35a770d9999b34718cd19a366668ee1c638c⟩,
  ⟨7,4,[0x4848484840404040, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc1aa3736a8dd998379660dedaa3736a8dd598379660de9b337f718e31aa3736a8dcd98379660de599b336ccdfd9a334⟩,
  ⟨7,4,[0x4848484840404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x6ead51aa3756f4cc19837a660d51bd330718e31aa3756a8dd59837a660de9d8334668d69ad334660cd19a35a67ecd19a3b8⟩,
  ⟨7,4,[0x1212121210101010, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x6ead51aa3756f4cc19837a660d51bd330666ccdaa3756a8dd59837a660de8a9b34668d69ad3346b4cd19a330770cd19a33f⟩,
  ⟨7,4,[0xa0a0a0a00000000, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x1acb336b2ccd99b30666d65983546f2cc199b34668e319a35a6b4cd198334668d69d83337b4d51b035476ecc19db30770cd19fb34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a0050005000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1bf3546f2d51d8354706d51983306a8d65acb736b2de5bdb59666ccdec359668d69ad3346b4cd19a35a6b4cd19a35a6b2cd19a3b8⟩,
  ⟨7,4,[0x5a5a00005050, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x19837e6f2cc1a93596b2dcd98379660d659a35a6b4cd198334668d69acb34668e31aa354660de598379666cccdbb59668d699a35a⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x1b99d56e6d51d83546a86d9aa373760dcdbcbb06f2cc0d5b30660ec1983793a6de598373660de5aa3546f2dcdbcb306a8cc0e89c6666d99d8333384d51aa3666e6dcdb33546a86c9b9b736cccc1983d86f2de5ec330660d99bcb7939eec1d83342bacd19a3b0668734e59ca668d519a35a6e6d69ad3546b4cd1b9b346b4cc1983346f2cd19a330668d69bcb5a770d999fb347b0cd19a366668ee1ec3b8⟩,
  ⟨7,4,[0x4848484840404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8f29b1354660ed59f330660d51bd330718f39b338c6a8dd5aa376660de99837b668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x1212121210101010, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b1354660ee59f330660d51bd330666ec1b3333666d6dacb3366acd599b59668ee1dc334668d69ad3346b4cd19a330718cd19a333⟩
]
def nodesBlock29 : Array Node := #[
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000, 0x5a5a5a5a50505050],hints 0xec1d83736a8d51b9b54794d89aa379660cc1bcb3076acf9983306a8de598333666745e73666a8dcdaa373660de5983793b2cd19a1d8668ee1dc334668d69ad334660cd19a35a770cd19a3b8⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a50505050],hints 0x1b9b546a8dcdbcb30660de5983546f2cc199b336a8dcdaa373660de598379760cd19a153668d69ad334660cd19a35a67ecd19a3b8⟩,
  ⟨7,5,[0x50505050, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83836a8cc1dabb5660cc1aa379660ef1e73b06a8dcdaa373660de598379668ee1dc334668d69ad334660cd19a35a770cd19a3b83b6ec1aa3736a8dcd98379660de599b33668ee19a3b8⟩,
  ⟨7,4,[0x4040404048484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d65aa3736a8dcd98379660de599b7f666dfdaa3736a8dcd98379660de599b7f666dfd9a334⟩,
  ⟨7,4,[0x4848484848484848, 0x500050005a005a00, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1b9b546e6d5199b596b2ccdacb33666d65b9b546e6d5198330666d6599b59668d69ad3346b4cd19a35a666cd19a38c6b4cd19a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a0a0a5a5a0000],hints 0x1aa354660de5bcb30660de5bcb30666d65acb33666d65acb33660ccd99b59668d69ad334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0xa0a0a0a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198373660de5aa3546f2dcdbcb306a8cc199b54666d65b9b596b2d51acb336e6ccdacb30660ccdbcb33666cc199b596f2d659a354668d69b9b5a6b4d51ad3346e6cd1ad330660cd1bcb34668cc19a35a6f2d69dc333666cd1bfb34668ccd9a3b86fee31d83d97606e1aa3543c6f65c1bb06a8d50f0bb576aec198330760ed5da9a9660cc0ed9d16ccec199b333beee1dc3b0668cd1d83b87705719a334⟩,
  ⟨7,5,[0xa0a0a0a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51e53626a8cc1dab3e660cc1aa379660ef0e8b33666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c760ec1ecb547b2d51dab3076acc1e7333770cd1dc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a5a000000],hints 0x6a8dcdb1354660de59f330660d51c1b30666dfdbfb33666d65acb33660ccd99b59668e59cb334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c760d51b135476acc19f330760ccdb3333770cd1dc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a0000005a000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8cc1dab3e660cc1aa3ba3ceec0f33b06e6d51bcb30666ec1b3333666d65acb33660ccd99b59666dfdbfb33668ee1dc334668d69ad334660cd19a35a668e59cb334666cd19a38c⟩,
  ⟨7,4,[0x4848480048484800, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6e6ec1c1b736f2f6dd83796fcdf9bcbba666ec1b3333666d65acb336b2ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x1212120012121200, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b0b54660ee59e330660d51bcb30666ec1b3333666d6dacb3366acd599b59668ee1dc334668d69ad3346b4cd19a330718cd19a333⟩,
  ⟨7,4,[0x4848484848484848, 0x5050500050505000, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6e6ec1c1b736f2edddbb796fcdf9bcbb7666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69ad3346b4cd19a35a666cd19a38c⟩,
  ⟨7,4,[0xa0a0a000a0a0a00, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1b0354660ef99db30660d51bcb30668ee1dc334668d6dad33466acd59a35a666d99d8333666d65acb336b2ccd99b30718cd199b34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a0000000000],hints 0x6a8ec1c1b54660ed5d8330660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩
]
def nodesBlock30 : Array Node := #[
  ⟨7,4,[0x5a5a5a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x6e6de5bcbb5666d65acb336b2ccd99b59668d69ad3346b4cd19a35a666cd19a38c6a8d51b9bb0660cc1bcbb5666d9999bb0668ee19a3b8⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a005a5a5a00, 0x5a5a5a5a00000000],hints 0xec0f73b03dadcdd83836e6d51aa3797b6ec1bcb30660dcdbcbba666ec1b33333d8ccd999eb666d65acb336b2ccd99b59668ee1dc3343d4cd19a1e9668d69ad3346b4cd19a35a666cd19a38c⟩,
  ⟨7,3,[0x4848484848484848, 0x50505a5050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x5a0000000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c706d51dab30760cccf8b33770cd1dc334⟩,
  ⟨7,4,[0x5a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x6fcd51bcb54666d65acb336b2ccd99b59668d69ad3346b4cd19a35a666cd19a38c6e6d5198330666d6599b59668d699a35a⟩,
  ⟨7,5,[0x5a0000005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83626a8de5edbb06f2df9bcb54666ec1b3333666d65acb336b2ccd99b59668ee1dc334668d69ad3346b4cd19a35a666cd19a38c7607d5d81f36e6d5198330666d6599b59668d699a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a005a0000],hints 0x6a8d51b1373660ed5bcb30660df9b9b30666d65acb33666d65acb33660ccd99b59668d69ad334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a005a5a00000000, 0x5a5a00005a5a0000],hints 0x760d51b1354660d51bcb30660ed59f330666d65acb33666ec1ec333660ccd99b59668d69ad334668ee1dc334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x5a0000005a0000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xdcdd83836e6cc1dab3e660df9b9b30666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c3f4ec0fcbb06a8d51bcb306b2ccdacb336b4cd1ad334⟩,
  ⟨7,4,[0x48004848484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d65aa3736a8dcd98379660de599b7f666dfdaa3736a8dcd98379660de599b7f666dfd9a334⟩,
  ⟨7,3,[0x4840484040404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bd3306a8dd5aa376660de99837b668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a505a5050505050, 0x5a5a00005a5a0000],hints 0x1aa3736a8dcd983546f2cc1bcb30660de5aa3736a8dcd99b33660de598379668d69ad334760cd19a1fd660cd19a35a67ecd19a3b8⟩,
  ⟨7,4,[0x5a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a0000000000, 0x5a5a00005a5a0000],hints 0x1dab54764d5199b596b2ccd99bb576eccd9a35a6b4cd19a3b9770cd199b34668e31983546f2cc1d8330666cc199b59668cc19a35a⟩,
  ⟨7,4,[0x5a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1b9b546e6d5199b596b2ccdacb33666d659a35a6b4cd1ad334668d6999b34668e31b9b546e6d5198330666d6599b59668d699a35a⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a005a5a0000],hints 0x1aa354660de5bcb30660de5bcb30666d65acb33666d65acb33660ccd99b59668d69ad334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a0000000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198373660de5aa3546f2dcdbcb306a8cc1d83d97607cdaa354402f65c1bb06a8d51001ff76aec198330666d5199b596e6d65acb546b2ccdb9b336b2cc1983336f2ccd99b30666d65bcb596666a599bdf760ec1ef9fe7b0ccdd8333668d519a35a6e6d69ad3546b4cd1b9b346b4cc1983346f2cd19a330668d69bcb5a668ec19a3b83f8ee1dc3b0770cd0b4b34770ccd99b346fecd19a333668ee1bfb8c⟩
]
def nodesBlock31 : Array Node := #[
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a0000000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51e53626a8cc0ffb3e660d51bcb30760ec1ecb547b2d51dab30666f39b3333666d65acb33660ccd99b59666f7defb33668ee1dc334668d69ad334660cd19a35a668ee1dc334666cd19a38c⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000, 0x5a5a5a5a5a005a00],hints 0x801d83546e6dcdaa354760e0daa330660ec1dab3e6e6d51b9b546b2ccd99b59666ec1e7333666d65acb336b2ccd99b596b4cd19a35a668ee1dc334668d69ad3346b4cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484800480048, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1bf3546f2d5199b596b2ccdacb33666d659a3736a8cd197b34668de599b34668e31aa3736a8dcddab79660cc1acb336b2ccdad334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x505050505a505a50, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546e6cc1aa3836a8ec198379660ed599b736a8ccd98333666dedacb33668d69ad334660cd19a35a770cd19a3b8666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a0000000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc1d8354706d51dab30666d65acb33660ccd99b59666ec1ec333668d69ad334660cd19a35a668ee1dc334666cd19a38c⟩,
  ⟨7,3,[0xa0a00000a0a0a00, 0x4848484848484848, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30668d6dad33466acd59a35a666d65acb336b2ccd99b30718cd199b34⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a00005a5a5a00],hints 0x1aa354660cc1bcbb56e6de5bcbb5410ccd99bb0666d65acb336b2ccd99b59770cd19a3b8668d69ad3346b4cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x5a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1dab736e6f6daa3547b6dcdb9bb56a8d5199b54666d65b9b596b2d51acb336e6ccdacbbe6b2ccddab33666ef999b5976ad659a354668d69b9b5a6b4d51ad3346e6cd1ad3b56b4cd1edb34668ed59a35a7b6d69dc333666cd1bfb34668ccd9a3b86fee31d83736e67d5aa354412dcdb9bb06a8d51039ff660ec1dab30760ccd999ab6b2d6503333666ec1acb5940acd19a3b06b4d69d83346685a9ad35a⟩,
  ⟨7,5,[0x5a005a00, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51e53626a8eb9da9ff6e6d51b9b54666f39b3333666d65acb336b2ccd99b59668ee1dc334668d69ad3346b4cd19a35a666cd19a38c760ec1b9b546e6d5198330666d6599b59668d699a35a⟩,
  ⟨7,5,[0x5a005a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d83836a8eb9d8330660d51bcb30666ec1e7333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c40eec1e5354794d51dab3079cccde733379ecd1e7b34⟩,
  ⟨7,4,[0x5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d659a35a6b4cd198334668d6999b34668e31b135476acc19f330760cccdbb33770cd1dc334⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a000000000000, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xd51d836241aec1e5354660ed59f330660d51bcb30660f6dedb30666ec1e7333666d65acb33666f39e7333660ccd99b59668ee1dc334668d69ad334668f3de7b34660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848480000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x19837e6f2cc199b596b2ccd98333666d659a3736eacd198334668de599b34668dfdaa3546c4dcdc4b30712cc1acb336b2ccdad334⟩,
  ⟨7,4,[0xa0a0a0a0a0a0000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b526a8ccd98333666de59a35a6b4cd198334668d6999b34668ee1b9b54706d51bcb306f2cc1acb33770cd1dc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a000000, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198354706cc1b9b54706d51bcb30666d65acb33660ccd99b59666dfdbfb33668d69ad334660cd19a35a668e59cb334666cd19a38c⟩,
  ⟨7,4,[0x5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a5a5a5a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d659a35a6b4cd198334668d6999b34668e31d83546c4cc1c0330706ccdb0333706cd1b0b34⟩
]
def nodesBlock32 : Array Node := #[
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a5a5a0000],hints 0x10920d6a8d89d8354660ec1983793eade5bcbb06f2cc108b30660e0d983796c4de5bcb836f2cc1b133066684199b59760d65ac9b66b2ccdd8333666d8999b59706d65acb626b2ccdc1b336b2cc1983336f2ccd99b30666d65bcb59668ec19a35a30ad69ad3b06b4cd107b34668d899a35a706d69ad3626b4cd1c1b346b4cc1983346f2cd19a330668d69bcb5a770ccd99b346fecd19a333668ee1bfb8c⟩,
  ⟨7,5,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000, 0x5a5a5a5a5a5a0000],hints 0xec1d83546a8849e5362660de5bcb30660ed5dab30660de5bcb30666d65acb33666f39b3333666d65acb33660ccd99b59668d69ad334668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a5a5a0000],hints 0x1aa354660de5bcb30660de5bcb30666d65acb33666d65acb33660ccd99b59668d69ad334668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x5a5a0000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xf21e53b0660ed59f330660de5bcb30666ec1e7333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c42aec1aa3546f2cc1bcb306b2ccdacb336b4cd1ad334⟩,
  ⟨7,4,[0x4848000048484848, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc199b596b2ccd98333666d65aa3736a8dcd98379660de599b7f666dfdaa3736a8dcd98379660de599b7f666dfd9a334⟩,
  ⟨7,3,[0x4040484840404040, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f4cc1aa3756a8dd99837a660ded9a35a6b4cd198334668d6999b34⟩,
  ⟨7,3,[0x1010121210101010, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f4cc199b5b6b2ccd9ab35666d659a35a6b4cd1ad334668cc1c6334⟩,
  ⟨7,4,[0x4848484848484848, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660dcd983796a8d51bcb736f2cc1aa330666d5199b596e6d65acb546b2ccdb9b336b2cc1983336f2ccd99b30666d65bcb59668d519a35a6e6d69ad3546b4cd1b9b346b4cc1983346f2cd19a330668d69bcb5a432ccd99b346fecd19a333668861bfb8c⟩,
  ⟨7,4,[0x5a5a00000000, 0x4848484848484848, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c6c0d51dbb30676cc1d8333770cd19fb34⟩,
  ⟨7,3,[0x4040484840404040, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bd3306a8dd5aa376660de99837b668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1983546f2cc1aa3736a8dcd98379660de5aa3736a8dcd98379660de599b33668d69ad334660cd19a35a760cd19a21c67ecd19a3b8⟩,
  ⟨7,4,[0x5a5a00000000, 0x4848484848484848, 0x5050000050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x660d51bcb30666d65acb33660ccd99b59668d69ad334660cd19a35a666cd19a38c706d51dbb3076ecc0dbb33770cd1dc334⟩,
  ⟨7,4,[0x4848484848484848, 0x5050505050505050, 0x5a0000005a005a00, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x1b9b546e6d51b9b546e6d5198330666d65acb336b2ccd99b596b2ccd99b59668d69ad3346b4cd19a35a6b4cd19a35a666cd19a38c⟩,
  ⟨7,5,[0x5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000],hints 0x198373660de5aa3546f2dcdbcb306a8cc199b54666d65b9b596b2d51acb336e6ccdacb30660ccdbcb33666cc199b596f2d659a354668d69b9b5a6b4d51ad3346e6cd1ad330660cd1bcb34668cc19a35a6f2d69dc333666cd1bfb34668ccd9a3b86fee310aa126c4ec1aa35443eed5dabb0660cc1d83b567c7cd98330760879d81b8666ccd0ea1b434ec199b3342eee1dc3b0668cd1d83b87706119a334⟩,
  ⟨7,4,[0x4848484848484848, 0x50505a5a50505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8f29b0354660edd9db30660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee19fb34668d69ad334660cd19a35a666cd19a38c⟩,
  ⟨7,4,[0x4848484848484848, 0x5050000050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x6a8ec1c1b54660edddbb30660d51bcb30666ec1b3333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c⟩
]
def nodesBlock33 : Array Node := #[
  ⟨7,5,[0x5a5a00000000, 0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0xf2109354660ed5dab30660d51bcb30666f39b3333666d65acb33660ccd99b59668ee1dc334668d69ad334660cd19a35a666cd19a38c760ec1e535476acc1dab30444ccd10b33770cd1dc334⟩,
  ⟨7,6,[0x4848484848484848, 0x5050505050505050, 0x5a005a005a005a00, 0x5a5a00005a5a0000, 0x5a5a5a5a00000000],hints 0x446d511035442cf29d83b0428f2909b6241cd51d8354418cc1d8330416ed5053b5408ed5d833e406cc1013303f6cc1b9b303eede5aa3543dede5b9b793d0cc1aa3303cacccf23333baf39d83b03b4f38ebb66390ccdd8333388ccdaa333378d65b9b59372d65aa359366ccdb9b33358d6598330350ccdbcb3334accd9833333cd65bcb59332cd1d8334330ee0cbbb8322ee1d83b8320cd0c7b34312cd1aa33430cd69b9b5a304d69aa35a2f6cd1b9b342f0d69983302eacd1bcb342e4cd1983342d6d69bcb5a2ccee199b332bccd1bfb342b4cd199b342aeee1bfb8c⟩,
  ⟨8,3,[0x70007000f000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xff000000ff00000],hints 0x38ed68f11c7392d51bf1c938e724e4b5b3a4d51aa9d26f871ce71c76fc724e81c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff008800ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0x880088000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b760d511335444a749d09d274c71dd39c9⟩,
  ⟨8,4,[0x8800880, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d26b2d69ad3733a4df0e935a6e6d51bf3543a4df8e935d6fcd69adb5b710d51c43543a4df0e937c38e71ce49c9⟩,
  ⟨8,5,[0x880088008800880, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a4d69e7bb06b4d65ad35a6e6749be1d26b4df9ef3b06fcdcdaa37e6a8749bf1d26badf9ad35b7608a1d8227710d51c43543a4df0e937c38e71ce49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xe000e000e000e00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d238ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51b99c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xe000e000e000e0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b135438ee98fb1c738eda8f11c7392e9cfc1c9392d51bf1c938e724e4b5b3a4e85ee9d23a4d55aa1d238e738e3b7c392740e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xee000000ee00000, 0xf000f000f000f00, 0xff00ff000000000],hints 0x3a4f75d09d26a8ec1b13546a8749aa9d238ee98fb1c738edf0e71c738ed68f11c7392e9cfc1c9392d74e81c9392d51b99c938e724e4b5b⟩,
  ⟨8,4,[0xee000000ee0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff00ff000000000],hints 0x3a4f75d09d238ee99b09c738edf0e71c7392e9cfc1c9392df8e81c938e724e4b5b6a8d89d83543a4d54e935438e788e3b5a392df8e4b54⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xee00ee000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d2760d51b13547ba749d09d238ed68f11c738edf0e71c738ee98fb1c7392d51bf1c9392df8e81c9392e9cfc1c938e724e4b5b⟩,
  ⟨8,4,[0xee00ee0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238eda8f11c738edf0e71c7392d51b99c9392d74e81c938e724e4b5b6a8d89aa3b03a4e84e93dd38ed68e3ba6392df8e4ba7⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xee00ee00ee00ee0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a4ec117bb045cd5116b54458749159d245471dd31f638e71db51e238e71dbe1ce38ed68e39c974e7e0e49c96a8dcce49c96ba740e4b7e39271ce4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff002200220],hints 0x6a8dcdb9b543a4df1be1d23a4d51aa9d26b4e98e39c76b2d69ad3733a4df0e935a392df8fc1c9392d51b99c9392d74e81c938a724e4b5a⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xdd00dd000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d2760d51b13547a4749d09d238ed68f11c738edf0e71c738ee99d81c7392d51bf1c9392df8e81c9392e9cfc1c938e724e4b5b⟩
]
def nodesBlock34 : Array Node := #[
  ⟨8,5,[0x220022002200220, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a4d69e7bb06b4d65ad35a6e6749be1d26b4725d39f8392725aa373392725ae9d0392714e4b5a464ec118bb06e6d51b9b546f8749be1d238e71dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff004400440],hints 0x6e6d51aa3733a4d75ae9d23a4d51aa9d238ed68fb1c738eda8f11c738edf0e71c76fce9ce49c96e6d51bf3543a4df8e935d38e714e3b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xbb00bb000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7760d51c1b547ba749d09d274c71cfb1c7392d51bf1c9392df8e81c938e724e4b5b392e9dd81c9⟩,
  ⟨8,5,[0x440044004400440, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a471dd31f638e71db51e238e71dbe1ce38edf9ef3b06fcdcdaa37e6a8749bf1d26ba714e3b7e46aec11a3b06a8dcdaa3736ba749ae9d26b471ce49c9⟩,
  ⟨8,4,[0xa000a0000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b760d51c1b547ba749dc1c777071ddc9c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc004c004c0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51aab5538ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xa000a00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6e6d51aab5538ed68f11c738eee1ae1c7392d51b99c9392d74e81c938e724e4b5b6e6d51b9b543a47491c1c776071dbf1c9⟩,
  ⟨8,5,[0xa000a000a000a00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8d75e93b06badcdaa3556aa71dd31f638e71dad1e238e71ddc35c38e725d39f8392725aa373392725ae9d038e724e4b5b7608e5d82376e6d51b9b543a4749dc1c777071dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xfa00fa000000000, 0xff000000ff00000],hints 0x760d51c1b543a4d51aa9d23a4f75d09d238ed68f11c738ee98fb1c738edf0e71c7392d51bf1c9392e9ddc9c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xfa00fa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51b41d238ed68f11c738edf0e71c76e6d51bf3543a4df8e81d038ed68e3b5a6e6d51b9b543a4d74e93dd38ed68e3b5a392725bf3a7⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xfa00fa00fa00fa0, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8ec11e3b0476dcdaa3736a8749eeba13a4749aa3683a4d74e91c774c7d8e39c76b4788e3b5a38e71dad1c76f8738e3b7e772ee5bf3736a8df9aa1c9392749bf1d038ed68e3b5a⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000a00ff000a0, 0xff00ff000000000],hints 0x6a8ec1b13546f8f75c0b7c6e6d50e91d238ee99b69c76b271ce3b7538edf1ae1c76fcee5dcb7e392725bf3546f8df9bf36b38e780e3b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xf5000000f500000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f49d09d23a4d51aa9d238ee99b69c738ed69ad1c738eee0e71c7392e9db71c9392d51bf1c9392df8e81c938e724e4b5a⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000a000a0],hints 0x6a8ec1b13546baf74e91d26e6d51aab556b471ce3b5a38ed68f11c738eee1ae1c7392724fc37e6e6d51bf3546f6df9bf35d38ed68e3b5a⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xf500f5000000000, 0xff000000ff00000],hints 0x760d51b13543a4d51aa9d23a4f75d81d238ed68f11c738eee1dc1c738edf0e71c7392d51bf1c9392ee4fc1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xa000a000a000a0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8d75e93b06badcdaa3556aa71dd31f638e71dad1e238e71ddc35c38edf9dcbb96fcdcdaa37e6a8dedbf35d38ed68e3b5a482ec1203b047ed511f3543a4748e3b5a38ed68e49c9⟩
]
def nodesBlock35 : Array Node := #[
  ⟨8,4,[0xaa00aa00aa00aa0, 0xdc00dc00dc00dc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f45d09d23a4d51aa9d238ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51b99c9392d70e61c938e724e4b5b⟩,
  ⟨8,4,[0x8c008c008c008c0, 0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51b41d2392e9cfc1c9392d51bf1c9392df8e91c938ee98fb1c738ed68f11c738edf0e71c739271ce4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff005000ff00500, 0xff00ff000000000],hints 0x6a8ec1b13543a4d8dd09d23a4d55aa9d238ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392d54e91c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xaf000000af00000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff00ff000000000],hints 0x3a4f75d09d238ee98fb1c738edf0e71c76a8ec1b13546a8749aa9d26b471cf11c7392e9cfc1c9392dece81c938e724e4b5b392d51b99c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff005000500],hints 0x6a8ec1b13543a4d75d09d23a4d51b41d238ee98fb1c738ed68f11c738edf0e71c7392e9dbf1c9392d51b99c9392dece91c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xaf00af000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7760d51b13547ba749d09d274c71cfb1c7392d51bf1c9392df8e81c938e724e4b5b392e9cfc1c9⟩,
  ⟨8,5,[0x500050005000500, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3683a471dd31f638e71dad1e238e71dbe1ce38e725d39f8392725aa373392dece91c938e724e4b5b490ec123bb048cd5122b546ba749221c748671dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff00aa00000],hints 0x6a8dcdb13543a4df1be1d23a4d51aa9d238eda9b51c738ed69ad1c738edf0e71c7392df8fc1c9392d51c19c9392d74e81c938e724e4b5a⟩,
  ⟨8,4,[0x5500ff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b760d51b13547a4749d09d274c71cfb1c774e724fc1c9⟩,
  ⟨8,5,[0xaa000000aa00000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a471dd31f638e71dad35a38e71dbe1ce38e725d39f8392725aa3bb392d74e81c938e724e4b5a496ec1253b06e6d51be1d26f8749b51c76d471dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc008800cc00880, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6e6ec1c1b733a4f75d09d23a4df1b41d238ee98fb1c738ed68f11c738edf0e71c76fcf79d837e6e8df9bf3bb3a4df8e936b392724e3b5b⟩,
  ⟨8,4,[0x330022003300220, 0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6b2ec1b0b593a4f75d09d23a4d65aa9d2392e9cfa1c9392d65bf1c9392df8e61c938e7d9d31c738e789ad1c738e739be1c76b6724e39c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000a000f000a00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6aaec1b13553a4f75d09d23a4d55b41d238ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d55bf1c9392df8e91c938e724e4b5b⟩,
  ⟨8,4,[0xf000a000f000a0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xff000000ff00000, 0xff00ff000000000],hints 0x6e6ec1c1b7338ee98fb1c738ed68f11c76fcee5dcb7e6f4df9bf3b938ed68e3b5b3a4e85ee9d23a4d55be1d238e738e3b7c392724e937e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00aa000000000],hints 0x6a8ec1c1b543a4f75d09d23a4d51aa9d238ee98fb1c738ed68f11c738edf0e71c7392e9dd81c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xff00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4df1b41d238ed68f11c738edf0e71c76e6df9bf3a73a4df8e936b38ed68e3b5b6a8d51b9bb03a4e84e93dd38e7d8e3ba6392725bf3a7⟩
]
def nodesBlock36 : Array Node := #[
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00aa00ff00aa0, 0xff00ff000000000],hints 0xec1293b04a2dcdd83836e6d51aa1d27bae84e92503a4749279d26f8da0e91c774c7d8e3a4e38e71d269c76b4788e39c76f8738e3b7e7bcec1bf1c9392dcdbf3bb3a4df8e936b38ed68e3b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0005000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b706d512a1d2742749d31c73ec71dd39c9⟩,
  ⟨8,4,[0xaa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed69ad1c738edf0e71c76ced51bf3543a4df8e936b38ed68e3b5b6e6d50e937c3a4df0e3b5a38ed68e49c9⟩,
  ⟨8,5,[0xaa000000aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a471dd31f638e71dad35a38e71dbe1ce38edf9ef3b06fcd9dbf3543a4df8e936b38ed68e3b5b760959d82556e6d50e937c3a4df0e3b5a38ed68e49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff005500000],hints 0x6a8d51b13733a4d75ae9d23a4df1b41d238ed69ad1c738ed68f11c738edf0e71c7392e9dbf1c9392d9db99c9392d74e81c938e724e4b5a⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xaa00ff000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7760d51b13547ba749d09d274c71cfb1c7392d51bf1c9392df8e81c938e724e4b5b392e9cfc1c9⟩,
  ⟨8,5,[0x550000005500000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xdcdd83836e6749eeba13a4749be3683a471dd31f638e71dad1e238e71dbe1ce38e725d39f8392d9db99c9392d74e81c938e724e4b5a4b2ec12c3b06a8d51ae9d26ba749ad1c76b471dbf1c9⟩,
  ⟨8,4,[0xaa00aa0, 0xaa00aa000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71dd3b54766d51d39d2740749d31c774e71ce4b546fc724e4b7e3a0724e39c9392d6dd81c9⟩,
  ⟨8,4,[0xaa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71db9b546e6d50e935d3a4d74e3b5a38ed69b9b546e6d50e935d3a4d74e3b5a38ed68e49c9⟩,
  ⟨8,4,[0x44004400cc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749aa3736a8dcce937c3a4df0e4b546fc724e4b7e3a0725bf1c9392df9aa3736a8dcce937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,3,[0x8c008c000c000c0, 0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51be354392d51bf1c9392df9bf1c938ed68f11c738edf0e71c739271ce4b5b⟩,
  ⟨8,4,[0x50005000f000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546e6d50e3b5a3c471ce3bb875071ce4b546fc724e4b7e6fc724e39c9392d6db9b546e6d50e91d24bc71dd81c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00aa00ff00000],hints 0x1aa3543a4df1be1d23a4df1be1d238ed69ad1c738ed69ad1c738edf0e71c7392df9bf1c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xaa00aa000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8748e3b5438ed69b9b5a6b4d50f11c76e671ce39d238eee1be37c770748e71c76f871ce4b73392df9aa3546fcdcdbf1c96a8724e49d2392df9aeb7e6fc748e81c96ba725bf1c738e725ad1c939271ce4b7e6b4d6dd83d9760955aa3544c0f65c1bb06a8d512fbdd7baec0e91d2760f75d0a373a47492eba674cec0e39c7760e98fb22738e71d2e25b74eec0e49c9⟩,
  ⟨8,5,[0xaa00aa000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53626a8749eebc93a4749aa3553a471dd33a638e71dad1e238e71dbe1ce38e7252d9f8392d51bf1c9392df8e81c938e724e4b5b760ec1ecb547b2d51ee9d27ba749d31c774c71dd39c9⟩
]
def nodesBlock37 : Array Node := #[
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000, 0xff00ff00aa00aa0],hints 0x971d83546e6dcdaa354760e0daa35d3a4749ae9d27bae84e91d26a8d54e935a38e71dad1c774c7d8e39c76b4788e39c76f8738e39c9392ec1d39f86e6d51b9b543a4d74e935d38ed68e3b5a⟩,
  ⟨8,4,[0xaa00aa000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71ce4b546fc724e4b7e3a0724e39c9392d6dd8354706d51ee9d2742749d31c73ec71dd39c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc004400440, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b6a3c471ce3b7c39c71daa3736a8dcdae9d26ba749ad1c76e6d51bf3543a4df8e935d38e714e3b7e6fce9ce49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0005000500, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546d0749d8354706d51ae9d238ed68f11c738edf0e71c738eee1dc1c7392d51b99c9392dece91c9392ee5bf1c938e724e4b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000a00, 0xff000000ff00000],hints 0x3a4d55b41d238ed68f11c738edf0e71c7392d55bf1c9392df8e91c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff000000ff00aa0],hints 0x1aa354742748e92673a4df1b41d23ec71ce3ba638ed68f11c738edf0e71c7392725bf3a76e6df9bf3a73a4df8e936b38ed68e3b5b⟩,
  ⟨8,5,[0xaa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8748e3b5438ed69b9b5a6b4d50f11c76e671ce39d238eee1be37c770748e71c76f871dd3b736e6f79aa3547bcdcdb9ba76a8d51d39d23a4ee5aeb5d772748e93a76bad75ef1c738ee9dad35a74e71ce3bde6b4d69d83736e6959aa3544d0dcdb9bb06a8d51331d23a4ec1aeb5d760748e92396bad75329c738eec1ad35a76071ce3a286b4d693225b392ec1d39c9⟩,
  ⟨8,5,[0xaa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53626a8749eebc93a4749aa3553a471dd33a638e71dad1e238e71dbe1ce38ee79d3a5b6e6d51b9b543a4d74e935d38ed68e3b5a760ec1b9b546e6d50e935d3a4d74e3b5a38ed68e49c9⟩,
  ⟨8,5,[0x550055000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83836a8749eeba13a4749aa3553a471dd31f638e71dad1e238e71dbe1ce38ee79d81c9392d51bf1c9392df8e81c938e724e4b5b4c8ec1e5354794d51e91d27a4749e79c779e71dd39c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff00c000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xc000c0000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7760d51363547a4749dc1c7392d51bf1c9392df8e81c938e724e4b5b392ee5dc9c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51be35438ed68f11c738edf0e71c7392d51bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xc000c00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6e6d51be35438ed68f11c738edf0e71c7392d51bf1c9392df9bf1c938e724e4b5b710d51c43543a4749371c7716725c59c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xc000c000c000c00, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8df1eebb06f8dcdaa37c6a871dd31f638e71dad1e238e71dbe1ce7609bdd826d710d51c43543a4749dc1c7392e9cfc1c9392d51bf1c9392df9bf1c938e724e4b5b392e2dc59c9⟩,
  ⟨8,4,[0xa800a800a800a80, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f49d09d23a4d51aa9d26b6ee1dc35b6b2d6dadb753a4ee0e71ce392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0x540054005400540, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d238ee98fa1c738eda8f01c738edf0e71c73927e1d39c9392df9aa1c9392741bf1c96b6724e49c7⟩
]
def nodesBlock38 : Array Node := #[
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xf000f000f000f00, 0xfc00fc00fc00fc0, 0xff000000ff00000],hints 0x38ed68f11c739cd51aa9ce6f871ddc3546c4d51d31c77a4739d09ce392d51bf1c938e724e4b5b392d70e61c9392e9cfc1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xfc000000fc00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f49d09d23a4d51aa9d238ee98fb1c738ed69aa1c738eee0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b7e⟩,
  ⟨8,4,[0xfc000000fc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff00ff000000000],hints 0x3a4f75c09d26b4ee1b0b5a3a4df0e71ce392e9cfc1c9392df8e81c96d4724e4b5b6a8d89d83543a4d54e935438e71daa35a392df8e4b54⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xfc00fc000000000, 0xff000000ff00000],hints 0x760d51b13543a4d51aa9d23a4f75d09d238ed68f11c738ee99dc1c738edf0e71c7392d51bf1c9392e9cfc1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xfc00fc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d26a8dcdaa3753a4ee0e71ce392d51bf1c9392df8e81c96fc724e4b7e6a8d89aa3b03a4df0e93dd38e71dd83a63927e0e4ba7⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xfc00fc00fc00fc0, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8ec13bbb04ecd513ab544e8749e93a13a4749aa3553a4df0e93b0770ee139b546e6d51ba9c738e749dc1ce392e9cfc1c9392d51bf1c94e4724e4a71392df8e81c96fc724e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000c000c0],hints 0x6e6d51aa3736f8f74e91d26e6d51be35438e71cfb26e6a8dcdaa375714df1d437c6fc724e4b7e392d51bf1c9392df9bf1c96fc724e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xf300f3000000000, 0xff000000ff00000],hints 0x760d51c1b543a4d51aa9d23a4f75d81d238ed68f11c738eee0fb1c738edf0e71c7392d51bf1c9392ee5dc9c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xc000c000c000c0, 0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1bab546f8d51dc3546c4d51db37c770df0e4b546fc724e4b7e6fc724e4ba73f0724e3b5a3c471ce71c738ee99371c739271ce4b5b⟩,
  ⟨8,5,[0xc000c000c000c0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8df1eebb06f8dcdaa37c6a8ec1dc3b84f6d51b9b546eae29dc37c392e9cfc1c9392d51bf1c9392df9bf1c96fc724e4b7e4f4ec13cbb06a8dcdaa3733a4748e39c7392df8e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff003000300],hints 0x6a8dcdb9b543a4df1d09d23a4d51aa9d238ee98fb1c738ed68f11c738ee28e91c7392df9bf1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xcf00cf000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d2760d51b13547a4749d09d238ed68f11c738edf0e71c738ee98fb1c7392d51bf1c9392df8e81c9392e9cfc1c938e724e4b5b⟩,
  ⟨8,5,[0x300030003000300, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749e93a13a4749aa3553a471dd31f638e71dad1e238ee28e91c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b4fcec13ebb06e6d51b9b546f8749dc1c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff00cc00000],hints 0x6a8d51b13733a4d75ae9d23a4df1be1d238ed68fb1c738edccf11c738edf0e71c7392e2dc59c9392df9bf1c9392df8e81c938e724e4b7e⟩,
  ⟨8,4,[0x3300ff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b760d51b13547ba749d09d274c71cfb1c774e724fc1c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc000000cc00000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xdcdd83836e6749eeba13a4749be37c3a471dd31f638e71db99e238edf0e71c7502ec1403b06a8d51ae9d26ba749ad1c7392e9cfc1c9392df9bf1c9392df8e81c938e724e4b7e392e2dc59c9⟩
]
def nodesBlock39 : Array Node := #[
  ⟨8,4,[0xaa008800aa00880, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d26b4f3dd835a6b2d68f11e23a4df0e935a392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0x550044005500440, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d238ee98fa1c738ed68f11c738edf0e61c73927e1d39c9392df9aa1c9392741bf1c96b6724e49c7⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000c000f000c00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d238ee98fb1c738ed68f11c738edf0e91c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xf000c000f000c0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1c0b546b4ee1dc35a6a8d68f11e2392e9cfc1c9392d51bf1c96d4724e4b5b3a4e85ee9d23a4d55aa1d238e71ce937c392740e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00cc000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d238ee99d81c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xff00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d26a8d68f11e23a4df0e935a392d51bf1c9392df8e81c96d4724e4b5b6a8dcdaa3b03a4e84e93dd38e71dad3a63927e0e4ba7⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00cc00ff00cc0, 0xff00ff000000000],hints 0xec1443b050ed51d83626a8dcdaa1d27bae84e92863a4749429d26a8d54e935a79eec1ad1c738ed51ad1e23a4df0e935a392e9cfc1c9508724e4a83392d51bf1c9392df8e81c96d4724e4b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0003000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xcc000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b6c4d51451d2742749d31c774e724fc1c9⟩,
  ⟨8,4,[0xcc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4df1be1d26b2d69ad3733a4df0e935a392df9bf1c9392df8e81c96d4724e4b5b6a8d50e937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,5,[0xcc000000cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xdcdd83836e6749eeba13a4749be37c3a4d69e7bb06b4d65ad3733a4df0e935a392e9cfc1c9392df9bf1c9392df8e81c96d4724e4b5b760a31d828b6a8d50e937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff003300000],hints 0x6a8dcdb13543a4df1be1d23a4d51aa9d238ee99ad1c738ed65aa1c738edf0e71c7392df9bf1c9392d51bf1c9392df8e81c938e724e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xcc00ff000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d2760d51b13547a4749d09d238ed68f11c738edf0e71c738ee98fb1c7392d51bf1c9392df8e81c9392e9cfc1c938e724e4b5b⟩,
  ⟨8,5,[0x330000003300000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a471dd31f638ed65aa1c738edf0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b7e51eec1473b06e6d51be1d26f8749ad1c76fc725bf1c9⟩,
  ⟨8,4,[0x22002200aa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71db9b546e6d50e935d3a4d74e3b5a38ed69b9b546e6d50e935d3a4d74e3b5a38ed68e49c9⟩,
  ⟨8,4,[0xcc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749d3354746d51d31d273e748e4b546fc724e4b7e3a0724e4ba774e724e3b5a3c471ce3b7c39c71dd81c739271ce4b5b⟩
]
def nodesBlock40 : Array Node := #[
  ⟨8,4,[0xcc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749aa3736a8dcce937c3a4df0e4b546fc724e4b7e3a0725bf1c9392df9aa3736a8dcce937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,4,[0x30003000f000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546e6d50e3b5a3c471ce3bb67a471ce4b546fc724e4b7e6fc724e39c9392d6db9b546e6d50e91d24dc71ddc1c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00cc00ff00000],hints 0x1aa3543a4df1be1d23a4df1be1d238ed69ad1c738ed69ad1c738edf0e71c7392df9bf1c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8748e3b5438ed69b9b5a6b4d50f11c76e671ce39d238e9edbe37c4e6748e71c76f871dd83ca760a2daa35452af29b13b06a8d514a3d27a4ec0e91d2760f49d0a6d3a474949a9274cec0e39c7392dcce4b7e6a8d51bf3736fc725aa1c9392748e4b7e6badf9bf1d23a0725ae9c96fc71ce39c96b4724e49c7392df9ad35b392ec0e4ba7522e9dd3bb03f0725139c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53836a8749eeb853a4749aa3553a471d491f638ed68f11c738edf0e71c7760ec1e5354794d51e91d27a4749d31c7392e9dd39c9392d51bf1c9392df8e81c938e724e4b5b392e9dd39c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000, 0xff00ff00cc00cc0],hints 0xa4dd83736a8d51b9b54760d89aa37c3a4749be1d27bae84e91d26a8d54e91c738eec1d31f66a8dcdaa3733a4df0e937c6fc724e4b7e392e9cfc1c9392d51bf1c9392df8e81c96fc724e4b7e⟩,
  ⟨8,4,[0xaa00aa002200220, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749acb5a6b4dcce937c3a4d68e4b546e6724e4b5d3a0724e29c9392d69b9b546e6d51be1d26f8749d335a38e71dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc000000000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71dd83546c4d51e91d2742749d31c7392d51bf1c9392df8e81c938e724e4b5b392e9cfc1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0003000300, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749b9b546e6d51be1d238ed68f11c738ee28e91c738eee1dc1c7392d51bf1c9392df8e81c9392df9bf1c938e724e4b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000c00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e91c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff000000ff00cc0],hints 0x1b9b54742748e929c3a4d51aa9d238e71dad3a66a8d68f11e23a4df0e935a3f0724e4ba7392d51bf1c9392df8e81c96d4724e4b5b⟩,
  ⟨8,5,[0xcc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8749d33546a8f3db9b7379ed51aa3a66e6dcdd31d23a4ee1be37c770748e93a66f8df0e4b73392df9aa3546fcdcdbf1c96a8724e49d2392df9aeb7e6fc748e81c96ba725bf3a66fc725e79c9392e98e4b7e79edf9d83546a8a31b9b7353ad51aa3b06e6dcd4d9d23a4ec1be37c760748e926f6f8df14d29238eec1d31c7532724e4bb06fcdf9d81c93928a1bf37e⟩,
  ⟨8,5,[0xcc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53836a8749eeb853a4749aa3553a4e75d32926a8dcdaa3733a4df0e937c392e9dd39c9392d51bf1c9392df8e81c96fc724e4b7e760ec1aa3736a8dcce937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,5,[0x330033000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8749eeba13a4749aa3553a4e75d81c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b534ec1ecb547b2d51ee9d27ba749d31c77bc725ef1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xfc00cc00fc00cc0, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b135438ee98fb1c738ed68f11c73a4f45d09d23a4d51aa9d26f871ce71c7392e9cfc1c9392d51bf1c938e724e4b5b392d70e81c9⟩,
  ⟨8,4,[0xc00cc000c00cc0, 0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b13543a4f75d09d23a4d51aa9d2392e9cfc1c9392d51bf1c9392df8e81c938ee98fb1c738ed68f11c738edf0e71c739271ce4b5b⟩
]
def nodesBlock41 : Array Node := #[
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff00f000000],hints 0x6a8dcdb13543a4df1d09d23a4d51aa9d238ee98fb1c738ed68f11c738eee0e71c7392df9bf1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xf00ff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b760d51b1354548749d09d274c71cfb1c774e724fc1c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xf0000000f000000, 0xff000000ff00000],hints 0x1bab5438ed68f11c738edf1ae1c7392d51bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000000, 0xff000000ff00000],hints 0x1b9b5438ed68f11c738ef75e89c7392d51bf1c9392df9bf1c938e724e4b5b3a4d51aa9d23a4df1521d254c71ce71c76fc724e81c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000000, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a874953ba13a4749aa35554aec151bb06e6d51be1d238ee98fb1c738ed68f11c738eee0e71c738ea89509c7392e9cfc1c9392d51bf1c9392df8e81c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00f0000000000],hints 0x6a8ec1c1b543a4f75d81d23a4d51aa9d238eee1dc1c738ed68f11c738edf0e71c7392ee5dc9c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xff00f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6e6df1aab5538ed69ad1c738edf1ae1c7392df9bf1c9392df9bf1c938e724e4b5b6a8d51b9bb03a4749be3dd6b471dad1c76fc725bf1c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00f000ff00f00, 0xff00ff000000000],hints 0xec1553b0552dcdd83836e6d51aa37c7baec1be1d23a4dcdbe35538ee98fb1c738ed69ad1c738ed69ad1c738edf1ae1c7392e9cfc1c9392df9bf1c9392df9bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xf0000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b706d51521d277071ddc1c7772725dc9c9⟩,
  ⟨8,3,[0xaa00aa00aa000a0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6e2d51ab35638ed68f11c738edf1ae1c7392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xcc00cc00cc000c0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51be35438ed68f11c738edf0e71c7392d51bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xf00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6e2d51be35438ed68f11c738edf1ae1c7392d51bf1c9392df9bf1c938e724e4b5b6e6d50e91d255c71dd81c755a725d81c9⟩,
  ⟨8,5,[0xf0000000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83626a8df1eebb06f8dc5be35438ee98fb1c738ed68f11c738edf1ae1c7392e9cfc1c9392d51bf1c9392df9bf1c938e724e4b5b760abdd82ac6e6d50e91d277071ddc1c7772725dc9c9⟩,
  ⟨8,4,[0xaf00aa00af00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6e6ec1c1b733a4f75d09d23a4df1ab1d238ee98fb1c738ed6cf01c738edf0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b7e⟩,
  ⟨8,4,[0xa000aa00a000aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b73543a4f59d09d23a4d51aa9d238ee98fb1c738ed6dad9c738eee0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩
]
def nodesBlock42 : Array Node := #[
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000f00000],hints 0x6a8d51b13733a4f75be1d23a4dc5b99d238ed69ad1c738ed69ad1c738eee0e71c7392e9cfc1c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xf000ff000000000, 0xff000000ff00000],hints 0x760d51b13543a4d51aa9d23a4f75d09d238ed68f11c738ee98fb1c738edf0e71c7392d51bf1c9392e9cfc1c9392df8e81c938e724e4b5b⟩,
  ⟨8,3,[0xf0000000f00000, 0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xff000000ff00000],hints 0xe3b5a6b471ce4b7e6fc724e39c9392d6daa3546b471dad1c77ac725be1c9⟩,
  ⟨8,4,[0xf000f00, 0xf0000000f00000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xff000000ff00000],hints 0x38ed69ad1c7392df9bf1c938e724e4b5b6a8d51ad1c76b471deb1c97ba724e93716e67495a9c739c71dbf1c93a0725be1d2⟩,
  ⟨8,5,[0xf0000000f00000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xdcdd83836e67495b3a13a4dc5b99d238ee98fb1c738ed69ad1c738eee0e71c7392e9cfc1c9392df9bf1c9392df8e81c938e724e4b5b568ec159bb06a8d51be1d26b471dad1c7564725589c9⟩,
  ⟨8,4,[0xa000a00aa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71db9b546e6d50e935d3a4d74e3b5a38ed69b9b546e6d50e935d3a4d74e3b5a38ed68e49c9⟩,
  ⟨8,4,[0xc000c00cc00cc0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749aa3736a8dcce937c3a4df0e4b546fc724e4b7e3a0725bf1c9392df9aa3736a8dcce937c3a4df0e39c7392df8e4b7e⟩,
  ⟨8,4,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0000000000, 0xff000000ff00000],hints 0x1ecb546c6d50e3b5a3c471ce3bb875071ce4b546fc724e4bb9752724e39c9392d6ce93546aa749d81d26f871ce71c76fc724e81c9⟩,
  ⟨8,4,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546e6d50e3b5a3c471ce3bb875071ce4b546fc724e4b7e6fc724e39c9392d6db9b546e6d50e91d24dc71dd81c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00f000ff00000],hints 0x1aa3543a4df1be1d23a4df1be1d238ed69ad1c738ed69ad1c738edf0e71c7392df9bf1c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8749d83d9760ab1aa354578f65c1bb06a8d515daba7baec0e91d238ed50e3b5a6e6d69ad3543c471db99c738e748e3bb86f8df1dc1d239c71dbe1c738eec0e3bb8572ee1dc3b077071d369c7392dcce4b7e6a8d51bf3736fc725aa1c9392748e4b7e6badf9bf1d23a0725ae9c9392ec0e4bb9570ee5dcbb07727251b9c96fc71ce39c96b4724e49c7392df9ad35b⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0000000000, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53626a87495d3a13a4d51aa9d2760ec1ecb547b2d51ee9d238ee98fb1c738ed68f11c738edf0e71c738eee1dc1c7392e9cfc1c9392d51bf1c9392df8e81c9392ee5dc9c938e724e4b5b⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000, 0xff00ff00f000f00],hints 0xaedd83546e6dcdaa354760e0daa1d23a4ec1eeba16e6d51b9b5438ee99d31c738ee99d31c738ed68f11c738eee1d41c7392df9bf1c9392e9dd39c9392d51bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa000a000a0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546aad54e3b5a3c471ce3bb86b871db9b546fcd51bdb7e6fcd74e3b5a38ed69d8354706d51eeb5d3a4748e3b5a38ed68e49c9⟩,
  ⟨8,4,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00fc00fc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51bab5438ed68f11c738eee1d41c7392d51bf1c9392df9bf1c938e724e4b5b6ead51bab5439c739371c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x56add5bab7c6a8d51be3756f8a99aa35438ed50e3b5a6ead69ad3543c471dba9c738ef48e3bb86f8df1dc3d239c71dbe1c7392dd4e4b7e6a8d51bf3756fc725aa1c9392df0e4b7e7a4df9bf37c6fc725e91c96fc71ce39c96b4724e49c7392df9ad35b⟩
]
def nodesBlock43 : Array Node := #[
  ⟨8,4,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51bab5438ed68f11c738eee1d41c7392d51bf1c9392df9bf1c938e724e4b5b6ead51bab546f8df1d81c76fc725bf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546f8d51aa3736a8dd5c537c7a4df1aa3736a8dcde937c3a4748e39c7392d51bf1c9392df9bf1c96fc724e4b7e6fc724e4b7e⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f0000000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749d8354706d51ee9d238ed68f11c738edf0e71c738eee1dc1c7392d51bf1c9392df8e81c9392ee5dc9c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff000000ff00f00],hints 0x1aa3543a4749be2a46e6df1aab5538ed69ad1c738ed69ad1c738edf1ae1c7392df9bf1c9392df9bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,5,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x15b3736e6f75aa3547badcdb9aa76a8d50e3b5438ed69b9b5a6b4d50f11c76e671ce3bd238eee1eebb8770f49d41c77ba71ce4b73392df9aa3546fcdcdbf1c96a8724e4bdd392df9e937e6fcf75bf1c97a4725bf1c738e725ad1c939271ce4b7e6b4d6dd83736e6abdaa35458cdcdb9bb06a8d5162aba3a4ec1ee9d2588b0d613b038e71dd82c17609bce39c7580df9bf3b0392725d837e6fc8e4e49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00fc00fc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8ec1b135439cf75d09ce39cd51aa9ce38ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392d70e61c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc000c000c0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8f29b13546f8f75c7b7c6ead51be35438ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,5,[0xf000f00, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51e53626a8f5deeaba6e6d51b9b5438ee98fb1c738ed68f11c738eee1d41c7392e9cfc1c9392d51bf1c9392df9bf1c938e724e4b5b760ec1b9b546e6d50e91d259271d641c76fc725bf1c9⟩,
  ⟨8,5,[0xf000f000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d83836a8f5dd81d23a4d51aa9d238ee99d31c738ed68f11c738edf0e71c7392e9dd39c9392d51bf1c9392df8e81c938e724e4b5b58aec1e5354794d51ee9d274c71dd31c774e725d39c9⟩,
  ⟨8,4,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71ce4b546fc724e4b7e3a0724e39c9392d6db1354548749d09d274c71cfb1c774e724fc1c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff0000000000000, 0xff000000ff00000, 0xff00ff000000000],hints 0xd51d8362598ec1e53543a4f75d09d23a4d51aa9d23a4f75ee9d238ee98fb1c738ed68f11c738ef3de79c738edf0e71c7392e9cfc1c9392d51bf1c9392f79ef1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a6b471ce3b7c39c71ce4b54706724e4b5d3a0724e39c9392d69b9b54706d51be1d26f8749b51c76d471dbf1c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00000, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe937c6f8748e3b733c471ce3b7c39c71daa3546c4dcdae9d26ba749ad1c7392df9bf1c9392df8e81c938e724e4b7e392e2dc59c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000000, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749b9b54706d51be1d238ed68f11c738eee0e71c738eee1dc1c7392d51bf1c9392df8e81c9392df9bf1c938e724e4b5b⟩,
  ⟨8,4,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff00ff00ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71ce4b546fc724e4b7e3a0724e39c9392d6dd83546c4749c09d274c71db09c76c4725b71c9⟩,
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff00ff00000],hints 0x168acc6a8d89d83543a4ec0e937c55edf1be3b06f8749681d23a4e0ce937c6c4df1be3836f8749b11d238eec0e3b5a518d69ad3b06b471d679c738ed88e3b5a706d69ad3626b471dc19c738e748e3bb86f8df1dc1d239c71dbe1c7392ec0e4b7e4acdf9bf3b06fc725671c9392e0ce4b7e6c4df9bf3836fc725b11c9392748e4b7e6badf9bf1d23a0725ae9c96fc71ce39c96b4724e49c7392df9ad35b⟩
]
def nodesBlock44 : Array Node := #[
  ⟨8,5,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000, 0xff00ff00ff00000],hints 0xec1d83546a8b45e53623a4df1be1d23a4f75c29d23a4df1be1d238ed69ad1c738ee99d31c738ed69ad1c738edf0e71c7392df9bf1c9392e9dd39c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff00ff00000],hints 0x1aa3543a4df1be1d23a4df1be1d238ed69ad1c738ed69ad1c738edf0e71c7392df9bf1c9392df9bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xff00000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xf21e53b03a4f75d09d23a4df1be1d238ee98fb1c738ed69ad1c738edf0e71c7392e9cfc1c9392df9bf1c9392df8e81c938e724e4b5b5a8ec1aa3546f8749be1d26b471dad1c76fc725bf1c9⟩,
  ⟨8,4,[0xaa000000aa00aa0, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa748e3b5a3c471ce3b7c39c71db9b546e6d50e935d3a4d74e3b5a38ed69b9b546e6d50e935d3a4d74e3b5a38ed68e49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc000000cc00cc0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93546aa749aa3736a8dcce937c3a4df1aa3736a8dcce937c3a4df0e39c7392d51bf1c9392df8e81c96fc724e4b7e6fc724e4b7e⟩,
  ⟨8,4,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000ff00f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b702d51521d274c71dd31c774e725d39c9⟩,
  ⟨8,3,[0xaa00aa00aa00aa0, 0xf0000000f000f00, 0xfc00cc00fc00fc0, 0xff000000ff00000],hints 0xe3b5a3c471ce73546aa739be1c7392d51bf1c938e724e4b5b392d70e61c9⟩,
  ⟨8,3,[0xc00cc000c000c0, 0xaa00aa00aa00aa0, 0xf0000000f000f00, 0xff000000ff00000],hints 0x1bab546f8d50e4b546fc724e4b7e6fc724e3b5a3c471ce71c739271ce4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000f00, 0xff000000ff00000],hints 0x3a4dcce937c6a8d51be3736aa749aa1d238ed50e3b5a6e6d69ad3543c471db99c738e748e3ada6f8df16c9d239c71dbe1c7392dcce4b7e6a8d51bf3736fc725aa1c9392748e4b7e6badf9bf1d23a0725ae9c96fc71ce39c96b4724e49c7392df9ad35b⟩,
  ⟨8,4,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000f00, 0xff000000ff00000],hints 0x3a4d51aa9d238ed68f11c738edf0e71c7392d51bf1c9392df8e81c938e724e4b5b6c4d51d09d274c71cfb1c774e724fc1c9⟩,
  ⟨8,3,[0xc00cc000c000c0, 0xaa00aa00aa00aa0, 0xf000f000f000f00, 0xff000000ff00000],hints 0x6ead51be354392d51bf1c9392df9bf1c938ed68f11c738edf0e71c739271ce4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000f00, 0xf000f000f000f00, 0xff000000ff00000],hints 0x1b9b546e6d51b9b546e6d50e91d238ed68f11c738eee1d41c738eb75d81c7392d51bf1c9392df9bf1c9392df9bf1c938e724e4b5b⟩,
  ⟨8,5,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000],hints 0xe93733a4df1aa3546f8dcdaa9d26a8748e3b5438ed69b9b5a6b4d50f11c76e671ce39d238eee1be37c770748e71c76f871ce4b73392df9aa3546fcdcdbf1c96a8724e49d2392df9aeb7e6fc748e81c96ba725bf1c738e725ad1c939271ce4b7e6b4d6d6a2d16c4ec1aa3545bcb716dbb03a4749d82d8742ab0e91d25aee99d33b038e71dd83a63eca2ce39c75ace9dd3bb0392725d83a73f0954e49c9⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000ff00f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8e85c0b543a4f75d09d23a4d51aa9d238ee99d31c738ed68f11c738edf0e71c7392e9dd39c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,4,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf0000000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x6a8f2db13543a4f75d09d23a4d51aa9d238ee98fb1c738ed68f11c738edf0e71c7392e9cfc1c9392d51bf1c9392df8e81c938e724e4b5b⟩,
  ⟨8,5,[0xff000000000, 0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0xf2168b543a4f75c29d23a4d51aa9d238ee99d31c738ed68f11c738edf0e71c7392e9dd39c9392d51bf1c9392df8e81c938e724e4b5b760ec1e53545c2749701d274c71dd31c774e725d39c9⟩
]
def nodesBlock45 : Array Node := #[
  ⟨8,6,[0xaa00aa00aa00aa0, 0xcc00cc00cc00cc0, 0xf000f000f000f00, 0xff000000ff00000, 0xff00ff000000000],hints 0x5c4d516fb545aaf29d83b05a6f296936259ad51d8354596749d81d2594f7563bdd57ef75d83a157c7495e9d256e749b99d2560df1aa354556df1b9b55550749aa1d254071dd81c753ee994f3a6530e99d81f652e71d4b1c752071daa1c751ad69b9b5a512d69aa1e250471db99c74fe71ce91c74f8ee1be37c4f0ee0e91ce4e071dbe1c74d6725d81c94d4e9d34ba74c6e9dd81f84c4725309c94b4725b99c94aedf9aa3544a6df9b9b7e498725aa1c9492724e91c9484df9aeb7e47adf8e91d0474725ae9c946cdf8e39c7466725ad1c9460724e39c9452df9ad35b⟩,
  ⟨9,5,[0x44cccccc44cccccc, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6a8ec1b1354660ed59f330660d51bcb30386e90f91c3386d60ef1c3386cc8e91c3392e9cfc1c9392d51bf1c9392cc1bf1c9386724e4b3338ee98fb1c738ed68f11c738ecd0eb1c738671ce3bb839271ce4b35⟩,
  ⟨9,6,[0xaa000000aa000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983b567ccc198354774cc0e1ba43e470ce1b583bc70ce1b323a470ce3ba63ec71ce3b5a3c471ce3b343ac71ce19c738eee0e4ba73f0724e4b54776724e4b30772724e19c9392ccce39c9392cd5a73b069aec1b9b546f2cc1a81c369670d721c769e71dbf1c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaa00ffffaa00, 0xffffffff00000000],hints 0x1d834d760d39b9bb0706dcdaa354660ef99f330660de5bcb30660de5bcb30386e90f91c3386d0da19c3386d61ac1c3386cc9991c338ee98fb1c738ed11a21c738ed69ad1c738ecd19a1c738671ce3bb8392e9cfc1c9392df9bf1c9392df9bf1c9392cc1bf1c9386724e4b3238e724e4b34⟩,
  ⟨9,6,[0xaa000000aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983be67ccc1983546f2cc0e1ba43e470ce1b583bc70ce1b3266470ce3ba63ec71ce3b5a3c471ce3b3466871ce19c738eee0e4ba73f0724e4b546fc724e4b306fc724e19c9392cc8e39c9392cd1d834d760d39b9b5476acc1a19c368670da21c768871ddc9c9⟩,
  ⟨9,6,[0x55ff000055ff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1b9bb0706dcd983b567ccc1983706e6cc0e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee0e4ba73f0724e4b726e6724e4b30772724e19c9392ccce39c9392cd5a73b069aec1aa354868cc1bcb306b070dac1c36b471dad1c785c725bf1c9⟩,
  ⟨9,4,[0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff55aaffff55aa, 0xffffffff00000000],hints 0x392e9dcc9c9386e91cb9c339270ce4b4338ee99cc1c739271ce4b4438671ce3bb8684ed1c0342684725bf1c968670da19c368871da21c7⟩,
  ⟨9,5,[0x55aa55aa55aa55aa, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d50e1ba467670ce1b5866e70ce3ba667a71ce3b5a67271ce19c738eee1a13b4690d09a13546f0d09a19c368670da21c768871ce4ba767c724e4b545d2724e19c9392d0ce39c9392d11bf1c9⟩,
  ⟨9,5,[0xffaa0000ffaa, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b0732d50e1ba467670ce1b596b270ce3ba667a71ce3b5b6b671ce19c738eee1bf3b9772df9b7b546fcd51a19c33a470da21c73ac71ce4ba767c725b99c9386724e4b5938e724e4b5b392d09dc9c9⟩,
  ⟨9,6,[0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa41d6a8f29d83b0795071b1354760d50e4bb0392e9e0e3a774eec19f1c983a724e4b73392badaa354692dcdb99c96a8724e1c1d386e91d83a47490719d9c376070ce1b54386d61b9b586b0d519b9c36e670dac1c939270da49c3386724e4b58834d64e3bb038ee9a0e3a674cec19e9c783a71ce3b5438ed69b9b5a6b4d519c9c76e671dad1c939271e0c9c738e724e4b5a836d6ddc1c338671e0d9c738e70ce3bb8836ee1bf3b06fcee60e3b9772ec1dcb7e83adf9dcb736e6df9aa3546fcdcdbf3b96a8d51a4aea684df8e49c96fcd0da1b9338670dc9b433a4df8e19c36fcd11a238b38e71dc5b443acdf8e39c7⟩,
  ⟨9,5,[0xff000000ff00, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0xe4ba7732724e1ba472e70ce49c3392cc8e3ba673071ce49c7392cd0e19c738eee1bf3de700df9b79c968670da19c368871da21c7660e0d9f330660725b99c966470d991c366871d9a1c7660df9b9b30⟩,
  ⟨9,6,[0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0xe4ba73f0725b9bb0706dcdaa1c9660ef99f330660725a49c9660bb5b9b30386e90f91c339270ce4b32386d64ee1c3386cc9991c338ee98fb1c739271ce4b3438ed6cf01c738ecd19a1c738671ce3bb86fcf79d837e772725b9b7e6fceedbcb3068670da19c368871da21c7⟩,
  ⟨9,5,[0xaaaa0000aaaa, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x1983be732cc0e1ba43e470ce1b3266470ce3ba63ec71ce3b3466871ce19c738eee1bf3de704df9b7b3068670da19c368871da21c7392e9cfc1c9392cc1b99c9386724e4b3238e724e4b34392df9b99c9⟩,
  ⟨9,6,[0xaaaa0000aaaa, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6a8ec1b7354660ef99f330660d5177b30386e90f91c3386d65ac9c3386cc9991c338ee98fb1c738ed6dad9c738ecd19a1c738671ce3bb86fcf79d837e6e4d51bf3546f2cc1a19c368670da21c768871ce4ba73f0725b99c9392cc1a51c9386724e4b3238e724e4b34392dfa171c9⟩,
  ⟨9,6,[0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x1983be67ccc1b9bb0706dcdaa330386e90f91c3386cc9991c3386d619b1c338ee98fb1c738ecd19a1c738ed699c1c738671ce3bb8392e9cfc1c9392cc1a49c9392bbdb99c9386724e4b3238e724e4b346f2f6dd837976acc1b9b796f2ee9a19c368670da21c768871dbf1c9⟩,
  ⟨9,6,[0xff000000ff00, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6a8ec1ccb54386e90f91c3386d60ef1c338ee98fb1c738ed68f11c738671ce3bb8392e9cfc1c9392d51769c9386724e4b3238e724e4b346f2f6dd83796e0d51bcb5468670da19c368871da21c76fc725983be67ccc1b9b3066470d991c366871d9a1c7660725a49c9660de61a330⟩
]
def nodesBlock46 : Array Node := #[
  ⟨9,7,[0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3547dad51e53b0760f29f63626a8ec1aa330760cc1df3ec77cef9d833e660fb5983306e6cc1793546a8bc5b9b73660d51981c37da70dd23b0748e91f61f2386ec0e19c36a870dac3736b0d61aa1de386dcce19c366070d993e7664cc998332386fa4e19c776071dd33ec74ce99d81f638efb4e39c76a871dad3736b4d69aa1e238edcce39c766071d9a3e8668cd19833438efa0e3bb838670ce3be838e71ce19c7770fa1dc1c9760725d3bec74ee9dd81f8392fb4e49c96e6725783546a8bb9b9b73392d50e49c9692725a5330660d29a4aec7ce70ce19c9664724e49c3393039993327d071ce39c9668724e49c7392fa19a3347d8ec1d834d7d8d35a6bb0760fb1f6b4e5d0dcdb9ae76a8d51733736e6b95aa354820d25bcb4d660cc1a8343686d2ce19c3696d0da1b5038670df4344688d3ce39c769ed11a23e838e71e0234a6fcd34e49c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaa0000ffaa0000, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51a73b069aec1b9b54660ed59f330660d51bcb30660de5bcb30386e90f91c3386d61ac1c3386da5b49c3386cc8e91c338ee98fb1c738ed69ad1c738eda9b51c738ecd0eb1c738671ce3bb8392e9cfc1c9392d51bf1c9392df9bf1c9392cc1bf1c9386724e4b3338e724e4b35⟩,
  ⟨9,6,[0xffaa0000ffaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51bcbb576ade5ca3546f2d50e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee1bf3b9772df9b3b546fcd51bcb7e6fcbace1b32386ccce3b3438ecd5d834d760d39b9b54660cc1dab79386d60e1b5838ed68e3b5a392725dcb7e⟩,
  ⟨9,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3547f2d51e53b0760f29fc3626a8ec1aa3f8760ec1a6bf869ad35d83b07f0fe5a73496e6dcd7ab546a8d25b9b735e8d51aa379760de5dabf876aed5d83b56f2fe5bcbb56e6dcdbcb546a8de5b9b7976ad51aa349808cc1bcb4d66070dfc9c3748ec1d23a47f07c8e1bb038670daa1c36b0dcdac3586a8778e1b73386d61a8358386d24e19c36a070dac3f56b070dc91c3664de599332724748e1b7938671dd81c774cfe1d33a67607d8e3bf938e71daa1c76b4dcdad35a6a8788e3b7338ed69a7b5a38efd8e39c769e71dad3f66b471dc49c7668de59a334712758e3b7938eee0e19c338efd8e39c738671ddc3f6770df9d837e772fe1dcbb9760ee5bf3f96fcee5b9b736fcd51aa37e6e6df9dcb546a8d26081c96fcd34e4b496f2de5bf3496fcd29a4aec6fc70ce1b93664cc9c99c3386df9993336fc71ce3b8b668cd1c59c738edf99a335⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff00aaffff00aa, 0xffffffff00000000],hints 0x6a90a5aa3ca760ec1e54286c4d51d8354660ec1983be850ef9df3b0700cc214b30660dcd983796a8d51bcb736f2cc1aa3303870a4e1ba4760e91d24286d870dd81c3664d51991c36e670ce1b54386cc9b9b32386cc0e1b326f2cc99933066470dbc9c338eec0e3ba6850e99d33b06da71e149c7668d519a1c76e671ce3b5438ecd1b9b3438ecc0e3b346f2cd19a33066871dbc9c777070ce19c784871ce39c338eee2123b86fcec1bf3b9850ee5dcbb0772dfa14b7e772dcce4b7e6a8725bf3736fcee5aa354694de5a137e660cc1bf3796fcd29983306fc70ce1b93664cc9c99c3386df9993336fc71ce3b8b668cd1c59c738edf99a335⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff00aaffff00aa, 0xffffffff00000000],hints 0x1a73b069aec214bb0850ec1aa354660ef99f330660de5bcb30660de5bcb30386e90f91c366470ce1b32386d60ef1c3386cc9991c338ee98fb1c766871ce3b3438ed68f11c738ecd19a1c738671ce3bb86fcee5dcb7e392725bf3b9772df9bf3b9684cc1bf330386cc8e1b3338ecd0e3b35⟩,
  ⟨9,5,[0xff000000ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff550000ff550000, 0xffffffff00000000],hints 0x1aa3b0700d50e1ba46d870ce1b586b070ce3ba66da71ce3b5a6b471ce19c738eee0e4ba76dc724e4b546fc724e19c9392ccce39c9392cd5983b567ccc1b9b3066470ce91c366871ceb1c7660725dc9c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xff550000ff550000, 0xffffffff00000000],hints 0x6a90ddaa3ca760ec1e54366c4d51d8354660ec1983b586ced5dabb067ccc21bb30660dcd982f96a8d51a53736e6cc1aa3303870dce1ba4760e91d24366d870dd81c3386d50e1b586e6d61ac3546b070db99c3386cc0e1b3276acc9993303a470dda9c338eec0e3ba686ce99d33b06da71e1b9c738ed50e3b5a6e6d69ad3546b471db99c738ecc0e3b34862cd19a3303ac71e189c777070ce19c786271ce39c338eee218bb8392ec0e4ba786ce9dd3bb06dc7261b9c9392dcce4b7e6a8d51bf3736fc725aa1c9392ed4e4b7e660cc1bf3b56fc725981c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xff550000ff550000, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x21bbb086cec1a73b069aec1aa354660ed59f330660be5dd330660de613330386e90f91c3386d60ef1c3386d61ac1c3386cc8e91c338ee98fb1c738ed68f11c738ed69ad1c738ecd0eb1c738671ce3bb8392e9cfc1c9392d9dbf1c9392df9bf1c9392cc1bf1c9386724e4b3338e724e4b35⟩,
  ⟨9,6,[0xff000000ff00, 0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b0732d50e1ba43e470ce1b583bc70ce3ba63ec71ce3b5a3c471ce19c738eee1bf3b9772df9b7b546fcd50e1b32386ccce3b3438ecd5bcbb07b6de57cb546f2d50e1b32386cc8e3b3438ecd0e49c9660ef99f3306e6cc1991c366470d9a1c766871d98342772cc1dab30⟩,
  ⟨9,7,[0xaa00aa00aa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x35480ad51e53b0760f2a023626a8ec1aa330760cc1df40477cef9d833e661015983306e6cc17e3546a8d29b9b73660d51981c380a70dd23b0748e92021f2386ec0e19c36a870dac3736b0d61aa1de386dcce19c366070d9934a664cc998332387008e19c776071dd340474ce99d81f638f014e39c76a871dad3736b4d69aa1e238edcce39c766071d9a401668cd19833438f004e3bb838670ce3c0138e71ce19c7771005dc37e760df9dcc04772ee5d83b96fd015bf3b96e6dcdbf3546a8df9b9b7e772d51aa34a692d09bf3496fcd29983306fc70ce1b93664cc9c99c3386df9993336fc71ce3b8b668cd1c59c738edf99a335809015a734d760ec1a6c0469b011d83b05f6d297d34a6a8d517c34a5eed29aa3547f0d25bcb4d660cc1a81c3386d45993326a270ce1b50664cca009c738ed3d9a33469e71ce3c01668cd1f634a392d35bf1c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff5500ffff5500, 0xffffffff00000000],hints 0x6a90adaa3ca760ec1e542a6c4d51d83546f2ec1bcbb5854ed5dabb076ade615b7976adcd983796a8cc1bcb736f2ed5aa3543870ace1ba4760e91d242a3e470dd81c3386d50e1b326e6cc99935466470db99c3386e48e1b326f2cc9993923a470dbc9c338eec0e3ba6854e99d33b03ec71e159c738ed50e3b346e6cd19a35466871db99c738ee24e3b346f2cd19a3893ac71dbc9c777070ce19c784a71ce39c338eee212bb8392ec0e4ba7854e9dd3bb03f0726159c9392dcce4b7e6a8d51bf3736fc725aa1c9392de4e4b7e692d09bf3796fc725a49c96fc70ce19c9664724e49c3392df9993326fc71ce39c9668724e49c7392df99a334⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffff5500ffff5500, 0xffffffff00000000],hints 0x1a73b069aec215bb0854ec1aa3546f2ed5dab79660cc1bcbb576ade5bcbb5386e90f91c3386cc9991c3386d61ac1c3386cc8e91c338ee98fb1c738ecd19a1c738ed69ad1c738ecd0eb1c738671ce3bb8392e9cfc1c9392df9bf1c9392df9bf1c9392d09bf1c9386724e4b3238e724e4b34⟩,
  ⟨9,5,[0xaaaa0000aaaa, 0xaaff0000aaff0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x1983b5732cc0e1ba43e470ce1b323a470ce3ba63ec71ce3b343ac71ce19c738eee1aa3b06dcd51aa3306fccc1ac9c36b270dad9c76b671ce4ba73f0724e4b30772724e19c9392ccce39c9392cd5b99c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xaaff0000aaff0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x660ec1983b5870ed5dabb0732cc21cb303870e4e1ba4760e91d24383e470dd81c3386cc0e1b326f2cc9993303a470dbc9c338eec0e3ba6870e99d33b03ec71e1c9c738ecc0e3b346f2cd19a3303ac71dbc9c777070ce19c786671ce39c338eee219bb86a90e5aa3ca760ec1e54386c4d51d83546a8de5aa373660cc1b9b796f2d51983306e6d61ac35438670daa3583bcdcce19c36e6d69ad35438e71daa35a3c4dcce39c7392ec0e4ba7870e9dd3bb03f07261c9c9392de4e4bb9660cc1dcb796f2725981c977270ce19c9664724e49c3392ee59933386671ce39c9668724e49c73930cd9a335392dcce4b006a8d51a4b736e6725aa1c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xaaff0000aaff0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x21cbb0870ec1983b567ccc1983796f2cc0e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee1a73b069aec1aa3546f2cc1bcb306b070dac1c36b471dad1c7392e9cfc1c9392c01dd9c9392cc1bc9c9386724e4b3338e724e4b35392dfa109c9⟩
]
def nodesBlock47 : Array Node := #[
  ⟨9,6,[0xaaaa0000aaaa, 0x5500550055005500, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06dcd51bcbb576ade5b7b546f2d50e1ba43e470ce1b596b270ce1b323a470ce3ba63ec71ce3b5b6b671ce3b343ac71ce19c738eee1bf3b07bcdf9803546fcd519833066470d991c366871d9a1c7392e9cfc1c96e6724e4b4276a724e19c9392cc8e39c9392cd1dc9c9⟩,
  ⟨9,7,[0x5500550055005500, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x354822d51e53b0760f2a083626a8ec1aa379760de5dac1076aed5d83b56f3045bcbb56e6dcdbcb546a8de5b9b7976ad51aa1c382270dd23b0748e92081f2386ec0e19c36a870dac3736b0d61aa1de386dcce19c372470d99379664cc9c91d2386de4e19c776071dd341074ce99d81f638f044e39c76a871dad3736b4d69aa1e238edcce39c771271d9a379668cd1c49d638ede4e3bb838670ce3c0d38e71ce19c7771035dc1c9760725d3c1074ee9dd81f8393044e49c96e672581b546a8d25b9b73392d50e4b4a692d09a4b796f2725a49c969270ce19c9664724e49c3392fa99933281a71ce39c9668724e49c73930359a334821045a734d760ec1a6c1069b041d83b0604d2580b496a8d517fb495fcd25aa3547d8d259834d6f2cc1a8b32664d40e19c36a0cc99935138670e06b34668d3ce39c769ecd19a40d38e71dfc3496fcd34e49c9⟩,
  ⟨9,6,[0xaaaa0000aaaa, 0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983b567ccc1983546f2cc0e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee1bf3b070cdf9b3b546f2cc1bf3306d270dac9c36d471dad9c7392e9cfc1c9776724e4b30772724e19c9392ccce39c9392cd5a69c9⟩,
  ⟨9,6,[0x5500ff005500ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51bcbdb760de5b83546f2d50e1ba43e470ce1b583bc70ce1b3266470ce3ba63ec71ce3b5a3c471ce3b3466871ce19c738eee0e4ba73f0724e4b54776724e4b786f2724e19c9392ccce39c9392cd5d834d760d3a1c3546e6d519833066470d991c366871d9a1c7772725bf1c9⟩,
  ⟨9,5,[0x5555aaaa5555aaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6ceec1b7367660ed59f330660d9dbcb30386e90f91c3386d60ee1c3386cc8e91c338ee98fb1c738ed68f01c738ecd0eb1c738671ce3bb8392e9cfc1c9392d51bf1c9392cc1bf1c9386724e4b3338e724e4b35⟩,
  ⟨9,6,[0xaaaa0000aaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0xe4ba73f07260f3b0766ecdaa1c9660ed59f330660725bc9c9660de5bcb30386e90f91c339270ce4b33386d60ee1c3386cc8e91c338ee98fb1c739271ce4b3538ed68f01c738ecd0eb1c738671ce3bb86fcec1c337e60e725b9b7e6f2cc1bf3306d270dac9c36d471dad9c7⟩,
  ⟨9,5,[0x5555ff005555ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x6f2f6dc0379386e91b61c3386cc9991c338ee99b69c738ecd19a1c738671ce3bb8392e9db71c9392dbdbc9c9386724e4b3338e724e4b356a8e0db1354660cc1b9b5466470d991c366871d9a1c76a8725bf1c9⟩,
  ⟨9,6,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x1aa3ca6c4d51bcbdb760de598330386e90f91c3386cc9991c3386cc9991c338ee98fb1c738ecd19a1c738ecd19a1c738671ce3bb8392e9cfc1c9392d51dc9c9392ee5bc9c9386724e4b3338e724e4b356e6ec1c1b73612d51bcb736f2ee9b49c36d270db51c76d471dbf1c9⟩,
  ⟨9,6,[0xff000000ff0000, 0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x660ed5ccb30386e90f91c3386cc8e91c338ee98fb1c738ecd0eb1c738671ce3bb8392e9cfc1c9392cc1dc9c9386724e4b3338e724e4b356e6ec1c1b736e0cc1b9b306d270db49c36d471db51c76fc725aa3b06c4d51bcb306b070dac1c36b471dad1c76a8725a49c96a8dce1c354⟩,
  ⟨9,7,[0xaaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3547e4d51e53b0760f29f8b626a8ec1aa330760cc1dabf176aed5d833e660fc998330616cc1bcb546a8de585379660d51981c37e470dd23b0748e91f89f2386ec0e19c36a870dac3eb6b0d61aa358386face19c366070d99379664cc9981d2386de4e19c776071dd33f174ce99d81f638efc8e39c76a871dad3ee6b4d69aa35a38efb8e39c766071d9a379668cd1981d638ede4e3bb838670ce3bee38e71ce19c7770fb9dc1c9760725d3bf174ee9dd81f8392fc8e49c969272582b546a8c21a4bbb392de4e4bb9660cc1dcb796f2725981c977270ce19c9664724e49c3392ee5993337dc71ce39c9668724e49c7392fb99a3357e2fc9a734d760ec1a6bf169afc5d83b082ad25b9b4d6a8d51833796f2d2998330694de5bcae5660cc1a83696d2d2ce19c3696da5b4b5038670df736a6d4d3ce39c769eda9b53ee38e71e04b056fcd34e49c9⟩,
  ⟨9,5,[0xffaaaa00ffaaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x660ed5ccb30386e91b61c3386cc8e91c338ee99b69c738ecd0eb1c738671ce3bb86fcf79c137e6decc1bf330386cc8e1b3238ecd0e3b346a8e0db13546a8cc1bcb30386cc8e1b3238ecd0e3b34392725b9b54⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x1aa3ca6c4d51983b567ccc19835476acc1b9bb0706dcd86b546f2cc0e1ba46d870d991c3386cc8e1b323a470ce1b736ee70ce3ba66da71d9a1c738ecd0e3b343ac71ce3b736ea71ce19c738eee1bf3de760df8e49c976acc1bf3306e6df9bf3bb386cc8e1b3238ecd0e3b34⟩,
  ⟨9,6,[0xff000000ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x6a8f29b13546f2f6dc0379728d51bcb54386e91b61c366470ce1b32386cc9991c338ee99b69c766871ce3b3438ecd19a1c738671ce3bb86fcf79d837e392725bcb7e6fcbb4e1b32386cc8e3b3438ecd1b9b83760dce143546e6d519833066470d991c366871d9a1c7776df9b9b7e⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00aa00ff00aa00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983be67ccc1983546e6cc1d834d760d39b9b546e6d51bcb30386e90f91c3386d60ef1c3386cc9991c3386d0da19c338ee98fb1c738ed68f11c738ecd19a1c738ed11a21c738671ce3bb8392e9cfc1c9392d51bf1c9392cc1bf1c9392df9bf1c9386724e4b3238e724e4b34⟩,
  ⟨9,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffaaaaffffaaaa, 0xffffffff00000000],hints 0x3fd760ec1a6bfd69ad35d83b07faff9a73737fcdcdecbb0760f65feb836e6ec1b9b49812d51b9b4d6a8cc1d833076aff5dabb5760cf9983fe660cc1a53306f2d25bcb79692de598310660cc1b9b306f2c3dbcb796e6de59830e66070dff1c3748ec1d23a47fa7c8e1bb0386cc9a8332386d24e19c36a070d993f766470dc89c36b0dcdac358722778e1b7338670d981c3664de599332660748e1b7938671dd81c774cff5d33a67607d8e3bfe38ecd1a7b3438efe8e39c769e71d9a3fa66871dc41c76b4dcdad35a710788e3b7338e71d981c7668de59a334660758e3b7938eee0e19c338efe8e39c738671ddc3fa770df9d837e7bcff5ef3de760ec1bf3fe6fcd260a9c96fcd34e4b496e6dcdbf3496fcc21a4bbb692de5bcb7e660cc1bf3796fcbb9983306fc70ce1b93664cc9c99c3386df9993326fc71ce3b8b668cd1c59c738edf99a334⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff005500ff005500, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51d83b576b0c9dab54774d51a73b069aec1b9b54854d5198330386e90f91c3386d60ef1c3386cc8e91c3386cc9991c338ee98fb1c738ed68f11c738ecd0eb1c738ecd19a1c738671ce3bb8392e9cfc1c9392d51bf1c9392d09bf1c9392df9bf1c9386724e4b3238e724e4b34⟩
]
def nodesBlock48 : Array Node := #[
  ⟨9,5,[0xaaaa0000aaaa, 0xaa00ff00aa00ff00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b0732d50e1ba43e470ce1b596b270ce3ba63ec71ce3b5b6b671ce19c738eee1983b567ccc1983546fccc1991c33a470d9a1c73ac71ce4ba73f0725b99c9386724e4b3338e724e4b35392cc1dc9c9⟩,
  ⟨9,6,[0xaaaa0000aaaa, 0x5555000055550000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1b3bb06dcd9d983b567ccc1983676f2cc0e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee1bf3b07bcdf9aa354626cc1bf3306b270dac1c36b671dad1c7392e9cfc1c96e6724e4b30772724e19c9392ccce39c9392cd5839c9⟩,
  ⟨9,6,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x6a8f29b13546f2f6dd8379660cc0e1ba43e470ce1b3266470ce1b3266470ce3ba63ec71ce3b3466871ce3b3466871ce19c738eee1bf3de704df9b3b546fcd51bcb7e6fcbbce1b32386cc8e3b3438ecd1b9b83760dce153546e6d51dd3796e6de4e1b32386cc8e3b3438ecd0e49c9⟩,
  ⟨9,6,[0xaaaa0000aaaa, 0xff000000ff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x1983b5732cc0e1ba43e470ce1b323a470ce3ba63ec71ce3b343ac71ce19c738eee1bf3de704df9b7b306fccc0e1b32386cc8e3b3438ecd1aa3b06c4d51bcb306b070dac1c36b471dad1c76a8d9da4b546e6e0dd837376acc1b9b30386cc8e1b3238ecd0e3b3439272586b54⟩,
  ⟨9,7,[0xaaaa0000aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x354814d51e53b0760f2a04b626a8ec1aa330760cc1dac0976aed5d833e6610299833062ccc1bcb546a8de58ab79660d51981c381470dd23b0748e92049f2386ec0e19c36a870dac4036b0d61aa35838700ce19c366070d99379664cc9981d2386de4e19c776071dd340974ce99d81f638f028e39c76a871dad4066b4d69aa35a38f018e39c766071d9a379668cd1981d638ede4e3bb838670ce3c0638e71ce19c7771019dc37e760df9ef4097bcf79d83b06fd029bf314692d9dbf3496fcc15aa354606de5bcb7e660cc1bf3796fcbc1983306fc70ce1b93664cc9c99c3386df9993326fc71ce3b8b668cd1c59c738edf99a334812ec1d834d812d35a6bb07610260534e7fad25b9b4d6a8d51893b576ad2998330694ed5daae7660cc1a81c3386d2d9933269670ce1b50664cca031c738ed3d9a33469e71ce3c06668cd1f8b05392d35bf1c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff55ff00ff55ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6e709db9bd9760ec1ecc26706dcdd8373660ec1983b584ced5dabb067ccc213b30660dcd98379694d51bcb736f2cc1a533038709ce1ba4760e91d24263e470dd81c3386e44e1b586e6d61ac39166c70db99c3386cc0e1b326f2cc9993303a470dbc9c338eec0e3ba684ce99d33b03ec71e139c738ee20e3b5a6e6d69ad38867071db99c738ecc0e3b346f2cd19a3303ac71dbc9c777070ce19c784671ce39c338eee211bb8392ec0e4ba784ce9dd3bb03f0726139c9392dcce4b7e692d9dbf3736fc725a49c9392de4e4b7e660cc1bf3796fc725981c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩,
  ⟨9,6,[0xaa00ff00aa00ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6a90d5aa3ca760ec1e5434732d51d83543870d4e1ba4760e91d24343e470dd81c3386d50e1b586e6d61ac3543bc70db99c338eec0e3ba6868e99d33b03ec71e1a9c738ed50e3b5a6e6d69ad3543c471db99c777070ce19c786071ce39c338eee2183b8392ec0e4ba7868e9dd3bb03f07261a9c9392dcce4b136a8d51a4b736e6725aa1c977270ce19c9664724e49c3392ee59933386071ce39c9668724e49c73930c19a335660ec1983b5868ed5dabb067ccc21ab30660dcd983796a8d51bcb736f2cc1aa3306f2cc99933038670d983323a4de4e19c36f2cd19a33038e71d983343acde4e39c7660ee598379392725bcbb96f2cc0e49c9⟩,
  ⟨9,6,[0xaa00ff00aa00ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51d84347610d5b9b546e6d50e1ba43e470ce1b583bc70ce1b3266470ce3ba63ec71ce3b5a3c471ce3b3466871ce19c738eee0e4ba73f0724e4b546e6724e4bb9772724e19c9392ccce39c9392cd5d834d760d39b9b546e6d519833066470d991c366871d9a1c76fc725dc9c9⟩,
  ⟨9,6,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x660ed59f3306e6ec1c1b736f2cc0e1ba46d870ce1b323a470ce1b736ee70ce3ba66da71ce3b343ac71ce3b736ea71ce19c738eee0e4ba76dc724e4b30772724e4b726e6724e19c9392ccce39c9392cd5aa3b06c4d51aa330694cc1aa37386cd51ac1c36b070dad1c76b471dbf1c9⟩,
  ⟨9,6,[0xff000000ff00, 0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000],hints 0x1bcbdb700de4e1ba46d870ce1b3266470ce3ba66da71ce3b3466871ce19c738eee0e4ba76dc724e4b6f6f2724e19c9392ccce39c9392cd5aa3b06c4d51aa379694d51ac1c36b070dad1c76b471dbf1c96e6e0dd8373660cc1991c366470d9a1c766871ddc9c96e672584b54⟩,
  ⟨9,7,[0x5555000055550000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x37382cdcdecbb0760f660ab836e6ec1b9b30760cc1dac1576aed5d833e661059983306e6cc1bcb1c6f2de5b9b79660c6d981c382c70dd23b0748e920a9f2386ec0e19c372270dac3736b0d61c89de386dcce19c366070d99379664cc9981d2386de4e19c776071dd341574ce99d81f638f058e39c771071dad3736b4d69c41e238edcce39c766071d9a379668cd1981d638ede4e3bb838670ce3c1238e71ce19c7771049dc1c9760725d3c1574ee9dd81f8393058e4b14692d9da4b736e6725a49c9392de4e4bb9660cc1dcb796f2725981c977270ce19c9664724e49c3392ee59933382471ce39c9668724e49c73930499a33582b059a734d760ec1a6c1569b055d83b07e2d25aa34d6e6d518d349632d2598330694d258c349660cc207b586b0d40e19c36a0d61ac34938670e0935a6b4d3ce39c769ed69ad41238e71dfeb496fcd34e49c9⟩,
  ⟨9,6,[0xaaaaaa00aaaaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983b567ccc198354774cc0e1ba43e470ce1b583bc70ce1b323a470ce3ba63ec71ce3b5a3c471ce3b343ac71ce19c738eee1bf3de760df9b93546fcd51bc3306fccc0e1b32386cc8e3b3438ecd1d834d760d3a1b3546e6d51dab306f2cc0e1b32386cc8e3b3438ecd0e49c9⟩,
  ⟨9,6,[0xff000000ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51bcbb0708de5b8354386e90f91c3386d60ef1c3386de5be1c338ee98fb1c738ed68f11c738ede5bd1c738671ce3bb8392e9cfc1c9392d51bf1c9392df9bf1c9386724e4b3338e724e4b35660ed59f330774cc1a6b3066470ce91c366871ceb1c7660725dc9c9⟩,
  ⟨9,5,[0xffff0000ffff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6e0ec1c0370386e90f91c3386d619b1c338ee98fb1c738ed699c1c738671ce3bb8392e9cfc1c9392df9bf1c9386724e4b3338e724e4b35660ed59f330660d51bcb3066470ce91c366871ceb1c7660725bc9c9⟩,
  ⟨9,6,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x1983b567ccc20fbb0764ec9aa3306f2ec1c2379640cc1b9b79386e90f91c3386cc8e91c3386d619b1c3386de5be1c338ee98fb1c738ecd0eb1c738ed699c1c738ede5bd1c738671ce3bb8392e9cfc1c9392cc1bf1c9392df9bf1c9392df9bf1c9386724e4b3338e724e4b35⟩,
  ⟨9,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff000000ff000000, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x3547e8d51e53b0760f29f9b626a8ec1aa330760cc1dabf376aed5d833e660fd198330694cc18fb546a8c85a53ba7e6fd1a734d760ec1a6bf369afcdd83b082ed29b9b4d6a8d5205b1f6f2d3598330386fd0e1ba4760e91d23f33e470dd81c3386d50e1b587ded61ac3543bc70df79c3386cc0e1b3276acc9993303a470dda9c3386d2ce1b956a2e55cab4b72a70da89c338eec0e3ba67e6e99d33b03ec71dfa1c738ed50e3b5a7e0d69ad3543c471df81c738ecc0e3b347e0cd19a3303ac71df81c738ed3ce3b967e0e59cb34f72c71df81c777070ce19c77e071ce39c338eee1f83b8392ec0e4ba77e6e9dd3bb03f0725fa1c9392c6ce4b7e6a8d51bf30e6fc725aa1c9392ed4e4b7e660cc1bf3b56fc725981c9392d24e4b7e63cdf9bf3496fc725729c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩
]
def nodesBlock49 : Array Node := #[
  ⟨9,6,[0xaaaaaa00aaaaaa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983be67ccc1983546f2cc0e1ba43e470ce1b586b070ce1b3266470ce3ba63ec71ce3b5a6b471ce3b3466871ce19c738eee0e4ba73f0724e4b546e6724e4b306f2724e19c9392cc8e39c9392cd1d834d760d39b9b546e6d51bcb306f2cc1a19c368670da21c768871dbf1c9⟩,
  ⟨9,7,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffff00ffffff00, 0xffffffff00000000],hints 0x3ff760ec1a6bff69ad35d83b07ff001a7373800dcdecbb0760f65ffb836e6ec1b9b4a816d51b9b4d6a8de5d83797b6ffdedbdb760ec1bcc006f2d2a0bb306f2d359834a6e6dcdbcb4a6f2c85a53ba387000e1ba4760e91d23ff3e470dd81c3386d44e1b32694cc99935166470dfd9c3386e44e1b586e6d61ac3916b070db99c3386e48e1b326f2cc99939266470dbc9c338eec0e3ba67fee99d33b03ec71e001c738ed3ce3b347f8cd19a34f66871dfe1c738ee20e3b5a6e6d69ad3886b471db99c738ee24e3b346f2cd19a38966871dbc9c777070ce19c77f871ce39c338eee1fe3b8392ec0e4ba77fee9dd3bb03f0726001c9392d24e4b7e694df9bf3496fc725919c9392dcce4b7e62adf9bf3736fc725851c9392de4e4b7e694df9bf3796fc725789c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩,
  ⟨9,6,[0xaaaa00aaaaaa00aa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983be67ccc1983546f2cc0e1ba43e470ce1b583bc70ce1b3266470ce3ba63ec71ce3b5a3c471ce3b3466871ce19c738eee1d83b97730b1dcb54776d51a13306f2cc0e1b32386ccce3b3438ecd5a73b069aec1b9b54850d51bcb306f2cc0e1b32386cc8e3b3438ecd0e49c9⟩,
  ⟨9,5,[0xff000000ff00, 0xaa00aaaaaa00aaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b0700d50e1ba43e470ce1b596b270ce3ba63ec71ce3b5b6b671ce19c738eee0e4ba73f0724e4b546fc724e19c9392ccce39c9392cd5983b567ccc1b9b3066470ce91c366871ceb1c7660725dc9c9⟩,
  ⟨9,6,[0xff000000ff00, 0xff000000ff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1b83b0700dc0e1ba43e470ce1b586b070ce3ba63ec71ce3b5a6b471ce19c738eee0e4ba73f0724e4b7e6fc724e19c9392ccce39c9392cd5bcbb07b6de5aa3546b070dac1c36b471dad1c764c725bc9c9660ed59f3306e6cc1991c33a470d9a1c73ac71d981c977272590330⟩,
  ⟨9,7,[0xff000000ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x354818d51e53b0760f2a05b626a8ec1aa379760de5edc0b7b6f6dd83b06f3031bcb27694dc1bcb4a6f2c7daa354387030e1ba4760e91d240b3e470dd81c3386d50e1b5880ed61ac3543bc70e039c3386e48e1b326f2cc99939266470dbc9c338eec0e3ba6816e99d33b03ec71e061c738ed50e3b5a810d69ad3543c471e041c738ee24e3b346f2cd19a38966871dbc9c777070ce19c781071ce39c338eee2043b8392ec0e4ba7816e9dd3bb03f0726061c9392c70e4b7e6a8d51bf30f6fc725aa1c9392de4e4b7e5f8df9bf3796fc725791c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335816ec1d834d816d35a6bb076102e0634e7fed29b9b4d6a8d51f9b1f660d35bcb306a2cc99934b38670da5b32664d44e19c3810cd19a34f38e71da7b34669020e39c764aee5dcb49392725a4bb9772b9ce49c9⟩,
  ⟨9,6,[0xaaffaaaaaaffaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6e7089b9bd9760ec1ecc21706dcdd8373660ec1983b5842ed5dabb067ccc211330660dcd98379694de5bcb736f2cc1a5330387088e1ba4760e91d24213e470dd81c3386e44e1b596e6d65acb913b870db99c3386cc0e1b326f2cc9993303a470dbc9c338eec0e3ba6842e99d33b03ec71e111c738ee20e3b5b6e6d6dadb883c071db99c738ecc0e3b346f2cd19a3303ac71dbc9c777070ce19c784071ce39c338eee2103b8392ec0e4ba7842e9dd3bb03f0726111c9392dcce4b7e692d51bf3736fc725a49c9392de4e4b7e660cc1bf3796fc725981c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩,
  ⟨9,6,[0xaa00aaaaaa00aaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x6a90bdaa3ca760ec1e542e6dcd51d8354660ec1983b585ced5dabb067ccc217b30660dcd983266a8d51a53736e6cc1aa3303870bce1ba4760e91d242e3e470dd81c3386d50e1b596e6d65acb546b270db99c3386cc0e1b3276acc9993303a470dda9c338eec0e3ba685ce99d33b03ec71e179c738ed50e3b5b6e6d6dadb546b671db99c738ecc0e3b3485acd19a3303ac71e169c777070ce19c785a71ce39c338eee216bb8392ec0e4ba785ce9dd3bb03f0726179c9392dcce4b7e6a8d51bf3736fc725aa1c9392ed4e4b7e660cc1bf3b56fc725981c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a335⟩,
  ⟨9,6,[0xaa00aaaaaa00aaaa, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x1aa3b06c4d51983b567ccc1983546e6cc0e1ba43e470ce1b586b070ce1b323a470ce3ba63ec71ce3b5a6b471ce3b343ac71ce19c738eee1d842e7610bdb3b546e6d51dab3076acc0e1b32386cc8e3b3438ecd1d834d760d39b9b546e6d51bcb3076acc0e1b32386cc8e3b3438ecd0e49c9⟩,
  ⟨9,7,[0xff000000ff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x373830dcdecbb0760f660bb836e6ec1b9b30760cc1dac1776aed5d833e66106198327694dc1a53736e6cc1a5330387060e1ba4760e91d24173e470dd81c3386e44e1b586e6d61ac3916b070db99c3386cc0e1b3276acc9993303a470dda9c338eec0e3ba682ee99d33b03ec71e0c1c738ee20e3b5a6e6d69ad3886b471db99c738ecc0e3b34828cd19a3303ac71e0a1c777070ce19c782871ce39c338eee20a3b8392ec0e4ba782ee9dd3bb03f07260c1c9392dcce4b7e62cdf9bf3736fc725859c9392ed4e4b7e660cc1bf3b56fc725981c96fc70ce19c9664724e49c3392df9993336fc71ce39c9668724e49c7392df99a33582f061a734d760ec1a6c1769b05dd83b07e6d29aa34d6e6d51ffb4a6f2d3598330826d61ac35138670da8b586b0d28e19c3828d69ad34f38e71da7b5a6b5050e39c7656d2995349392725a4b4a652d28e49c9⟩,
  ⟨9,8,[0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000],hints 0x69ad51a735469af29d83b069af29a6b6269ad51d835469acc1d833069aed5a6bb569aed5d833e69acc1a7330658cc1b9b30650de5aa354648de5b9b79644cc1aa33069a70da71c369ae91d83a469ae91a69f269a70dd81c369670daa1c3696d61b9b58696d61aa1de69670db99c369670d981c3696cc9bcb326a2cc9981d26a270dbc9c369a71dd81c769ae99a6ba669ae99d81f669a71da71c769e71daa1c769ed69b9b5a69ed69aa1e269e71db99c769e71d981c769ecd1bcb3469ecd1981d669e71dbc9c769eee0e19c369e71da79c769e71ce19c769eee1a7bb869a725d81c969ae9da6ba769ae9dd81f869a725a71c963a725b99c962edf9aa354622df9b9b7e618725aa1c9608725bc9c95fadf9983305ecdf9bcb7e5e6725981c9696df8e19c3696725991c96a0724e19c96a0df99933369edf8e39c769e7259a1c969e724e39c969edf99a335⟩
]
def nodesGet (i : Nat) : Option Node :=
  if i < 400 then
    if i < 192 then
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
          if i < 160 then
            nodesBlock9[(i - 144)]?
          else
            if i < 176 then
              nodesBlock10[(i - 160)]?
            else
              nodesBlock11[(i - 176)]?
    else
      if i < 288 then
        if i < 240 then
          if i < 208 then
            nodesBlock12[(i - 192)]?
          else
            if i < 224 then
              nodesBlock13[(i - 208)]?
            else
              nodesBlock14[(i - 224)]?
        else
          if i < 256 then
            nodesBlock15[(i - 240)]?
          else
            if i < 272 then
              nodesBlock16[(i - 256)]?
            else
              nodesBlock17[(i - 272)]?
      else
        if i < 336 then
          if i < 304 then
            nodesBlock18[(i - 288)]?
          else
            if i < 320 then
              nodesBlock19[(i - 304)]?
            else
              nodesBlock20[(i - 320)]?
        else
          if i < 368 then
            if i < 352 then
              nodesBlock21[(i - 336)]?
            else
              nodesBlock22[(i - 352)]?
          else
            if i < 384 then
              nodesBlock23[(i - 368)]?
            else
              nodesBlock24[(i - 384)]?
  else
    if i < 592 then
      if i < 496 then
        if i < 448 then
          if i < 416 then
            nodesBlock25[(i - 400)]?
          else
            if i < 432 then
              nodesBlock26[(i - 416)]?
            else
              nodesBlock27[(i - 432)]?
        else
          if i < 464 then
            nodesBlock28[(i - 448)]?
          else
            if i < 480 then
              nodesBlock29[(i - 464)]?
            else
              nodesBlock30[(i - 480)]?
      else
        if i < 544 then
          if i < 512 then
            nodesBlock31[(i - 496)]?
          else
            if i < 528 then
              nodesBlock32[(i - 512)]?
            else
              nodesBlock33[(i - 528)]?
        else
          if i < 560 then
            nodesBlock34[(i - 544)]?
          else
            if i < 576 then
              nodesBlock35[(i - 560)]?
            else
              nodesBlock36[(i - 576)]?
    else
      if i < 688 then
        if i < 640 then
          if i < 608 then
            nodesBlock37[(i - 592)]?
          else
            if i < 624 then
              nodesBlock38[(i - 608)]?
            else
              nodesBlock39[(i - 624)]?
        else
          if i < 656 then
            nodesBlock40[(i - 640)]?
          else
            if i < 672 then
              nodesBlock41[(i - 656)]?
            else
              nodesBlock42[(i - 672)]?
      else
        if i < 736 then
          if i < 704 then
            nodesBlock43[(i - 688)]?
          else
            if i < 720 then
              nodesBlock44[(i - 704)]?
            else
              nodesBlock45[(i - 720)]?
        else
          if i < 768 then
            if i < 752 then
              nodesBlock46[(i - 736)]?
            else
              nodesBlock47[(i - 752)]?
          else
            if i < 784 then
              nodesBlock48[(i - 768)]?
            else
              nodesBlock49[(i - 784)]?
def fastViews : Fast.Table View := ⟨10,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨795,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 10 = true := by decide +kernel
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
theorem checkNodes_784 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 784 11 = true := by decide +kernel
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
theorem mergeNodes_49 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 795 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 784 11 mergeNodes_48 checkNodes_784
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 795 = true := mergeNodes_49
def rootViewIdx : Nat := 9

end SignedProjection

abbrev W64 := BitVec 64

def pt64 (m : ℕ) : X := fun i : Fin 7 =>
  match i.val with
  | 0 => m.testBit 0
  | 1 => m.testBit 1
  | 2 => false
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

def f1 : F := rs 2 false target

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1_norm : norm64 (proj64 f1) = 0xeac0c880eac0c080#64 := by decide +kernel

def rootMatches64 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xeac0c880eac0c080#64 : W64) &&
      SignedProjection.vk v == 8 &&
      (SignedProjection.vs v).toFinset == vars64.toFinset

theorem no_f1_8 : ¬ CoreSigned.build SignedProjection.signedOps (0xeac0c880eac0c080#64 : W64) 8 vars64.toFinset := by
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

theorem nsmp1 : ¬ Smp 2 false target :=
  good_at (i := 2) (c := false) (f := target) 1 0 11 (by decide +kernel)

theorem low10_target : Low 10 target :=
  one 2 false nsmp1 low9_f1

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

end PEqualNP.Outside.V_meta_95106__k11_aux

theorem PEqualNP.Outside.V_meta_95106__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038614059762742757125590073443571551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038614059762742757125590073443571551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95106__k11_aux.upper, PEqualNP.Outside.V_meta_95106__k11_aux.lower⟩
