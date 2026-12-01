import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101962__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (339953969398533299701855015892022198272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 10 :=
  ⟨witness, witness_fan, by decide, witness_eval⟩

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
def wb0 : Array (BitVec 128) := #[0xff00ff0000000000ff00ff0000000000,0xff000000ff000000ff000000ff000000,0xff00ff00ff00ff000000000000000000,0xaa00aa00aa00aa00aa00aa00aa00aa00,0xcc00cc00cc00cc00cc00cc00cc00cc00,0xf000f000f000f000f000f000f000f000,0xf000f00000000000f000f00000000000,0xcc00cc00cc00cc000000000000000000,0xaa000000aa000000aa000000aa000000,0xff00000000000000ff00000000000000,0xff00ff00000000000000000000000000,0xff000000ff0000000000000000000000,0x80000000800000008000000080000000,0xff000000000000000000000000000000,0x80008000000000008000800000000000,0x80008000800080008000800080008000,0x80008000800080000000000000000000,0xcc00cc00cc000000cc00cc00cc00,0xf0000000f000f000f000f000f000,0xaa00aa00aa00aa00aa00aa00,0x82000000000000008200000000000000,0xa000a000a000a000a000a000a000a000,0xc000c000c000c000c000c000c000c000,0x90000000000000009000000000000000,0x88008800880088008800880088008800,0x84000000840000000000000000000000,0x48004800480048000000000000000000,0x3c000000000000003c00000000000000,0x66000000000000006600000000000000,0x5a005a00000000000000000000000000,0xff0000000000ff00ff0000000000,0xff00ff00ff000000000000000000]
def wb1 : Array (BitVec 128) := #[0x66006600000000000000000000000000,0x60006000000000006000600000000000,0xff000000ff000000ff000000,0x5a0000005a0000000000000000000000,0x3c0000003c0000000000000000000000,0x28000000280000002800000028000000,0x90009000000000009000900000000000,0x90000000900000009000000090000000,0x82000000820000008200000082000000,0x84000000840000008400000084000000,0x82008200000000008200820000000000,0x84008400840084000000000000000000,0xa00a000000000000000000000000000,0x84008400000000008400840000000000,0x30000000c00000000000000000000000,0x30000000000000003000000000000000,0xa000a000000000000000000000000000,0xaa00aa0000000000aa00aa0000000000,0x20008000000000002000800000000000,0x44004400000000004400440000000000,0x50005000000000000000000000000000,0x90009000000000000000000000000000,0x30000000300000003000000030000000,0xf0000000f0000000f0000000f0000000,0xa0000000a00000000000000000000000,0x88000000000000008800000000000000,0x40004000800080000000000000000000,0x90000000900000000000000000000000,0xc00000000000000c000000000000000,0x44004400000000000000000000000000,0xff00ff00ff00ff00ff00ff00ff00ff00,0x84000000000000008400000000000000]
def wb2 : Array (BitVec 128) := #[0x82008200820082000000000000000000,0x22008800000000000000000000000000,0x44000000000000008800000000000000,0xa0000000a0000000000000000000000,0x82000000820000000000000000000000,0xc000000000000000c000000000000000,0xc0000000c0000000000000000000000,0x90009000900090000000000000000000,0x20000000800000002000000080000000,0x50005000500050000000000000000000,0x84008400000000000000000000000000,0xcc00cc0000000000cc00cc0000000000,0xf000f000f000f0000000000000000000,0xaa00aa00aa00aa000000000000000000,0x8000000080000008000000080000000,0x50000000a00000000000000000000000,0xcc000000cc000000cc000000cc000000,0xc0000000c00000000000000000000000,0x22000000000000002200000000000000,0x82008200000000000000000000000000,0x8008000080080000000000000000000,0x88008800000000000000000000000000,0x40004000000000008000800000000000,0x5a004000080000000000000000000000,0x3c000000080000002000000000000000,0x66004000000000002000000000000000,0x30000000800000002000000000000000,0xffffffffffffffffffffffffffffffff,0xffff0000ffff0000ffff0000ffff0000,0xcccccccccccccccccccccccccccccccc,0x44004400000000008800880000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa]
def wb3 : Array (BitVec 128) := #[0xcc000000cc0000000000000000000000,0x40004000000000004000400000000000,0xffc0c0c088000000a000000000000000,0xc0000000800000008000000000000000,0xf000c00080000000a000000000000000,0xaa00800088000000a000000000000000,0x40004000400040000000000000000000,0xaa00000000000000aa00000000000000,0xcc00c000880000008000000000000000,0x3c0000003c0000003c0000003c000000,0xa000a000a000a0000000000000000000,0x5a005a005a005a000000000000000000,0xff00c00088000000a000000000000000,0x82008000000000008000000000000000,0x84000000800000008000000000000000,0x88008800000000008800880000000000,0x88008000000000008000000000000000,0x82000000800000008000000000000000,0xf00000000000f000f00000000000,0xcc00cc00000000000000000000000000,0x84008000800000000000000000000000,0x90000000800000008000000000000000,0x82008000800000008000000000000000,0x22008800000000002200880000000000,0xc0000000c0000000c0000000c0000000,0x80008000800000008000000000000000,0xffffffffffffffff0000000000000000,0xc0000000c000000c0000000c0000000,0x20002000000000002000200000000000,0x8000800080008000000000000000000,0x20000000200000002000000020000000,0xaa000000aa0000000000000000000000]
def wb4 : Array (BitVec 128) := #[0xcc00cc00cc000000000000000000,0xaa000000aa000000aa000000,0xf000f000000000000000000000000000,0xff000f00000000000f000f0000000000,0x66006600000000006600660000000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x84008400840084008400840084008400,0x82008200820082008200820082008200,0x90009000900090009000900090009000,0x90008000800000008000000000000000,0xff003300330033000000000000000000,0x30000000c000000030000000c0000000,0x50005000a000a0000000000000000000,0x8000000080000000800000008000000,0xf000000000000000f000000000000000,0x84008000800000008000000000000000,0x90008000000000008000000000000000,0xa0008000800000000000000000000000,0xc000000080000008000000000000000,0x22008000000000002000000000000000,0xff000000550000005500000055000000,0xffffffff00000000ffffffff00000000,0x44004000000000008000000000000000,0xa008000080000000000000000000000,0x50004000800000000000000000000000,0xa00a0000a00a0000000000000000000]
def wordsGet (i : Nat) : Option (BitVec 128) :=
 if i<64 then
  if i<32 then
   wb0[(i-0)]?
  else
   wb1[(i-32)]?
 else
  if i<96 then
   wb2[(i-64)]?
  else
   if i<128 then
    wb3[(i-96)]?
   else
    wb4[(i-128)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121,125]
def lb1 : Array Nat := #[129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249,253]
def lb2 : Array Nat := #[257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377,381]
def lb3 : Array Nat := #[385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,4098,4102,4106,4110,4114]
def lb4 : Array Nat := #[4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174,4178,4182,4186,4190,4194,4198,31348,31356,31412,31416,31420,31444,31452,31460,31464,31468,31472]
def lb5 : Array Nat := #[31480,31588,31604,31664,31668,32380,32444,32484,32488,32492,32496,32500,32504,32628,32692,46700,46708,46716,46764,46828,46892,46904,46908,46948,46952,46960,46964,46968,47016,47020,48764,48956]
def lb6 : Array Nat := #[48996,49000,49008,49012,49016,49068,56504,56508,56568,56632,56636,56696,56744,56748,56752,56756,57020,57148,57252,57256,57260,57264,57268,57272,61664,61668,61672,61676,61680,61688,61792,61796]
def lb7 : Array Nat := #[61800,61808,61812,61816,61856,61860,61864,61868,61872,61876,61916,62180,62184,62188,62200,62308,62320,62324,62328,62372,62376,62380,62384,62388,62428,62696,62700,62704,62712,62824,62832,62836]
def lb8 : Array Nat := #[62840,62888,62892,62940,63212,63404,63728,63736,63856,63860,63864,63920,63924,63964,64372,64436,64760,64888,4259906,4259914,4325446,4325450,4390978,4390982,4395102,4395106,4399194,4399198,4399202,4456546,4464730,4464734]
def lb9 : Array Nat := #[4464738,4468826,4468830,4468834,6496346,6561882,6565978,7540830,7544922,7602274,7610458,7614554,4500750434,4502790238,4503896162,4503908446,4504883294,4504883298,4565770338,4565774434,4566749282,4572053602,4576186462,4576186466,4576247906,4640223322,4644413530,4648542298,5704527962,5708652634,6778200162,6778269786]
def lb10 : Array Nat := #[6778269790,6782394458,6782459998,6782460002,4686015103074]
def labelsGet (i : Nat) : Option Nat :=
 if i<160 then
  if i<64 then
   if i<32 then
    lb0[(i-0)]?
   else
    lb1[(i-32)]?
  else
   if i<96 then
    lb2[(i-64)]?
   else
    if i<128 then
     lb3[(i-96)]?
    else
     lb4[(i-128)]?
 else
  if i<256 then
   if i<192 then
    lb5[(i-160)]?
   else
    if i<224 then
     lb6[(i-192)]?
    else
     lb7[(i-224)]?
  else
   if i<288 then
    lb8[(i-256)]?
   else
    if i<320 then
     lb9[(i-288)]?
    else
     lb10[(i-320)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 9)) % 512)).getD 0
def vb0 : Array View := #[
⟨w 15,⟨15,by decide⟩,w 121,[w 12,w 14,w 16],3,hints 0x2994aac5f2994aac⟩,
⟨w 111,⟨43,by decide⟩,w 112,[w 14,w 57,w 85],3,hints 0xaa54cac682a54cac⟩,
⟨w 40,⟨25,by decide⟩,w 113,[w 12,w 20,w 68],3,hints 0x129d4aac5f29d4aac⟩,
⟨w 106,⟨77,by decide⟩,w 145,[w 16,w 56,w 48],3,hints 0x1b0d7ec468b0d7ec4⟩,
⟨w 120,⟨30,by decide⟩,w 99,[w 12,w 69,w 81],3,hints 0x22b14aac5f2b14aac⟩,
⟨w 43,⟨74,by decide⟩,w 116,[w 16,w 25,w 74],3,hints 0x2b057ec468b057ec4⟩,
⟨w 38,⟨44,by decide⟩,w 144,[w 14,w 23,w 53],3,hints 0x32a94cac682a94cac⟩,
⟨w 41,⟨26,by decide⟩,w 110,[w 12,w 63,w 25],3,hints 0x3aa14aac5f2a14aac⟩,
⟨w 39,⟨28,by decide⟩,w 117,[w 12,w 23,w 59],3,hints 0x42a94aac5f2a94aac⟩,
⟨w 42,⟨41,by decide⟩,w 109,[w 14,w 20,w 83],3,hints 0x4a9d4cac6829d4cac⟩,
⟨w 153,⟨77,by decide⟩,w 151,[w 84,w 67,w 44],3,hints 0x52dd6cb868add6cb8⟩,
⟨w 94,⟨43,by decide⟩,w 150,[w 86,w 66,w 61],3,hints 0x5aa54cac63aa54cac⟩,
⟨w 139,⟨30,by decide⟩,w 90,[w 72,w 47,w 46],3,hints 0x627d2c9f5f27d2c9f⟩,
⟨w 119,⟨43,by decide⟩,w 147,[w 50,w 82,w 65],3,hints 0x6a71329f68271329f⟩,
⟨w 123,⟨30,by decide⟩,w 146,[w 78,w 60,w 70],3,hints 0x72b14aac58ab14aac⟩,
⟨w 140,⟨77,by decide⟩,w 152,[w 58,w 79,w 52],3,hints 0x7b0d7ec46530d7ec4⟩,
⟨w 136,⟨12,by decide⟩,w 137,[w 15,w 39,w 38,w 71],5,hints 0x82a94caa52aa94cac5f2a94caa52aa94cac⟩,
⟨w 135,⟨9,by decide⟩,w 118,[w 15,w 40,w 42,w 64],5,hints 0x8a9d4ca752a9d4cac5f29d4ca752a9d4cac⟩,
⟨w 134,⟨10,by decide⟩,w 143,[w 15,w 41,w 45,w 43],5,hints 0x92a14ca852aa14cac5f2a14ca852aa14cac⟩,
⟨w 132,⟨41,by decide⟩,w 89,[w 51,w 33,w 28,w 32],4,hints 0xaa81389d4ba613e9f63281389d4ba613e9f⟩,
⟨w 107,⟨73,by decide⟩,w 87,[w 26,w 73,w 35,w 29],4,hints 0xc2dd76b75a2e16ab864add76b75a2e16ab8⟩,
⟨w 105,⟨26,by decide⟩,w 88,[w 37,w 54,w 27,w 36],4,hints 0xda7d3c9f4aa7d3c9f57a7d3c9f4aa7d3c9f⟩,
⟨w 5,⟨12,by decide⟩,w 100,[w 21,w 22,w 55,w 6,w 76],6,hints 0xe27d869f4ba7d329f4aa7d2c9f4ba7d329f5f27d869f4ba7d329f4aa7d2c9f4ba7d329f⟩,
⟨w 4,⟨10,by decide⟩,w 104,[w 24,w 22,w 80,w 75,w 7],6,hints 0xeab152ac532b152ac52ab152ac532b152ac57ab152ac532b152ac52ab152ac532b152ac⟩,
⟨w 3,⟨9,by decide⟩,w 101,[w 24,w 21,w 8,w 49,w 77],6,hints 0xf2dd389e4ba65389e4aa59389e4ba653e9f57add389e4ba65389e4aa59389e4ba653e9f⟩,
⟨w 62,⟨8,by decide⟩,w 108,[w 3,w 4,w 5,w 1,w 0,w 2],8,hints 0x3d27d6e9f4e27d3c9f4ba7d329f4e27d3c9f4aa7d2c9f4e27d3c9f4ba7d329f4e27d3c9f57a7d6e9f4e27d3c9f4ba7d329f4e27d3c9f4aa7d2c9f4e27d3c9f4ba7d329f4e27d3c9f⟩,
⟨w 91,⟨0,by decide⟩,w 98,[w 95,w 93,w 133,w 62,w 92,w 149,w 122],9,hints 0x4a27d6e9f4e27d3c9f4d27d369f4e27d3c9f4ba7d329f4e27d3c9f4d27d369f4e27d3c9f4aa7d2c9f4e27d3c9f4d27d369f4e27d3c9f4ba7d329f4e27d3c9f4d27d369f4e27d3c9f57a7d6e9f4e27d3c9f4d27d369f4e27d3c9f4ba7d329f4e27d3c9f4d27d369f4e27d3c9f4aa7d2c9f4e27d3c9f4d27d369f4e27d3c9f4ba7d329f4e27d3c9f4d27d369f4e27d3c9f⟩
]
def viewsGet (i : Nat) : Option View :=
 vb0[(i-0)]?
def nb0 : Array Node := #[
⟨0,3,[w 12,w 14,w 16],hints 0x52b414ad15f2f9a2d068a957ca5532f94cbf683117ebe5fa99a0a65fa9558a668ab14ca5532fda2bf⟩,
⟨1,3,[w 14,w 57,w 85],hints 0x534114d05683420b0482a99a0a654b4152d48235da8d06a2a608a96a29958a982ab152a654b520ad4⟩,
⟨2,3,[w 12,w 20,w 68],hints 0x52bad4aef5f2f9deeb77a957ca553af94ec075b1180be6029dd6a76029558a777ab14ea553b01dec0⟩,
⟨3,3,[w 16,w 56,w 48],hints 0x5fc397f0f68b461f0e87afda2bf61b4586d68735dacd16b30e1cc36b2fd88c387b1186bf61b5a1ed6⟩,
⟨4,3,[w 12,w 69,w 81],hints 0x52c414b115f2fa231088a957ca5562f958c48831188be622b220ac6229556ac88ab158a55631222c4⟩,
⟨5,3,[w 16,w 25,w 74],hints 0x5fbf57f0168b4602fd80afda2bf60b4582d37eb5da6d169b05fac169afd88c180b1182bf60b4e02d3⟩,
⟨6,3,[w 14,w 23,w 53],hints 0x534194d0b68342170685a99a0a65534154d58335daad06aaaa0caa6aa9958aa85ab154a65535616d5⟩,
⟨7,3,[w 12,w 63,w 25],hints 0x52be54afd5f2f9faf97ea957ca5542f950c17cb1182be60aa1f2a860a9558a87eab150a554305fac1⟩,
⟨8,3,[w 12,w 23,w 59],hints 0x52c194b085f2fa1106842957ca5552f954c28331184be612aa0caa6129558aa842b154a55530a10c2⟩,
⟨9,3,[w 14,w 20,w 83],hints 0x533ad4cf368341e6eb79a99a0a653b414ed275b5da4d06929dd6a76929958a779ab14ea653b49e6d2⟩,
⟨10,3,[w 84,w 67,w 44],hints 0x5b3bd6cf768b45eeef7bad9a2b65bb456ed677b5dacd16b2dddeb76b2d970b77bae16eb65bb59eed6⟩,
⟨11,3,[w 86,w 66,w 61],hints 0x533e94d0163b1e02fa80a998ea654b1d52cc7d33d98c7662a5f4a96629958a980ab152a654b3202cc⟩,
⟨12,3,[w 72,w 47,w 46],hints 0x4b4192d0a5f2fa1506852597c964faf93ec48331188be6227e0c9f622593c9f8527d3e964fb1214c4⟩,
⟨13,3,[w 50,w 82,w 65],hints 0x4cbad32f568341eaeb7aa65a0994e34138d475b5da8d06a271d69c6a2653e9c7aa7d38994e351ead4⟩,
⟨14,3,[w 78,w 60,w 70],hints 0x52bf14afd58ac5fafc7ea9562a5562c558b87e2e170b15c2b1f8ac5c29556ac7eab158a5562e1fab8⟩,
⟨15,3,[w 58,w 79,w 52],hints 0x5fc257f0b6532a170985afd94bf61b2986ce84b3d9cca6730e12c3672fd88c385b1186bf61b3a16ce⟩,
⟨16,5,[w 15,w 39,w 38,w 71],hints 0x40a95a0a540b457cbe40b45a0d140a957ca541a997ca641afda0bf41afd7cbf41a99a0a640afd4aa540a99a2a640a994aa640afda2bf3daa97caa3db0a0cc23db097cc23daaa0caa3db094aa53daaa10aa3daa94aaa3db0a10c23db554ca63daaa16aa3daa94caa3db5616d5⟩,
⟨17,5,[w 15,w 40,w 42,w 64],hints 0x42295a0a5423457cbe42345a0d1422957ca53ea997ca63eafda0bf3eafd7cbf3ea99a0a63eafd4aa53ea99a2a63ea994aa63eafda2bf3da9d7ca73db01d6c03db017cc03da9dd6a73db014aa53da9ddea73da9d4aa73db01dec03db494ca63da9de6a73da9d4ca73db49e6d2⟩,
⟨18,5,[w 15,w 41,w 45,w 43],hints 0x40295a0a5403457cbe40345a0d1402957ca5412997ca6412fda0bf412fd7cbf41299a0a6412fd4aa541299a2a6412994aa6412fda2bf3daa17ca83db05f2c13db057cc13daa1f2a83db054aa53daa1faa83daa14aa83db05fac13db4d4ca63daa202a83daa14ca83db4e02d3⟩,
⟨19,3,[w 97,w 33,w 28,w 32],hints 0x12ec65225d3aec632753e9f4ebdd40cf67a819e974c261989d⟩,
⟨19,3,[w 124,w 33,w 28,w 32],hints 0x12ec65225d9cce663b92ef44bb3140cf67a8130984bb3d3a9d⟩,
⟨19,4,[w 51,w 33,w 28,w 32],hints 0x4bbad2ef363319e6eb5225d8c974e31938cc75b3198c666271d69c6625d3e9c79a7d38974e331e6cc5031940cf75b3d9ec667a81d6a067c059ea04ba5d41014c33d2e980a33198a04e27140cc4e84d389d⟩,
⟨20,3,[w 102,w 26,w 35,w 29],hints 0x168c95ead16ef064add70b85bbd976cd66aed9ab45aad59cb7⟩,
⟨20,3,[w 125,w 26,w 35,w 29],hints 0x168c95ead19ecf673c968f65a33976cd66aed6ab55a3356eb7⟩,
⟨20,4,[w 26,w 73,w 35,w 29],hints 0x5a3bd68f364b25e6ef5ead192b45db2576cd77b359ac966aeddebb66c2d9abb5a2d1770b5ab3568b55bb256ece77b399cc9672dddeb7672d170b779ae16eb45bb39e6ce5baed6ece0bb399cbb5cadc2cb7⟩,
⟨21,3,[w 126,w 37,w 27,w 36],hints 0x12aaf59a556eb85c3ed2afe4aae13caf582792a9e4f2e93e9f⟩,
⟨21,3,[w 141,w 37,w 27,w 36],hints 0x12aaf59a553efb57a7d389f4fbfd3cb057a79749e4f255709f⟩,
⟨21,4,[w 37,w 54,w 27,w 36],hints 0x4abe52afd57abdfaf959a555e954f4193cba57abd7506582795e9e5d2552a9e7ea793c954f2e9faba4fabd3eb87cae170af5c27df29f5c2552a9f7ea7d3e954fae1fab85c2793c9f0d27d3e9e4fae032b8⟩,
⟨22,6,[w 21,w 22,w 55,w 6,w 76],hints 0x3f2558c953f3257cbe3f3258ca23f2557c953f25d7c973f2fd8cbf3f2fd7cbf3f25d8c973fafd2a953fa5d92973fa5d2a973fafd92bf3d9ed7cbe3db0e0cc33db0d7cc33d9fa0d073db0d4aa53db392a953db394a963db0d2a963db394ca63db0d2e973db0d4c993db392e993da7d7c9f3db118cc43db117cc43da7d8c9f3db112a953da7d929f3da7d2a9f3db1192c43d9ed2e973da7e169f3da7d2e9f3d9fe170c45a7d869f45ab19cac45ab186a045a7d9c9f⟩,
⟨23,6,[w 24,w 22,w 80,w 75,w 7],hints 0x3e2958ca53e3255eaf3e3258cb33e2955ea53fa995ea63fad18cb43fad15eb43fa998ca63e2d14aa53e29992a63e2994aa63e2d192b43daa57ca93db315eaf3db317cb13daa55ea93d9ed4aa53daa5faa93daa54aa93d9f1fb003db314ca63daa568a93daa54ca93db3168b63dab15eac3dae18cb83dae15eb83dab18cac3dae14aa53dab192ac3dab14aac3dae192b83d9ed4ca63dab202ac3dab14cac3d9fe030246ae152a946ab198ac46ab152ac46ae198b8⟩,
⟨24,6,[w 24,w 21,w 8,w 49,w 77],hints 0x3e255a0953e3455eaf3e345a0b33e2555e953ea5d5e973f2d1a0b43ead15eb43f25da0973e2d12a953e25da2973e25d2a973e2d1a2b43da717c9c3db515eaf3db517cb13da715e9c3d9ed2a953da71de9c3da712a9c3d9f1def13db512e973da71689c3da712e9c3db5168b63d9ed5eaf3daddd6b73dadd5eb73d9f9d6ed3dadd4aa53db592a953db594a963dadd2a963db594ca63dadd2e973dadd4c993db592e99462dd52a94630d389c4630d529e462dd389e⟩,
⟨25,6,[w 103,w 8,w 4,w 5,w 1,w 0,w 2],hints 0x31d5eca57abd8eaf6437994cb65a715eb14e329389c70b35389c66abd6eb76d2dd9ecf5bb3d6eb767aa5389e4f2bd70b863ae194df5a2e138c44e2e16eb85c33dd6af75abd2a953e39538cd4e3350eb7892dd3e9f⟩
]
def nb1 : Array Node := #[
⟨25,6,[w 127,w 8,w 4,w 5,w 1,w 0,w 2],hints 0x25594ca4ab618ec864255949565a719acd4e255389c70b35389c66b1d6eb76d2952a964b33d6eb767aa5389e4f27d8ed94aa7d3eca4ba7d389f4fb353eac5027d5eaf77a55de953f395129c892716ecf5bb3d709f⟩,
⟨25,3,[w 8,w 7,w 6,w 13],hints 0x4f3a9d29e5bba9ceb75ba799e9e4fba9c49f4f27d3eb84fae1709f⟩,
⟨25,4,[w 8,w 7,w 6,w 9,w 2],hints 0x1d4ea728853ccd66a792c9e4f33562b75bb95ceb75ba799e9e4fae1709f4ca7d3eb84f27d3eb84fae1709f⟩,
⟨25,4,[w 8,w 7,w 6,w 11,w 0],hints 0x1d4ea728852c9e4f395d29e5bb3d9eb758add6ecf5ba799e9e5c27d3eb84fae1709f4f27d3eb84fae1709f⟩,
⟨25,4,[w 8,w 7,w 6,w 1,w 10],hints 0x1d4ea728853ccd66a799a9e4f3356ecf67add9eb75bb3d6e9e67a793ee17127d329f4f27d3eb84fae1709f⟩,
⟨25,5,[w 8,w 7,w 6,w 1,w 0,w 2],hints 0x1b4e170891b4e57288dc2e5728893ccd66a792c9e66a793ccd58add6ecf67add9eb75bb3d6e9e67a793eb85c27d709f4fae1329f4f27d3eb84fae1709f⟩,
⟨25,4,[w 8,w 7,w 5,w 13,w 0],hints 0x1d4964b2793c214f395d29e5ba5966965bb95ceb75ba79629e4b27d3eb84fb95b69f4f27d3eb84fae1709f⟩,
⟨25,4,[w 8,w 7,w 5,w 9,w 10],hints 0x4b32dca964f3359a9e4b2793ccd5bb3d9eb75ba5966965ba79629e4fb2d789f4ca7d3eb84f27d3eb84fae1709f⟩,
⟨25,5,[w 8,w 7,w 5,w 9,w 0,w 2],hints 0x6d32d96276d395ca264b2593ccd66a79969e4f0899a9e4f3355eb75bb3d9eb75bb95ceb75ba79749e4fae1709f5c27d3eb84ca7d3eb84f27d3eb84fae1709f⟩,
⟨25,4,[w 18,w 8,w 7,w 11,w 0],hints 0x1d49672a596e9667a595eb75bb3d2c9f4fae13eb85c27d3eb85c27d2c9e4f385d29e4f2dd9e9e4fa793eb8⟩,
⟨25,4,[w 30,w 8,w 7,w 5,w 0],hints 0x21a9e4f3a96ecf67add6e9e58a79709f4fae13c9f4fae13eb85c27d2c964f3a53ce567add9eb74fae13eb8⟩,
⟨25,5,[w 8,w 7,w 5,w 11,w 0],hints 0x15379d4e54b259cade568992c963f2592c9e6f2793c964f08dbce14f4313c2972b94fd0c74a79ca9e5bb296ecf4b2599eca67add2c9667c095eb772add6f025bb3dcacf5bb356ec34f27986cd5d2dd3c9e5c2592c9f6527d3e964fae194b84fbb53eb872ae170ed5c27dca9f5c2793c9f66a7d3e9e4fae19ab84fadd3eb867ae170b75c27d9e9f⟩,
⟨25,5,[w 8,w 7,w 5,w 1,w 10,w 0],hints 0x652592ce54b09db4e5728992c9e4f0913ccd66a799a9e4f3356e9659a596ecf67add9eb75bb3d6e9e58a792c9f4fae13eda6da7d329f4f27d3eb84fae1709f⟩,
⟨25,6,[w 8,w 7,w 5,w 1,w 0,w 2],hints 0x4b3692cca3f32994da56a5858963f369b4e53f395cada729f8fe2b3fa592ce565329ca964b0a194cb4f41d3ccd6d3359b0766a79b49e3f2592c9e6f2793c964f095bce166c319a9e72a793d0c4f335cacd89c4d5eb76d2dd6eca5bb3d2c9667b299eb74b2599f0267addcab75bc096ecf72b3d6ecd5bb0d3c9e61b3574b74f2793eed4fae1b4b85c3b5709f6d27d70964b27d949f4fa593eb8652e22f174ca7dca9f5c2793c9f66a7d3e9e4fae19ab84fadd3eb867ae170b75c27d9e9f⟩,
⟨25,4,[w 17,w 8,w 6,w 9,w 2],hints 0x1d4b172ac53cb166a792a9e4f3353eb85c27d2e9f4fae13c9f4fae162b75bb69ceb75ba799e9e5c27d709f⟩,
⟨25,4,[w 8,w 4,w 6,w 13,w 2],hints 0x1d4b34e2cd429c4e395d29c59add6e215bb95ceb754a713c9e4fae1709f4fb95c49f4e27d3eb84fab1329f⟩,
⟨25,4,[w 31,w 8,w 4,w 6,w 2],hints 0x138cd66a7206b75bba9529c4f2793eb85c27d389f4fae13eac4ca7d66b366a719a9c5bb9d6ee55c27d709f⟩,
⟨25,5,[w 8,w 4,w 6,w 9,w 2],hints 0x18361d4e558ac5cad8598bd62b34e31d38cd58ac59ac766a71629c66c312a9c72a71390c4e335cacd3e2c562b76c2dd6eb15b889b0da5bc096e2e72b94f90273addcab75baa552cf4e2719ea94f2dd389e4fac53eb863ae170b15c27d8e9f5c3c52e9f72a7d3ef14fae1cab85c271389f66a7d3e9c4fae19ab84fadd3eac67ab158b75027d9e9f⟩,
⟨25,4,[w 8,w 4,w 6,w 11,w 10],hints 0x59b21cab34e3359a9c4e2cd429c5bb3d9eb759add6ecf54a713c9e4fb21469f4fae1709f4e27d3eb84fab1329f⟩,
⟨25,5,[w 8,w 4,w 6,w 11,w 0,w 2],hints 0x64385903258ac5c2e5728bd38cd66a712a9c4e395d29c642dd6e235bb3d9eb767add6ecf54a713c9e4fae1709f5c27d3eb84fae1709f4e27d3eb84fab1329f⟩,
⟨25,5,[w 8,w 4,w 6,w 1,w 10,w 2],hints 0x63acd66e5598c9c2e5728bd38b350a7138cd66a719a9c4e33566b75b8916ecf67add9eb75bb3d529c4f2793eb85c27d3ee17127d2e9f4e27d3eb84fab1409f⟩,
⟨25,6,[w 8,w 4,w 6,w 1,w 0,w 2],hints 0x3e31d8ee158ac5c2c7598d162b33fac562e563b1dcab1588cd8ec83e385c2e53e395cae1729f0fe314e31d38cd58ac59ac766a71629c894492a9c70a719b0c66a71ca9c4e43138cd72b34f8b158addb0b75bac56e256c3696f005bb3dc2cf67c019eb770add9f0267addcab75bc096ecf72b3d6ea954b3d389c67aa53cb74e2793eb14fae18eb85c2c5709f63a7d70f15c27dc29f4fbc53eb870ae229144ba7dca9f5c271389f66a7d3e9c4fae19ab84fadd3eac67ab158b75027d9e9f⟩,
⟨25,5,[w 17,w 8,w 5,w 9,w 0,w 2],hints 0x63abd96af6d2bdcaaf4aa553caf58a79969e4f0b99a9e4f3353eb85c27d709f4fae12e9f4fae13c9f4fae15eb75bb696ecf67addceb75ba79749e5c27d709f⟩,
⟨25,5,[w 8,w 4,w 5,w 13,w 0,w 2],hints 0x4aabd66956c2bdbc954e2bd629c4aa71382f4e395d29c57add6e2652a552c965bb95ceb754a713c9e4fae1709f4aa7d3eb84fb95189f4e27d3eb84fab1329f⟩,
⟨25,5,[w 31,w 8,w 4,w 5,w 0,w 2],hints 0x12acb65a5538cd66a712a9c4e0c1f2b75bb694a954b259529c4f2793eb85c27d2a9f4fae1389f4fae13eac4ca7d5eaf65a55969566a719a9c5bb9d6ee55c27d709f⟩,
⟨25,5,[w 8,w 4,w 5,w 9,w 10,w 2],hints 0x18eaf4aabd66954ab2dca954e2bd629c4e3359a9c4aa7138cd57add6e275bb3d9eb752a552c9654a713c9e4fae1709f4fb2d789f4ba7d3eb84e27d3eb84fab1409f⟩,
⟨25,6,[w 8,w 4,w 5,w 9,w 0,w 2],hints 0xf8c763b2d5eaf65b1d963957abc70d86c3955eaf72b61903757abd20904ab9596954e2f938cd57abd9abe58a715e9c3e32d969c3e27138cb4e1f0fe3166c319a9c72a71390c4e335cacd3e2bd5eb76c2dd6eaf5b8a1b0da5bb2d6ecf3e33d9ecb67adcf8b75bc096e3672b94f90273addcab75baa552c34e27186a94f2dd389e4fabd3eb863ae170af5c27d8e9f5c1f5709f65a7d3e7c4fae196b85c2312e9f72a7d3e8c4fae1cab85c271389f66a7d3e9c4fae19ab84fadd3eac67ab158b75027d9e9f⟩,
⟨25,5,[w 18,w 8,w 4,w 11,w 0,w 2],hints 0x4ab29949557abdc29572a5590b75b8a54a954b2599eb75bb3d3eb85c27d2a9f4fae13eb85c27d3eac4ca7d38cd66a712a9c4e385d29c4e2a53c9e4fa713eb8⟩,
⟨25,5,[w 30,w 8,w 4,w 5,w 0,w 2],hints 0x190af642bd38af58a72109c4e3855eb75b8a96ecf67add529c4f2793eb85c27d709f4fae1389f4fae13eac4ca7d90af642bd2a954e3a538e567add9eb74fae13eb8⟩,
⟨25,5,[w 8,w 4,w 5,w 11,w 10,w 0],hints 0x1949557a55669557b21caaf4aa7138324e3359a9c4e2bd629c52a552c965bb3d9eb757add6ecf54a713c9e4aa7d3eb84fb21469f4fae1709f4e27d3eb84fab1329f⟩,
⟨25,6,[w 8,w 4,w 5,w 11,w 0,w 2],hints 0x12ac84ab28fcca6532194951ea55209057b9590af1e379bce54aa55cade658dd2a954e32138cd3f3359ac866a70fc9c3f2552a9c6f27138954e0cdbce14e431383b72b94fd0c74a71ca9c3f32190b73f2dd6ec85b9f8fe2b5ba954acf4aa559ea54b2dd2a9667c099eb772add6f025bb3dcacf5baa552c34e27186a94f2dd389e4f9f53eb8642e1707d5c27d909f5c2552a9f6527d3e954fae194b84fa313eb872ae1708c5c27dca9f5c271389f66a7d3e9c4fae19ab84fadd3eac67ab158b74ca7d9e9f⟩,
⟨25,5,[w 129,w 4,w 5,w 1,w 0,w 2],hints 0x12aaf59a555ec757b212aca4ab2d38af58a712a9c4e3859a9c4e3355eb75bb694a954b2599eb75bb3d529c4f2793eb85c27d2a9f4fae12e9f4e27d3eb84fab1409f⟩
]
def nb2 : Array Node := #[
⟨25,6,[w 8,w 4,w 5,w 1,w 10,w 0,w 2],hints 0x9557acd8eaf652555ee5578f52ae54a8e520e5728dd38af58a712a9c4e0d138cd66a719a9c4e3355eb75b8b14a954b2596ecf67add9eb75bb3d529c4f2793eb85c27d2a9f4fae13e3f3ea7d2e9f4e27d3eb84fab1409f⟩,
⟨25,7,[w 8,w 4,w 5,w 1,w 0,w 2],hints 0x3e2558e953f3295eaf3e3298eb3202555e95481fd5eaf3f3958ec7483955eaf3f8f98ec8481fd2a953e39594ca483952a953f8e994cb892717c9c3f3355eaf893357cb13f2715e9c891fd2a953e271bc9c892712a9c3f8d5bce18933618cd48271ca9c89272189c3fb35cacd899fd5eaf3f2ddb0b789add5eb73f8b5b0da89add4aa53e33d2a9589b3d4a963e2dd2a9689b3e04cf482ddcab789ade04b73fb3dcacf462dd52a98930d389c8930d529e482dd389e3ea7d5e9f3f2e18eb83eae15eb81027d8e9f3eae12a953e27d949f3e27d2a9f0fae194b84623118978927dca9f3eae1389c8927d9a9f8927d389f3fae19ab83ea7d6e9f892b19eac89ab16ea03fa7d9e9f⟩,
⟨25,6,[w 3,w 96,w 7,w 5,w 1,w 0,w 2],hints 0x25992ad4b265c8ae4ca59329964a7998cc4f2593c9e70a653c9e663199cc94b3392cce4cb99989e67278feda7ea59fa965a2650a9e8b2796eb74fae1709f4b27d3eb84ca7d3ee54f27d3eb84fae1709f4fae1709f⟩,
⟨25,6,[w 3,w 115,w 7,w 5,w 1,w 0,w 2],hints 0x259bcad4b26568b44ca5932995a27998cc4f2593c9e70a653c9e5b2bd6eb74b38168995ba656e9e5d278f8da64a5a029980a65989e662799cb74fae1709f4b27d3eb84ca7d3ee54f27d3eb84fae1709f4fa2a3a9f⟩,
⟨25,4,[w 3,w 7,w 6,w 13,w 1],hints 0x1d4994ca793cb64f385ba9e5b2656e995bb85c6b75ba799c9e4ca7d3e214fb85c49f4f27d3eb84fae1709f⟩,
⟨25,4,[w 3,w 7,w 6,w 9,w 11],hints 0x4cad9c2994f2d9969e4ca793ccc5b2dd6ece5ba6590995ba799c9e4fae1709f4ca7d3eb84f27d3eb84fae1709f⟩,
⟨25,5,[w 3,w 7,w 6,w 9,w 1,w 2],hints 0x6d2d96c456d385c2444ca653ccc66279989e4f2d92c9e4f33162b75b2dd6ece5bb85c6b75ba799c9e4fae1709f5b27d3e225c27d3eb84f27d3eb84fae1709f⟩,
⟨25,5,[w 3,w 7,w 6,w 11,w 1,w 0],hints 0x70a65324570b69c2445b2652c9e4ca793ccc4f369ba9e5bb399cb7672656e9958add6ece5ba799c9e5c27d3eb84ca7d3e234fae1709f4f27d3eb84fae1709f⟩,
⟨25,4,[w 19,w 7,w 6,w 1,w 10],hints 0x132ea72a653ccd66a79329e4f2d96ecf67add6c995ba656e9e67a79c49f4ca7d3ee54f27d3eb84fae1709f⟩,
⟨25,4,[w 34,w 3,w 7,w 6,w 1],hints 0x1989e4f3319cb75bb396e9e67279f09f4fba93c9f4fae13eb85c27d32994f3313ccc5bb396ece4fb893ee1⟩,
⟨25,5,[w 3,w 7,w 6,w 1,w 10],hints 0x4cb8532e424ba9c8e162a6488994f41d3ccc70b31990766279c29e66265329e5b2793c994f3316cb65bc016ece70b399d00672ddc2b7672d96cb74ca656eb65bb3932995bb316ece4f2799ccc672dd3c9e4fbc53e4870b8688f17127dc29fa2265329f7227d3e994f891c8e55c2793c9f6627d3e9e4fae198b84fadd3eb8672e170b75c27d9c9f⟩,
⟨25,6,[w 3,w 7,w 6,w 1,w 0,w 2],hints 0x3e369b4e13e385c2da709f8f84a4cb6932b63f2d96cda5b2648e995b3856c993e26532e14cad88cb64f41d3ccc6d331990766279b49e9a4592c9e70a7998994ca796c9e4f2653ccc5b2da5d1558addb4b75bc016ece70b399d00672ddc2b7672d96cb74ca656eb65bb3932995bb316ece4f2799ccc672dd3c9e4fbb53eb86d2e170ed5c27db49f5c3c5709f70a7d3ef14fae1c2b896265329f7227d3e994f895c8e55c2793c9f6627d3e9e4fae198b84fadd3eb8672e170b75c27d9c9f⟩,
⟨25,5,[w 128,w 3,w 5,w 1,w 0,w 2],hints 0x12cc956a5932b45a2652c994cad13ccc662792c9e4f385329e4f2d93eb85c27d2c9f4fae1329f4fb953c9f4fae15eb75ba599c965a2656e995ba79749e5c27d709f⟩,
⟨25,5,[w 3,w 7,w 5,w 13,w 1,w 0],hints 0x4b26532b46f259c8994b2793c444ca793cb64f369ba9e5ba5966965a2656e995bb691ab75ba79629e4b27d3eb84ca7d3e264fb69b69f4f27d3eb84fae1709f⟩,
⟨25,5,[w 3,w 7,w 5,w 9,w 11,w 0],hints 0x168c95ead12c994cad1b49964a793c454f2d16c9e4ca793ccc5bb399cb75a2dd6ece5ba6590995ba79749e5c27d3eb84fae1709f4ca7d3eb84f27d3eb84fae1709f⟩,
⟨25,5,[w 3,w 7,w 5,w 9,w 1,w 10],hints 0x168c95ead12cc96d25932994f331989e5fa793cb64b2793ccc5bb399cb75a2dd6ece5ba5966965ba79629e4fb25949f5a27d3e274b27d3eb84f27d3eb84fae1709f⟩,
⟨25,6,[w 3,w 7,w 5,w 9,w 1,w 0,w 2],hints 0xda64b249eda5a2d09cb464af5b48f6d1352c964ca653ccc66279929e4f1197e9e4f2d9989e4f3315eb75bb399cb75a2dd6ece5b93100b75ba79749e4fae1709f5c27d3eb85a27d3e285c27d3eb84f27d3eb84fae1709f⟩,
⟨25,5,[w 18,w 3,w 7,w 11,w 1,w 0],hints 0x4b26532c970a59c2965a2656e96672599c995ba655eb75bb392c9f4fae1329f4f8a53eb85c27d3eb85c27d2c9e4f385329e4f331ba9e4f2dd9c9e4fa793eb8⟩,
⟨25,5,[w 30,w 3,w 7,w 5,w 1,w 0],hints 0x168994cad2109e4f385329e4f2d96ece672dd68995ba656e9e58a79709f4fae1329f4f8a93c9f4fae13eb85c27d2c964cad132b44f3753cda672dd9cb74fae13eb8⟩,
⟨25,6,[w 3,w 7,w 5,w 11,w 1,w 0],hints 0xfe964b26592994ca59324e64b24a4de6f3692c966d3795a4d4b25a648f5a36932993f2592c9e6f2793c964f11dbce166265329e3f2793c994f330fccc4f41d3c516d368fd076ea79b49e5bb256ece4b2599cc9672dd2c96672019cb74ca656e7f5bb393299672355eb76d2dd6e8d5bb39b4ce5bb316ec34f27986cc5d2dd3c9e5c2592c9f64a7d3e964fae192b89aa65329f9aa7d3e994f9fe6a2b4fbb53eb86d2e170ed5c27db49f5c2793c9f6627d3e9e4fae198b84fadd3eb8672e170b75c27d9c9f⟩,
⟨25,5,[w 19,w 7,w 5,w 1,w 10,w 0],hints 0x64a592c994cad132e572a652c9e4f1213ccd66a79329e4f2d96e9659a596ecf67add68995ba656e9e58a792c9f4fae1b69f4ca7d3ee54f27d3eb84fae1709f⟩,
⟨25,5,[w 34,w 3,w 7,w 5,w 1,w 0],hints 0x12cc94b3252c9e4f125989e4f3316e9659a599cb75bb396e9e58a792c9f4fae1e69f4fb953c9f4fae13eb85c27d2cc94b32532994f3313ccc5bb396ece4fb6d3eda⟩,
⟨25,6,[w 3,w 7,w 5,w 1,w 10,w 0],hints 0x2668f64b692c965a2592c993e26532964cad09eb44cb6932e42ab91c8da572649a993e2592c9e3e2793c964f1f0fc4a4f41d3ccc6d331990766279b49e66265329e5a2793c994f33168b65ba016ece4b2599c7c59add2c965ba356ece6d3399c8d672ddb4b7672d168b74ca656eb45bb3932995bb316ec34f27986cc58add3c9e5c2592c9f9c27d3e964fae270b84fbb53e546d36a70ed6da7db49f9c265329f7227d3e994f8b1c8e55c2793c9f6627d3e9e4fae198b84fadd3eb8672e170b75c27d9c9f⟩,
⟨25,7,[w 3,w 7,w 5,w 1,w 0,w 2],hints 0x3e259b49647b24fcc947b25b4ad3f258ac963f265b49947ad0fcb447ad1b4b43f264a6993fad12c963e26592993e2652c99282d192b48b27a0e9e47b31b4cc8b3320ecc3f279b49e8b1f92c963e279bc9e8b2792c9e3f12dbce18b33132993f279689e8b279329e3f33168b646ca51aaf8eaddb4b7402dd92b73e3392c963e33992ce21add2c964033968b43fadd32993fadd68b72133932993f2dd98b78b30d3c9e8b30d98ba3f2dd3c9e8ea7dda9f8eae1b4b88eae1dab88ea7db49f8eae12c968ea7d929f8ea7d2c9f8eae192b88ec7532998ea7dc89f8ea7d329f8e8b5c8e58eae13c9e8ea7d989f8ea7d3c9f8eae198b88ea7d6e9f8eae19cb88eae16eb88ea7d9c9f⟩,
⟨25,6,[w 3,w 4,w 142,w 6,w 1,w 0,w 2],hints 0x31962b359ac56cb6632d9c8c55b31962cc58b2598cc5b3a20cb1832c4fee14ba5d389c58add6eda5bb399cb75b2dd6ece5bb399cb75ba2230b74fae1709f5c27d3eb85b27d3ee55c27d3eb85c27d3eb84fab1409f⟩,
⟨25,6,[w 3,w 4,w 130,w 6,w 1,w 0,w 2],hints 0x36162b359a5d6cb64bad92e975b27162dc4aa712e9c4e2d98cb13f386169785a5d989c58add6eda5bb399cb75325d329954a713c9e5bb399cb74fae1709f5c27d3eb84ba7d3ee54e27d3eb84fa1a329f4fab1409f⟩,
⟨25,5,[w 17,w 3,w 6,w 9,w 1,w 2],hints 0x592d96cc66d2c5c2b14ba5d3cb166279989e4f2d92a9e4f3313eb85c27d6c9f4f8b9709f4fae13c9f4fae162b75bb696cb75bb39c6b75ba799c9e5c27d709f⟩,
⟨25,5,[w 3,w 4,w 6,w 13,w 1,w 2],hints 0x4bad96c976c2cdc8974e2cd429c4ba7138b64e385169c59add6e445325d32995bb85c6b754a713c9e4fae1709f4ba7d3e2f4fb85c49f4e27d3eb84fab1409f⟩,
⟨25,5,[w 31,w 3,w 4,w 6,w 1,w 2],hints 0x12eb65b25d38cc662712e9c4e2d9f2b75bb694c974ca65529c4f2793eb85c27d2e9f4f8c1389f4fae13eac5027d66b35b25d6c9766271989c5bb8d6ee15c27d709f⟩,
⟨25,5,[w 3,w 4,w 6,w 9,w 11,w 2],hints 0x164b64bb1948974bad9c2974e331989c4e2d9969c4ba7138cc632dd6e455b2dd6ece5325d329954a713c9e4fae1709f4fae1709f4ba7d3eb84e27d3eb84fab1409f⟩,
⟨25,6,[w 3,w 4,w 6,w 9,w 1,w 2],hints 0xfeb1592d98cb65b2c56c5d63318b8d86c38562b170b61665b58ace5a8e4bb856c974e31938cc58ac598c666271629c66205989c5b271387f4e3316cb66622d2a9c70a71388b4e331c2cc982c562b76c2dd6eb15b919b0da672d96cb7982dd6eb65bb3a60ce5bc016e5a70b86610071addc2b75baa552ce4e2719ca94f2dd389e4fac53eb8632e170b15c27d8c9f98ad96c9f98a7d3eb64f9fe62315c3c5709f70a7d3ef14fae1c2b85c271389f6627d3e9c4fae198b84fadd3eac672b158b75027d9c9f⟩,
⟨25,5,[w 114,w 3,w 4,w 1,w 0,w 2],hints 0x18cb159acd2eb65b25d6c974bad962b75bb696ece672dd4c974ca653eb85c27d709f4fae12e9f4fb953eac5027d38b1662712a9c4ba7138b64e2a53c9e4fa713eb8⟩
]
def nb3 : Array Node := #[
⟨25,5,[w 3,w 4,w 6,w 11,w 1,w 10],hints 0x12ec65225d66c670acd6c974e331989c4ba7138cc4e2cd429c5bb399cb75325d329959add6ece54a713c9e4fb198e9f4ba7d3e324fae1709f4e27d3eb84fab1409f⟩,
⟨25,6,[w 3,w 4,w 6,w 11,w 1,w 0,w 2],hints 0xc670b18c09763291c2974b97562b170a39c25b5b25d38cc662712a9c4ba7138cc4e17d029c632dd6e475bb399cb75325d3299672dd6ece54a713c9e4fae1709f5c27d3eb84ba7d3e334fae1709f4e27d3eb84fab1409f⟩,
⟨25,5,[w 19,w 4,w 6,w 1,w 10,w 2],hints 0x632cd2eb65b25d2ee572a5d38b350a7138cd66a712e9c4e2d966b75b9216ecf67add4c974ca65529c4f2793eb85c27dc49f4ba7d3ee54e27d3eb84fab1409f⟩,
⟨25,5,[w 34,w 3,w 4,w 6,w 1,w 2],hints 0x166c659b1938b350a71989c4e33166b75b9259cb75bb39529c4f2793eb85c27de69f4fb95389f4fae13eac5027d66c659b192e974e33138cc5bb396ece4fb893ee1⟩,
⟨25,6,[w 3,w 4,w 6,w 1,w 10,w 2],hints 0x25e8e6338566b34bacd2eb63f2d96cb35b25cc0974bb852ee431b91c8e162a5cb6974e20538cc59acd987e50a71669c4e22d38cc70b31988b66271c29c6625d2e9c5b27138974e3316cb69b2cd66b79b2dd6eb35b9fa6c4a5bc016ece70b399d00672ddc2b7672994cb74ba5d6ea64cb392e995baa552ce4e2719ca94f2dd389e4facd3eb89bae170b35c27e6e9f4fbc53e6270b866ef17127dc29f9ba5d2e9f7227d3e974f8d1c8e55c271389f6627d3e9c4fae198b84fadd3eac672b158b75027d9c9f⟩,
⟨25,7,[w 3,w 4,w 6,w 1,w 0,w 2],hints 0x471f18cc63e38562b1473858cb33e19162b33fa5d62973f2d98cb63f2d962b630a5d8c973e2d9c2b64725cf8974725dc2973e2d8bcb640a718c9c3f33162b13f3318ccc2ca71629c45c9d16958c271c29c40b312e973fa716c9c3fa712e9c2c3316cb68c46162b18c2ddb0b78c2dd62b78c12db0da8c2de00b78c339c2ce8c33a00ce8c2ddc2b78c3394ca68c2dd2e978c2dd4c998c3392e998c2dd52a98c339389c8c339529e8c2dd389e8ca7d629f8cae18cb88cae162b88ca7d8c9f8cae1e2b88ca7dc29f8ca7de29f8cae1c2b88cc652e978ca7dc89f8ca7d2e9f8c8d5c8e58cae1389c8ca7d989f8ca7d389f8cae198b88c27d6e9f8c2b19cac8c2b16ea08c27d9c9f⟩,
⟨25,5,[w 3,w 5,w 1,w 138,w 0,w 2],hints 0x12caf59a59b4b75ba599c964cad168994b26532b44cb396e994f2bd629e4b2793ce14f2dd869e4ca793cb64fae1709f4b27d3eb84fb3d6e9f4ca7d3ee54f27d3eb8⟩,
⟨25,6,[w 17,w 3,w 5,w 1,w 0,w 2],hints 0x4ab192ac957abd92c656a555e954babd2eb4632d168af5a25d8c975a2552a9764a5d2e954bad192b44f2f93ccc57abd98be58a795e9ea0a552a9e6f2793c954f1f1bce16625d2e9e5a2793c974f33168b64fabd3eb8632e170af5c27d8c9f5c2552a9f64a7d3e954fae192b89f25d2e9f7227d3e974f9fdc8e55c2793c9f6627d3e9e4fae198b8332bd5eb76d2dd6eaf5b931b4da5bb256ece4aa559cc94b2dd2a96672d168b74ba5d6eb44cb392e995bb316ec34f27986cc5d2dd3c9e672e170b74fa7d6eb85c3393e9f⟩,
⟨25,6,[w 17,w 3,w 5,w 9,w 1,w 0,w 2],hints 0xc657b255eaf5a2d18cb464af5b4af6d2bd2a954ba5d3caf58a79929e4f1697e9e4f2d9989e4f3313eb85c27d709f4fae1689f4f8d9709f4fae13c9f4fae15eb75bb696ece672dd68b75bb3a7ab75ba79749e5c27d709f⟩,
⟨25,6,[w 3,w 4,w 5,w 13,w 1,w 0,w 2],hints 0x12aaf59a552eb45a25d2a974bad1b0af6f255c8974e2bd629c4aa71385b4ba7138b64e215229c57add6e4d52a552c965325d32995ba1d24b754a713c9e4fae1709f4aa7d3eb84ba7d3e374fa19269f4e27d3eb84fab1409f⟩,
⟨25,6,[w 31,w 3,w 4,w 5,w 1,w 0,w 2],hints 0x12ac964a552eb45a25d2a974bad138cc662712a9c4e1712e9c4e2d9f2b75bb694a954b2594c974ca65529c4f2793eb85c27d2a9f4fae12e9f4f8e1389f4fae13eac5027d5eaf64a5592955a25d689766271989c5ba496e4c5c27d709f⟩,
⟨25,5,[w 3,w 4,w 5,w 9,w 11,w 10],hints 0x5a3257ab44bb2548974bad166974e331989c4e2d16c9c4ba7138cc5bb399cb75a2dd6ece5325d329954a713c9e4fb25949f4fae1709f4ba7d3eb84e27d3eb84fab1409f⟩,
⟨25,6,[w 3,w 4,w 5,w 9,w 11,w 0,w 2],hints 0x63325926b57ad168c95ead12ec65225d2a974bad272974e331989c64a71385d4e2d16c9c4ba7138cc632dd6e4e5bb399cb75a2dd6ece5325d329954a713c9e4fae1709f5c27d3eb84fae1709f4ba7d3eb84e27d3eb84fab1409f⟩,
⟨25,6,[w 3,w 4,w 5,w 9,w 1,w 10,w 2],hints 0x632bd64b45a1ad68c95ead12aaf59a552ac99d2552e974e2bd629c4e331989c5fa7138b64aa7138cc57add6e4f5bb399cb75a2dd6ece52a552c9654a713c9e4fae1709f4fb25949f5a27d3e394aa7d3eb84e27d3eb84fab1409f⟩,
⟨25,7,[w 3,w 4,w 5,w 9,w 1,w 0,w 2],hints 0x7c6331992af57b258cc936abd5e7f57abd68c65a2d15eb4363198cb4482d11cc964a3920bd35361b08f57abd1ed86c1a55eaf942412a9164a56488e4ba4568974e2f938cc57abd98be58a715e9c8d325929c8d27138c94e1f2345e662fd7e9c5a27138bf4e33168b666245989c8d27138914e33234cc8dabd5eb76c2dd6eaf5b941b0da5bb256ece8db399cc9672de36b7672d168b78dadd6eb45bb3a36ce5ba496e688d99e3692492de36b75baa552c34e27186a94f2dd389e4fabd3eb8632e170af5c27d8c9f5c345709f64a7d3ed14fae192b88e2d1689f8e27d3eb44f9fe383a5c24d709f8e27d3e934fae238b85c271389f6627d3e9c4fae198b84fadd3eac672b158b75027d9c9f⟩,
⟨25,5,[w 3,w 4,w 1,w 131,w 0,w 2],hints 0x12ab150a5538b166271c29c4bad96c974aa5d2eb64e331389758add6eda52a552c964f279529c5325d32994fae1709f4aa7d3eb84fb35389f4ba7d3ee54fab1409f⟩,
⟨25,6,[w 18,w 3,w 4,w 1,w 0,w 2],hints 0x4ab192ac957abd92c659a555e954babd2eb4632d168af5a25d8c975a2552a9764a5d2e954bad192b4a12bd5eb76c2dd6eaf5b9f9b0da5ba954ace4aa559ca54b2dd2a96672994cb74ba5d6ea64cb392e994fabd3eb8632e170af5c27d8c9f5c2552a9f64a7d3e954fae192b8a1a5d2e9f7227d3e974f9fdc8e54fadd3eac672b158b75027d9c9f4e31938cc57abd98c658a715e9c37a552a9c70a7138954e17dc2e16625d2e9c5a27138974e33168b64e33938a95baa552ce4f2716e9e6627d3e9c5c271389f4fb3170b8⟩,
⟨25,6,[w 18,w 3,w 4,w 11,w 1,w 0,w 2],hints 0x9564b252a97632912a974bb255eaf70a55c2955a25d8cb75b9454a954b2594c974ca659cb75bb393eb85c27d2a9f4fae12e9f4f8ed3eb85c27d3eac5027d38cc662712a9c4e3852e9c4e331229c4e2a53c9e4fa713eb8⟩,
⟨25,6,[w 30,w 3,w 4,w 5,w 1,w 0,w 2],hints 0x18caf632bd2eb45a25d68974bad138af58a72109c4e3852e9c4e2d95eb75b9496ece672dd4c974ca65529c4f2793eb85c27d709f4fae12e9f4f8f1389f4fae13eac5027d8caf632bd2a954bad12eb44e245385f672dd9cb74fae13eb8⟩,
⟨25,6,[w 3,w 4,w 5,w 11,w 1,w 10,w 0],hints 0x64a552a974b9ad2ec65225d5e9559a555ec69dabd68974aa7138604e331989c4ba7138cc4e2bd629c52a552c965bb399cb75325d329957add6ece54a713c9e4aa7d3eb84fb198e9f4ba7d3e3d4fae1709f4e27d3eb84fab1409f⟩,
⟨25,7,[w 3,w 4,w 5,w 11,w 1,w 0,w 2],hints 0x9563255927e64b258cc94a9cd2a974825d1ec66323d20a43fa552a9764a5d2e954b9b192c9952415e91632bce4de6f2392a9547379bc694aa564a8f5a2452e974e31938cc8f33198c6662723c9c8f2552a9c6f27138954e185bce16625d2e9c8f27138974e3323ccc4e24538718f1c23c9148a723c9c8fb198cb78fadd6ec65b9fa3e535ba954ace4aa559ca54b2dd2a96672994cb74ba5d6ea64cb392e99672499cb78fadd6e925bb3a3ece5baa552c34e27186a94f2dd389e4fb413eb8632e170d05c27d8c9f5c2552a9f64a7d3e954fae192b89025d2e9f9027d3e974f9fe403e4fa4d3eb8902e170935c27e409f5c271389f6627d3e9c4fae198b84fadd3eac672b158b75027d9c9f⟩,
⟨25,5,[w 4,w 5,w 148,w 1,w 0,w 2],hints 0x12aaf59a552eb45a25d2a974bad13eb85c27d709f4fa55ca9f4e2bd629c4aa7138e14ba7138b64fae13e9c57add6eda52a552c965325d32995027d589f54a713c9e⟩,
⟨25,6,[w 19,w 4,w 5,w 1,w 0,w 2],hints 0x4ab192ac957abd92c659a555e954babd2eb4632d168af5a25d8c975a2552a9764a5d2e954bad192b44e2f938cd57abd9abe58a715e9c9fa552a9c6f27138954e1f1bce166a5d2e9c5a27138974e33568b6a02bd5eb76c2dd6eaf5b9f9b0da5ba954acf4aa559ea54b2dd2a9667a994cb74ba5d6ea64cb3d2e995baa552c34e27186a94f2dd389e4fabd3eb8632e170af5c27d8c9f5c2552a9f64a7d3e954fae192b83aa5d2e9f72a7d3e974f8fdcae55c271389f66a7d3e9c4fae19ab84fadd3eac67ab158b75027d9e9f⟩,
⟨25,6,[w 19,w 4,w 5,w 1,w 10,w 0,w 2],hints 0x9557acd8caf64a552eb45a25d2a974bad12ee572a5d38af58a712a9c4e18938cd66a712e9c4e2d95eb75b9514a954b2596ecf67add4c974ca65529c4f2793eb85c27d2a9f4fae2789f4ba7d3ee54e27d3eb84fab1409f⟩,
⟨25,6,[w 34,w 3,w 4,w 5,w 1,w 0,w 2],hints 0x12aaf59a555ec657b192ac94ab2538af58a712a9c4e18d989c4e3315eb75b9554a954b2599cb75bb39529c4f2793eb85c27d2a9f4fae1e69f4fb95389f4fae13eac5027d5ec657b192ac94ab252e974e33138cc5bb396ece4fa4d3e3f⟩,
⟨25,7,[w 3,w 4,w 5,w 1,w 10,w 0,w 2],hints 0x95472551eaf57a3d1cb395a398c9157abe4c8f64a452a954babd2eb43f2d168af5a25ce6975a2552a973e25d2e954bad0dab44ba412ee43c391c8907225cd2974e2f938cc57abd98be58a715e9c90a552a9c90a7138954e1f242644e24538cc90b31989166272429c6625d2e9c5a27138974e33168b6912bd5eb7912dd6eaf5b9fa44565ba954ace4aa559ca54b2dd2a965ba496ece913399c92672de44b7672994cb74ba5d6ea64cb392e995baa552c34e27186a94f2dd389e4fabd3eb891ae170af5c27e469f5c2552a9f91a7d3e954fae246b84fa4d3e77919da469349a7e469f91a5d2e9f7227d3e974f901c8e55c271389f6627d3e9c4fae198b84fadd3eac672b158b75027d9c9f⟩,
⟨25,8,[w 3,w 4,w 5,w 1,w 0,w 2],hints 0x3e2558c953f3255eaf3e3258cb33ca555e953fa5d5e973f2d18cb43f2d15eb43a25d8c973fad12a953e25d92973e25d2a97372d192b448a717c9c48b315eaf48b317cb148a715e9c48a452a9548a71bc9c48a712a9c48995bce145b312e973fa71689c45a712e9c3fb3168b6492495eaf492ddb0b7492dd5eb74915db0da46add4aa53e3392a9546b394a963e2dd2a9646b394ca63fadd2e9746add4c993fb392e99462dd52a945b0d389c45b0d529e3dadd389e49a7d5e9f49ae18cb849ae15eb849a7d8c9f49ae12a9549a7d929f49a7d2a9f49ae192b849a4d2e9749a7dc89f49a7d2e9f49905c8e5462e1389c45a7d989f45a7d389f3dae198b845a7d6e9f45ab19cac462b16ea03da7d9c9f⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<64 then
  if i<32 then
   nb0[(i-0)]?
  else
   nb1[(i-32)]?
 else
  if i<96 then
   nb2[(i-64)]?
  else
   nb3[(i-96)]?
def fastViews : Fast.Table View := ⟨27,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨123,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 27 = true := by decide +kernel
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
theorem cn112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 11 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mn2 cn48
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mn3 cn64
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mn4 cn80
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mn5 cn96
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 123 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 11 mn6 cn112
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 123 = true := mn7
def rootViewIdx : Nat := 26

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
theorem target_norm : norm128 (proj128 target) = 0xffc0c0c088000000a000000000000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xffc0c0c088000000a000000000000000#128 : W128) &&
      SignedProjection.vk v == 9 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_9 : ¬ CoreSigned.build SignedProjection.signedOps (0xffc0c0c088000000a000000000000000#128 : W128) 9 vars128.toFinset := by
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
theorem low10_target : Low 10 target := by
  intro k p
  by_contra hlt
  have hk : k ≤ 9 := by omega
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
  exact no_target_9 (SignedProjection.pad_build hk hb)

theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 10 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hle : (gs.filter fun g => !isNot g).length ≤ gs.length := List.length_filter_le _ gs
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
  have hlow := low10_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_101962__k10_aux

theorem PEqualNP.Outside.V_meta_101962__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339953969398533299701855015892022198272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339953969398533299701855015892022198272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101962__k10_aux.upper, PEqualNP.Outside.V_meta_101962__k10_aux.lower⟩
