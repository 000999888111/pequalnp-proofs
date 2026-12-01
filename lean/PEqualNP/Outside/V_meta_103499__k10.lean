import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103499__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340282366920938392351176201086651396096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 13]⟩], 16⟩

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
def wb0 : Array (BitVec 128) := #[0xffffffff00000000ffffffff00000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffff0000ffff0000ffff0000ffff0000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffffffffffffffff0000000000000000,0xcccccccccccccccccccccccccccccccc,0x10101010101010101010101010101010,0x11111111111111110000000000000000,0x11001100110011001100110011001100,0x11110000111100001111000011110000,0x11111111000000001111111100000000,0xf0f0f0f00000000,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf0f00000f0f0000,0x30300303000000003030030300000000,0x20200202202002022020020220200202,0xa000a000a000a000a000a000a000a00,0xa0a00000a0a00000a0a00000a0a0000,0x8080808080808080808080808080808,0xa0a0a0a000000000a0a0a0a00000000,0x30300000303000003030000030300000,0x30000300300003003000030030000300,0xa0a0a0a0a0a0a0a0000000000000000,0x33003300330033003300330033003300,0x30300303303003030000000000000000,0xf000f000f000f00,0xffffffffffffffffffff000000000000,0x100000001000000010000000100000,0x20002000000000002000200000000,0x808000008080000]
def wb1 : Array (BitVec 128) := #[0xffffffffffff0000ffffffffffff0000,0x1000100010001000000000000000000,0x20000020000000002000002000000,0x800080008000800,0x100100001001000000000000000000,0x1000000000100000100000000010,0x10000100000000001000010000000000,0x500050000000000,0x10001000100010000000000000000,0x1100000000110000000000000000,0x500000005000000,0x100001000000000010000100000000,0x100000100000000010000010,0x20002020002000000000000000000,0x10000000001000001000000000100000,0x20002000200020000000000000000,0x2000020020000200,0x100100000000000010010000000000,0x110000000000000011000000,0x20000000200000002000000020000,0x808020200000000,0xffff000000000000ffff00000000,0xffff000000000000ffff0000,0xffff000000000000ffff000000000000,0xffffffffffffffffffffff00ff00ff00,0x2000002000000000200000200000000,0x2000000020000000200000002000000,0x1000000010000000100000001000000,0x110000110000000000000000,0x1000100000000000100010000000000,0x100001001000010000000000000000,0x808080800000000]
def wb2 : Array (BitVec 128) := #[0x10001000000000001000100000000,0x2020020200000000,0x10000100001000010000000000000000,0x202020200000000,0x2000002020000020000000000000000,0xffffffffffffffffffffcccccccccccc,0x400040004000400,0x200020008000800,0x2020000020200000,0x800020008000200,0x202000008080000,0x10000000100000001000000010000,0x1100000000000000110000000000,0x33333333333300003333333333330000,0xf000f000f00,0xa0a0a0a0a0a00000a0a0a0a0a0a0000,0x3030030330300000,0x30300303303003033030030330300303,0x1111000011110000000000000000,0x2020020220200202,0xa0a0000000000000a0a0000,0x111111110000000011110000,0xa0a0a0a0a0a0000,0x808020208080202,0xf0f000000000000,0x100100001000000010000000000000,0xf0f00000000,0x11111111111100001111111111110000,0x808080808080808,0x30300303303000003030020030000000,0xf0f0000,0xf0f0f0f0f0f0000]
def wb3 : Array (BitVec 128) := #[0xf0f0f0f0f0f0f0f,0xfffffffffffff0f0fffffe00fc00f000,0xf000f000f000000,0x202020208080808,0x1100000000110000110000000011,0x111111110000000000000000,0x10000100001000011000010000100001,0x20002000200000002000000000000,0xa0a0000000000000a0a000000000000,0x110000110000000011000011,0x100001001000010010000100100001,0x100001001000000010000000000000,0xf0f0e000c000000,0x10001000100000001000000000000,0x2000002020000000200000000000000,0x1111000011110000111100000000,0x1100000000100000100000000000,0x1000100010000000100000000000000,0x2000002020000020200000202000002,0x500040004000000,0xa0a0000000000000a0a00000000,0x30300303303003033030000000000000,0x30300303303000003030030330300000,0x303000000000000030300000,0x303000000000000030300000000,0xff00ff00ff00,0x11111111111111111111000011110000,0xa0a0a0a0a0a00000a0a0a0008000000,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,0xffffffffffffffffffffffffffffffff,0x11111111111110101111100010001000,0x11111111111111111111111111111111]
def wb4 : Array (BitVec 128) := #[0x20002000200020002000200020002,0x30300000000000003030000000000000,0x100100001001000010010000100100,0x20002020002000002000202000200,0x10000100001000001000000000000000,0x11111111111111111111111100000000,0x20002020000000002000000000000,0x202020008000000,0x808020008000000,0xa0a0a0a0a0a0a0a0a0a000000000000,0x110000100000000010000000,0x1000100010001000100010001000100,0x2020020020000000,0x10001000100010001000100010001,0x808080008000000,0x500050005000500]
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
def lb1 : Array Nat := #[129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,4098,4102,4106]
def lb2 : Array Nat := #[4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,6160,6164,6168,6172,6176,6180,6184,6188,6224,6240,6288,6304,6400,6676,6684,6692]
def lb3 : Array Nat := #[6700,7192,7196,7208,7248,7312,7708,13352,13356,13384,13388,13400,13408,13412,13576,13860,13868,13900,13924,13928,14124,14352,14368,14372,14416,14420,14424,14432,14444,14496,14624,14884]
def lb4 : Array Nat := #[14932,14960,21028,21036,21092,21124,21132,21152,21252,21284,21544,21548,21640,21664,21668,22060,22156,22184,22544,22672,22688,22700,24576,24584,24640,24644,24648,24652,24672,24704,24708,24712]
def lb5 : Array Nat := #[24716,24736,24764,25156,25164,25188,25220,25228,25280,25672,25736,26188,26244,26252,26704,26708,26712,26752,26756,26768,26776,26784,26828,27220,27268,28768,28832,28892,29284,29316,29408,30800]
def lb6 : Array Nat := #[30880,30956,34832,34836,34840,34844,34896,34904,34960,34968,35072,35080,35084,35348,35356,35864,41024,41032,41056,41060,41216,41224,41276,41540,41548,41572,41732,41740,41792,42572,43088,43092]
def lb7 : Array Nat := #[43264,43296,43340,43604,45152,45312,45344,45404,45668,45828,45860,45920,49280,49288,49312,49408,49412,49416,49532,49796,49924,49956,53408,53504,53536,4329534,4399170,4399174,4468798,5447746,5447750,5517374]
def lb8 : Array Nat := #[6496322,6496326,6565950,7405638,7475262,7544898,7544902,7614526,4636028990,5721235522,5721235526,7852990534]
def labelsGet (i : Nat) : Option Nat :=
 if i<128 then
  if i<64 then
   if i<32 then
    lb0[(i-0)]?
   else
    lb1[(i-32)]?
  else
   if i<96 then
    lb2[(i-64)]?
   else
    lb3[(i-96)]?
 else
  if i<192 then
   if i<160 then
    lb4[(i-128)]?
   else
    lb5[(i-160)]?
  else
   if i<224 then
    lb6[(i-192)]?
   else
    if i<256 then
     lb7[(i-224)]?
    else
     lb8[(i-256)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 9)) % 512)).getD 0
def vb0 : Array View := #[
⟨w 141,⟨0,by decide⟩,w 109,[w 75,w 64,w 40],3,hints 0x27530a26827530a2⟩,
⟨w 143,⟨8,by decide⟩,w 115,[w 70,w 42,w 39],3,hints 0x9b0ce6d451b0ce6d⟩,
⟨w 83,⟨1,by decide⟩,w 140,[w 48,w 72,w 65],3,hints 0x1200fe8141200fe81⟩,
⟨w 92,⟨3,by decide⟩,w 142,[w 35,w 31,w 63],3,hints 0x19c4e073479c4e073⟩,
⟨w 99,⟨3,by decide⟩,w 135,[w 71,w 74,w 67],3,hints 0x21c4e073419c4e073⟩,
⟨w 105,⟨0,by decide⟩,w 138,[w 44,w 50,w 60],3,hints 0x29ecea7c611ecea7c⟩,
⟨w 106,⟨0,by decide⟩,w 107,[w 29,w 43,w 62],3,hints 0x32c55cb66f2c55cb6⟩,
⟨w 128,⟨1,by decide⟩,w 103,[w 51,w 30,w 47],3,hints 0x3a9946a86ba9946a8⟩,
⟨w 100,⟨0,by decide⟩,w 112,[w 37,w 76,w 41],3,hints 0x42512495612512495⟩,
⟨w 139,⟨8,by decide⟩,w 113,[w 59,w 61,w 33],3,hints 0x4ae972bb722e972bb⟩,
⟨w 87,⟨1,by decide⟩,w 136,[w 73,w 31,w 52],3,hints 0x51c4de73411c4de73⟩,
⟨w 114,⟨1,by decide⟩,w 110,[w 58,w 57,w 68],3,hints 0x5af578be742f578be⟩,
⟨w 131,⟨9,by decide⟩,w 134,[w 34,w 30,w 45],3,hints 0x62994aa8742994aa8⟩,
⟨w 102,⟨0,by decide⟩,w 132,[w 46,w 38,w 66],3,hints 0x6b017ec16f3017ec1⟩,
⟨w 130,⟨8,by decide⟩,w 89,[w 29,w 49,w 36],3,hints 0x72d55cb66f2d55cb6⟩,
⟨w 96,⟨0,by decide⟩,w 108,[w 13,w 14,w 27,w 15,w 12],6,hints 0xaa1cd86d349a8d86d339a0d86d349a8d86d4121cd86d349a8d86d339a0d86d349a8d86d⟩,
⟨w 127,⟨0,by decide⟩,w 126,[w 7,w 9,w 10,w 11,w 8],6,hints 0xe950a0574e950a0574c150a05751150a05761150a0574e950a0574c150a05751150a057⟩,
⟨w 124,⟨1,by decide⟩,w 123,[w 20,w 18,w 19,w 21,w 24],6,hints 0x121c8e272381c8e273411c8e272381c8e2736b9c8e272381c8e273411c8e272381c8e273⟩,
⟨w 81,⟨0,by decide⟩,w 93,[w 17,w 23,w 22,w 16,w 26],6,hints 0x15a1cf0793b1dcf87c4121cf0793b1dcf87c6f21cf0793b1dcf87c4121cf0793b1dcf87c⟩,
⟨w 125,⟨0,by decide⟩,w 97,[w 1,w 6,w 3,w 4,w 2,w 0,w 5],9,hints 0x1e21cd86d2a154ac5728144a4532a154ac57339a0d86d2a154ac5728144a4532a154ac574121cd86d2a154ac5728144a4532a154ac57339a0d86d2a154ac5728144a4532a154ac576121cd86d2a154ac5728144a4532a154ac57339a0d86d2a154ac5728144a4532a154ac574121cd86d2a154ac5728144a4532a154ac57339a0d86d2a154ac5728144a4532a154ac57⟩
]
def viewsGet (i : Nat) : Option View :=
 vb0[(i-0)]?
def nb0 : Array Node := #[
⟨0,3,[w 75,w 64,w 40],hints 0x4c3b130ef68341deec77a61a0984eb413ad476359a8d06a275d89d6a261449d77a893a984eb51ded4⟩,
⟨1,3,[w 70,w 42,w 39],hints 0x33ae4ceba4522974b95d19d146736228d88d5ca391a8a469b1726c4699cda6c5d1b4d86736235748d⟩,
⟨2,3,[w 48,w 72,w 65],hints 0x3fadcfeb84120970b75c1fd047f4020900855ba1d0a8242a016e80429fd02805c205007f402157085⟩,
⟨3,3,[w 35,w 31,w 63],hints 0x382ace0ad47a3d5aab569c11e7038a3ce29055a45208f481c55671481c0e671569cce27038a415a90⟩,
⟨4,3,[w 71,w 74,w 67],hints 0x38290e0a641a0d4ca4531c1067038a0ce2855221d0a83429c54871429c0e671531cce27038a154c85⟩,
⟨5,3,[w 44,w 50,w 60],hints 0x3ab90eae561309cae4729d584753db08f6ca7233194c2651edc87b651d4f87b729f0f6753db29caca⟩,
⟨6,3,[w 29,w 43,w 62],hints 0x573b15cef6f379deec77ab9bcae58b7962e076389c0de702c5d8b1702b96cb177ad962ae58b81dee0⟩,
⟨7,3,[w 51,w 30,w 47],hints 0x51bcd46f46bb5de8f37a28daea35335d4cda79b71b4d76d299e6a66d28d50a67a2a14ca353369e8da⟩,
⟨8,3,[w 37,w 76,w 41],hints 0x493d924f761309eef67ba4984924a30928ca7b33194c265251ec94652492a947ba5528924a329eeca⟩,
⟨9,3,[w 59,w 61,w 33],hints 0x5cbd972f872391f0f67c2e5c8b95d39174e67b39dcce4732e9ecba732e576ba7c2ed74b95d399f0e6⟩,
⟨10,3,[w 73,w 31,w 52],hints 0x37aacdeac4120958ab561bd046f38a08e28555a1d0a82429c55671429bce671561cce26f38a155885⟩,
⟨11,3,[w 58,w 57,w 68],hints 0x5e3cd78f4743a1e8f37a2f1d0bc5eba17ae979badd2e874af5e6bd74af17cbd7a2f97abc5eba5e8e9⟩,
⟨12,3,[w 34,w 30,w 45],hints 0x52bcd4af5743a1eaf37aa95d0a5533a14cea79badd4e875299e6a67529550a67aaa14ca5533a9eaea⟩,
⟨13,3,[w 46,w 38,w 66],hints 0x5fbd97ef76f379eef67bafdbcbf6037980e07b389c0de70301ecc0702fd82c07bb0580bf60381eee0⟩,
⟨14,3,[w 29,w 49,w 36],hints 0x573d95cf86f379f0f67c2b9bcae5ab796ae17b389c2de70ad5ecb570ab96cb57c2d96aae5ab85f0e1⟩,
⟨15,4,[w 78,w 13,w 14,w 15,w 12],hints 0x33a09086736209066c339b0d88d4121d0e8b3819cd068391b0da6d34a150a69339a4d285361a4d886349c4d46a⟩,
⟨15,5,[w 13,w 14,w 27,w 88,w 15,w 12],hints 0x19d04844c2093a6734a150a69339a4d2853483c7c6936209066c339b0d88d36104806c349b0d8864121d0e8b3819cd068438f88087389a4d46a391b0da6d⟩,
⟨15,4,[w 13,w 14,w 98,w 15,w 12],hints 0x51289088434a150a69339a4d285362351a6c469b0d88d349b0d88651a1d0e9943a753c87389a4d46a391b0da6d⟩,
⟨15,5,[w 13,w 14,w 27,w 15,w 12,w 95],hints 0x209046733a613a841f1a4d21134a150a69429a4d285201b0d847362351a6c469b0d88d349b0d8862021d0e3e51a1d0e9943a753c87389a4d46a391b0da6d⟩,
⟨15,5,[w 94,w 13,w 14,w 27,w 15,w 12],hints 0x2893a8234a150a69429a4d28536209066c469b0d88d349b0d8864121d0e8b43a753c87389a4d46a391b0da6d4c208ce6734a14d28536234d88d1f21c8087⟩,
⟨15,5,[w 90,w 13,w 14,w 27,w 15,w 12],hints 0x289306734a150a69339a4d285362351a6c339b0d88d349b0d88651a1d0e993819cd068389a4d46a391b0da6d412093a67429a50a69469b11a6c439010e3e⟩,
⟨15,6,[w 13,w 14,w 27,w 15,w 12],hints 0xa19d306709a7504820927530840819d04671f1a504691f21530851f21504851f1a530691f214ce671f1a53a691f1a4ce691f2153a85201b1146c202350482202351483201b1046c20234ce67201b13a6c201b0ce6c202353a8d1f0f8d2691f1b10a6c1f1b0d26c1f0f90a861f10104821f21d14871f21d04871f0f9148b1f21ce0701f0f8ce671f100e0681f21cce681f0f8e2711f21cd2691f21ce26a1f0f8d26a1f21ce4721f0f8d86c1f100e46d1f21cd86d⟩,
⟨16,5,[w 7,w 9,w 10,w 11,w 91,w 8],hints 0x34184d06126184ec4c3bd309d613413ad44ea613a4228309a450281e0f0502824d2650281e0f0502a33194542a1ecf6542a25128542a1ecf6542b95ca8ca⟩,
⟨16,4,[w 85,w 7,w 9,w 10,w 8],hints 0x513518ca228341a450281e0f0502a32994542a1ecf6542b95ca8ca4c321a0986a28930a23c140f0503d950f654⟩,
⟨16,5,[w 7,w 9,w 10,w 11,w 8,w 122],hints 0x30984174c2608498683bd309d4eb41a8c64c3bd30d4281e0f05028341a4502824cb450281e0f0502a1ecf6542a32994542a250b6542a1ecf6542b95ca8ca⟩,
⟨16,5,[w 82,w 7,w 9,w 10,w 11,w 8],hints 0x261a0ef4c359a09d512893aef28341a4502824cb450281e0b0502a32994542a250b6542a1ecb2542b95ca8ca61309de9877a61a89d1e9408c50651519454⟩,
⟨16,4,[w 111,w 7,w 9,w 11,w 8],hints 0x5135990a228359a4502824d26502a32994542a25128542b95ca8ca4eb19a89d6a2893aa24994126504a1512854⟩,
⟨16,5,[w 7,w 9,w 10,w 11,w 8,w 133],hints 0x30984984c3b1dec80d2753a454eb51a89d6a2753ad42824d2650283b1dc502824d2650281e0b0502a25128542a32994542a25128542a1ecb2542b95ca8ca⟩,
⟨16,5,[w 101,w 7,w 9,w 10,w 11,w 8],hints 0x3c9d8984eb51a89d512893ad4283b1dc502824cb450281e0b0502a32994542a250b6542a1ecb2542b95ca8ca61309de986a275a89d1e9408c50651519454⟩,
⟨16,6,[w 7,w 9,w 10,w 11,w 8],hints 0xe261d898213bd84c20dbbdd8c82126184980ca75a09d22b5184c20c351a0c622a75849d2135130a222a75dea20b275309d21351ded41e941c8501e8f584c21e919c8d21e94184501e94172501ea4d30931ea4d725a1e94130501e94174501e9e13a781e9e174581e9413a501e95184541eb29a0cc1eb2984ca1e951a0541e9515c541ea5130941ea515c5b1e95130541e95166541e9ed3a7b1e9ed66591e9513a541eb28a0571e9507a571e950a0541eb287aca⟩,
⟨17,4,[w 20,w 18,w 19,w 21,w 137],hints 0x4128d128238298e87038209087038b5db27138a1d0a71381c4e2853935db072392090672381c8e4db389c8e486⟩,
⟨17,5,[w 20,w 18,w 104,w 19,w 21,w 24],hints 0x209ae89411c1b874381c104842035c3cd751a094c7038b5db27138a1d0a71381c4e2853891090713935db072392090672381c8e4db391048072389c8e486⟩
]
def nb1 : Array Node := #[
⟨17,4,[w 86,w 20,w 18,w 19,w 21],hints 0x51a99088438a150a71429c4e2853928d4872569c8e4a7389c8e4864120946d7381c14cdc38b64e2d739360e4d7⟩,
⟨17,5,[w 20,w 18,w 19,w 21,w 79,w 24],hints 0x35c40d72028daef351a0904a679b5d4c703828d4c8438b5db271249c4e24438a150a71429c4e2853935db072201c8e4443928d4872569c8e4a7389c8e486⟩,
⟨17,5,[w 84,w 20,w 18,w 19,w 21,w 24],hints 0x209ae8941299e6d7532a14c8238b5db27138a1d0a71429c4e2853935db072392090672569c8e4a7389c8e4866bbcdaef351a08e07038a14e28539100e444⟩,
⟨17,5,[w 116,w 20,w 18,w 19,w 21,w 24],hints 0x28daef3519c1b874382a1467038b5db27138a150a71381c4e2853935db0723928d4872381c8e4db389c8e48679b5de6d7412094c70429c50a71209c88072⟩,
⟨17,6,[w 20,w 18,w 19,w 21,w 24],hints 0x20209e682203d1aed7203d1e68920209ae82201c1ae7020369e6dc20369ae74201c1e670119c1467011299048210a9946840f9c10470201c5d07120101aed720101d0d9201c5ae71221c50471222154687222150485221c5467122214e070221c54c71221c4e071222154c85201c9ba7220101aed720101bad8201c9ae72201c91e72201110482201011e83201c9047220100e070201c94c72201c8e072201114ca720100e271201c90a72201c8e272201110a86⟩,
⟨18,4,[w 17,w 23,w 22,w 16,w 117],hints 0x412b912823b2c4fc763b208fa763c379dc783c2150a783e1f0f08543b79be874121d0ef03f9d8ee77401e0f279⟩,
⟨18,5,[w 17,w 23,w 129,w 22,w 16,w 26],hints 0x209bc89411d9c47e3b1d9047d1fb784ade5720962763c379dc783c2150a783e1f0f0853c10c947843b79be874121d0ef03f9d8ee774390c7e87401e0f279⟩,
⟨18,4,[w 80,w 17,w 23,w 22,w 16],hints 0x572c4fa7d3c2150a78429e0f0855ba1d0eaf43ac56487401e0f279412095cde3b1d962e23c3b8f0de43b7d0ede⟩,
⟨18,5,[w 17,w 23,w 22,w 16,w 118,w 26],hints 0x3784ede1fab9bcec5720904b17637962763b2b9627d3c379dc78259e0f0433c2150a78429e0f08543b79be871fa1d0e435ba1d0eaf43ac56487401e0f279⟩,
⟨18,5,[w 119,w 17,w 23,w 22,w 16,w 26],hints 0x209bc89412c5d8de58ad962823c379dc783c2150a78429e0f08543b79be874121d0ef043ac56487401e0f2796f3b1bcec57208ec763c214f08521a1c7e87⟩,
⟨18,5,[w 120,w 17,w 23,w 22,w 16,w 26],hints 0x2b9bcec571d9c47e3b2d95c763c379dc783c2150a783e1f0f08543b79be875ba1d0eaf3f9d8ee77401e0f27976379d8de412096276429e10a78438fd0e43⟩,
⟨18,6,[w 17,w 23,w 22,w 16,w 26],hints 0x1fa09d8821fbbdbcde1fbbdd8891fa09bc821f9d9bc761fb81d8e21fb81bc7e1f9d9d876151d95c7614ac50482142c55c7d131d904761f9e1ec781f8fdbcde1f8fdecee1f9e1bc78219e1047821a155c8521a150485219e15c7821a14ec7c219e1627c219e0ec7821a1562851fa1dc6871f8fdbcde1f8fdc6df1fa1dbc871f8fd04821fa1d5c871fa1d04871f90d5caf1fa1cfe7f1f90cec761f8fcfe771fa1cec771f8fd00801fa1cf0781fa1d00791f90cf079⟩,
⟨19,6,[w 25,w 1,w 3,w 4,w 2,w 0,w 28],hints 0x1049a64a08ce9f6399cce824219cc2c472184c28c32984c26932184a8cb65950a8822d950a8672c950c2542a1ad0ec462a1d048743a2ce067341a0cc6131188be542a954d8c4721b0d883411b11a6c3619ca4522b158a863369b4e46c⟩,
⟨19,7,[w 25,w 1,w 3,w 4,w 55,w 2,w 0,w 5],hints 0x826232504676231cce674121208c41631134824f99cc2c472184c28c32984c26932184c23d1f184a8cb65950a8822d950a8672c950a90421950c2542a1ad0ec462a1d048743a2ce067341a10e4d81a1ccc6131188be542a954d8c4721b0d883411b11a6c3619cd83d231b0a4522b158a863369b4e46c⟩,
⟨19,7,[w 25,w 1,w 3,w 4,w 2,w 0,w 32,w 5],hints 0xd162345889a623b534824127d88d14f99cce9a4fa10c2c472184c26934984c28c46184c26934984a8cb65950a87b3d950a8944a150a87b3d950c2542a1ad0ec462a1e068743935488743a6d0e9f5021ccc6131188be542a954d8c4721b0846c360f4d88d469b11a6c36234a4522b158a863369b4e46c⟩,
⟨19,7,[w 54,w 25,w 1,w 3,w 4,w 2,w 0,w 5],hints 0x8262325049f623453e974fa08c2c472184c28c32984c26934984a8cb65950a8822d950a87b3d950c2542a1ad0ec462a1d048743a2d0e9f5021ccc6131188be542a954d8c4721b0d883411b11a6c36234a4522b158a863369b4e46c68b11a2c44d208ce6734984d2613d950f65426a1e068736234d88d⟩,
⟨19,7,[w 53,w 25,w 1,w 3,w 4,w 2,w 0,w 5],hints 0x9a623b534676231cce974d19cc2c472184c28c46184c26932184a8cb65950a8944a150a8672c950c2542a1ad0ec462a1d488743a6ce067341a0cc6131188be542a954d8c4721b0d88d469b11a6c3619ca4522b158a863369b4e46c76b11dac4412093e674618518614a151285443c0d0e4d469b11a6c⟩,
⟨19,8,[w 25,w 1,w 3,w 4,w 2,w 0,w 5],hints 0x82209da82823c588c4823c5dac98220988828219da2678235588c482355a2c78219d88671819d346717a7d04821727d34841699d046782185c8618241188c482411c8e48218588611e98504611ea31348c1ea3104651e98534611e984ce611e9a53e691e9a4ce641e9853e618215188548232da2cb8232d88cb82151a25482151605482251048282251605b821510454821516854821ecce67821ed685982150ce548232cc26182150d25482150c2548232cd26b8221d9c878241188c4824119cc58221d888726c0d048226a1d148726a1d048726935148b26a1ce07026934ce6726c0ce06826a1cce6826c0ccc6626a1cc26126a1ccc6226934c2628221cbe5f82410a85482410be558221ca855821b1c86c8241188c482411c8e4821b1886c1e9b1046c1ea3514831ea3504821e9b1146c1ea35748d1e9b0ce6c1e9b1746c1ea34ce6726be49a52821b0c252821b0a85682410c65682410a854821b0c663269b10e6d269ca066d269c90e72269b09a6c⟩,
⟨19,5,[w 1,w 3,w 2,w 0,w 69,w 56],hints 0x30940a45242940b450411b1066c34940b0503619cd88d33a09086728150a86b2a18cac562a208b6542a19cb2542e940a251391b0da6d4121d0e8b3819cd0682f950aa55⟩,
⟨19,6,[w 1,w 3,w 4,w 2,w 0,w 28,w 69],hints 0x1846c411b1066c4126992823619cd88d33a7d8e6733a09086728184a45228310645028214b450281a4b0502a18cac562a32d96542a208b6542a19cb25428150a86b391b0da6d43b118a874121d0e8b3819cd0682e940a2512f950aa55⟩,
⟨19,6,[w 1,w 6,w 3,w 2,w 0,w 28,w 56],hints 0x1845042940b45041271108234940b05033a84dc6733a09086728150a86b2a328b8542a208b6542a19cb25430940a45236348646c36209066c339b0d88d31950ac562e940a25143b49a6874121d0e8b3819cd0682f950aa55391b0da6d⟩,
⟨19,6,[w 121,w 1,w 6,w 3,w 2,w 0,w 28],hints 0x1049864208ce9d6319cce824219ca8ca65150a8822d950a8672c950d8c2621b0d882419b0ce6c36234c6542b1590ec261a1d048743a2ce067341a0be542a954e46c369b5a45028214b450281a4b0502a140a86b28184a45228174a251⟩,
⟨19,7,[w 1,w 6,w 3,w 4,w 2,w 0,w 28],hints 0x413b104ef61261deec64209848233b40ced461275a8d06319d846733908ce424120884454219d046728390a0356130868e469141845028208a08577a150a822d141de502819ca0696a1a4d2672c141a8502a308a8ca6832994c265151a0542a3f0a8944120928fc2d95104542a3f0a87b3399cf6fc2c950ce5465140a05434950a8502a328d26b3633cd9096130866cf621b1846c36228d88d412091a8a419b1046c4699cce6c6a1b0d86736235a88d16184c26c28140d86129424a0523618cc6fc2a151f8632b1b0a85643b350f096130a14cd61a1d84878520904874521d0e8243c25148b439c0e1093399e14703421cce6885174ba87281410e5d28c24a0514397cbefc2a151f85f2aa1ca855439c8e509361b2127236a1cd86d⟩,
⟨19,8,[w 1,w 6,w 3,w 4,w 55,w 2,w 0,w 5],hints 0x8276209dec2613bdd8c84130904676819da8c261351a0c633b08ce672119c8482411088a84263f098fc61309f8421b13184c283909304c4120a04424e930ce6728390a0fc61309f8e469141845028208a08577a150a822d141de502819ca0696a1a4d2672c141a850280f8a0421e8f4843e1f1407a502a308a8ca6832994c265151a0542a3f0a8944120928fc2d95104542a3f0a87b3399cf6fc2c950ce542a3f0a8fc2613084fc27950985465140a05434950a8502a328d26b3633cd8fc61309f8cf621b1846c36228d88d412091a8a419b1046c4699cce6c6a1b0d86736235a88d363e8d8fa2693484fa201b09a6c16984c26c28140d861293e8a0523618cc6fc2a151f8632b1b0a85643b350efc61309f8cd61a1d84877da0904874521d0e8243be9148b439c0e0fa3399df6703421cce6843be90efa26935f6fa2721c9a877d974ba87281410e5d28be8a0514397cbefc2a151f85f2aa1ca855439c8e4fa361b1f47236a1cd86d⟩,
⟨19,7,[w 77,w 1,w 3,w 4,w 2,w 0,w 32,w 5],hints 0xd0623418898623b1308a4527588d04e99cce984ea10a4c469148a46934948a48542948a46934948accb65958ac7b3d958ac944a158ac7b3d958a4562b1ad0ec462a1e168743bf5468743a650e9d4f21cbc522994cc0562b95cd8c4681b2106c362351a6c469b0d88d3d148d85236158f656369b4e46c⟩,
⟨19,8,[w 1,w 6,w 3,w 4,w 2,w 0,w 32,w 5],hints 0x4c68341fec2613fda0d026309849876261fec2613fdd8ec4c309304581209304c41275a09d7fb0984ff683413ac24e90a0e674e930ce424c2613a454e9088a8428390a0ff61309fee4691418450280f8a0691e9a4d23e349407a50282e4a0854c2150ab9429413050282e8a0694e9a4d2ba349413a502a308a8ca6832994c265151a0542a3fca87b261ecf6ff3d95098542a2b8a8944c25128ae4a15130542a2cca87b4e9ecf6b33d9513a5465140a05434950a8502a328d26b3633cd8ff61309fecf621b1846c1c3f4806c269b0d8fd363f49a4d362a4d88d4c2351aa9469b1306c46aa91a6c4e9b0d8aa362353a8d17184c26c28140d861293f4a0523618cc6ff2a151fe632b1b0a85643b350eff61309fecd61a1d84877f3f49c8726a1d0efd43bf49a4d7f28d46874c21d0ea343bf5309943a990efd4ea75fca64f21d3a877f174ba87281410e5d28bf4a0514397cbeff2a151fe5f2aa1ca855439c8e4fd361b1fa7236a1cd86d⟩,
⟨19,8,[w 54,w 1,w 6,w 3,w 4,w 2,w 0,w 5],hints 0x8276209dec2613bdd8c841309049d6827604c261409a0d04eb093a4222a593a454e909048228390a1026130a04e469141845028208a08577a150a822d141de50282e8a0694e9a4d2ba349413a502a308a8ca6832994c265151a0542a408a8944120929022d95104542a2cca87b4e9ecf6b33d9513a5465140a05434950a8502a328d26b3633cd9026130a04cf621b1846c36228d88d412091a8a419b1046c46aa91a6c4e9b0d8aa362353a8d17984c26c28140d86129400a0523618cc7022a15204632b1b0a85643b350f026130a04cd61a1d848780a0904874521d0e8243c01148b43a990f004ea7602a64f21d3a8780974ba87281410e5d28c00a0514397cbf022a152045f2aa1ca855439c8e500361b2007236a1cd86d26341a1026130a04d06813184c27f915304c41209f842339313a671e9a4d23e281407c69348f4a050261ecf7022a152047b3d930a854269b0d90046a36006c361351a8d26c009b0043a1e0101271350e87⟩,
⟨19,8,[w 53,w 1,w 6,w 3,w 4,w 2,w 0,w 5],hints 0x98762620ec26141dd8ec4c30930676819da8c261351a0c633b08ce4222a5884984c19c846728390a1076130a0ee4691418450282e4a0854c2150ab94294130502819ca0696a1a4d2672c141a8502a308a8ca6832994c265151a0542a2b8a8944c25128ae4a15130542a41ca87b3399cf7072c950ce5465140a05434950a8502a328d26b3633cd9076130a0ecf621b1846c362a4d88d4c2351aa9469b1306c4699cce6c6a1b0d86736235a88d18184c26c28140d86129414a0523618cc7072a1520e632b1b0a85643b350f076130a0ecd61a1d84878328d46874c21d0ea343c153099439c0e1053399e0c703421cce6883174ba87281410e5d28c14a0514397cbf072a1520e5f2aa1ca855439c8e505361b20a7236a1cd86d263b1d9076130a0eec7613184c27e109044c4c209fe424e930ce671ea150a3e281407c85428f4a0502625129072a1520e944a130a85426a351b05361b20a8d46934d86c26a1d0f058313a0a87439360a4d⟩,
⟨19,9,[w 1,w 6,w 3,w 4,w 2,w 0,w 5],hints 0x26209d882263bd84c2263bdd8c82620984822619da0672635184c226351a0c62619d84671d99d30671d27504821ca7530841b99d046726141c8502613184c226131c8d22614184501f14104501ea1530851f215045a1e94130501f140ce501e9a53a691f1a4ce581e9413a5026151845426329a0ca2632984ca26151a054261515c54262510482262515c5b261510454261516654261ecce67261ed665926150ce5426328a05026150d25426150a05426328d26b261b19e6c2613184c2261319ec4261b1846c269b1146c26a35048226a351483269b1046c26a34ce67269b13a6c269b0ce6c26a353a8d268c4c261269b0a050269b0c25226934a052261b0c66326130a85426130c656261b0a8562621d9a872613184c2261319ac32621d848726939048226a1d148726a1d048726935148b26a1ce07026934ce6726938e06826a1cce6826938ba5d26a1ca05026a1cba5126934a0512621cbe5f26130a85426130be5526a1ca85526a1ce47226934d86c26934e46d1ea1cd86d⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<32 then
  nb0[(i-0)]?
 else
  nb1[(i-32)]?
def fastViews : Fast.Table View := ⟨20,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨61,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 20 = true := by decide +kernel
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
theorem cn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 13 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 61 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 13 mn2 cn48
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 61 = true := mn3
def rootViewIdx : Nat := 19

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
theorem target_norm : norm128 (proj128 target) = 0xfffffffffffff0f0fffffe00fc00f000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfffffffffffff0f0fffffe00fc00f000#128 : W128) &&
      SignedProjection.vk v == 9 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_9 : ¬ CoreSigned.build SignedProjection.signedOps (0xfffffffffffff0f0fffffe00fc00f000#128 : W128) 9 vars128.toFinset := by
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

end PEqualNP.Outside.V_meta_103499__k10_aux

theorem PEqualNP.Outside.V_meta_103499__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351176201086651396096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351176201086651396096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_103499__k10_aux.upper, PEqualNP.Outside.V_meta_103499__k10_aux.lower⟩
