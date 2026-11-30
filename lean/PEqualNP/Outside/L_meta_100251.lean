import Mathlib.Data.List.GetD
import Mathlib.Tactic.Convert
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100251.Minor.Minor

namespace TwoLit1230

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

abbrev W := BitVec 48

def ops (x y : W) : List W := [x &&& y, x ||| y, ~~~x, ~~~y]

def sep (x : W) : BitVec 24 := ((x >>> 24) ^^^ x).setWidth 24

def cuts (ws : List W) : BitVec 24 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 24) ++ (0 : BitVec 24)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xfff111111, 0xff00f222222, 0xf0f0f0444444, 0xf0f00cccccc]

def inputs : List W := rawInputs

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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 24) (w : W) : Prop :=
  w.getLsbD (24 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 24) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 24 + i.val < 48 := by omega
  have h₂ : i.val < 48 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (24 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (24 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 24, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 24) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 48 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 24)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm, or_comm, or_left_comm, or_assoc]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def oldPossible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 48 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def possible (w : List W) (z : W) : Bool :=
  oldPossible w z || w.any (fun a => z == ~~~a)

private def bit (k : Fin 48) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 48) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem oldAtom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : oldPossible ws x := by
  rcases hx with rfl | hx
  · simp [oldPossible]
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem oldPair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    oldPossible ws (x &&& y) ∧ oldPossible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [oldPossible] using oldAtom hy
  rcases hy with rfl | hy
  · simpa [oldPossible] using oldAtom (.inr hx)
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x :=
  Bool.or_eq_true_iff.mpr (.inl (oldAtom hx))

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  obtain ⟨a,b⟩ := oldPair hx hy
  exact ⟨Bool.or_eq_true_iff.mpr (.inl a), Bool.or_eq_true_iff.mpr (.inl b)⟩

private theorem inv {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws (~~~x) := by
  rcases hx with rfl | h
  · simp [possible, oldPossible]
  · apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨x, h, by simp⟩)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨BitVec.allOnes 48, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]⟩
    · exact ⟨BitVec.allOnes 48, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 48 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 48 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 48 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 48 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    (more : ∀ a : W, ∃ b ∈ available, a ≠ b)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 48 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  rcases Bool.or_eq_true_iff.mp hz with old | neg
  · exact classifyOld hw old
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp neg
  have eq : z = ~~~a := beq_iff_eq.mp he
  subst z
  rcases hw a ha with rfl | rfl | h
  · right; left; rfl
  · left; rfl
  · obtain ⟨b, hb, hn⟩ := more a
    exact .inr (.inr (.inr ⟨a,h,b,hb,hn,by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (more : ∀ a : W, ∃ b ∈ av, a ≠ b)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 48) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 48 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw more hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) more he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ (fun a => by obtain ⟨b,hb,hne⟩ := more a; exact ⟨b, Finset.mem_insert_of_mem hb, hne⟩) he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    (!(w == a || w == b || r.contains w)) && (
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa [and_assoc] using hnew
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by
          intro hm
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A (u v : Fin 4) : Bool := (1230 : ℕ).testBit (4 * min u.val v.val + max u.val v.val)

def input (i j : Fin 4) := List.ofFn fun k : Fin 4 => decide (k=i ∨ k=j)

def Spec (C : Circuit) := ∀ i j, C.eval (input i j)=A i j

def posL : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 2)]

def negL : List (Fin 4 × Fin 4) :=
  [(0, 0), (1, 1), (2, 3), (3, 3)]

def samp (k : Fin 48) : Fin 4 × Fin 4 :=
  if k.val < 24 then negL.getD (k.val % 4) (0, 0) else posL.getD ((k.val - 24) / 4) (0, 0)

theorem input_rows : ∀ k : Fin 48,
    rawInputs.map (bit k) = input (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 48, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : Spec C) (k : Fin 48) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : FanInTwo C) (hr : Spec C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (fun a => by
    let l := rawInputs.getD 0 0
    let r := rawInputs.getD 1 0
    have dl : l ∈ inputs.toFinset := by decide +kernel
    have dr : r ∈ inputs.toFinset := by decide +kernel
    have ne : l ≠ r := by decide +kernel
    by_cases h : a = l
    · exact ⟨r,dr,h ▸ ne⟩
    · exact ⟨l,dl,h⟩) (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

end TwoLit1230

namespace TwoLit1230

def putWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: putWire x ys

theorem put_perm (x : W) (xs : List W) : (putWire x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [putWire]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

def canon : List W → List W
  | [] => []
  | x :: xs => putWire x (canon xs)

theorem canon_perm (xs : List W) : (canon xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (put_perm x _).trans (ih.cons x)

theorem canon_set (ws : List W) : (canon ws).toFinset = ws.toFinset := by
  ext x
  exact (List.mem_toFinset.trans (canon_perm ws).mem_iff).trans List.mem_toFinset.symm

def passes (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a,b,r) => dispatch extra (oracle k) a b r)

theorem passes_complete (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W)
    (hn : ws.Nodup) (room : extra + ws.length = k + 2)
    (nextOK : ∀ w e, w.Nodup → e + w.length = k + 1 → live basicOps goal k w.toFinset → oracle k e w = true)
    (h : live basicOps goal (k+1) ws.toFinset) : passes oracle k extra ws = true := by
  unfold passes
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · simp [singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra (oracle k) a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) (oracle k) hop hk (by
        intro hm
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
      apply nextOK _ _ hnd _ hl
      simp; omega
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def loses (k : ℕ) (w : List W) : Prop := ¬live basicOps goal k w.toFinset

def avoid (kids : List (List W)) (_ _ : ℕ) (w : List W) : Bool :=
  !(kids.contains (canon w))

theorem certify (k : ℕ) (ws : List W) (kids : List (List W))
    (hkids : ∀ c ∈ kids, loses k c)
    (hroom : k+2-ws.length + ws.length = k+2) (hnd : ws.Nodup)
    (hcheck : passes (avoid kids) k (k+2-ws.length) ws = false) : loses (k+1) ws := by
  intro h
  have hx := passes_complete (avoid kids) k (k+2-ws.length) ws hnd hroom (fun w e _ _ hw => by
    by_cases hm : canon w ∈ kids
    · exact False.elim (hkids _ hm (by simpa only [canon_set] using hw))
    · simp [avoid, hm]) h
  rw [hcheck] at hx
  contradiction

theorem leaf (k : ℕ) (ws : List W) (hroom : k+1-ws.length + ws.length = k+1)
    (hnd : ws.Nodup) (hcheck : optimized k (k+1-ws.length) ws = false) : loses k ws := by
  intro h
  have hx := optimized_complete k ws _ hnd hroom h
  rw [hcheck] at hx
  contradiction

end TwoLit1230

namespace TwoLit1230

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 6 w)
    (hcov : inputs.sublists.all (fun w => decide (7 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧
      Spec C) := by
  rintro ⟨C,hg,hs,hrep⟩
  obtain ⟨S,hsub,hl⟩ := compress (get_build C hg hrep)
  have full := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have eq : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩
  have hlive : live basicOps goal 6 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (7 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end TwoLit1230

namespace TwoLit1230

def wordBook : Array W := #[0x0, 0x444444, 0xf000000, 0xf333333, 0xf0000000, 0xf0444444, 0xff000000, 0xff111111, 0xf00000000, 0xf00444444, 0xf00999999, 0xf00cccccc, 0xf0f000000, 0xf0f111111, 0xff0000000, 0xff0111111, 0xfff111111, 0xfff555555, 0xf000000000, 0xf000444444, 0xf00f000000, 0xf00f222222, 0xf0f0000000, 0xffff111111, 0xf0000000000, 0xf0000444444, 0xf0000aaaaaa, 0xf0000cccccc, 0xf000f000000, 0xf000f222222, 0xf0f00000000, 0xf0f00888888, 0xf0f00cccccc, 0xf0f0fbbbbbb, 0xf0f0fcccccc, 0xf0f0fffffff, 0xf0ff0cccccc, 0xf0fff111111, 0xf0fffbbbbbb, 0xf0fffdddddd, 0xff000000000, 0xff000222222, 0xff00f222222, 0xff00f666666, 0xff0ff222222, 0xfff00cccccc, 0xfff0f222222, 0xfff0fbbbbbb, 0xfff0feeeeee, 0xfffff333333, 0xfffffffffff, 0xf00000cccccc, 0xf000f0111111, 0xf000f0444444, 0xf00ff0dddddd, 0xf00fffdddddd, 0xf0f000222222, 0xf0f000444444, 0xf0f0f0000000, 0xf0f0f0444444, 0xf0f0ff333333, 0xf0f0ff444444, 0xf0f0ff777777, 0xf0fff0444444, 0xf0fff0dddddd, 0xf0ffff333333, 0xf0ffff555555, 0xf0ffffffffff, 0xff0ff0dddddd, 0xff0fffffffff, 0xfff000eeeeee, 0xfff00feeeeee, 0xfff0f0444444, 0xfff0f0eeeeee, 0xfff0ff333333, 0xfff0ff666666, 0xfff0ffffffff, 0xffff00eeeeee, 0xffff0fffffff, 0xfffff0cccccc, 0xfffff0ffffff, 0xffffff777777, 0xffffffbbbbbb, 0xffffffdddddd, 0xffffffeeeeee, 0xffffffffffff]

def wireBits : Nat := 7

def wireMask : Nat := 127

def rowLimit : Nat := 7

def decodeRow (encoded : Nat) : List W :=
  let rec loop (fuel n : Nat) : List W :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if n = 0 then [] else
        wordBook[(n &&& wireMask) - 1]?.getD 0 :: loop fuel (n >>> wireBits)
  loop rowLimit encoded

inductive StateTable where
  | block (rows : List Nat)
  | branch (pivot : Nat) (less greater : StateTable)

def stateBefore : List W → List W → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then stateBefore xs ys else decide (x.toNat < y.toNat)

def inTable : StateTable → List W → Bool
  | .block rows, w => rows.any fun code => decide (decodeRow code = w)
  | .branch pivot left right, w =>
    if stateBefore w (decodeRow pivot) then inTable left w else inTable right w

def StatesLose (k : Nat) : StateTable → Prop
  | .block rows => ∀ x ∈ rows, loses k (decodeRow x)
  | .branch _ l r => StatesLose k l ∧ StatesLose k r

theorem checked_member {k : Nat} (t : StateTable) (w : List W)
    (h : StatesLose k t) (yes : inTable t w = true) : loses k w := by
  induction t with
  | block rows =>
    obtain ⟨x,hx,hw⟩ := List.any_eq_true.mp yes
    have eq : decodeRow x = w := of_decide_eq_true hw
    exact eq ▸ h x hx
  | branch pivot l r il ir =>
    simp only [inTable] at yes
    split at yes
    · exact il h.1 yes
    · exact ir h.2 yes

def checksTable (accept : List W → Bool) : StateTable → Bool
  | .block rows => rows.all fun x => accept (decodeRow x)
  | .branch _ l r => checksTable accept l && checksTable accept r

theorem checked_table {k : Nat} (accept : List W → Bool)
    (sound : ∀ w, accept w = true → loses k w) (t : StateTable)
    (passed : checksTable accept t = true) : StatesLose k t := by
  induction t with
  | block rows =>
    intro x hx
    exact sound _ (List.all_eq_true.mp passed x hx)
  | branch pivot l r il ir =>
    have pair := Bool.and_eq_true_iff.mp passed
    exact ⟨il pair.1,ir pair.2⟩

def leafOK (k : Nat) (w : List W) : Bool :=
  decide (k+1-w.length+w.length = k+1) &&
    (decide w.Nodup && decide (optimized k (k+1-w.length) w = false))

theorem leafOK_sound (k : Nat) (w : List W) (h : leafOK k w = true) : loses k w := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact leaf k w h.1 h.2.1 h.2.2

def nextOracle (t : StateTable) (_ _ : Nat) (w : List W) : Bool := !(inTable t (canon w))

def nodeOK (k : Nat) (t : StateTable) (w : List W) : Bool :=
  decide (k+2-w.length+w.length = k+2) &&
    (decide w.Nodup && decide (passes (nextOracle t) k (k+2-w.length) w = false))

theorem nodeOK_sound (k : Nat) (t : StateTable) (all : StatesLose k t)
    (w : List W) (passed : nodeOK k t w = true) : loses (k+1) w := by
  simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at passed
  intro h
  have yes := passes_complete (nextOracle t) k (k+2-w.length) w passed.2.1 passed.1 (by
    intro child extra _ _ hc
    cases hmem : inTable t (canon child) with
    | false => simp [nextOracle,hmem]
    | true =>
      exact False.elim (checked_member t (canon child) all hmem (by simpa only [canon_set] using hc))) h
  rw [passed.2.2] at yes
  contradiction


def part4_0 : StateTable := (.branch 0x3c4264883 (.branch 0x3c6e84882 (.block [0x2b4484881, 0x3c5684881, 0x3c6e84881, 0x3d78ac881, 0x4778ad081, 0x2b4484882, 0x505684882, 0x3c5884882]) (.block [0x3c6e84882, 0x4c7884882, 0x3d78ac882, 0x5078ac882, 0x3c5684902, 0x4378ad082, 0x4778ad082, 0x3c5684483])) (.branch 0x3d78ac883 (.block [0x3c4264883, 0x2b4484883, 0x3e5684883, 0x505684883, 0x3c6484883, 0x3c6e84883, 0x4c7884883, 0x3c568c883]) (.block [0x3d78ac883, 0x3c64ad083, 0x4378ad083, 0x4778ad083, 0x78c9083, 0x5684884, 0x3c5684884, 0x505684884])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_0_valid : StatesLose 4 part4_0 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_0 (by decide +kernel)

def part4_1 : StateTable := (.branch 0x2b4484889 (.branch 0x3d78ac885 (.block [0x2b424c885, 0x2b4484885, 0x435684885, 0x505684885, 0x3c5a84885, 0x3c6e84885, 0x4c7884885, 0x3c5694885]) (.block [0x3d78ac885, 0x4378ad085, 0x4778ad085, 0x3c5684886, 0x3c5684887, 0x4c7884887, 0x3c5684888, 0x3d78ac888])) (.branch 0x3c56a1089 (.block [0x2b4484889, 0x405684889, 0x505684889, 0x3c5e84889, 0x3c6e84889, 0x4c7884889, 0x3c56a0889, 0x3d78ac889]) (.block [0x3c56a1089, 0x4378ad089, 0x4778ad089, 0x3c568488a, 0x4378ad08a, 0x3c568488b, 0x788488b, 0x4c788488b])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_1_valid : StatesLose 4 part4_1 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_1 (by decide +kernel)

def part4_2 : StateTable := (.branch 0x4c5684991 (.branch 0x3c568908e (.block [0x3c568488c, 0x3c6e8488c, 0x3c568488d, 0x3c62ad08d, 0x78ad08d, 0x2b448488e, 0x3c568488e, 0x568908e]) (.block [0x3c568908e, 0x78ad08e, 0x3c568488f, 0x50568488f, 0x3c5684890, 0x3c6e84890, 0x3c5684911, 0x2b4484991])) (.branch 0x3c5684b11 (.block [0x4c5684991, 0x505684991, 0x3c6e84991, 0x4c7884991, 0x3c5cac991, 0x3d78ac991, 0x3c5684a11, 0x3c5684a91]) (.block [0x3c5684b11, 0x3d78acb11, 0x5684b91, 0x325684b91, 0x3c5684b91, 0x3c5684c11, 0x2b4484c91, 0x495684c91])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_2_valid : StatesLose 4 part4_2 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_2 (by decide +kernel)

def part4_3 : StateTable := (.branch 0x3c5684f11 (.branch 0x3c5684d91 (.block [0x505684c91, 0x3c6284c91, 0x3c6e84c91, 0x4c7884c91, 0x3c62acc91, 0x3d78acc91, 0x3c5684d11, 0x4c7884d11]) (.block [0x3c5684d91, 0x3c5684e11, 0x3c5084e91, 0x3c5684e91, 0x7884e91, 0x4484f11, 0x2b4484f11, 0x3c4484f11])) (.branch 0x5689091 (.block [0x3c5684f11, 0x7884f11, 0x3c5684f91, 0x2b4485011, 0x3c5685011, 0x2b4889091, 0x2b4e89091, 0x2b5089091]) (.block [0x5689091, 0x305689091, 0x315689091, 0x325689091, 0x375689091, 0x3c5689091, 0x3d5689091, 0x435689091])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_3_valid : StatesLose 4 part4_3 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_3 (by decide +kernel)

def part4_4 : StateTable := (.branch 0x4c78a1091 (.branch 0x3c568d091 (.block [0x475689091, 0x4c5689091, 0x505689091, 0x565689091, 0x6e89091, 0x3c6e89091, 0x4c7889091, 0x9889091]) (.block [0x3c568d091, 0x5691091, 0x3c5691091, 0x3c5695091, 0x3c5699091, 0x3c569d091, 0x5056a1091, 0x3c6ea1091])) (.branch 0x3c60ad091 (.block [0x4c78a1091, 0x3c56a5091, 0x5056a5091, 0x3c56a9091, 0x3c58ad091, 0x3c5aad091, 0x3c5cad091, 0x3c5ead091]) (.block [0x3c60ad091, 0x5062ad091, 0x5064ad091, 0x3c66ad091, 0x3c68ad091, 0x3c6aad091, 0x3c6cad091, 0x3c6ead091])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_4_valid : StatesLose 4 part4_4 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_4 (by decide +kernel)

def part4_5 : StateTable := (.branch 0x4678ad091 (.branch 0x3d78ad091 (.block [0x506ead091, 0x3c70ad091, 0x3c72ad091, 0x3c74ad091, 0x76ad091, 0x3c76ad091, 0x3d76ad091, 0x78ad091]) (.block [0x3d78ad091, 0x3e78ad091, 0x3f78ad091, 0x4078ad091, 0x4178ad091, 0x4278ad091, 0x4478ad091, 0x4578ad091])) (.branch 0x4f78ad091 (.block [0x4678ad091, 0x4778ad091, 0x4878ad091, 0x4978ad091, 0x4a78ad091, 0x4b78ad091, 0x4d78ad091, 0x4e78ad091]) (.block [0x4f78ad091, 0x5178ad091, 0x5278ad091, 0x5378ad091, 0x5478ad091, 0x5578ad091, 0x5678ad091, 0x507aad091])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_5_valid : StatesLose 4 part4_5 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_5 (by decide +kernel)

def part4_6 : StateTable := (.branch 0x4c78c9091 (.branch 0x55a0ad091 (.block [0x7cad091, 0x80ad091, 0x4c86ad091, 0x5086ad091, 0x508ead091, 0x92ad091, 0x5098ad091, 0x54a0ad091]) (.block [0x55a0ad091, 0x78b1091, 0x78b5091, 0x78bd091, 0x3c64c5091, 0x3c6ec5091, 0x4c78c5091, 0x3c6ec9091])) (.branch 0x4778dd091 (.block [0x4c78c9091, 0x3c6ed9091, 0x3c70dd091, 0x78dd091, 0x3d78dd091, 0x4178dd091, 0x4378dd091, 0x4578dd091]) (.block [0x4778dd091, 0x4c78dd091, 0x5078dd091, 0x5678dd091, 0xa0dd091, 0x4c7af1091, 0x82f1091, 0x4c86f1091])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_6_valid : StatesLose 4 part4_6 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_6 (by decide +kernel)

def part4_7 : StateTable := (.branch 0xa0c5591 (.branch 0x78ad291 (.block [0x4c8ef1091, 0x5098f1091, 0x5298f1091, 0x5598f1091, 0x990d091, 0x3d78ad111, 0x7aad111, 0x78ad191]) (.block [0x78ad291, 0x3c62ad411, 0x3d78ad411, 0x5078ad411, 0xa0ad411, 0x78b9591, 0x3d78c5591, 0x5078c5591])) (.branch 0x437af1591 (.block [0xa0c5591, 0x3d78c9591, 0x3d78dd591, 0x3d78ed591, 0x7aed591, 0x7af1591, 0x3f7af1591, 0x427af1591]) (.block [0x437af1591, 0x477af1591, 0x4b7af1591, 0x4c7af1591, 0x507af1591, 0x567af1591, 0xa0f5591, 0x7af1b91])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_7_valid : StatesLose 4 part4_7 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_7 (by decide +kernel)

def part4_8 : StateTable := (.branch 0x8ead121 (.branch 0x4378ad099 (.block [0x98f5e11, 0x78ad092, 0x3c5684c13, 0x4378ad093, 0x4778ad093, 0x4378ad095, 0x78ad098, 0x3c5699099]) (.block [0x4378ad099, 0x4778ad099, 0x78ad09b, 0x4378ad09b, 0x4778ad09c, 0x4378ad121, 0x4778ad121, 0x86ad121])) (.branch 0x4378c95a1 (.block [0x8ead121, 0x78ad321, 0x3c64ad421, 0x4378ad421, 0x4778ad421, 0x4778ad521, 0x4378c55a1, 0x4778c55a1]) (.block [0x4378c95a1, 0x4778c95a1, 0x4378dd5a1, 0x4778dd5a1, 0x4778e95a1, 0x437af15a1, 0x477af15a1, 0x4786f15a1])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_8_valid : StatesLose 4 part4_8 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_8 (by decide +kernel)

def part4_9 : StateTable := (.branch 0x568ef15a1 (.block [0x4c86f15a1, 0x5086f15a1, 0x5286f15a1, 0x5486f15a1, 0x8ef15a1, 0x488ef15a1, 0x4a8ef15a1, 0x4c8ef15a1, 0x4e8ef15a1, 0x508ef15a1]) (.branch 0x8ef1ba1 (.block [0x568ef15a1, 0x94f15a1, 0x990d5a1, 0xa11d5a1, 0x86f1ba1]) (.block [0x8ef1ba1, 0x990de21, 0x991de21, 0x1321a1, 0x86f5e2b, 0x8ef5e2b])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part4_9_valid : StatesLose 4 part4_9 :=
  checked_table (leafOK 4) (leafOK_sound 4) part4_9 (by decide +kernel)

def layer4 : StateTable := (.branch 0x506ead091 (.branch 0x3c568488c (.branch 0x2b424c885 part4_0 part4_1) (.branch 0x505684c91 part4_2 (.branch 0x475689091 part4_3 part4_4))) (.branch 0x4c8ef1091 (.branch 0x7cad091 part4_5 part4_6) (.branch 0x98f5e11 part4_7 (.branch 0x4c86f15a1 part4_8 part4_9))))

theorem layer4_valid : StatesLose 4 layer4 := ⟨⟨⟨part4_0_valid, part4_1_valid⟩, ⟨part4_2_valid, ⟨part4_3_valid, part4_4_valid⟩⟩⟩, ⟨⟨part4_5_valid, part4_6_valid⟩, ⟨part4_7_valid, ⟨part4_8_valid, part4_9_valid⟩⟩⟩⟩

def part5_0 : StateTable := (.branch 0x3c6ead091 (.branch 0x3c5684c91 (.block [0x3c5684882, 0x3c5684883, 0x3c5684885, 0x3c5684889, 0x3c5684991]) (.block [0x3c5684c91, 0x5689091, 0x3c5689091, 0x3c56a1091, 0x3c62ad091, 0x3c64ad091])) (.branch 0xa0ad091 (.block [0x3c6ead091, 0x3d78ad091, 0x4378ad091, 0x4778ad091, 0x4c78ad091, 0x5078ad091]) (.block [0xa0ad091, 0x78dd091, 0x98f1091, 0x7af1591, 0x86f15a1, 0x8ef15a1])))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part5_0_valid : StatesLose 5 part5_0 :=
  checked_table (nodeOK 4 layer4) (nodeOK_sound 4 layer4 layer4_valid) part5_0 (by decide +kernel)

def layer5 : StateTable := part5_0

theorem layer5_valid : StatesLose 5 layer5 := part5_0_valid

def part6_0 : StateTable := (.block [0x78ad091])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem part6_0_valid : StatesLose 6 part6_0 :=
  checked_table (nodeOK 5 layer5) (nodeOK_sound 5 layer5 layer5_valid) part6_0 (by decide +kernel)

def layer6 : StateTable := part6_0

theorem layer6_valid : StatesLose 6 layer6 := part6_0_valid

def s6x0 : List W := decodeRow 0x78ad091

theorem b6x0 : loses 6 s6x0 := checked_member layer6 s6x0 layer6_valid (by decide +kernel)

end TwoLit1230

namespace TwoLit1230
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    C.size ≤ 6 ∧ Spec C) :=
  initialLoss [s6x0]
    (moreKids b6x0 (noKids 6))
    (by decide +kernel)


end TwoLit1230

end PEqualNP.Outside.L_meta_100251.Minor.Minor

namespace PEqualNP.Outside.L_meta_100251.Minor
theorem Minor : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 4, C.eval (List.ofFn fun a : Fin 4 => decide (a = i ∨ a = j)) = (1230 : ℕ).testBit (4 * min i.val j.val + max i.val j.val))) :=
  PEqualNP.Outside.L_meta_100251.Minor.Minor.TwoLit1230.lower

end PEqualNP.Outside.L_meta_100251.Minor

namespace PEqualNP.Outside.L_meta_100251.Minor
namespace BooleanPin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive Ref where
  | low | high | wire (i : Nat)
  deriving DecidableEq
open Ref

def rd (x : List Bool) : Ref → Bool
  | low => false
  | high => true
  | wire i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i low)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧ (g.op=.not → g.inputs.length ≤ 1)

def drop : GateOp → List Ref → Option Ref
  | .and, [] => some high
  | .or, [] => some low
  | .not, [] => some high
  | .and, [a] | .or, [a] => some a
  | .and, [low,_] | .and, [_,low] => some low
  | .and, [high,a] | .and, [a,high] => some a
  | .or, [high,_] | .or, [_,high] => some high
  | .or, [low,a] | .or, [a,low] => some a
  | .not, [low] => some high
  | .not, [high] => some low
  | _, _ => none

def index (lim : Nat) : Ref → Nat
  | wire i => i
  | _ => lim

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (index lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [wire lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, wire i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (wire i)) : wire i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j low=wire i) : wire i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=wire i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref)
    (h : drop op as=none) (ho : op=.and ∨ op=.or ∨ op=.not) (len : as.length≤2)
    (unary : op=.not → as.length≤1) :
    op.eval ((as.map (index x.length)).map (fun i => x.getD i false))=op.eval (as.map (rd x)) := by
  rcases as with _|⟨a,as⟩
  · rcases ho with rfl|rfl|rfl <;> rfl
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  · simp at len

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | low | high => rfl
  | wire i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) (ok : ∀ g∈gs,legal g) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    have tail : ∀ q∈gs,legal q := fun q h => ok q (List.mem_cons_of_mem _ h)
    obtain ⟨opok,sz,one⟩ := ok g (by simp)
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : wire i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va tail
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        rw [wired_sem x _ _ hd (by simpa using opok) (by simpa [args] using sz) (fun h => by simpa [args] using one h)]
      have mapped : (a++[wire x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[wire x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[wire x.length]) y va tail
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[wire lim]) (lim+1))

theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or ∨ op=.not)
    (sz : as.length≤2) (unary : op=.not → as.length≤1) (hz : low ∈ as) : ∃z, drop op as=some z := by
  rcases as with _|⟨a,as⟩
  · simp at hz
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  · simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p low=low)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : low ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz,one⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) (fun h => by simpa [args] using one h) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)


private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i low) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega



noncomputable def cleanGate (g : Gate) : Gate := by
  classical
  exact ⟨g.op,if g.op=.not then g.inputs.take 1 else g.inputs⟩
noncomputable def clean (C : Circuit) : Circuit := ⟨C.gates.map cleanGate,C.output⟩

theorem clean_eval (C : Circuit) (x : List Bool) : (clean C).eval x=C.eval x := by
  have go (gs : List Gate) (y : List Bool) : (gs.map cleanGate).foldl step y=gs.foldl step y := by
    induction gs generalizing y with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.foldl_cons,ih]
      have eq : step y (cleanGate g)=step y g := by
        by_cases h : g.op=.not
        · rcases g with ⟨op,ins⟩
          dsimp at h;subst op
          cases ins <;> simp [step,cleanGate,GateOp.eval]
        · simp [step,cleanGate,h]
      rw [eq]
  exact congrArg (fun z : List Bool => z.getD C.output false) (go C.gates x)

theorem clean_legal (C : Circuit) (h : FanInTwo C) : ∀g∈(clean C).gates,legal g := by
  intro g hg
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
  obtain ⟨hop,sz⟩:=h q hq
  by_cases hn : q.op=.not <;> simp [legal,cleanGate,hn,hop,sz]

def specialize (n : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w:=plan n a C.gates
  ⟨w.1,index (n+w.1.length) (w.2.getD C.output low)⟩

theorem output_value (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g) :
    C.eval (a.map (rd x)) =
      rd ((plan x.length a C.gates).1.foldl step x) ((plan x.length a C.gates).2.getD C.output low) := by
  change (C.gates.foldl step (a.map (rd x))).getD C.output false=_
  rw [plan_sound _ _ _ va hg,lookup_map]

theorem specialized_eval (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g)
    (hn : (plan x.length a C.gates).2.getD C.output low ≠ high) :
    (specialize x.length a C).eval x=C.eval (a.map (rd x)) := by
  rw [output_value C a x va hg]
  let b:=plan x.length a C.gates
  let y:=b.1.foldl step x
  have hy : y.length=x.length+b.1.length := wire_count _ _
  change y.getD (index (x.length+b.1.length) (b.2.getD C.output low)) false=rd y (b.2.getD C.output low)
  cases e : b.2.getD C.output low with
  | wire j => rfl
  | high => exact (hn e).elim
  | low => simp [index,rd,←hy,List.getD_eq_getElem?_getD]

def agreeOff (p : Nat) (x y : List Bool) := x.length=y.length ∧ ∀i,i≠p → x.getD i false=y.getD i false

private theorem step_agree {p} (g : Gate) (x y : List Bool) (h : agreeOff p x y) (skip : p∉g.inputs) :
    agreeOff p (step x g) (step y g) := by
  have same : g.inputs.map (fun i => x.getD i false)=g.inputs.map (fun i => y.getD i false) :=
    List.map_congr_left (fun i hi => h.2 i (fun e => skip (e ▸ hi)))
  refine ⟨by simp [step,h.1],?_⟩
  intro i hi
  by_cases hh : i<x.length
  · rw [step,step,List.getD_append _ _ _ _ hh,List.getD_append _ _ _ _ (h.1 ▸ hh)]
    exact h.2 i hi
  · simp only [step,same]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt hh),
      List.getElem?_append_right (show y.length ≤ i by have := h.1;omega),h.1]

private theorem hold_raw (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false=x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step];omega)]
    exact List.getD_append _ _ _ _ hp

theorem uses_pin (C : Circuit) (p : Nat) (x y z : List Bool)
    (h : agreeOff p x y) (ne : C.eval x≠C.eval y)
    (hz : p<z.length) (raw : C.eval z≠z.getD p false) : ∃g∈C.gates,p∈g.inputs := by
  by_contra! no
  have run (gs : List Gate) (a b : List Bool) (same : agreeOff p a b) (skip : ∀g∈gs,p∉g.inputs) :
      agreeOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs generalizing a b with
    | nil => exact same
    | cons g gs ih =>
      exact ih _ _ (step_agree _ _ _ same (skip g (by simp))) (fun q hq => skip q (by simp [hq]))
  by_cases hraw : C.output=p
  · apply raw
    change (C.gates.foldl step z).getD C.output false=_
    rw [hraw,hold_raw _ _ _ hz]
  · exact ne ((run C.gates x y h no).2 C.output hraw)

theorem shrink (C : Circuit) (hc : FanInTwo C) (n p : Nat) (a : List Ref)
    (va : valid a n) (hp : p<a.length) (pin : a.getD p low=low)
    (sensitive : ∃x y,agreeOff p x y ∧ C.eval x≠C.eval y)
    (other : ∃z,p<z.length ∧ C.eval z≠z.getD p false)
    (not_true : ∃x : List Bool,x.length=n ∧ C.eval (a.map (rd x))=false) :
    ∃D : Circuit,FanInTwo D ∧ D.size<C.size ∧ ∀x : List Bool,x.length=n → D.eval x=C.eval (a.map (rd x)) := by
  let E:=clean C
  have he : ∀z,E.eval z=C.eval z := clean_eval C
  have ge := clean_legal C hc
  obtain ⟨x,y,h,ne⟩:=sensitive
  obtain ⟨z,hz,raw⟩:=other
  have use:=uses_pin E p x y z h (by simpa only [he] using ne) hz (by simpa only [he] using raw)
  let D:=specialize n a E
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    have ok:=plan_legal E.gates a n ge g hg
    exact ⟨ok.1,ok.2.1⟩
  · have small := plan_strict E.gates a n p hp pin ge use
    simpa [D,specialize,E,clean,Circuit.size] using small
  · obtain ⟨w,hw,hv⟩:=not_true
    have entry := output_value E a w (hw ▸ va) ge
    rw [hw,he,hv] at entry
    have no : (plan n a E.gates).2.getD E.output low≠high := by
      intro eq;rw [eq] at entry;contradiction
    intro w hw
    have ans:=specialized_eval E a w (hw ▸ va) ge (by simpa only [hw] using no)
    simpa only [hw,he,D] using ans
end BooleanPin

namespace VertexFive
open BooleanPin BooleanPin.Ref PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample {n} (i j : Fin n) := List.ofFn (fun k : Fin n => decide (k=i ∨ k=j))
def G {n} (m : Nat) (i j : Fin n) := m.testBit (n*min i.val j.val+max i.val j.val)
def embed (i : Fin 4) : Fin 5 := [ (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5) ].getD i.val 0
def wires : List Ref := [low,wire 0,wire 1,wire 2,wire 3]
theorem project :
    ∀i j : Fin 4,wires.map (rd (sample i j))=sample (embed i) (embed j) ∧
      G 287647 (embed i) (embed j)=G 1230 i j := by decide +kernel
theorem sensitive : agreeOff 0 (sample (1:Fin 5) 1) (sample (1:Fin 5) 0) := by
  refine ⟨rfl,?_⟩
  intro i diff
  by_cases small : i<5
  · have he : ∀k : Fin 5,k.val≠0 → (sample (1:Fin 5) 1).getD k.val false=(sample (1:Fin 5) 0).getD k.val false := by decide +kernel
    exact he ⟨i,small⟩ diff
  · have l : (sample (1:Fin 5) 1).length ≤ i := by simp [sample];omega
    have r : (sample (1:Fin 5) 0).length ≤ i := by simp [sample];omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none l,List.getElem?_eq_none r]
theorem transfer (C : Circuit) (hc : FanInTwo C)
    (he : ∀i j : Fin 5,C.eval (sample i j)=G 287647 i j) :
    ∃D : Circuit, FanInTwo D ∧ D.size<C.size ∧ ∀i j : Fin 4,D.eval (sample i j)=G 1230 i j := by
  have good : valid wires 4 := by intro i hi;simp [wires] at hi;omega
  obtain ⟨D,hg,less,sim⟩:=shrink C hc 4 0 wires good (by decide) (by decide)
    ⟨sample (1:Fin 5) 1,sample (1:Fin 5) 0,sensitive,by rw [he,he];decide⟩
    ⟨sample (1:Fin 5) 2,by decide,by rw [he];decide⟩
    ⟨sample (0:Fin 4) 0,by decide,by rw [(project 0 0).1,he];decide⟩
  refine ⟨D,hg,less,?_⟩
  intro i j
  rw [sim _ (by simp [sample]),(project i j).1,he,(project i j).2]
end VertexFive
end PEqualNP.Outside.L_meta_100251.Minor

namespace PEqualNP.Outside.L_meta_100251
theorem Minor : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun v : Fin 5 => decide (v = i ∨ v = j)) = (287647 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hc, hs, he⟩
  obtain ⟨D, hd, hsize, table⟩ := PEqualNP.Outside.L_meta_100251.Minor.VertexFive.transfer C hc he
  exact PEqualNP.Outside.L_meta_100251.Minor.Minor ⟨D, hd, by omega, table⟩

end PEqualNP.Outside.L_meta_100251

namespace PEqualNP.Outside.L_meta_100251
namespace BooleanPin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive Ref where
  | low | high | wire (i : Nat)
  deriving DecidableEq
open Ref

def rd (x : List Bool) : Ref → Bool
  | low => false
  | high => true
  | wire i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i low)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧ (g.op=.not → g.inputs.length ≤ 1)

def drop : GateOp → List Ref → Option Ref
  | .and, [] => some high
  | .or, [] => some low
  | .not, [] => some high
  | .and, [a] | .or, [a] => some a
  | .and, [low,_] | .and, [_,low] => some low
  | .and, [high,a] | .and, [a,high] => some a
  | .or, [high,_] | .or, [_,high] => some high
  | .or, [low,a] | .or, [a,low] => some a
  | .not, [low] => some high
  | .not, [high] => some low
  | _, _ => none

def index (lim : Nat) : Ref → Nat
  | wire i => i
  | _ => lim

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (index lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [wire lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, wire i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (wire i)) : wire i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j low=wire i) : wire i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=wire i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref)
    (h : drop op as=none) (ho : op=.and ∨ op=.or ∨ op=.not) (len : as.length≤2)
    (unary : op=.not → as.length≤1) :
    op.eval ((as.map (index x.length)).map (fun i => x.getD i false))=op.eval (as.map (rd x)) := by
  rcases as with _|⟨a,as⟩
  · rcases ho with rfl|rfl|rfl <;> rfl
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  · simp at len

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | low | high => rfl
  | wire i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) (ok : ∀ g∈gs,legal g) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    have tail : ∀ q∈gs,legal q := fun q h => ok q (List.mem_cons_of_mem _ h)
    obtain ⟨opok,sz,one⟩ := ok g (by simp)
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : wire i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va tail
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        rw [wired_sem x _ _ hd (by simpa using opok) (by simpa [args] using sz) (fun h => by simpa [args] using one h)]
      have mapped : (a++[wire x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[wire x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[wire x.length]) y va tail
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[wire lim]) (lim+1))

theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or ∨ op=.not)
    (sz : as.length≤2) (unary : op=.not → as.length≤1) (hz : low ∈ as) : ∃z, drop op as=some z := by
  rcases as with _|⟨a,as⟩
  · simp at hz
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  · simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p low=low)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : low ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz,one⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) (fun h => by simpa [args] using one h) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)


private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i low) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega



noncomputable def cleanGate (g : Gate) : Gate := by
  classical
  exact ⟨g.op,if g.op=.not then g.inputs.take 1 else g.inputs⟩
noncomputable def clean (C : Circuit) : Circuit := ⟨C.gates.map cleanGate,C.output⟩

theorem clean_eval (C : Circuit) (x : List Bool) : (clean C).eval x=C.eval x := by
  have go (gs : List Gate) (y : List Bool) : (gs.map cleanGate).foldl step y=gs.foldl step y := by
    induction gs generalizing y with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.foldl_cons,ih]
      have eq : step y (cleanGate g)=step y g := by
        by_cases h : g.op=.not
        · rcases g with ⟨op,ins⟩
          dsimp at h;subst op
          cases ins <;> simp [step,cleanGate,GateOp.eval]
        · simp [step,cleanGate,h]
      rw [eq]
  exact congrArg (fun z : List Bool => z.getD C.output false) (go C.gates x)

theorem clean_legal (C : Circuit) (h : FanInTwo C) : ∀g∈(clean C).gates,legal g := by
  intro g hg
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
  obtain ⟨hop,sz⟩:=h q hq
  by_cases hn : q.op=.not <;> simp [legal,cleanGate,hn,hop,sz]

def specialize (n : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w:=plan n a C.gates
  ⟨w.1,index (n+w.1.length) (w.2.getD C.output low)⟩

theorem output_value (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g) :
    C.eval (a.map (rd x)) =
      rd ((plan x.length a C.gates).1.foldl step x) ((plan x.length a C.gates).2.getD C.output low) := by
  change (C.gates.foldl step (a.map (rd x))).getD C.output false=_
  rw [plan_sound _ _ _ va hg,lookup_map]

theorem specialized_eval (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g)
    (hn : (plan x.length a C.gates).2.getD C.output low ≠ high) :
    (specialize x.length a C).eval x=C.eval (a.map (rd x)) := by
  rw [output_value C a x va hg]
  let b:=plan x.length a C.gates
  let y:=b.1.foldl step x
  have hy : y.length=x.length+b.1.length := wire_count _ _
  change y.getD (index (x.length+b.1.length) (b.2.getD C.output low)) false=rd y (b.2.getD C.output low)
  cases e : b.2.getD C.output low with
  | wire j => rfl
  | high => exact (hn e).elim
  | low => simp [index,rd,←hy,List.getD_eq_getElem?_getD]

def agreeOff (p : Nat) (x y : List Bool) := x.length=y.length ∧ ∀i,i≠p → x.getD i false=y.getD i false

private theorem step_agree {p} (g : Gate) (x y : List Bool) (h : agreeOff p x y) (skip : p∉g.inputs) :
    agreeOff p (step x g) (step y g) := by
  have same : g.inputs.map (fun i => x.getD i false)=g.inputs.map (fun i => y.getD i false) :=
    List.map_congr_left (fun i hi => h.2 i (fun e => skip (e ▸ hi)))
  refine ⟨by simp [step,h.1],?_⟩
  intro i hi
  by_cases hh : i<x.length
  · rw [step,step,List.getD_append _ _ _ _ hh,List.getD_append _ _ _ _ (h.1 ▸ hh)]
    exact h.2 i hi
  · simp only [step,same]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt hh),
      List.getElem?_append_right (show y.length ≤ i by have := h.1;omega),h.1]

private theorem hold_raw (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false=x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step];omega)]
    exact List.getD_append _ _ _ _ hp

theorem uses_pin (C : Circuit) (p : Nat) (x y z : List Bool)
    (h : agreeOff p x y) (ne : C.eval x≠C.eval y)
    (hz : p<z.length) (raw : C.eval z≠z.getD p false) : ∃g∈C.gates,p∈g.inputs := by
  by_contra! no
  have run (gs : List Gate) (a b : List Bool) (same : agreeOff p a b) (skip : ∀g∈gs,p∉g.inputs) :
      agreeOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs generalizing a b with
    | nil => exact same
    | cons g gs ih =>
      exact ih _ _ (step_agree _ _ _ same (skip g (by simp))) (fun q hq => skip q (by simp [hq]))
  by_cases hraw : C.output=p
  · apply raw
    change (C.gates.foldl step z).getD C.output false=_
    rw [hraw,hold_raw _ _ _ hz]
  · exact ne ((run C.gates x y h no).2 C.output hraw)

theorem shrink (C : Circuit) (hc : FanInTwo C) (n p : Nat) (a : List Ref)
    (va : valid a n) (hp : p<a.length) (pin : a.getD p low=low)
    (sensitive : ∃x y,agreeOff p x y ∧ C.eval x≠C.eval y)
    (other : ∃z,p<z.length ∧ C.eval z≠z.getD p false)
    (not_true : ∃x : List Bool,x.length=n ∧ C.eval (a.map (rd x))=false) :
    ∃D : Circuit,FanInTwo D ∧ D.size<C.size ∧ ∀x : List Bool,x.length=n → D.eval x=C.eval (a.map (rd x)) := by
  let E:=clean C
  have he : ∀z,E.eval z=C.eval z := clean_eval C
  have ge := clean_legal C hc
  obtain ⟨x,y,h,ne⟩:=sensitive
  obtain ⟨z,hz,raw⟩:=other
  have use:=uses_pin E p x y z h (by simpa only [he] using ne) hz (by simpa only [he] using raw)
  let D:=specialize n a E
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    have ok:=plan_legal E.gates a n ge g hg
    exact ⟨ok.1,ok.2.1⟩
  · have small := plan_strict E.gates a n p hp pin ge use
    simpa [D,specialize,E,clean,Circuit.size] using small
  · obtain ⟨w,hw,hv⟩:=not_true
    have entry := output_value E a w (hw ▸ va) ge
    rw [hw,he,hv] at entry
    have no : (plan n a E.gates).2.getD E.output low≠high := by
      intro eq;rw [eq] at entry;contradiction
    intro w hw
    have ans:=specialized_eval E a w (hw ▸ va) ge (by simpa only [hw] using no)
    simpa only [hw,he,D] using ans
end BooleanPin

namespace VertexFive
open BooleanPin BooleanPin.Ref PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample {n} (i j : Fin n) := List.ofFn (fun k : Fin n => decide (k=i ∨ k=j))
def G {n} (m : Nat) (i j : Fin n) := m.testBit (n*min i.val j.val+max i.val j.val)
def embed (i : Fin 5) : Fin 6 := [ (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6) ].getD i.val 0
def wires : List Ref := [low,wire 0,wire 1,wire 2,wire 3,wire 4]
theorem project :
    ∀i j : Fin 5,wires.map (rd (sample i j))=sample (embed i) (embed j) ∧
      G 281251775 (embed i) (embed j)=G 287647 i j := by decide +kernel
theorem sensitive : agreeOff 0 (sample (2:Fin 6) 2) (sample (2:Fin 6) 0) := by
  refine ⟨rfl,?_⟩
  intro i diff
  by_cases small : i<6
  · have he : ∀k : Fin 6,k.val≠0 → (sample (2:Fin 6) 2).getD k.val false=(sample (2:Fin 6) 0).getD k.val false := by decide +kernel
    exact he ⟨i,small⟩ diff
  · have l : (sample (2:Fin 6) 2).length ≤ i := by simp [sample];omega
    have r : (sample (2:Fin 6) 0).length ≤ i := by simp [sample];omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none l,List.getElem?_eq_none r]
theorem transfer (C : Circuit) (hc : FanInTwo C)
    (he : ∀i j : Fin 6,C.eval (sample i j)=G 281251775 i j) :
    ∃D : Circuit, FanInTwo D ∧ D.size<C.size ∧ ∀i j : Fin 5,D.eval (sample i j)=G 287647 i j := by
  have good : valid wires 5 := by intro i hi;simp [wires] at hi;omega
  obtain ⟨D,hg,less,sim⟩:=shrink C hc 5 0 wires good (by decide) (by decide)
    ⟨sample (2:Fin 6) 2,sample (2:Fin 6) 0,sensitive,by rw [he,he];decide⟩
    ⟨sample (1:Fin 6) 1,by decide,by rw [he];decide⟩
    ⟨sample (1:Fin 5) 1,by decide,by rw [(project 1 1).1,he];decide⟩
  refine ⟨D,hg,less,?_⟩
  intro i j
  rw [sim _ (by simp [sample]),(project i j).1,he,(project i j).2]
end VertexFive
end PEqualNP.Outside.L_meta_100251

theorem PEqualNP.Outside.L_meta_100251 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281251775 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hc, hs, he⟩
  obtain ⟨D, hd, hsize, table⟩ := PEqualNP.Outside.L_meta_100251.VertexFive.transfer C hc he
  exact PEqualNP.Outside.L_meta_100251.Minor ⟨D, hd, by omega, table⟩
