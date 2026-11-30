import Mathlib.Tactic.Convert
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100212

namespace TwoLit4502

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

abbrev W := BitVec 108

def ops (x y : W) : List W := [x &&& y, x ||| y, ~~~x, ~~~y]

def sep (x : W) : BitVec 54 := ((x >>> 54) ^^^ x).setWidth 54

def cuts (ws : List W) : BitVec 54 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 54) ++ (0 : BitVec 54)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x1ffffffc06030180c0603, 0x7fffe00007fc180c06030180c, 0xff803fe00ff8006030180c06030, 0x7fc000000001a4d269349a4d2, 0x1ff0000351a8d46a351a8]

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

def differs (i : Fin 54) (w : W) : Prop :=
  w.getLsbD (54 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 54) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 54 + i.val < 108 := by omega
  have h₂ : i.val < 108 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (54 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (54 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 54, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 54) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 108 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 54)[j]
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
  z == 0 || z == BitVec.allOnes 108 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def possible (w : List W) (z : W) : Bool :=
  oldPossible w z || w.any (fun a => z == ~~~a)

private def bit (k : Fin 108) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 108) :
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
    · exact ⟨BitVec.allOnes 108, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]⟩
    · exact ⟨BitVec.allOnes 108, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 108 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 108 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 108 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 108 ∨ t ∈ available ∨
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
    z = 0 ∨ z = BitVec.allOnes 108 ∨ z ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 108) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 108 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u v : Fin 5) : Bool := (4502 : ℕ).testBit (5 * min u.val v.val + max u.val v.val)

def input (i j : Fin 5) := List.ofFn fun k : Fin 5 => decide (k=i ∨ k=j)

def Spec (C : Circuit) := ∀ i j, C.eval (input i j)=A i j

def posL : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 2)]

def negL : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 3), (1, 1), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]

def samp (k : Fin 108) : Fin 5 × Fin 5 :=
  if k.val < 54 then negL.getD (k.val % 9) (0, 0) else posL.getD ((k.val - 54) / 9) (0, 0)

theorem input_rows : ∀ k : Fin 108,
    rawInputs.map (bit k) = input (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 108, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : Spec C) (k : Fin 108) :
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

end TwoLit4502

namespace TwoLit4502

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

end TwoLit4502

namespace TwoLit4502

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 7 w)
    (hcov : inputs.sublists.all (fun w => decide (8 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧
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
  have hlive : live basicOps goal 7 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (8 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end TwoLit4502

namespace TwoLit4502
def w2 : W := 0x7fc0000000000000
def w4 : W := 0xff8000000000000000
def w8 : W := 0x402010080402
def w16 : W := 0x1ff000000000000000000
def w31 : W := 0x1ffffffc06030180c0603
def w64 : W := 0x3fe00000000000000000000
def w128 : W := 0x7fc0000000000000000000000
def w256 : W := 0x1008040201008
def w482 : W := 0x7fffe00007fc180c06030180c
def w511 : W := 0x7ffffffffffc1e0f0783c1e0f
def w1024 : W := 0x2010080402010
def w2048 : W := 0x4020100804020
def w3652 : W := 0xff803fe00ff8006030180c06030
def w3679 : W := 0xff803ffffffffc6633198cc6633
def w4070 : W := 0xffffffe00ffffc783c1e0f0783c
def w5871 : W := 0xffffffe00ffffcae572b95cae57
def w8192 : W := 0x10080402010080
def w13448 : W := 0x7fc000000001a4d269349a4d2
def w13471 : W := 0x7fc01ffffffda6d369b4da6d3
def w13802 : W := 0x7fffe00007fdbcde6f379bcde
def w16076 : W := 0xffffffe00ff801e4f2793c9e4f2
def w19319 : W := 0xff803ffffffffe5b2d96cb65b2d
def w26896 : W := 0x1ff0000351a8d46a351a8
def w26911 : W := 0x1fffffff57abd5eaf57ab
def w27122 : W := 0x7ffffff007ff59acd66b359ac
def w28500 : W := 0xff803ffffff80371b8dc6e371b8
def w29115 : W := 0x7fc01ff007ff9fcfe7f3f9fcf
def w32152 : W := 0x7fc01ff00003f5fafd7ebf5fa
def w32285 : W := 0xff80001ffff803e7f3f9fcfe7f3
def w32736 : W := 0xffffffe0000003f9fcfe7f3f9fc
def s6x0 : List W := [w16, w26896, w31, w13448, w482, w3652]
def s6x1 : List W := [w26896, w31, w26911, w13448, w482, w3652]
def s6x2 : List W := [w31, w13448, w482, w3652, w5871]
def s6x3 : List W := [w26896, w31, w13448, w482, w3652, w5871]
def s6x4 : List W := [w26896, w13448, w482, w3652, w32736]
def s6x5 : List W := [w26896, w31, w13448, w482, w3652, w32736]
def s6x6 : List W := [w8192, w26896, w31, w13448, w482, w3652]
def s6x7 : List W := [w26896, w31, w32152, w482, w3652]
def s6x8 : List W := [w31, w13448, w32152, w482, w3652]
def s6x9 : List W := [w26896, w31, w13448, w32152, w482, w3652]
def s6x10 : List W := [w26896, w31, w482, w3652, w19319]
def s6x11 : List W := [w26896, w31, w13448, w482, w3652, w19319]
def s6x12 : List W := [w256, w26896, w31, w13448, w482, w3652]
def s6x13 : List W := [w26896, w31, w13448, w27122, w3652]
def s6x14 : List W := [w31, w13448, w482, w27122, w3652]
def s6x15 : List W := [w26896, w31, w13448, w482, w27122, w3652]
def s6x16 : List W := [w26896, w31, w13448, w32285, w3652]
def s6x17 : List W := [w26896, w31, w13448, w482, w32285, w3652]
def s6x18 : List W := [w2048, w26896, w31, w13448, w482, w3652]
def s6x19 : List W := [w26896, w31, w13448, w482, w28500]
def s6x20 : List W := [w26896, w31, w13448, w482, w3652, w28500]
def s6x21 : List W := [w26896, w31, w13448, w29115, w482]
def s6x22 : List W := [w26896, w31, w13448, w29115, w482, w3652]
def s6x23 : List W := [w8, w26896, w31, w13448, w482, w3652]
def s6x24 : List W := [w26896, w31, w13471, w482, w3652]
def s6x25 : List W := [w26896, w13448, w13471, w482, w3652]
def s6x26 : List W := [w26896, w31, w13448, w13471, w482, w3652]
def s6x27 : List W := [w2, w26896, w31, w13448, w482, w3652]
def s6x28 : List W := [w26896, w31, w13448, w482, w511, w3652]
def s6x29 : List W := [w4, w26896, w31, w13448, w482, w3652]
def s6x30 : List W := [w26896, w13448, w482, w3652, w3679]
def s6x31 : List W := [w26896, w31, w13448, w482, w3652, w3679]
def s6x32 : List W := [w26896, w31, w128, w13448, w482, w3652]
def s6x33 : List W := [w26896, w31, w13448, w482, w13802, w3652]
def s6x34 : List W := [w1024, w26896, w31, w13448, w482, w3652]
def s6x35 : List W := [w26896, w31, w13448, w482, w16076]
def s6x36 : List W := [w26896, w31, w13448, w482, w3652, w16076]
def s6x37 : List W := [w26896, w31, w64, w13448, w482, w3652]
def s6x38 : List W := [w26896, w31, w13448, w3652, w4070]
def s6x39 : List W := [w26896, w31, w13448, w482, w3652, w4070]
def s7x0 : List W := [w26896, w31, w13448, w482, w3652]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  leaf 6 s6x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  leaf 6 s6x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  leaf 6 s6x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  leaf 6 s6x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  leaf 6 s6x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  leaf 6 s6x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  leaf 6 s6x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  leaf 6 s6x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  leaf 6 s6x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  leaf 6 s6x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  leaf 6 s6x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  leaf 6 s6x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  leaf 6 s6x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  leaf 6 s6x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  leaf 6 s6x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  leaf 6 s6x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  leaf 6 s6x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  leaf 6 s6x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  leaf 6 s6x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  leaf 6 s6x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  leaf 6 s6x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  leaf 6 s6x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  leaf 6 s6x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  leaf 6 s6x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  leaf 6 s6x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  leaf 6 s6x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  leaf 6 s6x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  leaf 6 s6x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  leaf 6 s6x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  leaf 6 s6x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  leaf 6 s6x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  leaf 6 s6x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  leaf 6 s6x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  leaf 6 s6x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  leaf 6 s6x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  leaf 6 s6x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  leaf 6 s6x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  leaf 6 s6x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  leaf 6 s6x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  leaf 6 s6x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5, s6x6, s6x7, s6x8, s6x9, s6x10, s6x11, s6x12, s6x13, s6x14, s6x15, s6x16, s6x17, s6x18, s6x19, s6x20, s6x21, s6x22, s6x23, s6x24, s6x25, s6x26, s6x27, s6x28, s6x29, s6x30, s6x31, s6x32, s6x33, s6x34, s6x35, s6x36, s6x37, s6x38, s6x39]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (moreKids b6x8 (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (moreKids b6x25 (moreKids b6x26 (moreKids b6x27 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (moreKids b6x34 (moreKids b6x35 (moreKids b6x36 (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (noKids 6)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end TwoLit4502

namespace TwoLit4502
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    C.size ≤ 7 ∧ Spec C) :=
  initialLoss [s7x0]
    (moreKids b7x0 (noKids 7))
    (by decide +kernel)


end TwoLit4502

end PEqualNP.Outside.L_meta_100212

theorem PEqualNP.Outside.L_meta_100212 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4502 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) :=
  PEqualNP.Outside.L_meta_100212.TwoLit4502.lower
