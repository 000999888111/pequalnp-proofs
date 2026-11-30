import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100257

namespace Size236921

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

abbrev W := BitVec 192

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 96 := ((x >>> 96) &&& ~~~x).setWidth 96

def cuts (ws : List W) : BitVec 96 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 96) ++ (0 : BitVec 96)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffff030303030303030303030303, 0xffffff0000000c0c0c0c0c0c0c0c0c0c0c0c, 0xffffff000000000000303030303030303030303030, 0xffffff000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0, 0xff0000ff0000ff0000ff000000000000000000000000, 0xff0000ff0000ff00000000010101010101010101010101, 0xff0000ff0000000000000000060606060606060606060606, 0xff000000ff00505050505050505050505050, 0xff0000a8a8a8a8a8a8a8a8a8a8a8a8]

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

def differs (i : Fin 96) (w : W) : Prop :=
  w.getLsbD (96 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 96) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 96 + i.val < 192 := by omega
  have h₂ : i.val < 192 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (96 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (96 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 96, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 96) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 192 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 96)[j]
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
  z == 0 || z == BitVec.allOnes 192 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 192) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 192) :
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

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, oldPossible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 192, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [oldPossible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, oldAtom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (oldPair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (oldPair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩


def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 192 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 192 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 192 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 192 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 192) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 192 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classifyOld hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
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

def A (u : Fin 4) (v : Fin 5) : Bool := (236921 : ℕ).testBit (5*u.val + v.val)
def posL : List (Fin 4 × Fin 5) := [(0, 0), (0, 3), (0, 4), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
def negL : List (Fin 4 × Fin 5) := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4)]
def samp (k : Fin 192) : Fin 4 × Fin 5 :=
  if k.val < 96 then negL.getD (k.val % 8) (0,0) else posL.getD ((k.val-96)/8) (0,0)
theorem input_rows : ∀ k : Fin 192,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 192, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 192) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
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

end Size236921

namespace Size236921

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

end Size236921

namespace Size236921

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 9 w)
    (hcov : inputs.sublists.all (fun w => decide (10 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 5) => (236921 : ℕ).testBit (5 * u.val + v.val)) C) := by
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
  have hlive : live basicOps goal 9 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (10 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end Size236921

namespace Size236921
def w16 : W := 0xff0000000000000000000000000000
def w24 : W := 0xffff00000000000000000000000000
def w31 : W := 0xffffff030303030303030303030303
def w992 : W := 0xffffff0000000c0c0c0c0c0c0c0c0c0c0c0c
def w1008 : W := 0xffffffff00000c0c0c0c0c0c0c0c0c0c0c0c
def w31744 : W := 0xffffff000000000000303030303030303030303030
def w31760 : W := 0xffffff000000ff0000303030303030303030303030
def w33825 : W := 0xff0000ff0000ff0000ff000000000000000000000000
def w33841 : W := 0xff0000ff0000ffff00ff000000000000000000000000
def w33849 : W := 0xff0000ff0000ffffffff000000000000000000000000
def w33855 : W := 0xff0000ff0000ffffffff030303030303030303030303
def w34785 : W := 0xff0000ffffffff0000ff0c0c0c0c0c0c0c0c0c0c0c0c
def w64545 : W := 0xffffffff0000ff0000ff303030303030303030303030
def w67650 : W := 0xff0000ff0000ff00000000010101010101010101010101
def w67679 : W := 0xff0000ff0000ff00ffffff030303030303030303030303
def w101475 : W := 0xffff00ffff00ffff0000ff010101010101010101010101
def w101503 : W := 0xffff00ffff00ffffffffff030303030303030303030303
def w135168 : W := 0xff0000ff0000000000000000000000000000000000000000
def w135199 : W := 0xff0000ff0000000000ffffff030303030303030303030303
def w135300 : W := 0xff0000ff0000000000000000060606060606060606060606
def w135327 : W := 0xff0000ff0000000000ffffff070707070707070707070707
def w136160 : W := 0xff0000ff0000ffffff0000000c0c0c0c0c0c0c0c0c0c0c0c
def w136164 : W := 0xff0000ff0000ffffff0000000e0e0e0e0e0e0e0e0e0e0e0e
def w168993 : W := 0xff00ffff00ff0000ff0000ff000000000000000000000000
def w169125 : W := 0xff00ffff00ff0000ff0000ff060606060606060606060606
def w169151 : W := 0xff00ffff00ff0000ffffffff070707070707070707070707
def w169957 : W := 0xff00ffff00ffffffff0000ff0e0e0e0e0e0e0e0e0e0e0e0e
def w202752 : W := 0xffff00ffff00000000000000000000000000000000000000
def w202818 : W := 0xffff00ffff0000ff00000000010101010101010101010101
def w202847 : W := 0xffff00ffff0000ff00ffffff030303030303030303030303
def w202950 : W := 0xffff00ffff0000ff00000000070707070707070707070707
def w202975 : W := 0xffff00ffff0000ff00ffffff070707070707070707070707
def w236577 : W := 0xffffffffffff0000ff0000ff000000000000000000000000
def w270600 : W := 0xff000000ff00505050505050505050505050
def w270616 : W := 0xff0000ffff00505050505050505050505050
def w294152 : W := 0xffffffff000000ff00707070707070707070707070
def w294168 : W := 0xffffffff0000ffff00707070707070707070707070
def w304425 : W := 0xff0000ffff00ff00ffff505050505050505050505050
def w326953 : W := 0xffffffffff00ff00ffff707070707070707070707070
def w541200 : W := 0xff0000a8a8a8a8a8a8a8a8a8a8a8a8
def w541680 : W := 0xffffffff0000acacacacacacacacacacacac
def w556560 : W := 0xffffff000000ff0000b8b8b8b8b8b8b8b8b8b8b8b8
def w575025 : W := 0xff0000ff0000ffff00ffa8a8a8a8a8a8a8a8a8a8a8a8
def w575473 : W := 0xff0000ffffffffff00ffacacacacacacacacacacacac
def w589361 : W := 0xffffffff0000ffff00ffb8b8b8b8b8b8b8b8b8b8b8b8
def w811800 : W := 0xff0000ffff00f8f8f8f8f8f8f8f8f8f8f8f8
def w818968 : W := 0xffffffff0000ffff00f8f8f8f8f8f8f8f8f8f8f8f8
def w1015808 : W := 0xffffff000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0
def w1015824 : W := 0xffffff000000000000ff0000c0c0c0c0c0c0c0c0c0c0c0c0
def w1016865 : W := 0xffffff0000ff0000ff0000ffc0c0c0c0c0c0c0c0c0c0c0c0
def w1024264 : W := 0xffffff000000ff000000ff00d0d0d0d0d0d0d0d0d0d0d0d0
def w1024280 : W := 0xffffff000000ff0000ffff00d0d0d0d0d0d0d0d0d0d0d0d0
def w1025321 : W := 0xffffff0000ffff00ff00ffffd0d0d0d0d0d0d0d0d0d0d0d0
def w1032720 : W := 0xffffff000000000000ff0000e8e8e8e8e8e8e8e8e8e8e8e8
def w1033777 : W := 0xffffff0000ff0000ffff00ffe8e8e8e8e8e8e8e8e8e8e8e8
def w1041176 : W := 0xffffff000000ff0000ffff00f8f8f8f8f8f8f8f8f8f8f8f8
def w1047552 : W := 0xffffffffffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0
def w1047568 : W := 0xffffffffffff000000ff0000f0f0f0f0f0f0f0f0f0f0f0f0
def w1047585 : W := 0xffffffffffff0000ff0000fff0f0f0f0f0f0f0f0f0f0f0f0
def w1047816 : W := 0xffffffffffffff000000ff00f0f0f0f0f0f0f0f0f0f0f0f0
def w1047832 : W := 0xffffffffffffff0000ffff00f0f0f0f0f0f0f0f0f0f0f0f0
def w1047849 : W := 0xffffffffffffff00ff00fffff0f0f0f0f0f0f0f0f0f0f0f0
def w1048080 : W := 0xffffffffffff000000ff0000f8f8f8f8f8f8f8f8f8f8f8f8
def w1048113 : W := 0xffffffffffff0000ffff00fff8f8f8f8f8f8f8f8f8f8f8f8
def w1048344 : W := 0xffffffffffffff0000ffff00f8f8f8f8f8f8f8f8f8f8f8f8
def s5x0 : List W := [w992, w294168, w33825, w67679, w135300, w1015808]
def s5x1 : List W := [w992, w31744, w33825, w67679, w135300, w1024280]
def s5x2 : List W := [w270616, w992, w33825, w67679, w135300, w1047552]
def s5x3 : List W := [w992, w294168, w33825, w67650, w135327, w1015808]
def s5x4 : List W := [w992, w31744, w33825, w67650, w135327, w1024280]
def s5x5 : List W := [w270616, w992, w33825, w67650, w135327, w1047552]
def s5x6 : List W := [w31, w294168, w33825, w67650, w136164, w1015808]
def s5x7 : List W := [w31, w992, w33825, w67650, w135300, w1047832]
def s5x8 : List W := [w31, w31744, w33825, w67650, w136164, w1024280]
def s5x9 : List W := [w31, w270616, w33825, w67650, w136164, w1047552]
def s5x10 : List W := [w1008, w294152, w33825, w67679, w135300, w1015808]
def s5x11 : List W := [w1008, w31744, w33825, w67679, w135300, w1024264]
def s5x12 : List W := [w270600, w1008, w33825, w67679, w135300, w1047552]
def s5x13 : List W := [w31, w1008, w33825, w67650, w135300, w1047816]
def s5x14 : List W := [w992, w31760, w33825, w67679, w135300, w1024264]
def s5x15 : List W := [w270600, w992, w33825, w67679, w135300, w1047568]
def s5x16 : List W := [w992, w31760, w33825, w67650, w135327, w1024264]
def s5x17 : List W := [w270600, w992, w33825, w67650, w135327, w1047568]
def s5x18 : List W := [w31, w31760, w33825, w67650, w136164, w1024264]
def s5x19 : List W := [w31, w270600, w33825, w67650, w136164, w1047568]
def s5x20 : List W := [w992, w294152, w33841, w67679, w135300, w1015808]
def s5x21 : List W := [w992, w31744, w33841, w67679, w135300, w1024264]
def s5x22 : List W := [w270600, w992, w33841, w67679, w135300, w1047552]
def s5x23 : List W := [w992, w294152, w33841, w67650, w135327, w1015808]
def s5x24 : List W := [w992, w31744, w33841, w67650, w135327, w1024264]
def s5x25 : List W := [w270600, w992, w33841, w67650, w135327, w1047552]
def s5x26 : List W := [w31, w294152, w33841, w67650, w136164, w1015808]
def s5x27 : List W := [w31, w992, w33841, w67650, w135300, w1047816]
def s5x28 : List W := [w31, w31744, w33841, w67650, w136164, w1024264]
def s5x29 : List W := [w31, w270600, w33841, w67650, w136164, w1047552]
def s5x30 : List W := [w992, w294152, w33825, w67679, w135300, w1015824]
def s5x31 : List W := [w992, w294152, w33825, w67650, w135327, w1015824]
def s5x32 : List W := [w31, w294152, w33825, w67650, w136164, w1015824]
def s5x33 : List W := [w16, w992, w33825, w67679, w135300, w1047816]
def s5x34 : List W := [w16, w992, w33825, w67650, w135327, w1047816]
def s5x35 : List W := [w16, w31, w33825, w67650, w136164, w1047816]
def s5x36 : List W := [w992, w294152, w33849, w67650, w135300, w1015808]
def s5x37 : List W := [w992, w31744, w33849, w67650, w135300, w1024264]
def s5x38 : List W := [w270600, w31744, w33849, w67650, w136164, w1015808]
def s5x39 : List W := [w270600, w992, w33849, w67650, w135300, w1047552]
def s5x40 : List W := [w24, w294152, w33825, w67650, w136164, w1015808]
def s5x41 : List W := [w24, w992, w33825, w67650, w135300, w1047816]
def s5x42 : List W := [w24, w31744, w33825, w67650, w136164, w1024264]
def s5x43 : List W := [w24, w270600, w33825, w67650, w136164, w1047552]
def s5x44 : List W := [w992, w294152, w33825, w67679, w135300, w1041176]
def s5x45 : List W := [w811800, w992, w33825, w67679, w135300, w1047816]
def s5x46 : List W := [w992, w818968, w33825, w67679, w135300, w1024264]
def s5x47 : List W := [w270600, w992, w33825, w67679, w135300, w1048344]
def s5x48 : List W := [w992, w294152, w33825, w67650, w135327, w1041176]
def s5x49 : List W := [w811800, w992, w33825, w67650, w135327, w1047816]
def s5x50 : List W := [w992, w818968, w33825, w67650, w135327, w1024264]
def s5x51 : List W := [w270600, w992, w33825, w67650, w135327, w1048344]
def s5x52 : List W := [w31, w811800, w33825, w67650, w136164, w1047816]
def s5x53 : List W := [w541680, w33855, w304425, w67650, w135300, w1047552]
def s5x54 : List W := [w541680, w31744, w304425, w101503, w135300, w1015808]
def s5x55 : List W := [w270600, w33855, w575473, w67650, w135300, w1047552]
def s5x56 : List W := [w270600, w31744, w575473, w101503, w135300, w1015808]
def s5x57 : List W := [w270600, w541680, w64545, w101503, w135300, w1015808]
def s5x58 : List W := [w270600, w541680, w33855, w67650, w135300, w1047585]
def s5x59 : List W := [w270600, w541680, w33825, w101503, w135300, w1047552]
def s5x60 : List W := [w270600, w541680, w31744, w101503, w135300, w1016865]
def s5x61 : List W := [w541680, w294152, w33825, w67679, w135300, w1024264]
def s5x62 : List W := [w270600, w541680, w33825, w67679, w135300, w1047816]
def s5x63 : List W := [w31744, w304425, w575473, w67679, w135300, w1015808]
def s5x64 : List W := [w541680, w33825, w304425, w67679, w135300, w1047552]
def s5x65 : List W := [w541680, w31744, w304425, w67679, w169125, w1015808]
def s5x66 : List W := [w270600, w33825, w575473, w67679, w135300, w1047552]
def s5x67 : List W := [w270600, w541680, w64545, w67679, w169125, w1015808]
def s5x68 : List W := [w270600, w541680, w64545, w67679, w135300, w1016865]
def s5x69 : List W := [w270600, w541680, w33825, w67679, w135300, w1047585]
def s5x70 : List W := [w270600, w541680, w33825, w67679, w169125, w1047552]
def s5x71 : List W := [w270600, w541680, w33825, w67679, w202975, w1047552]
def s5x72 : List W := [w270600, w541680, w33825, w67679, w135168, w1047552]
def s5x73 : List W := [w270600, w541680, w31744, w67679, w169125, w1016865]
def s5x74 : List W := [w270600, w541680, w33825, w67679, w135327, w1047552]
def s5x75 : List W := [w270600, w541680, w33825, w67679, w202950, w1047552]
def s5x76 : List W := [w31, w304425, w575473, w67650, w135300, w1047552]
def s5x77 : List W := [w31, w541680, w304425, w101475, w135300, w1047552]
def s5x78 : List W := [w31, w541680, w304425, w67650, w169125, w1047552]
def s5x79 : List W := [w31, w270600, w575473, w101475, w135300, w1047552]
def s5x80 : List W := [w31, w270600, w541680, w101475, w135300, w1047585]
def s5x81 : List W := [w31, w270600, w541680, w67650, w169125, w1047585]
def s5x82 : List W := [w31, w270600, w541680, w101475, w169125, w1047552]
def s5x83 : List W := [w31, w270600, w541680, w33825, w67650, w202752]
def s5x84 : List W := [w270600, w541680, w33825, w67650, w135199, w1047552]
def s5x85 : List W := [w31, w270600, w541680, w67650, w168993, w1047552]
def s5x86 : List W := [w31, w270600, w541680, w33825, w202818, w1047552]
def s5x87 : List W := [w270600, w541680, w33825, w67679, w135300, w1048080]
def s5x88 : List W := [w270600, w541680, w33825, w67650, w135327, w1048080]
def s5x89 : List W := [w541680, w294152, w33825, w67679, w136164, w1015808]
def s5x90 : List W := [w992, w541680, w33825, w67679, w135300, w1047816]
def s5x91 : List W := [w541680, w31744, w33825, w67679, w136164, w1024264]
def s5x92 : List W := [w270600, w541680, w33825, w67679, w136164, w1047552]
def s5x93 : List W := [w31, w541680, w33825, w67650, w136164, w1047816]
def s5x94 : List W := [w992, w33855, w304425, w67650, w135300, w1048080]
def s5x95 : List W := [w992, w556560, w304425, w101503, w135300, w1015808]
def s5x96 : List W := [w992, w556560, w304425, w67650, w169151, w1015808]
def s5x97 : List W := [w992, w556560, w33855, w67650, w135300, w1025321]
def s5x98 : List W := [w556560, w33855, w34785, w67650, w135300, w1024264]
def s5x99 : List W := [w992, w33855, w589361, w67650, w135300, w1024264]
def s5x100 : List W := [w992, w556560, w33825, w101503, w135300, w1024264]
def s5x101 : List W := [w992, w556560, w33825, w67650, w169151, w1024264]
def s5x102 : List W := [w270600, w33855, w34785, w67650, w135300, w1048080]
def s5x103 : List W := [w270600, w556560, w34785, w101503, w135300, w1015808]
def s5x104 : List W := [w270600, w992, w589361, w101503, w135300, w1015808]
def s5x105 : List W := [w270600, w992, w589361, w67650, w169151, w1015808]
def s5x106 : List W := [w270600, w992, w33855, w67650, w135300, w1048113]
def s5x107 : List W := [w270600, w992, w33825, w101503, w135300, w1048080]
def s5x108 : List W := [w270600, w992, w33825, w67650, w169151, w1048080]
def s5x109 : List W := [w270600, w992, w556560, w101503, w135300, w1016865]
def s5x110 : List W := [w270600, w992, w556560, w67650, w169151, w1016865]
def s5x111 : List W := [w556560, w304425, w34785, w67679, w135300, w1015808]
def s5x112 : List W := [w992, w33825, w304425, w67679, w135300, w1048080]
def s5x113 : List W := [w992, w556560, w304425, w67679, w169125, w1015808]
def s5x114 : List W := [w992, w556560, w33825, w67679, w135300, w1025321]
def s5x115 : List W := [w556560, w33825, w34785, w67679, w135300, w1024264]
def s5x116 : List W := [w992, w33825, w589361, w67679, w135300, w1024264]
def s5x117 : List W := [w992, w33825, w67679, w135300, w1024264, w1048344]
def s5x118 : List W := [w992, w556560, w33825, w67679, w169125, w1024264]
def s5x119 : List W := [w992, w556560, w33825, w67679, w202975, w1024264]
def s5x120 : List W := [w992, w33825, w67679, w135300, w1024264, w1048080]
def s5x121 : List W := [w270600, w33825, w34785, w67679, w135300, w1048080]
def s5x122 : List W := [w270600, w556560, w34785, w67679, w135300, w1016865]
def s5x123 : List W := [w270600, w992, w589361, w67679, w169125, w1015808]
def s5x124 : List W := [w270600, w992, w33825, w67679, w135300, w1048113]
def s5x125 : List W := [w270600, w992, w33825, w67679, w169125, w1048080]
def s5x126 : List W := [w270600, w992, w33825, w67679, w202975, w1048080]
def s5x127 : List W := [w270600, w992, w33825, w67679, w135168, w1048080]
def s5x128 : List W := [w270600, w992, w556560, w67679, w169125, w1016865]
def s5x129 : List W := [w992, w556560, w33825, w67679, w135327, w1024264]
def s5x130 : List W := [w270600, w992, w33825, w67679, w135327, w1048080]
def s5x131 : List W := [w992, w556560, w33825, w67679, w202950, w1024264]
def s5x132 : List W := [w992, w556560, w33825, w67650, w202975, w1024264]
def s5x133 : List W := [w270600, w992, w33825, w67679, w202950, w1048080]
def s5x134 : List W := [w270600, w992, w33825, w67650, w202975, w1048080]
def s5x135 : List W := [w556560, w304425, w34785, w67650, w135327, w1015808]
def s5x136 : List W := [w992, w33825, w304425, w67650, w135327, w1048080]
def s5x137 : List W := [w992, w556560, w304425, w101475, w135327, w1015808]
def s5x138 : List W := [w992, w556560, w33825, w67650, w135327, w1025321]
def s5x139 : List W := [w556560, w33825, w34785, w67650, w135327, w1024264]
def s5x140 : List W := [w992, w33825, w589361, w67650, w135327, w1024264]
def s5x141 : List W := [w992, w33825, w67650, w135327, w1024264, w1048344]
def s5x142 : List W := [w992, w556560, w33825, w101475, w135327, w1024264]
def s5x143 : List W := [w992, w33825, w67650, w135327, w1024264, w1048080]
def s5x144 : List W := [w270600, w33825, w34785, w67650, w135327, w1048080]
def s5x145 : List W := [w270600, w556560, w34785, w101475, w135327, w1015808]
def s5x146 : List W := [w270600, w556560, w34785, w67650, w135327, w1016865]
def s5x147 : List W := [w270600, w992, w589361, w101475, w135327, w1015808]
def s5x148 : List W := [w270600, w992, w33825, w67650, w135327, w1048113]
def s5x149 : List W := [w270600, w992, w33825, w101475, w135327, w1048080]
def s5x150 : List W := [w270600, w992, w556560, w101475, w135327, w1016865]
def s5x151 : List W := [w556560, w33825, w67650, w135327, w136164, w1024264]
def s5x152 : List W := [w270600, w33825, w67650, w135327, w136164, w1048080]
def s5x153 : List W := [w31, w304425, w34785, w67650, w135300, w1048080]
def s5x154 : List W := [w31, w556560, w34785, w67650, w135300, w1025321]
def s5x155 : List W := [w31, w992, w304425, w101475, w135300, w1048080]
def s5x156 : List W := [w31, w992, w304425, w67650, w169125, w1048080]
def s5x157 : List W := [w31, w992, w556560, w101475, w135300, w1025321]
def s5x158 : List W := [w31, w992, w556560, w67650, w169125, w1025321]
def s5x159 : List W := [w31, w556560, w34785, w101475, w135300, w1024264]
def s5x160 : List W := [w31, w992, w589361, w101475, w135300, w1024264]
def s5x161 : List W := [w31, w992, w589361, w67650, w169125, w1024264]
def s5x162 : List W := [w31, w992, w556560, w101475, w169125, w1024264]
def s5x163 : List W := [w31, w270600, w34785, w101475, w135300, w1048080]
def s5x164 : List W := [w31, w270600, w992, w101475, w135300, w1048113]
def s5x165 : List W := [w31, w270600, w992, w67650, w169125, w1048113]
def s5x166 : List W := [w31, w270600, w992, w101475, w169125, w1048080]
def s5x167 : List W := [w270600, w992, w33825, w67650, w135199, w1048080]
def s5x168 : List W := [w31, w270600, w992, w67650, w168993, w1048080]
def s5x169 : List W := [w31, w270600, w992, w33825, w202818, w1048080]
def s5x170 : List W := [w270600, w992, w33825, w67679, w135300, w1048080]
def s5x171 : List W := [w270600, w992, w33825, w67650, w135327, w1048080]
def s5x172 : List W := [w992, w294152, w33825, w67679, w135300, w1048080]
def s5x173 : List W := [w992, w556560, w33825, w67679, w135300, w1047816]
def s5x174 : List W := [w992, w294152, w33825, w67650, w135327, w1048080]
def s5x175 : List W := [w992, w556560, w33825, w67650, w135327, w1047816]
def s5x176 : List W := [w31, w556560, w33825, w67650, w136164, w1047816]
def s5x177 : List W := [w294152, w575025, w33855, w67650, w136164, w1015808]
def s5x178 : List W := [w992, w575025, w33855, w67650, w135300, w1047816]
def s5x179 : List W := [w992, w294152, w33855, w67650, w135300, w1033777]
def s5x180 : List W := [w992, w294152, w575025, w101503, w135300, w1015808]
def s5x181 : List W := [w992, w294152, w575025, w67650, w169151, w1015808]
def s5x182 : List W := [w31744, w575025, w33855, w67650, w136164, w1024264]
def s5x183 : List W := [w992, w31744, w575025, w101503, w135300, w1024264]
def s5x184 : List W := [w992, w31744, w575025, w67650, w169151, w1024264]
def s5x185 : List W := [w270600, w575025, w33855, w67650, w136164, w1047552]
def s5x186 : List W := [w270600, w992, w575025, w101503, w135300, w1047552]
def s5x187 : List W := [w270600, w992, w575025, w67650, w169151, w1047552]
def s5x188 : List W := [w270600, w992, w31744, w101503, w135300, w1033777]
def s5x189 : List W := [w270600, w992, w31744, w67650, w169151, w1033777]
def s5x190 : List W := [w992, w33825, w575025, w67679, w135300, w1047816]
def s5x191 : List W := [w992, w294152, w575025, w67679, w169125, w1015808]
def s5x192 : List W := [w992, w294152, w33825, w67679, w135300, w1033777]
def s5x193 : List W := [w992, w575025, w304425, w67679, w135300, w1047552]
def s5x194 : List W := [w992, w31744, w575025, w67679, w169125, w1024264]
def s5x195 : List W := [w270600, w992, w575025, w67679, w169125, w1047552]
def s5x196 : List W := [w270600, w992, w31744, w67679, w169125, w1033777]
def s5x197 : List W := [w992, w33825, w575025, w67650, w135327, w1047816]
def s5x198 : List W := [w992, w294152, w575025, w101475, w135327, w1015808]
def s5x199 : List W := [w992, w294152, w33825, w67650, w135327, w1033777]
def s5x200 : List W := [w992, w575025, w304425, w67650, w135327, w1047552]
def s5x201 : List W := [w992, w31744, w575025, w101475, w135327, w1024264]
def s5x202 : List W := [w270600, w992, w575025, w101475, w135327, w1047552]
def s5x203 : List W := [w270600, w992, w31744, w101475, w135327, w1033777]
def s5x204 : List W := [w31, w33825, w575025, w67650, w136164, w1047816]
def s5x205 : List W := [w31, w294152, w575025, w101475, w136164, w1015808]
def s5x206 : List W := [w31, w992, w575025, w101475, w135300, w1047816]
def s5x207 : List W := [w31, w992, w575025, w67650, w169125, w1047816]
def s5x208 : List W := [w31, w992, w294152, w101475, w135300, w1033777]
def s5x209 : List W := [w31, w992, w294152, w67650, w169125, w1033777]
def s5x210 : List W := [w31, w575025, w304425, w67650, w136164, w1047552]
def s5x211 : List W := [w31, w31744, w575025, w101475, w136164, w1024264]
def s5x212 : List W := [w31, w270600, w575025, w101475, w136164, w1047552]
def s5x213 : List W := [w294152, w33855, w34785, w67650, w135300, w1032720]
def s5x214 : List W := [w992, w33855, w326953, w67650, w135300, w1032720]
def s5x215 : List W := [w992, w294152, w33825, w101503, w135300, w1032720]
def s5x216 : List W := [w992, w294152, w33825, w67650, w169151, w1032720]
def s5x217 : List W := [w992, w31744, w304425, w101503, w135300, w1032720]
def s5x218 : List W := [w992, w31744, w304425, w67650, w169151, w1032720]
def s5x219 : List W := [w270600, w31744, w34785, w101503, w135300, w1032720]
def s5x220 : List W := [w270600, w992, w64545, w101503, w135300, w1032720]
def s5x221 : List W := [w270600, w992, w64545, w67650, w169151, w1032720]
def s5x222 : List W := [w294152, w33825, w34785, w67679, w135300, w1032720]
def s5x223 : List W := [w992, w33825, w326953, w67679, w135300, w1032720]
def s5x224 : List W := [w992, w294152, w33825, w67679, w135300, w1048344]
def s5x225 : List W := [w992, w294152, w33825, w67679, w169125, w1032720]
def s5x226 : List W := [w992, w294152, w33825, w67679, w202975, w1032720]
def s5x227 : List W := [w31744, w304425, w34785, w67679, w135300, w1032720]
def s5x228 : List W := [w992, w31744, w304425, w67679, w169125, w1032720]
def s5x229 : List W := [w270600, w34785, w64545, w67679, w135300, w1032720]
def s5x230 : List W := [w270600, w992, w64545, w67679, w169125, w1032720]
def s5x231 : List W := [w992, w294152, w33825, w67679, w135327, w1032720]
def s5x232 : List W := [w992, w294152, w33825, w67679, w202950, w1032720]
def s5x233 : List W := [w992, w294152, w33825, w67650, w202975, w1032720]
def s5x234 : List W := [w294152, w33825, w34785, w67650, w135327, w1032720]
def s5x235 : List W := [w992, w33825, w326953, w67650, w135327, w1032720]
def s5x236 : List W := [w992, w294152, w33825, w67650, w135327, w1048344]
def s5x237 : List W := [w992, w294152, w33825, w101475, w135327, w1032720]
def s5x238 : List W := [w31744, w304425, w34785, w67650, w135327, w1032720]
def s5x239 : List W := [w992, w31744, w304425, w101475, w135327, w1032720]
def s5x240 : List W := [w270600, w34785, w64545, w67650, w135327, w1032720]
def s5x241 : List W := [w270600, w31744, w34785, w101475, w135327, w1032720]
def s5x242 : List W := [w270600, w992, w64545, w101475, w135327, w1032720]
def s5x243 : List W := [w294152, w33825, w67650, w135327, w136164, w1032720]
def s5x244 : List W := [w31, w34785, w326953, w67650, w135300, w1032720]
def s5x245 : List W := [w31, w294152, w34785, w101475, w135300, w1032720]
def s5x246 : List W := [w31, w992, w326953, w101475, w135300, w1032720]
def s5x247 : List W := [w31, w992, w326953, w67650, w169125, w1032720]
def s5x248 : List W := [w31, w992, w294152, w101475, w169125, w1032720]
def s5x249 : List W := [w992, w33825, w67679, w135300, w1032720, w1047816]
def s5x250 : List W := [w992, w33825, w67650, w135327, w1032720, w1047816]
def s5x251 : List W := [w31, w33825, w67650, w136164, w1032720, w1047816]
def s5x252 : List W := [w541200, w33855, w34785, w67650, w135300, w1047816]
def s5x253 : List W := [w541200, w294152, w34785, w101503, w135300, w1015808]
def s5x254 : List W := [w541200, w33855, w326953, w67650, w136164, w1015808]
def s5x255 : List W := [w541200, w33825, w33855, w67650, w136164, w1047816]
def s5x256 : List W := [w541200, w294152, w33855, w67650, w136164, w1016865]
def s5x257 : List W := [w541200, w992, w326953, w101503, w135300, w1015808]
def s5x258 : List W := [w541200, w992, w326953, w67650, w169151, w1015808]
def s5x259 : List W := [w541200, w992, w33855, w67650, w135300, w1047849]
def s5x260 : List W := [w541200, w992, w33825, w101503, w135300, w1047816]
def s5x261 : List W := [w541200, w992, w33825, w67650, w169151, w1047816]
def s5x262 : List W := [w541200, w992, w294152, w101503, w135300, w1016865]
def s5x263 : List W := [w541200, w992, w294152, w67650, w169151, w1016865]
def s5x264 : List W := [w541200, w33855, w304425, w67650, w136164, w1047552]
def s5x265 : List W := [w541200, w31744, w33855, w67650, w136164, w1025321]
def s5x266 : List W := [w541200, w992, w304425, w101503, w135300, w1047552]
def s5x267 : List W := [w541200, w992, w304425, w67650, w169151, w1047552]
def s5x268 : List W := [w541200, w992, w31744, w101503, w135300, w1025321]
def s5x269 : List W := [w541200, w992, w31744, w67650, w169151, w1025321]
def s5x270 : List W := [w541200, w31744, w34785, w101503, w135300, w1024264]
def s5x271 : List W := [w541200, w33855, w64545, w67650, w136164, w1024264]
def s5x272 : List W := [w541200, w992, w64545, w101503, w135300, w1024264]
def s5x273 : List W := [w541200, w992, w64545, w67650, w169151, w1024264]
def s5x274 : List W := [w541200, w270600, w34785, w101503, w135300, w1047552]
def s5x275 : List W := [w541200, w270600, w33855, w67650, w136164, w1047585]
def s5x276 : List W := [w541200, w270600, w992, w101503, w135300, w1047585]
def s5x277 : List W := [w541200, w270600, w992, w67650, w169151, w1047585]
def s5x278 : List W := [w992, w818968, w33825, w67679, w135300, w1047816]
def s5x279 : List W := [w541200, w34785, w326953, w67679, w135300, w1015808]
def s5x280 : List W := [w541200, w33825, w34785, w67679, w135300, w1047816]
def s5x281 : List W := [w541200, w294152, w34785, w67679, w135300, w1016865]
def s5x282 : List W := [w541200, w992, w33825, w67679, w136164, w1047816]
def s5x283 : List W := [w541200, w992, w326953, w67679, w169125, w1015808]
def s5x284 : List W := [w541200, w992, w33825, w67679, w135300, w1047849]
def s5x285 : List W := [w992, w33825, w67679, w135300, w1047816, w1048344]
def s5x286 : List W := [w541200, w992, w33825, w67679, w169125, w1047816]
def s5x287 : List W := [w541200, w992, w33825, w67679, w202975, w1047816]
def s5x288 : List W := [w541200, w992, w33825, w67679, w135168, w1047816]
def s5x289 : List W := [w541200, w992, w294152, w67679, w169125, w1016865]
def s5x290 : List W := [w541200, w992, w33825, w67679, w135300, w1047816]
def s5x291 : List W := [w541200, w304425, w34785, w67679, w135300, w1047552]
def s5x292 : List W := [w541200, w31744, w34785, w67679, w135300, w1025321]
def s5x293 : List W := [w541200, w992, w304425, w67679, w169125, w1047552]
def s5x294 : List W := [w541200, w992, w31744, w67679, w169125, w1025321]
def s5x295 : List W := [w992, w33825, w67679, w135300, w1041176, w1047816]
def s5x296 : List W := [w541200, w34785, w64545, w67679, w135300, w1024264]
def s5x297 : List W := [w541200, w992, w64545, w67679, w169125, w1024264]
def s5x298 : List W := [w541200, w270600, w34785, w67679, w135300, w1047585]
def s5x299 : List W := [w541200, w270600, w992, w67679, w169125, w1047585]
def s5x300 : List W := [w992, w33825, w67679, w135300, w1048080, w1047816]
def s5x301 : List W := [w541200, w270600, w992, w33825, w67679, w202752]
def s5x302 : List W := [w541200, w270600, w33825, w67679, w136160, w1047552]
def s5x303 : List W := [w541200, w270600, w992, w67679, w168993, w1047552]
def s5x304 : List W := [w541200, w270600, w992, w33825, w202847, w1047552]
def s5x305 : List W := [w541200, w992, w33825, w67679, w135327, w1047816]
def s5x306 : List W := [w541200, w33825, w67650, w67679, w136164, w1047816]
def s5x307 : List W := [w541200, w992, w33825, w67679, w202950, w1047816]
def s5x308 : List W := [w541200, w992, w33825, w67650, w202975, w1047816]
def s5x309 : List W := [w992, w818968, w33825, w67650, w135327, w1047816]
def s5x310 : List W := [w541200, w34785, w326953, w67650, w135327, w1015808]
def s5x311 : List W := [w541200, w33825, w34785, w67650, w135327, w1047816]
def s5x312 : List W := [w541200, w294152, w34785, w101475, w135327, w1015808]
def s5x313 : List W := [w541200, w294152, w34785, w67650, w135327, w1016865]
def s5x314 : List W := [w541200, w992, w326953, w101475, w135327, w1015808]
def s5x315 : List W := [w541200, w992, w33825, w67650, w135327, w1047849]
def s5x316 : List W := [w992, w33825, w67650, w135327, w1047816, w1048344]
def s5x317 : List W := [w541200, w992, w33825, w101475, w135327, w1047816]
def s5x318 : List W := [w541200, w992, w294152, w101475, w135327, w1016865]
def s5x319 : List W := [w541200, w992, w33825, w67650, w135327, w1047816]
def s5x320 : List W := [w541200, w304425, w34785, w67650, w135327, w1047552]
def s5x321 : List W := [w541200, w31744, w34785, w67650, w135327, w1025321]
def s5x322 : List W := [w541200, w992, w304425, w101475, w135327, w1047552]
def s5x323 : List W := [w541200, w992, w31744, w101475, w135327, w1025321]
def s5x324 : List W := [w992, w33825, w67650, w135327, w1041176, w1047816]
def s5x325 : List W := [w541200, w34785, w64545, w67650, w135327, w1024264]
def s5x326 : List W := [w541200, w31744, w34785, w101475, w135327, w1024264]
def s5x327 : List W := [w541200, w992, w64545, w101475, w135327, w1024264]
def s5x328 : List W := [w541200, w270600, w34785, w67650, w135327, w1047585]
def s5x329 : List W := [w541200, w270600, w34785, w101475, w135327, w1047552]
def s5x330 : List W := [w541200, w270600, w992, w101475, w135327, w1047585]
def s5x331 : List W := [w992, w33825, w67650, w135327, w1048080, w1047816]
def s5x332 : List W := [w541200, w33825, w67650, w135327, w136164, w1047816]
def s5x333 : List W := [w31, w818968, w33825, w67650, w136164, w1047816]
def s5x334 : List W := [w541200, w31, w326953, w67650, w169957, w1015808]
def s5x335 : List W := [w541200, w31, w34785, w67650, w135300, w1047849]
def s5x336 : List W := [w541200, w31, w34785, w101475, w135300, w1047816]
def s5x337 : List W := [w541200, w31, w33825, w67650, w169957, w1047816]
def s5x338 : List W := [w541200, w31, w294152, w101475, w169957, w1015808]
def s5x339 : List W := [w541200, w31, w294152, w67650, w169957, w1016865]
def s5x340 : List W := [w541200, w31, w326953, w101475, w136164, w1015808]
def s5x341 : List W := [w541200, w31, w33825, w67650, w136164, w1047849]
def s5x342 : List W := [w31, w33825, w67650, w136164, w1047816, w1048344]
def s5x343 : List W := [w541200, w31, w33825, w101475, w136164, w1047816]
def s5x344 : List W := [w541200, w31, w294152, w101475, w136164, w1016865]
def s5x345 : List W := [w541200, w31, w992, w101475, w135300, w1047849]
def s5x346 : List W := [w541200, w31, w992, w67650, w169125, w1047849]
def s5x347 : List W := [w541200, w31, w992, w101475, w169125, w1047816]
def s5x348 : List W := [w541200, w992, w33825, w67650, w135199, w1047816]
def s5x349 : List W := [w541200, w31, w33825, w67650, w136160, w1047816]
def s5x350 : List W := [w541200, w31, w992, w67650, w168993, w1047816]
def s5x351 : List W := [w541200, w31, w992, w33825, w202818, w1047816]
def s5x352 : List W := [w541200, w31, w33825, w67650, w136164, w1047816]
def s5x353 : List W := [w541200, w31, w304425, w67650, w169957, w1047552]
def s5x354 : List W := [w541200, w31, w31744, w67650, w169957, w1025321]
def s5x355 : List W := [w541200, w31, w304425, w101475, w136164, w1047552]
def s5x356 : List W := [w541200, w31, w31744, w101475, w136164, w1025321]
def s5x357 : List W := [w31, w33825, w67650, w136164, w1041176, w1047816]
def s5x358 : List W := [w541200, w31, w64545, w67650, w169957, w1024264]
def s5x359 : List W := [w541200, w31, w31744, w101475, w169957, w1024264]
def s5x360 : List W := [w541200, w31, w64545, w101475, w136164, w1024264]
def s5x361 : List W := [w541200, w31, w270600, w67650, w169957, w1047585]
def s5x362 : List W := [w541200, w31, w270600, w101475, w169957, w1047552]
def s5x363 : List W := [w541200, w31, w270600, w101475, w136164, w1047585]
def s5x364 : List W := [w31, w33825, w67650, w136164, w1048080, w1047816]
def s5x365 : List W := [w541200, w31, w270600, w992, w67650, w236577]
def s6x0 : List W := [w270616, w992, w31744, w33825, w67679, w135300, w1015808]
def s6x1 : List W := [w270616, w992, w31744, w33825, w67650, w135327, w1015808]
def s6x2 : List W := [w31, w992, w294168, w33825, w67650, w135300, w1015808]
def s6x3 : List W := [w31, w992, w31744, w33825, w67650, w135300, w1024280]
def s6x4 : List W := [w31, w270616, w31744, w33825, w67650, w136164, w1015808]
def s6x5 : List W := [w31, w270616, w992, w33825, w67650, w135300, w1047552]
def s6x6 : List W := [w270600, w1008, w31744, w33825, w67679, w135300, w1015808]
def s6x7 : List W := [w31, w1008, w294152, w33825, w67650, w135300, w1015808]
def s6x8 : List W := [w31, w1008, w31744, w33825, w67650, w135300, w1024264]
def s6x9 : List W := [w31, w270600, w1008, w33825, w67650, w135300, w1047552]
def s6x10 : List W := [w270600, w992, w31760, w33825, w67679, w135300, w1015808]
def s6x11 : List W := [w270600, w992, w31760, w33825, w67650, w135327, w1015808]
def s6x12 : List W := [w31, w992, w31760, w33825, w67650, w135300, w1024264]
def s6x13 : List W := [w31, w270600, w31760, w33825, w67650, w136164, w1015808]
def s6x14 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1047568]
def s6x15 : List W := [w270600, w992, w31744, w33841, w67679, w135300, w1015808]
def s6x16 : List W := [w270600, w992, w31744, w33841, w67650, w135327, w1015808]
def s6x17 : List W := [w31, w992, w294152, w33841, w67650, w135300, w1015808]
def s6x18 : List W := [w31, w992, w31744, w33841, w67650, w135300, w1024264]
def s6x19 : List W := [w31, w270600, w31744, w33841, w67650, w136164, w1015808]
def s6x20 : List W := [w31, w270600, w992, w33841, w67650, w135300, w1047552]
def s6x21 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1015824]
def s6x22 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1015824]
def s6x23 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1015824]
def s6x24 : List W := [w31, w270600, w31744, w33825, w67650, w136164, w1015824]
def s6x25 : List W := [w16, w992, w294152, w33825, w67679, w135300, w1015808]
def s6x26 : List W := [w16, w992, w31744, w33825, w67679, w135300, w1024264]
def s6x27 : List W := [w16, w270600, w992, w33825, w67679, w135300, w1047552]
def s6x28 : List W := [w16, w992, w294152, w33825, w67650, w135327, w1015808]
def s6x29 : List W := [w16, w992, w31744, w33825, w67650, w135327, w1024264]
def s6x30 : List W := [w16, w270600, w992, w33825, w67650, w135327, w1047552]
def s6x31 : List W := [w16, w31, w294152, w33825, w67650, w136164, w1015808]
def s6x32 : List W := [w16, w31, w992, w33825, w67650, w135300, w1047816]
def s6x33 : List W := [w16, w31, w31744, w33825, w67650, w136164, w1024264]
def s6x34 : List W := [w16, w31, w270600, w33825, w67650, w136164, w1047552]
def s6x35 : List W := [w270600, w992, w31744, w33849, w67650, w135300, w1015808]
def s6x36 : List W := [w24, w992, w294152, w33825, w67650, w135300, w1015808]
def s6x37 : List W := [w24, w992, w31744, w33825, w67650, w135300, w1024264]
def s6x38 : List W := [w24, w270600, w31744, w33825, w67650, w136164, w1015808]
def s6x39 : List W := [w24, w270600, w992, w33825, w67650, w135300, w1047552]
def s6x40 : List W := [w811800, w992, w294152, w33825, w67679, w135300, w1015808]
def s6x41 : List W := [w811800, w992, w31744, w33825, w67679, w135300, w1024264]
def s6x42 : List W := [w270600, w992, w818968, w33825, w67679, w135300, w1015808]
def s6x43 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1041176]
def s6x44 : List W := [w270600, w811800, w992, w33825, w67679, w135300, w1047552]
def s6x45 : List W := [w811800, w992, w294152, w33825, w67650, w135327, w1015808]
def s6x46 : List W := [w811800, w992, w31744, w33825, w67650, w135327, w1024264]
def s6x47 : List W := [w270600, w992, w818968, w33825, w67650, w135327, w1015808]
def s6x48 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1041176]
def s6x49 : List W := [w270600, w811800, w992, w33825, w67650, w135327, w1047552]
def s6x50 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1041176]
def s6x51 : List W := [w31, w811800, w294152, w33825, w67650, w136164, w1015808]
def s6x52 : List W := [w31, w811800, w992, w33825, w67650, w135300, w1047816]
def s6x53 : List W := [w31, w992, w818968, w33825, w67650, w135300, w1024264]
def s6x54 : List W := [w31, w811800, w31744, w33825, w67650, w136164, w1024264]
def s6x55 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1048344]
def s6x56 : List W := [w31, w270600, w811800, w33825, w67650, w136164, w1047552]
def s6x57 : List W := [w541680, w31744, w33855, w304425, w67650, w135300, w1015808]
def s6x58 : List W := [w270600, w31744, w33855, w575473, w67650, w135300, w1015808]
def s6x59 : List W := [w270600, w541680, w33855, w64545, w67650, w135300, w1015808]
def s6x60 : List W := [w270600, w541680, w33825, w33855, w67650, w135300, w1047552]
def s6x61 : List W := [w270600, w541680, w31744, w33855, w67650, w135300, w1016865]
def s6x62 : List W := [w270600, w541680, w31744, w33825, w101503, w135300, w1015808]
def s6x63 : List W := [w270600, w541680, w294152, w33825, w67679, w135300, w1015808]
def s6x64 : List W := [w541680, w31744, w33825, w304425, w67679, w135300, w1015808]
def s6x65 : List W := [w270600, w541680, w31744, w33825, w67679, w135300, w1024264]
def s6x66 : List W := [w270600, w31744, w33825, w575473, w67679, w135300, w1015808]
def s6x67 : List W := [w270600, w541680, w33825, w64545, w67679, w135300, w1015808]
def s6x68 : List W := [w270600, w541680, w33825, w67679, w135300, w1047552]
def s6x69 : List W := [w270600, w541680, w31744, w33825, w67679, w135300, w1047552]
def s6x70 : List W := [w270600, w541680, w33825, w67679, w135300, w1015808, w1047552]
def s6x71 : List W := [w270600, w541680, w31744, w33825, w67679, w169125, w1015808]
def s6x72 : List W := [w270600, w541680, w31744, w33825, w67679, w135300, w1016865]
def s6x73 : List W := [w270600, w541680, w31744, w33825, w67679, w202975, w1015808]
def s6x74 : List W := [w270600, w541680, w31744, w33825, w67679, w135327, w1015808]
def s6x75 : List W := [w31, w270600, w541680, w33825, w67679, w135300, w1047552]
def s6x76 : List W := [w270600, w541680, w33825, w67650, w67679, w135300, w1047552]
def s6x77 : List W := [w270600, w541680, w31744, w33825, w67679, w202950, w1015808]
def s6x78 : List W := [w31, w270600, w541680, w33825, w67650, w135327, w1047552]
def s6x79 : List W := [w31, w541680, w294152, w33825, w67650, w135300, w1024264]
def s6x80 : List W := [w31, w270600, w541680, w33825, w67650, w135300, w1047816]
def s6x81 : List W := [w31, w31744, w304425, w575473, w67650, w135300, w1015808]
def s6x82 : List W := [w31, w541680, w33825, w304425, w67650, w135300, w1047552]
def s6x83 : List W := [w31, w541680, w31744, w304425, w101475, w135300, w1015808]
def s6x84 : List W := [w31, w541680, w31744, w304425, w67650, w169125, w1015808]
def s6x85 : List W := [w31, w270600, w33825, w575473, w67650, w135300, w1047552]
def s6x86 : List W := [w31, w270600, w31744, w575473, w101475, w135300, w1015808]
def s6x87 : List W := [w31, w270600, w541680, w64545, w101475, w135300, w1015808]
def s6x88 : List W := [w31, w270600, w541680, w64545, w67650, w169125, w1015808]
def s6x89 : List W := [w31, w270600, w541680, w64545, w67650, w135300, w1016865]
def s6x90 : List W := [w31, w270600, w541680, w33825, w67650, w135300, w1047585]
def s6x91 : List W := [w31, w270600, w541680, w33825, w101475, w135300, w1047552]
def s6x92 : List W := [w31, w270600, w541680, w33825, w67650, w169125, w1047552]
def s6x93 : List W := [w31, w270600, w541680, w33825, w67650, w202950, w1047552]
def s6x94 : List W := [w31, w270600, w541680, w33825, w67650, w135168, w1047552]
def s6x95 : List W := [w31, w270600, w541680, w31744, w101475, w169125, w1015808]
def s6x96 : List W := [w31, w270600, w541680, w31744, w101475, w135300, w1016865]
def s6x97 : List W := [w31, w270600, w541680, w31744, w67650, w169125, w1016865]
def s6x98 : List W := [w270600, w541680, w556560, w33825, w67679, w135300, w1015808]
def s6x99 : List W := [w270600, w541680, w556560, w33825, w67650, w135327, w1015808]
def s6x100 : List W := [w31, w270600, w541680, w33825, w67650, w135300, w1048080]
def s6x101 : List W := [w270600, w541680, w31744, w33825, w67679, w135300, w1032720]
def s6x102 : List W := [w270600, w541680, w31744, w33825, w67650, w135327, w1032720]
def s6x103 : List W := [w541200, w270600, w541680, w33825, w67679, w135300, w1047552]
def s6x104 : List W := [w541200, w270600, w541680, w33825, w67650, w135327, w1047552]
def s6x105 : List W := [w992, w541680, w294152, w33825, w67679, w135300, w1015808]
def s6x106 : List W := [w992, w541680, w31744, w33825, w67679, w135300, w1024264]
def s6x107 : List W := [w270600, w541680, w31744, w33825, w67679, w136164, w1015808]
def s6x108 : List W := [w270600, w992, w541680, w33825, w67679, w135300, w1047552]
def s6x109 : List W := [w31, w541680, w294152, w33825, w67650, w136164, w1015808]
def s6x110 : List W := [w31, w992, w541680, w33825, w67650, w135300, w1047816]
def s6x111 : List W := [w31, w541680, w31744, w33825, w67650, w136164, w1024264]
def s6x112 : List W := [w31, w270600, w541680, w33825, w67650, w136164, w1047552]
def s6x113 : List W := [w992, w556560, w33855, w304425, w67650, w135300, w1015808]
def s6x114 : List W := [w992, w556560, w33825, w33855, w67650, w135300, w1024264]
def s6x115 : List W := [w270600, w556560, w33855, w34785, w67650, w135300, w1015808]
def s6x116 : List W := [w270600, w992, w33855, w589361, w67650, w135300, w1015808]
def s6x117 : List W := [w270600, w992, w33825, w33855, w67650, w135300, w1048080]
def s6x118 : List W := [w270600, w992, w556560, w33855, w67650, w135300, w1016865]
def s6x119 : List W := [w270600, w992, w556560, w33825, w101503, w135300, w1015808]
def s6x120 : List W := [w270600, w992, w556560, w33825, w67650, w169151, w1015808]
def s6x121 : List W := [w992, w556560, w33825, w304425, w67679, w135300, w1015808]
def s6x122 : List W := [w992, w556560, w33825, w67679, w135300, w1024264]
def s6x123 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1024264]
def s6x124 : List W := [w992, w556560, w33825, w67679, w135300, w1015808, w1024264]
def s6x125 : List W := [w270600, w556560, w33825, w34785, w67679, w135300, w1015808]
def s6x126 : List W := [w270600, w992, w33825, w589361, w67679, w135300, w1015808]
def s6x127 : List W := [w270600, w992, w33825, w67679, w135300, w1048080]
def s6x128 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1048080]
def s6x129 : List W := [w270600, w992, w33825, w67679, w135300, w1015808, w1048080]
def s6x130 : List W := [w270600, w992, w556560, w33825, w67679, w169125, w1015808]
def s6x131 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1016865]
def s6x132 : List W := [w270600, w992, w556560, w33825, w67679, w202975, w1015808]
def s6x133 : List W := [w270600, w992, w556560, w33825, w67679, w135327, w1015808]
def s6x134 : List W := [w31, w992, w556560, w33825, w67679, w135300, w1024264]
def s6x135 : List W := [w31, w270600, w992, w33825, w67679, w135300, w1048080]
def s6x136 : List W := [w992, w556560, w33825, w67650, w67679, w135300, w1024264]
def s6x137 : List W := [w270600, w992, w33825, w67650, w67679, w135300, w1048080]
def s6x138 : List W := [w270600, w992, w556560, w33825, w67679, w202950, w1015808]
def s6x139 : List W := [w270600, w992, w556560, w33825, w67650, w202975, w1015808]
def s6x140 : List W := [w992, w556560, w33825, w304425, w67650, w135327, w1015808]
def s6x141 : List W := [w992, w556560, w33825, w67650, w135327, w1024264]
def s6x142 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1024264]
def s6x143 : List W := [w992, w556560, w33825, w67650, w135327, w1015808, w1024264]
def s6x144 : List W := [w270600, w556560, w33825, w34785, w67650, w135327, w1015808]
def s6x145 : List W := [w270600, w992, w33825, w589361, w67650, w135327, w1015808]
def s6x146 : List W := [w270600, w992, w33825, w67650, w135327, w1048080]
def s6x147 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1048080]
def s6x148 : List W := [w270600, w992, w33825, w67650, w135327, w1015808, w1048080]
def s6x149 : List W := [w270600, w992, w556560, w33825, w101475, w135327, w1015808]
def s6x150 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1016865]
def s6x151 : List W := [w31, w992, w556560, w33825, w67650, w135327, w1024264]
def s6x152 : List W := [w31, w270600, w992, w33825, w67650, w135327, w1048080]
def s6x153 : List W := [w992, w556560, w33825, w67650, w135300, w135327, w1024264]
def s6x154 : List W := [w270600, w556560, w33825, w67650, w135327, w136164, w1015808]
def s6x155 : List W := [w270600, w992, w33825, w67650, w135300, w135327, w1048080]
def s6x156 : List W := [w31, w556560, w304425, w34785, w67650, w135300, w1015808]
def s6x157 : List W := [w31, w992, w33825, w304425, w67650, w135300, w1048080]
def s6x158 : List W := [w31, w992, w556560, w304425, w101475, w135300, w1015808]
def s6x159 : List W := [w31, w992, w556560, w304425, w67650, w169125, w1015808]
def s6x160 : List W := [w31, w992, w556560, w33825, w67650, w135300, w1025321]
def s6x161 : List W := [w31, w556560, w33825, w34785, w67650, w135300, w1024264]
def s6x162 : List W := [w31, w556560, w33825, w67650, w135300, w136164, w1024264]
def s6x163 : List W := [w31, w992, w33825, w589361, w67650, w135300, w1024264]
def s6x164 : List W := [w31, w992, w33825, w67650, w135300, w1024264, w1048344]
def s6x165 : List W := [w31, w992, w556560, w33825, w101475, w135300, w1024264]
def s6x166 : List W := [w31, w992, w556560, w33825, w67650, w169125, w1024264]
def s6x167 : List W := [w31, w992, w556560, w33825, w67650, w202950, w1024264]
def s6x168 : List W := [w31, w992, w33825, w67650, w135300, w1024264, w1048080]
def s6x169 : List W := [w31, w270600, w33825, w34785, w67650, w135300, w1048080]
def s6x170 : List W := [w31, w270600, w556560, w34785, w101475, w135300, w1015808]
def s6x171 : List W := [w31, w270600, w556560, w34785, w67650, w135300, w1016865]
def s6x172 : List W := [w31, w270600, w33825, w67650, w135300, w136164, w1048080]
def s6x173 : List W := [w31, w270600, w992, w589361, w101475, w135300, w1015808]
def s6x174 : List W := [w31, w270600, w992, w589361, w67650, w169125, w1015808]
def s6x175 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1048113]
def s6x176 : List W := [w31, w270600, w992, w33825, w101475, w135300, w1048080]
def s6x177 : List W := [w31, w270600, w992, w33825, w67650, w169125, w1048080]
def s6x178 : List W := [w31, w270600, w992, w33825, w67650, w202950, w1048080]
def s6x179 : List W := [w31, w270600, w992, w33825, w67650, w135168, w1048080]
def s6x180 : List W := [w31, w270600, w992, w556560, w101475, w169125, w1015808]
def s6x181 : List W := [w31, w270600, w992, w556560, w101475, w135300, w1016865]
def s6x182 : List W := [w31, w270600, w992, w556560, w67650, w169125, w1016865]
def s6x183 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1032720]
def s6x184 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1032720]
def s6x185 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1048080]
def s6x186 : List W := [w541200, w992, w556560, w33825, w67679, w135300, w1024264]
def s6x187 : List W := [w541200, w270600, w992, w33825, w67679, w135300, w1048080]
def s6x188 : List W := [w541200, w992, w556560, w33825, w67650, w135327, w1024264]
def s6x189 : List W := [w541200, w270600, w992, w33825, w67650, w135327, w1048080]
def s6x190 : List W := [w992, w556560, w294152, w33825, w67679, w135300, w1015808]
def s6x191 : List W := [w992, w31744, w556560, w33825, w67679, w135300, w1024264]
def s6x192 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1047552]
def s6x193 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1048080]
def s6x194 : List W := [w992, w556560, w294152, w33825, w67650, w135327, w1015808]
def s6x195 : List W := [w992, w31744, w556560, w33825, w67650, w135327, w1024264]
def s6x196 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1047552]
def s6x197 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1048080]
def s6x198 : List W := [w31, w556560, w294152, w33825, w67650, w136164, w1015808]
def s6x199 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1048080]
def s6x200 : List W := [w31, w992, w556560, w33825, w67650, w135300, w1047816]
def s6x201 : List W := [w31, w31744, w556560, w33825, w67650, w136164, w1024264]
def s6x202 : List W := [w31, w270600, w556560, w33825, w67650, w136164, w1047552]
def s6x203 : List W := [w992, w294152, w575025, w33855, w67650, w135300, w1015808]
def s6x204 : List W := [w992, w31744, w575025, w33855, w67650, w135300, w1024264]
def s6x205 : List W := [w270600, w31744, w575025, w33855, w67650, w136164, w1015808]
def s6x206 : List W := [w270600, w992, w575025, w33855, w67650, w135300, w1047552]
def s6x207 : List W := [w270600, w992, w31744, w33855, w67650, w135300, w1033777]
def s6x208 : List W := [w270600, w992, w31744, w575025, w101503, w135300, w1015808]
def s6x209 : List W := [w270600, w992, w31744, w575025, w67650, w169151, w1015808]
def s6x210 : List W := [w992, w294152, w33825, w575025, w67679, w135300, w1015808]
def s6x211 : List W := [w992, w31744, w575025, w304425, w67679, w135300, w1015808]
def s6x212 : List W := [w992, w31744, w33825, w575025, w67679, w135300, w1024264]
def s6x213 : List W := [w270600, w992, w33825, w575025, w67679, w135300, w1047552]
def s6x214 : List W := [w270600, w992, w31744, w575025, w67679, w169125, w1015808]
def s6x215 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1033777]
def s6x216 : List W := [w992, w294152, w33825, w575025, w67650, w135327, w1015808]
def s6x217 : List W := [w992, w31744, w575025, w304425, w67650, w135327, w1015808]
def s6x218 : List W := [w992, w31744, w33825, w575025, w67650, w135327, w1024264]
def s6x219 : List W := [w270600, w992, w33825, w575025, w67650, w135327, w1047552]
def s6x220 : List W := [w270600, w992, w31744, w575025, w101475, w135327, w1015808]
def s6x221 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1033777]
def s6x222 : List W := [w31, w294152, w33825, w575025, w67650, w136164, w1015808]
def s6x223 : List W := [w31, w992, w33825, w575025, w67650, w135300, w1047816]
def s6x224 : List W := [w31, w992, w294152, w575025, w101475, w135300, w1015808]
def s6x225 : List W := [w31, w992, w294152, w575025, w67650, w169125, w1015808]
def s6x226 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1033777]
def s6x227 : List W := [w31, w31744, w575025, w304425, w67650, w136164, w1015808]
def s6x228 : List W := [w31, w992, w575025, w304425, w67650, w135300, w1047552]
def s6x229 : List W := [w31, w31744, w33825, w575025, w67650, w136164, w1024264]
def s6x230 : List W := [w31, w992, w31744, w575025, w101475, w135300, w1024264]
def s6x231 : List W := [w31, w992, w31744, w575025, w67650, w169125, w1024264]
def s6x232 : List W := [w31, w270600, w33825, w575025, w67650, w136164, w1047552]
def s6x233 : List W := [w31, w270600, w31744, w575025, w101475, w136164, w1015808]
def s6x234 : List W := [w31, w270600, w992, w575025, w101475, w135300, w1047552]
def s6x235 : List W := [w31, w270600, w992, w575025, w67650, w169125, w1047552]
def s6x236 : List W := [w31, w270600, w992, w31744, w101475, w135300, w1033777]
def s6x237 : List W := [w31, w270600, w992, w31744, w67650, w169125, w1033777]
def s6x238 : List W := [w992, w294152, w33825, w33855, w67650, w135300, w1032720]
def s6x239 : List W := [w992, w31744, w33855, w304425, w67650, w135300, w1032720]
def s6x240 : List W := [w270600, w31744, w33855, w34785, w67650, w135300, w1032720]
def s6x241 : List W := [w270600, w992, w33855, w64545, w67650, w135300, w1032720]
def s6x242 : List W := [w270600, w992, w31744, w33825, w101503, w135300, w1032720]
def s6x243 : List W := [w270600, w992, w31744, w33825, w67650, w169151, w1032720]
def s6x244 : List W := [w992, w294152, w33825, w67679, w135300, w1032720]
def s6x245 : List W := [w270600, w992, w294152, w33825, w67679, w135300, w1032720]
def s6x246 : List W := [w992, w31744, w294152, w33825, w67679, w135300, w1032720]
def s6x247 : List W := [w992, w31744, w33825, w304425, w67679, w135300, w1032720]
def s6x248 : List W := [w270600, w31744, w33825, w34785, w67679, w135300, w1032720]
def s6x249 : List W := [w270600, w992, w33825, w64545, w67679, w135300, w1032720]
def s6x250 : List W := [w270600, w992, w33825, w67679, w135300, w1032720, w1048080]
def s6x251 : List W := [w270600, w992, w31744, w33825, w67679, w169125, w1032720]
def s6x252 : List W := [w270600, w992, w31744, w33825, w67679, w202975, w1032720]
def s6x253 : List W := [w270600, w992, w31744, w33825, w67679, w135327, w1032720]
def s6x254 : List W := [w31, w992, w294152, w33825, w67679, w135300, w1032720]
def s6x255 : List W := [w992, w294152, w33825, w67650, w67679, w135300, w1032720]
def s6x256 : List W := [w270600, w992, w31744, w33825, w67679, w202950, w1032720]
def s6x257 : List W := [w270600, w992, w31744, w33825, w67650, w202975, w1032720]
def s6x258 : List W := [w992, w294152, w33825, w67650, w135327, w1032720]
def s6x259 : List W := [w270600, w992, w294152, w33825, w67650, w135327, w1032720]
def s6x260 : List W := [w992, w31744, w294152, w33825, w67650, w135327, w1032720]
def s6x261 : List W := [w992, w31744, w33825, w304425, w67650, w135327, w1032720]
def s6x262 : List W := [w270600, w31744, w33825, w34785, w67650, w135327, w1032720]
def s6x263 : List W := [w270600, w992, w33825, w64545, w67650, w135327, w1032720]
def s6x264 : List W := [w270600, w992, w33825, w67650, w135327, w1032720, w1048080]
def s6x265 : List W := [w270600, w992, w31744, w33825, w101475, w135327, w1032720]
def s6x266 : List W := [w31, w992, w294152, w33825, w67650, w135327, w1032720]
def s6x267 : List W := [w992, w294152, w33825, w67650, w135300, w135327, w1032720]
def s6x268 : List W := [w270600, w31744, w33825, w67650, w135327, w136164, w1032720]
def s6x269 : List W := [w31, w294152, w33825, w34785, w67650, w135300, w1032720]
def s6x270 : List W := [w31, w294152, w33825, w67650, w135300, w136164, w1032720]
def s6x271 : List W := [w31, w992, w33825, w326953, w67650, w135300, w1032720]
def s6x272 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1048344]
def s6x273 : List W := [w31, w992, w294152, w33825, w101475, w135300, w1032720]
def s6x274 : List W := [w31, w992, w294152, w33825, w67650, w169125, w1032720]
def s6x275 : List W := [w31, w992, w294152, w33825, w67650, w202950, w1032720]
def s6x276 : List W := [w31, w31744, w304425, w34785, w67650, w135300, w1032720]
def s6x277 : List W := [w31, w992, w31744, w304425, w101475, w135300, w1032720]
def s6x278 : List W := [w31, w992, w31744, w304425, w67650, w169125, w1032720]
def s6x279 : List W := [w31, w270600, w34785, w64545, w67650, w135300, w1032720]
def s6x280 : List W := [w31, w270600, w31744, w34785, w101475, w135300, w1032720]
def s6x281 : List W := [w31, w270600, w992, w64545, w101475, w135300, w1032720]
def s6x282 : List W := [w31, w270600, w992, w64545, w67650, w169125, w1032720]
def s6x283 : List W := [w31, w270600, w992, w31744, w101475, w169125, w1032720]
def s6x284 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1032720]
def s6x285 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1032720]
def s6x286 : List W := [w992, w294152, w33825, w67679, w135300, w1015808, w1032720]
def s6x287 : List W := [w992, w31744, w33825, w67679, w135300, w1032720, w1024264]
def s6x288 : List W := [w270600, w992, w33825, w67679, w135300, w1032720, w1047552]
def s6x289 : List W := [w992, w294152, w33825, w67650, w135327, w1015808, w1032720]
def s6x290 : List W := [w992, w31744, w33825, w67650, w135327, w1032720, w1024264]
def s6x291 : List W := [w270600, w992, w33825, w67650, w135327, w1032720, w1047552]
def s6x292 : List W := [w31, w294152, w33825, w67650, w136164, w1015808, w1032720]
def s6x293 : List W := [w31, w992, w33825, w67650, w135300, w1032720, w1047816]
def s6x294 : List W := [w31, w31744, w33825, w67650, w136164, w1032720, w1024264]
def s6x295 : List W := [w31, w270600, w33825, w67650, w136164, w1032720, w1047552]
def s6x296 : List W := [w541200, w294152, w33855, w34785, w67650, w135300, w1015808]
def s6x297 : List W := [w541200, w294152, w33825, w33855, w67650, w136164, w1015808]
def s6x298 : List W := [w541200, w992, w33855, w326953, w67650, w135300, w1015808]
def s6x299 : List W := [w541200, w992, w33825, w33855, w67650, w135300, w1047816]
def s6x300 : List W := [w541200, w992, w294152, w33855, w67650, w135300, w1016865]
def s6x301 : List W := [w541200, w992, w294152, w33825, w101503, w135300, w1015808]
def s6x302 : List W := [w541200, w992, w294152, w33825, w67650, w169151, w1015808]
def s6x303 : List W := [w541200, w31744, w33855, w304425, w67650, w136164, w1015808]
def s6x304 : List W := [w541200, w992, w33855, w304425, w67650, w135300, w1047552]
def s6x305 : List W := [w541200, w992, w31744, w304425, w101503, w135300, w1015808]
def s6x306 : List W := [w541200, w992, w31744, w304425, w67650, w169151, w1015808]
def s6x307 : List W := [w541200, w992, w31744, w33855, w67650, w135300, w1025321]
def s6x308 : List W := [w541200, w31744, w33855, w34785, w67650, w135300, w1024264]
def s6x309 : List W := [w541200, w31744, w33825, w33855, w67650, w136164, w1024264]
def s6x310 : List W := [w541200, w992, w33855, w64545, w67650, w135300, w1024264]
def s6x311 : List W := [w541200, w992, w31744, w33825, w101503, w135300, w1024264]
def s6x312 : List W := [w541200, w992, w31744, w33825, w67650, w169151, w1024264]
def s6x313 : List W := [w541200, w270600, w33855, w34785, w67650, w135300, w1047552]
def s6x314 : List W := [w541200, w270600, w31744, w34785, w101503, w135300, w1015808]
def s6x315 : List W := [w541200, w270600, w33855, w64545, w67650, w136164, w1015808]
def s6x316 : List W := [w541200, w270600, w33825, w33855, w67650, w136164, w1047552]
def s6x317 : List W := [w541200, w270600, w31744, w33855, w67650, w136164, w1016865]
def s6x318 : List W := [w541200, w270600, w992, w64545, w101503, w135300, w1015808]
def s6x319 : List W := [w541200, w270600, w992, w64545, w67650, w169151, w1015808]
def s6x320 : List W := [w541200, w270600, w992, w33855, w67650, w135300, w1047585]
def s6x321 : List W := [w541200, w270600, w992, w33825, w101503, w135300, w1047552]
def s6x322 : List W := [w541200, w270600, w992, w33825, w67650, w169151, w1047552]
def s6x323 : List W := [w541200, w270600, w992, w31744, w101503, w135300, w1016865]
def s6x324 : List W := [w541200, w270600, w992, w31744, w67650, w169151, w1016865]
def s6x325 : List W := [w992, w294152, w818968, w33825, w67679, w135300, w1015808]
def s6x326 : List W := [w541200, w294152, w33825, w34785, w67679, w135300, w1015808]
def s6x327 : List W := [w541200, w992, w294152, w33825, w67679, w136164, w1015808]
def s6x328 : List W := [w541200, w992, w33825, w326953, w67679, w135300, w1015808]
def s6x329 : List W := [w541200, w992, w33825, w67679, w135300, w1047816]
def s6x330 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1047816]
def s6x331 : List W := [w541200, w992, w33825, w67679, w135300, w1015808, w1047816]
def s6x332 : List W := [w541200, w992, w294152, w33825, w67679, w169125, w1015808]
def s6x333 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1016865]
def s6x334 : List W := [w541200, w992, w294152, w33825, w67679, w202975, w1015808]
def s6x335 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1024264]
def s6x336 : List W := [w541200, w270600, w992, w33825, w67679, w135300, w1047816]
def s6x337 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1047552]
def s6x338 : List W := [w541200, w992, w31744, w33825, w67679, w135300, w1047816]
def s6x339 : List W := [w541200, w31744, w304425, w34785, w67679, w135300, w1015808]
def s6x340 : List W := [w541200, w992, w33825, w304425, w67679, w135300, w1047552]
def s6x341 : List W := [w541200, w992, w31744, w304425, w67679, w169125, w1015808]
def s6x342 : List W := [w541200, w992, w31744, w33825, w67679, w135300, w1025321]
def s6x343 : List W := [w992, w31744, w33825, w67679, w135300, w1024264, w1041176]
def s6x344 : List W := [w541200, w31744, w33825, w34785, w67679, w135300, w1024264]
def s6x345 : List W := [w541200, w992, w31744, w33825, w67679, w136164, w1024264]
def s6x346 : List W := [w541200, w992, w33825, w64545, w67679, w135300, w1024264]
def s6x347 : List W := [w541200, w992, w33825, w67679, w135300, w1024264, w1047816]
def s6x348 : List W := [w541200, w992, w31744, w33825, w67679, w169125, w1024264]
def s6x349 : List W := [w541200, w992, w31744, w33825, w67679, w202975, w1024264]
def s6x350 : List W := [w541200, w992, w33825, w67679, w135300, w1024264, w1047552]
def s6x351 : List W := [w541200, w270600, w34785, w64545, w67679, w135300, w1015808]
def s6x352 : List W := [w541200, w270600, w33825, w34785, w67679, w135300, w1047552]
def s6x353 : List W := [w541200, w270600, w31744, w34785, w67679, w135300, w1016865]
def s6x354 : List W := [w541200, w270600, w992, w33825, w67679, w136164, w1047552]
def s6x355 : List W := [w541200, w270600, w992, w64545, w67679, w169125, w1015808]
def s6x356 : List W := [w541200, w270600, w992, w64545, w67679, w135300, w1016865]
def s6x357 : List W := [w541200, w270600, w992, w33825, w67679, w135300, w1047585]
def s6x358 : List W := [w270600, w992, w33825, w67679, w135300, w1047552, w1048080]
def s6x359 : List W := [w541200, w992, w33825, w67679, w135300, w1047552, w1047816]
def s6x360 : List W := [w541200, w270600, w992, w33825, w67679, w169125, w1047552]
def s6x361 : List W := [w541200, w270600, w992, w33825, w67679, w202975, w1047552]
def s6x362 : List W := [w541200, w270600, w992, w33825, w67679, w135168, w1047552]
def s6x363 : List W := [w541200, w270600, w992, w31744, w67679, w169125, w1016865]
def s6x364 : List W := [w541200, w992, w294152, w33825, w67679, w135327, w1015808]
def s6x365 : List W := [w541200, w992, w31744, w33825, w67679, w135327, w1024264]
def s6x366 : List W := [w541200, w270600, w992, w33825, w67679, w135327, w1047552]
def s6x367 : List W := [w541200, w31, w992, w33825, w67679, w135300, w1047816]
def s6x368 : List W := [w541200, w294152, w33825, w67650, w67679, w136164, w1015808]
def s6x369 : List W := [w541200, w992, w33825, w67650, w67679, w135300, w1047816]
def s6x370 : List W := [w541200, w992, w294152, w33825, w67679, w202950, w1015808]
def s6x371 : List W := [w541200, w992, w294152, w33825, w67650, w202975, w1015808]
def s6x372 : List W := [w541200, w31744, w33825, w67650, w67679, w136164, w1024264]
def s6x373 : List W := [w541200, w992, w31744, w33825, w67679, w202950, w1024264]
def s6x374 : List W := [w541200, w992, w31744, w33825, w67650, w202975, w1024264]
def s6x375 : List W := [w541200, w270600, w33825, w67650, w67679, w136164, w1047552]
def s6x376 : List W := [w541200, w270600, w992, w33825, w67679, w202950, w1047552]
def s6x377 : List W := [w541200, w270600, w992, w33825, w67650, w202975, w1047552]
def s6x378 : List W := [w992, w294152, w818968, w33825, w67650, w135327, w1015808]
def s6x379 : List W := [w541200, w294152, w33825, w34785, w67650, w135327, w1015808]
def s6x380 : List W := [w541200, w992, w33825, w326953, w67650, w135327, w1015808]
def s6x381 : List W := [w541200, w992, w33825, w67650, w135327, w1047816]
def s6x382 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1047816]
def s6x383 : List W := [w541200, w992, w33825, w67650, w135327, w1015808, w1047816]
def s6x384 : List W := [w541200, w992, w294152, w33825, w101475, w135327, w1015808]
def s6x385 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1016865]
def s6x386 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1024264]
def s6x387 : List W := [w541200, w270600, w992, w33825, w67650, w135327, w1047816]
def s6x388 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1047552]
def s6x389 : List W := [w541200, w992, w31744, w33825, w67650, w135327, w1047816]
def s6x390 : List W := [w541200, w31744, w304425, w34785, w67650, w135327, w1015808]
def s6x391 : List W := [w541200, w992, w33825, w304425, w67650, w135327, w1047552]
def s6x392 : List W := [w541200, w992, w31744, w304425, w101475, w135327, w1015808]
def s6x393 : List W := [w541200, w992, w31744, w33825, w67650, w135327, w1025321]
def s6x394 : List W := [w992, w31744, w33825, w67650, w135327, w1024264, w1041176]
def s6x395 : List W := [w541200, w31744, w33825, w34785, w67650, w135327, w1024264]
def s6x396 : List W := [w541200, w992, w33825, w64545, w67650, w135327, w1024264]
def s6x397 : List W := [w541200, w992, w33825, w67650, w135327, w1024264, w1047816]
def s6x398 : List W := [w541200, w992, w31744, w33825, w101475, w135327, w1024264]
def s6x399 : List W := [w541200, w992, w33825, w67650, w135327, w1024264, w1047552]
def s6x400 : List W := [w541200, w270600, w34785, w64545, w67650, w135327, w1015808]
def s6x401 : List W := [w541200, w270600, w33825, w34785, w67650, w135327, w1047552]
def s6x402 : List W := [w541200, w270600, w31744, w34785, w101475, w135327, w1015808]
def s6x403 : List W := [w541200, w270600, w31744, w34785, w67650, w135327, w1016865]
def s6x404 : List W := [w541200, w270600, w992, w64545, w101475, w135327, w1015808]
def s6x405 : List W := [w541200, w270600, w992, w64545, w67650, w135327, w1016865]
def s6x406 : List W := [w541200, w270600, w992, w33825, w67650, w135327, w1047585]
def s6x407 : List W := [w270600, w992, w33825, w67650, w135327, w1047552, w1048080]
def s6x408 : List W := [w541200, w992, w33825, w67650, w135327, w1047552, w1047816]
def s6x409 : List W := [w541200, w270600, w992, w33825, w101475, w135327, w1047552]
def s6x410 : List W := [w541200, w270600, w992, w31744, w101475, w135327, w1016865]
def s6x411 : List W := [w541200, w31, w992, w33825, w67650, w135327, w1047816]
def s6x412 : List W := [w541200, w294152, w33825, w67650, w135327, w136164, w1015808]
def s6x413 : List W := [w541200, w992, w33825, w67650, w135300, w135327, w1047816]
def s6x414 : List W := [w541200, w31744, w33825, w67650, w135327, w136164, w1024264]
def s6x415 : List W := [w541200, w270600, w33825, w67650, w135327, w136164, w1047552]
def s6x416 : List W := [w31, w294152, w818968, w33825, w67650, w136164, w1015808]
def s6x417 : List W := [w31, w992, w818968, w33825, w67650, w135300, w1047816]
def s6x418 : List W := [w541200, w31, w34785, w326953, w67650, w135300, w1015808]
def s6x419 : List W := [w541200, w31, w33825, w34785, w67650, w135300, w1047816]
def s6x420 : List W := [w541200, w31, w294152, w34785, w101475, w135300, w1015808]
def s6x421 : List W := [w541200, w31, w294152, w34785, w67650, w135300, w1016865]
def s6x422 : List W := [w541200, w31, w294152, w33825, w67650, w169957, w1015808]
def s6x423 : List W := [w541200, w31, w33825, w326953, w67650, w136164, w1015808]
def s6x424 : List W := [w541200, w31, w33825, w67650, w136164, w1047816]
def s6x425 : List W := [w541200, w31, w294152, w33825, w67650, w136164, w1047816]
def s6x426 : List W := [w541200, w31, w33825, w67650, w136164, w1015808, w1047816]
def s6x427 : List W := [w541200, w31, w294152, w33825, w101475, w136164, w1015808]
def s6x428 : List W := [w541200, w31, w294152, w33825, w67650, w136164, w1016865]
def s6x429 : List W := [w541200, w31, w992, w33825, w67650, w136164, w1047816]
def s6x430 : List W := [w541200, w31, w33825, w67650, w135300, w136164, w1047816]
def s6x431 : List W := [w541200, w31, w992, w326953, w101475, w135300, w1015808]
def s6x432 : List W := [w541200, w31, w992, w326953, w67650, w169125, w1015808]
def s6x433 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1047849]
def s6x434 : List W := [w31, w992, w33825, w67650, w135300, w1047816, w1048344]
def s6x435 : List W := [w541200, w31, w992, w33825, w101475, w135300, w1047816]
def s6x436 : List W := [w541200, w31, w992, w33825, w67650, w169125, w1047816]
def s6x437 : List W := [w541200, w31, w992, w33825, w67650, w202950, w1047816]
def s6x438 : List W := [w541200, w31, w992, w33825, w67650, w135168, w1047816]
def s6x439 : List W := [w541200, w31, w992, w294152, w101475, w169125, w1015808]
def s6x440 : List W := [w541200, w31, w992, w294152, w101475, w135300, w1016865]
def s6x441 : List W := [w541200, w31, w992, w294152, w67650, w169125, w1016865]
def s6x442 : List W := [w541200, w31, w294152, w33825, w67650, w136164, w1024264]
def s6x443 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1047816]
def s6x444 : List W := [w541200, w31, w270600, w33825, w67650, w136164, w1047816]
def s6x445 : List W := [w541200, w31, w294152, w33825, w67650, w136164, w1047552]
def s6x446 : List W := [w541200, w31, w31744, w33825, w67650, w136164, w1047816]
def s6x447 : List W := [w541200, w31, w304425, w34785, w67650, w135300, w1047552]
def s6x448 : List W := [w541200, w31, w31744, w34785, w67650, w135300, w1025321]
def s6x449 : List W := [w541200, w31, w31744, w304425, w67650, w169957, w1015808]
def s6x450 : List W := [w541200, w31, w33825, w304425, w67650, w136164, w1047552]
def s6x451 : List W := [w541200, w31, w31744, w304425, w101475, w136164, w1015808]
def s6x452 : List W := [w541200, w31, w31744, w33825, w67650, w136164, w1025321]
def s6x453 : List W := [w541200, w31, w992, w304425, w101475, w135300, w1047552]
def s6x454 : List W := [w541200, w31, w992, w304425, w67650, w169125, w1047552]
def s6x455 : List W := [w541200, w31, w992, w31744, w101475, w135300, w1025321]
def s6x456 : List W := [w541200, w31, w992, w31744, w67650, w169125, w1025321]
def s6x457 : List W := [w31, w31744, w33825, w67650, w136164, w1024264, w1041176]
def s6x458 : List W := [w31, w992, w33825, w67650, w135300, w1041176, w1047816]
def s6x459 : List W := [w541200, w31, w34785, w64545, w67650, w135300, w1024264]
def s6x460 : List W := [w541200, w31, w31744, w34785, w101475, w135300, w1024264]
def s6x461 : List W := [w541200, w31, w31744, w33825, w67650, w169957, w1024264]
def s6x462 : List W := [w541200, w31, w33825, w64545, w67650, w136164, w1024264]
def s6x463 : List W := [w541200, w31, w33825, w67650, w136164, w1024264, w1047816]
def s6x464 : List W := [w541200, w31, w31744, w33825, w101475, w136164, w1024264]
def s6x465 : List W := [w541200, w31, w992, w64545, w101475, w135300, w1024264]
def s6x466 : List W := [w541200, w31, w992, w64545, w67650, w169125, w1024264]
def s6x467 : List W := [w541200, w31, w992, w31744, w101475, w169125, w1024264]
def s6x468 : List W := [w541200, w31, w33825, w67650, w136164, w1024264, w1047552]
def s6x469 : List W := [w541200, w31, w270600, w64545, w67650, w169957, w1015808]
def s6x470 : List W := [w541200, w31, w270600, w34785, w67650, w135300, w1047585]
def s6x471 : List W := [w541200, w31, w270600, w34785, w101475, w135300, w1047552]
def s6x472 : List W := [w541200, w31, w270600, w33825, w67650, w169957, w1047552]
def s6x473 : List W := [w541200, w31, w270600, w31744, w101475, w169957, w1015808]
def s6x474 : List W := [w541200, w31, w270600, w31744, w67650, w169957, w1016865]
def s6x475 : List W := [w541200, w31, w270600, w64545, w101475, w136164, w1015808]
def s6x476 : List W := [w541200, w31, w270600, w64545, w67650, w136164, w1016865]
def s6x477 : List W := [w541200, w31, w270600, w33825, w67650, w136164, w1047585]
def s6x478 : List W := [w31, w270600, w33825, w67650, w136164, w1047552, w1048080]
def s6x479 : List W := [w541200, w31, w33825, w67650, w136164, w1047552, w1047816]
def s6x480 : List W := [w541200, w31, w270600, w33825, w101475, w136164, w1047552]
def s6x481 : List W := [w541200, w31, w270600, w31744, w101475, w136164, w1016865]
def s6x482 : List W := [w541200, w31, w270600, w992, w101475, w135300, w1047585]
def s6x483 : List W := [w541200, w31, w270600, w992, w67650, w169125, w1047585]
def s6x484 : List W := [w31, w992, w33825, w67650, w135300, w1048080, w1047816]
def s6x485 : List W := [w541200, w31, w270600, w992, w101475, w169125, w1047552]
def s6x486 : List W := [w541200, w31, w270600, w992, w33825, w67650, w202752]
def s6x487 : List W := [w541200, w270600, w992, w33825, w67650, w135199, w1047552]
def s6x488 : List W := [w541200, w31, w270600, w33825, w67650, w136160, w1047552]
def s6x489 : List W := [w541200, w31, w270600, w992, w67650, w168993, w1047552]
def s6x490 : List W := [w541200, w31, w270600, w992, w33825, w202818, w1047552]
def s7x0 : List W := [w31, w270616, w992, w31744, w33825, w67650, w135300, w1015808]
def s7x1 : List W := [w31, w270600, w1008, w31744, w33825, w67650, w135300, w1015808]
def s7x2 : List W := [w31, w270600, w992, w31760, w33825, w67650, w135300, w1015808]
def s7x3 : List W := [w31, w270600, w992, w31744, w33841, w67650, w135300, w1015808]
def s7x4 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1015824]
def s7x5 : List W := [w16, w270600, w992, w31744, w33825, w67679, w135300, w1015808]
def s7x6 : List W := [w16, w270600, w992, w31744, w33825, w67650, w135327, w1015808]
def s7x7 : List W := [w16, w31, w992, w294152, w33825, w67650, w135300, w1015808]
def s7x8 : List W := [w16, w31, w992, w31744, w33825, w67650, w135300, w1024264]
def s7x9 : List W := [w16, w31, w270600, w31744, w33825, w67650, w136164, w1015808]
def s7x10 : List W := [w16, w31, w270600, w992, w33825, w67650, w135300, w1047552]
def s7x11 : List W := [w24, w270600, w992, w31744, w33825, w67650, w135300, w1015808]
def s7x12 : List W := [w270600, w811800, w992, w31744, w33825, w67679, w135300, w1015808]
def s7x13 : List W := [w270600, w811800, w992, w31744, w33825, w67650, w135327, w1015808]
def s7x14 : List W := [w31, w811800, w992, w294152, w33825, w67650, w135300, w1015808]
def s7x15 : List W := [w31, w811800, w992, w31744, w33825, w67650, w135300, w1024264]
def s7x16 : List W := [w31, w270600, w992, w818968, w33825, w67650, w135300, w1015808]
def s7x17 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1041176]
def s7x18 : List W := [w31, w270600, w811800, w31744, w33825, w67650, w136164, w1015808]
def s7x19 : List W := [w31, w270600, w811800, w992, w33825, w67650, w135300, w1047552]
def s7x20 : List W := [w270600, w541680, w31744, w33825, w33855, w67650, w135300, w1015808]
def s7x21 : List W := [w270600, w541680, w31744, w33825, w67679, w135300, w1015808]
def s7x22 : List W := [w31, w270600, w541680, w31744, w33825, w67679, w135300, w1015808]
def s7x23 : List W := [w270600, w541680, w31744, w33825, w67650, w67679, w135300, w1015808]
def s7x24 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135327, w1015808]
def s7x25 : List W := [w31, w270600, w541680, w294152, w33825, w67650, w135300, w1015808]
def s7x26 : List W := [w31, w541680, w31744, w33825, w304425, w67650, w135300, w1015808]
def s7x27 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135300, w1024264]
def s7x28 : List W := [w31, w270600, w31744, w33825, w575473, w67650, w135300, w1015808]
def s7x29 : List W := [w31, w270600, w541680, w33825, w64545, w67650, w135300, w1015808]
def s7x30 : List W := [w31, w270600, w541680, w33825, w67650, w135300, w1047552]
def s7x31 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135300, w1047552]
def s7x32 : List W := [w31, w270600, w541680, w33825, w67650, w135300, w1015808, w1047552]
def s7x33 : List W := [w31, w270600, w541680, w31744, w33825, w101475, w135300, w1015808]
def s7x34 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w169125, w1015808]
def s7x35 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135300, w1016865]
def s7x36 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w202950, w1015808]
def s7x37 : List W := [w31, w270600, w541680, w556560, w33825, w67650, w135300, w1015808]
def s7x38 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135300, w1032720]
def s7x39 : List W := [w541200, w270600, w541680, w31744, w33825, w67679, w135300, w1015808]
def s7x40 : List W := [w541200, w270600, w541680, w31744, w33825, w67650, w135327, w1015808]
def s7x41 : List W := [w541200, w31, w270600, w541680, w33825, w67650, w135300, w1047552]
def s7x42 : List W := [w270600, w992, w541680, w31744, w33825, w67679, w135300, w1015808]
def s7x43 : List W := [w31, w992, w541680, w294152, w33825, w67650, w135300, w1015808]
def s7x44 : List W := [w31, w992, w541680, w31744, w33825, w67650, w135300, w1024264]
def s7x45 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w136164, w1015808]
def s7x46 : List W := [w31, w270600, w992, w541680, w33825, w67650, w135300, w1047552]
def s7x47 : List W := [w270600, w992, w556560, w33825, w33855, w67650, w135300, w1015808]
def s7x48 : List W := [w270600, w992, w556560, w33825, w67679, w135300, w1015808]
def s7x49 : List W := [w31, w270600, w992, w556560, w33825, w67679, w135300, w1015808]
def s7x50 : List W := [w270600, w992, w556560, w33825, w67650, w67679, w135300, w1015808]
def s7x51 : List W := [w270600, w992, w556560, w33825, w67650, w135327, w1015808]
def s7x52 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135327, w1015808]
def s7x53 : List W := [w270600, w992, w556560, w33825, w67650, w135300, w135327, w1015808]
def s7x54 : List W := [w31, w992, w556560, w33825, w304425, w67650, w135300, w1015808]
def s7x55 : List W := [w31, w992, w556560, w33825, w67650, w135300, w1024264]
def s7x56 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1024264]
def s7x57 : List W := [w31, w992, w556560, w33825, w67650, w135300, w1015808, w1024264]
def s7x58 : List W := [w31, w270600, w556560, w33825, w34785, w67650, w135300, w1015808]
def s7x59 : List W := [w31, w270600, w556560, w33825, w67650, w135300, w136164, w1015808]
def s7x60 : List W := [w31, w270600, w992, w33825, w589361, w67650, w135300, w1015808]
def s7x61 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1048080]
def s7x62 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1048080]
def s7x63 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1015808, w1048080]
def s7x64 : List W := [w31, w270600, w992, w556560, w33825, w101475, w135300, w1015808]
def s7x65 : List W := [w31, w270600, w992, w556560, w33825, w67650, w169125, w1015808]
def s7x66 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1016865]
def s7x67 : List W := [w31, w270600, w992, w556560, w33825, w67650, w202950, w1015808]
def s7x68 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1032720]
def s7x69 : List W := [w541200, w270600, w992, w556560, w33825, w67679, w135300, w1015808]
def s7x70 : List W := [w541200, w270600, w992, w556560, w33825, w67650, w135327, w1015808]
def s7x71 : List W := [w541200, w31, w992, w556560, w33825, w67650, w135300, w1024264]
def s7x72 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135300, w1048080]
def s7x73 : List W := [w270600, w992, w31744, w556560, w33825, w67679, w135300, w1015808]
def s7x74 : List W := [w270600, w992, w31744, w556560, w33825, w67650, w135327, w1015808]
def s7x75 : List W := [w31, w992, w556560, w294152, w33825, w67650, w135300, w1015808]
def s7x76 : List W := [w31, w992, w31744, w556560, w33825, w67650, w135300, w1024264]
def s7x77 : List W := [w31, w270600, w31744, w556560, w33825, w67650, w136164, w1015808]
def s7x78 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1047552]
def s7x79 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1048080]
def s7x80 : List W := [w270600, w992, w31744, w575025, w33855, w67650, w135300, w1015808]
def s7x81 : List W := [w270600, w992, w31744, w33825, w575025, w67679, w135300, w1015808]
def s7x82 : List W := [w270600, w992, w31744, w33825, w575025, w67650, w135327, w1015808]
def s7x83 : List W := [w31, w992, w294152, w33825, w575025, w67650, w135300, w1015808]
def s7x84 : List W := [w31, w992, w31744, w575025, w304425, w67650, w135300, w1015808]
def s7x85 : List W := [w31, w992, w31744, w33825, w575025, w67650, w135300, w1024264]
def s7x86 : List W := [w31, w270600, w31744, w33825, w575025, w67650, w136164, w1015808]
def s7x87 : List W := [w31, w270600, w992, w33825, w575025, w67650, w135300, w1047552]
def s7x88 : List W := [w31, w270600, w992, w31744, w575025, w101475, w135300, w1015808]
def s7x89 : List W := [w31, w270600, w992, w31744, w575025, w67650, w169125, w1015808]
def s7x90 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1033777]
def s7x91 : List W := [w270600, w992, w31744, w33825, w33855, w67650, w135300, w1032720]
def s7x92 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1032720]
def s7x93 : List W := [w31, w270600, w992, w31744, w33825, w67679, w135300, w1032720]
def s7x94 : List W := [w270600, w992, w31744, w33825, w67650, w67679, w135300, w1032720]
def s7x95 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1032720]
def s7x96 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135327, w1032720]
def s7x97 : List W := [w270600, w992, w31744, w33825, w67650, w135300, w135327, w1032720]
def s7x98 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1032720]
def s7x99 : List W := [w31, w270600, w992, w294152, w33825, w67650, w135300, w1032720]
def s7x100 : List W := [w31, w992, w31744, w294152, w33825, w67650, w135300, w1032720]
def s7x101 : List W := [w31, w992, w31744, w33825, w304425, w67650, w135300, w1032720]
def s7x102 : List W := [w31, w270600, w31744, w33825, w34785, w67650, w135300, w1032720]
def s7x103 : List W := [w31, w270600, w31744, w33825, w67650, w135300, w136164, w1032720]
def s7x104 : List W := [w31, w270600, w992, w33825, w64545, w67650, w135300, w1032720]
def s7x105 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1032720, w1048080]
def s7x106 : List W := [w31, w270600, w992, w31744, w33825, w101475, w135300, w1032720]
def s7x107 : List W := [w31, w270600, w992, w31744, w33825, w67650, w169125, w1032720]
def s7x108 : List W := [w31, w270600, w992, w31744, w33825, w67650, w202950, w1032720]
def s7x109 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135300, w1032720]
def s7x110 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135327, w1032720]
def s7x111 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1032720]
def s7x112 : List W := [w270600, w992, w31744, w33825, w67679, w135300, w1015808, w1032720]
def s7x113 : List W := [w270600, w992, w31744, w33825, w67650, w135327, w1015808, w1032720]
def s7x114 : List W := [w31, w992, w294152, w33825, w67650, w135300, w1015808, w1032720]
def s7x115 : List W := [w31, w992, w31744, w33825, w67650, w135300, w1032720, w1024264]
def s7x116 : List W := [w31, w270600, w31744, w33825, w67650, w136164, w1015808, w1032720]
def s7x117 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1032720, w1047552]
def s7x118 : List W := [w541200, w992, w294152, w33825, w33855, w67650, w135300, w1015808]
def s7x119 : List W := [w541200, w992, w31744, w33855, w304425, w67650, w135300, w1015808]
def s7x120 : List W := [w541200, w992, w31744, w33825, w33855, w67650, w135300, w1024264]
def s7x121 : List W := [w541200, w270600, w31744, w33855, w34785, w67650, w135300, w1015808]
def s7x122 : List W := [w541200, w270600, w31744, w33825, w33855, w67650, w136164, w1015808]
def s7x123 : List W := [w541200, w270600, w992, w33855, w64545, w67650, w135300, w1015808]
def s7x124 : List W := [w541200, w270600, w992, w33825, w33855, w67650, w135300, w1047552]
def s7x125 : List W := [w541200, w270600, w992, w31744, w33855, w67650, w135300, w1016865]
def s7x126 : List W := [w541200, w270600, w992, w31744, w33825, w101503, w135300, w1015808]
def s7x127 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w169151, w1015808]
def s7x128 : List W := [w541200, w992, w294152, w33825, w67679, w135300, w1015808]
def s7x129 : List W := [w541200, w270600, w992, w294152, w33825, w67679, w135300, w1015808]
def s7x130 : List W := [w541200, w992, w31744, w294152, w33825, w67679, w135300, w1015808]
def s7x131 : List W := [w541200, w992, w31744, w33825, w304425, w67679, w135300, w1015808]
def s7x132 : List W := [w541200, w992, w31744, w33825, w67679, w135300, w1024264]
def s7x133 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135300, w1024264]
def s7x134 : List W := [w541200, w992, w31744, w33825, w67679, w135300, w1015808, w1024264]
def s7x135 : List W := [w541200, w270600, w31744, w33825, w34785, w67679, w135300, w1015808]
def s7x136 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w136164, w1015808]
def s7x137 : List W := [w541200, w270600, w992, w33825, w64545, w67679, w135300, w1015808]
def s7x138 : List W := [w541200, w270600, w992, w33825, w67679, w135300, w1047552]
def s7x139 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135300, w1047552]
def s7x140 : List W := [w541200, w270600, w992, w33825, w67679, w135300, w1015808, w1047552]
def s7x141 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w169125, w1015808]
def s7x142 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135300, w1016865]
def s7x143 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w202975, w1015808]
def s7x144 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135327, w1015808]
def s7x145 : List W := [w541200, w31, w992, w294152, w33825, w67679, w135300, w1015808]
def s7x146 : List W := [w541200, w31, w992, w31744, w33825, w67679, w135300, w1024264]
def s7x147 : List W := [w541200, w31, w270600, w992, w33825, w67679, w135300, w1047552]
def s7x148 : List W := [w541200, w992, w294152, w33825, w67650, w67679, w135300, w1015808]
def s7x149 : List W := [w541200, w992, w31744, w33825, w67650, w67679, w135300, w1024264]
def s7x150 : List W := [w541200, w270600, w31744, w33825, w67650, w67679, w136164, w1015808]
def s7x151 : List W := [w541200, w270600, w992, w33825, w67650, w67679, w135300, w1047552]
def s7x152 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w202950, w1015808]
def s7x153 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w202975, w1015808]
def s7x154 : List W := [w541200, w992, w294152, w33825, w67650, w135327, w1015808]
def s7x155 : List W := [w541200, w270600, w992, w294152, w33825, w67650, w135327, w1015808]
def s7x156 : List W := [w541200, w992, w31744, w294152, w33825, w67650, w135327, w1015808]
def s7x157 : List W := [w541200, w992, w31744, w33825, w304425, w67650, w135327, w1015808]
def s7x158 : List W := [w541200, w992, w31744, w33825, w67650, w135327, w1024264]
def s7x159 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135327, w1024264]
def s7x160 : List W := [w541200, w992, w31744, w33825, w67650, w135327, w1015808, w1024264]
def s7x161 : List W := [w541200, w270600, w31744, w33825, w34785, w67650, w135327, w1015808]
def s7x162 : List W := [w541200, w270600, w992, w33825, w64545, w67650, w135327, w1015808]
def s7x163 : List W := [w541200, w270600, w992, w33825, w67650, w135327, w1047552]
def s7x164 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135327, w1047552]
def s7x165 : List W := [w541200, w270600, w992, w33825, w67650, w135327, w1015808, w1047552]
def s7x166 : List W := [w541200, w270600, w992, w31744, w33825, w101475, w135327, w1015808]
def s7x167 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135327, w1016865]
def s7x168 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135327, w1015808]
def s7x169 : List W := [w541200, w31, w992, w31744, w33825, w67650, w135327, w1024264]
def s7x170 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135327, w1047552]
def s7x171 : List W := [w541200, w992, w294152, w33825, w67650, w135300, w135327, w1015808]
def s7x172 : List W := [w541200, w992, w31744, w33825, w67650, w135300, w135327, w1024264]
def s7x173 : List W := [w541200, w270600, w31744, w33825, w67650, w135327, w136164, w1015808]
def s7x174 : List W := [w541200, w270600, w992, w33825, w67650, w135300, w135327, w1047552]
def s7x175 : List W := [w31, w992, w294152, w818968, w33825, w67650, w135300, w1015808]
def s7x176 : List W := [w541200, w31, w294152, w33825, w34785, w67650, w135300, w1015808]
def s7x177 : List W := [w541200, w31, w294152, w33825, w67650, w136164, w1015808]
def s7x178 : List W := [w541200, w31, w992, w294152, w33825, w67650, w136164, w1015808]
def s7x179 : List W := [w541200, w31, w294152, w33825, w67650, w135300, w136164, w1015808]
def s7x180 : List W := [w541200, w31, w992, w33825, w326953, w67650, w135300, w1015808]
def s7x181 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1047816]
def s7x182 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1047816]
def s7x183 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1015808, w1047816]
def s7x184 : List W := [w541200, w31, w992, w294152, w33825, w101475, w135300, w1015808]
def s7x185 : List W := [w541200, w31, w992, w294152, w33825, w67650, w169125, w1015808]
def s7x186 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1016865]
def s7x187 : List W := [w541200, w31, w992, w294152, w33825, w67650, w202950, w1015808]
def s7x188 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1024264]
def s7x189 : List W := [w541200, w31, w270600, w294152, w33825, w67650, w136164, w1015808]
def s7x190 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135300, w1047816]
def s7x191 : List W := [w541200, w31, w31744, w294152, w33825, w67650, w136164, w1015808]
def s7x192 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1047552]
def s7x193 : List W := [w541200, w31, w992, w31744, w33825, w67650, w135300, w1047816]
def s7x194 : List W := [w541200, w31, w31744, w304425, w34785, w67650, w135300, w1015808]
def s7x195 : List W := [w541200, w31, w31744, w33825, w304425, w67650, w136164, w1015808]
def s7x196 : List W := [w541200, w31, w992, w33825, w304425, w67650, w135300, w1047552]
def s7x197 : List W := [w541200, w31, w992, w31744, w304425, w101475, w135300, w1015808]
def s7x198 : List W := [w541200, w31, w992, w31744, w304425, w67650, w169125, w1015808]
def s7x199 : List W := [w541200, w31, w992, w31744, w33825, w67650, w135300, w1025321]
def s7x200 : List W := [w31, w992, w31744, w33825, w67650, w135300, w1024264, w1041176]
def s7x201 : List W := [w541200, w31, w31744, w33825, w34785, w67650, w135300, w1024264]
def s7x202 : List W := [w541200, w31, w31744, w33825, w67650, w136164, w1024264]
def s7x203 : List W := [w541200, w31, w992, w31744, w33825, w67650, w136164, w1024264]
def s7x204 : List W := [w541200, w31, w31744, w33825, w67650, w135300, w136164, w1024264]
def s7x205 : List W := [w541200, w31, w992, w33825, w64545, w67650, w135300, w1024264]
def s7x206 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1024264, w1047816]
def s7x207 : List W := [w541200, w31, w992, w31744, w33825, w101475, w135300, w1024264]
def s7x208 : List W := [w541200, w31, w992, w31744, w33825, w67650, w169125, w1024264]
def s7x209 : List W := [w541200, w31, w992, w31744, w33825, w67650, w202950, w1024264]
def s7x210 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w136164, w1024264]
def s7x211 : List W := [w541200, w31, w31744, w33825, w67650, w136164, w1015808, w1024264]
def s7x212 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1024264, w1047552]
def s7x213 : List W := [w541200, w31, w270600, w34785, w64545, w67650, w135300, w1015808]
def s7x214 : List W := [w541200, w31, w270600, w33825, w34785, w67650, w135300, w1047552]
def s7x215 : List W := [w541200, w31, w270600, w31744, w34785, w101475, w135300, w1015808]
def s7x216 : List W := [w541200, w31, w270600, w31744, w34785, w67650, w135300, w1016865]
def s7x217 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w169957, w1015808]
def s7x218 : List W := [w541200, w31, w270600, w33825, w64545, w67650, w136164, w1015808]
def s7x219 : List W := [w541200, w31, w270600, w33825, w67650, w136164, w1047552]
def s7x220 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w136164, w1047552]
def s7x221 : List W := [w541200, w31, w270600, w33825, w67650, w136164, w1015808, w1047552]
def s7x222 : List W := [w541200, w31, w270600, w31744, w33825, w101475, w136164, w1015808]
def s7x223 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w136164, w1016865]
def s7x224 : List W := [w541200, w31, w270600, w992, w33825, w67650, w136164, w1047552]
def s7x225 : List W := [w541200, w31, w270600, w33825, w67650, w135300, w136164, w1047552]
def s7x226 : List W := [w541200, w31, w270600, w992, w64545, w101475, w135300, w1015808]
def s7x227 : List W := [w541200, w31, w270600, w992, w64545, w67650, w169125, w1015808]
def s7x228 : List W := [w541200, w31, w270600, w992, w64545, w67650, w135300, w1016865]
def s7x229 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135300, w1047585]
def s7x230 : List W := [w31, w270600, w992, w33825, w67650, w135300, w1047552, w1048080]
def s7x231 : List W := [w541200, w31, w992, w33825, w67650, w135300, w1047552, w1047816]
def s7x232 : List W := [w541200, w31, w270600, w992, w33825, w101475, w135300, w1047552]
def s7x233 : List W := [w541200, w31, w270600, w992, w33825, w67650, w169125, w1047552]
def s7x234 : List W := [w541200, w31, w270600, w992, w33825, w67650, w202950, w1047552]
def s7x235 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135168, w1047552]
def s7x236 : List W := [w541200, w31, w270600, w992, w31744, w101475, w169125, w1015808]
def s7x237 : List W := [w541200, w31, w270600, w992, w31744, w101475, w135300, w1016865]
def s7x238 : List W := [w541200, w31, w270600, w992, w31744, w67650, w169125, w1016865]
def s8x0 : List W := [w16, w31, w270600, w992, w31744, w33825, w67650, w135300, w1015808]
def s8x1 : List W := [w31, w270600, w811800, w992, w31744, w33825, w67650, w135300, w1015808]
def s8x2 : List W := [w31, w270600, w541680, w31744, w33825, w67650, w135300, w1015808]
def s8x3 : List W := [w541200, w31, w270600, w541680, w31744, w33825, w67650, w135300, w1015808]
def s8x4 : List W := [w31, w270600, w992, w541680, w31744, w33825, w67650, w135300, w1015808]
def s8x5 : List W := [w31, w270600, w992, w556560, w33825, w67650, w135300, w1015808]
def s8x6 : List W := [w541200, w31, w270600, w992, w556560, w33825, w67650, w135300, w1015808]
def s8x7 : List W := [w31, w270600, w992, w31744, w556560, w33825, w67650, w135300, w1015808]
def s8x8 : List W := [w31, w270600, w992, w31744, w33825, w575025, w67650, w135300, w1015808]
def s8x9 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1032720]
def s8x10 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135300, w1032720]
def s8x11 : List W := [w31, w270600, w992, w31744, w33825, w67650, w135300, w1015808, w1032720]
def s8x12 : List W := [w541200, w270600, w992, w31744, w33825, w33855, w67650, w135300, w1015808]
def s8x13 : List W := [w541200, w270600, w992, w31744, w33825, w67679, w135300, w1015808]
def s8x14 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67679, w135300, w1015808]
def s8x15 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w67679, w135300, w1015808]
def s8x16 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135327, w1015808]
def s8x17 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135327, w1015808]
def s8x18 : List W := [w541200, w270600, w992, w31744, w33825, w67650, w135300, w135327, w1015808]
def s8x19 : List W := [w541200, w31, w992, w294152, w33825, w67650, w135300, w1015808]
def s8x20 : List W := [w541200, w31, w270600, w992, w294152, w33825, w67650, w135300, w1015808]
def s8x21 : List W := [w541200, w31, w992, w31744, w294152, w33825, w67650, w135300, w1015808]
def s8x22 : List W := [w541200, w31, w992, w31744, w33825, w304425, w67650, w135300, w1015808]
def s8x23 : List W := [w541200, w31, w992, w31744, w33825, w67650, w135300, w1024264]
def s8x24 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135300, w1024264]
def s8x25 : List W := [w541200, w31, w992, w31744, w33825, w67650, w135300, w1015808, w1024264]
def s8x26 : List W := [w541200, w31, w270600, w31744, w33825, w34785, w67650, w135300, w1015808]
def s8x27 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w136164, w1015808]
def s8x28 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w136164, w1015808]
def s8x29 : List W := [w541200, w31, w270600, w31744, w33825, w67650, w135300, w136164, w1015808]
def s8x30 : List W := [w541200, w31, w270600, w992, w33825, w64545, w67650, w135300, w1015808]
def s8x31 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135300, w1047552]
def s8x32 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135300, w1047552]
def s8x33 : List W := [w541200, w31, w270600, w992, w33825, w67650, w135300, w1015808, w1047552]
def s8x34 : List W := [w541200, w31, w270600, w992, w31744, w33825, w101475, w135300, w1015808]
def s8x35 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w169125, w1015808]
def s8x36 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135300, w1016865]
def s8x37 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w202950, w1015808]
def s9x0 : List W := [w541200, w31, w270600, w992, w31744, w33825, w67650, w135300, w1015808]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x0 : loses 5 s5x0 :=
  leaf 5 s5x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1 : loses 5 s5x1 :=
  leaf 5 s5x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x2 : loses 5 s5x2 :=
  leaf 5 s5x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x3 : loses 5 s5x3 :=
  leaf 5 s5x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x4 : loses 5 s5x4 :=
  leaf 5 s5x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x5 : loses 5 s5x5 :=
  leaf 5 s5x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x6 : loses 5 s5x6 :=
  leaf 5 s5x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x7 : loses 5 s5x7 :=
  leaf 5 s5x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x8 : loses 5 s5x8 :=
  leaf 5 s5x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x9 : loses 5 s5x9 :=
  leaf 5 s5x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x10 : loses 5 s5x10 :=
  leaf 5 s5x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x11 : loses 5 s5x11 :=
  leaf 5 s5x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x12 : loses 5 s5x12 :=
  leaf 5 s5x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x13 : loses 5 s5x13 :=
  leaf 5 s5x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x14 : loses 5 s5x14 :=
  leaf 5 s5x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x15 : loses 5 s5x15 :=
  leaf 5 s5x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x16 : loses 5 s5x16 :=
  leaf 5 s5x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x17 : loses 5 s5x17 :=
  leaf 5 s5x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x18 : loses 5 s5x18 :=
  leaf 5 s5x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x19 : loses 5 s5x19 :=
  leaf 5 s5x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x20 : loses 5 s5x20 :=
  leaf 5 s5x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x21 : loses 5 s5x21 :=
  leaf 5 s5x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x22 : loses 5 s5x22 :=
  leaf 5 s5x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x23 : loses 5 s5x23 :=
  leaf 5 s5x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x24 : loses 5 s5x24 :=
  leaf 5 s5x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x25 : loses 5 s5x25 :=
  leaf 5 s5x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x26 : loses 5 s5x26 :=
  leaf 5 s5x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x27 : loses 5 s5x27 :=
  leaf 5 s5x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x28 : loses 5 s5x28 :=
  leaf 5 s5x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x29 : loses 5 s5x29 :=
  leaf 5 s5x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x30 : loses 5 s5x30 :=
  leaf 5 s5x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x31 : loses 5 s5x31 :=
  leaf 5 s5x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x32 : loses 5 s5x32 :=
  leaf 5 s5x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x33 : loses 5 s5x33 :=
  leaf 5 s5x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x34 : loses 5 s5x34 :=
  leaf 5 s5x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x35 : loses 5 s5x35 :=
  leaf 5 s5x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x36 : loses 5 s5x36 :=
  leaf 5 s5x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x37 : loses 5 s5x37 :=
  leaf 5 s5x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x38 : loses 5 s5x38 :=
  leaf 5 s5x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x39 : loses 5 s5x39 :=
  leaf 5 s5x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x40 : loses 5 s5x40 :=
  leaf 5 s5x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x41 : loses 5 s5x41 :=
  leaf 5 s5x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x42 : loses 5 s5x42 :=
  leaf 5 s5x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x43 : loses 5 s5x43 :=
  leaf 5 s5x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x44 : loses 5 s5x44 :=
  leaf 5 s5x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x45 : loses 5 s5x45 :=
  leaf 5 s5x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x46 : loses 5 s5x46 :=
  leaf 5 s5x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x47 : loses 5 s5x47 :=
  leaf 5 s5x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x48 : loses 5 s5x48 :=
  leaf 5 s5x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x49 : loses 5 s5x49 :=
  leaf 5 s5x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x50 : loses 5 s5x50 :=
  leaf 5 s5x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x51 : loses 5 s5x51 :=
  leaf 5 s5x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x52 : loses 5 s5x52 :=
  leaf 5 s5x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x53 : loses 5 s5x53 :=
  leaf 5 s5x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x54 : loses 5 s5x54 :=
  leaf 5 s5x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x55 : loses 5 s5x55 :=
  leaf 5 s5x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x56 : loses 5 s5x56 :=
  leaf 5 s5x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x57 : loses 5 s5x57 :=
  leaf 5 s5x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x58 : loses 5 s5x58 :=
  leaf 5 s5x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x59 : loses 5 s5x59 :=
  leaf 5 s5x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x60 : loses 5 s5x60 :=
  leaf 5 s5x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x61 : loses 5 s5x61 :=
  leaf 5 s5x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x62 : loses 5 s5x62 :=
  leaf 5 s5x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x63 : loses 5 s5x63 :=
  leaf 5 s5x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x64 : loses 5 s5x64 :=
  leaf 5 s5x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x65 : loses 5 s5x65 :=
  leaf 5 s5x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x66 : loses 5 s5x66 :=
  leaf 5 s5x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x67 : loses 5 s5x67 :=
  leaf 5 s5x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x68 : loses 5 s5x68 :=
  leaf 5 s5x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x69 : loses 5 s5x69 :=
  leaf 5 s5x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x70 : loses 5 s5x70 :=
  leaf 5 s5x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x71 : loses 5 s5x71 :=
  leaf 5 s5x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x72 : loses 5 s5x72 :=
  leaf 5 s5x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x73 : loses 5 s5x73 :=
  leaf 5 s5x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x74 : loses 5 s5x74 :=
  leaf 5 s5x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x75 : loses 5 s5x75 :=
  leaf 5 s5x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x76 : loses 5 s5x76 :=
  leaf 5 s5x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x77 : loses 5 s5x77 :=
  leaf 5 s5x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x78 : loses 5 s5x78 :=
  leaf 5 s5x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x79 : loses 5 s5x79 :=
  leaf 5 s5x79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x80 : loses 5 s5x80 :=
  leaf 5 s5x80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x81 : loses 5 s5x81 :=
  leaf 5 s5x81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x82 : loses 5 s5x82 :=
  leaf 5 s5x82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x83 : loses 5 s5x83 :=
  leaf 5 s5x83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x84 : loses 5 s5x84 :=
  leaf 5 s5x84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x85 : loses 5 s5x85 :=
  leaf 5 s5x85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x86 : loses 5 s5x86 :=
  leaf 5 s5x86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x87 : loses 5 s5x87 :=
  leaf 5 s5x87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x88 : loses 5 s5x88 :=
  leaf 5 s5x88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x89 : loses 5 s5x89 :=
  leaf 5 s5x89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x90 : loses 5 s5x90 :=
  leaf 5 s5x90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x91 : loses 5 s5x91 :=
  leaf 5 s5x91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x92 : loses 5 s5x92 :=
  leaf 5 s5x92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x93 : loses 5 s5x93 :=
  leaf 5 s5x93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x94 : loses 5 s5x94 :=
  leaf 5 s5x94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x95 : loses 5 s5x95 :=
  leaf 5 s5x95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x96 : loses 5 s5x96 :=
  leaf 5 s5x96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x97 : loses 5 s5x97 :=
  leaf 5 s5x97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x98 : loses 5 s5x98 :=
  leaf 5 s5x98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x99 : loses 5 s5x99 :=
  leaf 5 s5x99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x100 : loses 5 s5x100 :=
  leaf 5 s5x100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x101 : loses 5 s5x101 :=
  leaf 5 s5x101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x102 : loses 5 s5x102 :=
  leaf 5 s5x102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x103 : loses 5 s5x103 :=
  leaf 5 s5x103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x104 : loses 5 s5x104 :=
  leaf 5 s5x104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x105 : loses 5 s5x105 :=
  leaf 5 s5x105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x106 : loses 5 s5x106 :=
  leaf 5 s5x106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x107 : loses 5 s5x107 :=
  leaf 5 s5x107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x108 : loses 5 s5x108 :=
  leaf 5 s5x108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x109 : loses 5 s5x109 :=
  leaf 5 s5x109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x110 : loses 5 s5x110 :=
  leaf 5 s5x110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x111 : loses 5 s5x111 :=
  leaf 5 s5x111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x112 : loses 5 s5x112 :=
  leaf 5 s5x112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x113 : loses 5 s5x113 :=
  leaf 5 s5x113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x114 : loses 5 s5x114 :=
  leaf 5 s5x114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x115 : loses 5 s5x115 :=
  leaf 5 s5x115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x116 : loses 5 s5x116 :=
  leaf 5 s5x116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x117 : loses 5 s5x117 :=
  leaf 5 s5x117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x118 : loses 5 s5x118 :=
  leaf 5 s5x118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x119 : loses 5 s5x119 :=
  leaf 5 s5x119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x120 : loses 5 s5x120 :=
  leaf 5 s5x120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x121 : loses 5 s5x121 :=
  leaf 5 s5x121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x122 : loses 5 s5x122 :=
  leaf 5 s5x122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x123 : loses 5 s5x123 :=
  leaf 5 s5x123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x124 : loses 5 s5x124 :=
  leaf 5 s5x124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x125 : loses 5 s5x125 :=
  leaf 5 s5x125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x126 : loses 5 s5x126 :=
  leaf 5 s5x126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x127 : loses 5 s5x127 :=
  leaf 5 s5x127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x128 : loses 5 s5x128 :=
  leaf 5 s5x128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x129 : loses 5 s5x129 :=
  leaf 5 s5x129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x130 : loses 5 s5x130 :=
  leaf 5 s5x130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x131 : loses 5 s5x131 :=
  leaf 5 s5x131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x132 : loses 5 s5x132 :=
  leaf 5 s5x132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x133 : loses 5 s5x133 :=
  leaf 5 s5x133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x134 : loses 5 s5x134 :=
  leaf 5 s5x134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x135 : loses 5 s5x135 :=
  leaf 5 s5x135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x136 : loses 5 s5x136 :=
  leaf 5 s5x136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x137 : loses 5 s5x137 :=
  leaf 5 s5x137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x138 : loses 5 s5x138 :=
  leaf 5 s5x138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x139 : loses 5 s5x139 :=
  leaf 5 s5x139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x140 : loses 5 s5x140 :=
  leaf 5 s5x140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x141 : loses 5 s5x141 :=
  leaf 5 s5x141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x142 : loses 5 s5x142 :=
  leaf 5 s5x142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x143 : loses 5 s5x143 :=
  leaf 5 s5x143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x144 : loses 5 s5x144 :=
  leaf 5 s5x144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x145 : loses 5 s5x145 :=
  leaf 5 s5x145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x146 : loses 5 s5x146 :=
  leaf 5 s5x146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x147 : loses 5 s5x147 :=
  leaf 5 s5x147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x148 : loses 5 s5x148 :=
  leaf 5 s5x148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x149 : loses 5 s5x149 :=
  leaf 5 s5x149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x150 : loses 5 s5x150 :=
  leaf 5 s5x150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x151 : loses 5 s5x151 :=
  leaf 5 s5x151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x152 : loses 5 s5x152 :=
  leaf 5 s5x152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x153 : loses 5 s5x153 :=
  leaf 5 s5x153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x154 : loses 5 s5x154 :=
  leaf 5 s5x154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x155 : loses 5 s5x155 :=
  leaf 5 s5x155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x156 : loses 5 s5x156 :=
  leaf 5 s5x156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x157 : loses 5 s5x157 :=
  leaf 5 s5x157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x158 : loses 5 s5x158 :=
  leaf 5 s5x158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x159 : loses 5 s5x159 :=
  leaf 5 s5x159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x160 : loses 5 s5x160 :=
  leaf 5 s5x160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x161 : loses 5 s5x161 :=
  leaf 5 s5x161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x162 : loses 5 s5x162 :=
  leaf 5 s5x162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x163 : loses 5 s5x163 :=
  leaf 5 s5x163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x164 : loses 5 s5x164 :=
  leaf 5 s5x164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x165 : loses 5 s5x165 :=
  leaf 5 s5x165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x166 : loses 5 s5x166 :=
  leaf 5 s5x166 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x167 : loses 5 s5x167 :=
  leaf 5 s5x167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x168 : loses 5 s5x168 :=
  leaf 5 s5x168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x169 : loses 5 s5x169 :=
  leaf 5 s5x169 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x170 : loses 5 s5x170 :=
  leaf 5 s5x170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x171 : loses 5 s5x171 :=
  leaf 5 s5x171 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x172 : loses 5 s5x172 :=
  leaf 5 s5x172 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x173 : loses 5 s5x173 :=
  leaf 5 s5x173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x174 : loses 5 s5x174 :=
  leaf 5 s5x174 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x175 : loses 5 s5x175 :=
  leaf 5 s5x175 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x176 : loses 5 s5x176 :=
  leaf 5 s5x176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x177 : loses 5 s5x177 :=
  leaf 5 s5x177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x178 : loses 5 s5x178 :=
  leaf 5 s5x178 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x179 : loses 5 s5x179 :=
  leaf 5 s5x179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x180 : loses 5 s5x180 :=
  leaf 5 s5x180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x181 : loses 5 s5x181 :=
  leaf 5 s5x181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x182 : loses 5 s5x182 :=
  leaf 5 s5x182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x183 : loses 5 s5x183 :=
  leaf 5 s5x183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x184 : loses 5 s5x184 :=
  leaf 5 s5x184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x185 : loses 5 s5x185 :=
  leaf 5 s5x185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x186 : loses 5 s5x186 :=
  leaf 5 s5x186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x187 : loses 5 s5x187 :=
  leaf 5 s5x187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x188 : loses 5 s5x188 :=
  leaf 5 s5x188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x189 : loses 5 s5x189 :=
  leaf 5 s5x189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x190 : loses 5 s5x190 :=
  leaf 5 s5x190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x191 : loses 5 s5x191 :=
  leaf 5 s5x191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x192 : loses 5 s5x192 :=
  leaf 5 s5x192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x193 : loses 5 s5x193 :=
  leaf 5 s5x193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x194 : loses 5 s5x194 :=
  leaf 5 s5x194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x195 : loses 5 s5x195 :=
  leaf 5 s5x195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x196 : loses 5 s5x196 :=
  leaf 5 s5x196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x197 : loses 5 s5x197 :=
  leaf 5 s5x197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x198 : loses 5 s5x198 :=
  leaf 5 s5x198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x199 : loses 5 s5x199 :=
  leaf 5 s5x199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x200 : loses 5 s5x200 :=
  leaf 5 s5x200 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x201 : loses 5 s5x201 :=
  leaf 5 s5x201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x202 : loses 5 s5x202 :=
  leaf 5 s5x202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x203 : loses 5 s5x203 :=
  leaf 5 s5x203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x204 : loses 5 s5x204 :=
  leaf 5 s5x204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x205 : loses 5 s5x205 :=
  leaf 5 s5x205 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x206 : loses 5 s5x206 :=
  leaf 5 s5x206 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x207 : loses 5 s5x207 :=
  leaf 5 s5x207 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x208 : loses 5 s5x208 :=
  leaf 5 s5x208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x209 : loses 5 s5x209 :=
  leaf 5 s5x209 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x210 : loses 5 s5x210 :=
  leaf 5 s5x210 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x211 : loses 5 s5x211 :=
  leaf 5 s5x211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x212 : loses 5 s5x212 :=
  leaf 5 s5x212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x213 : loses 5 s5x213 :=
  leaf 5 s5x213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x214 : loses 5 s5x214 :=
  leaf 5 s5x214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x215 : loses 5 s5x215 :=
  leaf 5 s5x215 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x216 : loses 5 s5x216 :=
  leaf 5 s5x216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x217 : loses 5 s5x217 :=
  leaf 5 s5x217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x218 : loses 5 s5x218 :=
  leaf 5 s5x218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x219 : loses 5 s5x219 :=
  leaf 5 s5x219 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x220 : loses 5 s5x220 :=
  leaf 5 s5x220 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x221 : loses 5 s5x221 :=
  leaf 5 s5x221 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x222 : loses 5 s5x222 :=
  leaf 5 s5x222 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x223 : loses 5 s5x223 :=
  leaf 5 s5x223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x224 : loses 5 s5x224 :=
  leaf 5 s5x224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x225 : loses 5 s5x225 :=
  leaf 5 s5x225 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x226 : loses 5 s5x226 :=
  leaf 5 s5x226 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x227 : loses 5 s5x227 :=
  leaf 5 s5x227 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x228 : loses 5 s5x228 :=
  leaf 5 s5x228 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x229 : loses 5 s5x229 :=
  leaf 5 s5x229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x230 : loses 5 s5x230 :=
  leaf 5 s5x230 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x231 : loses 5 s5x231 :=
  leaf 5 s5x231 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x232 : loses 5 s5x232 :=
  leaf 5 s5x232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x233 : loses 5 s5x233 :=
  leaf 5 s5x233 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x234 : loses 5 s5x234 :=
  leaf 5 s5x234 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x235 : loses 5 s5x235 :=
  leaf 5 s5x235 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x236 : loses 5 s5x236 :=
  leaf 5 s5x236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x237 : loses 5 s5x237 :=
  leaf 5 s5x237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x238 : loses 5 s5x238 :=
  leaf 5 s5x238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x239 : loses 5 s5x239 :=
  leaf 5 s5x239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x240 : loses 5 s5x240 :=
  leaf 5 s5x240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x241 : loses 5 s5x241 :=
  leaf 5 s5x241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x242 : loses 5 s5x242 :=
  leaf 5 s5x242 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x243 : loses 5 s5x243 :=
  leaf 5 s5x243 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x244 : loses 5 s5x244 :=
  leaf 5 s5x244 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x245 : loses 5 s5x245 :=
  leaf 5 s5x245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x246 : loses 5 s5x246 :=
  leaf 5 s5x246 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x247 : loses 5 s5x247 :=
  leaf 5 s5x247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x248 : loses 5 s5x248 :=
  leaf 5 s5x248 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x249 : loses 5 s5x249 :=
  leaf 5 s5x249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x250 : loses 5 s5x250 :=
  leaf 5 s5x250 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x251 : loses 5 s5x251 :=
  leaf 5 s5x251 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x252 : loses 5 s5x252 :=
  leaf 5 s5x252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x253 : loses 5 s5x253 :=
  leaf 5 s5x253 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x254 : loses 5 s5x254 :=
  leaf 5 s5x254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x255 : loses 5 s5x255 :=
  leaf 5 s5x255 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x256 : loses 5 s5x256 :=
  leaf 5 s5x256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x257 : loses 5 s5x257 :=
  leaf 5 s5x257 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x258 : loses 5 s5x258 :=
  leaf 5 s5x258 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x259 : loses 5 s5x259 :=
  leaf 5 s5x259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x260 : loses 5 s5x260 :=
  leaf 5 s5x260 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x261 : loses 5 s5x261 :=
  leaf 5 s5x261 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x262 : loses 5 s5x262 :=
  leaf 5 s5x262 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x263 : loses 5 s5x263 :=
  leaf 5 s5x263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x264 : loses 5 s5x264 :=
  leaf 5 s5x264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x265 : loses 5 s5x265 :=
  leaf 5 s5x265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x266 : loses 5 s5x266 :=
  leaf 5 s5x266 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x267 : loses 5 s5x267 :=
  leaf 5 s5x267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x268 : loses 5 s5x268 :=
  leaf 5 s5x268 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x269 : loses 5 s5x269 :=
  leaf 5 s5x269 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x270 : loses 5 s5x270 :=
  leaf 5 s5x270 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x271 : loses 5 s5x271 :=
  leaf 5 s5x271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x272 : loses 5 s5x272 :=
  leaf 5 s5x272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x273 : loses 5 s5x273 :=
  leaf 5 s5x273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x274 : loses 5 s5x274 :=
  leaf 5 s5x274 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x275 : loses 5 s5x275 :=
  leaf 5 s5x275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x276 : loses 5 s5x276 :=
  leaf 5 s5x276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x277 : loses 5 s5x277 :=
  leaf 5 s5x277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x278 : loses 5 s5x278 :=
  leaf 5 s5x278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x279 : loses 5 s5x279 :=
  leaf 5 s5x279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x280 : loses 5 s5x280 :=
  leaf 5 s5x280 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x281 : loses 5 s5x281 :=
  leaf 5 s5x281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x282 : loses 5 s5x282 :=
  leaf 5 s5x282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x283 : loses 5 s5x283 :=
  leaf 5 s5x283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x284 : loses 5 s5x284 :=
  leaf 5 s5x284 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x285 : loses 5 s5x285 :=
  leaf 5 s5x285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x286 : loses 5 s5x286 :=
  leaf 5 s5x286 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x287 : loses 5 s5x287 :=
  leaf 5 s5x287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x288 : loses 5 s5x288 :=
  leaf 5 s5x288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x289 : loses 5 s5x289 :=
  leaf 5 s5x289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x290 : loses 5 s5x290 :=
  leaf 5 s5x290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x291 : loses 5 s5x291 :=
  leaf 5 s5x291 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x292 : loses 5 s5x292 :=
  leaf 5 s5x292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x293 : loses 5 s5x293 :=
  leaf 5 s5x293 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x294 : loses 5 s5x294 :=
  leaf 5 s5x294 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x295 : loses 5 s5x295 :=
  leaf 5 s5x295 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x296 : loses 5 s5x296 :=
  leaf 5 s5x296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x297 : loses 5 s5x297 :=
  leaf 5 s5x297 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x298 : loses 5 s5x298 :=
  leaf 5 s5x298 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x299 : loses 5 s5x299 :=
  leaf 5 s5x299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x300 : loses 5 s5x300 :=
  leaf 5 s5x300 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x301 : loses 5 s5x301 :=
  leaf 5 s5x301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x302 : loses 5 s5x302 :=
  leaf 5 s5x302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x303 : loses 5 s5x303 :=
  leaf 5 s5x303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x304 : loses 5 s5x304 :=
  leaf 5 s5x304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x305 : loses 5 s5x305 :=
  leaf 5 s5x305 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x306 : loses 5 s5x306 :=
  leaf 5 s5x306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x307 : loses 5 s5x307 :=
  leaf 5 s5x307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x308 : loses 5 s5x308 :=
  leaf 5 s5x308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x309 : loses 5 s5x309 :=
  leaf 5 s5x309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x310 : loses 5 s5x310 :=
  leaf 5 s5x310 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x311 : loses 5 s5x311 :=
  leaf 5 s5x311 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x312 : loses 5 s5x312 :=
  leaf 5 s5x312 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x313 : loses 5 s5x313 :=
  leaf 5 s5x313 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x314 : loses 5 s5x314 :=
  leaf 5 s5x314 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x315 : loses 5 s5x315 :=
  leaf 5 s5x315 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x316 : loses 5 s5x316 :=
  leaf 5 s5x316 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x317 : loses 5 s5x317 :=
  leaf 5 s5x317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x318 : loses 5 s5x318 :=
  leaf 5 s5x318 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x319 : loses 5 s5x319 :=
  leaf 5 s5x319 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x320 : loses 5 s5x320 :=
  leaf 5 s5x320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x321 : loses 5 s5x321 :=
  leaf 5 s5x321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x322 : loses 5 s5x322 :=
  leaf 5 s5x322 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x323 : loses 5 s5x323 :=
  leaf 5 s5x323 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x324 : loses 5 s5x324 :=
  leaf 5 s5x324 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x325 : loses 5 s5x325 :=
  leaf 5 s5x325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x326 : loses 5 s5x326 :=
  leaf 5 s5x326 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x327 : loses 5 s5x327 :=
  leaf 5 s5x327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x328 : loses 5 s5x328 :=
  leaf 5 s5x328 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x329 : loses 5 s5x329 :=
  leaf 5 s5x329 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x330 : loses 5 s5x330 :=
  leaf 5 s5x330 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x331 : loses 5 s5x331 :=
  leaf 5 s5x331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x332 : loses 5 s5x332 :=
  leaf 5 s5x332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x333 : loses 5 s5x333 :=
  leaf 5 s5x333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x334 : loses 5 s5x334 :=
  leaf 5 s5x334 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x335 : loses 5 s5x335 :=
  leaf 5 s5x335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x336 : loses 5 s5x336 :=
  leaf 5 s5x336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x337 : loses 5 s5x337 :=
  leaf 5 s5x337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x338 : loses 5 s5x338 :=
  leaf 5 s5x338 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x339 : loses 5 s5x339 :=
  leaf 5 s5x339 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x340 : loses 5 s5x340 :=
  leaf 5 s5x340 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x341 : loses 5 s5x341 :=
  leaf 5 s5x341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x342 : loses 5 s5x342 :=
  leaf 5 s5x342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x343 : loses 5 s5x343 :=
  leaf 5 s5x343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x344 : loses 5 s5x344 :=
  leaf 5 s5x344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x345 : loses 5 s5x345 :=
  leaf 5 s5x345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x346 : loses 5 s5x346 :=
  leaf 5 s5x346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x347 : loses 5 s5x347 :=
  leaf 5 s5x347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x348 : loses 5 s5x348 :=
  leaf 5 s5x348 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x349 : loses 5 s5x349 :=
  leaf 5 s5x349 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x350 : loses 5 s5x350 :=
  leaf 5 s5x350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x351 : loses 5 s5x351 :=
  leaf 5 s5x351 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x352 : loses 5 s5x352 :=
  leaf 5 s5x352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x353 : loses 5 s5x353 :=
  leaf 5 s5x353 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x354 : loses 5 s5x354 :=
  leaf 5 s5x354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x355 : loses 5 s5x355 :=
  leaf 5 s5x355 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x356 : loses 5 s5x356 :=
  leaf 5 s5x356 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x357 : loses 5 s5x357 :=
  leaf 5 s5x357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x358 : loses 5 s5x358 :=
  leaf 5 s5x358 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x359 : loses 5 s5x359 :=
  leaf 5 s5x359 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x360 : loses 5 s5x360 :=
  leaf 5 s5x360 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x361 : loses 5 s5x361 :=
  leaf 5 s5x361 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x362 : loses 5 s5x362 :=
  leaf 5 s5x362 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x363 : loses 5 s5x363 :=
  leaf 5 s5x363 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x364 : loses 5 s5x364 :=
  leaf 5 s5x364 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x365 : loses 5 s5x365 :=
  leaf 5 s5x365 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  certify 5 s6x0 [s5x0, s5x1, s5x2]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x2 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  certify 5 s6x1 [s5x3, s5x4, s5x5]
    (moreKids b5x3 (moreKids b5x4 (moreKids b5x5 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  certify 5 s6x2 [s5x0, s5x3, s5x6, s5x7]
    (moreKids b5x0 (moreKids b5x3 (moreKids b5x6 (moreKids b5x7 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  certify 5 s6x3 [s5x1, s5x4, s5x7, s5x8]
    (moreKids b5x1 (moreKids b5x4 (moreKids b5x7 (moreKids b5x8 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  certify 5 s6x4 [s5x6, s5x8, s5x9]
    (moreKids b5x6 (moreKids b5x8 (moreKids b5x9 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  certify 5 s6x5 [s5x2, s5x5, s5x7, s5x9]
    (moreKids b5x2 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  certify 5 s6x6 [s5x10, s5x11, s5x12]
    (moreKids b5x10 (moreKids b5x11 (moreKids b5x12 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  certify 5 s6x7 [s5x10, s5x13]
    (moreKids b5x10 (moreKids b5x13 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  certify 5 s6x8 [s5x11, s5x13]
    (moreKids b5x11 (moreKids b5x13 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  certify 5 s6x9 [s5x12, s5x13]
    (moreKids b5x12 (moreKids b5x13 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  certify 5 s6x10 [s5x0, s5x14, s5x15]
    (moreKids b5x0 (moreKids b5x14 (moreKids b5x15 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  certify 5 s6x11 [s5x3, s5x16, s5x17]
    (moreKids b5x3 (moreKids b5x16 (moreKids b5x17 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  certify 5 s6x12 [s5x7, s5x14, s5x16, s5x18]
    (moreKids b5x7 (moreKids b5x14 (moreKids b5x16 (moreKids b5x18 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  certify 5 s6x13 [s5x6, s5x18, s5x19]
    (moreKids b5x6 (moreKids b5x18 (moreKids b5x19 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  certify 5 s6x14 [s5x7, s5x15, s5x17, s5x19]
    (moreKids b5x7 (moreKids b5x15 (moreKids b5x17 (moreKids b5x19 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  certify 5 s6x15 [s5x20, s5x21, s5x22]
    (moreKids b5x20 (moreKids b5x21 (moreKids b5x22 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  certify 5 s6x16 [s5x23, s5x24, s5x25]
    (moreKids b5x23 (moreKids b5x24 (moreKids b5x25 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  certify 5 s6x17 [s5x20, s5x23, s5x26, s5x27]
    (moreKids b5x20 (moreKids b5x23 (moreKids b5x26 (moreKids b5x27 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  certify 5 s6x18 [s5x21, s5x24, s5x27, s5x28]
    (moreKids b5x21 (moreKids b5x24 (moreKids b5x27 (moreKids b5x28 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  certify 5 s6x19 [s5x26, s5x28, s5x29]
    (moreKids b5x26 (moreKids b5x28 (moreKids b5x29 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  certify 5 s6x20 [s5x22, s5x25, s5x27, s5x29]
    (moreKids b5x22 (moreKids b5x25 (moreKids b5x27 (moreKids b5x29 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  certify 5 s6x21 [s5x1, s5x15, s5x30]
    (moreKids b5x1 (moreKids b5x15 (moreKids b5x30 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  certify 5 s6x22 [s5x4, s5x17, s5x31]
    (moreKids b5x4 (moreKids b5x17 (moreKids b5x31 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  certify 5 s6x23 [s5x7, s5x30, s5x31, s5x32]
    (moreKids b5x7 (moreKids b5x30 (moreKids b5x31 (moreKids b5x32 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  certify 5 s6x24 [s5x8, s5x19, s5x32]
    (moreKids b5x8 (moreKids b5x19 (moreKids b5x32 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  certify 5 s6x25 [s5x0, s5x10, s5x20, s5x30, s5x33]
    (moreKids b5x0 (moreKids b5x10 (moreKids b5x20 (moreKids b5x30 (moreKids b5x33 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  certify 5 s6x26 [s5x1, s5x11, s5x14, s5x21, s5x33]
    (moreKids b5x1 (moreKids b5x11 (moreKids b5x14 (moreKids b5x21 (moreKids b5x33 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  certify 5 s6x27 [s5x2, s5x12, s5x15, s5x22, s5x33]
    (moreKids b5x2 (moreKids b5x12 (moreKids b5x15 (moreKids b5x22 (moreKids b5x33 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  certify 5 s6x28 [s5x3, s5x23, s5x31, s5x34]
    (moreKids b5x3 (moreKids b5x23 (moreKids b5x31 (moreKids b5x34 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  certify 5 s6x29 [s5x4, s5x16, s5x24, s5x34]
    (moreKids b5x4 (moreKids b5x16 (moreKids b5x24 (moreKids b5x34 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  certify 5 s6x30 [s5x5, s5x17, s5x25, s5x34]
    (moreKids b5x5 (moreKids b5x17 (moreKids b5x25 (moreKids b5x34 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  certify 5 s6x31 [s5x6, s5x26, s5x32, s5x35]
    (moreKids b5x6 (moreKids b5x26 (moreKids b5x32 (moreKids b5x35 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  certify 5 s6x32 [s5x7, s5x13, s5x27, s5x33, s5x34, s5x35]
    (moreKids b5x7 (moreKids b5x13 (moreKids b5x27 (moreKids b5x33 (moreKids b5x34 (moreKids b5x35 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  certify 5 s6x33 [s5x8, s5x18, s5x28, s5x35]
    (moreKids b5x8 (moreKids b5x18 (moreKids b5x28 (moreKids b5x35 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  certify 5 s6x34 [s5x9, s5x19, s5x29, s5x35]
    (moreKids b5x9 (moreKids b5x19 (moreKids b5x29 (moreKids b5x35 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  certify 5 s6x35 [s5x36, s5x37, s5x38, s5x39]
    (moreKids b5x36 (moreKids b5x37 (moreKids b5x38 (moreKids b5x39 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  certify 5 s6x36 [s5x36, s5x40, s5x41]
    (moreKids b5x36 (moreKids b5x40 (moreKids b5x41 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  certify 5 s6x37 [s5x37, s5x41, s5x42]
    (moreKids b5x37 (moreKids b5x41 (moreKids b5x42 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  certify 5 s6x38 [s5x38, s5x40, s5x42, s5x43]
    (moreKids b5x38 (moreKids b5x40 (moreKids b5x42 (moreKids b5x43 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  certify 5 s6x39 [s5x39, s5x41, s5x43]
    (moreKids b5x39 (moreKids b5x41 (moreKids b5x43 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x40 : loses 6 s6x40 :=
  certify 5 s6x40 [s5x44, s5x45]
    (moreKids b5x44 (moreKids b5x45 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  certify 5 s6x41 [s5x45, s5x46]
    (moreKids b5x45 (moreKids b5x46 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  certify 5 s6x42 [s5x46, s5x47]
    (moreKids b5x46 (moreKids b5x47 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  certify 5 s6x43 [s5x44, s5x47]
    (moreKids b5x44 (moreKids b5x47 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x44 : loses 6 s6x44 :=
  certify 5 s6x44 [s5x45, s5x47]
    (moreKids b5x45 (moreKids b5x47 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x45 : loses 6 s6x45 :=
  certify 5 s6x45 [s5x48, s5x49]
    (moreKids b5x48 (moreKids b5x49 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x46 : loses 6 s6x46 :=
  certify 5 s6x46 [s5x49, s5x50]
    (moreKids b5x49 (moreKids b5x50 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x47 : loses 6 s6x47 :=
  certify 5 s6x47 [s5x50, s5x51]
    (moreKids b5x50 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x48 : loses 6 s6x48 :=
  certify 5 s6x48 [s5x48, s5x51]
    (moreKids b5x48 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x49 : loses 6 s6x49 :=
  certify 5 s6x49 [s5x49, s5x51]
    (moreKids b5x49 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x50 : loses 6 s6x50 :=
  certify 5 s6x50 [s5x44, s5x48]
    (moreKids b5x44 (moreKids b5x48 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x51 : loses 6 s6x51 :=
  certify 5 s6x51 [s5x40, s5x52]
    (moreKids b5x40 (moreKids b5x52 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x52 : loses 6 s6x52 :=
  certify 5 s6x52 [s5x41, s5x45, s5x49, s5x52]
    (moreKids b5x41 (moreKids b5x45 (moreKids b5x49 (moreKids b5x52 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x53 : loses 6 s6x53 :=
  certify 5 s6x53 [s5x46, s5x50]
    (moreKids b5x46 (moreKids b5x50 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x54 : loses 6 s6x54 :=
  certify 5 s6x54 [s5x42, s5x52]
    (moreKids b5x42 (moreKids b5x52 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x55 : loses 6 s6x55 :=
  certify 5 s6x55 [s5x47, s5x51]
    (moreKids b5x47 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x56 : loses 6 s6x56 :=
  certify 5 s6x56 [s5x43, s5x52]
    (moreKids b5x43 (moreKids b5x52 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x57 : loses 6 s6x57 :=
  certify 5 s6x57 [s5x53, s5x54]
    (moreKids b5x53 (moreKids b5x54 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x58 : loses 6 s6x58 :=
  certify 5 s6x58 [s5x55, s5x56]
    (moreKids b5x55 (moreKids b5x56 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x59 : loses 6 s6x59 :=
  certify 5 s6x59 [s5x57, s5x58]
    (moreKids b5x57 (moreKids b5x58 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x60 : loses 6 s6x60 :=
  certify 5 s6x60 [s5x53, s5x55, s5x58, s5x59]
    (moreKids b5x53 (moreKids b5x55 (moreKids b5x58 (moreKids b5x59 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x61 : loses 6 s6x61 :=
  certify 5 s6x61 [s5x58, s5x60]
    (moreKids b5x58 (moreKids b5x60 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x62 : loses 6 s6x62 :=
  certify 5 s6x62 [s5x54, s5x56, s5x57, s5x59, s5x60]
    (moreKids b5x54 (moreKids b5x56 (moreKids b5x57 (moreKids b5x59 (moreKids b5x60 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x63 : loses 6 s6x63 :=
  certify 5 s6x63 [s5x61, s5x62]
    (moreKids b5x61 (moreKids b5x62 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x64 : loses 6 s6x64 :=
  certify 5 s6x64 [s5x54, s5x63, s5x64, s5x65]
    (moreKids b5x54 (moreKids b5x63 (moreKids b5x64 (moreKids b5x65 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x65 : loses 6 s6x65 :=
  certify 5 s6x65 [s5x61, s5x62]
    (moreKids b5x61 (moreKids b5x62 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x66 : loses 6 s6x66 :=
  certify 5 s6x66 [s5x56, s5x63, s5x66]
    (moreKids b5x56 (moreKids b5x63 (moreKids b5x66 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x67 : loses 6 s6x67 :=
  certify 5 s6x67 [s5x57, s5x67, s5x68, s5x69]
    (moreKids b5x57 (moreKids b5x67 (moreKids b5x68 (moreKids b5x69 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x68 : loses 6 s6x68 :=
  certify 5 s6x68 [s5x59, s5x62, s5x64, s5x66, s5x69, s5x70, s5x71, s5x72]
    (moreKids b5x59 (moreKids b5x62 (moreKids b5x64 (moreKids b5x66 (moreKids b5x69 (moreKids b5x70 (moreKids b5x71 (moreKids b5x72 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x69 : loses 6 s6x69 :=
  certify 5 s6x69 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x70 : loses 6 s6x70 :=
  certify 5 s6x70 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x71 : loses 6 s6x71 :=
  certify 5 s6x71 [s5x65, s5x67, s5x70, s5x73]
    (moreKids b5x65 (moreKids b5x67 (moreKids b5x70 (moreKids b5x73 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x72 : loses 6 s6x72 :=
  certify 5 s6x72 [s5x60, s5x68, s5x69, s5x73]
    (moreKids b5x60 (moreKids b5x68 (moreKids b5x69 (moreKids b5x73 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x73 : loses 6 s6x73 :=
  certify 5 s6x73 [s5x71]
    (moreKids b5x71 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x74 : loses 6 s6x74 :=
  certify 5 s6x74 [s5x74]
    (moreKids b5x74 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x75 : loses 6 s6x75 :=
  certify 5 s6x75 [s5x74]
    (moreKids b5x74 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x76 : loses 6 s6x76 :=
  certify 5 s6x76 [s5x75]
    (moreKids b5x75 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x77 : loses 6 s6x77 :=
  certify 5 s6x77 [s5x75]
    (moreKids b5x75 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x78 : loses 6 s6x78 :=
  certify 5 s6x78 [s5x74]
    (moreKids b5x74 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x79 : loses 6 s6x79 :=
  certify 5 s6x79 [s5x61]
    (moreKids b5x61 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x80 : loses 6 s6x80 :=
  certify 5 s6x80 [s5x62]
    (moreKids b5x62 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x81 : loses 6 s6x81 :=
  certify 5 s6x81 [s5x63, s5x76]
    (moreKids b5x63 (moreKids b5x76 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x82 : loses 6 s6x82 :=
  certify 5 s6x82 [s5x53, s5x64, s5x76, s5x77, s5x78]
    (moreKids b5x53 (moreKids b5x64 (moreKids b5x76 (moreKids b5x77 (moreKids b5x78 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x83 : loses 6 s6x83 :=
  certify 5 s6x83 [s5x54, s5x77]
    (moreKids b5x54 (moreKids b5x77 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x84 : loses 6 s6x84 :=
  certify 5 s6x84 [s5x65, s5x78]
    (moreKids b5x65 (moreKids b5x78 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x85 : loses 6 s6x85 :=
  certify 5 s6x85 [s5x55, s5x66, s5x76, s5x79]
    (moreKids b5x55 (moreKids b5x66 (moreKids b5x76 (moreKids b5x79 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x86 : loses 6 s6x86 :=
  certify 5 s6x86 [s5x56, s5x79]
    (moreKids b5x56 (moreKids b5x79 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x87 : loses 6 s6x87 :=
  certify 5 s6x87 [s5x57, s5x80]
    (moreKids b5x57 (moreKids b5x80 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x88 : loses 6 s6x88 :=
  certify 5 s6x88 [s5x67, s5x81]
    (moreKids b5x67 (moreKids b5x81 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x89 : loses 6 s6x89 :=
  certify 5 s6x89 [s5x68]
    (moreKids b5x68 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x90 : loses 6 s6x90 :=
  certify 5 s6x90 [s5x58, s5x69, s5x80, s5x81]
    (moreKids b5x58 (moreKids b5x69 (moreKids b5x80 (moreKids b5x81 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x91 : loses 6 s6x91 :=
  certify 5 s6x91 [s5x59, s5x77, s5x79, s5x80, s5x82]
    (moreKids b5x59 (moreKids b5x77 (moreKids b5x79 (moreKids b5x80 (moreKids b5x82 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x92 : loses 6 s6x92 :=
  certify 5 s6x92 [s5x70, s5x78, s5x81, s5x82]
    (moreKids b5x70 (moreKids b5x78 (moreKids b5x81 (moreKids b5x82 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x93 : loses 6 s6x93 :=
  certify 5 s6x93 [s5x75, s5x83]
    (moreKids b5x75 (moreKids b5x83 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x94 : loses 6 s6x94 :=
  certify 5 s6x94 [s5x72, s5x84, s5x85, s5x86]
    (moreKids b5x72 (moreKids b5x84 (moreKids b5x85 (moreKids b5x86 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x95 : loses 6 s6x95 :=
  certify 5 s6x95 [s5x82]
    (moreKids b5x82 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x96 : loses 6 s6x96 :=
  certify 5 s6x96 [s5x60, s5x80]
    (moreKids b5x60 (moreKids b5x80 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x97 : loses 6 s6x97 :=
  certify 5 s6x97 [s5x73, s5x81]
    (moreKids b5x73 (moreKids b5x81 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x98 : loses 6 s6x98 :=
  certify 5 s6x98 [s5x87]
    (moreKids b5x87 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x99 : loses 6 s6x99 :=
  certify 5 s6x99 [s5x88]
    (moreKids b5x88 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x100 : loses 6 s6x100 :=
  certify 5 s6x100 [s5x87, s5x88]
    (moreKids b5x87 (moreKids b5x88 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x101 : loses 6 s6x101 :=
  certify 5 s6x101 [s5x87]
    (moreKids b5x87 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x102 : loses 6 s6x102 :=
  certify 5 s6x102 [s5x88]
    (moreKids b5x88 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x103 : loses 6 s6x103 :=
  certify 5 s6x103 [s5x87]
    (moreKids b5x87 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x104 : loses 6 s6x104 :=
  certify 5 s6x104 [s5x88]
    (moreKids b5x88 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x105 : loses 6 s6x105 :=
  certify 5 s6x105 [s5x89, s5x90]
    (moreKids b5x89 (moreKids b5x90 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x106 : loses 6 s6x106 :=
  certify 5 s6x106 [s5x90, s5x91]
    (moreKids b5x90 (moreKids b5x91 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x107 : loses 6 s6x107 :=
  certify 5 s6x107 [s5x89, s5x91, s5x92]
    (moreKids b5x89 (moreKids b5x91 (moreKids b5x92 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x108 : loses 6 s6x108 :=
  certify 5 s6x108 [s5x90, s5x92]
    (moreKids b5x90 (moreKids b5x92 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x109 : loses 6 s6x109 :=
  certify 5 s6x109 [s5x89, s5x93]
    (moreKids b5x89 (moreKids b5x93 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x110 : loses 6 s6x110 :=
  certify 5 s6x110 [s5x90, s5x93]
    (moreKids b5x90 (moreKids b5x93 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x111 : loses 6 s6x111 :=
  certify 5 s6x111 [s5x91, s5x93]
    (moreKids b5x91 (moreKids b5x93 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x112 : loses 6 s6x112 :=
  certify 5 s6x112 [s5x92, s5x93]
    (moreKids b5x92 (moreKids b5x93 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x113 : loses 6 s6x113 :=
  certify 5 s6x113 [s5x94, s5x95, s5x96, s5x97]
    (moreKids b5x94 (moreKids b5x95 (moreKids b5x96 (moreKids b5x97 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x114 : loses 6 s6x114 :=
  certify 5 s6x114 [s5x97, s5x98, s5x99, s5x100, s5x101]
    (moreKids b5x97 (moreKids b5x98 (moreKids b5x99 (moreKids b5x100 (moreKids b5x101 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x115 : loses 6 s6x115 :=
  certify 5 s6x115 [s5x98, s5x102, s5x103]
    (moreKids b5x98 (moreKids b5x102 (moreKids b5x103 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x116 : loses 6 s6x116 :=
  certify 5 s6x116 [s5x99, s5x104, s5x105, s5x106]
    (moreKids b5x99 (moreKids b5x104 (moreKids b5x105 (moreKids b5x106 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x117 : loses 6 s6x117 :=
  certify 5 s6x117 [s5x94, s5x102, s5x106, s5x107, s5x108]
    (moreKids b5x94 (moreKids b5x102 (moreKids b5x106 (moreKids b5x107 (moreKids b5x108 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x118 : loses 6 s6x118 :=
  certify 5 s6x118 [s5x97, s5x106, s5x109, s5x110]
    (moreKids b5x97 (moreKids b5x106 (moreKids b5x109 (moreKids b5x110 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x119 : loses 6 s6x119 :=
  certify 5 s6x119 [s5x95, s5x100, s5x103, s5x104, s5x107, s5x109]
    (moreKids b5x95 (moreKids b5x100 (moreKids b5x103 (moreKids b5x104 (moreKids b5x107 (moreKids b5x109 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x120 : loses 6 s6x120 :=
  certify 5 s6x120 [s5x96, s5x101, s5x105, s5x108, s5x110]
    (moreKids b5x96 (moreKids b5x101 (moreKids b5x105 (moreKids b5x108 (moreKids b5x110 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x121 : loses 6 s6x121 :=
  certify 5 s6x121 [s5x95, s5x111, s5x112, s5x113, s5x114]
    (moreKids b5x95 (moreKids b5x111 (moreKids b5x112 (moreKids b5x113 (moreKids b5x114 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x122 : loses 6 s6x122 :=
  certify 5 s6x122 [s5x100, s5x114, s5x115, s5x116, s5x117, s5x118, s5x119]
    (moreKids b5x100 (moreKids b5x114 (moreKids b5x115 (moreKids b5x116 (moreKids b5x117 (moreKids b5x118 (moreKids b5x119 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x123 : loses 6 s6x123 :=
  certify 5 s6x123 [s5x46, s5x47]
    (moreKids b5x46 (moreKids b5x47 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x124 : loses 6 s6x124 :=
  certify 5 s6x124 [s5x120]
    (moreKids b5x120 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x125 : loses 6 s6x125 :=
  certify 5 s6x125 [s5x103, s5x111, s5x115, s5x121, s5x122]
    (moreKids b5x103 (moreKids b5x111 (moreKids b5x115 (moreKids b5x121 (moreKids b5x122 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x126 : loses 6 s6x126 :=
  certify 5 s6x126 [s5x104, s5x116, s5x123, s5x124]
    (moreKids b5x104 (moreKids b5x116 (moreKids b5x123 (moreKids b5x124 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x127 : loses 6 s6x127 :=
  certify 5 s6x127 [s5x47, s5x107, s5x112, s5x121, s5x124, s5x125, s5x126, s5x127]
    (moreKids b5x47 (moreKids b5x107 (moreKids b5x112 (moreKids b5x121 (moreKids b5x124 (moreKids b5x125 (moreKids b5x126 (moreKids b5x127 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x128 : loses 6 s6x128 :=
  certify 5 s6x128 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x129 : loses 6 s6x129 :=
  certify 5 s6x129 [s5x120]
    (moreKids b5x120 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x130 : loses 6 s6x130 :=
  certify 5 s6x130 [s5x113, s5x118, s5x123, s5x125, s5x128]
    (moreKids b5x113 (moreKids b5x118 (moreKids b5x123 (moreKids b5x125 (moreKids b5x128 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x131 : loses 6 s6x131 :=
  certify 5 s6x131 [s5x109, s5x114, s5x122, s5x124, s5x128]
    (moreKids b5x109 (moreKids b5x114 (moreKids b5x122 (moreKids b5x124 (moreKids b5x128 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x132 : loses 6 s6x132 :=
  certify 5 s6x132 [s5x119, s5x126]
    (moreKids b5x119 (moreKids b5x126 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x133 : loses 6 s6x133 :=
  certify 5 s6x133 [s5x129, s5x130]
    (moreKids b5x129 (moreKids b5x130 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x134 : loses 6 s6x134 :=
  certify 5 s6x134 [s5x129]
    (moreKids b5x129 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x135 : loses 6 s6x135 :=
  certify 5 s6x135 [s5x130]
    (moreKids b5x130 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x136 : loses 6 s6x136 :=
  certify 5 s6x136 [s5x131, s5x132]
    (moreKids b5x131 (moreKids b5x132 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x137 : loses 6 s6x137 :=
  certify 5 s6x137 [s5x133, s5x134]
    (moreKids b5x133 (moreKids b5x134 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x138 : loses 6 s6x138 :=
  certify 5 s6x138 [s5x131, s5x133]
    (moreKids b5x131 (moreKids b5x133 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x139 : loses 6 s6x139 :=
  certify 5 s6x139 [s5x132, s5x134]
    (moreKids b5x132 (moreKids b5x134 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x140 : loses 6 s6x140 :=
  certify 5 s6x140 [s5x96, s5x135, s5x136, s5x137, s5x138]
    (moreKids b5x96 (moreKids b5x135 (moreKids b5x136 (moreKids b5x137 (moreKids b5x138 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x141 : loses 6 s6x141 :=
  certify 5 s6x141 [s5x101, s5x132, s5x138, s5x139, s5x140, s5x141, s5x142]
    (moreKids b5x101 (moreKids b5x132 (moreKids b5x138 (moreKids b5x139 (moreKids b5x140 (moreKids b5x141 (moreKids b5x142 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x142 : loses 6 s6x142 :=
  certify 5 s6x142 [s5x50, s5x51]
    (moreKids b5x50 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x143 : loses 6 s6x143 :=
  certify 5 s6x143 [s5x143]
    (moreKids b5x143 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x144 : loses 6 s6x144 :=
  certify 5 s6x144 [s5x135, s5x139, s5x144, s5x145, s5x146]
    (moreKids b5x135 (moreKids b5x139 (moreKids b5x144 (moreKids b5x145 (moreKids b5x146 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x145 : loses 6 s6x145 :=
  certify 5 s6x145 [s5x105, s5x140, s5x147, s5x148]
    (moreKids b5x105 (moreKids b5x140 (moreKids b5x147 (moreKids b5x148 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x146 : loses 6 s6x146 :=
  certify 5 s6x146 [s5x51, s5x108, s5x134, s5x136, s5x144, s5x148, s5x149]
    (moreKids b5x51 (moreKids b5x108 (moreKids b5x134 (moreKids b5x136 (moreKids b5x144 (moreKids b5x148 (moreKids b5x149 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x147 : loses 6 s6x147 :=
  certify 5 s6x147 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x148 : loses 6 s6x148 :=
  certify 5 s6x148 [s5x143]
    (moreKids b5x143 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x149 : loses 6 s6x149 :=
  certify 5 s6x149 [s5x137, s5x142, s5x145, s5x147, s5x149, s5x150]
    (moreKids b5x137 (moreKids b5x142 (moreKids b5x145 (moreKids b5x147 (moreKids b5x149 (moreKids b5x150 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x150 : loses 6 s6x150 :=
  certify 5 s6x150 [s5x110, s5x138, s5x146, s5x148, s5x150]
    (moreKids b5x110 (moreKids b5x138 (moreKids b5x146 (moreKids b5x148 (moreKids b5x150 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x151 : loses 6 s6x151 :=
  certify 5 s6x151 [s5x129]
    (moreKids b5x129 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x152 : loses 6 s6x152 :=
  certify 5 s6x152 [s5x130]
    (moreKids b5x130 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x153 : loses 6 s6x153 :=
  certify 5 s6x153 [s5x151]
    (moreKids b5x151 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x154 : loses 6 s6x154 :=
  certify 5 s6x154 [s5x151, s5x152]
    (moreKids b5x151 (moreKids b5x152 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x155 : loses 6 s6x155 :=
  certify 5 s6x155 [s5x152]
    (moreKids b5x152 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x156 : loses 6 s6x156 :=
  certify 5 s6x156 [s5x111, s5x135, s5x153, s5x154]
    (moreKids b5x111 (moreKids b5x135 (moreKids b5x153 (moreKids b5x154 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x157 : loses 6 s6x157 :=
  certify 5 s6x157 [s5x94, s5x112, s5x136, s5x153, s5x155, s5x156]
    (moreKids b5x94 (moreKids b5x112 (moreKids b5x136 (moreKids b5x153 (moreKids b5x155 (moreKids b5x156 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x158 : loses 6 s6x158 :=
  certify 5 s6x158 [s5x95, s5x137, s5x155, s5x157]
    (moreKids b5x95 (moreKids b5x137 (moreKids b5x155 (moreKids b5x157 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x159 : loses 6 s6x159 :=
  certify 5 s6x159 [s5x96, s5x113, s5x156, s5x158]
    (moreKids b5x96 (moreKids b5x113 (moreKids b5x156 (moreKids b5x158 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x160 : loses 6 s6x160 :=
  certify 5 s6x160 [s5x97, s5x114, s5x138, s5x154, s5x157, s5x158]
    (moreKids b5x97 (moreKids b5x114 (moreKids b5x138 (moreKids b5x154 (moreKids b5x157 (moreKids b5x158 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x161 : loses 6 s6x161 :=
  certify 5 s6x161 [s5x98, s5x115, s5x139, s5x154, s5x159]
    (moreKids b5x98 (moreKids b5x115 (moreKids b5x139 (moreKids b5x154 (moreKids b5x159 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x162 : loses 6 s6x162 :=
  certify 5 s6x162 [s5x151]
    (moreKids b5x151 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x163 : loses 6 s6x163 :=
  certify 5 s6x163 [s5x99, s5x116, s5x140, s5x160, s5x161]
    (moreKids b5x99 (moreKids b5x116 (moreKids b5x140 (moreKids b5x160 (moreKids b5x161 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x164 : loses 6 s6x164 :=
  certify 5 s6x164 [s5x117, s5x141]
    (moreKids b5x117 (moreKids b5x141 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x165 : loses 6 s6x165 :=
  certify 5 s6x165 [s5x100, s5x142, s5x157, s5x159, s5x160, s5x162]
    (moreKids b5x100 (moreKids b5x142 (moreKids b5x157 (moreKids b5x159 (moreKids b5x160 (moreKids b5x162 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x166 : loses 6 s6x166 :=
  certify 5 s6x166 [s5x101, s5x118, s5x158, s5x161, s5x162]
    (moreKids b5x101 (moreKids b5x118 (moreKids b5x158 (moreKids b5x161 (moreKids b5x162 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x167 : loses 6 s6x167 :=
  certify 5 s6x167 [s5x131, s5x132]
    (moreKids b5x131 (moreKids b5x132 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x168 : loses 6 s6x168 :=
  certify 5 s6x168 [s5x120, s5x143]
    (moreKids b5x120 (moreKids b5x143 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x169 : loses 6 s6x169 :=
  certify 5 s6x169 [s5x102, s5x121, s5x144, s5x153, s5x163]
    (moreKids b5x102 (moreKids b5x121 (moreKids b5x144 (moreKids b5x153 (moreKids b5x163 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x170 : loses 6 s6x170 :=
  certify 5 s6x170 [s5x103, s5x145, s5x159, s5x163]
    (moreKids b5x103 (moreKids b5x145 (moreKids b5x159 (moreKids b5x163 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x171 : loses 6 s6x171 :=
  certify 5 s6x171 [s5x122, s5x146, s5x154]
    (moreKids b5x122 (moreKids b5x146 (moreKids b5x154 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x172 : loses 6 s6x172 :=
  certify 5 s6x172 [s5x152]
    (moreKids b5x152 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x173 : loses 6 s6x173 :=
  certify 5 s6x173 [s5x104, s5x147, s5x160, s5x164]
    (moreKids b5x104 (moreKids b5x147 (moreKids b5x160 (moreKids b5x164 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x174 : loses 6 s6x174 :=
  certify 5 s6x174 [s5x105, s5x123, s5x161, s5x165]
    (moreKids b5x105 (moreKids b5x123 (moreKids b5x161 (moreKids b5x165 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x175 : loses 6 s6x175 :=
  certify 5 s6x175 [s5x106, s5x124, s5x148, s5x164, s5x165]
    (moreKids b5x106 (moreKids b5x124 (moreKids b5x148 (moreKids b5x164 (moreKids b5x165 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x176 : loses 6 s6x176 :=
  certify 5 s6x176 [s5x107, s5x149, s5x155, s5x163, s5x164, s5x166]
    (moreKids b5x107 (moreKids b5x149 (moreKids b5x155 (moreKids b5x163 (moreKids b5x164 (moreKids b5x166 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x177 : loses 6 s6x177 :=
  certify 5 s6x177 [s5x108, s5x125, s5x156, s5x165, s5x166]
    (moreKids b5x108 (moreKids b5x125 (moreKids b5x156 (moreKids b5x165 (moreKids b5x166 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x178 : loses 6 s6x178 :=
  certify 5 s6x178 [s5x133, s5x134]
    (moreKids b5x133 (moreKids b5x134 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x179 : loses 6 s6x179 :=
  certify 5 s6x179 [s5x127, s5x167, s5x168, s5x169]
    (moreKids b5x127 (moreKids b5x167 (moreKids b5x168 (moreKids b5x169 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x180 : loses 6 s6x180 :=
  certify 5 s6x180 [s5x162, s5x166]
    (moreKids b5x162 (moreKids b5x166 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x181 : loses 6 s6x181 :=
  certify 5 s6x181 [s5x109, s5x150, s5x157, s5x164]
    (moreKids b5x109 (moreKids b5x150 (moreKids b5x157 (moreKids b5x164 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x182 : loses 6 s6x182 :=
  certify 5 s6x182 [s5x110, s5x128, s5x158, s5x165]
    (moreKids b5x110 (moreKids b5x128 (moreKids b5x158 (moreKids b5x165 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x183 : loses 6 s6x183 :=
  certify 5 s6x183 [s5x170]
    (moreKids b5x170 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x184 : loses 6 s6x184 :=
  certify 5 s6x184 [s5x171]
    (moreKids b5x171 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x185 : loses 6 s6x185 :=
  certify 5 s6x185 [s5x170, s5x171]
    (moreKids b5x170 (moreKids b5x171 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x186 : loses 6 s6x186 :=
  certify 5 s6x186 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x187 : loses 6 s6x187 :=
  certify 5 s6x187 [s5x87]
    (moreKids b5x87 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x188 : loses 6 s6x188 :=
  certify 5 s6x188 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x189 : loses 6 s6x189 :=
  certify 5 s6x189 [s5x88]
    (moreKids b5x88 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x190 : loses 6 s6x190 :=
  certify 5 s6x190 [s5x172, s5x173]
    (moreKids b5x172 (moreKids b5x173 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x191 : loses 6 s6x191 :=
  certify 5 s6x191 [s5x173]
    (moreKids b5x173 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x192 : loses 6 s6x192 :=
  certify 5 s6x192 [s5x170, s5x173]
    (moreKids b5x170 (moreKids b5x173 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x193 : loses 6 s6x193 :=
  certify 5 s6x193 [s5x172]
    (moreKids b5x172 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x194 : loses 6 s6x194 :=
  certify 5 s6x194 [s5x174, s5x175]
    (moreKids b5x174 (moreKids b5x175 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x195 : loses 6 s6x195 :=
  certify 5 s6x195 [s5x175]
    (moreKids b5x175 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x196 : loses 6 s6x196 :=
  certify 5 s6x196 [s5x171, s5x175]
    (moreKids b5x171 (moreKids b5x175 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x197 : loses 6 s6x197 :=
  certify 5 s6x197 [s5x174]
    (moreKids b5x174 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x198 : loses 6 s6x198 :=
  certify 5 s6x198 [s5x176]
    (moreKids b5x176 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x199 : loses 6 s6x199 :=
  certify 5 s6x199 [s5x172, s5x174]
    (moreKids b5x172 (moreKids b5x174 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x200 : loses 6 s6x200 :=
  certify 5 s6x200 [s5x173, s5x175, s5x176]
    (moreKids b5x173 (moreKids b5x175 (moreKids b5x176 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x201 : loses 6 s6x201 :=
  certify 5 s6x201 [s5x176]
    (moreKids b5x176 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x202 : loses 6 s6x202 :=
  certify 5 s6x202 [s5x176]
    (moreKids b5x176 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x203 : loses 6 s6x203 :=
  certify 5 s6x203 [s5x177, s5x178, s5x179, s5x180, s5x181]
    (moreKids b5x177 (moreKids b5x178 (moreKids b5x179 (moreKids b5x180 (moreKids b5x181 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x204 : loses 6 s6x204 :=
  certify 5 s6x204 [s5x99, s5x178, s5x182, s5x183, s5x184]
    (moreKids b5x99 (moreKids b5x178 (moreKids b5x182 (moreKids b5x183 (moreKids b5x184 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x205 : loses 6 s6x205 :=
  certify 5 s6x205 [s5x177, s5x182, s5x185]
    (moreKids b5x177 (moreKids b5x182 (moreKids b5x185 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x206 : loses 6 s6x206 :=
  certify 5 s6x206 [s5x55, s5x106, s5x178, s5x185, s5x186, s5x187]
    (moreKids b5x55 (moreKids b5x106 (moreKids b5x178 (moreKids b5x185 (moreKids b5x186 (moreKids b5x187 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x207 : loses 6 s6x207 :=
  certify 5 s6x207 [s5x106, s5x179, s5x188, s5x189]
    (moreKids b5x106 (moreKids b5x179 (moreKids b5x188 (moreKids b5x189 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x208 : loses 6 s6x208 :=
  certify 5 s6x208 [s5x56, s5x104, s5x180, s5x183, s5x186, s5x188]
    (moreKids b5x56 (moreKids b5x104 (moreKids b5x180 (moreKids b5x183 (moreKids b5x186 (moreKids b5x188 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x209 : loses 6 s6x209 :=
  certify 5 s6x209 [s5x105, s5x181, s5x184, s5x187, s5x189]
    (moreKids b5x105 (moreKids b5x181 (moreKids b5x184 (moreKids b5x187 (moreKids b5x189 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x210 : loses 6 s6x210 :=
  certify 5 s6x210 [s5x180, s5x190, s5x191, s5x192]
    (moreKids b5x180 (moreKids b5x190 (moreKids b5x191 (moreKids b5x192 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x211 : loses 6 s6x211 :=
  certify 5 s6x211 [s5x63, s5x193]
    (moreKids b5x63 (moreKids b5x193 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x212 : loses 6 s6x212 :=
  certify 5 s6x212 [s5x116, s5x183, s5x190, s5x194]
    (moreKids b5x116 (moreKids b5x183 (moreKids b5x190 (moreKids b5x194 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x213 : loses 6 s6x213 :=
  certify 5 s6x213 [s5x66, s5x124, s5x186, s5x190, s5x193, s5x195]
    (moreKids b5x66 (moreKids b5x124 (moreKids b5x186 (moreKids b5x190 (moreKids b5x193 (moreKids b5x195 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x214 : loses 6 s6x214 :=
  certify 5 s6x214 [s5x123, s5x191, s5x194, s5x195, s5x196]
    (moreKids b5x123 (moreKids b5x191 (moreKids b5x194 (moreKids b5x195 (moreKids b5x196 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x215 : loses 6 s6x215 :=
  certify 5 s6x215 [s5x124, s5x188, s5x192, s5x196]
    (moreKids b5x124 (moreKids b5x188 (moreKids b5x192 (moreKids b5x196 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x216 : loses 6 s6x216 :=
  certify 5 s6x216 [s5x181, s5x197, s5x198, s5x199]
    (moreKids b5x181 (moreKids b5x197 (moreKids b5x198 (moreKids b5x199 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x217 : loses 6 s6x217 :=
  certify 5 s6x217 [s5x200]
    (moreKids b5x200 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x218 : loses 6 s6x218 :=
  certify 5 s6x218 [s5x140, s5x184, s5x197, s5x201]
    (moreKids b5x140 (moreKids b5x184 (moreKids b5x197 (moreKids b5x201 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x219 : loses 6 s6x219 :=
  certify 5 s6x219 [s5x148, s5x187, s5x197, s5x200, s5x202]
    (moreKids b5x148 (moreKids b5x187 (moreKids b5x197 (moreKids b5x200 (moreKids b5x202 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x220 : loses 6 s6x220 :=
  certify 5 s6x220 [s5x147, s5x198, s5x201, s5x202, s5x203]
    (moreKids b5x147 (moreKids b5x198 (moreKids b5x201 (moreKids b5x202 (moreKids b5x203 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x221 : loses 6 s6x221 :=
  certify 5 s6x221 [s5x148, s5x189, s5x199, s5x203]
    (moreKids b5x148 (moreKids b5x189 (moreKids b5x199 (moreKids b5x203 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x222 : loses 6 s6x222 :=
  certify 5 s6x222 [s5x177, s5x204, s5x205]
    (moreKids b5x177 (moreKids b5x204 (moreKids b5x205 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x223 : loses 6 s6x223 :=
  certify 5 s6x223 [s5x178, s5x190, s5x197, s5x204, s5x206, s5x207]
    (moreKids b5x178 (moreKids b5x190 (moreKids b5x197 (moreKids b5x204 (moreKids b5x206 (moreKids b5x207 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x224 : loses 6 s6x224 :=
  certify 5 s6x224 [s5x180, s5x198, s5x205, s5x206, s5x208]
    (moreKids b5x180 (moreKids b5x198 (moreKids b5x205 (moreKids b5x206 (moreKids b5x208 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x225 : loses 6 s6x225 :=
  certify 5 s6x225 [s5x181, s5x191, s5x207, s5x209]
    (moreKids b5x181 (moreKids b5x191 (moreKids b5x207 (moreKids b5x209 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x226 : loses 6 s6x226 :=
  certify 5 s6x226 [s5x179, s5x192, s5x199, s5x208, s5x209]
    (moreKids b5x179 (moreKids b5x192 (moreKids b5x199 (moreKids b5x208 (moreKids b5x209 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x227 : loses 6 s6x227 :=
  certify 5 s6x227 [s5x210]
    (moreKids b5x210 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x228 : loses 6 s6x228 :=
  certify 5 s6x228 [s5x76, s5x193, s5x200, s5x210]
    (moreKids b5x76 (moreKids b5x193 (moreKids b5x200 (moreKids b5x210 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x229 : loses 6 s6x229 :=
  certify 5 s6x229 [s5x182, s5x204, s5x211]
    (moreKids b5x182 (moreKids b5x204 (moreKids b5x211 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x230 : loses 6 s6x230 :=
  certify 5 s6x230 [s5x160, s5x183, s5x201, s5x206, s5x211]
    (moreKids b5x160 (moreKids b5x183 (moreKids b5x201 (moreKids b5x206 (moreKids b5x211 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x231 : loses 6 s6x231 :=
  certify 5 s6x231 [s5x161, s5x184, s5x194, s5x207]
    (moreKids b5x161 (moreKids b5x184 (moreKids b5x194 (moreKids b5x207 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x232 : loses 6 s6x232 :=
  certify 5 s6x232 [s5x185, s5x204, s5x210, s5x212]
    (moreKids b5x185 (moreKids b5x204 (moreKids b5x210 (moreKids b5x212 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x233 : loses 6 s6x233 :=
  certify 5 s6x233 [s5x205, s5x211, s5x212]
    (moreKids b5x205 (moreKids b5x211 (moreKids b5x212 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x234 : loses 6 s6x234 :=
  certify 5 s6x234 [s5x79, s5x164, s5x186, s5x202, s5x206, s5x212]
    (moreKids b5x79 (moreKids b5x164 (moreKids b5x186 (moreKids b5x202 (moreKids b5x206 (moreKids b5x212 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x235 : loses 6 s6x235 :=
  certify 5 s6x235 [s5x165, s5x187, s5x195, s5x207]
    (moreKids b5x165 (moreKids b5x187 (moreKids b5x195 (moreKids b5x207 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x236 : loses 6 s6x236 :=
  certify 5 s6x236 [s5x164, s5x188, s5x203, s5x208]
    (moreKids b5x164 (moreKids b5x188 (moreKids b5x203 (moreKids b5x208 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x237 : loses 6 s6x237 :=
  certify 5 s6x237 [s5x165, s5x189, s5x196, s5x209]
    (moreKids b5x165 (moreKids b5x189 (moreKids b5x196 (moreKids b5x209 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x238 : loses 6 s6x238 :=
  certify 5 s6x238 [s5x179, s5x213, s5x214, s5x215, s5x216]
    (moreKids b5x179 (moreKids b5x213 (moreKids b5x214 (moreKids b5x215 (moreKids b5x216 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x239 : loses 6 s6x239 :=
  certify 5 s6x239 [s5x94, s5x214, s5x217, s5x218]
    (moreKids b5x94 (moreKids b5x214 (moreKids b5x217 (moreKids b5x218 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x240 : loses 6 s6x240 :=
  certify 5 s6x240 [s5x102, s5x213, s5x219]
    (moreKids b5x102 (moreKids b5x213 (moreKids b5x219 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x241 : loses 6 s6x241 :=
  certify 5 s6x241 [s5x106, s5x214, s5x220, s5x221]
    (moreKids b5x106 (moreKids b5x214 (moreKids b5x220 (moreKids b5x221 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x242 : loses 6 s6x242 :=
  certify 5 s6x242 [s5x107, s5x188, s5x215, s5x217, s5x219, s5x220]
    (moreKids b5x107 (moreKids b5x188 (moreKids b5x215 (moreKids b5x217 (moreKids b5x219 (moreKids b5x220 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x243 : loses 6 s6x243 :=
  certify 5 s6x243 [s5x108, s5x189, s5x216, s5x218, s5x221]
    (moreKids b5x108 (moreKids b5x189 (moreKids b5x216 (moreKids b5x218 (moreKids b5x221 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x244 : loses 6 s6x244 :=
  certify 5 s6x244 [s5x192, s5x215, s5x222, s5x223, s5x224, s5x225, s5x226]
    (moreKids b5x192 (moreKids b5x215 (moreKids b5x222 (moreKids b5x223 (moreKids b5x224 (moreKids b5x225 (moreKids b5x226 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x245 : loses 6 s6x245 :=
  certify 5 s6x245 [s5x44, s5x47]
    (moreKids b5x44 (moreKids b5x47 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x246 : loses 6 s6x246 :=
  certify 5 s6x246 [s5x172]
    (moreKids b5x172 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x247 : loses 6 s6x247 :=
  certify 5 s6x247 [s5x112, s5x217, s5x223, s5x227, s5x228]
    (moreKids b5x112 (moreKids b5x217 (moreKids b5x223 (moreKids b5x227 (moreKids b5x228 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x248 : loses 6 s6x248 :=
  certify 5 s6x248 [s5x121, s5x219, s5x222, s5x227, s5x229]
    (moreKids b5x121 (moreKids b5x219 (moreKids b5x222 (moreKids b5x227 (moreKids b5x229 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x249 : loses 6 s6x249 :=
  certify 5 s6x249 [s5x124, s5x220, s5x223, s5x229, s5x230]
    (moreKids b5x124 (moreKids b5x220 (moreKids b5x223 (moreKids b5x229 (moreKids b5x230 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x250 : loses 6 s6x250 :=
  certify 5 s6x250 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x251 : loses 6 s6x251 :=
  certify 5 s6x251 [s5x125, s5x196, s5x225, s5x228, s5x230]
    (moreKids b5x125 (moreKids b5x196 (moreKids b5x225 (moreKids b5x228 (moreKids b5x230 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x252 : loses 6 s6x252 :=
  certify 5 s6x252 [s5x126, s5x226]
    (moreKids b5x126 (moreKids b5x226 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x253 : loses 6 s6x253 :=
  certify 5 s6x253 [s5x130, s5x231]
    (moreKids b5x130 (moreKids b5x231 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x254 : loses 6 s6x254 :=
  certify 5 s6x254 [s5x231]
    (moreKids b5x231 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x255 : loses 6 s6x255 :=
  certify 5 s6x255 [s5x232, s5x233]
    (moreKids b5x232 (moreKids b5x233 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x256 : loses 6 s6x256 :=
  certify 5 s6x256 [s5x133, s5x232]
    (moreKids b5x133 (moreKids b5x232 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x257 : loses 6 s6x257 :=
  certify 5 s6x257 [s5x134, s5x233]
    (moreKids b5x134 (moreKids b5x233 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x258 : loses 6 s6x258 :=
  certify 5 s6x258 [s5x199, s5x216, s5x233, s5x234, s5x235, s5x236, s5x237]
    (moreKids b5x199 (moreKids b5x216 (moreKids b5x233 (moreKids b5x234 (moreKids b5x235 (moreKids b5x236 (moreKids b5x237 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x259 : loses 6 s6x259 :=
  certify 5 s6x259 [s5x48, s5x51]
    (moreKids b5x48 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x260 : loses 6 s6x260 :=
  certify 5 s6x260 [s5x174]
    (moreKids b5x174 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x261 : loses 6 s6x261 :=
  certify 5 s6x261 [s5x136, s5x218, s5x235, s5x238, s5x239]
    (moreKids b5x136 (moreKids b5x218 (moreKids b5x235 (moreKids b5x238 (moreKids b5x239 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x262 : loses 6 s6x262 :=
  certify 5 s6x262 [s5x144, s5x234, s5x238, s5x240, s5x241]
    (moreKids b5x144 (moreKids b5x234 (moreKids b5x238 (moreKids b5x240 (moreKids b5x241 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x263 : loses 6 s6x263 :=
  certify 5 s6x263 [s5x148, s5x221, s5x235, s5x240, s5x242]
    (moreKids b5x148 (moreKids b5x221 (moreKids b5x235 (moreKids b5x240 (moreKids b5x242 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x264 : loses 6 s6x264 :=
  certify 5 s6x264 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x265 : loses 6 s6x265 :=
  certify 5 s6x265 [s5x149, s5x203, s5x237, s5x239, s5x241, s5x242]
    (moreKids b5x149 (moreKids b5x203 (moreKids b5x237 (moreKids b5x239 (moreKids b5x241 (moreKids b5x242 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x266 : loses 6 s6x266 :=
  certify 5 s6x266 [s5x231]
    (moreKids b5x231 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x267 : loses 6 s6x267 :=
  certify 5 s6x267 [s5x243]
    (moreKids b5x243 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x268 : loses 6 s6x268 :=
  certify 5 s6x268 [s5x152, s5x243]
    (moreKids b5x152 (moreKids b5x243 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x269 : loses 6 s6x269 :=
  certify 5 s6x269 [s5x213, s5x222, s5x234, s5x244, s5x245]
    (moreKids b5x213 (moreKids b5x222 (moreKids b5x234 (moreKids b5x244 (moreKids b5x245 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x270 : loses 6 s6x270 :=
  certify 5 s6x270 [s5x243]
    (moreKids b5x243 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x271 : loses 6 s6x271 :=
  certify 5 s6x271 [s5x214, s5x223, s5x235, s5x244, s5x246, s5x247]
    (moreKids b5x214 (moreKids b5x223 (moreKids b5x235 (moreKids b5x244 (moreKids b5x246 (moreKids b5x247 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x272 : loses 6 s6x272 :=
  certify 5 s6x272 [s5x224, s5x236]
    (moreKids b5x224 (moreKids b5x236 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x273 : loses 6 s6x273 :=
  certify 5 s6x273 [s5x208, s5x215, s5x237, s5x245, s5x246, s5x248]
    (moreKids b5x208 (moreKids b5x215 (moreKids b5x237 (moreKids b5x245 (moreKids b5x246 (moreKids b5x248 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x274 : loses 6 s6x274 :=
  certify 5 s6x274 [s5x209, s5x216, s5x225, s5x247, s5x248]
    (moreKids b5x209 (moreKids b5x216 (moreKids b5x225 (moreKids b5x247 (moreKids b5x248 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x275 : loses 6 s6x275 :=
  certify 5 s6x275 [s5x232, s5x233]
    (moreKids b5x232 (moreKids b5x233 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x276 : loses 6 s6x276 :=
  certify 5 s6x276 [s5x153, s5x227, s5x238, s5x244]
    (moreKids b5x153 (moreKids b5x227 (moreKids b5x238 (moreKids b5x244 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x277 : loses 6 s6x277 :=
  certify 5 s6x277 [s5x155, s5x217, s5x239, s5x246]
    (moreKids b5x155 (moreKids b5x217 (moreKids b5x239 (moreKids b5x246 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x278 : loses 6 s6x278 :=
  certify 5 s6x278 [s5x156, s5x218, s5x228, s5x247]
    (moreKids b5x156 (moreKids b5x218 (moreKids b5x228 (moreKids b5x247 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x279 : loses 6 s6x279 :=
  certify 5 s6x279 [s5x229, s5x240, s5x244]
    (moreKids b5x229 (moreKids b5x240 (moreKids b5x244 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x280 : loses 6 s6x280 :=
  certify 5 s6x280 [s5x163, s5x219, s5x241, s5x245]
    (moreKids b5x163 (moreKids b5x219 (moreKids b5x241 (moreKids b5x245 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x281 : loses 6 s6x281 :=
  certify 5 s6x281 [s5x164, s5x220, s5x242, s5x246]
    (moreKids b5x164 (moreKids b5x220 (moreKids b5x242 (moreKids b5x246 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x282 : loses 6 s6x282 :=
  certify 5 s6x282 [s5x165, s5x221, s5x230, s5x247]
    (moreKids b5x165 (moreKids b5x221 (moreKids b5x230 (moreKids b5x247 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x283 : loses 6 s6x283 :=
  certify 5 s6x283 [s5x166, s5x248]
    (moreKids b5x166 (moreKids b5x248 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x284 : loses 6 s6x284 :=
  certify 5 s6x284 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x285 : loses 6 s6x285 :=
  certify 5 s6x285 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x286 : loses 6 s6x286 :=
  certify 5 s6x286 [s5x249]
    (moreKids b5x249 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x287 : loses 6 s6x287 :=
  certify 5 s6x287 [s5x120, s5x249]
    (moreKids b5x120 (moreKids b5x249 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x288 : loses 6 s6x288 :=
  certify 5 s6x288 [s5x170, s5x249]
    (moreKids b5x170 (moreKids b5x249 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x289 : loses 6 s6x289 :=
  certify 5 s6x289 [s5x250]
    (moreKids b5x250 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x290 : loses 6 s6x290 :=
  certify 5 s6x290 [s5x143, s5x250]
    (moreKids b5x143 (moreKids b5x250 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x291 : loses 6 s6x291 :=
  certify 5 s6x291 [s5x171, s5x250]
    (moreKids b5x171 (moreKids b5x250 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x292 : loses 6 s6x292 :=
  certify 5 s6x292 [s5x251]
    (moreKids b5x251 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x293 : loses 6 s6x293 :=
  certify 5 s6x293 [s5x249, s5x250, s5x251]
    (moreKids b5x249 (moreKids b5x250 (moreKids b5x251 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x294 : loses 6 s6x294 :=
  certify 5 s6x294 [s5x251]
    (moreKids b5x251 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x295 : loses 6 s6x295 :=
  certify 5 s6x295 [s5x251]
    (moreKids b5x251 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x296 : loses 6 s6x296 :=
  certify 5 s6x296 [s5x213, s5x252, s5x253]
    (moreKids b5x213 (moreKids b5x252 (moreKids b5x253 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x297 : loses 6 s6x297 :=
  certify 5 s6x297 [s5x177, s5x254, s5x255, s5x256]
    (moreKids b5x177 (moreKids b5x254 (moreKids b5x255 (moreKids b5x256 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x298 : loses 6 s6x298 :=
  certify 5 s6x298 [s5x214, s5x254, s5x257, s5x258, s5x259]
    (moreKids b5x214 (moreKids b5x254 (moreKids b5x257 (moreKids b5x258 (moreKids b5x259 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x299 : loses 6 s6x299 :=
  certify 5 s6x299 [s5x178, s5x252, s5x255, s5x259, s5x260, s5x261]
    (moreKids b5x178 (moreKids b5x252 (moreKids b5x255 (moreKids b5x259 (moreKids b5x260 (moreKids b5x261 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x300 : loses 6 s6x300 :=
  certify 5 s6x300 [s5x179, s5x256, s5x259, s5x262, s5x263]
    (moreKids b5x179 (moreKids b5x256 (moreKids b5x259 (moreKids b5x262 (moreKids b5x263 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x301 : loses 6 s6x301 :=
  certify 5 s6x301 [s5x180, s5x215, s5x253, s5x257, s5x260, s5x262]
    (moreKids b5x180 (moreKids b5x215 (moreKids b5x253 (moreKids b5x257 (moreKids b5x260 (moreKids b5x262 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x302 : loses 6 s6x302 :=
  certify 5 s6x302 [s5x181, s5x216, s5x258, s5x261, s5x263]
    (moreKids b5x181 (moreKids b5x216 (moreKids b5x258 (moreKids b5x261 (moreKids b5x263 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x303 : loses 6 s6x303 :=
  certify 5 s6x303 [s5x254, s5x264, s5x265]
    (moreKids b5x254 (moreKids b5x264 (moreKids b5x265 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x304 : loses 6 s6x304 :=
  certify 5 s6x304 [s5x53, s5x94, s5x259, s5x264, s5x266, s5x267]
    (moreKids b5x53 (moreKids b5x94 (moreKids b5x259 (moreKids b5x264 (moreKids b5x266 (moreKids b5x267 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x305 : loses 6 s6x305 :=
  certify 5 s6x305 [s5x54, s5x95, s5x217, s5x257, s5x266, s5x268]
    (moreKids b5x54 (moreKids b5x95 (moreKids b5x217 (moreKids b5x257 (moreKids b5x266 (moreKids b5x268 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x306 : loses 6 s6x306 :=
  certify 5 s6x306 [s5x96, s5x218, s5x258, s5x267, s5x269]
    (moreKids b5x96 (moreKids b5x218 (moreKids b5x258 (moreKids b5x267 (moreKids b5x269 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x307 : loses 6 s6x307 :=
  certify 5 s6x307 [s5x97, s5x259, s5x265, s5x268, s5x269]
    (moreKids b5x97 (moreKids b5x259 (moreKids b5x265 (moreKids b5x268 (moreKids b5x269 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x308 : loses 6 s6x308 :=
  certify 5 s6x308 [s5x98, s5x252, s5x270]
    (moreKids b5x98 (moreKids b5x252 (moreKids b5x270 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x309 : loses 6 s6x309 :=
  certify 5 s6x309 [s5x182, s5x255, s5x265, s5x271]
    (moreKids b5x182 (moreKids b5x255 (moreKids b5x265 (moreKids b5x271 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x310 : loses 6 s6x310 :=
  certify 5 s6x310 [s5x99, s5x259, s5x271, s5x272, s5x273]
    (moreKids b5x99 (moreKids b5x259 (moreKids b5x271 (moreKids b5x272 (moreKids b5x273 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x311 : loses 6 s6x311 :=
  certify 5 s6x311 [s5x100, s5x183, s5x260, s5x268, s5x270, s5x272]
    (moreKids b5x100 (moreKids b5x183 (moreKids b5x260 (moreKids b5x268 (moreKids b5x270 (moreKids b5x272 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x312 : loses 6 s6x312 :=
  certify 5 s6x312 [s5x101, s5x184, s5x261, s5x269, s5x273]
    (moreKids b5x101 (moreKids b5x184 (moreKids b5x261 (moreKids b5x269 (moreKids b5x273 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x313 : loses 6 s6x313 :=
  certify 5 s6x313 [s5x55, s5x102, s5x252, s5x274]
    (moreKids b5x55 (moreKids b5x102 (moreKids b5x252 (moreKids b5x274 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x314 : loses 6 s6x314 :=
  certify 5 s6x314 [s5x56, s5x103, s5x219, s5x253, s5x270, s5x274]
    (moreKids b5x56 (moreKids b5x103 (moreKids b5x219 (moreKids b5x253 (moreKids b5x270 (moreKids b5x274 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x315 : loses 6 s6x315 :=
  certify 5 s6x315 [s5x254, s5x271, s5x275]
    (moreKids b5x254 (moreKids b5x271 (moreKids b5x275 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x316 : loses 6 s6x316 :=
  certify 5 s6x316 [s5x185, s5x255, s5x264, s5x275]
    (moreKids b5x185 (moreKids b5x255 (moreKids b5x264 (moreKids b5x275 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x317 : loses 6 s6x317 :=
  certify 5 s6x317 [s5x256, s5x265, s5x275]
    (moreKids b5x256 (moreKids b5x265 (moreKids b5x275 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x318 : loses 6 s6x318 :=
  certify 5 s6x318 [s5x57, s5x104, s5x220, s5x257, s5x272, s5x276]
    (moreKids b5x57 (moreKids b5x104 (moreKids b5x220 (moreKids b5x257 (moreKids b5x272 (moreKids b5x276 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x319 : loses 6 s6x319 :=
  certify 5 s6x319 [s5x105, s5x221, s5x258, s5x273, s5x277]
    (moreKids b5x105 (moreKids b5x221 (moreKids b5x258 (moreKids b5x273 (moreKids b5x277 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x320 : loses 6 s6x320 :=
  certify 5 s6x320 [s5x58, s5x106, s5x259, s5x275, s5x276, s5x277]
    (moreKids b5x58 (moreKids b5x106 (moreKids b5x259 (moreKids b5x275 (moreKids b5x276 (moreKids b5x277 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x321 : loses 6 s6x321 :=
  certify 5 s6x321 [s5x59, s5x107, s5x186, s5x260, s5x266, s5x274, s5x276]
    (moreKids b5x59 (moreKids b5x107 (moreKids b5x186 (moreKids b5x260 (moreKids b5x266 (moreKids b5x274 (moreKids b5x276 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x322 : loses 6 s6x322 :=
  certify 5 s6x322 [s5x108, s5x187, s5x261, s5x267, s5x277]
    (moreKids b5x108 (moreKids b5x187 (moreKids b5x261 (moreKids b5x267 (moreKids b5x277 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x323 : loses 6 s6x323 :=
  certify 5 s6x323 [s5x60, s5x109, s5x188, s5x262, s5x268, s5x276]
    (moreKids b5x60 (moreKids b5x109 (moreKids b5x188 (moreKids b5x262 (moreKids b5x268 (moreKids b5x276 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x324 : loses 6 s6x324 :=
  certify 5 s6x324 [s5x110, s5x189, s5x263, s5x269, s5x277]
    (moreKids b5x110 (moreKids b5x189 (moreKids b5x263 (moreKids b5x269 (moreKids b5x277 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x325 : loses 6 s6x325 :=
  certify 5 s6x325 [s5x224, s5x278]
    (moreKids b5x224 (moreKids b5x278 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x326 : loses 6 s6x326 :=
  certify 5 s6x326 [s5x222, s5x253, s5x279, s5x280, s5x281]
    (moreKids b5x222 (moreKids b5x253 (moreKids b5x279 (moreKids b5x280 (moreKids b5x281 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x327 : loses 6 s6x327 :=
  certify 5 s6x327 [s5x89, s5x282]
    (moreKids b5x89 (moreKids b5x282 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x328 : loses 6 s6x328 :=
  certify 5 s6x328 [s5x223, s5x257, s5x279, s5x283, s5x284]
    (moreKids b5x223 (moreKids b5x257 (moreKids b5x279 (moreKids b5x283 (moreKids b5x284 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x329 : loses 6 s6x329 :=
  certify 5 s6x329 [s5x33, s5x90, s5x190, s5x260, s5x280, s5x282, s5x284, s5x285, s5x286, s5x287, s5x288]
    (moreKids b5x33 (moreKids b5x90 (moreKids b5x190 (moreKids b5x260 (moreKids b5x280 (moreKids b5x282 (moreKids b5x284 (moreKids b5x285 (moreKids b5x286 (moreKids b5x287 (moreKids b5x288 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x330 : loses 6 s6x330 :=
  certify 5 s6x330 [s5x224, s5x278]
    (moreKids b5x224 (moreKids b5x278 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x331 : loses 6 s6x331 :=
  certify 5 s6x331 [s5x249]
    (moreKids b5x249 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x332 : loses 6 s6x332 :=
  certify 5 s6x332 [s5x191, s5x225, s5x283, s5x286, s5x289]
    (moreKids b5x191 (moreKids b5x225 (moreKids b5x283 (moreKids b5x286 (moreKids b5x289 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x333 : loses 6 s6x333 :=
  certify 5 s6x333 [s5x192, s5x262, s5x281, s5x284, s5x289]
    (moreKids b5x192 (moreKids b5x262 (moreKids b5x281 (moreKids b5x284 (moreKids b5x289 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x334 : loses 6 s6x334 :=
  certify 5 s6x334 [s5x226, s5x287]
    (moreKids b5x226 (moreKids b5x287 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x335 : loses 6 s6x335 :=
  certify 5 s6x335 [s5x44, s5x46, s5x61, s5x290]
    (moreKids b5x44 (moreKids b5x46 (moreKids b5x61 (moreKids b5x290 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x336 : loses 6 s6x336 :=
  certify 5 s6x336 [s5x45, s5x47, s5x62]
    (moreKids b5x45 (moreKids b5x47 (moreKids b5x62 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x337 : loses 6 s6x337 :=
  certify 5 s6x337 [s5x172, s5x290]
    (moreKids b5x172 (moreKids b5x290 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x338 : loses 6 s6x338 :=
  certify 5 s6x338 [s5x173]
    (moreKids b5x173 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x339 : loses 6 s6x339 :=
  certify 5 s6x339 [s5x63, s5x111, s5x227, s5x279, s5x291, s5x292]
    (moreKids b5x63 (moreKids b5x111 (moreKids b5x227 (moreKids b5x279 (moreKids b5x291 (moreKids b5x292 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x340 : loses 6 s6x340 :=
  certify 5 s6x340 [s5x64, s5x112, s5x193, s5x266, s5x284, s5x291, s5x293]
    (moreKids b5x64 (moreKids b5x112 (moreKids b5x193 (moreKids b5x266 (moreKids b5x284 (moreKids b5x291 (moreKids b5x293 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x341 : loses 6 s6x341 :=
  certify 5 s6x341 [s5x65, s5x113, s5x228, s5x283, s5x293, s5x294]
    (moreKids b5x65 (moreKids b5x113 (moreKids b5x228 (moreKids b5x283 (moreKids b5x293 (moreKids b5x294 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x342 : loses 6 s6x342 :=
  certify 5 s6x342 [s5x114, s5x268, s5x284, s5x292, s5x294]
    (moreKids b5x114 (moreKids b5x268 (moreKids b5x284 (moreKids b5x292 (moreKids b5x294 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x343 : loses 6 s6x343 :=
  certify 5 s6x343 [s5x117, s5x295]
    (moreKids b5x117 (moreKids b5x295 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x344 : loses 6 s6x344 :=
  certify 5 s6x344 [s5x115, s5x270, s5x280, s5x292, s5x296]
    (moreKids b5x115 (moreKids b5x270 (moreKids b5x280 (moreKids b5x292 (moreKids b5x296 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x345 : loses 6 s6x345 :=
  certify 5 s6x345 [s5x91, s5x282]
    (moreKids b5x91 (moreKids b5x282 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x346 : loses 6 s6x346 :=
  certify 5 s6x346 [s5x116, s5x272, s5x284, s5x296, s5x297]
    (moreKids b5x116 (moreKids b5x272 (moreKids b5x284 (moreKids b5x296 (moreKids b5x297 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x347 : loses 6 s6x347 :=
  certify 5 s6x347 [s5x117, s5x295]
    (moreKids b5x117 (moreKids b5x295 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x348 : loses 6 s6x348 :=
  certify 5 s6x348 [s5x118, s5x194, s5x286, s5x294, s5x297]
    (moreKids b5x118 (moreKids b5x194 (moreKids b5x286 (moreKids b5x294 (moreKids b5x297 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x349 : loses 6 s6x349 :=
  certify 5 s6x349 [s5x119, s5x287]
    (moreKids b5x119 (moreKids b5x287 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x350 : loses 6 s6x350 :=
  certify 5 s6x350 [s5x120, s5x290]
    (moreKids b5x120 (moreKids b5x290 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x351 : loses 6 s6x351 :=
  certify 5 s6x351 [s5x229, s5x279, s5x296, s5x298]
    (moreKids b5x229 (moreKids b5x279 (moreKids b5x296 (moreKids b5x298 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x352 : loses 6 s6x352 :=
  certify 5 s6x352 [s5x66, s5x121, s5x274, s5x280, s5x291, s5x298]
    (moreKids b5x66 (moreKids b5x121 (moreKids b5x274 (moreKids b5x280 (moreKids b5x291 (moreKids b5x298 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x353 : loses 6 s6x353 :=
  certify 5 s6x353 [s5x122, s5x281, s5x292, s5x298]
    (moreKids b5x122 (moreKids b5x281 (moreKids b5x292 (moreKids b5x298 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x354 : loses 6 s6x354 :=
  certify 5 s6x354 [s5x92, s5x282]
    (moreKids b5x92 (moreKids b5x282 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x355 : loses 6 s6x355 :=
  certify 5 s6x355 [s5x67, s5x123, s5x230, s5x283, s5x297, s5x299]
    (moreKids b5x67 (moreKids b5x123 (moreKids b5x230 (moreKids b5x283 (moreKids b5x297 (moreKids b5x299 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x356 : loses 6 s6x356 :=
  certify 5 s6x356 [s5x68]
    (moreKids b5x68 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x357 : loses 6 s6x357 :=
  certify 5 s6x357 [s5x69, s5x124, s5x276, s5x284, s5x298, s5x299]
    (moreKids b5x69 (moreKids b5x124 (moreKids b5x276 (moreKids b5x284 (moreKids b5x298 (moreKids b5x299 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x358 : loses 6 s6x358 :=
  certify 5 s6x358 [s5x127, s5x300]
    (moreKids b5x127 (moreKids b5x300 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x359 : loses 6 s6x359 :=
  certify 5 s6x359 [s5x288, s5x300]
    (moreKids b5x288 (moreKids b5x300 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x360 : loses 6 s6x360 :=
  certify 5 s6x360 [s5x70, s5x125, s5x195, s5x286, s5x293, s5x299]
    (moreKids b5x70 (moreKids b5x125 (moreKids b5x195 (moreKids b5x286 (moreKids b5x293 (moreKids b5x299 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x361 : loses 6 s6x361 :=
  certify 5 s6x361 [s5x71, s5x126, s5x287, s5x301]
    (moreKids b5x71 (moreKids b5x126 (moreKids b5x287 (moreKids b5x301 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x362 : loses 6 s6x362 :=
  certify 5 s6x362 [s5x72, s5x127, s5x288, s5x302, s5x303, s5x304]
    (moreKids b5x72 (moreKids b5x127 (moreKids b5x288 (moreKids b5x302 (moreKids b5x303 (moreKids b5x304 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x363 : loses 6 s6x363 :=
  certify 5 s6x363 [s5x73, s5x128, s5x196, s5x289, s5x294, s5x299]
    (moreKids b5x73 (moreKids b5x128 (moreKids b5x196 (moreKids b5x289 (moreKids b5x294 (moreKids b5x299 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x364 : loses 6 s6x364 :=
  certify 5 s6x364 [s5x231, s5x305]
    (moreKids b5x231 (moreKids b5x305 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x365 : loses 6 s6x365 :=
  certify 5 s6x365 [s5x129, s5x305]
    (moreKids b5x129 (moreKids b5x305 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x366 : loses 6 s6x366 :=
  certify 5 s6x366 [s5x74, s5x130, s5x305]
    (moreKids b5x74 (moreKids b5x130 (moreKids b5x305 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x367 : loses 6 s6x367 :=
  certify 5 s6x367 [s5x33, s5x305]
    (moreKids b5x33 (moreKids b5x305 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x368 : loses 6 s6x368 :=
  certify 5 s6x368 [s5x306]
    (moreKids b5x306 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x369 : loses 6 s6x369 :=
  certify 5 s6x369 [s5x306, s5x307, s5x308]
    (moreKids b5x306 (moreKids b5x307 (moreKids b5x308 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x370 : loses 6 s6x370 :=
  certify 5 s6x370 [s5x232, s5x307]
    (moreKids b5x232 (moreKids b5x307 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x371 : loses 6 s6x371 :=
  certify 5 s6x371 [s5x233, s5x308]
    (moreKids b5x233 (moreKids b5x308 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x372 : loses 6 s6x372 :=
  certify 5 s6x372 [s5x306]
    (moreKids b5x306 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x373 : loses 6 s6x373 :=
  certify 5 s6x373 [s5x131, s5x307]
    (moreKids b5x131 (moreKids b5x307 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x374 : loses 6 s6x374 :=
  certify 5 s6x374 [s5x132, s5x308]
    (moreKids b5x132 (moreKids b5x308 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x375 : loses 6 s6x375 :=
  certify 5 s6x375 [s5x306]
    (moreKids b5x306 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x376 : loses 6 s6x376 :=
  certify 5 s6x376 [s5x75, s5x133, s5x301, s5x307]
    (moreKids b5x75 (moreKids b5x133 (moreKids b5x301 (moreKids b5x307 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x377 : loses 6 s6x377 :=
  certify 5 s6x377 [s5x134, s5x308]
    (moreKids b5x134 (moreKids b5x308 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x378 : loses 6 s6x378 :=
  certify 5 s6x378 [s5x236, s5x309]
    (moreKids b5x236 (moreKids b5x309 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x379 : loses 6 s6x379 :=
  certify 5 s6x379 [s5x234, s5x310, s5x311, s5x312, s5x313]
    (moreKids b5x234 (moreKids b5x310 (moreKids b5x311 (moreKids b5x312 (moreKids b5x313 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x380 : loses 6 s6x380 :=
  certify 5 s6x380 [s5x235, s5x258, s5x310, s5x314, s5x315]
    (moreKids b5x235 (moreKids b5x258 (moreKids b5x310 (moreKids b5x314 (moreKids b5x315 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x381 : loses 6 s6x381 :=
  certify 5 s6x381 [s5x34, s5x197, s5x261, s5x308, s5x311, s5x315, s5x316, s5x317]
    (moreKids b5x34 (moreKids b5x197 (moreKids b5x261 (moreKids b5x308 (moreKids b5x311 (moreKids b5x315 (moreKids b5x316 (moreKids b5x317 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x382 : loses 6 s6x382 :=
  certify 5 s6x382 [s5x236, s5x309]
    (moreKids b5x236 (moreKids b5x309 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x383 : loses 6 s6x383 :=
  certify 5 s6x383 [s5x250]
    (moreKids b5x250 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x384 : loses 6 s6x384 :=
  certify 5 s6x384 [s5x198, s5x237, s5x312, s5x314, s5x317, s5x318]
    (moreKids b5x198 (moreKids b5x237 (moreKids b5x312 (moreKids b5x314 (moreKids b5x317 (moreKids b5x318 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x385 : loses 6 s6x385 :=
  certify 5 s6x385 [s5x199, s5x263, s5x313, s5x315, s5x318]
    (moreKids b5x199 (moreKids b5x263 (moreKids b5x313 (moreKids b5x315 (moreKids b5x318 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x386 : loses 6 s6x386 :=
  certify 5 s6x386 [s5x48, s5x50, s5x319]
    (moreKids b5x48 (moreKids b5x50 (moreKids b5x319 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x387 : loses 6 s6x387 :=
  certify 5 s6x387 [s5x49, s5x51]
    (moreKids b5x49 (moreKids b5x51 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x388 : loses 6 s6x388 :=
  certify 5 s6x388 [s5x174, s5x319]
    (moreKids b5x174 (moreKids b5x319 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x389 : loses 6 s6x389 :=
  certify 5 s6x389 [s5x175]
    (moreKids b5x175 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x390 : loses 6 s6x390 :=
  certify 5 s6x390 [s5x135, s5x238, s5x310, s5x320, s5x321]
    (moreKids b5x135 (moreKids b5x238 (moreKids b5x310 (moreKids b5x320 (moreKids b5x321 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x391 : loses 6 s6x391 :=
  certify 5 s6x391 [s5x136, s5x200, s5x267, s5x315, s5x320, s5x322]
    (moreKids b5x136 (moreKids b5x200 (moreKids b5x267 (moreKids b5x315 (moreKids b5x320 (moreKids b5x322 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x392 : loses 6 s6x392 :=
  certify 5 s6x392 [s5x137, s5x239, s5x314, s5x322, s5x323]
    (moreKids b5x137 (moreKids b5x239 (moreKids b5x314 (moreKids b5x322 (moreKids b5x323 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x393 : loses 6 s6x393 :=
  certify 5 s6x393 [s5x138, s5x269, s5x315, s5x321, s5x323]
    (moreKids b5x138 (moreKids b5x269 (moreKids b5x315 (moreKids b5x321 (moreKids b5x323 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x394 : loses 6 s6x394 :=
  certify 5 s6x394 [s5x141, s5x324]
    (moreKids b5x141 (moreKids b5x324 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x395 : loses 6 s6x395 :=
  certify 5 s6x395 [s5x139, s5x311, s5x321, s5x325, s5x326]
    (moreKids b5x139 (moreKids b5x311 (moreKids b5x321 (moreKids b5x325 (moreKids b5x326 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x396 : loses 6 s6x396 :=
  certify 5 s6x396 [s5x140, s5x273, s5x315, s5x325, s5x327]
    (moreKids b5x140 (moreKids b5x273 (moreKids b5x315 (moreKids b5x325 (moreKids b5x327 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x397 : loses 6 s6x397 :=
  certify 5 s6x397 [s5x141, s5x324]
    (moreKids b5x141 (moreKids b5x324 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x398 : loses 6 s6x398 :=
  certify 5 s6x398 [s5x142, s5x201, s5x317, s5x323, s5x326, s5x327]
    (moreKids b5x142 (moreKids b5x201 (moreKids b5x317 (moreKids b5x323 (moreKids b5x326 (moreKids b5x327 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x399 : loses 6 s6x399 :=
  certify 5 s6x399 [s5x143, s5x319]
    (moreKids b5x143 (moreKids b5x319 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x400 : loses 6 s6x400 :=
  certify 5 s6x400 [s5x240, s5x310, s5x325, s5x328]
    (moreKids b5x240 (moreKids b5x310 (moreKids b5x325 (moreKids b5x328 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x401 : loses 6 s6x401 :=
  certify 5 s6x401 [s5x144, s5x311, s5x320, s5x328, s5x329]
    (moreKids b5x144 (moreKids b5x311 (moreKids b5x320 (moreKids b5x328 (moreKids b5x329 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x402 : loses 6 s6x402 :=
  certify 5 s6x402 [s5x145, s5x241, s5x312, s5x326, s5x329]
    (moreKids b5x145 (moreKids b5x241 (moreKids b5x312 (moreKids b5x326 (moreKids b5x329 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x403 : loses 6 s6x403 :=
  certify 5 s6x403 [s5x146, s5x313, s5x321, s5x328]
    (moreKids b5x146 (moreKids b5x313 (moreKids b5x321 (moreKids b5x328 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x404 : loses 6 s6x404 :=
  certify 5 s6x404 [s5x147, s5x242, s5x314, s5x327, s5x330]
    (moreKids b5x147 (moreKids b5x242 (moreKids b5x314 (moreKids b5x327 (moreKids b5x330 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x405 : loses 6 s6x405 :=
  certify 5 s6x405 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x406 : loses 6 s6x406 :=
  certify 5 s6x406 [s5x148, s5x277, s5x315, s5x328, s5x330]
    (moreKids b5x148 (moreKids b5x277 (moreKids b5x315 (moreKids b5x328 (moreKids b5x330 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x407 : loses 6 s6x407 :=
  certify 5 s6x407 [s5x331]
    (moreKids b5x331 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x408 : loses 6 s6x408 :=
  certify 5 s6x408 [s5x331]
    (moreKids b5x331 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x409 : loses 6 s6x409 :=
  certify 5 s6x409 [s5x149, s5x202, s5x317, s5x322, s5x329, s5x330]
    (moreKids b5x149 (moreKids b5x202 (moreKids b5x317 (moreKids b5x322 (moreKids b5x329 (moreKids b5x330 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x410 : loses 6 s6x410 :=
  certify 5 s6x410 [s5x150, s5x203, s5x318, s5x323, s5x330]
    (moreKids b5x150 (moreKids b5x203 (moreKids b5x318 (moreKids b5x323 (moreKids b5x330 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x411 : loses 6 s6x411 :=
  certify 5 s6x411 [s5x34, s5x305]
    (moreKids b5x34 (moreKids b5x305 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x412 : loses 6 s6x412 :=
  certify 5 s6x412 [s5x243, s5x332]
    (moreKids b5x243 (moreKids b5x332 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x413 : loses 6 s6x413 :=
  certify 5 s6x413 [s5x332]
    (moreKids b5x332 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x414 : loses 6 s6x414 :=
  certify 5 s6x414 [s5x151, s5x332]
    (moreKids b5x151 (moreKids b5x332 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x415 : loses 6 s6x415 :=
  certify 5 s6x415 [s5x152, s5x332]
    (moreKids b5x152 (moreKids b5x332 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x416 : loses 6 s6x416 :=
  certify 5 s6x416 [s5x40, s5x333]
    (moreKids b5x40 (moreKids b5x333 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x417 : loses 6 s6x417 :=
  certify 5 s6x417 [s5x41, s5x278, s5x309, s5x333]
    (moreKids b5x41 (moreKids b5x278 (moreKids b5x309 (moreKids b5x333 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x418 : loses 6 s6x418 :=
  certify 5 s6x418 [s5x244, s5x279, s5x310, s5x334, s5x335]
    (moreKids b5x244 (moreKids b5x279 (moreKids b5x310 (moreKids b5x334 (moreKids b5x335 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x419 : loses 6 s6x419 :=
  certify 5 s6x419 [s5x252, s5x280, s5x311, s5x335, s5x336, s5x337]
    (moreKids b5x252 (moreKids b5x280 (moreKids b5x311 (moreKids b5x335 (moreKids b5x336 (moreKids b5x337 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x420 : loses 6 s6x420 :=
  certify 5 s6x420 [s5x245, s5x253, s5x312, s5x336, s5x338]
    (moreKids b5x245 (moreKids b5x253 (moreKids b5x312 (moreKids b5x336 (moreKids b5x338 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x421 : loses 6 s6x421 :=
  certify 5 s6x421 [s5x281, s5x313, s5x335, s5x339]
    (moreKids b5x281 (moreKids b5x313 (moreKids b5x335 (moreKids b5x339 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x422 : loses 6 s6x422 :=
  certify 5 s6x422 [s5x334, s5x337, s5x338, s5x339]
    (moreKids b5x334 (moreKids b5x337 (moreKids b5x338 (moreKids b5x339 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x423 : loses 6 s6x423 :=
  certify 5 s6x423 [s5x254, s5x334, s5x340, s5x341]
    (moreKids b5x254 (moreKids b5x334 (moreKids b5x340 (moreKids b5x341 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x424 : loses 6 s6x424 :=
  certify 5 s6x424 [s5x35, s5x204, s5x255, s5x306, s5x337, s5x341, s5x342, s5x343]
    (moreKids b5x35 (moreKids b5x204 (moreKids b5x255 (moreKids b5x306 (moreKids b5x337 (moreKids b5x341 (moreKids b5x342 (moreKids b5x343 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x425 : loses 6 s6x425 :=
  certify 5 s6x425 [s5x333]
    (moreKids b5x333 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x426 : loses 6 s6x426 :=
  certify 5 s6x426 [s5x251]
    (moreKids b5x251 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x427 : loses 6 s6x427 :=
  certify 5 s6x427 [s5x205, s5x338, s5x340, s5x343, s5x344]
    (moreKids b5x205 (moreKids b5x338 (moreKids b5x340 (moreKids b5x343 (moreKids b5x344 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x428 : loses 6 s6x428 :=
  certify 5 s6x428 [s5x256, s5x339, s5x341, s5x344]
    (moreKids b5x256 (moreKids b5x339 (moreKids b5x341 (moreKids b5x344 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x429 : loses 6 s6x429 :=
  certify 5 s6x429 [s5x93, s5x282]
    (moreKids b5x93 (moreKids b5x282 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x430 : loses 6 s6x430 :=
  certify 5 s6x430 [s5x332]
    (moreKids b5x332 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x431 : loses 6 s6x431 :=
  certify 5 s6x431 [s5x246, s5x257, s5x314, s5x340, s5x345]
    (moreKids b5x246 (moreKids b5x257 (moreKids b5x314 (moreKids b5x340 (moreKids b5x345 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x432 : loses 6 s6x432 :=
  certify 5 s6x432 [s5x247, s5x258, s5x283, s5x334, s5x346]
    (moreKids b5x247 (moreKids b5x258 (moreKids b5x283 (moreKids b5x334 (moreKids b5x346 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x433 : loses 6 s6x433 :=
  certify 5 s6x433 [s5x259, s5x284, s5x315, s5x335, s5x341, s5x345, s5x346]
    (moreKids b5x259 (moreKids b5x284 (moreKids b5x315 (moreKids b5x335 (moreKids b5x341 (moreKids b5x345 (moreKids b5x346 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x434 : loses 6 s6x434 :=
  certify 5 s6x434 [s5x41, s5x285, s5x316, s5x342]
    (moreKids b5x41 (moreKids b5x285 (moreKids b5x316 (moreKids b5x342 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x435 : loses 6 s6x435 :=
  certify 5 s6x435 [s5x206, s5x260, s5x317, s5x336, s5x343, s5x345, s5x347]
    (moreKids b5x206 (moreKids b5x260 (moreKids b5x317 (moreKids b5x336 (moreKids b5x343 (moreKids b5x345 (moreKids b5x347 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x436 : loses 6 s6x436 :=
  certify 5 s6x436 [s5x207, s5x261, s5x286, s5x337, s5x346, s5x347]
    (moreKids b5x207 (moreKids b5x261 (moreKids b5x286 (moreKids b5x337 (moreKids b5x346 (moreKids b5x347 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x437 : loses 6 s6x437 :=
  certify 5 s6x437 [s5x307, s5x308]
    (moreKids b5x307 (moreKids b5x308 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x438 : loses 6 s6x438 :=
  certify 5 s6x438 [s5x288, s5x348, s5x349, s5x350, s5x351]
    (moreKids b5x288 (moreKids b5x348 (moreKids b5x349 (moreKids b5x350 (moreKids b5x351 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x439 : loses 6 s6x439 :=
  certify 5 s6x439 [s5x248, s5x338, s5x347]
    (moreKids b5x248 (moreKids b5x338 (moreKids b5x347 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x440 : loses 6 s6x440 :=
  certify 5 s6x440 [s5x208, s5x262, s5x318, s5x344, s5x345]
    (moreKids b5x208 (moreKids b5x262 (moreKids b5x318 (moreKids b5x344 (moreKids b5x345 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x441 : loses 6 s6x441 :=
  certify 5 s6x441 [s5x209, s5x263, s5x289, s5x339, s5x346]
    (moreKids b5x209 (moreKids b5x263 (moreKids b5x289 (moreKids b5x339 (moreKids b5x346 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x442 : loses 6 s6x442 :=
  certify 5 s6x442 [s5x352]
    (moreKids b5x352 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x443 : loses 6 s6x443 :=
  certify 5 s6x443 [s5x290, s5x319, s5x352]
    (moreKids b5x290 (moreKids b5x319 (moreKids b5x352 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x444 : loses 6 s6x444 :=
  certify 5 s6x444 [s5x52]
    (moreKids b5x52 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x445 : loses 6 s6x445 :=
  certify 5 s6x445 [s5x352]
    (moreKids b5x352 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x446 : loses 6 s6x446 :=
  certify 5 s6x446 [s5x176]
    (moreKids b5x176 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x447 : loses 6 s6x447 :=
  certify 5 s6x447 [s5x76, s5x153, s5x291, s5x320, s5x335, s5x353]
    (moreKids b5x76 (moreKids b5x153 (moreKids b5x291 (moreKids b5x320 (moreKids b5x335 (moreKids b5x353 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x448 : loses 6 s6x448 :=
  certify 5 s6x448 [s5x154, s5x292, s5x321, s5x335, s5x354]
    (moreKids b5x154 (moreKids b5x292 (moreKids b5x321 (moreKids b5x335 (moreKids b5x354 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x449 : loses 6 s6x449 :=
  certify 5 s6x449 [s5x334, s5x353, s5x354]
    (moreKids b5x334 (moreKids b5x353 (moreKids b5x354 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x450 : loses 6 s6x450 :=
  certify 5 s6x450 [s5x210, s5x264, s5x341, s5x353, s5x355]
    (moreKids b5x210 (moreKids b5x264 (moreKids b5x341 (moreKids b5x353 (moreKids b5x355 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x451 : loses 6 s6x451 :=
  certify 5 s6x451 [s5x340, s5x355, s5x356]
    (moreKids b5x340 (moreKids b5x355 (moreKids b5x356 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x452 : loses 6 s6x452 :=
  certify 5 s6x452 [s5x265, s5x341, s5x354, s5x356]
    (moreKids b5x265 (moreKids b5x341 (moreKids b5x354 (moreKids b5x356 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x453 : loses 6 s6x453 :=
  certify 5 s6x453 [s5x77, s5x155, s5x266, s5x322, s5x345, s5x355]
    (moreKids b5x77 (moreKids b5x155 (moreKids b5x266 (moreKids b5x322 (moreKids b5x345 (moreKids b5x355 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x454 : loses 6 s6x454 :=
  certify 5 s6x454 [s5x78, s5x156, s5x267, s5x293, s5x346, s5x353]
    (moreKids b5x78 (moreKids b5x156 (moreKids b5x267 (moreKids b5x293 (moreKids b5x346 (moreKids b5x353 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x455 : loses 6 s6x455 :=
  certify 5 s6x455 [s5x157, s5x268, s5x323, s5x345, s5x356]
    (moreKids b5x157 (moreKids b5x268 (moreKids b5x323 (moreKids b5x345 (moreKids b5x356 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x456 : loses 6 s6x456 :=
  certify 5 s6x456 [s5x158, s5x269, s5x294, s5x346, s5x354]
    (moreKids b5x158 (moreKids b5x269 (moreKids b5x294 (moreKids b5x346 (moreKids b5x354 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x457 : loses 6 s6x457 :=
  certify 5 s6x457 [s5x42, s5x357]
    (moreKids b5x42 (moreKids b5x357 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x458 : loses 6 s6x458 :=
  certify 5 s6x458 [s5x41, s5x295, s5x324, s5x357]
    (moreKids b5x41 (moreKids b5x295 (moreKids b5x324 (moreKids b5x357 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x459 : loses 6 s6x459 :=
  certify 5 s6x459 [s5x296, s5x325, s5x335, s5x358]
    (moreKids b5x296 (moreKids b5x325 (moreKids b5x335 (moreKids b5x358 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x460 : loses 6 s6x460 :=
  certify 5 s6x460 [s5x159, s5x270, s5x326, s5x336, s5x359]
    (moreKids b5x159 (moreKids b5x270 (moreKids b5x326 (moreKids b5x336 (moreKids b5x359 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x461 : loses 6 s6x461 :=
  certify 5 s6x461 [s5x337, s5x354, s5x358, s5x359]
    (moreKids b5x337 (moreKids b5x354 (moreKids b5x358 (moreKids b5x359 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x462 : loses 6 s6x462 :=
  certify 5 s6x462 [s5x271, s5x341, s5x358, s5x360]
    (moreKids b5x271 (moreKids b5x341 (moreKids b5x358 (moreKids b5x360 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x463 : loses 6 s6x463 :=
  certify 5 s6x463 [s5x357]
    (moreKids b5x357 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x464 : loses 6 s6x464 :=
  certify 5 s6x464 [s5x211, s5x343, s5x356, s5x359, s5x360]
    (moreKids b5x211 (moreKids b5x343 (moreKids b5x356 (moreKids b5x359 (moreKids b5x360 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x465 : loses 6 s6x465 :=
  certify 5 s6x465 [s5x160, s5x272, s5x327, s5x345, s5x360]
    (moreKids b5x160 (moreKids b5x272 (moreKids b5x327 (moreKids b5x345 (moreKids b5x360 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x466 : loses 6 s6x466 :=
  certify 5 s6x466 [s5x161, s5x273, s5x297, s5x346, s5x358]
    (moreKids b5x161 (moreKids b5x273 (moreKids b5x297 (moreKids b5x346 (moreKids b5x358 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x467 : loses 6 s6x467 :=
  certify 5 s6x467 [s5x162, s5x347, s5x359]
    (moreKids b5x162 (moreKids b5x347 (moreKids b5x359 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x468 : loses 6 s6x468 :=
  certify 5 s6x468 [s5x352]
    (moreKids b5x352 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x469 : loses 6 s6x469 :=
  certify 5 s6x469 [s5x334, s5x358, s5x361]
    (moreKids b5x334 (moreKids b5x358 (moreKids b5x361 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x470 : loses 6 s6x470 :=
  certify 5 s6x470 [s5x298, s5x328, s5x335, s5x361]
    (moreKids b5x298 (moreKids b5x328 (moreKids b5x335 (moreKids b5x361 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x471 : loses 6 s6x471 :=
  certify 5 s6x471 [s5x79, s5x163, s5x274, s5x329, s5x336, s5x362]
    (moreKids b5x79 (moreKids b5x163 (moreKids b5x274 (moreKids b5x329 (moreKids b5x336 (moreKids b5x362 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x472 : loses 6 s6x472 :=
  certify 5 s6x472 [s5x337, s5x353, s5x361, s5x362]
    (moreKids b5x337 (moreKids b5x353 (moreKids b5x361 (moreKids b5x362 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x473 : loses 6 s6x473 :=
  certify 5 s6x473 [s5x338, s5x359, s5x362]
    (moreKids b5x338 (moreKids b5x359 (moreKids b5x362 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x474 : loses 6 s6x474 :=
  certify 5 s6x474 [s5x339, s5x354, s5x361]
    (moreKids b5x339 (moreKids b5x354 (moreKids b5x361 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x475 : loses 6 s6x475 :=
  certify 5 s6x475 [s5x340, s5x360, s5x363]
    (moreKids b5x340 (moreKids b5x360 (moreKids b5x363 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x476 : loses 6 s6x476 :=
  certify 5 s6x476 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x477 : loses 6 s6x477 :=
  certify 5 s6x477 [s5x275, s5x341, s5x361, s5x363]
    (moreKids b5x275 (moreKids b5x341 (moreKids b5x361 (moreKids b5x363 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x478 : loses 6 s6x478 :=
  certify 5 s6x478 [s5x364]
    (moreKids b5x364 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x479 : loses 6 s6x479 :=
  certify 5 s6x479 [s5x364]
    (moreKids b5x364 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x480 : loses 6 s6x480 :=
  certify 5 s6x480 [s5x212, s5x343, s5x355, s5x362, s5x363]
    (moreKids b5x212 (moreKids b5x343 (moreKids b5x355 (moreKids b5x362 (moreKids b5x363 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x481 : loses 6 s6x481 :=
  certify 5 s6x481 [s5x344, s5x356, s5x363]
    (moreKids b5x344 (moreKids b5x356 (moreKids b5x363 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x482 : loses 6 s6x482 :=
  certify 5 s6x482 [s5x80, s5x164, s5x276, s5x330, s5x345, s5x363]
    (moreKids b5x80 (moreKids b5x164 (moreKids b5x276 (moreKids b5x330 (moreKids b5x345 (moreKids b5x363 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x483 : loses 6 s6x483 :=
  certify 5 s6x483 [s5x81, s5x165, s5x277, s5x299, s5x346, s5x361]
    (moreKids b5x81 (moreKids b5x165 (moreKids b5x277 (moreKids b5x299 (moreKids b5x346 (moreKids b5x361 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x484 : loses 6 s6x484 :=
  certify 5 s6x484 [s5x300, s5x331, s5x364]
    (moreKids b5x300 (moreKids b5x331 (moreKids b5x364 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x485 : loses 6 s6x485 :=
  certify 5 s6x485 [s5x82, s5x166, s5x347, s5x362]
    (moreKids b5x82 (moreKids b5x166 (moreKids b5x347 (moreKids b5x362 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x486 : loses 6 s6x486 :=
  certify 5 s6x486 [s5x83, s5x301, s5x365]
    (moreKids b5x83 (moreKids b5x301 (moreKids b5x365 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x487 : loses 6 s6x487 :=
  certify 5 s6x487 [s5x84, s5x167, s5x304, s5x348]
    (moreKids b5x84 (moreKids b5x167 (moreKids b5x304 (moreKids b5x348 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x488 : loses 6 s6x488 :=
  certify 5 s6x488 [s5x302, s5x349]
    (moreKids b5x302 (moreKids b5x349 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x489 : loses 6 s6x489 :=
  certify 5 s6x489 [s5x85, s5x168, s5x303, s5x350]
    (moreKids b5x85 (moreKids b5x168 (moreKids b5x303 (moreKids b5x350 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x490 : loses 6 s6x490 :=
  certify 5 s6x490 [s5x86, s5x169, s5x304, s5x351]
    (moreKids b5x86 (moreKids b5x169 (moreKids b5x304 (moreKids b5x351 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  certify 6 s7x1 [s6x6, s6x7, s6x8, s6x9]
    (moreKids b6x6 (moreKids b6x7 (moreKids b6x8 (moreKids b6x9 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  certify 6 s7x2 [s6x2, s6x10, s6x11, s6x12, s6x13, s6x14]
    (moreKids b6x2 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  certify 6 s7x3 [s6x15, s6x16, s6x17, s6x18, s6x19, s6x20]
    (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  certify 6 s7x4 [s6x3, s6x14, s6x21, s6x22, s6x23, s6x24]
    (moreKids b6x3 (moreKids b6x14 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  certify 6 s7x5 [s6x0, s6x6, s6x10, s6x15, s6x21, s6x25, s6x26, s6x27]
    (moreKids b6x0 (moreKids b6x6 (moreKids b6x10 (moreKids b6x15 (moreKids b6x21 (moreKids b6x25 (moreKids b6x26 (moreKids b6x27 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  certify 6 s7x6 [s6x1, s6x11, s6x16, s6x22, s6x28, s6x29, s6x30]
    (moreKids b6x1 (moreKids b6x11 (moreKids b6x16 (moreKids b6x22 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  certify 6 s7x7 [s6x2, s6x7, s6x17, s6x23, s6x25, s6x28, s6x31, s6x32]
    (moreKids b6x2 (moreKids b6x7 (moreKids b6x17 (moreKids b6x23 (moreKids b6x25 (moreKids b6x28 (moreKids b6x31 (moreKids b6x32 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  certify 6 s7x8 [s6x3, s6x8, s6x12, s6x18, s6x26, s6x29, s6x32, s6x33]
    (moreKids b6x3 (moreKids b6x8 (moreKids b6x12 (moreKids b6x18 (moreKids b6x26 (moreKids b6x29 (moreKids b6x32 (moreKids b6x33 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  certify 6 s7x9 [s6x4, s6x13, s6x19, s6x24, s6x31, s6x33, s6x34]
    (moreKids b6x4 (moreKids b6x13 (moreKids b6x19 (moreKids b6x24 (moreKids b6x31 (moreKids b6x33 (moreKids b6x34 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  certify 6 s7x10 [s6x5, s6x9, s6x14, s6x20, s6x27, s6x30, s6x32, s6x34]
    (moreKids b6x5 (moreKids b6x9 (moreKids b6x14 (moreKids b6x20 (moreKids b6x27 (moreKids b6x30 (moreKids b6x32 (moreKids b6x34 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  certify 6 s7x11 [s6x35, s6x36, s6x37, s6x38, s6x39]
    (moreKids b6x35 (moreKids b6x36 (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  certify 6 s7x12 [s6x40, s6x41, s6x42, s6x43, s6x44]
    (moreKids b6x40 (moreKids b6x41 (moreKids b6x42 (moreKids b6x43 (moreKids b6x44 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  certify 6 s7x13 [s6x45, s6x46, s6x47, s6x48, s6x49]
    (moreKids b6x45 (moreKids b6x46 (moreKids b6x47 (moreKids b6x48 (moreKids b6x49 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  certify 6 s7x14 [s6x36, s6x40, s6x45, s6x50, s6x51, s6x52]
    (moreKids b6x36 (moreKids b6x40 (moreKids b6x45 (moreKids b6x50 (moreKids b6x51 (moreKids b6x52 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  certify 6 s7x15 [s6x37, s6x41, s6x46, s6x52, s6x53, s6x54]
    (moreKids b6x37 (moreKids b6x41 (moreKids b6x46 (moreKids b6x52 (moreKids b6x53 (moreKids b6x54 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  certify 6 s7x16 [s6x42, s6x47, s6x53, s6x55]
    (moreKids b6x42 (moreKids b6x47 (moreKids b6x53 (moreKids b6x55 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  certify 6 s7x17 [s6x43, s6x48, s6x50, s6x55]
    (moreKids b6x43 (moreKids b6x48 (moreKids b6x50 (moreKids b6x55 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  certify 6 s7x18 [s6x38, s6x51, s6x54, s6x56]
    (moreKids b6x38 (moreKids b6x51 (moreKids b6x54 (moreKids b6x56 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  certify 6 s7x19 [s6x39, s6x44, s6x49, s6x52, s6x55, s6x56]
    (moreKids b6x39 (moreKids b6x44 (moreKids b6x49 (moreKids b6x52 (moreKids b6x55 (moreKids b6x56 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  certify 6 s7x20 [s6x57, s6x58, s6x59, s6x60, s6x61, s6x62]
    (moreKids b6x57 (moreKids b6x58 (moreKids b6x59 (moreKids b6x60 (moreKids b6x61 (moreKids b6x62 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  certify 6 s7x21 [s6x62, s6x63, s6x64, s6x65, s6x66, s6x67, s6x68, s6x69, s6x70, s6x71, s6x72, s6x73]
    (moreKids b6x62 (moreKids b6x63 (moreKids b6x64 (moreKids b6x65 (moreKids b6x66 (moreKids b6x67 (moreKids b6x68 (moreKids b6x69 (moreKids b6x70 (moreKids b6x71 (moreKids b6x72 (moreKids b6x73 (noKids 6)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  certify 6 s7x22 [s6x74, s6x75]
    (moreKids b6x74 (moreKids b6x75 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  certify 6 s7x23 [s6x76, s6x77]
    (moreKids b6x76 (moreKids b6x77 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  certify 6 s7x24 [s6x74, s6x78]
    (moreKids b6x74 (moreKids b6x78 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  certify 6 s7x25 [s6x63, s6x79, s6x80]
    (moreKids b6x63 (moreKids b6x79 (moreKids b6x80 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  certify 6 s7x26 [s6x57, s6x64, s6x81, s6x82, s6x83, s6x84]
    (moreKids b6x57 (moreKids b6x64 (moreKids b6x81 (moreKids b6x82 (moreKids b6x83 (moreKids b6x84 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  certify 6 s7x27 [s6x65, s6x79, s6x80]
    (moreKids b6x65 (moreKids b6x79 (moreKids b6x80 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  certify 6 s7x28 [s6x58, s6x66, s6x81, s6x85, s6x86]
    (moreKids b6x58 (moreKids b6x66 (moreKids b6x81 (moreKids b6x85 (moreKids b6x86 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  certify 6 s7x29 [s6x59, s6x67, s6x87, s6x88, s6x89, s6x90]
    (moreKids b6x59 (moreKids b6x67 (moreKids b6x87 (moreKids b6x88 (moreKids b6x89 (moreKids b6x90 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  certify 6 s7x30 [s6x60, s6x68, s6x75, s6x76, s6x78, s6x80, s6x82, s6x85, s6x90, s6x91, s6x92, s6x93, s6x94]
    (moreKids b6x60 (moreKids b6x68 (moreKids b6x75 (moreKids b6x76 (moreKids b6x78 (moreKids b6x80 (moreKids b6x82 (moreKids b6x85 (moreKids b6x90 (moreKids b6x91 (moreKids b6x92 (moreKids b6x93 (moreKids b6x94 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  certify 6 s7x31 [s6x69]
    (moreKids b6x69 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  certify 6 s7x32 [s6x70]
    (moreKids b6x70 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  certify 6 s7x33 [s6x62, s6x83, s6x86, s6x87, s6x91, s6x95, s6x96]
    (moreKids b6x62 (moreKids b6x83 (moreKids b6x86 (moreKids b6x87 (moreKids b6x91 (moreKids b6x95 (moreKids b6x96 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  certify 6 s7x34 [s6x71, s6x84, s6x88, s6x92, s6x95, s6x97]
    (moreKids b6x71 (moreKids b6x84 (moreKids b6x88 (moreKids b6x92 (moreKids b6x95 (moreKids b6x97 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  certify 6 s7x35 [s6x61, s6x72, s6x89, s6x90, s6x96, s6x97]
    (moreKids b6x61 (moreKids b6x72 (moreKids b6x89 (moreKids b6x90 (moreKids b6x96 (moreKids b6x97 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  certify 6 s7x36 [s6x77, s6x93]
    (moreKids b6x77 (moreKids b6x93 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  certify 6 s7x37 [s6x98, s6x99, s6x100]
    (moreKids b6x98 (moreKids b6x99 (moreKids b6x100 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  certify 6 s7x38 [s6x100, s6x101, s6x102]
    (moreKids b6x100 (moreKids b6x101 (moreKids b6x102 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x39 : loses 7 s7x39 :=
  certify 6 s7x39 [s6x98, s6x101, s6x103]
    (moreKids b6x98 (moreKids b6x101 (moreKids b6x103 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x40 : loses 7 s7x40 :=
  certify 6 s7x40 [s6x99, s6x102, s6x104]
    (moreKids b6x99 (moreKids b6x102 (moreKids b6x104 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x41 : loses 7 s7x41 :=
  certify 6 s7x41 [s6x100, s6x103, s6x104]
    (moreKids b6x100 (moreKids b6x103 (moreKids b6x104 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x42 : loses 7 s7x42 :=
  certify 6 s7x42 [s6x105, s6x106, s6x107, s6x108]
    (moreKids b6x105 (moreKids b6x106 (moreKids b6x107 (moreKids b6x108 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x43 : loses 7 s7x43 :=
  certify 6 s7x43 [s6x105, s6x109, s6x110]
    (moreKids b6x105 (moreKids b6x109 (moreKids b6x110 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x44 : loses 7 s7x44 :=
  certify 6 s7x44 [s6x106, s6x110, s6x111]
    (moreKids b6x106 (moreKids b6x110 (moreKids b6x111 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x45 : loses 7 s7x45 :=
  certify 6 s7x45 [s6x107, s6x109, s6x111, s6x112]
    (moreKids b6x107 (moreKids b6x109 (moreKids b6x111 (moreKids b6x112 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x46 : loses 7 s7x46 :=
  certify 6 s7x46 [s6x108, s6x110, s6x112]
    (moreKids b6x108 (moreKids b6x110 (moreKids b6x112 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x47 : loses 7 s7x47 :=
  certify 6 s7x47 [s6x113, s6x114, s6x115, s6x116, s6x117, s6x118, s6x119, s6x120]
    (moreKids b6x113 (moreKids b6x114 (moreKids b6x115 (moreKids b6x116 (moreKids b6x117 (moreKids b6x118 (moreKids b6x119 (moreKids b6x120 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x48 : loses 7 s7x48 :=
  certify 6 s7x48 [s6x42, s6x119, s6x121, s6x122, s6x123, s6x124, s6x125, s6x126, s6x127, s6x128, s6x129, s6x130, s6x131, s6x132]
    (moreKids b6x42 (moreKids b6x119 (moreKids b6x121 (moreKids b6x122 (moreKids b6x123 (moreKids b6x124 (moreKids b6x125 (moreKids b6x126 (moreKids b6x127 (moreKids b6x128 (moreKids b6x129 (moreKids b6x130 (moreKids b6x131 (moreKids b6x132 (noKids 6)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x49 : loses 7 s7x49 :=
  certify 6 s7x49 [s6x133, s6x134, s6x135]
    (moreKids b6x133 (moreKids b6x134 (moreKids b6x135 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x50 : loses 7 s7x50 :=
  certify 6 s7x50 [s6x136, s6x137, s6x138, s6x139]
    (moreKids b6x136 (moreKids b6x137 (moreKids b6x138 (moreKids b6x139 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x51 : loses 7 s7x51 :=
  certify 6 s7x51 [s6x47, s6x120, s6x139, s6x140, s6x141, s6x142, s6x143, s6x144, s6x145, s6x146, s6x147, s6x148, s6x149, s6x150]
    (moreKids b6x47 (moreKids b6x120 (moreKids b6x139 (moreKids b6x140 (moreKids b6x141 (moreKids b6x142 (moreKids b6x143 (moreKids b6x144 (moreKids b6x145 (moreKids b6x146 (moreKids b6x147 (moreKids b6x148 (moreKids b6x149 (moreKids b6x150 (noKids 6)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x52 : loses 7 s7x52 :=
  certify 6 s7x52 [s6x133, s6x151, s6x152]
    (moreKids b6x133 (moreKids b6x151 (moreKids b6x152 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x53 : loses 7 s7x53 :=
  certify 6 s7x53 [s6x153, s6x154, s6x155]
    (moreKids b6x153 (moreKids b6x154 (moreKids b6x155 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x54 : loses 7 s7x54 :=
  certify 6 s7x54 [s6x113, s6x121, s6x140, s6x156, s6x157, s6x158, s6x159, s6x160]
    (moreKids b6x113 (moreKids b6x121 (moreKids b6x140 (moreKids b6x156 (moreKids b6x157 (moreKids b6x158 (moreKids b6x159 (moreKids b6x160 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x55 : loses 7 s7x55 :=
  certify 6 s7x55 [s6x114, s6x122, s6x134, s6x136, s6x141, s6x151, s6x153, s6x160, s6x161, s6x162, s6x163, s6x164, s6x165, s6x166, s6x167]
    (moreKids b6x114 (moreKids b6x122 (moreKids b6x134 (moreKids b6x136 (moreKids b6x141 (moreKids b6x151 (moreKids b6x153 (moreKids b6x160 (moreKids b6x161 (moreKids b6x162 (moreKids b6x163 (moreKids b6x164 (moreKids b6x165 (moreKids b6x166 (moreKids b6x167 (noKids 6))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x56 : loses 7 s7x56 :=
  certify 6 s7x56 [s6x53, s6x55, s6x123, s6x142]
    (moreKids b6x53 (moreKids b6x55 (moreKids b6x123 (moreKids b6x142 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x57 : loses 7 s7x57 :=
  certify 6 s7x57 [s6x124, s6x143, s6x168]
    (moreKids b6x124 (moreKids b6x143 (moreKids b6x168 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x58 : loses 7 s7x58 :=
  certify 6 s7x58 [s6x115, s6x125, s6x144, s6x156, s6x161, s6x169, s6x170, s6x171]
    (moreKids b6x115 (moreKids b6x125 (moreKids b6x144 (moreKids b6x156 (moreKids b6x161 (moreKids b6x169 (moreKids b6x170 (moreKids b6x171 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x59 : loses 7 s7x59 :=
  certify 6 s7x59 [s6x154, s6x162, s6x172]
    (moreKids b6x154 (moreKids b6x162 (moreKids b6x172 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x60 : loses 7 s7x60 :=
  certify 6 s7x60 [s6x116, s6x126, s6x145, s6x163, s6x173, s6x174, s6x175]
    (moreKids b6x116 (moreKids b6x126 (moreKids b6x145 (moreKids b6x163 (moreKids b6x173 (moreKids b6x174 (moreKids b6x175 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x61 : loses 7 s7x61 :=
  certify 6 s7x61 [s6x55, s6x117, s6x127, s6x135, s6x137, s6x146, s6x152, s6x155, s6x157, s6x169, s6x172, s6x175, s6x176, s6x177, s6x178, s6x179]
    (moreKids b6x55 (moreKids b6x117 (moreKids b6x127 (moreKids b6x135 (moreKids b6x137 (moreKids b6x146 (moreKids b6x152 (moreKids b6x155 (moreKids b6x157 (moreKids b6x169 (moreKids b6x172 (moreKids b6x175 (moreKids b6x176 (moreKids b6x177 (moreKids b6x178 (moreKids b6x179 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x62 : loses 7 s7x62 :=
  certify 6 s7x62 [s6x128, s6x147]
    (moreKids b6x128 (moreKids b6x147 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x63 : loses 7 s7x63 :=
  certify 6 s7x63 [s6x129, s6x148, s6x168]
    (moreKids b6x129 (moreKids b6x148 (moreKids b6x168 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x64 : loses 7 s7x64 :=
  certify 6 s7x64 [s6x119, s6x149, s6x158, s6x165, s6x170, s6x173, s6x176, s6x180, s6x181]
    (moreKids b6x119 (moreKids b6x149 (moreKids b6x158 (moreKids b6x165 (moreKids b6x170 (moreKids b6x173 (moreKids b6x176 (moreKids b6x180 (moreKids b6x181 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x65 : loses 7 s7x65 :=
  certify 6 s7x65 [s6x120, s6x130, s6x159, s6x166, s6x174, s6x177, s6x180, s6x182]
    (moreKids b6x120 (moreKids b6x130 (moreKids b6x159 (moreKids b6x166 (moreKids b6x174 (moreKids b6x177 (moreKids b6x180 (moreKids b6x182 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x66 : loses 7 s7x66 :=
  certify 6 s7x66 [s6x118, s6x131, s6x150, s6x160, s6x171, s6x175, s6x181, s6x182]
    (moreKids b6x118 (moreKids b6x131 (moreKids b6x150 (moreKids b6x160 (moreKids b6x171 (moreKids b6x175 (moreKids b6x181 (moreKids b6x182 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x67 : loses 7 s7x67 :=
  certify 6 s7x67 [s6x138, s6x139, s6x167, s6x178]
    (moreKids b6x138 (moreKids b6x139 (moreKids b6x167 (moreKids b6x178 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x68 : loses 7 s7x68 :=
  certify 6 s7x68 [s6x183, s6x184, s6x185]
    (moreKids b6x183 (moreKids b6x184 (moreKids b6x185 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x69 : loses 7 s7x69 :=
  certify 6 s7x69 [s6x98, s6x183, s6x186, s6x187]
    (moreKids b6x98 (moreKids b6x183 (moreKids b6x186 (moreKids b6x187 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x70 : loses 7 s7x70 :=
  certify 6 s7x70 [s6x99, s6x184, s6x188, s6x189]
    (moreKids b6x99 (moreKids b6x184 (moreKids b6x188 (moreKids b6x189 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x71 : loses 7 s7x71 :=
  certify 6 s7x71 [s6x186, s6x188]
    (moreKids b6x186 (moreKids b6x188 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x72 : loses 7 s7x72 :=
  certify 6 s7x72 [s6x100, s6x187, s6x189]
    (moreKids b6x100 (moreKids b6x187 (moreKids b6x189 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x73 : loses 7 s7x73 :=
  certify 6 s7x73 [s6x190, s6x191, s6x192, s6x193]
    (moreKids b6x190 (moreKids b6x191 (moreKids b6x192 (moreKids b6x193 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x74 : loses 7 s7x74 :=
  certify 6 s7x74 [s6x194, s6x195, s6x196, s6x197]
    (moreKids b6x194 (moreKids b6x195 (moreKids b6x196 (moreKids b6x197 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x75 : loses 7 s7x75 :=
  certify 6 s7x75 [s6x190, s6x194, s6x198, s6x199, s6x200]
    (moreKids b6x190 (moreKids b6x194 (moreKids b6x198 (moreKids b6x199 (moreKids b6x200 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x76 : loses 7 s7x76 :=
  certify 6 s7x76 [s6x191, s6x195, s6x200, s6x201]
    (moreKids b6x191 (moreKids b6x195 (moreKids b6x200 (moreKids b6x201 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x77 : loses 7 s7x77 :=
  certify 6 s7x77 [s6x198, s6x201, s6x202]
    (moreKids b6x198 (moreKids b6x201 (moreKids b6x202 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x78 : loses 7 s7x78 :=
  certify 6 s7x78 [s6x185, s6x192, s6x196, s6x200, s6x202]
    (moreKids b6x185 (moreKids b6x192 (moreKids b6x196 (moreKids b6x200 (moreKids b6x202 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x79 : loses 7 s7x79 :=
  certify 6 s7x79 [s6x193, s6x197, s6x199]
    (moreKids b6x193 (moreKids b6x197 (moreKids b6x199 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x80 : loses 7 s7x80 :=
  certify 6 s7x80 [s6x58, s6x116, s6x203, s6x204, s6x205, s6x206, s6x207, s6x208, s6x209]
    (moreKids b6x58 (moreKids b6x116 (moreKids b6x203 (moreKids b6x204 (moreKids b6x205 (moreKids b6x206 (moreKids b6x207 (moreKids b6x208 (moreKids b6x209 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x81 : loses 7 s7x81 :=
  certify 6 s7x81 [s6x66, s6x126, s6x208, s6x210, s6x211, s6x212, s6x213, s6x214, s6x215]
    (moreKids b6x66 (moreKids b6x126 (moreKids b6x208 (moreKids b6x210 (moreKids b6x211 (moreKids b6x212 (moreKids b6x213 (moreKids b6x214 (moreKids b6x215 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x82 : loses 7 s7x82 :=
  certify 6 s7x82 [s6x145, s6x209, s6x216, s6x217, s6x218, s6x219, s6x220, s6x221]
    (moreKids b6x145 (moreKids b6x209 (moreKids b6x216 (moreKids b6x217 (moreKids b6x218 (moreKids b6x219 (moreKids b6x220 (moreKids b6x221 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x83 : loses 7 s7x83 :=
  certify 6 s7x83 [s6x203, s6x210, s6x216, s6x222, s6x223, s6x224, s6x225, s6x226]
    (moreKids b6x203 (moreKids b6x210 (moreKids b6x216 (moreKids b6x222 (moreKids b6x223 (moreKids b6x224 (moreKids b6x225 (moreKids b6x226 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x84 : loses 7 s7x84 :=
  certify 6 s7x84 [s6x81, s6x211, s6x217, s6x227, s6x228]
    (moreKids b6x81 (moreKids b6x211 (moreKids b6x217 (moreKids b6x227 (moreKids b6x228 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x85 : loses 7 s7x85 :=
  certify 6 s7x85 [s6x163, s6x204, s6x212, s6x218, s6x223, s6x229, s6x230, s6x231]
    (moreKids b6x163 (moreKids b6x204 (moreKids b6x212 (moreKids b6x218 (moreKids b6x223 (moreKids b6x229 (moreKids b6x230 (moreKids b6x231 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x86 : loses 7 s7x86 :=
  certify 6 s7x86 [s6x205, s6x222, s6x227, s6x229, s6x232, s6x233]
    (moreKids b6x205 (moreKids b6x222 (moreKids b6x227 (moreKids b6x229 (moreKids b6x232 (moreKids b6x233 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x87 : loses 7 s7x87 :=
  certify 6 s7x87 [s6x85, s6x175, s6x206, s6x213, s6x219, s6x223, s6x228, s6x232, s6x234, s6x235]
    (moreKids b6x85 (moreKids b6x175 (moreKids b6x206 (moreKids b6x213 (moreKids b6x219 (moreKids b6x223 (moreKids b6x228 (moreKids b6x232 (moreKids b6x234 (moreKids b6x235 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x88 : loses 7 s7x88 :=
  certify 6 s7x88 [s6x86, s6x173, s6x208, s6x220, s6x224, s6x230, s6x233, s6x234, s6x236]
    (moreKids b6x86 (moreKids b6x173 (moreKids b6x208 (moreKids b6x220 (moreKids b6x224 (moreKids b6x230 (moreKids b6x233 (moreKids b6x234 (moreKids b6x236 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x89 : loses 7 s7x89 :=
  certify 6 s7x89 [s6x174, s6x209, s6x214, s6x225, s6x231, s6x235, s6x237]
    (moreKids b6x174 (moreKids b6x209 (moreKids b6x214 (moreKids b6x225 (moreKids b6x231 (moreKids b6x235 (moreKids b6x237 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x90 : loses 7 s7x90 :=
  certify 6 s7x90 [s6x175, s6x207, s6x215, s6x221, s6x226, s6x236, s6x237]
    (moreKids b6x175 (moreKids b6x207 (moreKids b6x215 (moreKids b6x221 (moreKids b6x226 (moreKids b6x236 (moreKids b6x237 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x91 : loses 7 s7x91 :=
  certify 6 s7x91 [s6x117, s6x207, s6x238, s6x239, s6x240, s6x241, s6x242, s6x243]
    (moreKids b6x117 (moreKids b6x207 (moreKids b6x238 (moreKids b6x239 (moreKids b6x240 (moreKids b6x241 (moreKids b6x242 (moreKids b6x243 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x92 : loses 7 s7x92 :=
  certify 6 s7x92 [s6x43, s6x127, s6x193, s6x215, s6x242, s6x244, s6x245, s6x246, s6x247, s6x248, s6x249, s6x250, s6x251, s6x252]
    (moreKids b6x43 (moreKids b6x127 (moreKids b6x193 (moreKids b6x215 (moreKids b6x242 (moreKids b6x244 (moreKids b6x245 (moreKids b6x246 (moreKids b6x247 (moreKids b6x248 (moreKids b6x249 (moreKids b6x250 (moreKids b6x251 (moreKids b6x252 (noKids 6)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x93 : loses 7 s7x93 :=
  certify 6 s7x93 [s6x135, s6x253, s6x254]
    (moreKids b6x135 (moreKids b6x253 (moreKids b6x254 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x94 : loses 7 s7x94 :=
  certify 6 s7x94 [s6x137, s6x255, s6x256, s6x257]
    (moreKids b6x137 (moreKids b6x255 (moreKids b6x256 (moreKids b6x257 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x95 : loses 7 s7x95 :=
  certify 6 s7x95 [s6x48, s6x146, s6x197, s6x221, s6x243, s6x257, s6x258, s6x259, s6x260, s6x261, s6x262, s6x263, s6x264, s6x265]
    (moreKids b6x48 (moreKids b6x146 (moreKids b6x197 (moreKids b6x221 (moreKids b6x243 (moreKids b6x257 (moreKids b6x258 (moreKids b6x259 (moreKids b6x260 (moreKids b6x261 (moreKids b6x262 (moreKids b6x263 (moreKids b6x264 (moreKids b6x265 (noKids 6)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x96 : loses 7 s7x96 :=
  certify 6 s7x96 [s6x152, s6x253, s6x266]
    (moreKids b6x152 (moreKids b6x253 (moreKids b6x266 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x97 : loses 7 s7x97 :=
  certify 6 s7x97 [s6x155, s6x267, s6x268]
    (moreKids b6x155 (moreKids b6x267 (moreKids b6x268 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x98 : loses 7 s7x98 :=
  certify 6 s7x98 [s6x226, s6x238, s6x244, s6x254, s6x255, s6x258, s6x266, s6x267, s6x269, s6x270, s6x271, s6x272, s6x273, s6x274, s6x275]
    (moreKids b6x226 (moreKids b6x238 (moreKids b6x244 (moreKids b6x254 (moreKids b6x255 (moreKids b6x258 (moreKids b6x266 (moreKids b6x267 (moreKids b6x269 (moreKids b6x270 (moreKids b6x271 (moreKids b6x272 (moreKids b6x273 (moreKids b6x274 (moreKids b6x275 (noKids 6))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x99 : loses 7 s7x99 :=
  certify 6 s7x99 [s6x50, s6x55, s6x245, s6x259]
    (moreKids b6x50 (moreKids b6x55 (moreKids b6x245 (moreKids b6x259 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x100 : loses 7 s7x100 :=
  certify 6 s7x100 [s6x199, s6x246, s6x260]
    (moreKids b6x199 (moreKids b6x246 (moreKids b6x260 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x101 : loses 7 s7x101 :=
  certify 6 s7x101 [s6x157, s6x239, s6x247, s6x261, s6x271, s6x276, s6x277, s6x278]
    (moreKids b6x157 (moreKids b6x239 (moreKids b6x247 (moreKids b6x261 (moreKids b6x271 (moreKids b6x276 (moreKids b6x277 (moreKids b6x278 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x102 : loses 7 s7x102 :=
  certify 6 s7x102 [s6x169, s6x240, s6x248, s6x262, s6x269, s6x276, s6x279, s6x280]
    (moreKids b6x169 (moreKids b6x240 (moreKids b6x248 (moreKids b6x262 (moreKids b6x269 (moreKids b6x276 (moreKids b6x279 (moreKids b6x280 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x103 : loses 7 s7x103 :=
  certify 6 s7x103 [s6x172, s6x268, s6x270]
    (moreKids b6x172 (moreKids b6x268 (moreKids b6x270 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x104 : loses 7 s7x104 :=
  certify 6 s7x104 [s6x175, s6x241, s6x249, s6x263, s6x271, s6x279, s6x281, s6x282]
    (moreKids b6x175 (moreKids b6x241 (moreKids b6x249 (moreKids b6x263 (moreKids b6x271 (moreKids b6x279 (moreKids b6x281 (moreKids b6x282 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x105 : loses 7 s7x105 :=
  certify 6 s7x105 [s6x250, s6x264]
    (moreKids b6x250 (moreKids b6x264 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x106 : loses 7 s7x106 :=
  certify 6 s7x106 [s6x176, s6x236, s6x242, s6x265, s6x273, s6x277, s6x280, s6x281, s6x283]
    (moreKids b6x176 (moreKids b6x236 (moreKids b6x242 (moreKids b6x265 (moreKids b6x273 (moreKids b6x277 (moreKids b6x280 (moreKids b6x281 (moreKids b6x283 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x107 : loses 7 s7x107 :=
  certify 6 s7x107 [s6x177, s6x237, s6x243, s6x251, s6x274, s6x278, s6x282, s6x283]
    (moreKids b6x177 (moreKids b6x237 (moreKids b6x243 (moreKids b6x251 (moreKids b6x274 (moreKids b6x278 (moreKids b6x282 (moreKids b6x283 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x108 : loses 7 s7x108 :=
  certify 6 s7x108 [s6x178, s6x256, s6x257, s6x275]
    (moreKids b6x178 (moreKids b6x256 (moreKids b6x257 (moreKids b6x275 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x109 : loses 7 s7x109 :=
  certify 6 s7x109 [s6x101, s6x183, s6x187, s6x284]
    (moreKids b6x101 (moreKids b6x183 (moreKids b6x187 (moreKids b6x284 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x110 : loses 7 s7x110 :=
  certify 6 s7x110 [s6x102, s6x184, s6x189, s6x285]
    (moreKids b6x102 (moreKids b6x184 (moreKids b6x189 (moreKids b6x285 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x111 : loses 7 s7x111 :=
  certify 6 s7x111 [s6x284, s6x285]
    (moreKids b6x284 (moreKids b6x285 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x112 : loses 7 s7x112 :=
  certify 6 s7x112 [s6x129, s6x286, s6x287, s6x288]
    (moreKids b6x129 (moreKids b6x286 (moreKids b6x287 (moreKids b6x288 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x113 : loses 7 s7x113 :=
  certify 6 s7x113 [s6x148, s6x289, s6x290, s6x291]
    (moreKids b6x148 (moreKids b6x289 (moreKids b6x290 (moreKids b6x291 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x114 : loses 7 s7x114 :=
  certify 6 s7x114 [s6x286, s6x289, s6x292, s6x293]
    (moreKids b6x286 (moreKids b6x289 (moreKids b6x292 (moreKids b6x293 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x115 : loses 7 s7x115 :=
  certify 6 s7x115 [s6x168, s6x287, s6x290, s6x293, s6x294]
    (moreKids b6x168 (moreKids b6x287 (moreKids b6x290 (moreKids b6x293 (moreKids b6x294 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x116 : loses 7 s7x116 :=
  certify 6 s7x116 [s6x292, s6x294, s6x295]
    (moreKids b6x292 (moreKids b6x294 (moreKids b6x295 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x117 : loses 7 s7x117 :=
  certify 6 s7x117 [s6x185, s6x288, s6x291, s6x293, s6x295]
    (moreKids b6x185 (moreKids b6x288 (moreKids b6x291 (moreKids b6x293 (moreKids b6x295 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x118 : loses 7 s7x118 :=
  certify 6 s7x118 [s6x203, s6x238, s6x296, s6x297, s6x298, s6x299, s6x300, s6x301, s6x302]
    (moreKids b6x203 (moreKids b6x238 (moreKids b6x296 (moreKids b6x297 (moreKids b6x298 (moreKids b6x299 (moreKids b6x300 (moreKids b6x301 (moreKids b6x302 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x119 : loses 7 s7x119 :=
  certify 6 s7x119 [s6x57, s6x113, s6x239, s6x298, s6x303, s6x304, s6x305, s6x306, s6x307]
    (moreKids b6x57 (moreKids b6x113 (moreKids b6x239 (moreKids b6x298 (moreKids b6x303 (moreKids b6x304 (moreKids b6x305 (moreKids b6x306 (moreKids b6x307 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x120 : loses 7 s7x120 :=
  certify 6 s7x120 [s6x114, s6x204, s6x299, s6x307, s6x308, s6x309, s6x310, s6x311, s6x312]
    (moreKids b6x114 (moreKids b6x204 (moreKids b6x299 (moreKids b6x307 (moreKids b6x308 (moreKids b6x309 (moreKids b6x310 (moreKids b6x311 (moreKids b6x312 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x121 : loses 7 s7x121 :=
  certify 6 s7x121 [s6x58, s6x115, s6x240, s6x296, s6x308, s6x313, s6x314]
    (moreKids b6x58 (moreKids b6x115 (moreKids b6x240 (moreKids b6x296 (moreKids b6x308 (moreKids b6x313 (moreKids b6x314 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x122 : loses 7 s7x122 :=
  certify 6 s7x122 [s6x205, s6x297, s6x303, s6x309, s6x315, s6x316, s6x317]
    (moreKids b6x205 (moreKids b6x297 (moreKids b6x303 (moreKids b6x309 (moreKids b6x315 (moreKids b6x316 (moreKids b6x317 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x123 : loses 7 s7x123 :=
  certify 6 s7x123 [s6x59, s6x116, s6x241, s6x298, s6x310, s6x315, s6x318, s6x319, s6x320]
    (moreKids b6x59 (moreKids b6x116 (moreKids b6x241 (moreKids b6x298 (moreKids b6x310 (moreKids b6x315 (moreKids b6x318 (moreKids b6x319 (moreKids b6x320 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x124 : loses 7 s7x124 :=
  certify 6 s7x124 [s6x60, s6x117, s6x206, s6x299, s6x304, s6x313, s6x316, s6x320, s6x321, s6x322]
    (moreKids b6x60 (moreKids b6x117 (moreKids b6x206 (moreKids b6x299 (moreKids b6x304 (moreKids b6x313 (moreKids b6x316 (moreKids b6x320 (moreKids b6x321 (moreKids b6x322 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x125 : loses 7 s7x125 :=
  certify 6 s7x125 [s6x61, s6x118, s6x207, s6x300, s6x307, s6x317, s6x320, s6x323, s6x324]
    (moreKids b6x61 (moreKids b6x118 (moreKids b6x207 (moreKids b6x300 (moreKids b6x307 (moreKids b6x317 (moreKids b6x320 (moreKids b6x323 (moreKids b6x324 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x126 : loses 7 s7x126 :=
  certify 6 s7x126 [s6x62, s6x119, s6x208, s6x242, s6x301, s6x305, s6x311, s6x314, s6x318, s6x321, s6x323]
    (moreKids b6x62 (moreKids b6x119 (moreKids b6x208 (moreKids b6x242 (moreKids b6x301 (moreKids b6x305 (moreKids b6x311 (moreKids b6x314 (moreKids b6x318 (moreKids b6x321 (moreKids b6x323 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x127 : loses 7 s7x127 :=
  certify 6 s7x127 [s6x120, s6x209, s6x243, s6x302, s6x306, s6x312, s6x319, s6x322, s6x324]
    (moreKids b6x120 (moreKids b6x209 (moreKids b6x243 (moreKids b6x302 (moreKids b6x306 (moreKids b6x312 (moreKids b6x319 (moreKids b6x322 (moreKids b6x324 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x128 : loses 7 s7x128 :=
  certify 6 s7x128 [s6x25, s6x105, s6x210, s6x244, s6x284, s6x286, s6x301, s6x325, s6x326, s6x327, s6x328, s6x329, s6x330, s6x331, s6x332, s6x333, s6x334]
    (moreKids b6x25 (moreKids b6x105 (moreKids b6x210 (moreKids b6x244 (moreKids b6x284 (moreKids b6x286 (moreKids b6x301 (moreKids b6x325 (moreKids b6x326 (moreKids b6x327 (moreKids b6x328 (moreKids b6x329 (moreKids b6x330 (moreKids b6x331 (moreKids b6x332 (moreKids b6x333 (moreKids b6x334 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x129 : loses 7 s7x129 :=
  certify 6 s7x129 [s6x40, s6x42, s6x63, s6x245, s6x335, s6x336]
    (moreKids b6x40 (moreKids b6x42 (moreKids b6x63 (moreKids b6x245 (moreKids b6x335 (moreKids b6x336 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x130 : loses 7 s7x130 :=
  certify 6 s7x130 [s6x190, s6x246, s6x337, s6x338]
    (moreKids b6x190 (moreKids b6x246 (moreKids b6x337 (moreKids b6x338 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x131 : loses 7 s7x131 :=
  certify 6 s7x131 [s6x64, s6x121, s6x211, s6x247, s6x305, s6x328, s6x339, s6x340, s6x341, s6x342]
    (moreKids b6x64 (moreKids b6x121 (moreKids b6x211 (moreKids b6x247 (moreKids b6x305 (moreKids b6x328 (moreKids b6x339 (moreKids b6x340 (moreKids b6x341 (moreKids b6x342 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x132 : loses 7 s7x132 :=
  certify 6 s7x132 [s6x26, s6x106, s6x122, s6x186, s6x191, s6x212, s6x311, s6x329, s6x338, s6x342, s6x343, s6x344, s6x345, s6x346, s6x347, s6x348, s6x349]
    (moreKids b6x26 (moreKids b6x106 (moreKids b6x122 (moreKids b6x186 (moreKids b6x191 (moreKids b6x212 (moreKids b6x311 (moreKids b6x329 (moreKids b6x338 (moreKids b6x342 (moreKids b6x343 (moreKids b6x344 (moreKids b6x345 (moreKids b6x346 (moreKids b6x347 (moreKids b6x348 (moreKids b6x349 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x133 : loses 7 s7x133 :=
  certify 6 s7x133 [s6x41, s6x43, s6x65, s6x123, s6x335, s6x336]
    (moreKids b6x41 (moreKids b6x43 (moreKids b6x65 (moreKids b6x123 (moreKids b6x335 (moreKids b6x336 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x134 : loses 7 s7x134 :=
  certify 6 s7x134 [s6x124, s6x287, s6x331, s6x350]
    (moreKids b6x124 (moreKids b6x287 (moreKids b6x331 (moreKids b6x350 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x135 : loses 7 s7x135 :=
  certify 6 s7x135 [s6x66, s6x125, s6x248, s6x314, s6x326, s6x339, s6x344, s6x351, s6x352, s6x353]
    (moreKids b6x66 (moreKids b6x125 (moreKids b6x248 (moreKids b6x314 (moreKids b6x326 (moreKids b6x339 (moreKids b6x344 (moreKids b6x351 (moreKids b6x352 (moreKids b6x353 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x136 : loses 7 s7x136 :=
  certify 6 s7x136 [s6x107, s6x327, s6x345, s6x354]
    (moreKids b6x107 (moreKids b6x327 (moreKids b6x345 (moreKids b6x354 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x137 : loses 7 s7x137 :=
  certify 6 s7x137 [s6x67, s6x126, s6x249, s6x318, s6x328, s6x346, s6x351, s6x355, s6x356, s6x357]
    (moreKids b6x67 (moreKids b6x126 (moreKids b6x249 (moreKids b6x318 (moreKids b6x328 (moreKids b6x346 (moreKids b6x351 (moreKids b6x355 (moreKids b6x356 (moreKids b6x357 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x138 : loses 7 s7x138 :=
  certify 6 s7x138 [s6x27, s6x44, s6x68, s6x103, s6x108, s6x127, s6x187, s6x213, s6x321, s6x329, s6x336, s6x340, s6x352, s6x354, s6x357, s6x358, s6x359, s6x360, s6x361, s6x362]
    (moreKids b6x27 (moreKids b6x44 (moreKids b6x68 (moreKids b6x103 (moreKids b6x108 (moreKids b6x127 (moreKids b6x187 (moreKids b6x213 (moreKids b6x321 (moreKids b6x329 (moreKids b6x336 (moreKids b6x340 (moreKids b6x352 (moreKids b6x354 (moreKids b6x357 (moreKids b6x358 (moreKids b6x359 (moreKids b6x360 (moreKids b6x361 (moreKids b6x362 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x139 : loses 7 s7x139 :=
  certify 6 s7x139 [s6x69, s6x192, s6x193, s6x337, s6x338]
    (moreKids b6x69 (moreKids b6x192 (moreKids b6x193 (moreKids b6x337 (moreKids b6x338 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x140 : loses 7 s7x140 :=
  certify 6 s7x140 [s6x70, s6x129, s6x288, s6x331, s6x350]
    (moreKids b6x70 (moreKids b6x129 (moreKids b6x288 (moreKids b6x331 (moreKids b6x350 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x141 : loses 7 s7x141 :=
  certify 6 s7x141 [s6x71, s6x130, s6x214, s6x251, s6x332, s6x341, s6x348, s6x355, s6x360, s6x363]
    (moreKids b6x71 (moreKids b6x130 (moreKids b6x214 (moreKids b6x251 (moreKids b6x332 (moreKids b6x341 (moreKids b6x348 (moreKids b6x355 (moreKids b6x360 (moreKids b6x363 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x142 : loses 7 s7x142 :=
  certify 6 s7x142 [s6x72, s6x131, s6x215, s6x323, s6x333, s6x342, s6x353, s6x356, s6x357, s6x363]
    (moreKids b6x72 (moreKids b6x131 (moreKids b6x215 (moreKids b6x323 (moreKids b6x333 (moreKids b6x342 (moreKids b6x353 (moreKids b6x356 (moreKids b6x357 (moreKids b6x363 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x143 : loses 7 s7x143 :=
  certify 6 s7x143 [s6x73, s6x132, s6x252, s6x334, s6x349, s6x361]
    (moreKids b6x73 (moreKids b6x132 (moreKids b6x252 (moreKids b6x334 (moreKids b6x349 (moreKids b6x361 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x144 : loses 7 s7x144 :=
  certify 6 s7x144 [s6x74, s6x133, s6x253, s6x364, s6x365, s6x366]
    (moreKids b6x74 (moreKids b6x133 (moreKids b6x253 (moreKids b6x364 (moreKids b6x365 (moreKids b6x366 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x145 : loses 7 s7x145 :=
  certify 6 s7x145 [s6x25, s6x254, s6x364, s6x367]
    (moreKids b6x25 (moreKids b6x254 (moreKids b6x364 (moreKids b6x367 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x146 : loses 7 s7x146 :=
  certify 6 s7x146 [s6x26, s6x134, s6x365, s6x367]
    (moreKids b6x26 (moreKids b6x134 (moreKids b6x365 (moreKids b6x367 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x147 : loses 7 s7x147 :=
  certify 6 s7x147 [s6x27, s6x75, s6x135, s6x366, s6x367]
    (moreKids b6x27 (moreKids b6x75 (moreKids b6x135 (moreKids b6x366 (moreKids b6x367 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x148 : loses 7 s7x148 :=
  certify 6 s7x148 [s6x255, s6x368, s6x369, s6x370, s6x371]
    (moreKids b6x255 (moreKids b6x368 (moreKids b6x369 (moreKids b6x370 (moreKids b6x371 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x149 : loses 7 s7x149 :=
  certify 6 s7x149 [s6x136, s6x369, s6x372, s6x373, s6x374]
    (moreKids b6x136 (moreKids b6x369 (moreKids b6x372 (moreKids b6x373 (moreKids b6x374 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x150 : loses 7 s7x150 :=
  certify 6 s7x150 [s6x368, s6x372, s6x375]
    (moreKids b6x368 (moreKids b6x372 (moreKids b6x375 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x151 : loses 7 s7x151 :=
  certify 6 s7x151 [s6x76, s6x137, s6x369, s6x375, s6x376, s6x377]
    (moreKids b6x76 (moreKids b6x137 (moreKids b6x369 (moreKids b6x375 (moreKids b6x376 (moreKids b6x377 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x152 : loses 7 s7x152 :=
  certify 6 s7x152 [s6x77, s6x138, s6x256, s6x370, s6x373, s6x376]
    (moreKids b6x77 (moreKids b6x138 (moreKids b6x256 (moreKids b6x370 (moreKids b6x373 (moreKids b6x376 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x153 : loses 7 s7x153 :=
  certify 6 s7x153 [s6x139, s6x257, s6x371, s6x374, s6x377]
    (moreKids b6x139 (moreKids b6x257 (moreKids b6x371 (moreKids b6x374 (moreKids b6x377 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x154 : loses 7 s7x154 :=
  certify 6 s7x154 [s6x28, s6x216, s6x258, s6x285, s6x289, s6x302, s6x371, s6x378, s6x379, s6x380, s6x381, s6x382, s6x383, s6x384, s6x385]
    (moreKids b6x28 (moreKids b6x216 (moreKids b6x258 (moreKids b6x285 (moreKids b6x289 (moreKids b6x302 (moreKids b6x371 (moreKids b6x378 (moreKids b6x379 (moreKids b6x380 (moreKids b6x381 (moreKids b6x382 (moreKids b6x383 (moreKids b6x384 (moreKids b6x385 (noKids 6))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x155 : loses 7 s7x155 :=
  certify 6 s7x155 [s6x45, s6x47, s6x259, s6x386, s6x387]
    (moreKids b6x45 (moreKids b6x47 (moreKids b6x259 (moreKids b6x386 (moreKids b6x387 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x156 : loses 7 s7x156 :=
  certify 6 s7x156 [s6x194, s6x260, s6x388, s6x389]
    (moreKids b6x194 (moreKids b6x260 (moreKids b6x388 (moreKids b6x389 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x157 : loses 7 s7x157 :=
  certify 6 s7x157 [s6x140, s6x217, s6x261, s6x306, s6x380, s6x390, s6x391, s6x392, s6x393]
    (moreKids b6x140 (moreKids b6x217 (moreKids b6x261 (moreKids b6x306 (moreKids b6x380 (moreKids b6x390 (moreKids b6x391 (moreKids b6x392 (moreKids b6x393 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x158 : loses 7 s7x158 :=
  certify 6 s7x158 [s6x29, s6x141, s6x188, s6x195, s6x218, s6x312, s6x374, s6x381, s6x389, s6x393, s6x394, s6x395, s6x396, s6x397, s6x398]
    (moreKids b6x29 (moreKids b6x141 (moreKids b6x188 (moreKids b6x195 (moreKids b6x218 (moreKids b6x312 (moreKids b6x374 (moreKids b6x381 (moreKids b6x389 (moreKids b6x393 (moreKids b6x394 (moreKids b6x395 (moreKids b6x396 (moreKids b6x397 (moreKids b6x398 (noKids 6))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x159 : loses 7 s7x159 :=
  certify 6 s7x159 [s6x46, s6x48, s6x142, s6x386, s6x387]
    (moreKids b6x46 (moreKids b6x48 (moreKids b6x142 (moreKids b6x386 (moreKids b6x387 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x160 : loses 7 s7x160 :=
  certify 6 s7x160 [s6x143, s6x290, s6x383, s6x399]
    (moreKids b6x143 (moreKids b6x290 (moreKids b6x383 (moreKids b6x399 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x161 : loses 7 s7x161 :=
  certify 6 s7x161 [s6x144, s6x262, s6x379, s6x390, s6x395, s6x400, s6x401, s6x402, s6x403]
    (moreKids b6x144 (moreKids b6x262 (moreKids b6x379 (moreKids b6x390 (moreKids b6x395 (moreKids b6x400 (moreKids b6x401 (moreKids b6x402 (moreKids b6x403 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x162 : loses 7 s7x162 :=
  certify 6 s7x162 [s6x145, s6x263, s6x319, s6x380, s6x396, s6x400, s6x404, s6x405, s6x406]
    (moreKids b6x145 (moreKids b6x263 (moreKids b6x319 (moreKids b6x380 (moreKids b6x396 (moreKids b6x400 (moreKids b6x404 (moreKids b6x405 (moreKids b6x406 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x163 : loses 7 s7x163 :=
  certify 6 s7x163 [s6x30, s6x49, s6x104, s6x146, s6x189, s6x219, s6x322, s6x377, s6x381, s6x387, s6x391, s6x401, s6x406, s6x407, s6x408, s6x409]
    (moreKids b6x30 (moreKids b6x49 (moreKids b6x104 (moreKids b6x146 (moreKids b6x189 (moreKids b6x219 (moreKids b6x322 (moreKids b6x377 (moreKids b6x381 (moreKids b6x387 (moreKids b6x391 (moreKids b6x401 (moreKids b6x406 (moreKids b6x407 (moreKids b6x408 (moreKids b6x409 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x164 : loses 7 s7x164 :=
  certify 6 s7x164 [s6x196, s6x197, s6x388, s6x389]
    (moreKids b6x196 (moreKids b6x197 (moreKids b6x388 (moreKids b6x389 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x165 : loses 7 s7x165 :=
  certify 6 s7x165 [s6x148, s6x291, s6x383, s6x399]
    (moreKids b6x148 (moreKids b6x291 (moreKids b6x383 (moreKids b6x399 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x166 : loses 7 s7x166 :=
  certify 6 s7x166 [s6x149, s6x220, s6x265, s6x384, s6x392, s6x398, s6x402, s6x404, s6x409, s6x410]
    (moreKids b6x149 (moreKids b6x220 (moreKids b6x265 (moreKids b6x384 (moreKids b6x392 (moreKids b6x398 (moreKids b6x402 (moreKids b6x404 (moreKids b6x409 (moreKids b6x410 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x167 : loses 7 s7x167 :=
  certify 6 s7x167 [s6x150, s6x221, s6x324, s6x385, s6x393, s6x403, s6x405, s6x406, s6x410]
    (moreKids b6x150 (moreKids b6x221 (moreKids b6x324 (moreKids b6x385 (moreKids b6x393 (moreKids b6x403 (moreKids b6x405 (moreKids b6x406 (moreKids b6x410 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x168 : loses 7 s7x168 :=
  certify 6 s7x168 [s6x28, s6x266, s6x364, s6x411]
    (moreKids b6x28 (moreKids b6x266 (moreKids b6x364 (moreKids b6x411 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x169 : loses 7 s7x169 :=
  certify 6 s7x169 [s6x29, s6x151, s6x365, s6x411]
    (moreKids b6x29 (moreKids b6x151 (moreKids b6x365 (moreKids b6x411 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x170 : loses 7 s7x170 :=
  certify 6 s7x170 [s6x30, s6x78, s6x152, s6x366, s6x411]
    (moreKids b6x30 (moreKids b6x78 (moreKids b6x152 (moreKids b6x366 (moreKids b6x411 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x171 : loses 7 s7x171 :=
  certify 6 s7x171 [s6x267, s6x412, s6x413]
    (moreKids b6x267 (moreKids b6x412 (moreKids b6x413 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x172 : loses 7 s7x172 :=
  certify 6 s7x172 [s6x153, s6x413, s6x414]
    (moreKids b6x153 (moreKids b6x413 (moreKids b6x414 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x173 : loses 7 s7x173 :=
  certify 6 s7x173 [s6x154, s6x268, s6x412, s6x414, s6x415]
    (moreKids b6x154 (moreKids b6x268 (moreKids b6x412 (moreKids b6x414 (moreKids b6x415 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x174 : loses 7 s7x174 :=
  certify 6 s7x174 [s6x155, s6x413, s6x415]
    (moreKids b6x155 (moreKids b6x413 (moreKids b6x415 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x175 : loses 7 s7x175 :=
  certify 6 s7x175 [s6x36, s6x272, s6x325, s6x378, s6x416, s6x417]
    (moreKids b6x36 (moreKids b6x272 (moreKids b6x325 (moreKids b6x378 (moreKids b6x416 (moreKids b6x417 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x176 : loses 7 s7x176 :=
  certify 6 s7x176 [s6x269, s6x296, s6x326, s6x379, s6x418, s6x419, s6x420, s6x421, s6x422]
    (moreKids b6x269 (moreKids b6x296 (moreKids b6x326 (moreKids b6x379 (moreKids b6x418 (moreKids b6x419 (moreKids b6x420 (moreKids b6x421 (moreKids b6x422 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x177 : loses 7 s7x177 :=
  certify 6 s7x177 [s6x31, s6x222, s6x292, s6x297, s6x368, s6x416, s6x422, s6x423, s6x424, s6x425, s6x426, s6x427, s6x428]
    (moreKids b6x31 (moreKids b6x222 (moreKids b6x292 (moreKids b6x297 (moreKids b6x368 (moreKids b6x416 (moreKids b6x422 (moreKids b6x423 (moreKids b6x424 (moreKids b6x425 (moreKids b6x426 (moreKids b6x427 (moreKids b6x428 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x178 : loses 7 s7x178 :=
  certify 6 s7x178 [s6x109, s6x327, s6x429]
    (moreKids b6x109 (moreKids b6x327 (moreKids b6x429 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x179 : loses 7 s7x179 :=
  certify 6 s7x179 [s6x270, s6x412, s6x430]
    (moreKids b6x270 (moreKids b6x412 (moreKids b6x430 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x180 : loses 7 s7x180 :=
  certify 6 s7x180 [s6x271, s6x298, s6x328, s6x380, s6x418, s6x423, s6x431, s6x432, s6x433]
    (moreKids b6x271 (moreKids b6x298 (moreKids b6x328 (moreKids b6x380 (moreKids b6x418 (moreKids b6x423 (moreKids b6x431 (moreKids b6x432 (moreKids b6x433 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x181 : loses 7 s7x181 :=
  certify 6 s7x181 [s6x32, s6x110, s6x223, s6x299, s6x329, s6x367, s6x369, s6x381, s6x411, s6x413, s6x419, s6x424, s6x429, s6x430, s6x433, s6x434, s6x435, s6x436, s6x437, s6x438]
    (moreKids b6x32 (moreKids b6x110 (moreKids b6x223 (moreKids b6x299 (moreKids b6x329 (moreKids b6x367 (moreKids b6x369 (moreKids b6x381 (moreKids b6x411 (moreKids b6x413 (moreKids b6x419 (moreKids b6x424 (moreKids b6x429 (moreKids b6x430 (moreKids b6x433 (moreKids b6x434 (moreKids b6x435 (moreKids b6x436 (moreKids b6x437 (moreKids b6x438 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x182 : loses 7 s7x182 :=
  certify 6 s7x182 [s6x272, s6x330, s6x382, s6x417, s6x425]
    (moreKids b6x272 (moreKids b6x330 (moreKids b6x382 (moreKids b6x417 (moreKids b6x425 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x183 : loses 7 s7x183 :=
  certify 6 s7x183 [s6x293, s6x331, s6x383, s6x426]
    (moreKids b6x293 (moreKids b6x331 (moreKids b6x383 (moreKids b6x426 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x184 : loses 7 s7x184 :=
  certify 6 s7x184 [s6x224, s6x273, s6x301, s6x384, s6x420, s6x427, s6x431, s6x435, s6x439, s6x440]
    (moreKids b6x224 (moreKids b6x273 (moreKids b6x301 (moreKids b6x384 (moreKids b6x420 (moreKids b6x427 (moreKids b6x431 (moreKids b6x435 (moreKids b6x439 (moreKids b6x440 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x185 : loses 7 s7x185 :=
  certify 6 s7x185 [s6x225, s6x274, s6x302, s6x332, s6x422, s6x432, s6x436, s6x439, s6x441]
    (moreKids b6x225 (moreKids b6x274 (moreKids b6x302 (moreKids b6x332 (moreKids b6x422 (moreKids b6x432 (moreKids b6x436 (moreKids b6x439 (moreKids b6x441 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x186 : loses 7 s7x186 :=
  certify 6 s7x186 [s6x226, s6x300, s6x333, s6x385, s6x421, s6x428, s6x433, s6x440, s6x441]
    (moreKids b6x226 (moreKids b6x300 (moreKids b6x333 (moreKids b6x385 (moreKids b6x421 (moreKids b6x428 (moreKids b6x433 (moreKids b6x440 (moreKids b6x441 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x187 : loses 7 s7x187 :=
  certify 6 s7x187 [s6x275, s6x370, s6x371, s6x437]
    (moreKids b6x275 (moreKids b6x370 (moreKids b6x371 (moreKids b6x437 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x188 : loses 7 s7x188 :=
  certify 6 s7x188 [s6x50, s6x53, s6x79, s6x335, s6x386, s6x442, s6x443]
    (moreKids b6x50 (moreKids b6x53 (moreKids b6x79 (moreKids b6x335 (moreKids b6x386 (moreKids b6x442 (moreKids b6x443 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x189 : loses 7 s7x189 :=
  certify 6 s7x189 [s6x51, s6x442, s6x444]
    (moreKids b6x51 (moreKids b6x442 (moreKids b6x444 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x190 : loses 7 s7x190 :=
  certify 6 s7x190 [s6x52, s6x55, s6x80, s6x336, s6x387, s6x444]
    (moreKids b6x52 (moreKids b6x55 (moreKids b6x80 (moreKids b6x336 (moreKids b6x387 (moreKids b6x444 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x191 : loses 7 s7x191 :=
  certify 6 s7x191 [s6x198, s6x445, s6x446]
    (moreKids b6x198 (moreKids b6x445 (moreKids b6x446 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x192 : loses 7 s7x192 :=
  certify 6 s7x192 [s6x199, s6x337, s6x388, s6x443, s6x445]
    (moreKids b6x199 (moreKids b6x337 (moreKids b6x388 (moreKids b6x443 (moreKids b6x445 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x193 : loses 7 s7x193 :=
  certify 6 s7x193 [s6x200, s6x338, s6x389, s6x446]
    (moreKids b6x200 (moreKids b6x338 (moreKids b6x389 (moreKids b6x446 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x194 : loses 7 s7x194 :=
  certify 6 s7x194 [s6x81, s6x156, s6x276, s6x339, s6x390, s6x418, s6x447, s6x448, s6x449]
    (moreKids b6x81 (moreKids b6x156 (moreKids b6x276 (moreKids b6x339 (moreKids b6x390 (moreKids b6x418 (moreKids b6x447 (moreKids b6x448 (moreKids b6x449 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x195 : loses 7 s7x195 :=
  certify 6 s7x195 [s6x227, s6x303, s6x423, s6x449, s6x450, s6x451, s6x452]
    (moreKids b6x227 (moreKids b6x303 (moreKids b6x423 (moreKids b6x449 (moreKids b6x450 (moreKids b6x451 (moreKids b6x452 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x196 : loses 7 s7x196 :=
  certify 6 s7x196 [s6x82, s6x157, s6x228, s6x304, s6x340, s6x391, s6x433, s6x447, s6x450, s6x453, s6x454]
    (moreKids b6x82 (moreKids b6x157 (moreKids b6x228 (moreKids b6x304 (moreKids b6x340 (moreKids b6x391 (moreKids b6x433 (moreKids b6x447 (moreKids b6x450 (moreKids b6x453 (moreKids b6x454 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x197 : loses 7 s7x197 :=
  certify 6 s7x197 [s6x83, s6x158, s6x277, s6x305, s6x392, s6x431, s6x451, s6x453, s6x455]
    (moreKids b6x83 (moreKids b6x158 (moreKids b6x277 (moreKids b6x305 (moreKids b6x392 (moreKids b6x431 (moreKids b6x451 (moreKids b6x453 (moreKids b6x455 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x198 : loses 7 s7x198 :=
  certify 6 s7x198 [s6x84, s6x159, s6x278, s6x306, s6x341, s6x432, s6x449, s6x454, s6x456]
    (moreKids b6x84 (moreKids b6x159 (moreKids b6x278 (moreKids b6x306 (moreKids b6x341 (moreKids b6x432 (moreKids b6x449 (moreKids b6x454 (moreKids b6x456 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x199 : loses 7 s7x199 :=
  certify 6 s7x199 [s6x160, s6x307, s6x342, s6x393, s6x433, s6x448, s6x452, s6x455, s6x456]
    (moreKids b6x160 (moreKids b6x307 (moreKids b6x342 (moreKids b6x393 (moreKids b6x433 (moreKids b6x448 (moreKids b6x452 (moreKids b6x455 (moreKids b6x456 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x200 : loses 7 s7x200 :=
  certify 6 s7x200 [s6x37, s6x164, s6x343, s6x394, s6x457, s6x458]
    (moreKids b6x37 (moreKids b6x164 (moreKids b6x343 (moreKids b6x394 (moreKids b6x457 (moreKids b6x458 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x201 : loses 7 s7x201 :=
  certify 6 s7x201 [s6x161, s6x308, s6x344, s6x395, s6x419, s6x448, s6x459, s6x460, s6x461]
    (moreKids b6x161 (moreKids b6x308 (moreKids b6x344 (moreKids b6x395 (moreKids b6x419 (moreKids b6x448 (moreKids b6x459 (moreKids b6x460 (moreKids b6x461 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x202 : loses 7 s7x202 :=
  certify 6 s7x202 [s6x33, s6x201, s6x229, s6x309, s6x372, s6x424, s6x446, s6x452, s6x457, s6x461, s6x462, s6x463, s6x464]
    (moreKids b6x33 (moreKids b6x201 (moreKids b6x229 (moreKids b6x309 (moreKids b6x372 (moreKids b6x424 (moreKids b6x446 (moreKids b6x452 (moreKids b6x457 (moreKids b6x461 (moreKids b6x462 (moreKids b6x463 (moreKids b6x464 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x203 : loses 7 s7x203 :=
  certify 6 s7x203 [s6x111, s6x345, s6x429]
    (moreKids b6x111 (moreKids b6x345 (moreKids b6x429 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x204 : loses 7 s7x204 :=
  certify 6 s7x204 [s6x162, s6x414, s6x430]
    (moreKids b6x162 (moreKids b6x414 (moreKids b6x430 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x205 : loses 7 s7x205 :=
  certify 6 s7x205 [s6x163, s6x310, s6x346, s6x396, s6x433, s6x459, s6x462, s6x465, s6x466]
    (moreKids b6x163 (moreKids b6x310 (moreKids b6x346 (moreKids b6x396 (moreKids b6x433 (moreKids b6x459 (moreKids b6x462 (moreKids b6x465 (moreKids b6x466 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x206 : loses 7 s7x206 :=
  certify 6 s7x206 [s6x164, s6x347, s6x397, s6x458, s6x463]
    (moreKids b6x164 (moreKids b6x347 (moreKids b6x397 (moreKids b6x458 (moreKids b6x463 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x207 : loses 7 s7x207 :=
  certify 6 s7x207 [s6x165, s6x230, s6x311, s6x398, s6x435, s6x455, s6x460, s6x464, s6x465, s6x467]
    (moreKids b6x165 (moreKids b6x230 (moreKids b6x311 (moreKids b6x398 (moreKids b6x435 (moreKids b6x455 (moreKids b6x460 (moreKids b6x464 (moreKids b6x465 (moreKids b6x467 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x208 : loses 7 s7x208 :=
  certify 6 s7x208 [s6x166, s6x231, s6x312, s6x348, s6x436, s6x456, s6x461, s6x466, s6x467]
    (moreKids b6x166 (moreKids b6x231 (moreKids b6x312 (moreKids b6x348 (moreKids b6x436 (moreKids b6x456 (moreKids b6x461 (moreKids b6x466 (moreKids b6x467 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x209 : loses 7 s7x209 :=
  certify 6 s7x209 [s6x167, s6x373, s6x374, s6x437]
    (moreKids b6x167 (moreKids b6x373 (moreKids b6x374 (moreKids b6x437 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x210 : loses 7 s7x210 :=
  certify 6 s7x210 [s6x54, s6x442, s6x444]
    (moreKids b6x54 (moreKids b6x442 (moreKids b6x444 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x211 : loses 7 s7x211 :=
  certify 6 s7x211 [s6x294, s6x426, s6x468]
    (moreKids b6x294 (moreKids b6x426 (moreKids b6x468 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x212 : loses 7 s7x212 :=
  certify 6 s7x212 [s6x168, s6x350, s6x399, s6x443, s6x468]
    (moreKids b6x168 (moreKids b6x350 (moreKids b6x399 (moreKids b6x443 (moreKids b6x468 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x213 : loses 7 s7x213 :=
  certify 6 s7x213 [s6x279, s6x351, s6x400, s6x418, s6x459, s6x469, s6x470]
    (moreKids b6x279 (moreKids b6x351 (moreKids b6x400 (moreKids b6x418 (moreKids b6x459 (moreKids b6x469 (moreKids b6x470 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x214 : loses 7 s7x214 :=
  certify 6 s7x214 [s6x85, s6x169, s6x313, s6x352, s6x401, s6x419, s6x447, s6x470, s6x471, s6x472]
    (moreKids b6x85 (moreKids b6x169 (moreKids b6x313 (moreKids b6x352 (moreKids b6x401 (moreKids b6x419 (moreKids b6x447 (moreKids b6x470 (moreKids b6x471 (moreKids b6x472 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x215 : loses 7 s7x215 :=
  certify 6 s7x215 [s6x86, s6x170, s6x280, s6x314, s6x402, s6x420, s6x460, s6x471, s6x473]
    (moreKids b6x86 (moreKids b6x170 (moreKids b6x280 (moreKids b6x314 (moreKids b6x402 (moreKids b6x420 (moreKids b6x460 (moreKids b6x471 (moreKids b6x473 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x216 : loses 7 s7x216 :=
  certify 6 s7x216 [s6x171, s6x353, s6x403, s6x421, s6x448, s6x470, s6x474]
    (moreKids b6x171 (moreKids b6x353 (moreKids b6x403 (moreKids b6x421 (moreKids b6x448 (moreKids b6x470 (moreKids b6x474 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x217 : loses 7 s7x217 :=
  certify 6 s7x217 [s6x422, s6x449, s6x461, s6x469, s6x472, s6x473, s6x474]
    (moreKids b6x422 (moreKids b6x449 (moreKids b6x461 (moreKids b6x469 (moreKids b6x472 (moreKids b6x473 (moreKids b6x474 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x218 : loses 7 s7x218 :=
  certify 6 s7x218 [s6x315, s6x423, s6x462, s6x469, s6x475, s6x476, s6x477]
    (moreKids b6x315 (moreKids b6x423 (moreKids b6x462 (moreKids b6x469 (moreKids b6x475 (moreKids b6x476 (moreKids b6x477 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x219 : loses 7 s7x219 :=
  certify 6 s7x219 [s6x34, s6x56, s6x232, s6x316, s6x375, s6x424, s6x444, s6x450, s6x472, s6x477, s6x478, s6x479, s6x480]
    (moreKids b6x34 (moreKids b6x56 (moreKids b6x232 (moreKids b6x316 (moreKids b6x375 (moreKids b6x424 (moreKids b6x444 (moreKids b6x450 (moreKids b6x472 (moreKids b6x477 (moreKids b6x478 (moreKids b6x479 (moreKids b6x480 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x220 : loses 7 s7x220 :=
  certify 6 s7x220 [s6x202, s6x445, s6x446]
    (moreKids b6x202 (moreKids b6x445 (moreKids b6x446 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x221 : loses 7 s7x221 :=
  certify 6 s7x221 [s6x295, s6x426, s6x468]
    (moreKids b6x295 (moreKids b6x426 (moreKids b6x468 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x222 : loses 7 s7x222 :=
  certify 6 s7x222 [s6x233, s6x427, s6x451, s6x464, s6x473, s6x475, s6x480, s6x481]
    (moreKids b6x233 (moreKids b6x427 (moreKids b6x451 (moreKids b6x464 (moreKids b6x473 (moreKids b6x475 (moreKids b6x480 (moreKids b6x481 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x223 : loses 7 s7x223 :=
  certify 6 s7x223 [s6x317, s6x428, s6x452, s6x474, s6x476, s6x477, s6x481]
    (moreKids b6x317 (moreKids b6x428 (moreKids b6x452 (moreKids b6x474 (moreKids b6x476 (moreKids b6x477 (moreKids b6x481 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x224 : loses 7 s7x224 :=
  certify 6 s7x224 [s6x112, s6x354, s6x429]
    (moreKids b6x112 (moreKids b6x354 (moreKids b6x429 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x225 : loses 7 s7x225 :=
  certify 6 s7x225 [s6x172, s6x415, s6x430]
    (moreKids b6x172 (moreKids b6x415 (moreKids b6x430 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x226 : loses 7 s7x226 :=
  certify 6 s7x226 [s6x87, s6x173, s6x281, s6x318, s6x404, s6x431, s6x465, s6x475, s6x482]
    (moreKids b6x87 (moreKids b6x173 (moreKids b6x281 (moreKids b6x318 (moreKids b6x404 (moreKids b6x431 (moreKids b6x465 (moreKids b6x475 (moreKids b6x482 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x227 : loses 7 s7x227 :=
  certify 6 s7x227 [s6x88, s6x174, s6x282, s6x319, s6x355, s6x432, s6x466, s6x469, s6x483]
    (moreKids b6x88 (moreKids b6x174 (moreKids b6x282 (moreKids b6x319 (moreKids b6x355 (moreKids b6x432 (moreKids b6x466 (moreKids b6x469 (moreKids b6x483 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x228 : loses 7 s7x228 :=
  certify 6 s7x228 [s6x89, s6x356, s6x405, s6x476]
    (moreKids b6x89 (moreKids b6x356 (moreKids b6x405 (moreKids b6x476 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x229 : loses 7 s7x229 :=
  certify 6 s7x229 [s6x90, s6x175, s6x320, s6x357, s6x406, s6x433, s6x470, s6x477, s6x482, s6x483]
    (moreKids b6x90 (moreKids b6x175 (moreKids b6x320 (moreKids b6x357 (moreKids b6x406 (moreKids b6x433 (moreKids b6x470 (moreKids b6x477 (moreKids b6x482 (moreKids b6x483 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x230 : loses 7 s7x230 :=
  certify 6 s7x230 [s6x179, s6x358, s6x407, s6x478, s6x484]
    (moreKids b6x179 (moreKids b6x358 (moreKids b6x407 (moreKids b6x478 (moreKids b6x484 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x231 : loses 7 s7x231 :=
  certify 6 s7x231 [s6x359, s6x408, s6x438, s6x479, s6x484]
    (moreKids b6x359 (moreKids b6x408 (moreKids b6x438 (moreKids b6x479 (moreKids b6x484 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x232 : loses 7 s7x232 :=
  certify 6 s7x232 [s6x91, s6x176, s6x234, s6x321, s6x409, s6x435, s6x453, s6x471, s6x480, s6x482, s6x485]
    (moreKids b6x91 (moreKids b6x176 (moreKids b6x234 (moreKids b6x321 (moreKids b6x409 (moreKids b6x435 (moreKids b6x453 (moreKids b6x471 (moreKids b6x480 (moreKids b6x482 (moreKids b6x485 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x233 : loses 7 s7x233 :=
  certify 6 s7x233 [s6x92, s6x177, s6x235, s6x322, s6x360, s6x436, s6x454, s6x472, s6x483, s6x485]
    (moreKids b6x92 (moreKids b6x177 (moreKids b6x235 (moreKids b6x322 (moreKids b6x360 (moreKids b6x436 (moreKids b6x454 (moreKids b6x472 (moreKids b6x483 (moreKids b6x485 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x234 : loses 7 s7x234 :=
  certify 6 s7x234 [s6x93, s6x178, s6x376, s6x377, s6x437, s6x486]
    (moreKids b6x93 (moreKids b6x178 (moreKids b6x376 (moreKids b6x377 (moreKids b6x437 (moreKids b6x486 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x235 : loses 7 s7x235 :=
  certify 6 s7x235 [s6x94, s6x179, s6x362, s6x438, s6x487, s6x488, s6x489, s6x490]
    (moreKids b6x94 (moreKids b6x179 (moreKids b6x362 (moreKids b6x438 (moreKids b6x487 (moreKids b6x488 (moreKids b6x489 (moreKids b6x490 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x236 : loses 7 s7x236 :=
  certify 6 s7x236 [s6x95, s6x180, s6x283, s6x439, s6x467, s6x473, s6x485]
    (moreKids b6x95 (moreKids b6x180 (moreKids b6x283 (moreKids b6x439 (moreKids b6x467 (moreKids b6x473 (moreKids b6x485 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x237 : loses 7 s7x237 :=
  certify 6 s7x237 [s6x96, s6x181, s6x236, s6x323, s6x410, s6x440, s6x455, s6x481, s6x482]
    (moreKids b6x96 (moreKids b6x181 (moreKids b6x236 (moreKids b6x323 (moreKids b6x410 (moreKids b6x440 (moreKids b6x455 (moreKids b6x481 (moreKids b6x482 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x238 : loses 7 s7x238 :=
  certify 6 s7x238 [s6x97, s6x182, s6x237, s6x324, s6x363, s6x441, s6x456, s6x474, s6x483]
    (moreKids b6x97 (moreKids b6x182 (moreKids b6x237 (moreKids b6x324 (moreKids b6x363 (moreKids b6x441 (moreKids b6x456 (moreKids b6x474 (moreKids b6x483 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2, s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9, s7x10]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (moreKids b7x10 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x11, s7x12, s7x13, s7x14, s7x15, s7x16, s7x17, s7x18, s7x19]
    (moreKids b7x11 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x2 : loses 8 s8x2 :=
  certify 7 s8x2 [s7x20, s7x21, s7x22, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28, s7x29, s7x30, s7x31, s7x32, s7x33, s7x34, s7x35, s7x36]
    (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (moreKids b7x29 (moreKids b7x30 (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (noKids 7))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x3 : loses 8 s8x3 :=
  certify 7 s8x3 [s7x37, s7x38, s7x39, s7x40, s7x41]
    (moreKids b7x37 (moreKids b7x38 (moreKids b7x39 (moreKids b7x40 (moreKids b7x41 (noKids 7))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x4 : loses 8 s8x4 :=
  certify 7 s8x4 [s7x42, s7x43, s7x44, s7x45, s7x46]
    (moreKids b7x42 (moreKids b7x43 (moreKids b7x44 (moreKids b7x45 (moreKids b7x46 (noKids 7))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x5 : loses 8 s8x5 :=
  certify 7 s8x5 [s7x16, s7x47, s7x48, s7x49, s7x50, s7x51, s7x52, s7x53, s7x54, s7x55, s7x56, s7x57, s7x58, s7x59, s7x60, s7x61, s7x62, s7x63, s7x64, s7x65, s7x66, s7x67]
    (moreKids b7x16 (moreKids b7x47 (moreKids b7x48 (moreKids b7x49 (moreKids b7x50 (moreKids b7x51 (moreKids b7x52 (moreKids b7x53 (moreKids b7x54 (moreKids b7x55 (moreKids b7x56 (moreKids b7x57 (moreKids b7x58 (moreKids b7x59 (moreKids b7x60 (moreKids b7x61 (moreKids b7x62 (moreKids b7x63 (moreKids b7x64 (moreKids b7x65 (moreKids b7x66 (moreKids b7x67 (noKids 7)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x6 : loses 8 s8x6 :=
  certify 7 s8x6 [s7x37, s7x68, s7x69, s7x70, s7x71, s7x72]
    (moreKids b7x37 (moreKids b7x68 (moreKids b7x69 (moreKids b7x70 (moreKids b7x71 (moreKids b7x72 (noKids 7)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x7 : loses 8 s8x7 :=
  certify 7 s8x7 [s7x73, s7x74, s7x75, s7x76, s7x77, s7x78, s7x79]
    (moreKids b7x73 (moreKids b7x74 (moreKids b7x75 (moreKids b7x76 (moreKids b7x77 (moreKids b7x78 (moreKids b7x79 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x8 : loses 8 s8x8 :=
  certify 7 s8x8 [s7x28, s7x60, s7x80, s7x81, s7x82, s7x83, s7x84, s7x85, s7x86, s7x87, s7x88, s7x89, s7x90]
    (moreKids b7x28 (moreKids b7x60 (moreKids b7x80 (moreKids b7x81 (moreKids b7x82 (moreKids b7x83 (moreKids b7x84 (moreKids b7x85 (moreKids b7x86 (moreKids b7x87 (moreKids b7x88 (moreKids b7x89 (moreKids b7x90 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x9 : loses 8 s8x9 :=
  certify 7 s8x9 [s7x17, s7x61, s7x79, s7x90, s7x91, s7x92, s7x93, s7x94, s7x95, s7x96, s7x97, s7x98, s7x99, s7x100, s7x101, s7x102, s7x103, s7x104, s7x105, s7x106, s7x107, s7x108]
    (moreKids b7x17 (moreKids b7x61 (moreKids b7x79 (moreKids b7x90 (moreKids b7x91 (moreKids b7x92 (moreKids b7x93 (moreKids b7x94 (moreKids b7x95 (moreKids b7x96 (moreKids b7x97 (moreKids b7x98 (moreKids b7x99 (moreKids b7x100 (moreKids b7x101 (moreKids b7x102 (moreKids b7x103 (moreKids b7x104 (moreKids b7x105 (moreKids b7x106 (moreKids b7x107 (moreKids b7x108 (noKids 7)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x10 : loses 8 s8x10 :=
  certify 7 s8x10 [s7x38, s7x68, s7x72, s7x109, s7x110, s7x111]
    (moreKids b7x38 (moreKids b7x68 (moreKids b7x72 (moreKids b7x109 (moreKids b7x110 (moreKids b7x111 (noKids 7)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x11 : loses 8 s8x11 :=
  certify 7 s8x11 [s7x63, s7x112, s7x113, s7x114, s7x115, s7x116, s7x117]
    (moreKids b7x63 (moreKids b7x112 (moreKids b7x113 (moreKids b7x114 (moreKids b7x115 (moreKids b7x116 (moreKids b7x117 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x12 : loses 8 s8x12 :=
  certify 7 s8x12 [s7x20, s7x47, s7x80, s7x91, s7x118, s7x119, s7x120, s7x121, s7x122, s7x123, s7x124, s7x125, s7x126, s7x127]
    (moreKids b7x20 (moreKids b7x47 (moreKids b7x80 (moreKids b7x91 (moreKids b7x118 (moreKids b7x119 (moreKids b7x120 (moreKids b7x121 (moreKids b7x122 (moreKids b7x123 (moreKids b7x124 (moreKids b7x125 (moreKids b7x126 (moreKids b7x127 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x13 : loses 8 s8x13 :=
  certify 7 s8x13 [s7x5, s7x12, s7x21, s7x39, s7x42, s7x48, s7x69, s7x73, s7x81, s7x92, s7x109, s7x112, s7x126, s7x128, s7x129, s7x130, s7x131, s7x132, s7x133, s7x134, s7x135, s7x136, s7x137, s7x138, s7x139, s7x140, s7x141, s7x142, s7x143]
    (moreKids b7x5 (moreKids b7x12 (moreKids b7x21 (moreKids b7x39 (moreKids b7x42 (moreKids b7x48 (moreKids b7x69 (moreKids b7x73 (moreKids b7x81 (moreKids b7x92 (moreKids b7x109 (moreKids b7x112 (moreKids b7x126 (moreKids b7x128 (moreKids b7x129 (moreKids b7x130 (moreKids b7x131 (moreKids b7x132 (moreKids b7x133 (moreKids b7x134 (moreKids b7x135 (moreKids b7x136 (moreKids b7x137 (moreKids b7x138 (moreKids b7x139 (moreKids b7x140 (moreKids b7x141 (moreKids b7x142 (moreKids b7x143 (noKids 7))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x14 : loses 8 s8x14 :=
  certify 7 s8x14 [s7x5, s7x22, s7x49, s7x93, s7x144, s7x145, s7x146, s7x147]
    (moreKids b7x5 (moreKids b7x22 (moreKids b7x49 (moreKids b7x93 (moreKids b7x144 (moreKids b7x145 (moreKids b7x146 (moreKids b7x147 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x15 : loses 8 s8x15 :=
  certify 7 s8x15 [s7x23, s7x50, s7x94, s7x148, s7x149, s7x150, s7x151, s7x152, s7x153]
    (moreKids b7x23 (moreKids b7x50 (moreKids b7x94 (moreKids b7x148 (moreKids b7x149 (moreKids b7x150 (moreKids b7x151 (moreKids b7x152 (moreKids b7x153 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x16 : loses 8 s8x16 :=
  certify 7 s8x16 [s7x6, s7x13, s7x40, s7x51, s7x70, s7x74, s7x82, s7x95, s7x110, s7x113, s7x127, s7x153, s7x154, s7x155, s7x156, s7x157, s7x158, s7x159, s7x160, s7x161, s7x162, s7x163, s7x164, s7x165, s7x166, s7x167]
    (moreKids b7x6 (moreKids b7x13 (moreKids b7x40 (moreKids b7x51 (moreKids b7x70 (moreKids b7x74 (moreKids b7x82 (moreKids b7x95 (moreKids b7x110 (moreKids b7x113 (moreKids b7x127 (moreKids b7x153 (moreKids b7x154 (moreKids b7x155 (moreKids b7x156 (moreKids b7x157 (moreKids b7x158 (moreKids b7x159 (moreKids b7x160 (moreKids b7x161 (moreKids b7x162 (moreKids b7x163 (moreKids b7x164 (moreKids b7x165 (moreKids b7x166 (moreKids b7x167 (noKids 7)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x17 : loses 8 s8x17 :=
  certify 7 s8x17 [s7x6, s7x24, s7x52, s7x96, s7x144, s7x168, s7x169, s7x170]
    (moreKids b7x6 (moreKids b7x24 (moreKids b7x52 (moreKids b7x96 (moreKids b7x144 (moreKids b7x168 (moreKids b7x169 (moreKids b7x170 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x18 : loses 8 s8x18 :=
  certify 7 s8x18 [s7x53, s7x97, s7x171, s7x172, s7x173, s7x174]
    (moreKids b7x53 (moreKids b7x97 (moreKids b7x171 (moreKids b7x172 (moreKids b7x173 (moreKids b7x174 (noKids 7)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x19 : loses 8 s8x19 :=
  certify 7 s8x19 [s7x7, s7x43, s7x83, s7x98, s7x111, s7x114, s7x118, s7x128, s7x145, s7x148, s7x154, s7x168, s7x171, s7x175, s7x176, s7x177, s7x178, s7x179, s7x180, s7x181, s7x182, s7x183, s7x184, s7x185, s7x186, s7x187]
    (moreKids b7x7 (moreKids b7x43 (moreKids b7x83 (moreKids b7x98 (moreKids b7x111 (moreKids b7x114 (moreKids b7x118 (moreKids b7x128 (moreKids b7x145 (moreKids b7x148 (moreKids b7x154 (moreKids b7x168 (moreKids b7x171 (moreKids b7x175 (moreKids b7x176 (moreKids b7x177 (moreKids b7x178 (moreKids b7x179 (moreKids b7x180 (moreKids b7x181 (moreKids b7x182 (moreKids b7x183 (moreKids b7x184 (moreKids b7x185 (moreKids b7x186 (moreKids b7x187 (noKids 7)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x20 : loses 8 s8x20 :=
  certify 7 s8x20 [s7x14, s7x16, s7x25, s7x99, s7x129, s7x155, s7x188, s7x189, s7x190]
    (moreKids b7x14 (moreKids b7x16 (moreKids b7x25 (moreKids b7x99 (moreKids b7x129 (moreKids b7x155 (moreKids b7x188 (moreKids b7x189 (moreKids b7x190 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x21 : loses 8 s8x21 :=
  certify 7 s8x21 [s7x75, s7x100, s7x130, s7x156, s7x191, s7x192, s7x193]
    (moreKids b7x75 (moreKids b7x100 (moreKids b7x130 (moreKids b7x156 (moreKids b7x191 (moreKids b7x192 (moreKids b7x193 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x22 : loses 8 s8x22 :=
  certify 7 s8x22 [s7x26, s7x54, s7x84, s7x101, s7x119, s7x131, s7x157, s7x180, s7x194, s7x195, s7x196, s7x197, s7x198, s7x199]
    (moreKids b7x26 (moreKids b7x54 (moreKids b7x84 (moreKids b7x101 (moreKids b7x119 (moreKids b7x131 (moreKids b7x157 (moreKids b7x180 (moreKids b7x194 (moreKids b7x195 (moreKids b7x196 (moreKids b7x197 (moreKids b7x198 (moreKids b7x199 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x23 : loses 8 s8x23 :=
  certify 7 s8x23 [s7x8, s7x44, s7x55, s7x71, s7x76, s7x85, s7x120, s7x132, s7x146, s7x149, s7x158, s7x169, s7x172, s7x181, s7x193, s7x199, s7x200, s7x201, s7x202, s7x203, s7x204, s7x205, s7x206, s7x207, s7x208, s7x209]
    (moreKids b7x8 (moreKids b7x44 (moreKids b7x55 (moreKids b7x71 (moreKids b7x76 (moreKids b7x85 (moreKids b7x120 (moreKids b7x132 (moreKids b7x146 (moreKids b7x149 (moreKids b7x158 (moreKids b7x169 (moreKids b7x172 (moreKids b7x181 (moreKids b7x193 (moreKids b7x199 (moreKids b7x200 (moreKids b7x201 (moreKids b7x202 (moreKids b7x203 (moreKids b7x204 (moreKids b7x205 (moreKids b7x206 (moreKids b7x207 (moreKids b7x208 (moreKids b7x209 (noKids 7)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x24 : loses 8 s8x24 :=
  certify 7 s8x24 [s7x15, s7x17, s7x27, s7x56, s7x133, s7x159, s7x188, s7x190, s7x210]
    (moreKids b7x15 (moreKids b7x17 (moreKids b7x27 (moreKids b7x56 (moreKids b7x133 (moreKids b7x159 (moreKids b7x188 (moreKids b7x190 (moreKids b7x210 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x25 : loses 8 s8x25 :=
  certify 7 s8x25 [s7x57, s7x115, s7x134, s7x160, s7x183, s7x211, s7x212]
    (moreKids b7x57 (moreKids b7x115 (moreKids b7x134 (moreKids b7x160 (moreKids b7x183 (moreKids b7x211 (moreKids b7x212 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x26 : loses 8 s8x26 :=
  certify 7 s8x26 [s7x28, s7x58, s7x102, s7x121, s7x135, s7x161, s7x176, s7x194, s7x201, s7x213, s7x214, s7x215, s7x216, s7x217]
    (moreKids b7x28 (moreKids b7x58 (moreKids b7x102 (moreKids b7x121 (moreKids b7x135 (moreKids b7x161 (moreKids b7x176 (moreKids b7x194 (moreKids b7x201 (moreKids b7x213 (moreKids b7x214 (moreKids b7x215 (moreKids b7x216 (moreKids b7x217 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x27 : loses 8 s8x27 :=
  certify 7 s8x27 [s7x9, s7x18, s7x77, s7x86, s7x116, s7x122, s7x150, s7x177, s7x189, s7x191, s7x195, s7x202, s7x210, s7x211, s7x217, s7x218, s7x219, s7x220, s7x221, s7x222, s7x223]
    (moreKids b7x9 (moreKids b7x18 (moreKids b7x77 (moreKids b7x86 (moreKids b7x116 (moreKids b7x122 (moreKids b7x150 (moreKids b7x177 (moreKids b7x189 (moreKids b7x191 (moreKids b7x195 (moreKids b7x202 (moreKids b7x210 (moreKids b7x211 (moreKids b7x217 (moreKids b7x218 (moreKids b7x219 (moreKids b7x220 (moreKids b7x221 (moreKids b7x222 (moreKids b7x223 (noKids 7))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x28 : loses 8 s8x28 :=
  certify 7 s8x28 [s7x45, s7x136, s7x178, s7x203, s7x224]
    (moreKids b7x45 (moreKids b7x136 (moreKids b7x178 (moreKids b7x203 (moreKids b7x224 (noKids 7))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x29 : loses 8 s8x29 :=
  certify 7 s8x29 [s7x59, s7x103, s7x173, s7x179, s7x204, s7x225]
    (moreKids b7x59 (moreKids b7x103 (moreKids b7x173 (moreKids b7x179 (moreKids b7x204 (moreKids b7x225 (noKids 7)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x30 : loses 8 s8x30 :=
  certify 7 s8x30 [s7x29, s7x60, s7x104, s7x123, s7x137, s7x162, s7x180, s7x205, s7x213, s7x218, s7x226, s7x227, s7x228, s7x229]
    (moreKids b7x29 (moreKids b7x60 (moreKids b7x104 (moreKids b7x123 (moreKids b7x137 (moreKids b7x162 (moreKids b7x180 (moreKids b7x205 (moreKids b7x213 (moreKids b7x218 (moreKids b7x226 (moreKids b7x227 (moreKids b7x228 (moreKids b7x229 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x31 : loses 8 s8x31 :=
  certify 7 s8x31 [s7x10, s7x19, s7x30, s7x41, s7x46, s7x61, s7x72, s7x87, s7x124, s7x138, s7x147, s7x151, s7x163, s7x170, s7x174, s7x181, s7x190, s7x196, s7x214, s7x219, s7x224, s7x225, s7x229, s7x230, s7x231, s7x232, s7x233, s7x234, s7x235]
    (moreKids b7x10 (moreKids b7x19 (moreKids b7x30 (moreKids b7x41 (moreKids b7x46 (moreKids b7x61 (moreKids b7x72 (moreKids b7x87 (moreKids b7x124 (moreKids b7x138 (moreKids b7x147 (moreKids b7x151 (moreKids b7x163 (moreKids b7x170 (moreKids b7x174 (moreKids b7x181 (moreKids b7x190 (moreKids b7x196 (moreKids b7x214 (moreKids b7x219 (moreKids b7x224 (moreKids b7x225 (moreKids b7x229 (moreKids b7x230 (moreKids b7x231 (moreKids b7x232 (moreKids b7x233 (moreKids b7x234 (moreKids b7x235 (noKids 7))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x32 : loses 8 s8x32 :=
  certify 7 s8x32 [s7x31, s7x78, s7x79, s7x139, s7x164, s7x192, s7x193, s7x220]
    (moreKids b7x31 (moreKids b7x78 (moreKids b7x79 (moreKids b7x139 (moreKids b7x164 (moreKids b7x192 (moreKids b7x193 (moreKids b7x220 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x33 : loses 8 s8x33 :=
  certify 7 s8x33 [s7x32, s7x63, s7x117, s7x140, s7x165, s7x183, s7x212, s7x221]
    (moreKids b7x32 (moreKids b7x63 (moreKids b7x117 (moreKids b7x140 (moreKids b7x165 (moreKids b7x183 (moreKids b7x212 (moreKids b7x221 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x34 : loses 8 s8x34 :=
  certify 7 s8x34 [s7x33, s7x64, s7x88, s7x106, s7x126, s7x166, s7x184, s7x197, s7x207, s7x215, s7x222, s7x226, s7x232, s7x236, s7x237]
    (moreKids b7x33 (moreKids b7x64 (moreKids b7x88 (moreKids b7x106 (moreKids b7x126 (moreKids b7x166 (moreKids b7x184 (moreKids b7x197 (moreKids b7x207 (moreKids b7x215 (moreKids b7x222 (moreKids b7x226 (moreKids b7x232 (moreKids b7x236 (moreKids b7x237 (noKids 7))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x35 : loses 8 s8x35 :=
  certify 7 s8x35 [s7x34, s7x65, s7x89, s7x107, s7x127, s7x141, s7x185, s7x198, s7x208, s7x217, s7x227, s7x233, s7x236, s7x238]
    (moreKids b7x34 (moreKids b7x65 (moreKids b7x89 (moreKids b7x107 (moreKids b7x127 (moreKids b7x141 (moreKids b7x185 (moreKids b7x198 (moreKids b7x208 (moreKids b7x217 (moreKids b7x227 (moreKids b7x233 (moreKids b7x236 (moreKids b7x238 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x36 : loses 8 s8x36 :=
  certify 7 s8x36 [s7x35, s7x66, s7x90, s7x125, s7x142, s7x167, s7x186, s7x199, s7x216, s7x223, s7x228, s7x229, s7x237, s7x238]
    (moreKids b7x35 (moreKids b7x66 (moreKids b7x90 (moreKids b7x125 (moreKids b7x142 (moreKids b7x167 (moreKids b7x186 (moreKids b7x199 (moreKids b7x216 (moreKids b7x223 (moreKids b7x228 (moreKids b7x229 (moreKids b7x237 (moreKids b7x238 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x37 : loses 8 s8x37 :=
  certify 7 s8x37 [s7x36, s7x67, s7x108, s7x152, s7x153, s7x187, s7x209, s7x234]
    (moreKids b7x36 (moreKids b7x67 (moreKids b7x108 (moreKids b7x152 (moreKids b7x153 (moreKids b7x187 (moreKids b7x209 (moreKids b7x234 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9x0 : loses 9 s9x0 :=
  certify 8 s9x0 [s8x0, s8x1, s8x2, s8x3, s8x4, s8x5, s8x6, s8x7, s8x8, s8x9, s8x10, s8x11, s8x12, s8x13, s8x14, s8x15, s8x16, s8x17, s8x18, s8x19, s8x20, s8x21, s8x22, s8x23, s8x24, s8x25, s8x26, s8x27, s8x28, s8x29, s8x30, s8x31, s8x32, s8x33, s8x34, s8x35, s8x36, s8x37]
    (moreKids b8x0 (moreKids b8x1 (moreKids b8x2 (moreKids b8x3 (moreKids b8x4 (moreKids b8x5 (moreKids b8x6 (moreKids b8x7 (moreKids b8x8 (moreKids b8x9 (moreKids b8x10 (moreKids b8x11 (moreKids b8x12 (moreKids b8x13 (moreKids b8x14 (moreKids b8x15 (moreKids b8x16 (moreKids b8x17 (moreKids b8x18 (moreKids b8x19 (moreKids b8x20 (moreKids b8x21 (moreKids b8x22 (moreKids b8x23 (moreKids b8x24 (moreKids b8x25 (moreKids b8x26 (moreKids b8x27 (moreKids b8x28 (moreKids b8x29 (moreKids b8x30 (moreKids b8x31 (moreKids b8x32 (moreKids b8x33 (moreKids b8x34 (moreKids b8x35 (moreKids b8x36 (moreKids b8x37 (noKids 8)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size236921

namespace Size236921
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 5) => (236921 : ℕ).testBit (5*u.val+v.val)) C) :=
  initialLoss [s9x0]
    (moreKids b9x0 (noKids 9))
    (by decide +kernel)


end Size236921

end PEqualNP.Outside.L_meta_100257

theorem PEqualNP.Outside.L_meta_100257 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (236921 : ℕ).testBit (5 * u.val + v.val)) 9)) :=
  PEqualNP.Outside.L_meta_100257.Size236921.lower
