import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100267

namespace Size799225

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

abbrev W := BitVec 286

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 143 := ((x >>> 143) &&& ~~~x).setWidth 143

def cuts (ws : List W) : BitVec 143 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 143) ++ (0 : BitVec 143)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x7ffffffffffff800c006003001800c006003001800c006003, 0x3fffffffff8000000000000007003801c00e007003801c00e007003801c, 0xffffffc000000000000000000000007803c01e00f007803c01e00f007803c01e0, 0x3ffffff000000000000000000000000000007803c01e00f007803c01e00f007803c01e00, 0x1fff0007ffc000000fff8000000000fff800000000000000000000000000000000000, 0x3ffe000fff8000001fff0000000000000000000400200100080040020010008004002001, 0x3ffe0000000000000000000088844422211108884442221110888444222, 0x1fff000111088844422211108884442221110888444, 0x3ffe000000222111088844422211108884442221110888, 0x7ffc000000000444222111088844422211108884442221110]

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

def differs (i : Fin 143) (w : W) : Prop :=
  w.getLsbD (143 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 143) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 143 + i.val < 286 := by omega
  have h₂ : i.val < 286 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (143 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (143 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 143, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 143) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 286 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 143)[j]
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
  z == 0 || z == BitVec.allOnes 286 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 286) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 286) :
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
    · exact ⟨BitVec.allOnes 286, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 286 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 286 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 286 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 286 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 286) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 286 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u : Fin 4) (v : Fin 6) : Bool := (799225 : ℕ).testBit (6*u.val + v.val)
def posL : List (Fin 4 × Fin 6) := [(0, 0), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1)]
def negL : List (Fin 4 × Fin 6) := [(0, 1), (0, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4), (3, 5)]
def samp (k : Fin 286) : Fin 4 × Fin 6 :=
  if k.val < 143 then negL.getD (k.val % 13) (0,0) else posL.getD ((k.val-143)/13) (0,0)
theorem input_rows : ∀ k : Fin 286,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 286, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 286) :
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

end Size799225

namespace Size799225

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

end Size799225

namespace Size799225

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 9 w)
    (hcov : inputs.sublists.all (fun w => (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 9 ∧
      PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 6) => (799225 : ℕ).testBit (6 * u.val + v.val)) C) := by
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
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end Size799225

namespace Size799225
def w63 : W := 0x7ffffffffffff800c006003001800c006003001800c006003
def w4032 : W := 0x3fffffffff8000000000000007003801c00e007003801c00e007003801c
def w258048 : W := 0xffffffc000000000000000000000007803c01e00f007803c01e00f007803c01e0
def w266305 : W := 0x1fff0007ffc000000fff8000000000fff800000000000000000000000000000000000
def w532610 : W := 0x3ffe000fff8000001fff0000000000000000000400200100080040020010008004002001
def w532671 : W := 0x3ffe000fff8000001fff0007ffffffffffff800c006003001800c006003001800c006003
def w1065220 : W := 0x3ffe0000000000000000000088844422211108884442221110888444222
def w1065279 : W := 0x3ffe0000007ffffffffffff888c446223111888c446223111888c446223
def w1306884 : W := 0xfffffffffe00000000000000000000f887c43e21f10f887c43e21f10f887c43e2
def w2130440 : W := 0x1fff000111088844422211108884442221110888444
def w2133960 : W := 0x3fffffffff8000001fff00011708b845c22e11708b845c22e11708b845c
def w2355720 : W := 0xffffffc0000000000000001fff0001790bc85e42f21790bc85e42f21790bc85e4
def w4260880 : W := 0x3ffe000000222111088844422211108884442221110888
def w4263888 : W := 0x3fffffffff8003ffe000000227113889c44e227113889c44e227113889c
def w4453392 : W := 0xffffffc0000000000003ffe00000027a13d09e84f427a13d09e84f427a13d09e8
def w6391320 : W := 0x3ffffff0003331998ccc6663331998ccc6663331998ccc
def w6393816 : W := 0x3fffffffff8003ffffff00033719b8cdc66e33719b8cdc66e33719b8cdc
def w6551064 : W := 0xffffffc0000000000003ffffff00037b1bd8dec6f637b1bd8dec6f637b1bd8dec
def w8521760 : W := 0x7ffc000000000444222111088844422211108884442221110
def w8523744 : W := 0x3ffffffffffffc000000000447223911c88e447223911c88e447223911c
def w8648736 : W := 0xffffffc0000000007ffc00000000047c23e11f08f847c23e11f08f847c23e11f0
def w10652200 : W := 0x7ffc001fff0005552aa9554aaa5552aa9554aaa5552aa9554
def w10653672 : W := 0x3ffffffffffffc001fff0005572ab955caae5572ab955caae5572ab955c
def w10746408 : W := 0xffffffc0000000007ffc001fff00057d2be95f4afa57d2be95f4afa57d2be95f4
def w12782640 : W := 0x7fffffe0000006663331998ccc6663331998ccc6663331998
def w12783600 : W := 0x3fffffffffffffffe000000667333999ccce667333999ccce667333999c
def w12844080 : W := 0xffffffc0000000007fffffe00000067e33f19f8cfc67e33f19f8cfc67e33f19f8
def w14913080 : W := 0x7fffffffff0007773bb9ddceee7773bb9ddceee7773bb9ddc
def w16515072 : W := 0x3ffffff000000000000000000000000000007803c01e00f007803c01e00f007803c01e00
def w16531716 : W := 0x3ffffff0000003ffe0000000000000000000788bc45e22f11788bc45e22f11788bc45e22
def w16548360 : W := 0x3ffffff00000000000000000000001fff0007913c89e44f227913c89e44f227913c89e44
def w16581648 : W := 0x3ffffff00000000000000000003ffe0000007a23d11e88f447a23d11e88f447a23d11e88
def w16614936 : W := 0x3ffffff00000000000000000003ffffff0007b33d99eccf667b33d99eccf667b33d99ecc
def w16648224 : W := 0x3ffffff00000000000000007ffc0000000007c43e21f10f887c43e21f10f887c43e21f10
def w16681512 : W := 0x3ffffff00000000000000007ffc001fff0007d53ea9f54faa7d53ea9f54faa7d53ea9f54
def w16714800 : W := 0x3ffffff00000000000000007fffffe0000007e63f31f98fcc7e63f31f98fcc7e63f31f98
def w16773120 : W := 0x3ffffffffffffc00000000000000000000007f83fc1fe0ff07f83fc1fe0ff07f83fc1fe0
def w16773380 : W := 0x3fffffffffffffffe00000000000000000007f8bfc5fe2ff17f8bfc5fe2ff17f8bfc5fe2
def w16773640 : W := 0x3ffffffffffffc0000000000000001fff0007f93fc9fe4ff27f93fc9fe4ff27f93fc9fe4
def w16774160 : W := 0x3ffffffffffffc0000000000003ffe0000007fa3fd1fe8ff47fa3fd1fe8ff47fa3fd1fe8
def w16775200 : W := 0x3ffffffffffffc0000000007ffc0000000007fc3fe1ff0ff87fc3fe1ff0ff87fc3fe1ff0
def s7x0 : List W := [w14913080, w63, w1065220, w4032, w258048, w266305, w532610, w16515072]
def s7x1 : List W := [w8521760, w63, w1065220, w6393816, w258048, w266305, w532610, w16515072]
def s7x2 : List W := [w8521760, w63, w1065220, w4032, w6551064, w266305, w532610, w16515072]
def s7x3 : List W := [w8521760, w63, w1065220, w4032, w258048, w266305, w532610, w16614936]
def s7x4 : List W := [w6391320, w63, w1065220, w8523744, w258048, w266305, w532610, w16515072]
def s7x5 : List W := [w6391320, w63, w1065220, w4032, w8648736, w266305, w532610, w16515072]
def s7x6 : List W := [w6391320, w63, w1065220, w4032, w258048, w266305, w532610, w16648224]
def s7x7 : List W := [w6391320, w8521760, w1065279, w4032, w258048, w266305, w532610, w16515072]
def s7x8 : List W := [w6391320, w8521760, w1065220, w4032, w258048, w266305, w532671, w16515072]
def s7x9 : List W := [w6391320, w8521760, w63, w4032, w1306884, w266305, w532610, w16515072]
def s7x10 : List W := [w6391320, w8521760, w63, w4032, w258048, w266305, w532610, w16531716]
def s7x11 : List W := [w6391320, w8521760, w63, w1065220, w4032, w266305, w532610, w16773120]
def s7x12 : List W := [w10652200, w63, w1065220, w4263888, w258048, w266305, w532610, w16515072]
def s7x13 : List W := [w10652200, w63, w1065220, w4032, w4453392, w266305, w532610, w16515072]
def s7x14 : List W := [w10652200, w63, w1065220, w4032, w258048, w266305, w532610, w16581648]
def s7x15 : List W := [w4260880, w63, w1065220, w10653672, w258048, w266305, w532610, w16515072]
def s7x16 : List W := [w4260880, w63, w1065220, w4032, w10746408, w266305, w532610, w16515072]
def s7x17 : List W := [w4260880, w63, w1065220, w4032, w258048, w266305, w532610, w16681512]
def s7x18 : List W := [w4260880, w10652200, w1065279, w4032, w258048, w266305, w532610, w16515072]
def s7x19 : List W := [w4260880, w10652200, w1065220, w4032, w258048, w266305, w532671, w16515072]
def s7x20 : List W := [w4260880, w10652200, w63, w4032, w1306884, w266305, w532610, w16515072]
def s7x21 : List W := [w4260880, w10652200, w63, w4032, w258048, w266305, w532610, w16531716]
def s7x22 : List W := [w4260880, w10652200, w63, w1065220, w4032, w266305, w532610, w16773120]
def s7x23 : List W := [w12782640, w63, w1065220, w2133960, w258048, w266305, w532610, w16515072]
def s7x24 : List W := [w8521760, w63, w1065220, w2133960, w4453392, w266305, w532610, w16515072]
def s7x25 : List W := [w8521760, w63, w1065220, w2133960, w258048, w266305, w532610, w16581648]
def s7x26 : List W := [w4260880, w63, w1065220, w2133960, w8648736, w266305, w532610, w16515072]
def s7x27 : List W := [w4260880, w63, w1065220, w2133960, w258048, w266305, w532610, w16648224]
def s7x28 : List W := [w4260880, w8521760, w1065279, w2133960, w258048, w266305, w532610, w16515072]
def s7x29 : List W := [w4260880, w8521760, w1065220, w2133960, w258048, w266305, w532671, w16515072]
def s7x30 : List W := [w4260880, w8521760, w63, w1065220, w2133960, w266305, w532610, w16773120]
def s7x31 : List W := [w12782640, w63, w1065220, w4032, w2355720, w266305, w532610, w16515072]
def s7x32 : List W := [w8521760, w63, w1065220, w4263888, w2355720, w266305, w532610, w16515072]
def s7x33 : List W := [w8521760, w63, w1065220, w4032, w2355720, w266305, w532610, w16581648]
def s7x34 : List W := [w4260880, w63, w1065220, w8523744, w2355720, w266305, w532610, w16515072]
def s7x35 : List W := [w4260880, w63, w1065220, w4032, w2355720, w266305, w532610, w16648224]
def s7x36 : List W := [w4260880, w8521760, w1065220, w4032, w2355720, w266305, w532671, w16515072]
def s7x37 : List W := [w4260880, w8521760, w63, w4032, w2355720, w266305, w532610, w16531716]
def s7x38 : List W := [w4260880, w8521760, w63, w1065220, w4032, w266305, w532610, w16773640]
def s7x39 : List W := [w12782640, w63, w1065220, w4032, w258048, w266305, w532610, w16548360]
def s7x40 : List W := [w8521760, w63, w1065220, w4263888, w258048, w266305, w532610, w16548360]
def s7x41 : List W := [w8521760, w63, w1065220, w4032, w4453392, w266305, w532610, w16548360]
def s7x42 : List W := [w4260880, w63, w1065220, w8523744, w258048, w266305, w532610, w16548360]
def s7x43 : List W := [w4260880, w63, w1065220, w4032, w8648736, w266305, w532610, w16548360]
def s7x44 : List W := [w4260880, w8521760, w1065220, w4032, w258048, w266305, w532671, w16548360]
def s7x45 : List W := [w4260880, w8521760, w63, w4032, w1306884, w266305, w532610, w16548360]
def s7x46 : List W := [w2130440, w63, w1065220, w12783600, w258048, w266305, w532610, w16515072]
def s7x47 : List W := [w2130440, w63, w1065220, w4032, w12844080, w266305, w532610, w16515072]
def s7x48 : List W := [w2130440, w63, w1065220, w4032, w258048, w266305, w532610, w16714800]
def s7x49 : List W := [w2130440, w12782640, w1065279, w4032, w258048, w266305, w532610, w16515072]
def s7x50 : List W := [w2130440, w12782640, w1065220, w4032, w258048, w266305, w532671, w16515072]
def s7x51 : List W := [w2130440, w12782640, w63, w4032, w1306884, w266305, w532610, w16515072]
def s7x52 : List W := [w2130440, w12782640, w63, w4032, w258048, w266305, w532610, w16531716]
def s7x53 : List W := [w2130440, w12782640, w63, w1065220, w4032, w266305, w532610, w16773120]
def s7x54 : List W := [w2130440, w63, w1065220, w4263888, w8648736, w266305, w532610, w16515072]
def s7x55 : List W := [w2130440, w63, w1065220, w4263888, w258048, w266305, w532610, w16648224]
def s7x56 : List W := [w2130440, w8521760, w1065279, w4263888, w258048, w266305, w532610, w16515072]
def s7x57 : List W := [w2130440, w8521760, w1065220, w4263888, w258048, w266305, w532671, w16515072]
def s7x58 : List W := [w2130440, w8521760, w63, w1065220, w4263888, w266305, w532610, w16773120]
def s7x59 : List W := [w2130440, w63, w1065220, w8523744, w4453392, w266305, w532610, w16515072]
def s7x60 : List W := [w2130440, w63, w1065220, w4032, w4453392, w266305, w532610, w16648224]
def s7x61 : List W := [w2130440, w8521760, w1065220, w4032, w4453392, w266305, w532671, w16515072]
def s7x62 : List W := [w2130440, w8521760, w63, w4032, w4453392, w266305, w532610, w16531716]
def s7x63 : List W := [w2130440, w8521760, w63, w1065220, w4032, w266305, w532610, w16774160]
def s7x64 : List W := [w2130440, w63, w1065220, w8523744, w258048, w266305, w532610, w16581648]
def s7x65 : List W := [w2130440, w63, w1065220, w4032, w8648736, w266305, w532610, w16581648]
def s7x66 : List W := [w2130440, w8521760, w1065220, w4032, w258048, w266305, w532671, w16581648]
def s7x67 : List W := [w2130440, w8521760, w63, w4032, w1306884, w266305, w532610, w16581648]
def s7x68 : List W := [w2130440, w4260880, w1065279, w8523744, w258048, w266305, w532610, w16515072]
def s7x69 : List W := [w2130440, w4260880, w1065220, w8523744, w258048, w266305, w532671, w16515072]
def s7x70 : List W := [w2130440, w4260880, w63, w1065220, w8523744, w266305, w532610, w16773120]
def s7x71 : List W := [w2130440, w4260880, w1065220, w4032, w8648736, w266305, w532671, w16515072]
def s7x72 : List W := [w2130440, w4260880, w63, w4032, w8648736, w266305, w532610, w16531716]
def s7x73 : List W := [w2130440, w4260880, w63, w1065220, w4032, w266305, w532610, w16775200]
def s7x74 : List W := [w2130440, w4260880, w1065220, w4032, w258048, w266305, w532671, w16648224]
def s7x75 : List W := [w2130440, w4260880, w63, w4032, w1306884, w266305, w532610, w16648224]
def s7x76 : List W := [w2130440, w4260880, w8521760, w1065279, w4032, w266305, w532610, w16773120]
def s7x77 : List W := [w2130440, w4260880, w8521760, w1065220, w4032, w266305, w532671, w16773120]
def s7x78 : List W := [w2130440, w4260880, w8521760, w63, w4032, w266305, w532610, w16773380]
def s8x0 : List W := [w6391320, w8521760, w63, w1065220, w4032, w258048, w266305, w532610, w16515072]
def s8x1 : List W := [w4260880, w10652200, w63, w1065220, w4032, w258048, w266305, w532610, w16515072]
def s8x2 : List W := [w4260880, w8521760, w63, w1065220, w2133960, w258048, w266305, w532610, w16515072]
def s8x3 : List W := [w4260880, w8521760, w63, w1065220, w4032, w2355720, w266305, w532610, w16515072]
def s8x4 : List W := [w4260880, w8521760, w63, w1065220, w4032, w258048, w266305, w532610, w16548360]
def s8x5 : List W := [w2130440, w12782640, w63, w1065220, w4032, w258048, w266305, w532610, w16515072]
def s8x6 : List W := [w2130440, w8521760, w63, w1065220, w4263888, w258048, w266305, w532610, w16515072]
def s8x7 : List W := [w2130440, w8521760, w63, w1065220, w4032, w4453392, w266305, w532610, w16515072]
def s8x8 : List W := [w2130440, w8521760, w63, w1065220, w4032, w258048, w266305, w532610, w16581648]
def s8x9 : List W := [w2130440, w4260880, w63, w1065220, w8523744, w258048, w266305, w532610, w16515072]
def s8x10 : List W := [w2130440, w4260880, w63, w1065220, w4032, w8648736, w266305, w532610, w16515072]
def s8x11 : List W := [w2130440, w4260880, w63, w1065220, w4032, w258048, w266305, w532610, w16648224]
def s8x12 : List W := [w2130440, w4260880, w8521760, w1065279, w4032, w258048, w266305, w532610, w16515072]
def s8x13 : List W := [w2130440, w4260880, w8521760, w1065220, w4032, w258048, w266305, w532671, w16515072]
def s8x14 : List W := [w2130440, w4260880, w8521760, w63, w4032, w1306884, w266305, w532610, w16515072]
def s8x15 : List W := [w2130440, w4260880, w8521760, w63, w4032, w258048, w266305, w532610, w16531716]
def s8x16 : List W := [w2130440, w4260880, w8521760, w63, w1065220, w4032, w266305, w532610, w16773120]
def s9x0 : List W := [w2130440, w4260880, w8521760, w63, w1065220, w4032, w258048, w266305, w532610, w16515072]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  leaf 7 s7x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  leaf 7 s7x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  leaf 7 s7x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  leaf 7 s7x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  leaf 7 s7x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  leaf 7 s7x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  leaf 7 s7x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  leaf 7 s7x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  leaf 7 s7x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  leaf 7 s7x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  leaf 7 s7x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  leaf 7 s7x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  leaf 7 s7x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  leaf 7 s7x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  leaf 7 s7x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  leaf 7 s7x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  leaf 7 s7x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  leaf 7 s7x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  leaf 7 s7x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  leaf 7 s7x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  leaf 7 s7x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  leaf 7 s7x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  leaf 7 s7x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  leaf 7 s7x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  leaf 7 s7x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  leaf 7 s7x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  leaf 7 s7x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  leaf 7 s7x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  leaf 7 s7x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  leaf 7 s7x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  leaf 7 s7x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  leaf 7 s7x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  leaf 7 s7x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  leaf 7 s7x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  leaf 7 s7x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  leaf 7 s7x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  leaf 7 s7x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  leaf 7 s7x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  leaf 7 s7x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x39 : loses 7 s7x39 :=
  leaf 7 s7x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x40 : loses 7 s7x40 :=
  leaf 7 s7x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x41 : loses 7 s7x41 :=
  leaf 7 s7x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x42 : loses 7 s7x42 :=
  leaf 7 s7x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x43 : loses 7 s7x43 :=
  leaf 7 s7x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x44 : loses 7 s7x44 :=
  leaf 7 s7x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x45 : loses 7 s7x45 :=
  leaf 7 s7x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x46 : loses 7 s7x46 :=
  leaf 7 s7x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x47 : loses 7 s7x47 :=
  leaf 7 s7x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x48 : loses 7 s7x48 :=
  leaf 7 s7x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x49 : loses 7 s7x49 :=
  leaf 7 s7x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x50 : loses 7 s7x50 :=
  leaf 7 s7x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x51 : loses 7 s7x51 :=
  leaf 7 s7x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x52 : loses 7 s7x52 :=
  leaf 7 s7x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x53 : loses 7 s7x53 :=
  leaf 7 s7x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x54 : loses 7 s7x54 :=
  leaf 7 s7x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x55 : loses 7 s7x55 :=
  leaf 7 s7x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x56 : loses 7 s7x56 :=
  leaf 7 s7x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x57 : loses 7 s7x57 :=
  leaf 7 s7x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x58 : loses 7 s7x58 :=
  leaf 7 s7x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x59 : loses 7 s7x59 :=
  leaf 7 s7x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x60 : loses 7 s7x60 :=
  leaf 7 s7x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x61 : loses 7 s7x61 :=
  leaf 7 s7x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x62 : loses 7 s7x62 :=
  leaf 7 s7x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x63 : loses 7 s7x63 :=
  leaf 7 s7x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x64 : loses 7 s7x64 :=
  leaf 7 s7x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x65 : loses 7 s7x65 :=
  leaf 7 s7x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x66 : loses 7 s7x66 :=
  leaf 7 s7x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x67 : loses 7 s7x67 :=
  leaf 7 s7x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x68 : loses 7 s7x68 :=
  leaf 7 s7x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x69 : loses 7 s7x69 :=
  leaf 7 s7x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x70 : loses 7 s7x70 :=
  leaf 7 s7x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x71 : loses 7 s7x71 :=
  leaf 7 s7x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x72 : loses 7 s7x72 :=
  leaf 7 s7x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x73 : loses 7 s7x73 :=
  leaf 7 s7x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x74 : loses 7 s7x74 :=
  leaf 7 s7x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x75 : loses 7 s7x75 :=
  leaf 7 s7x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x76 : loses 7 s7x76 :=
  leaf 7 s7x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x77 : loses 7 s7x77 :=
  leaf 7 s7x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x78 : loses 7 s7x78 :=
  leaf 7 s7x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2, s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9, s7x10, s7x11]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (moreKids b7x10 (moreKids b7x11 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x0, s7x12, s7x13, s7x14, s7x15, s7x16, s7x17, s7x18, s7x19, s7x20, s7x21, s7x22]
    (moreKids b7x0 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x2 : loses 8 s8x2 :=
  certify 7 s8x2 [s7x1, s7x15, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28, s7x29, s7x30]
    (moreKids b7x1 (moreKids b7x15 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (moreKids b7x29 (moreKids b7x30 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x3 : loses 8 s8x3 :=
  certify 7 s8x3 [s7x2, s7x16, s7x31, s7x32, s7x33, s7x34, s7x35, s7x36, s7x37, s7x38]
    (moreKids b7x2 (moreKids b7x16 (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (moreKids b7x37 (moreKids b7x38 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x4 : loses 8 s8x4 :=
  certify 7 s8x4 [s7x3, s7x17, s7x38, s7x39, s7x40, s7x41, s7x42, s7x43, s7x44, s7x45]
    (moreKids b7x3 (moreKids b7x17 (moreKids b7x38 (moreKids b7x39 (moreKids b7x40 (moreKids b7x41 (moreKids b7x42 (moreKids b7x43 (moreKids b7x44 (moreKids b7x45 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x5 : loses 8 s8x5 :=
  certify 7 s8x5 [s7x0, s7x23, s7x31, s7x39, s7x46, s7x47, s7x48, s7x49, s7x50, s7x51, s7x52, s7x53]
    (moreKids b7x0 (moreKids b7x23 (moreKids b7x31 (moreKids b7x39 (moreKids b7x46 (moreKids b7x47 (moreKids b7x48 (moreKids b7x49 (moreKids b7x50 (moreKids b7x51 (moreKids b7x52 (moreKids b7x53 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x6 : loses 8 s8x6 :=
  certify 7 s8x6 [s7x1, s7x12, s7x32, s7x40, s7x46, s7x54, s7x55, s7x56, s7x57, s7x58]
    (moreKids b7x1 (moreKids b7x12 (moreKids b7x32 (moreKids b7x40 (moreKids b7x46 (moreKids b7x54 (moreKids b7x55 (moreKids b7x56 (moreKids b7x57 (moreKids b7x58 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x7 : loses 8 s8x7 :=
  certify 7 s8x7 [s7x2, s7x13, s7x24, s7x41, s7x47, s7x59, s7x60, s7x61, s7x62, s7x63]
    (moreKids b7x2 (moreKids b7x13 (moreKids b7x24 (moreKids b7x41 (moreKids b7x47 (moreKids b7x59 (moreKids b7x60 (moreKids b7x61 (moreKids b7x62 (moreKids b7x63 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x8 : loses 8 s8x8 :=
  certify 7 s8x8 [s7x3, s7x14, s7x25, s7x33, s7x48, s7x63, s7x64, s7x65, s7x66, s7x67]
    (moreKids b7x3 (moreKids b7x14 (moreKids b7x25 (moreKids b7x33 (moreKids b7x48 (moreKids b7x63 (moreKids b7x64 (moreKids b7x65 (moreKids b7x66 (moreKids b7x67 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x9 : loses 8 s8x9 :=
  certify 7 s8x9 [s7x4, s7x15, s7x34, s7x42, s7x46, s7x59, s7x64, s7x68, s7x69, s7x70]
    (moreKids b7x4 (moreKids b7x15 (moreKids b7x34 (moreKids b7x42 (moreKids b7x46 (moreKids b7x59 (moreKids b7x64 (moreKids b7x68 (moreKids b7x69 (moreKids b7x70 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x10 : loses 8 s8x10 :=
  certify 7 s8x10 [s7x5, s7x16, s7x26, s7x43, s7x47, s7x54, s7x65, s7x71, s7x72, s7x73]
    (moreKids b7x5 (moreKids b7x16 (moreKids b7x26 (moreKids b7x43 (moreKids b7x47 (moreKids b7x54 (moreKids b7x65 (moreKids b7x71 (moreKids b7x72 (moreKids b7x73 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x11 : loses 8 s8x11 :=
  certify 7 s8x11 [s7x6, s7x17, s7x27, s7x35, s7x48, s7x55, s7x60, s7x73, s7x74, s7x75]
    (moreKids b7x6 (moreKids b7x17 (moreKids b7x27 (moreKids b7x35 (moreKids b7x48 (moreKids b7x55 (moreKids b7x60 (moreKids b7x73 (moreKids b7x74 (moreKids b7x75 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x12 : loses 8 s8x12 :=
  certify 7 s8x12 [s7x7, s7x18, s7x28, s7x49, s7x56, s7x68, s7x76]
    (moreKids b7x7 (moreKids b7x18 (moreKids b7x28 (moreKids b7x49 (moreKids b7x56 (moreKids b7x68 (moreKids b7x76 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x13 : loses 8 s8x13 :=
  certify 7 s8x13 [s7x8, s7x19, s7x29, s7x36, s7x44, s7x50, s7x57, s7x61, s7x66, s7x69, s7x71, s7x74, s7x77]
    (moreKids b7x8 (moreKids b7x19 (moreKids b7x29 (moreKids b7x36 (moreKids b7x44 (moreKids b7x50 (moreKids b7x57 (moreKids b7x61 (moreKids b7x66 (moreKids b7x69 (moreKids b7x71 (moreKids b7x74 (moreKids b7x77 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x14 : loses 8 s8x14 :=
  certify 7 s8x14 [s7x9, s7x20, s7x45, s7x51, s7x67, s7x75, s7x78]
    (moreKids b7x9 (moreKids b7x20 (moreKids b7x45 (moreKids b7x51 (moreKids b7x67 (moreKids b7x75 (moreKids b7x78 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x15 : loses 8 s8x15 :=
  certify 7 s8x15 [s7x10, s7x21, s7x37, s7x52, s7x62, s7x72, s7x78]
    (moreKids b7x10 (moreKids b7x21 (moreKids b7x37 (moreKids b7x52 (moreKids b7x62 (moreKids b7x72 (moreKids b7x78 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x16 : loses 8 s8x16 :=
  certify 7 s8x16 [s7x11, s7x22, s7x30, s7x38, s7x53, s7x58, s7x63, s7x70, s7x73, s7x76, s7x77, s7x78]
    (moreKids b7x11 (moreKids b7x22 (moreKids b7x30 (moreKids b7x38 (moreKids b7x53 (moreKids b7x58 (moreKids b7x63 (moreKids b7x70 (moreKids b7x73 (moreKids b7x76 (moreKids b7x77 (moreKids b7x78 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9x0 : loses 9 s9x0 :=
  certify 8 s9x0 [s8x0, s8x1, s8x2, s8x3, s8x4, s8x5, s8x6, s8x7, s8x8, s8x9, s8x10, s8x11, s8x12, s8x13, s8x14, s8x15, s8x16]
    (moreKids b8x0 (moreKids b8x1 (moreKids b8x2 (moreKids b8x3 (moreKids b8x4 (moreKids b8x5 (moreKids b8x6 (moreKids b8x7 (moreKids b8x8 (moreKids b8x9 (moreKids b8x10 (moreKids b8x11 (moreKids b8x12 (moreKids b8x13 (moreKids b8x14 (moreKids b8x15 (moreKids b8x16 (noKids 8))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size799225

namespace Size799225
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 6) => (799225 : ℕ).testBit (6*u.val+v.val)) C) :=
  initialLoss [s9x0]
    (moreKids b9x0 (noKids 9))
    (by decide +kernel)


end Size799225

end PEqualNP.Outside.L_meta_100267

theorem PEqualNP.Outside.L_meta_100267 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (799225 : ℕ).testBit (6 * u.val + v.val)) 9)) :=
  PEqualNP.Outside.L_meta_100267.Size799225.lower
