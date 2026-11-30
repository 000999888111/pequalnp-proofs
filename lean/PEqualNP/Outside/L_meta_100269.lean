import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100269

namespace Size1865337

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
  [0x7ffffffffff80300600c0180300600c0180300600c01803, 0xffffffff8000000000001c0380700e01c0380700e01c0380700e01c, 0x1ffffffff00000000000000000000e01c0380700e01c0380700e01c0380700e0, 0x3fffffffe000000000000000000000000000700e01c0380700e01c0380700e01c0380700, 0xffe000007ff000003ff800000003ff800000000000000000000000000000000000, 0x7ff000003ff800000000000000000000000500a0140280500a0140280500a01402805, 0x3ff800001ffc00000000000000000000000000a0140280500a0140280500a0140280500a, 0x1ffc00000001ffc00120240480901202404809012024048090120, 0xffe00000000ffe00000240480901202404809012024048090120240, 0x7ff00000000490921242484909212424849092124248490]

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

def A (u : Fin 4) (v : Fin 6) : Bool := (1865337 : ℕ).testBit (6*u.val + v.val)
def posL : List (Fin 4 × Fin 6) := [(0, 0), (0, 3), (0, 4), (0, 5), (1, 0), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
def negL : List (Fin 4 × Fin 6) := [(0, 1), (0, 2), (1, 1), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5)]
def samp (k : Fin 286) : Fin 4 × Fin 6 :=
  if k.val < 143 then negL.getD (k.val % 11) (0,0) else posL.getD ((k.val-143)/11) (0,0)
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

end Size1865337

namespace Size1865337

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

end Size1865337

namespace Size1865337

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
      PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 6) => (1865337 : ℕ).testBit (6 * u.val + v.val)) C) := by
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

end Size1865337

namespace Size1865337
def w63 : W := 0x7ffffffffff80300600c0180300600c0180300600c01803
def w4032 : W := 0xffffffff8000000000001c0380700e01c0380700e01c0380700e01c
def w258048 : W := 0x1ffffffff00000000000000000000e01c0380700e01c0380700e01c0380700e0
def w266305 : W := 0xffe000007ff000003ff800000003ff800000000000000000000000000000000000
def w532610 : W := 0x7ff000003ff800000000000000000000000500a0140280500a0140280500a01402805
def w532671 : W := 0x7ff000003ff800000000007ffffffffff80700e01c0380700e01c0380700e01c03807
def w536514 : W := 0x7ff000003ff800ffffffff8000000000001d03a0740e81d03a0740e81d03a0740e81d
def w1065220 : W := 0x3ff800001ffc00000000000000000000000000a0140280500a0140280500a0140280500a
def w1065279 : W := 0x3ff800001ffc00000000000007ffffffffff80b01602c0580b01602c0580b01602c0580b
def w1068996 : W := 0x3ff800001ffc00000ffffffff8000000000001e03c0780f01e03c0780f01e03c0780f01e
def w1597440 : W := 0x3fffff001fffff8000000000000000000000000000000000000000000000000000000000
def w1597830 : W := 0x3fffff001fffff800000000000000000000000f01e03c0780f01e03c0780f01e03c0780f
def w1597887 : W := 0x3fffff001fffff800000000007ffffffffff80f01e03c0780f01e03c0780f01e03c0780f
def w1601478 : W := 0x3fffff001fffff800ffffffff8000000000001f03e07c0f81f03e07c0f81f03e07c0f81f
def w1863745 : W := 0x3ffffffffffffffff000003ff800000003ff800000000000000000000000000000000000
def w2130440 : W := 0x1ffc00000001ffc00120240480901202404809012024048090120
def w2355720 : W := 0x1ffffffff001ffc00000001ffc001e03c0780f01e03c0780f01e03c0780f01e0
def w4260880 : W := 0xffe00000000ffe00000240480901202404809012024048090120240
def w4453392 : W := 0x1ffffffffffe00000000ffe000002e05c0b81702e05c0b81702e05c0b81702e0
def w6391320 : W := 0xfffffc00000fffffc003606c0d81b03606c0d81b03606c0d81b0360
def w6551064 : W := 0x1fffffffffffffc00000fffffc003e07c0f81f03e07c0f81f03e07c0f81f03e0
def w8521760 : W := 0x7ff00000000490921242484909212424849092124248490
def w8523744 : W := 0xfffffffffff0000000049c9392724e49c9392724e49c9392724e49c
def w8648736 : W := 0x1ffffffff000000007ff000000004f09e13c2784f09e13c2784f09e13c2784f0
def w16515072 : W := 0x3fffffffe000000000000000000000000000700e01c0380700e01c0380700e01c0380700
def w16548360 : W := 0x3fffffffe00000000001ffc00000001ffc00720e41c8390720e41c8390720e41c8390720
def w16581648 : W := 0x3fffffffe00000000ffe00000000ffe00000740e81d03a0740e81d03a0740e81d03a0740
def w16614936 : W := 0x3fffffffe00000000fffffc00000fffffc00760ec1d83b0760ec1d83b0760ec1d83b0760
def w16648224 : W := 0x3fffffffe00000000000000007ff00000000790f21e43c8790f21e43c8790f21e43c8790
def w16773120 : W := 0x3ffffffffffffffff00000000000000000007e0fc1f83f07e0fc1f83f07e0fc1f83f07e0
def w16773640 : W := 0x3ffffffffffffffff001ffc00000001ffc007e0fc1f83f07e0fc1f83f07e0fc1f83f07e0
def w16774160 : W := 0x3ffffffffffffffffffe00000000ffe000007e0fc1f83f07e0fc1f83f07e0fc1f83f07e0
def w16774680 : W := 0x3fffffffffffffffffffffc00000fffffc007e0fc1f83f07e0fc1f83f07e0fc1f83f07e0
def w16775200 : W := 0x3ffffffffffffffff000000007ff000000007f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0
def s4x0 : List W := [w63, w6391320, w8523744, w266305, w1597440]
def s4x1 : List W := [w63, w2130440, w4260880, w8523744, w1863745]
def s4x2 : List W := [w4032, w8648736, w266305, w1597887, w16614936]
def s4x3 : List W := [w6391320, w4032, w266305, w1597887, w16775200]
def s4x4 : List W := [w4032, w6551064, w266305, w1597887, w16648224]
def s4x5 : List W := [w8521760, w266305, w532671, w1068996, w16774680]
def s4x6 : List W := [w8521760, w4032, w266305, w1597887, w16774680]
def s4x7 : List W := [w8521760, w266305, w536514, w1065279, w16774680]
def s4x8 : List W := [w8521760, w63, w266305, w1601478, w16774680]
def s4x9 : List W := [w8521760, w63, w6391320, w4032, w1863745]
def s5x0 : List W := [w63, w6391320, w8523744, w266305, w1597830, w16773120]
def s5x1 : List W := [w63, w2130440, w4260880, w8523744, w266305, w1597440]
def s5x2 : List W := [w4032, w8648736, w266305, w532671, w1065220, w16614936]
def s5x3 : List W := [w6391320, w4032, w266305, w532671, w1065220, w16775200]
def s5x4 : List W := [w6391320, w4032, w8648736, w266305, w1597887, w16515072]
def s5x5 : List W := [w4260880, w4032, w8648736, w266305, w1597887, w16548360]
def s5x6 : List W := [w2130440, w4032, w8648736, w266305, w1597887, w16581648]
def s5x7 : List W := [w2130440, w4260880, w4032, w266305, w1597887, w16775200]
def s5x8 : List W := [w4032, w8648736, w266305, w532610, w1065279, w16614936]
def s5x9 : List W := [w6391320, w4032, w266305, w532610, w1065279, w16775200]
def s5x10 : List W := [w63, w4032, w8648736, w266305, w1597830, w16614936]
def s5x11 : List W := [w63, w6391320, w4032, w266305, w1597830, w16775200]
def s5x12 : List W := [w4032, w6551064, w266305, w532671, w1065220, w16648224]
def s5x13 : List W := [w6391320, w4032, w258048, w266305, w1597887, w16648224]
def s5x14 : List W := [w4260880, w4032, w2355720, w266305, w1597887, w16648224]
def s5x15 : List W := [w2130440, w4032, w4453392, w266305, w1597887, w16648224]
def s5x16 : List W := [w4032, w6551064, w266305, w532610, w1065279, w16648224]
def s5x17 : List W := [w63, w4032, w6551064, w266305, w1597830, w16648224]
def s5x18 : List W := [w8521760, w6551064, w266305, w532671, w1068996, w16515072]
def s5x19 : List W := [w8521760, w4032, w266305, w532671, w1065220, w16774680]
def s5x20 : List W := [w8521760, w4032, w6551064, w266305, w1597887, w16515072]
def s5x21 : List W := [w8521760, w258048, w266305, w532671, w1068996, w16614936]
def s5x22 : List W := [w8521760, w4032, w258048, w266305, w1597887, w16614936]
def s5x23 : List W := [w8521760, w6391320, w266305, w532671, w1068996, w16773120]
def s5x24 : List W := [w8521760, w6391320, w4032, w266305, w1597887, w16773120]
def s5x25 : List W := [w8521760, w2355720, w266305, w532671, w1068996, w16581648]
def s5x26 : List W := [w8521760, w4032, w2355720, w266305, w1597887, w16581648]
def s5x27 : List W := [w8521760, w4260880, w266305, w532671, w1068996, w16773640]
def s5x28 : List W := [w8521760, w4260880, w4032, w266305, w1597887, w16773640]
def s5x29 : List W := [w8521760, w4453392, w266305, w532671, w1068996, w16548360]
def s5x30 : List W := [w8521760, w4032, w4453392, w266305, w1597887, w16548360]
def s5x31 : List W := [w8521760, w2130440, w266305, w532671, w1068996, w16774160]
def s5x32 : List W := [w8521760, w2130440, w4032, w266305, w1597887, w16774160]
def s5x33 : List W := [w8521760, w6551064, w266305, w536514, w1065279, w16515072]
def s5x34 : List W := [w8521760, w4032, w266305, w532610, w1065279, w16774680]
def s5x35 : List W := [w8521760, w258048, w266305, w536514, w1065279, w16614936]
def s5x36 : List W := [w8521760, w6391320, w266305, w536514, w1065279, w16773120]
def s5x37 : List W := [w8521760, w2355720, w266305, w536514, w1065279, w16581648]
def s5x38 : List W := [w8521760, w4260880, w266305, w536514, w1065279, w16773640]
def s5x39 : List W := [w8521760, w4453392, w266305, w536514, w1065279, w16548360]
def s5x40 : List W := [w8521760, w2130440, w266305, w536514, w1065279, w16774160]
def s5x41 : List W := [w8521760, w63, w266305, w536514, w1065220, w16774680]
def s5x42 : List W := [w8521760, w63, w6551064, w266305, w1601478, w16515072]
def s5x43 : List W := [w8521760, w63, w266305, w532610, w1068996, w16774680]
def s5x44 : List W := [w8521760, w63, w4032, w266305, w1597830, w16774680]
def s5x45 : List W := [w8521760, w63, w258048, w266305, w1601478, w16614936]
def s5x46 : List W := [w8521760, w63, w6391320, w266305, w1601478, w16773120]
def s5x47 : List W := [w8521760, w63, w6391320, w4032, w266305, w1597440]
def s5x48 : List W := [w8521760, w63, w2355720, w266305, w1601478, w16581648]
def s5x49 : List W := [w8521760, w63, w4260880, w266305, w1601478, w16773640]
def s5x50 : List W := [w8521760, w63, w4453392, w266305, w1601478, w16548360]
def s5x51 : List W := [w8521760, w63, w2130440, w266305, w1601478, w16774160]
def s5x52 : List W := [w8521760, w63, w2130440, w4260880, w4032, w1863745]
def s6x0 : List W := [w63, w6391320, w8523744, w266305, w532610, w1065220, w16773120]
def s6x1 : List W := [w63, w6391320, w8523744, w258048, w266305, w1597830, w16515072]
def s6x2 : List W := [w63, w2130440, w4260880, w8523744, w266305, w1597830, w16773120]
def s6x3 : List W := [w6391320, w4032, w8648736, w266305, w532671, w1065220, w16515072]
def s6x4 : List W := [w4260880, w4032, w8648736, w266305, w532671, w1065220, w16548360]
def s6x5 : List W := [w2130440, w4032, w8648736, w266305, w532671, w1065220, w16581648]
def s6x6 : List W := [w2130440, w4260880, w4032, w266305, w532671, w1065220, w16775200]
def s6x7 : List W := [w2130440, w4260880, w4032, w8648736, w266305, w1597887, w16515072]
def s6x8 : List W := [w6391320, w4032, w8648736, w266305, w532610, w1065279, w16515072]
def s6x9 : List W := [w4260880, w4032, w8648736, w266305, w532610, w1065279, w16548360]
def s6x10 : List W := [w2130440, w4032, w8648736, w266305, w532610, w1065279, w16581648]
def s6x11 : List W := [w2130440, w4260880, w4032, w266305, w532610, w1065279, w16775200]
def s6x12 : List W := [w63, w4032, w8648736, w266305, w532610, w1065220, w16614936]
def s6x13 : List W := [w63, w6391320, w4032, w266305, w532610, w1065220, w16775200]
def s6x14 : List W := [w63, w6391320, w4032, w8648736, w266305, w1597830, w16515072]
def s6x15 : List W := [w63, w4260880, w4032, w8648736, w266305, w1597830, w16548360]
def s6x16 : List W := [w63, w2130440, w4032, w8648736, w266305, w1597830, w16581648]
def s6x17 : List W := [w63, w2130440, w4260880, w4032, w266305, w1597830, w16775200]
def s6x18 : List W := [w6391320, w4032, w258048, w266305, w532671, w1065220, w16648224]
def s6x19 : List W := [w4260880, w4032, w2355720, w266305, w532671, w1065220, w16648224]
def s6x20 : List W := [w2130440, w4032, w4453392, w266305, w532671, w1065220, w16648224]
def s6x21 : List W := [w2130440, w4260880, w4032, w258048, w266305, w1597887, w16648224]
def s6x22 : List W := [w6391320, w4032, w258048, w266305, w532610, w1065279, w16648224]
def s6x23 : List W := [w4260880, w4032, w2355720, w266305, w532610, w1065279, w16648224]
def s6x24 : List W := [w2130440, w4032, w4453392, w266305, w532610, w1065279, w16648224]
def s6x25 : List W := [w63, w4032, w6551064, w266305, w532610, w1065220, w16648224]
def s6x26 : List W := [w63, w6391320, w4032, w258048, w266305, w1597830, w16648224]
def s6x27 : List W := [w63, w4260880, w4032, w2355720, w266305, w1597830, w16648224]
def s6x28 : List W := [w63, w2130440, w4032, w4453392, w266305, w1597830, w16648224]
def s6x29 : List W := [w8521760, w4032, w6551064, w266305, w532671, w1065220, w16515072]
def s6x30 : List W := [w8521760, w4032, w258048, w266305, w532671, w1065220, w16614936]
def s6x31 : List W := [w8521760, w6391320, w258048, w266305, w532671, w1068996, w16515072]
def s6x32 : List W := [w8521760, w6391320, w4032, w266305, w532671, w1065220, w16773120]
def s6x33 : List W := [w8521760, w6391320, w4032, w258048, w266305, w1597887, w16515072]
def s6x34 : List W := [w8521760, w4032, w2355720, w266305, w532671, w1065220, w16581648]
def s6x35 : List W := [w8521760, w4260880, w2355720, w266305, w532671, w1068996, w16515072]
def s6x36 : List W := [w8521760, w4260880, w4032, w266305, w532671, w1065220, w16773640]
def s6x37 : List W := [w8521760, w4260880, w4032, w2355720, w266305, w1597887, w16515072]
def s6x38 : List W := [w8521760, w4032, w4453392, w266305, w532671, w1065220, w16548360]
def s6x39 : List W := [w8521760, w4260880, w258048, w266305, w532671, w1068996, w16548360]
def s6x40 : List W := [w8521760, w4260880, w4032, w258048, w266305, w1597887, w16548360]
def s6x41 : List W := [w8521760, w2130440, w4453392, w266305, w532671, w1068996, w16515072]
def s6x42 : List W := [w8521760, w2130440, w4032, w266305, w532671, w1065220, w16774160]
def s6x43 : List W := [w8521760, w2130440, w4032, w4453392, w266305, w1597887, w16515072]
def s6x44 : List W := [w8521760, w2130440, w258048, w266305, w532671, w1068996, w16581648]
def s6x45 : List W := [w8521760, w2130440, w4032, w258048, w266305, w1597887, w16581648]
def s6x46 : List W := [w8521760, w2130440, w4260880, w266305, w532671, w1068996, w16773120]
def s6x47 : List W := [w8521760, w2130440, w4260880, w4032, w266305, w1597887, w16773120]
def s6x48 : List W := [w8521760, w4032, w6551064, w266305, w532610, w1065279, w16515072]
def s6x49 : List W := [w8521760, w4032, w258048, w266305, w532610, w1065279, w16614936]
def s6x50 : List W := [w8521760, w6391320, w258048, w266305, w536514, w1065279, w16515072]
def s6x51 : List W := [w8521760, w6391320, w4032, w266305, w532610, w1065279, w16773120]
def s6x52 : List W := [w8521760, w4032, w2355720, w266305, w532610, w1065279, w16581648]
def s6x53 : List W := [w8521760, w4260880, w2355720, w266305, w536514, w1065279, w16515072]
def s6x54 : List W := [w8521760, w4260880, w4032, w266305, w532610, w1065279, w16773640]
def s6x55 : List W := [w8521760, w4032, w4453392, w266305, w532610, w1065279, w16548360]
def s6x56 : List W := [w8521760, w4260880, w258048, w266305, w536514, w1065279, w16548360]
def s6x57 : List W := [w8521760, w2130440, w4453392, w266305, w536514, w1065279, w16515072]
def s6x58 : List W := [w8521760, w2130440, w4032, w266305, w532610, w1065279, w16774160]
def s6x59 : List W := [w8521760, w2130440, w258048, w266305, w536514, w1065279, w16581648]
def s6x60 : List W := [w8521760, w2130440, w4260880, w266305, w536514, w1065279, w16773120]
def s6x61 : List W := [w8521760, w63, w6551064, w266305, w536514, w1065220, w16515072]
def s6x62 : List W := [w8521760, w63, w6551064, w266305, w532610, w1068996, w16515072]
def s6x63 : List W := [w8521760, w63, w4032, w266305, w532610, w1065220, w16774680]
def s6x64 : List W := [w8521760, w63, w4032, w6551064, w266305, w1597830, w16515072]
def s6x65 : List W := [w8521760, w63, w258048, w266305, w536514, w1065220, w16614936]
def s6x66 : List W := [w8521760, w63, w258048, w266305, w532610, w1068996, w16614936]
def s6x67 : List W := [w8521760, w63, w4032, w258048, w266305, w1597830, w16614936]
def s6x68 : List W := [w8521760, w63, w6391320, w266305, w536514, w1065220, w16773120]
def s6x69 : List W := [w8521760, w63, w6391320, w258048, w266305, w1601478, w16515072]
def s6x70 : List W := [w8521760, w63, w6391320, w266305, w532610, w1068996, w16773120]
def s6x71 : List W := [w8521760, w63, w6391320, w4032, w266305, w1597830, w16773120]
def s6x72 : List W := [w8521760, w63, w2355720, w266305, w536514, w1065220, w16581648]
def s6x73 : List W := [w8521760, w63, w2355720, w266305, w532610, w1068996, w16581648]
def s6x74 : List W := [w8521760, w63, w4032, w2355720, w266305, w1597830, w16581648]
def s6x75 : List W := [w8521760, w63, w4260880, w266305, w536514, w1065220, w16773640]
def s6x76 : List W := [w8521760, w63, w4260880, w2355720, w266305, w1601478, w16515072]
def s6x77 : List W := [w8521760, w63, w4260880, w266305, w532610, w1068996, w16773640]
def s6x78 : List W := [w8521760, w63, w4260880, w4032, w266305, w1597830, w16773640]
def s6x79 : List W := [w8521760, w63, w4453392, w266305, w536514, w1065220, w16548360]
def s6x80 : List W := [w8521760, w63, w4453392, w266305, w532610, w1068996, w16548360]
def s6x81 : List W := [w8521760, w63, w4032, w4453392, w266305, w1597830, w16548360]
def s6x82 : List W := [w8521760, w63, w4260880, w258048, w266305, w1601478, w16548360]
def s6x83 : List W := [w8521760, w63, w2130440, w266305, w536514, w1065220, w16774160]
def s6x84 : List W := [w8521760, w63, w2130440, w4453392, w266305, w1601478, w16515072]
def s6x85 : List W := [w8521760, w63, w2130440, w266305, w532610, w1068996, w16774160]
def s6x86 : List W := [w8521760, w63, w2130440, w4032, w266305, w1597830, w16774160]
def s6x87 : List W := [w8521760, w63, w2130440, w258048, w266305, w1601478, w16581648]
def s6x88 : List W := [w8521760, w63, w2130440, w4260880, w266305, w1601478, w16773120]
def s6x89 : List W := [w8521760, w63, w2130440, w4260880, w4032, w266305, w1597440]
def s7x0 : List W := [w63, w6391320, w8523744, w258048, w266305, w532610, w1065220, w16515072]
def s7x1 : List W := [w63, w2130440, w4260880, w8523744, w266305, w532610, w1065220, w16773120]
def s7x2 : List W := [w63, w2130440, w4260880, w8523744, w258048, w266305, w1597830, w16515072]
def s7x3 : List W := [w2130440, w4260880, w4032, w8648736, w266305, w532671, w1065220, w16515072]
def s7x4 : List W := [w2130440, w4260880, w4032, w8648736, w266305, w532610, w1065279, w16515072]
def s7x5 : List W := [w63, w6391320, w4032, w8648736, w266305, w532610, w1065220, w16515072]
def s7x6 : List W := [w63, w4260880, w4032, w8648736, w266305, w532610, w1065220, w16548360]
def s7x7 : List W := [w63, w2130440, w4032, w8648736, w266305, w532610, w1065220, w16581648]
def s7x8 : List W := [w63, w2130440, w4260880, w4032, w266305, w532610, w1065220, w16775200]
def s7x9 : List W := [w63, w2130440, w4260880, w4032, w8648736, w266305, w1597830, w16515072]
def s7x10 : List W := [w2130440, w4260880, w4032, w258048, w266305, w532671, w1065220, w16648224]
def s7x11 : List W := [w2130440, w4260880, w4032, w258048, w266305, w532610, w1065279, w16648224]
def s7x12 : List W := [w63, w6391320, w4032, w258048, w266305, w532610, w1065220, w16648224]
def s7x13 : List W := [w63, w4260880, w4032, w2355720, w266305, w532610, w1065220, w16648224]
def s7x14 : List W := [w63, w2130440, w4032, w4453392, w266305, w532610, w1065220, w16648224]
def s7x15 : List W := [w63, w2130440, w4260880, w4032, w258048, w266305, w1597830, w16648224]
def s7x16 : List W := [w8521760, w6391320, w4032, w258048, w266305, w532671, w1065220, w16515072]
def s7x17 : List W := [w8521760, w4260880, w4032, w2355720, w266305, w532671, w1065220, w16515072]
def s7x18 : List W := [w8521760, w4260880, w4032, w258048, w266305, w532671, w1065220, w16548360]
def s7x19 : List W := [w8521760, w2130440, w4032, w4453392, w266305, w532671, w1065220, w16515072]
def s7x20 : List W := [w8521760, w2130440, w4032, w258048, w266305, w532671, w1065220, w16581648]
def s7x21 : List W := [w8521760, w2130440, w4260880, w258048, w266305, w532671, w1068996, w16515072]
def s7x22 : List W := [w8521760, w2130440, w4260880, w4032, w266305, w532671, w1065220, w16773120]
def s7x23 : List W := [w8521760, w2130440, w4260880, w4032, w258048, w266305, w1597887, w16515072]
def s7x24 : List W := [w8521760, w6391320, w4032, w258048, w266305, w532610, w1065279, w16515072]
def s7x25 : List W := [w8521760, w4260880, w4032, w2355720, w266305, w532610, w1065279, w16515072]
def s7x26 : List W := [w8521760, w4260880, w4032, w258048, w266305, w532610, w1065279, w16548360]
def s7x27 : List W := [w8521760, w2130440, w4032, w4453392, w266305, w532610, w1065279, w16515072]
def s7x28 : List W := [w8521760, w2130440, w4032, w258048, w266305, w532610, w1065279, w16581648]
def s7x29 : List W := [w8521760, w2130440, w4260880, w258048, w266305, w536514, w1065279, w16515072]
def s7x30 : List W := [w8521760, w2130440, w4260880, w4032, w266305, w532610, w1065279, w16773120]
def s7x31 : List W := [w8521760, w63, w4032, w6551064, w266305, w532610, w1065220, w16515072]
def s7x32 : List W := [w8521760, w63, w4032, w258048, w266305, w532610, w1065220, w16614936]
def s7x33 : List W := [w8521760, w63, w6391320, w258048, w266305, w536514, w1065220, w16515072]
def s7x34 : List W := [w8521760, w63, w6391320, w258048, w266305, w532610, w1068996, w16515072]
def s7x35 : List W := [w8521760, w63, w6391320, w4032, w266305, w532610, w1065220, w16773120]
def s7x36 : List W := [w8521760, w63, w6391320, w4032, w258048, w266305, w1597830, w16515072]
def s7x37 : List W := [w8521760, w63, w4032, w2355720, w266305, w532610, w1065220, w16581648]
def s7x38 : List W := [w8521760, w63, w4260880, w2355720, w266305, w536514, w1065220, w16515072]
def s7x39 : List W := [w8521760, w63, w4260880, w2355720, w266305, w532610, w1068996, w16515072]
def s7x40 : List W := [w8521760, w63, w4260880, w4032, w266305, w532610, w1065220, w16773640]
def s7x41 : List W := [w8521760, w63, w4260880, w4032, w2355720, w266305, w1597830, w16515072]
def s7x42 : List W := [w8521760, w63, w4032, w4453392, w266305, w532610, w1065220, w16548360]
def s7x43 : List W := [w8521760, w63, w4260880, w258048, w266305, w536514, w1065220, w16548360]
def s7x44 : List W := [w8521760, w63, w4260880, w258048, w266305, w532610, w1068996, w16548360]
def s7x45 : List W := [w8521760, w63, w4260880, w4032, w258048, w266305, w1597830, w16548360]
def s7x46 : List W := [w8521760, w63, w2130440, w4453392, w266305, w536514, w1065220, w16515072]
def s7x47 : List W := [w8521760, w63, w2130440, w4453392, w266305, w532610, w1068996, w16515072]
def s7x48 : List W := [w8521760, w63, w2130440, w4032, w266305, w532610, w1065220, w16774160]
def s7x49 : List W := [w8521760, w63, w2130440, w4032, w4453392, w266305, w1597830, w16515072]
def s7x50 : List W := [w8521760, w63, w2130440, w258048, w266305, w536514, w1065220, w16581648]
def s7x51 : List W := [w8521760, w63, w2130440, w258048, w266305, w532610, w1068996, w16581648]
def s7x52 : List W := [w8521760, w63, w2130440, w4032, w258048, w266305, w1597830, w16581648]
def s7x53 : List W := [w8521760, w63, w2130440, w4260880, w266305, w536514, w1065220, w16773120]
def s7x54 : List W := [w8521760, w63, w2130440, w4260880, w258048, w266305, w1601478, w16515072]
def s7x55 : List W := [w8521760, w63, w2130440, w4260880, w266305, w532610, w1068996, w16773120]
def s7x56 : List W := [w8521760, w63, w2130440, w4260880, w4032, w266305, w1597830, w16773120]
def s8x0 : List W := [w63, w2130440, w4260880, w8523744, w258048, w266305, w532610, w1065220, w16515072]
def s8x1 : List W := [w63, w2130440, w4260880, w4032, w8648736, w266305, w532610, w1065220, w16515072]
def s8x2 : List W := [w63, w2130440, w4260880, w4032, w258048, w266305, w532610, w1065220, w16648224]
def s8x3 : List W := [w8521760, w2130440, w4260880, w4032, w258048, w266305, w532671, w1065220, w16515072]
def s8x4 : List W := [w8521760, w2130440, w4260880, w4032, w258048, w266305, w532610, w1065279, w16515072]
def s8x5 : List W := [w8521760, w63, w6391320, w4032, w258048, w266305, w532610, w1065220, w16515072]
def s8x6 : List W := [w8521760, w63, w4260880, w4032, w2355720, w266305, w532610, w1065220, w16515072]
def s8x7 : List W := [w8521760, w63, w4260880, w4032, w258048, w266305, w532610, w1065220, w16548360]
def s8x8 : List W := [w8521760, w63, w2130440, w4032, w4453392, w266305, w532610, w1065220, w16515072]
def s8x9 : List W := [w8521760, w63, w2130440, w4032, w258048, w266305, w532610, w1065220, w16581648]
def s8x10 : List W := [w8521760, w63, w2130440, w4260880, w258048, w266305, w536514, w1065220, w16515072]
def s8x11 : List W := [w8521760, w63, w2130440, w4260880, w258048, w266305, w532610, w1068996, w16515072]
def s8x12 : List W := [w8521760, w63, w2130440, w4260880, w4032, w266305, w532610, w1065220, w16773120]
def s8x13 : List W := [w8521760, w63, w2130440, w4260880, w4032, w258048, w266305, w1597830, w16515072]
def s9x0 : List W := [w8521760, w63, w2130440, w4260880, w4032, w258048, w266305, w532610, w1065220, w16515072]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x0 : loses 4 s4x0 :=
  leaf 4 s4x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x1 : loses 4 s4x1 :=
  leaf 4 s4x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x2 : loses 4 s4x2 :=
  leaf 4 s4x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x3 : loses 4 s4x3 :=
  leaf 4 s4x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x4 : loses 4 s4x4 :=
  leaf 4 s4x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x5 : loses 4 s4x5 :=
  leaf 4 s4x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x6 : loses 4 s4x6 :=
  leaf 4 s4x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x7 : loses 4 s4x7 :=
  leaf 4 s4x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x8 : loses 4 s4x8 :=
  leaf 4 s4x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x9 : loses 4 s4x9 :=
  leaf 4 s4x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x0 : loses 5 s5x0 :=
  certify 4 s5x0 [s4x0]
    (moreKids b4x0 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1 : loses 5 s5x1 :=
  certify 4 s5x1 [s4x0, s4x1]
    (moreKids b4x0 (moreKids b4x1 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x2 : loses 5 s5x2 :=
  certify 4 s5x2 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x3 : loses 5 s5x3 :=
  certify 4 s5x3 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x4 : loses 5 s5x4 :=
  certify 4 s5x4 [s4x2, s4x3]
    (moreKids b4x2 (moreKids b4x3 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x5 : loses 5 s5x5 :=
  certify 4 s5x5 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x6 : loses 5 s5x6 :=
  certify 4 s5x6 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x7 : loses 5 s5x7 :=
  certify 4 s5x7 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x8 : loses 5 s5x8 :=
  certify 4 s5x8 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x9 : loses 5 s5x9 :=
  certify 4 s5x9 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x10 : loses 5 s5x10 :=
  certify 4 s5x10 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x11 : loses 5 s5x11 :=
  certify 4 s5x11 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x12 : loses 5 s5x12 :=
  certify 4 s5x12 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x13 : loses 5 s5x13 :=
  certify 4 s5x13 [s4x3, s4x4]
    (moreKids b4x3 (moreKids b4x4 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x14 : loses 5 s5x14 :=
  certify 4 s5x14 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x15 : loses 5 s5x15 :=
  certify 4 s5x15 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x16 : loses 5 s5x16 :=
  certify 4 s5x16 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x17 : loses 5 s5x17 :=
  certify 4 s5x17 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x18 : loses 5 s5x18 :=
  certify 4 s5x18 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x19 : loses 5 s5x19 :=
  certify 4 s5x19 [s4x5, s4x6]
    (moreKids b4x5 (moreKids b4x6 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x20 : loses 5 s5x20 :=
  certify 4 s5x20 [s4x4, s4x6]
    (moreKids b4x4 (moreKids b4x6 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x21 : loses 5 s5x21 :=
  certify 4 s5x21 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x22 : loses 5 s5x22 :=
  certify 4 s5x22 [s4x2, s4x6]
    (moreKids b4x2 (moreKids b4x6 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x23 : loses 5 s5x23 :=
  certify 4 s5x23 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x24 : loses 5 s5x24 :=
  certify 4 s5x24 [s4x3, s4x6]
    (moreKids b4x3 (moreKids b4x6 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x25 : loses 5 s5x25 :=
  certify 4 s5x25 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x26 : loses 5 s5x26 :=
  certify 4 s5x26 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x27 : loses 5 s5x27 :=
  certify 4 s5x27 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x28 : loses 5 s5x28 :=
  certify 4 s5x28 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x29 : loses 5 s5x29 :=
  certify 4 s5x29 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x30 : loses 5 s5x30 :=
  certify 4 s5x30 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x31 : loses 5 s5x31 :=
  certify 4 s5x31 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x32 : loses 5 s5x32 :=
  certify 4 s5x32 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x33 : loses 5 s5x33 :=
  certify 4 s5x33 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x34 : loses 5 s5x34 :=
  certify 4 s5x34 [s4x6, s4x7]
    (moreKids b4x6 (moreKids b4x7 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x35 : loses 5 s5x35 :=
  certify 4 s5x35 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x36 : loses 5 s5x36 :=
  certify 4 s5x36 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x37 : loses 5 s5x37 :=
  certify 4 s5x37 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x38 : loses 5 s5x38 :=
  certify 4 s5x38 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x39 : loses 5 s5x39 :=
  certify 4 s5x39 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x40 : loses 5 s5x40 :=
  certify 4 s5x40 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x41 : loses 5 s5x41 :=
  certify 4 s5x41 [s4x7, s4x8]
    (moreKids b4x7 (moreKids b4x8 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x42 : loses 5 s5x42 :=
  certify 4 s5x42 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x43 : loses 5 s5x43 :=
  certify 4 s5x43 [s4x5, s4x8]
    (moreKids b4x5 (moreKids b4x8 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x44 : loses 5 s5x44 :=
  certify 4 s5x44 [s4x6, s4x8]
    (moreKids b4x6 (moreKids b4x8 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x45 : loses 5 s5x45 :=
  certify 4 s5x45 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x46 : loses 5 s5x46 :=
  certify 4 s5x46 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x47 : loses 5 s5x47 :=
  certify 4 s5x47 [s4x0, s4x9]
    (moreKids b4x0 (moreKids b4x9 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x48 : loses 5 s5x48 :=
  certify 4 s5x48 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x49 : loses 5 s5x49 :=
  certify 4 s5x49 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x50 : loses 5 s5x50 :=
  certify 4 s5x50 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x51 : loses 5 s5x51 :=
  certify 4 s5x51 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x52 : loses 5 s5x52 :=
  certify 4 s5x52 [s4x1, s4x9]
    (moreKids b4x1 (moreKids b4x9 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  certify 5 s6x0 [s5x0]
    (moreKids b5x0 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  certify 5 s6x1 [s5x0]
    (moreKids b5x0 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  certify 5 s6x2 [s5x0, s5x1]
    (moreKids b5x0 (moreKids b5x1 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  certify 5 s6x3 [s5x2, s5x3, s5x4]
    (moreKids b5x2 (moreKids b5x3 (moreKids b5x4 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  certify 5 s6x4 [s5x2, s5x5]
    (moreKids b5x2 (moreKids b5x5 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  certify 5 s6x5 [s5x2, s5x6]
    (moreKids b5x2 (moreKids b5x6 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  certify 5 s6x6 [s5x3, s5x7]
    (moreKids b5x3 (moreKids b5x7 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  certify 5 s6x7 [s5x4, s5x5, s5x6, s5x7]
    (moreKids b5x4 (moreKids b5x5 (moreKids b5x6 (moreKids b5x7 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  certify 5 s6x8 [s5x4, s5x8, s5x9]
    (moreKids b5x4 (moreKids b5x8 (moreKids b5x9 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  certify 5 s6x9 [s5x5, s5x8]
    (moreKids b5x5 (moreKids b5x8 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  certify 5 s6x10 [s5x6, s5x8]
    (moreKids b5x6 (moreKids b5x8 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  certify 5 s6x11 [s5x7, s5x9]
    (moreKids b5x7 (moreKids b5x9 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  certify 5 s6x12 [s5x2, s5x8, s5x10]
    (moreKids b5x2 (moreKids b5x8 (moreKids b5x10 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  certify 5 s6x13 [s5x3, s5x9, s5x11]
    (moreKids b5x3 (moreKids b5x9 (moreKids b5x11 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  certify 5 s6x14 [s5x4, s5x10, s5x11]
    (moreKids b5x4 (moreKids b5x10 (moreKids b5x11 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  certify 5 s6x15 [s5x5, s5x10]
    (moreKids b5x5 (moreKids b5x10 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  certify 5 s6x16 [s5x6, s5x10]
    (moreKids b5x6 (moreKids b5x10 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  certify 5 s6x17 [s5x7, s5x11]
    (moreKids b5x7 (moreKids b5x11 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  certify 5 s6x18 [s5x3, s5x12, s5x13]
    (moreKids b5x3 (moreKids b5x12 (moreKids b5x13 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  certify 5 s6x19 [s5x12, s5x14]
    (moreKids b5x12 (moreKids b5x14 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  certify 5 s6x20 [s5x12, s5x15]
    (moreKids b5x12 (moreKids b5x15 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  certify 5 s6x21 [s5x7, s5x13, s5x14, s5x15]
    (moreKids b5x7 (moreKids b5x13 (moreKids b5x14 (moreKids b5x15 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  certify 5 s6x22 [s5x9, s5x13, s5x16]
    (moreKids b5x9 (moreKids b5x13 (moreKids b5x16 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  certify 5 s6x23 [s5x14, s5x16]
    (moreKids b5x14 (moreKids b5x16 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  certify 5 s6x24 [s5x15, s5x16]
    (moreKids b5x15 (moreKids b5x16 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  certify 5 s6x25 [s5x12, s5x16, s5x17]
    (moreKids b5x12 (moreKids b5x16 (moreKids b5x17 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  certify 5 s6x26 [s5x11, s5x13, s5x17]
    (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  certify 5 s6x27 [s5x14, s5x17]
    (moreKids b5x14 (moreKids b5x17 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  certify 5 s6x28 [s5x15, s5x17]
    (moreKids b5x15 (moreKids b5x17 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  certify 5 s6x29 [s5x12, s5x18, s5x19, s5x20]
    (moreKids b5x12 (moreKids b5x18 (moreKids b5x19 (moreKids b5x20 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  certify 5 s6x30 [s5x2, s5x19, s5x21, s5x22]
    (moreKids b5x2 (moreKids b5x19 (moreKids b5x21 (moreKids b5x22 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  certify 5 s6x31 [s5x18, s5x21, s5x23]
    (moreKids b5x18 (moreKids b5x21 (moreKids b5x23 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  certify 5 s6x32 [s5x3, s5x19, s5x23, s5x24]
    (moreKids b5x3 (moreKids b5x19 (moreKids b5x23 (moreKids b5x24 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  certify 5 s6x33 [s5x4, s5x13, s5x20, s5x22, s5x24]
    (moreKids b5x4 (moreKids b5x13 (moreKids b5x20 (moreKids b5x22 (moreKids b5x24 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  certify 5 s6x34 [s5x19, s5x25, s5x26]
    (moreKids b5x19 (moreKids b5x25 (moreKids b5x26 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  certify 5 s6x35 [s5x18, s5x25, s5x27]
    (moreKids b5x18 (moreKids b5x25 (moreKids b5x27 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  certify 5 s6x36 [s5x19, s5x27, s5x28]
    (moreKids b5x19 (moreKids b5x27 (moreKids b5x28 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  certify 5 s6x37 [s5x14, s5x20, s5x26, s5x28]
    (moreKids b5x14 (moreKids b5x20 (moreKids b5x26 (moreKids b5x28 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  certify 5 s6x38 [s5x19, s5x29, s5x30]
    (moreKids b5x19 (moreKids b5x29 (moreKids b5x30 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  certify 5 s6x39 [s5x21, s5x27, s5x29]
    (moreKids b5x21 (moreKids b5x27 (moreKids b5x29 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x40 : loses 6 s6x40 :=
  certify 5 s6x40 [s5x5, s5x22, s5x28, s5x30]
    (moreKids b5x5 (moreKids b5x22 (moreKids b5x28 (moreKids b5x30 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  certify 5 s6x41 [s5x18, s5x29, s5x31]
    (moreKids b5x18 (moreKids b5x29 (moreKids b5x31 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  certify 5 s6x42 [s5x19, s5x31, s5x32]
    (moreKids b5x19 (moreKids b5x31 (moreKids b5x32 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  certify 5 s6x43 [s5x15, s5x20, s5x30, s5x32]
    (moreKids b5x15 (moreKids b5x20 (moreKids b5x30 (moreKids b5x32 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x44 : loses 6 s6x44 :=
  certify 5 s6x44 [s5x21, s5x25, s5x31]
    (moreKids b5x21 (moreKids b5x25 (moreKids b5x31 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x45 : loses 6 s6x45 :=
  certify 5 s6x45 [s5x6, s5x22, s5x26, s5x32]
    (moreKids b5x6 (moreKids b5x22 (moreKids b5x26 (moreKids b5x32 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x46 : loses 6 s6x46 :=
  certify 5 s6x46 [s5x23, s5x27, s5x31]
    (moreKids b5x23 (moreKids b5x27 (moreKids b5x31 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x47 : loses 6 s6x47 :=
  certify 5 s6x47 [s5x7, s5x24, s5x28, s5x32]
    (moreKids b5x7 (moreKids b5x24 (moreKids b5x28 (moreKids b5x32 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x48 : loses 6 s6x48 :=
  certify 5 s6x48 [s5x16, s5x20, s5x33, s5x34]
    (moreKids b5x16 (moreKids b5x20 (moreKids b5x33 (moreKids b5x34 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x49 : loses 6 s6x49 :=
  certify 5 s6x49 [s5x8, s5x22, s5x34, s5x35]
    (moreKids b5x8 (moreKids b5x22 (moreKids b5x34 (moreKids b5x35 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x50 : loses 6 s6x50 :=
  certify 5 s6x50 [s5x33, s5x35, s5x36]
    (moreKids b5x33 (moreKids b5x35 (moreKids b5x36 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x51 : loses 6 s6x51 :=
  certify 5 s6x51 [s5x9, s5x24, s5x34, s5x36]
    (moreKids b5x9 (moreKids b5x24 (moreKids b5x34 (moreKids b5x36 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x52 : loses 6 s6x52 :=
  certify 5 s6x52 [s5x26, s5x34, s5x37]
    (moreKids b5x26 (moreKids b5x34 (moreKids b5x37 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x53 : loses 6 s6x53 :=
  certify 5 s6x53 [s5x33, s5x37, s5x38]
    (moreKids b5x33 (moreKids b5x37 (moreKids b5x38 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x54 : loses 6 s6x54 :=
  certify 5 s6x54 [s5x28, s5x34, s5x38]
    (moreKids b5x28 (moreKids b5x34 (moreKids b5x38 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x55 : loses 6 s6x55 :=
  certify 5 s6x55 [s5x30, s5x34, s5x39]
    (moreKids b5x30 (moreKids b5x34 (moreKids b5x39 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x56 : loses 6 s6x56 :=
  certify 5 s6x56 [s5x35, s5x38, s5x39]
    (moreKids b5x35 (moreKids b5x38 (moreKids b5x39 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x57 : loses 6 s6x57 :=
  certify 5 s6x57 [s5x33, s5x39, s5x40]
    (moreKids b5x33 (moreKids b5x39 (moreKids b5x40 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x58 : loses 6 s6x58 :=
  certify 5 s6x58 [s5x32, s5x34, s5x40]
    (moreKids b5x32 (moreKids b5x34 (moreKids b5x40 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x59 : loses 6 s6x59 :=
  certify 5 s6x59 [s5x35, s5x37, s5x40]
    (moreKids b5x35 (moreKids b5x37 (moreKids b5x40 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x60 : loses 6 s6x60 :=
  certify 5 s6x60 [s5x36, s5x38, s5x40]
    (moreKids b5x36 (moreKids b5x38 (moreKids b5x40 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x61 : loses 6 s6x61 :=
  certify 5 s6x61 [s5x33, s5x41, s5x42]
    (moreKids b5x33 (moreKids b5x41 (moreKids b5x42 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x62 : loses 6 s6x62 :=
  certify 5 s6x62 [s5x18, s5x42, s5x43]
    (moreKids b5x18 (moreKids b5x42 (moreKids b5x43 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x63 : loses 6 s6x63 :=
  certify 5 s6x63 [s5x19, s5x34, s5x41, s5x43, s5x44]
    (moreKids b5x19 (moreKids b5x34 (moreKids b5x41 (moreKids b5x43 (moreKids b5x44 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x64 : loses 6 s6x64 :=
  certify 5 s6x64 [s5x17, s5x20, s5x42, s5x44]
    (moreKids b5x17 (moreKids b5x20 (moreKids b5x42 (moreKids b5x44 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x65 : loses 6 s6x65 :=
  certify 5 s6x65 [s5x35, s5x41, s5x45]
    (moreKids b5x35 (moreKids b5x41 (moreKids b5x45 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x66 : loses 6 s6x66 :=
  certify 5 s6x66 [s5x21, s5x43, s5x45]
    (moreKids b5x21 (moreKids b5x43 (moreKids b5x45 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x67 : loses 6 s6x67 :=
  certify 5 s6x67 [s5x10, s5x22, s5x44, s5x45]
    (moreKids b5x10 (moreKids b5x22 (moreKids b5x44 (moreKids b5x45 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x68 : loses 6 s6x68 :=
  certify 5 s6x68 [s5x36, s5x41, s5x46]
    (moreKids b5x36 (moreKids b5x41 (moreKids b5x46 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x69 : loses 6 s6x69 :=
  certify 5 s6x69 [s5x42, s5x45, s5x46]
    (moreKids b5x42 (moreKids b5x45 (moreKids b5x46 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x70 : loses 6 s6x70 :=
  certify 5 s6x70 [s5x23, s5x43, s5x46]
    (moreKids b5x23 (moreKids b5x43 (moreKids b5x46 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x71 : loses 6 s6x71 :=
  certify 5 s6x71 [s5x0, s5x11, s5x24, s5x44, s5x46, s5x47]
    (moreKids b5x0 (moreKids b5x11 (moreKids b5x24 (moreKids b5x44 (moreKids b5x46 (moreKids b5x47 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x72 : loses 6 s6x72 :=
  certify 5 s6x72 [s5x37, s5x41, s5x48]
    (moreKids b5x37 (moreKids b5x41 (moreKids b5x48 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x73 : loses 6 s6x73 :=
  certify 5 s6x73 [s5x25, s5x43, s5x48]
    (moreKids b5x25 (moreKids b5x43 (moreKids b5x48 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x74 : loses 6 s6x74 :=
  certify 5 s6x74 [s5x26, s5x44, s5x48]
    (moreKids b5x26 (moreKids b5x44 (moreKids b5x48 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x75 : loses 6 s6x75 :=
  certify 5 s6x75 [s5x38, s5x41, s5x49]
    (moreKids b5x38 (moreKids b5x41 (moreKids b5x49 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x76 : loses 6 s6x76 :=
  certify 5 s6x76 [s5x42, s5x48, s5x49]
    (moreKids b5x42 (moreKids b5x48 (moreKids b5x49 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x77 : loses 6 s6x77 :=
  certify 5 s6x77 [s5x27, s5x43, s5x49]
    (moreKids b5x27 (moreKids b5x43 (moreKids b5x49 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x78 : loses 6 s6x78 :=
  certify 5 s6x78 [s5x28, s5x44, s5x49]
    (moreKids b5x28 (moreKids b5x44 (moreKids b5x49 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x79 : loses 6 s6x79 :=
  certify 5 s6x79 [s5x39, s5x41, s5x50]
    (moreKids b5x39 (moreKids b5x41 (moreKids b5x50 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x80 : loses 6 s6x80 :=
  certify 5 s6x80 [s5x29, s5x43, s5x50]
    (moreKids b5x29 (moreKids b5x43 (moreKids b5x50 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x81 : loses 6 s6x81 :=
  certify 5 s6x81 [s5x30, s5x44, s5x50]
    (moreKids b5x30 (moreKids b5x44 (moreKids b5x50 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x82 : loses 6 s6x82 :=
  certify 5 s6x82 [s5x45, s5x49, s5x50]
    (moreKids b5x45 (moreKids b5x49 (moreKids b5x50 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x83 : loses 6 s6x83 :=
  certify 5 s6x83 [s5x40, s5x41, s5x51]
    (moreKids b5x40 (moreKids b5x41 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x84 : loses 6 s6x84 :=
  certify 5 s6x84 [s5x42, s5x50, s5x51]
    (moreKids b5x42 (moreKids b5x50 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x85 : loses 6 s6x85 :=
  certify 5 s6x85 [s5x31, s5x43, s5x51]
    (moreKids b5x31 (moreKids b5x43 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x86 : loses 6 s6x86 :=
  certify 5 s6x86 [s5x32, s5x44, s5x51]
    (moreKids b5x32 (moreKids b5x44 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x87 : loses 6 s6x87 :=
  certify 5 s6x87 [s5x45, s5x48, s5x51]
    (moreKids b5x45 (moreKids b5x48 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x88 : loses 6 s6x88 :=
  certify 5 s6x88 [s5x46, s5x49, s5x51]
    (moreKids b5x46 (moreKids b5x49 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x89 : loses 6 s6x89 :=
  certify 5 s6x89 [s5x1, s5x47, s5x52]
    (moreKids b5x1 (moreKids b5x47 (moreKids b5x52 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1]
    (moreKids b6x0 (moreKids b6x1 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  certify 6 s7x1 [s6x0, s6x2]
    (moreKids b6x0 (moreKids b6x2 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  certify 6 s7x2 [s6x1, s6x2]
    (moreKids b6x1 (moreKids b6x2 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  certify 6 s7x3 [s6x3, s6x4, s6x5, s6x6, s6x7]
    (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  certify 6 s7x4 [s6x7, s6x8, s6x9, s6x10, s6x11]
    (moreKids b6x7 (moreKids b6x8 (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  certify 6 s7x5 [s6x3, s6x8, s6x12, s6x13, s6x14]
    (moreKids b6x3 (moreKids b6x8 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  certify 6 s7x6 [s6x4, s6x9, s6x12, s6x15]
    (moreKids b6x4 (moreKids b6x9 (moreKids b6x12 (moreKids b6x15 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  certify 6 s7x7 [s6x5, s6x10, s6x12, s6x16]
    (moreKids b6x5 (moreKids b6x10 (moreKids b6x12 (moreKids b6x16 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  certify 6 s7x8 [s6x6, s6x11, s6x13, s6x17]
    (moreKids b6x6 (moreKids b6x11 (moreKids b6x13 (moreKids b6x17 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  certify 6 s7x9 [s6x7, s6x14, s6x15, s6x16, s6x17]
    (moreKids b6x7 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  certify 6 s7x10 [s6x6, s6x18, s6x19, s6x20, s6x21]
    (moreKids b6x6 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  certify 6 s7x11 [s6x11, s6x21, s6x22, s6x23, s6x24]
    (moreKids b6x11 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  certify 6 s7x12 [s6x13, s6x18, s6x22, s6x25, s6x26]
    (moreKids b6x13 (moreKids b6x18 (moreKids b6x22 (moreKids b6x25 (moreKids b6x26 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  certify 6 s7x13 [s6x19, s6x23, s6x25, s6x27]
    (moreKids b6x19 (moreKids b6x23 (moreKids b6x25 (moreKids b6x27 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  certify 6 s7x14 [s6x20, s6x24, s6x25, s6x28]
    (moreKids b6x20 (moreKids b6x24 (moreKids b6x25 (moreKids b6x28 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  certify 6 s7x15 [s6x17, s6x21, s6x26, s6x27, s6x28]
    (moreKids b6x17 (moreKids b6x21 (moreKids b6x26 (moreKids b6x27 (moreKids b6x28 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  certify 6 s7x16 [s6x3, s6x18, s6x29, s6x30, s6x31, s6x32, s6x33]
    (moreKids b6x3 (moreKids b6x18 (moreKids b6x29 (moreKids b6x30 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  certify 6 s7x17 [s6x19, s6x29, s6x34, s6x35, s6x36, s6x37]
    (moreKids b6x19 (moreKids b6x29 (moreKids b6x34 (moreKids b6x35 (moreKids b6x36 (moreKids b6x37 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  certify 6 s7x18 [s6x4, s6x30, s6x36, s6x38, s6x39, s6x40]
    (moreKids b6x4 (moreKids b6x30 (moreKids b6x36 (moreKids b6x38 (moreKids b6x39 (moreKids b6x40 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  certify 6 s7x19 [s6x20, s6x29, s6x38, s6x41, s6x42, s6x43]
    (moreKids b6x20 (moreKids b6x29 (moreKids b6x38 (moreKids b6x41 (moreKids b6x42 (moreKids b6x43 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  certify 6 s7x20 [s6x5, s6x30, s6x34, s6x42, s6x44, s6x45]
    (moreKids b6x5 (moreKids b6x30 (moreKids b6x34 (moreKids b6x42 (moreKids b6x44 (moreKids b6x45 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  certify 6 s7x21 [s6x31, s6x35, s6x39, s6x41, s6x44, s6x46]
    (moreKids b6x31 (moreKids b6x35 (moreKids b6x39 (moreKids b6x41 (moreKids b6x44 (moreKids b6x46 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  certify 6 s7x22 [s6x6, s6x32, s6x36, s6x42, s6x46, s6x47]
    (moreKids b6x6 (moreKids b6x32 (moreKids b6x36 (moreKids b6x42 (moreKids b6x46 (moreKids b6x47 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  certify 6 s7x23 [s6x7, s6x21, s6x33, s6x37, s6x40, s6x43, s6x45, s6x47]
    (moreKids b6x7 (moreKids b6x21 (moreKids b6x33 (moreKids b6x37 (moreKids b6x40 (moreKids b6x43 (moreKids b6x45 (moreKids b6x47 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  certify 6 s7x24 [s6x8, s6x22, s6x33, s6x48, s6x49, s6x50, s6x51]
    (moreKids b6x8 (moreKids b6x22 (moreKids b6x33 (moreKids b6x48 (moreKids b6x49 (moreKids b6x50 (moreKids b6x51 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  certify 6 s7x25 [s6x23, s6x37, s6x48, s6x52, s6x53, s6x54]
    (moreKids b6x23 (moreKids b6x37 (moreKids b6x48 (moreKids b6x52 (moreKids b6x53 (moreKids b6x54 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  certify 6 s7x26 [s6x9, s6x40, s6x49, s6x54, s6x55, s6x56]
    (moreKids b6x9 (moreKids b6x40 (moreKids b6x49 (moreKids b6x54 (moreKids b6x55 (moreKids b6x56 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  certify 6 s7x27 [s6x24, s6x43, s6x48, s6x55, s6x57, s6x58]
    (moreKids b6x24 (moreKids b6x43 (moreKids b6x48 (moreKids b6x55 (moreKids b6x57 (moreKids b6x58 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  certify 6 s7x28 [s6x10, s6x45, s6x49, s6x52, s6x58, s6x59]
    (moreKids b6x10 (moreKids b6x45 (moreKids b6x49 (moreKids b6x52 (moreKids b6x58 (moreKids b6x59 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  certify 6 s7x29 [s6x50, s6x53, s6x56, s6x57, s6x59, s6x60]
    (moreKids b6x50 (moreKids b6x53 (moreKids b6x56 (moreKids b6x57 (moreKids b6x59 (moreKids b6x60 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  certify 6 s7x30 [s6x11, s6x47, s6x51, s6x54, s6x58, s6x60]
    (moreKids b6x11 (moreKids b6x47 (moreKids b6x51 (moreKids b6x54 (moreKids b6x58 (moreKids b6x60 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  certify 6 s7x31 [s6x25, s6x29, s6x48, s6x61, s6x62, s6x63, s6x64]
    (moreKids b6x25 (moreKids b6x29 (moreKids b6x48 (moreKids b6x61 (moreKids b6x62 (moreKids b6x63 (moreKids b6x64 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  certify 6 s7x32 [s6x12, s6x30, s6x49, s6x63, s6x65, s6x66, s6x67]
    (moreKids b6x12 (moreKids b6x30 (moreKids b6x49 (moreKids b6x63 (moreKids b6x65 (moreKids b6x66 (moreKids b6x67 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  certify 6 s7x33 [s6x50, s6x61, s6x65, s6x68, s6x69]
    (moreKids b6x50 (moreKids b6x61 (moreKids b6x65 (moreKids b6x68 (moreKids b6x69 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  certify 6 s7x34 [s6x31, s6x62, s6x66, s6x69, s6x70]
    (moreKids b6x31 (moreKids b6x62 (moreKids b6x66 (moreKids b6x69 (moreKids b6x70 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  certify 6 s7x35 [s6x0, s6x13, s6x32, s6x51, s6x63, s6x68, s6x70, s6x71]
    (moreKids b6x0 (moreKids b6x13 (moreKids b6x32 (moreKids b6x51 (moreKids b6x63 (moreKids b6x68 (moreKids b6x70 (moreKids b6x71 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  certify 6 s7x36 [s6x1, s6x14, s6x26, s6x33, s6x64, s6x67, s6x69, s6x71]
    (moreKids b6x1 (moreKids b6x14 (moreKids b6x26 (moreKids b6x33 (moreKids b6x64 (moreKids b6x67 (moreKids b6x69 (moreKids b6x71 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  certify 6 s7x37 [s6x34, s6x52, s6x63, s6x72, s6x73, s6x74]
    (moreKids b6x34 (moreKids b6x52 (moreKids b6x63 (moreKids b6x72 (moreKids b6x73 (moreKids b6x74 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  certify 6 s7x38 [s6x53, s6x61, s6x72, s6x75, s6x76]
    (moreKids b6x53 (moreKids b6x61 (moreKids b6x72 (moreKids b6x75 (moreKids b6x76 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x39 : loses 7 s7x39 :=
  certify 6 s7x39 [s6x35, s6x62, s6x73, s6x76, s6x77]
    (moreKids b6x35 (moreKids b6x62 (moreKids b6x73 (moreKids b6x76 (moreKids b6x77 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x40 : loses 7 s7x40 :=
  certify 6 s7x40 [s6x36, s6x54, s6x63, s6x75, s6x77, s6x78]
    (moreKids b6x36 (moreKids b6x54 (moreKids b6x63 (moreKids b6x75 (moreKids b6x77 (moreKids b6x78 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x41 : loses 7 s7x41 :=
  certify 6 s7x41 [s6x27, s6x37, s6x64, s6x74, s6x76, s6x78]
    (moreKids b6x27 (moreKids b6x37 (moreKids b6x64 (moreKids b6x74 (moreKids b6x76 (moreKids b6x78 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x42 : loses 7 s7x42 :=
  certify 6 s7x42 [s6x38, s6x55, s6x63, s6x79, s6x80, s6x81]
    (moreKids b6x38 (moreKids b6x55 (moreKids b6x63 (moreKids b6x79 (moreKids b6x80 (moreKids b6x81 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x43 : loses 7 s7x43 :=
  certify 6 s7x43 [s6x56, s6x65, s6x75, s6x79, s6x82]
    (moreKids b6x56 (moreKids b6x65 (moreKids b6x75 (moreKids b6x79 (moreKids b6x82 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x44 : loses 7 s7x44 :=
  certify 6 s7x44 [s6x39, s6x66, s6x77, s6x80, s6x82]
    (moreKids b6x39 (moreKids b6x66 (moreKids b6x77 (moreKids b6x80 (moreKids b6x82 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x45 : loses 7 s7x45 :=
  certify 6 s7x45 [s6x15, s6x40, s6x67, s6x78, s6x81, s6x82]
    (moreKids b6x15 (moreKids b6x40 (moreKids b6x67 (moreKids b6x78 (moreKids b6x81 (moreKids b6x82 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x46 : loses 7 s7x46 :=
  certify 6 s7x46 [s6x57, s6x61, s6x79, s6x83, s6x84]
    (moreKids b6x57 (moreKids b6x61 (moreKids b6x79 (moreKids b6x83 (moreKids b6x84 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x47 : loses 7 s7x47 :=
  certify 6 s7x47 [s6x41, s6x62, s6x80, s6x84, s6x85]
    (moreKids b6x41 (moreKids b6x62 (moreKids b6x80 (moreKids b6x84 (moreKids b6x85 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x48 : loses 7 s7x48 :=
  certify 6 s7x48 [s6x42, s6x58, s6x63, s6x83, s6x85, s6x86]
    (moreKids b6x42 (moreKids b6x58 (moreKids b6x63 (moreKids b6x83 (moreKids b6x85 (moreKids b6x86 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x49 : loses 7 s7x49 :=
  certify 6 s7x49 [s6x28, s6x43, s6x64, s6x81, s6x84, s6x86]
    (moreKids b6x28 (moreKids b6x43 (moreKids b6x64 (moreKids b6x81 (moreKids b6x84 (moreKids b6x86 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x50 : loses 7 s7x50 :=
  certify 6 s7x50 [s6x59, s6x65, s6x72, s6x83, s6x87]
    (moreKids b6x59 (moreKids b6x65 (moreKids b6x72 (moreKids b6x83 (moreKids b6x87 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x51 : loses 7 s7x51 :=
  certify 6 s7x51 [s6x44, s6x66, s6x73, s6x85, s6x87]
    (moreKids b6x44 (moreKids b6x66 (moreKids b6x73 (moreKids b6x85 (moreKids b6x87 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x52 : loses 7 s7x52 :=
  certify 6 s7x52 [s6x16, s6x45, s6x67, s6x74, s6x86, s6x87]
    (moreKids b6x16 (moreKids b6x45 (moreKids b6x67 (moreKids b6x74 (moreKids b6x86 (moreKids b6x87 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x53 : loses 7 s7x53 :=
  certify 6 s7x53 [s6x60, s6x68, s6x75, s6x83, s6x88]
    (moreKids b6x60 (moreKids b6x68 (moreKids b6x75 (moreKids b6x83 (moreKids b6x88 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x54 : loses 7 s7x54 :=
  certify 6 s7x54 [s6x69, s6x76, s6x82, s6x84, s6x87, s6x88]
    (moreKids b6x69 (moreKids b6x76 (moreKids b6x82 (moreKids b6x84 (moreKids b6x87 (moreKids b6x88 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x55 : loses 7 s7x55 :=
  certify 6 s7x55 [s6x46, s6x70, s6x77, s6x85, s6x88]
    (moreKids b6x46 (moreKids b6x70 (moreKids b6x77 (moreKids b6x85 (moreKids b6x88 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x56 : loses 7 s7x56 :=
  certify 6 s7x56 [s6x2, s6x17, s6x47, s6x71, s6x78, s6x86, s6x88, s6x89]
    (moreKids b6x2 (moreKids b6x17 (moreKids b6x47 (moreKids b6x71 (moreKids b6x78 (moreKids b6x86 (moreKids b6x88 (moreKids b6x89 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (noKids 7))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9]
    (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x2 : loses 8 s8x2 :=
  certify 7 s8x2 [s7x8, s7x10, s7x11, s7x12, s7x13, s7x14, s7x15]
    (moreKids b7x8 (moreKids b7x10 (moreKids b7x11 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x3 : loses 8 s8x3 :=
  certify 7 s8x3 [s7x3, s7x10, s7x16, s7x17, s7x18, s7x19, s7x20, s7x21, s7x22, s7x23]
    (moreKids b7x3 (moreKids b7x10 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (moreKids b7x23 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x4 : loses 8 s8x4 :=
  certify 7 s8x4 [s7x4, s7x11, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28, s7x29, s7x30]
    (moreKids b7x4 (moreKids b7x11 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (moreKids b7x29 (moreKids b7x30 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x5 : loses 8 s8x5 :=
  certify 7 s8x5 [s7x0, s7x5, s7x12, s7x16, s7x24, s7x31, s7x32, s7x33, s7x34, s7x35, s7x36]
    (moreKids b7x0 (moreKids b7x5 (moreKids b7x12 (moreKids b7x16 (moreKids b7x24 (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x6 : loses 8 s8x6 :=
  certify 7 s8x6 [s7x13, s7x17, s7x25, s7x31, s7x37, s7x38, s7x39, s7x40, s7x41]
    (moreKids b7x13 (moreKids b7x17 (moreKids b7x25 (moreKids b7x31 (moreKids b7x37 (moreKids b7x38 (moreKids b7x39 (moreKids b7x40 (moreKids b7x41 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x7 : loses 8 s8x7 :=
  certify 7 s8x7 [s7x6, s7x18, s7x26, s7x32, s7x40, s7x42, s7x43, s7x44, s7x45]
    (moreKids b7x6 (moreKids b7x18 (moreKids b7x26 (moreKids b7x32 (moreKids b7x40 (moreKids b7x42 (moreKids b7x43 (moreKids b7x44 (moreKids b7x45 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x8 : loses 8 s8x8 :=
  certify 7 s8x8 [s7x14, s7x19, s7x27, s7x31, s7x42, s7x46, s7x47, s7x48, s7x49]
    (moreKids b7x14 (moreKids b7x19 (moreKids b7x27 (moreKids b7x31 (moreKids b7x42 (moreKids b7x46 (moreKids b7x47 (moreKids b7x48 (moreKids b7x49 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x9 : loses 8 s8x9 :=
  certify 7 s8x9 [s7x7, s7x20, s7x28, s7x32, s7x37, s7x48, s7x50, s7x51, s7x52]
    (moreKids b7x7 (moreKids b7x20 (moreKids b7x28 (moreKids b7x32 (moreKids b7x37 (moreKids b7x48 (moreKids b7x50 (moreKids b7x51 (moreKids b7x52 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x10 : loses 8 s8x10 :=
  certify 7 s8x10 [s7x29, s7x33, s7x38, s7x43, s7x46, s7x50, s7x53, s7x54]
    (moreKids b7x29 (moreKids b7x33 (moreKids b7x38 (moreKids b7x43 (moreKids b7x46 (moreKids b7x50 (moreKids b7x53 (moreKids b7x54 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x11 : loses 8 s8x11 :=
  certify 7 s8x11 [s7x21, s7x34, s7x39, s7x44, s7x47, s7x51, s7x54, s7x55]
    (moreKids b7x21 (moreKids b7x34 (moreKids b7x39 (moreKids b7x44 (moreKids b7x47 (moreKids b7x51 (moreKids b7x54 (moreKids b7x55 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x12 : loses 8 s8x12 :=
  certify 7 s8x12 [s7x1, s7x8, s7x22, s7x30, s7x35, s7x40, s7x48, s7x53, s7x55, s7x56]
    (moreKids b7x1 (moreKids b7x8 (moreKids b7x22 (moreKids b7x30 (moreKids b7x35 (moreKids b7x40 (moreKids b7x48 (moreKids b7x53 (moreKids b7x55 (moreKids b7x56 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x13 : loses 8 s8x13 :=
  certify 7 s8x13 [s7x2, s7x9, s7x15, s7x23, s7x36, s7x41, s7x45, s7x49, s7x52, s7x54, s7x56]
    (moreKids b7x2 (moreKids b7x9 (moreKids b7x15 (moreKids b7x23 (moreKids b7x36 (moreKids b7x41 (moreKids b7x45 (moreKids b7x49 (moreKids b7x52 (moreKids b7x54 (moreKids b7x56 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9x0 : loses 9 s9x0 :=
  certify 8 s9x0 [s8x0, s8x1, s8x2, s8x3, s8x4, s8x5, s8x6, s8x7, s8x8, s8x9, s8x10, s8x11, s8x12, s8x13]
    (moreKids b8x0 (moreKids b8x1 (moreKids b8x2 (moreKids b8x3 (moreKids b8x4 (moreKids b8x5 (moreKids b8x6 (moreKids b8x7 (moreKids b8x8 (moreKids b8x9 (moreKids b8x10 (moreKids b8x11 (moreKids b8x12 (moreKids b8x13 (noKids 8)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size1865337

namespace Size1865337
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 6) => (1865337 : ℕ).testBit (6*u.val+v.val)) C) :=
  initialLoss [s9x0]
    (moreKids b9x0 (noKids 9))
    (by decide +kernel)


end Size1865337

end PEqualNP.Outside.L_meta_100269

theorem PEqualNP.Outside.L_meta_100269 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1865337 : ℕ).testBit (6 * u.val + v.val)) 9)) :=
  PEqualNP.Outside.L_meta_100269.Size1865337.lower
