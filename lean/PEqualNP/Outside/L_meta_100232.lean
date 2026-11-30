import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100232

namespace Size40309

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

abbrev W := BitVec 200

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 100 := ((x >>> 100) &&& ~~~x).setWidth 100

def cuts (ws : List W) : BitVec 100 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 100) ++ (0 : BitVec 100)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x3fffffff00c0300c0300c0300c0300c03, 0xfffffffc00000000300c0300c0300c0300c0300c, 0x3fffffff0000000000000000c0300c0300c0300c0300c030, 0xffc0000000000000000000000f03c0f03c0f03c0f03c0f03c0, 0xffc00003ff00000ffc00003ff0000000000000000000000000, 0xffc00003ff00000000001044110441104411044110441, 0x3ff000000000000000ffc002108421084210842108421084, 0xffc0000000000004491244912449124491244912, 0x3ff000008a2288a2288a2288a2288a228]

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

def differs (i : Fin 100) (w : W) : Prop :=
  w.getLsbD (100 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 100) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 100 + i.val < 200 := by omega
  have h₂ : i.val < 200 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (100 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (100 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 100, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 100) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 200 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 100)[j]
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
  z == 0 || z == BitVec.allOnes 200 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 200) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 200) :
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
    · exact ⟨BitVec.allOnes 200, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 200 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 200 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 200 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 200 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 200) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 200 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u : Fin 4) (v : Fin 5) : Bool := (40309 : ℕ).testBit (5*u.val + v.val)
def posL : List (Fin 4 × Fin 5) := [(0, 0), (0, 2), (0, 4), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0)]
def negL : List (Fin 4 × Fin 5) := [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]
def samp (k : Fin 200) : Fin 4 × Fin 5 :=
  if k.val < 100 then negL.getD (k.val % 10) (0,0) else posL.getD ((k.val-100)/10) (0,0)
theorem input_rows : ∀ k : Fin 200,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 200, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 200) :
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

end Size40309

namespace Size40309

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

end Size40309

namespace Size40309

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 8 w)
    (hcov : inputs.sublists.all (fun w => decide (9 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧
      PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 5) => (40309 : ℕ).testBit (5 * u.val + v.val)) C) := by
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
  have hlive : live basicOps goal 8 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (9 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end Size40309

namespace Size40309
def w16 : W := 0x3ff000000000000000000000000000000
def w20 : W := 0x3ffffc000000000000000000000000000
def w31 : W := 0x3fffffff00c0300c0300c0300c0300c03
def w256 : W := 0xffc0000000000000000000000000000000000000
def w276 : W := 0xffc00003ffffc000000000000000000000000000
def w287 : W := 0xffc00003fffffff00c0300c0300c0300c0300c03
def w320 : W := 0xfffff00000000000000000000000000000000000
def w336 : W := 0xfffff003ff000000000000000000000000000000
def w992 : W := 0xfffffffc00000000300c0300c0300c0300c0300c
def w1008 : W := 0xffffffffff000000300c0300c0300c0300c0300c
def w31744 : W := 0x3fffffff0000000000000000c0300c0300c0300c0300c030
def w31760 : W := 0x3fffffff00000003ff000000c0300c0300c0300c0300c030
def w32000 : W := 0x3fffffffffc0000000000000c0300c0300c0300c0300c030
def w33825 : W := 0xffc00003ff00000ffc00003ff0000000000000000000000000
def w33841 : W := 0xffc00003ff00000fffff003ff0000000000000000000000000
def w33845 : W := 0xffc00003ff00000ffffffffff0000000000000000000000000
def w33855 : W := 0xffc00003ff00000ffffffffff00c0300c0300c0300c0300c03
def w34081 : W := 0xffc00003ffffc00ffc00003ff0000000000000000000000000
def w34145 : W := 0xffc00003fffffffffc00003ff0000000000000000000000000
def w34785 : W := 0xffc00003fffffffffc00003ff0300c0300c0300c0300c0300c
def w64545 : W := 0xffffffffff00000ffc00003ff0c0300c0300c0300c0300c030
def w67650 : W := 0xffc00003ff00000000001044110441104411044110441
def w67679 : W := 0xffc00003ff003fffffff10c4310c4310c4310c4310c43
def w67906 : W := 0xffc00fffff00000000001044110441104411044110441
def w67935 : W := 0xffc00fffff003fffffff10c4310c4310c4310c4310c43
def w101475 : W := 0xffc00fffff003ffffc00003ff1044110441104411044110441
def w101503 : W := 0xffc00fffff003ffffffffffff10c4310c4310c4310c4310c43
def w135300 : W := 0x3ff000000000000000ffc002108421084210842108421084
def w135316 : W := 0x3ff0000000000003ffffc002108421084210842108421084
def w136164 : W := 0x3ff00000fffffffc00ffc002308c2308c2308c2308c2308c
def w136180 : W := 0x3ff00000ffffffffffffc002308c2308c2308c2308c2308c
def w169125 : W := 0xfffff003ff00000ffc00fffff2108421084210842108421084
def w169957 : W := 0xfffff003fffffffffc00fffff2308c2308c2308c2308c2308c
def w270600 : W := 0xffc0000000000004491244912449124491244912
def w270623 : W := 0xffc00003fffffff44d1344d1344d1344d1344d13
def w294152 : W := 0x3fffffffffc0000000000004c9324c9324c9324c9324c932
def w304425 : W := 0xffc00003ffffc00ffc00003ff4491244912449124491244912
def w304447 : W := 0xffc00003ffffc00ffffffffff44d1344d1344d1344d1344d13
def w326953 : W := 0xffffffffffffc00ffc00003ff4c9324c9324c9324c9324c932
def w338250 : W := 0xffc00fffff000000000054d5354d5354d5354d5354d53
def w338271 : W := 0xffc00fffff003fffffff54d5354d5354d5354d5354d53
def w541200 : W := 0x3ff000008a2288a2288a2288a2288a228
def w541680 : W := 0xffffffffff000008b22c8b22c8b22c8b22c8b22c
def w556560 : W := 0x3fffffff00000003ff000008e2388e2388e2388e2388e238
def w575025 : W := 0xffc00003ff00000fffff003ff8a2288a2288a2288a2288a228
def w575473 : W := 0xffc00003ffffffffffff003ff8b22c8b22c8b22c8b22c8b22c
def w589361 : W := 0xffffffffff00000fffff003ff8e2388e2388e2388e2388e238
def w676500 : W := 0x3ff0000000000003ffffc00ab2acab2acab2acab2acab2ac
def w676852 : W := 0x3ff00000ffffffffffffc00ab2acab2acab2acab2acab2ac
def w1015808 : W := 0xffc0000000000000000000000f03c0f03c0f03c0f03c0f03c0
def w1017922 : W := 0xffc00ffc00003ff0000000000f07c1f07c1f07c1f07c1f07c1
def w1020036 : W := 0xfffff000000000000000ffc00f13c4f13c4f13c4f13c4f13c4
def w1024264 : W := 0xffc0000000ffc000000000000f4bd2f4bd2f4bd2f4bd2f4bd2
def w1032720 : W := 0xffc000000000000003ff00000fa3e8fa3e8fa3e8fa3e8fa3e8
def s4x0 : List W := [w270623, w67650, w136180, w31744, w33825]
def s4x1 : List W := [w270600, w67679, w136180, w31744, w33825]
def s4x2 : List W := [w31, w67650, w136180, w294152, w33825]
def s4x3 : List W := [w270600, w67679, w136164, w31760, w33825]
def s4x4 : List W := [w270623, w67650, w136164, w31744, w33841]
def s4x5 : List W := [w270600, w67679, w136164, w31744, w33841]
def s4x6 : List W := [w31, w67650, w136164, w294152, w33841]
def s4x7 : List W := [w67650, w135300, w31744, w304447, w575473]
def s4x8 : List W := [w541680, w67650, w31744, w304447, w169125]
def s4x9 : List W := [w270623, w135300, w31744, w575473, w101475]
def s4x10 : List W := [w270623, w541680, w31744, w101475, w169125]
def s4x11 : List W := [w270623, w541680, w135300, w101475, w64545]
def s4x12 : List W := [w270623, w541680, w67650, w169125, w64545]
def s4x13 : List W := [w541680, w67935, w135300, w31744, w33825]
def s4x14 : List W := [w541680, w67679, w135300, w31744, w34081]
def s4x15 : List W := [w336, w67679, w135300, w31744, w33825]
def s4x16 : List W := [w67679, w135300, w31744, w304425, w575473]
def s4x17 : List W := [w541680, w67679, w31744, w304425, w169125]
def s4x18 : List W := [w270600, w135300, w31744, w575473, w101503]
def s4x19 : List W := [w270600, w541680, w31744, w101503, w169125]
def s4x20 : List W := [w270600, w541680, w135300, w101503, w64545]
def s4x21 : List W := [w270600, w541680, w67679, w169125, w64545]
def s4x22 : List W := [w992, w67650, w135300, w294152, w33845]
def s4x23 : List W := [w270600, w67650, w136164, w31744, w33845]
def s4x24 : List W := [w20, w67650, w136164, w294152, w33825]
def s4x25 : List W := [w992, w67935, w135300, w556560, w33825]
def s4x26 : List W := [w992, w67679, w135300, w556560, w34081]
def s4x27 : List W := [w320, w67679, w135300, w556560, w33825]
def s4x28 : List W := [w67679, w135300, w556560, w304425, w34785]
def s4x29 : List W := [w992, w67679, w556560, w304425, w169125]
def s4x30 : List W := [w270600, w135300, w556560, w34785, w101503]
def s4x31 : List W := [w270600, w992, w556560, w101503, w169125]
def s4x32 : List W := [w270600, w992, w135300, w101503, w589361]
def s4x33 : List W := [w270600, w992, w67679, w169125, w589361]
def s4x34 : List W := [w31, w67650, w135300, w556560, w34145]
def s4x35 : List W := [w67679, w136164, w556560, w294152, w33825]
def s4x36 : List W := [w67650, w136164, w31744, w575025, w304447]
def s4x37 : List W := [w270623, w136164, w31744, w575025, w101475]
def s4x38 : List W := [w67679, w136164, w31744, w575025, w304425]
def s4x39 : List W := [w270600, w136164, w31744, w575025, w101503]
def s4x40 : List W := [w67650, w136164, w294152, w575025, w33855]
def s4x41 : List W := [w31, w136164, w294152, w575025, w101475]
def s4x42 : List W := [w541200, w67650, w31744, w304447, w169957]
def s4x43 : List W := [w276, w67650, w136164, w31744, w33825]
def s4x44 : List W := [w541200, w270623, w31744, w101475, w169957]
def s4x45 : List W := [w541200, w270623, w136164, w101475, w64545]
def s4x46 : List W := [w541200, w270623, w67650, w169957, w64545]
def s4x47 : List W := [w541200, w67935, w136164, w31744, w33825]
def s4x48 : List W := [w541200, w67679, w136164, w32000, w33825]
def s4x49 : List W := [w541200, w67679, w136164, w31744, w34081]
def s4x50 : List W := [w541200, w67679, w135300, w31744, w34145]
def s4x51 : List W := [w541200, w67679, w31744, w304425, w169957]
def s4x52 : List W := [w541200, w270600, w31744, w101503, w169957]
def s4x53 : List W := [w541200, w270600, w136164, w101503, w64545]
def s4x54 : List W := [w541200, w270600, w67679, w169957, w64545]
def s4x55 : List W := [w541200, w67650, w294152, w33855, w169957]
def s4x56 : List W := [w541200, w31, w294152, w101475, w169957]
def s4x57 : List W := [w541200, w31, w136164, w101475, w326953]
def s4x58 : List W := [w541200, w31, w67650, w169957, w326953]
def s5x0 : List W := [w270623, w1008, w67650, w135300, w31744, w33825]
def s5x1 : List W := [w270600, w1008, w67679, w135300, w31744, w33825]
def s5x2 : List W := [w31, w1008, w67650, w135300, w294152, w33825]
def s5x3 : List W := [w31, w270600, w67650, w136180, w31744, w33825]
def s5x4 : List W := [w270623, w992, w67650, w135316, w31744, w33825]
def s5x5 : List W := [w270600, w992, w67679, w135316, w31744, w33825]
def s5x6 : List W := [w31, w992, w67650, w135316, w294152, w33825]
def s5x7 : List W := [w270600, w992, w67679, w135300, w31760, w33825]
def s5x8 : List W := [w31, w270600, w67650, w136164, w31760, w33825]
def s5x9 : List W := [w270623, w992, w67650, w135300, w31744, w33841]
def s5x10 : List W := [w270600, w992, w67679, w135300, w31744, w33841]
def s5x11 : List W := [w31, w992, w67650, w135300, w294152, w33841]
def s5x12 : List W := [w31, w270600, w67650, w136164, w31744, w33841]
def s5x13 : List W := [w16, w270623, w67650, w136164, w31744, w33825]
def s5x14 : List W := [w16, w270600, w67679, w136164, w31744, w33825]
def s5x15 : List W := [w16, w31, w67650, w136164, w294152, w33825]
def s5x16 : List W := [w541680, w67650, w338271, w135300, w31744, w33825]
def s5x17 : List W := [w541680, w67650, w135300, w31744, w33825, w304447]
def s5x18 : List W := [w270623, w67650, w135300, w676852, w31744, w33825]
def s5x19 : List W := [w270623, w67650, w135300, w31744, w33825, w575473]
def s5x20 : List W := [w270623, w541680, w135300, w31744, w33825, w101475]
def s5x21 : List W := [w270623, w541680, w67650, w31744, w33825, w169125]
def s5x22 : List W := [w270623, w541680, w67650, w135300, w33825, w64545]
def s5x23 : List W := [w270623, w541680, w67679, w135300, w31744, w33825]
def s5x24 : List W := [w270623, w541680, w67650, w135300, w294152, w33825]
def s5x25 : List W := [w256, w541680, w67679, w135300, w31744, w33825]
def s5x26 : List W := [w541680, w67679, w338271, w135300, w31744, w33825]
def s5x27 : List W := [w541680, w67679, w135300, w31744, w33825, w304425]
def s5x28 : List W := [w270600, w67679, w135300, w676852, w31744, w33825]
def s5x29 : List W := [w270600, w67679, w135300, w31744, w33825, w575473]
def s5x30 : List W := [w270600, w541680, w135300, w31744, w33825, w101503]
def s5x31 : List W := [w270600, w541680, w67679, w31744, w33825, w169125]
def s5x32 : List W := [w270600, w541680, w67679, w135300, w33825, w64545]
def s5x33 : List W := [w541680, w67679, w338250, w135300, w31744, w33825]
def s5x34 : List W := [w270600, w67650, w135300, w31744, w33855, w575473]
def s5x35 : List W := [w270600, w541680, w67650, w31744, w33855, w169125]
def s5x36 : List W := [w270600, w541680, w67650, w135300, w33855, w64545]
def s5x37 : List W := [w287, w541680, w67650, w135300, w31744, w33825]
def s5x38 : List W := [w31, w541680, w67906, w135300, w31744, w33825]
def s5x39 : List W := [w31, w541680, w67650, w135300, w31744, w34081]
def s5x40 : List W := [w31, w67650, w135300, w31744, w304425, w575473]
def s5x41 : List W := [w31, w541680, w135300, w31744, w304425, w101475]
def s5x42 : List W := [w31, w541680, w67650, w31744, w304425, w169125]
def s5x43 : List W := [w31, w270600, w135300, w31744, w575473, w101475]
def s5x44 : List W := [w31, w270600, w541680, w31744, w101475, w169125]
def s5x45 : List W := [w31, w270600, w541680, w135300, w101475, w64545]
def s5x46 : List W := [w31, w270600, w541680, w67650, w169125, w64545]
def s5x47 : List W := [w270623, w541680, w67650, w135300, w556560, w33825]
def s5x48 : List W := [w270600, w541680, w67679, w135300, w556560, w33825]
def s5x49 : List W := [w270623, w541680, w67650, w136164, w31744, w33825]
def s5x50 : List W := [w270600, w541680, w67679, w136164, w31744, w33825]
def s5x51 : List W := [w31, w541680, w67650, w136164, w294152, w33825]
def s5x52 : List W := [w270623, w67650, w676500, w136164, w31744, w33825]
def s5x53 : List W := [w270600, w67679, w676500, w136164, w31744, w33825]
def s5x54 : List W := [w270600, w992, w67650, w135300, w31744, w33845]
def s5x55 : List W := [w20, w992, w67650, w135300, w294152, w33825]
def s5x56 : List W := [w20, w270600, w67650, w136164, w31744, w33825]
def s5x57 : List W := [w31, w67650, w676500, w136164, w294152, w33825]
def s5x58 : List W := [w270623, w992, w67679, w135300, w556560, w33825]
def s5x59 : List W := [w256, w992, w67679, w135300, w556560, w33825]
def s5x60 : List W := [w992, w67679, w338271, w135300, w556560, w33825]
def s5x61 : List W := [w992, w67679, w135300, w556560, w33825, w304425]
def s5x62 : List W := [w270600, w67679, w135300, w136164, w556560, w33825]
def s5x63 : List W := [w270600, w67679, w135300, w556560, w33825, w34785]
def s5x64 : List W := [w270600, w992, w135300, w556560, w33825, w101503]
def s5x65 : List W := [w270600, w992, w67679, w556560, w33825, w169125]
def s5x66 : List W := [w270600, w992, w67679, w135300, w33825, w589361]
def s5x67 : List W := [w992, w67679, w338250, w135300, w556560, w33825]
def s5x68 : List W := [w270600, w67650, w135300, w556560, w33855, w34785]
def s5x69 : List W := [w270600, w992, w67650, w556560, w33855, w169125]
def s5x70 : List W := [w270600, w992, w67650, w135300, w33855, w589361]
def s5x71 : List W := [w287, w992, w67650, w135300, w556560, w33825]
def s5x72 : List W := [w31, w992, w67906, w135300, w556560, w33825]
def s5x73 : List W := [w31, w992, w67650, w135300, w556560, w34081]
def s5x74 : List W := [w31, w320, w67650, w135300, w556560, w33825]
def s5x75 : List W := [w31, w67650, w135300, w556560, w304425, w34785]
def s5x76 : List W := [w31, w992, w135300, w556560, w304425, w101475]
def s5x77 : List W := [w31, w992, w67650, w556560, w304425, w169125]
def s5x78 : List W := [w31, w270600, w135300, w556560, w34785, w101475]
def s5x79 : List W := [w31, w270600, w992, w556560, w101475, w169125]
def s5x80 : List W := [w31, w270600, w992, w135300, w101475, w589361]
def s5x81 : List W := [w31, w270600, w992, w67650, w169125, w589361]
def s5x82 : List W := [w992, w67679, w135300, w556560, w294152, w33825]
def s5x83 : List W := [w270600, w67679, w136164, w31744, w556560, w33825]
def s5x84 : List W := [w31, w67650, w136164, w556560, w294152, w33825]
def s5x85 : List W := [w992, w67650, w135300, w31744, w575025, w304447]
def s5x86 : List W := [w270623, w67650, w136164, w31744, w33825, w575025]
def s5x87 : List W := [w270623, w992, w135300, w31744, w575025, w101475]
def s5x88 : List W := [w270623, w992, w67650, w31744, w575025, w169125]
def s5x89 : List W := [w992, w67679, w135300, w31744, w575025, w304425]
def s5x90 : List W := [w270600, w67679, w136164, w31744, w33825, w575025]
def s5x91 : List W := [w270600, w992, w135300, w31744, w575025, w101503]
def s5x92 : List W := [w270600, w992, w67679, w31744, w575025, w169125]
def s5x93 : List W := [w992, w67650, w135300, w294152, w575025, w33855]
def s5x94 : List W := [w270600, w67650, w136164, w31744, w575025, w33855]
def s5x95 : List W := [w31, w67650, w136164, w294152, w33825, w575025]
def s5x96 : List W := [w31, w992, w135300, w294152, w575025, w101475]
def s5x97 : List W := [w31, w992, w67650, w294152, w575025, w169125]
def s5x98 : List W := [w31, w67650, w136164, w31744, w575025, w304425]
def s5x99 : List W := [w31, w270600, w136164, w31744, w575025, w101475]
def s5x100 : List W := [w541200, w67650, w338271, w136164, w31744, w33825]
def s5x101 : List W := [w541200, w67650, w136164, w31744, w33825, w304447]
def s5x102 : List W := [w541200, w67650, w135300, w31744, w304447, w34785]
def s5x103 : List W := [w541200, w992, w67650, w31744, w304447, w169125]
def s5x104 : List W := [w270623, w67650, w136164, w676852, w31744, w33825]
def s5x105 : List W := [w541200, w270623, w136164, w31744, w33825, w101475]
def s5x106 : List W := [w541200, w270623, w67650, w31744, w33825, w169957]
def s5x107 : List W := [w541200, w270623, w67650, w136164, w33825, w64545]
def s5x108 : List W := [w541200, w270623, w135300, w31744, w34785, w101475]
def s5x109 : List W := [w541200, w270623, w67650, w135300, w34785, w64545]
def s5x110 : List W := [w541200, w270623, w992, w31744, w101475, w169125]
def s5x111 : List W := [w541200, w270623, w992, w135300, w101475, w64545]
def s5x112 : List W := [w541200, w270623, w992, w67650, w169125, w64545]
def s5x113 : List W := [w541200, w270623, w67679, w136164, w31744, w33825]
def s5x114 : List W := [w541200, w270623, w67650, w136164, w294152, w33825]
def s5x115 : List W := [w541200, w992, w67935, w135300, w31744, w33825]
def s5x116 : List W := [w541200, w992, w67679, w135300, w32000, w33825]
def s5x117 : List W := [w541200, w992, w67679, w135300, w31744, w34081]
def s5x118 : List W := [w541200, w256, w67679, w136164, w31744, w33825]
def s5x119 : List W := [w541200, w320, w67679, w135300, w31744, w33825]
def s5x120 : List W := [w541200, w67679, w338271, w136164, w31744, w33825]
def s5x121 : List W := [w541200, w67679, w136164, w31744, w294152, w33825]
def s5x122 : List W := [w541200, w67679, w136164, w31744, w33825, w304425]
def s5x123 : List W := [w541200, w67679, w135300, w31744, w304425, w34785]
def s5x124 : List W := [w541200, w992, w67679, w31744, w304425, w169125]
def s5x125 : List W := [w270600, w67679, w136164, w676852, w31744, w33825]
def s5x126 : List W := [w541200, w270600, w136164, w31744, w33825, w101503]
def s5x127 : List W := [w541200, w270600, w67679, w31744, w33825, w169957]
def s5x128 : List W := [w541200, w270600, w67679, w136164, w33825, w64545]
def s5x129 : List W := [w541200, w270600, w135300, w31744, w34785, w101503]
def s5x130 : List W := [w541200, w270600, w67679, w135300, w34785, w64545]
def s5x131 : List W := [w541200, w270600, w992, w31744, w101503, w169125]
def s5x132 : List W := [w541200, w270600, w992, w135300, w101503, w64545]
def s5x133 : List W := [w541200, w270600, w992, w67679, w169125, w64545]
def s5x134 : List W := [w541200, w67679, w338250, w136164, w31744, w33825]
def s5x135 : List W := [w541200, w67650, w67679, w136164, w294152, w33825]
def s5x136 : List W := [w541200, w67650, w136164, w294152, w33825, w33855]
def s5x137 : List W := [w541200, w67650, w135300, w294152, w33855, w34785]
def s5x138 : List W := [w541200, w992, w67650, w294152, w33855, w169125]
def s5x139 : List W := [w541200, w270600, w67650, w31744, w33855, w169957]
def s5x140 : List W := [w541200, w270600, w67650, w136164, w33855, w64545]
def s5x141 : List W := [w541200, w287, w67650, w136164, w31744, w33825]
def s5x142 : List W := [w541200, w31, w67906, w136164, w31744, w33825]
def s5x143 : List W := [w541200, w31, w67650, w136164, w32000, w33825]
def s5x144 : List W := [w541200, w31, w67650, w136164, w31744, w34081]
def s5x145 : List W := [w541200, w31, w67650, w135300, w31744, w34145]
def s5x146 : List W := [w31, w67650, w136164, w676852, w294152, w33825]
def s5x147 : List W := [w541200, w31, w136164, w294152, w33825, w101475]
def s5x148 : List W := [w541200, w31, w67650, w294152, w33825, w169957]
def s5x149 : List W := [w541200, w31, w67650, w136164, w33825, w326953]
def s5x150 : List W := [w541200, w31, w135300, w294152, w34785, w101475]
def s5x151 : List W := [w541200, w31, w67650, w135300, w34785, w326953]
def s5x152 : List W := [w541200, w31, w992, w294152, w101475, w169125]
def s5x153 : List W := [w541200, w31, w992, w135300, w101475, w326953]
def s5x154 : List W := [w541200, w31, w992, w67650, w169125, w326953]
def s5x155 : List W := [w541200, w31, w136164, w31744, w304425, w101475]
def s5x156 : List W := [w541200, w31, w67650, w31744, w304425, w169957]
def s5x157 : List W := [w541200, w31, w270600, w31744, w101475, w169957]
def s5x158 : List W := [w541200, w31, w270600, w136164, w101475, w64545]
def s5x159 : List W := [w541200, w31, w270600, w67650, w169957, w64545]
def s5x160 : List W := [w992, w67679, w135300, w556560, w1024264, w33825]
def s5x161 : List W := [w31, w67650, w136164, w294152, w1032720, w33825]
def s6x0 : List W := [w31, w270600, w1008, w67650, w135300, w31744, w33825]
def s6x1 : List W := [w31, w270600, w992, w67650, w135316, w31744, w33825]
def s6x2 : List W := [w31, w270600, w992, w67650, w135300, w31760, w33825]
def s6x3 : List W := [w31, w270600, w992, w67650, w135300, w31744, w33841]
def s6x4 : List W := [w16, w270623, w992, w67650, w135300, w31744, w33825]
def s6x5 : List W := [w16, w270600, w992, w67679, w135300, w31744, w33825]
def s6x6 : List W := [w16, w31, w992, w67650, w135300, w294152, w33825]
def s6x7 : List W := [w16, w31, w270600, w67650, w136164, w31744, w33825]
def s6x8 : List W := [w270623, w541680, w67650, w135300, w31744, w33825]
def s6x9 : List W := [w31, w270623, w541680, w67650, w135300, w31744, w33825]
def s6x10 : List W := [w270600, w270623, w541680, w67650, w135300, w31744, w33825]
def s6x11 : List W := [w270600, w541680, w67679, w135300, w31744, w33825]
def s6x12 : List W := [w31, w270600, w541680, w67679, w135300, w31744, w33825]
def s6x13 : List W := [w270600, w541680, w67650, w67679, w135300, w31744, w33825]
def s6x14 : List W := [w270600, w541680, w67650, w135300, w31744, w33825, w33855]
def s6x15 : List W := [w31, w256, w541680, w67650, w135300, w31744, w33825]
def s6x16 : List W := [w31, w541680, w67650, w338250, w135300, w31744, w33825]
def s6x17 : List W := [w31, w270600, w541680, w67650, w135300, w294152, w33825]
def s6x18 : List W := [w31, w541680, w67650, w135300, w31744, w33825, w304425]
def s6x19 : List W := [w31, w270600, w67650, w135300, w676852, w31744, w33825]
def s6x20 : List W := [w31, w270600, w67650, w135300, w31744, w33825, w575473]
def s6x21 : List W := [w31, w270600, w541680, w135300, w31744, w33825, w101475]
def s6x22 : List W := [w31, w270600, w541680, w67650, w31744, w33825, w169125]
def s6x23 : List W := [w31, w270600, w541680, w67650, w135300, w33825, w64545]
def s6x24 : List W := [w31, w270600, w541680, w67650, w135300, w556560, w33825]
def s6x25 : List W := [w541200, w270623, w541680, w67650, w135300, w31744, w33825]
def s6x26 : List W := [w541200, w270600, w541680, w67679, w135300, w31744, w33825]
def s6x27 : List W := [w270623, w992, w541680, w67650, w135300, w31744, w33825]
def s6x28 : List W := [w270600, w992, w541680, w67679, w135300, w31744, w33825]
def s6x29 : List W := [w31, w992, w541680, w67650, w135300, w294152, w33825]
def s6x30 : List W := [w31, w270600, w541680, w67650, w136164, w31744, w33825]
def s6x31 : List W := [w270623, w992, w67650, w135300, w676500, w31744, w33825]
def s6x32 : List W := [w270600, w992, w67679, w135300, w676500, w31744, w33825]
def s6x33 : List W := [w20, w270600, w992, w67650, w135300, w31744, w33825]
def s6x34 : List W := [w31, w992, w67650, w135300, w676500, w294152, w33825]
def s6x35 : List W := [w31, w270600, w67650, w676500, w136164, w31744, w33825]
def s6x36 : List W := [w31, w270623, w992, w67650, w135300, w556560, w33825]
def s6x37 : List W := [w270600, w992, w67679, w135300, w556560, w33825]
def s6x38 : List W := [w31, w270600, w992, w67679, w135300, w556560, w33825]
def s6x39 : List W := [w270600, w992, w67650, w67679, w135300, w556560, w33825]
def s6x40 : List W := [w270600, w992, w67650, w135300, w556560, w33825, w33855]
def s6x41 : List W := [w31, w256, w992, w67650, w135300, w556560, w33825]
def s6x42 : List W := [w31, w992, w67650, w338250, w135300, w556560, w33825]
def s6x43 : List W := [w31, w992, w67650, w135300, w556560, w33825, w304425]
def s6x44 : List W := [w31, w270600, w67650, w135300, w136164, w556560, w33825]
def s6x45 : List W := [w31, w270600, w67650, w135300, w556560, w33825, w34785]
def s6x46 : List W := [w31, w270600, w992, w135300, w556560, w33825, w101475]
def s6x47 : List W := [w31, w270600, w992, w67650, w556560, w33825, w169125]
def s6x48 : List W := [w31, w270600, w992, w67650, w135300, w33825, w589361]
def s6x49 : List W := [w541200, w270623, w992, w67650, w135300, w556560, w33825]
def s6x50 : List W := [w541200, w270600, w992, w67679, w135300, w556560, w33825]
def s6x51 : List W := [w270600, w992, w67679, w135300, w31744, w556560, w33825]
def s6x52 : List W := [w31, w992, w67650, w135300, w556560, w294152, w33825]
def s6x53 : List W := [w31, w270600, w67650, w136164, w31744, w556560, w33825]
def s6x54 : List W := [w270623, w992, w67650, w135300, w31744, w33825, w575025]
def s6x55 : List W := [w270600, w992, w67679, w135300, w31744, w33825, w575025]
def s6x56 : List W := [w270600, w992, w67650, w135300, w31744, w575025, w33855]
def s6x57 : List W := [w31, w992, w67650, w135300, w294152, w33825, w575025]
def s6x58 : List W := [w31, w992, w67650, w135300, w31744, w575025, w304425]
def s6x59 : List W := [w31, w270600, w67650, w136164, w31744, w33825, w575025]
def s6x60 : List W := [w31, w270600, w992, w135300, w31744, w575025, w101475]
def s6x61 : List W := [w31, w270600, w992, w67650, w31744, w575025, w169125]
def s6x62 : List W := [w541200, w992, w67650, w338271, w135300, w31744, w33825]
def s6x63 : List W := [w541200, w992, w67650, w135300, w31744, w33825, w304447]
def s6x64 : List W := [w541200, w270623, w67650, w136164, w31744, w33825]
def s6x65 : List W := [w541200, w270623, w992, w67650, w136164, w31744, w33825]
def s6x66 : List W := [w541200, w270623, w67650, w135300, w136164, w31744, w33825]
def s6x67 : List W := [w541200, w270623, w67650, w135300, w31744, w33825, w34785]
def s6x68 : List W := [w541200, w270623, w992, w135300, w31744, w33825, w101475]
def s6x69 : List W := [w541200, w270623, w992, w67650, w31744, w33825, w169125]
def s6x70 : List W := [w541200, w270623, w992, w67650, w135300, w33825, w64545]
def s6x71 : List W := [w541200, w270623, w992, w67679, w135300, w31744, w33825]
def s6x72 : List W := [w541200, w31, w270623, w67650, w136164, w31744, w33825]
def s6x73 : List W := [w541200, w270623, w992, w67650, w135300, w294152, w33825]
def s6x74 : List W := [w541200, w270600, w270623, w67650, w136164, w31744, w33825]
def s6x75 : List W := [w541200, w256, w992, w67679, w135300, w31744, w33825]
def s6x76 : List W := [w541200, w992, w67679, w338271, w135300, w31744, w33825]
def s6x77 : List W := [w541200, w992, w67679, w135300, w31744, w294152, w33825]
def s6x78 : List W := [w541200, w992, w67679, w135300, w31744, w33825, w304425]
def s6x79 : List W := [w541200, w270600, w67679, w136164, w31744, w33825]
def s6x80 : List W := [w541200, w270600, w992, w67679, w136164, w31744, w33825]
def s6x81 : List W := [w541200, w270600, w67679, w135300, w136164, w31744, w33825]
def s6x82 : List W := [w541200, w270600, w67679, w135300, w31744, w33825, w34785]
def s6x83 : List W := [w541200, w270600, w992, w135300, w31744, w33825, w101503]
def s6x84 : List W := [w541200, w270600, w992, w67679, w31744, w33825, w169125]
def s6x85 : List W := [w541200, w270600, w992, w67679, w135300, w33825, w64545]
def s6x86 : List W := [w541200, w31, w270600, w67679, w136164, w31744, w33825]
def s6x87 : List W := [w541200, w992, w67679, w338250, w135300, w31744, w33825]
def s6x88 : List W := [w541200, w992, w67650, w67679, w135300, w294152, w33825]
def s6x89 : List W := [w541200, w270600, w67650, w67679, w136164, w31744, w33825]
def s6x90 : List W := [w541200, w992, w67650, w135300, w294152, w33825, w33855]
def s6x91 : List W := [w541200, w270600, w67650, w136164, w31744, w33825, w33855]
def s6x92 : List W := [w541200, w270600, w67650, w135300, w31744, w33855, w34785]
def s6x93 : List W := [w541200, w270600, w992, w67650, w31744, w33855, w169125]
def s6x94 : List W := [w541200, w270600, w992, w67650, w135300, w33855, w64545]
def s6x95 : List W := [w541200, w287, w992, w67650, w135300, w31744, w33825]
def s6x96 : List W := [w541200, w31, w992, w67906, w135300, w31744, w33825]
def s6x97 : List W := [w541200, w31, w992, w67650, w135300, w32000, w33825]
def s6x98 : List W := [w541200, w31, w992, w67650, w135300, w31744, w34081]
def s6x99 : List W := [w541200, w31, w256, w67650, w136164, w31744, w33825]
def s6x100 : List W := [w541200, w31, w320, w67650, w135300, w31744, w33825]
def s6x101 : List W := [w541200, w31, w67650, w338250, w136164, w31744, w33825]
def s6x102 : List W := [w541200, w31, w67650, w136164, w294152, w33825]
def s6x103 : List W := [w541200, w31, w992, w67650, w136164, w294152, w33825]
def s6x104 : List W := [w541200, w31, w67650, w135300, w136164, w294152, w33825]
def s6x105 : List W := [w541200, w31, w67650, w135300, w294152, w33825, w34785]
def s6x106 : List W := [w541200, w31, w992, w135300, w294152, w33825, w101475]
def s6x107 : List W := [w541200, w31, w992, w67650, w294152, w33825, w169125]
def s6x108 : List W := [w541200, w31, w992, w67650, w135300, w33825, w326953]
def s6x109 : List W := [w541200, w31, w270600, w67650, w136164, w294152, w33825]
def s6x110 : List W := [w541200, w31, w67650, w136164, w31744, w294152, w33825]
def s6x111 : List W := [w541200, w31, w67650, w136164, w31744, w33825, w304425]
def s6x112 : List W := [w541200, w31, w67650, w135300, w31744, w304425, w34785]
def s6x113 : List W := [w541200, w31, w992, w135300, w31744, w304425, w101475]
def s6x114 : List W := [w541200, w31, w992, w67650, w31744, w304425, w169125]
def s6x115 : List W := [w31, w270600, w67650, w136164, w676852, w31744, w33825]
def s6x116 : List W := [w541200, w31, w270600, w136164, w31744, w33825, w101475]
def s6x117 : List W := [w541200, w31, w270600, w67650, w31744, w33825, w169957]
def s6x118 : List W := [w541200, w31, w270600, w67650, w136164, w33825, w64545]
def s6x119 : List W := [w541200, w31, w270600, w135300, w31744, w34785, w101475]
def s6x120 : List W := [w541200, w31, w270600, w67650, w135300, w34785, w64545]
def s6x121 : List W := [w541200, w31, w270600, w992, w31744, w101475, w169125]
def s6x122 : List W := [w541200, w31, w270600, w992, w135300, w101475, w64545]
def s6x123 : List W := [w541200, w31, w270600, w992, w67650, w169125, w64545]
def s6x124 : List W := [w270623, w541680, w67650, w135300, w31744, w1015808, w33825]
def s6x125 : List W := [w270600, w541680, w67679, w135300, w31744, w1015808, w33825]
def s6x126 : List W := [w31, w270600, w541680, w67650, w31744, w33825, w1020036]
def s6x127 : List W := [w270600, w992, w67679, w135300, w556560, w1015808, w33825]
def s6x128 : List W := [w31, w992, w67650, w135300, w556560, w1024264, w33825]
def s6x129 : List W := [w31, w992, w67650, w135300, w294152, w1032720, w33825]
def s6x130 : List W := [w31, w270600, w67650, w136164, w31744, w1032720, w33825]
def s6x131 : List W := [w541200, w270623, w67650, w136164, w31744, w1015808, w33825]
def s6x132 : List W := [w541200, w270623, w992, w135300, w31744, w33825, w1017922]
def s6x133 : List W := [w541200, w992, w67679, w135300, w31744, w1024264, w33825]
def s6x134 : List W := [w541200, w270600, w67679, w136164, w31744, w1015808, w33825]
def s6x135 : List W := [w541200, w31, w67650, w136164, w294152, w1015808, w33825]
def s7x0 : List W := [w16, w31, w270600, w992, w67650, w135300, w31744, w33825]
def s7x1 : List W := [w31, w270600, w541680, w67650, w135300, w31744, w33825]
def s7x2 : List W := [w541200, w31, w270600, w541680, w67650, w135300, w31744, w33825]
def s7x3 : List W := [w31, w270600, w992, w541680, w67650, w135300, w31744, w33825]
def s7x4 : List W := [w31, w270600, w992, w67650, w135300, w676500, w31744, w33825]
def s7x5 : List W := [w31, w270600, w992, w67650, w135300, w556560, w33825]
def s7x6 : List W := [w541200, w31, w270600, w992, w67650, w135300, w556560, w33825]
def s7x7 : List W := [w31, w270600, w992, w67650, w135300, w31744, w556560, w33825]
def s7x8 : List W := [w31, w270600, w992, w67650, w135300, w31744, w33825, w575025]
def s7x9 : List W := [w541200, w270623, w992, w67650, w135300, w31744, w33825]
def s7x10 : List W := [w541200, w31, w270623, w992, w67650, w135300, w31744, w33825]
def s7x11 : List W := [w541200, w270600, w270623, w992, w67650, w135300, w31744, w33825]
def s7x12 : List W := [w541200, w270600, w992, w67679, w135300, w31744, w33825]
def s7x13 : List W := [w541200, w31, w270600, w992, w67679, w135300, w31744, w33825]
def s7x14 : List W := [w541200, w270600, w992, w67650, w67679, w135300, w31744, w33825]
def s7x15 : List W := [w541200, w270600, w992, w67650, w135300, w31744, w33825, w33855]
def s7x16 : List W := [w541200, w31, w256, w992, w67650, w135300, w31744, w33825]
def s7x17 : List W := [w541200, w31, w992, w67650, w338250, w135300, w31744, w33825]
def s7x18 : List W := [w541200, w31, w992, w67650, w135300, w294152, w33825]
def s7x19 : List W := [w541200, w31, w270600, w992, w67650, w135300, w294152, w33825]
def s7x20 : List W := [w541200, w31, w992, w67650, w135300, w31744, w294152, w33825]
def s7x21 : List W := [w541200, w31, w992, w67650, w135300, w31744, w33825, w304425]
def s7x22 : List W := [w541200, w31, w270600, w67650, w136164, w31744, w33825]
def s7x23 : List W := [w541200, w31, w270600, w992, w67650, w136164, w31744, w33825]
def s7x24 : List W := [w541200, w31, w270600, w67650, w135300, w136164, w31744, w33825]
def s7x25 : List W := [w541200, w31, w270600, w67650, w135300, w31744, w33825, w34785]
def s7x26 : List W := [w541200, w31, w270600, w992, w135300, w31744, w33825, w101475]
def s7x27 : List W := [w541200, w31, w270600, w992, w67650, w31744, w33825, w169125]
def s7x28 : List W := [w541200, w31, w270600, w992, w67650, w135300, w33825, w64545]
def s7x29 : List W := [w31, w270600, w541680, w67650, w135300, w31744, w1015808, w33825]
def s7x30 : List W := [w31, w270600, w992, w67650, w135300, w556560, w1015808, w33825]
def s7x31 : List W := [w31, w270600, w992, w67650, w135300, w31744, w1032720, w33825]
def s7x32 : List W := [w541200, w270623, w992, w67650, w135300, w31744, w1015808, w33825]
def s7x33 : List W := [w541200, w270600, w992, w67679, w135300, w31744, w1015808, w33825]
def s7x34 : List W := [w541200, w31, w992, w67650, w135300, w294152, w1015808, w33825]
def s7x35 : List W := [w541200, w31, w992, w67650, w135300, w31744, w1024264, w33825]
def s7x36 : List W := [w541200, w31, w270600, w67650, w136164, w31744, w1015808, w33825]
def s7x37 : List W := [w541200, w31, w270600, w992, w135300, w31744, w33825, w1017922]
def s7x38 : List W := [w541200, w31, w270600, w992, w67650, w31744, w33825, w1020036]
def s8x0 : List W := [w541200, w31, w270600, w992, w67650, w135300, w31744, w33825]
def s8x1 : List W := [w541200, w31, w270600, w992, w67650, w135300, w31744, w1015808, w33825]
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
theorem b4x10 : loses 4 s4x10 :=
  leaf 4 s4x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x11 : loses 4 s4x11 :=
  leaf 4 s4x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x12 : loses 4 s4x12 :=
  leaf 4 s4x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x13 : loses 4 s4x13 :=
  leaf 4 s4x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x14 : loses 4 s4x14 :=
  leaf 4 s4x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x15 : loses 4 s4x15 :=
  leaf 4 s4x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x16 : loses 4 s4x16 :=
  leaf 4 s4x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x17 : loses 4 s4x17 :=
  leaf 4 s4x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x18 : loses 4 s4x18 :=
  leaf 4 s4x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x19 : loses 4 s4x19 :=
  leaf 4 s4x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x20 : loses 4 s4x20 :=
  leaf 4 s4x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x21 : loses 4 s4x21 :=
  leaf 4 s4x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x22 : loses 4 s4x22 :=
  leaf 4 s4x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x23 : loses 4 s4x23 :=
  leaf 4 s4x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x24 : loses 4 s4x24 :=
  leaf 4 s4x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x25 : loses 4 s4x25 :=
  leaf 4 s4x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x26 : loses 4 s4x26 :=
  leaf 4 s4x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x27 : loses 4 s4x27 :=
  leaf 4 s4x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x28 : loses 4 s4x28 :=
  leaf 4 s4x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x29 : loses 4 s4x29 :=
  leaf 4 s4x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x30 : loses 4 s4x30 :=
  leaf 4 s4x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x31 : loses 4 s4x31 :=
  leaf 4 s4x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x32 : loses 4 s4x32 :=
  leaf 4 s4x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x33 : loses 4 s4x33 :=
  leaf 4 s4x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x34 : loses 4 s4x34 :=
  leaf 4 s4x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x35 : loses 4 s4x35 :=
  leaf 4 s4x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x36 : loses 4 s4x36 :=
  leaf 4 s4x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x37 : loses 4 s4x37 :=
  leaf 4 s4x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x38 : loses 4 s4x38 :=
  leaf 4 s4x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x39 : loses 4 s4x39 :=
  leaf 4 s4x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x40 : loses 4 s4x40 :=
  leaf 4 s4x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x41 : loses 4 s4x41 :=
  leaf 4 s4x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x42 : loses 4 s4x42 :=
  leaf 4 s4x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x43 : loses 4 s4x43 :=
  leaf 4 s4x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x44 : loses 4 s4x44 :=
  leaf 4 s4x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x45 : loses 4 s4x45 :=
  leaf 4 s4x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x46 : loses 4 s4x46 :=
  leaf 4 s4x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x47 : loses 4 s4x47 :=
  leaf 4 s4x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x48 : loses 4 s4x48 :=
  leaf 4 s4x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x49 : loses 4 s4x49 :=
  leaf 4 s4x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x50 : loses 4 s4x50 :=
  leaf 4 s4x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x51 : loses 4 s4x51 :=
  leaf 4 s4x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x52 : loses 4 s4x52 :=
  leaf 4 s4x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x53 : loses 4 s4x53 :=
  leaf 4 s4x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x54 : loses 4 s4x54 :=
  leaf 4 s4x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x55 : loses 4 s4x55 :=
  leaf 4 s4x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x56 : loses 4 s4x56 :=
  leaf 4 s4x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x57 : loses 4 s4x57 :=
  leaf 4 s4x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x58 : loses 4 s4x58 :=
  leaf 4 s4x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x0 : loses 5 s5x0 :=
  certify 4 s5x0 [s4x0]
    (moreKids b4x0 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1 : loses 5 s5x1 :=
  certify 4 s5x1 [s4x1]
    (moreKids b4x1 (noKids 4))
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
  certify 4 s5x3 [s4x0, s4x1, s4x2]
    (moreKids b4x0 (moreKids b4x1 (moreKids b4x2 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x4 : loses 5 s5x4 :=
  certify 4 s5x4 [s4x0]
    (moreKids b4x0 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x5 : loses 5 s5x5 :=
  certify 4 s5x5 [s4x1]
    (moreKids b4x1 (noKids 4))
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
  certify 4 s5x8 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x9 : loses 5 s5x9 :=
  certify 4 s5x9 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x10 : loses 5 s5x10 :=
  certify 4 s5x10 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x11 : loses 5 s5x11 :=
  certify 4 s5x11 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x12 : loses 5 s5x12 :=
  certify 4 s5x12 [s4x4, s4x5, s4x6]
    (moreKids b4x4 (moreKids b4x5 (moreKids b4x6 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x13 : loses 5 s5x13 :=
  certify 4 s5x13 [s4x0, s4x4]
    (moreKids b4x0 (moreKids b4x4 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x14 : loses 5 s5x14 :=
  certify 4 s5x14 [s4x1, s4x3, s4x5]
    (moreKids b4x1 (moreKids b4x3 (moreKids b4x5 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x15 : loses 5 s5x15 :=
  certify 4 s5x15 [s4x2, s4x6]
    (moreKids b4x2 (moreKids b4x6 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x16 : loses 5 s5x16 :=
  certify 4 s5x16 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x17 : loses 5 s5x17 :=
  certify 4 s5x17 [s4x7, s4x8]
    (moreKids b4x7 (moreKids b4x8 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x18 : loses 5 s5x18 :=
  certify 4 s5x18 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x19 : loses 5 s5x19 :=
  certify 4 s5x19 [s4x7, s4x9]
    (moreKids b4x7 (moreKids b4x9 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x20 : loses 5 s5x20 :=
  certify 4 s5x20 [s4x9, s4x10, s4x11]
    (moreKids b4x9 (moreKids b4x10 (moreKids b4x11 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x21 : loses 5 s5x21 :=
  certify 4 s5x21 [s4x8, s4x10, s4x12]
    (moreKids b4x8 (moreKids b4x10 (moreKids b4x12 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x22 : loses 5 s5x22 :=
  certify 4 s5x22 [s4x11, s4x12]
    (moreKids b4x11 (moreKids b4x12 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x23 : loses 5 s5x23 :=
  certify 4 s5x23 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x24 : loses 5 s5x24 :=
  certify 4 s5x24 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x25 : loses 5 s5x25 :=
  certify 4 s5x25 [s4x13, s4x14]
    (moreKids b4x13 (moreKids b4x14 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x26 : loses 5 s5x26 :=
  certify 4 s5x26 [s4x15]
    (moreKids b4x15 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x27 : loses 5 s5x27 :=
  certify 4 s5x27 [s4x16, s4x17]
    (moreKids b4x16 (moreKids b4x17 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x28 : loses 5 s5x28 :=
  certify 4 s5x28 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x29 : loses 5 s5x29 :=
  certify 4 s5x29 [s4x16, s4x18]
    (moreKids b4x16 (moreKids b4x18 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x30 : loses 5 s5x30 :=
  certify 4 s5x30 [s4x18, s4x19, s4x20]
    (moreKids b4x18 (moreKids b4x19 (moreKids b4x20 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x31 : loses 5 s5x31 :=
  certify 4 s5x31 [s4x17, s4x19, s4x21]
    (moreKids b4x17 (moreKids b4x19 (moreKids b4x21 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x32 : loses 5 s5x32 :=
  certify 4 s5x32 [s4x20, s4x21]
    (moreKids b4x20 (moreKids b4x21 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x33 : loses 5 s5x33 :=
  certify 4 s5x33 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x34 : loses 5 s5x34 :=
  certify 4 s5x34 [s4x7, s4x18]
    (moreKids b4x7 (moreKids b4x18 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x35 : loses 5 s5x35 :=
  certify 4 s5x35 [s4x8, s4x19]
    (moreKids b4x8 (moreKids b4x19 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x36 : loses 5 s5x36 :=
  certify 4 s5x36 [s4x20]
    (moreKids b4x20 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x37 : loses 5 s5x37 :=
  certify 4 s5x37 [s4x13]
    (moreKids b4x13 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x38 : loses 5 s5x38 :=
  certify 4 s5x38 [s4x13]
    (moreKids b4x13 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x39 : loses 5 s5x39 :=
  certify 4 s5x39 [s4x14]
    (moreKids b4x14 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x40 : loses 5 s5x40 :=
  certify 4 s5x40 [s4x7, s4x16]
    (moreKids b4x7 (moreKids b4x16 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x41 : loses 5 s5x41 :=
  certify 4 s5x41 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x42 : loses 5 s5x42 :=
  certify 4 s5x42 [s4x8, s4x17]
    (moreKids b4x8 (moreKids b4x17 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x43 : loses 5 s5x43 :=
  certify 4 s5x43 [s4x9, s4x18]
    (moreKids b4x9 (moreKids b4x18 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x44 : loses 5 s5x44 :=
  certify 4 s5x44 [s4x10, s4x19]
    (moreKids b4x10 (moreKids b4x19 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x45 : loses 5 s5x45 :=
  certify 4 s5x45 [s4x11, s4x20]
    (moreKids b4x11 (moreKids b4x20 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x46 : loses 5 s5x46 :=
  certify 4 s5x46 [s4x12, s4x21]
    (moreKids b4x12 (moreKids b4x21 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x47 : loses 5 s5x47 :=
  certify 4 s5x47 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x48 : loses 5 s5x48 :=
  certify 4 s5x48 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x49 : loses 5 s5x49 :=
  certify 4 s5x49 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x50 : loses 5 s5x50 :=
  certify 4 s5x50 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x51 : loses 5 s5x51 :=
  certify 4 s5x51 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x52 : loses 5 s5x52 :=
  certify 4 s5x52 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x53 : loses 5 s5x53 :=
  certify 4 s5x53 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x54 : loses 5 s5x54 :=
  certify 4 s5x54 [s4x22, s4x23]
    (moreKids b4x22 (moreKids b4x23 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x55 : loses 5 s5x55 :=
  certify 4 s5x55 [s4x22, s4x24]
    (moreKids b4x22 (moreKids b4x24 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x56 : loses 5 s5x56 :=
  certify 4 s5x56 [s4x23, s4x24]
    (moreKids b4x23 (moreKids b4x24 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x57 : loses 5 s5x57 :=
  certify 4 s5x57 [s4x24]
    (moreKids b4x24 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x58 : loses 5 s5x58 :=
  certify 4 s5x58 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x59 : loses 5 s5x59 :=
  certify 4 s5x59 [s4x25, s4x26]
    (moreKids b4x25 (moreKids b4x26 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x60 : loses 5 s5x60 :=
  certify 4 s5x60 [s4x27]
    (moreKids b4x27 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x61 : loses 5 s5x61 :=
  certify 4 s5x61 [s4x28, s4x29]
    (moreKids b4x28 (moreKids b4x29 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x62 : loses 5 s5x62 :=
  certify 4 s5x62 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x63 : loses 5 s5x63 :=
  certify 4 s5x63 [s4x28, s4x30]
    (moreKids b4x28 (moreKids b4x30 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x64 : loses 5 s5x64 :=
  certify 4 s5x64 [s4x30, s4x31, s4x32]
    (moreKids b4x30 (moreKids b4x31 (moreKids b4x32 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x65 : loses 5 s5x65 :=
  certify 4 s5x65 [s4x29, s4x31, s4x33]
    (moreKids b4x29 (moreKids b4x31 (moreKids b4x33 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x66 : loses 5 s5x66 :=
  certify 4 s5x66 [s4x32, s4x33]
    (moreKids b4x32 (moreKids b4x33 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x67 : loses 5 s5x67 :=
  certify 4 s5x67 [s4x27]
    (moreKids b4x27 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x68 : loses 5 s5x68 :=
  certify 4 s5x68 [s4x30]
    (moreKids b4x30 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x69 : loses 5 s5x69 :=
  certify 4 s5x69 [s4x31]
    (moreKids b4x31 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x70 : loses 5 s5x70 :=
  certify 4 s5x70 [s4x32]
    (moreKids b4x32 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x71 : loses 5 s5x71 :=
  certify 4 s5x71 [s4x25]
    (moreKids b4x25 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x72 : loses 5 s5x72 :=
  certify 4 s5x72 [s4x25]
    (moreKids b4x25 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x73 : loses 5 s5x73 :=
  certify 4 s5x73 [s4x26]
    (moreKids b4x26 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x74 : loses 5 s5x74 :=
  certify 4 s5x74 [s4x27, s4x34]
    (moreKids b4x27 (moreKids b4x34 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x75 : loses 5 s5x75 :=
  certify 4 s5x75 [s4x28]
    (moreKids b4x28 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x76 : loses 5 s5x76 :=
  certify 4 s5x76 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x77 : loses 5 s5x77 :=
  certify 4 s5x77 [s4x29]
    (moreKids b4x29 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x78 : loses 5 s5x78 :=
  certify 4 s5x78 [s4x30]
    (moreKids b4x30 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x79 : loses 5 s5x79 :=
  certify 4 s5x79 [s4x31]
    (moreKids b4x31 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x80 : loses 5 s5x80 :=
  certify 4 s5x80 [s4x32]
    (moreKids b4x32 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x81 : loses 5 s5x81 :=
  certify 4 s5x81 [s4x33]
    (moreKids b4x33 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x82 : loses 5 s5x82 :=
  certify 4 s5x82 [s4x35]
    (moreKids b4x35 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x83 : loses 5 s5x83 :=
  certify 4 s5x83 [s4x35]
    (moreKids b4x35 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x84 : loses 5 s5x84 :=
  certify 4 s5x84 [s4x35]
    (moreKids b4x35 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x85 : loses 5 s5x85 :=
  certify 4 s5x85 [s4x7, s4x36]
    (moreKids b4x7 (moreKids b4x36 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x86 : loses 5 s5x86 :=
  certify 4 s5x86 [s4x36, s4x37]
    (moreKids b4x36 (moreKids b4x37 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x87 : loses 5 s5x87 :=
  certify 4 s5x87 [s4x9, s4x37]
    (moreKids b4x9 (moreKids b4x37 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x88 : loses 5 s5x88 :=
  certify 4 s5x88 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x89 : loses 5 s5x89 :=
  certify 4 s5x89 [s4x16, s4x38]
    (moreKids b4x16 (moreKids b4x38 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x90 : loses 5 s5x90 :=
  certify 4 s5x90 [s4x38, s4x39]
    (moreKids b4x38 (moreKids b4x39 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x91 : loses 5 s5x91 :=
  certify 4 s5x91 [s4x18, s4x32, s4x39]
    (moreKids b4x18 (moreKids b4x32 (moreKids b4x39 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x92 : loses 5 s5x92 :=
  certify 4 s5x92 [s4x33]
    (moreKids b4x33 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x93 : loses 5 s5x93 :=
  certify 4 s5x93 [s4x40]
    (moreKids b4x40 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x94 : loses 5 s5x94 :=
  certify 4 s5x94 [s4x36, s4x39, s4x40]
    (moreKids b4x36 (moreKids b4x39 (moreKids b4x40 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x95 : loses 5 s5x95 :=
  certify 4 s5x95 [s4x40, s4x41]
    (moreKids b4x40 (moreKids b4x41 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x96 : loses 5 s5x96 :=
  certify 4 s5x96 [s4x41]
    (moreKids b4x41 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x97 : loses 5 s5x97 :=
  certify 4 s5x97 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x98 : loses 5 s5x98 :=
  certify 4 s5x98 [s4x36, s4x38]
    (moreKids b4x36 (moreKids b4x38 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x99 : loses 5 s5x99 :=
  certify 4 s5x99 [s4x37, s4x39, s4x41]
    (moreKids b4x37 (moreKids b4x39 (moreKids b4x41 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x100 : loses 5 s5x100 :=
  certify 4 s5x100 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x101 : loses 5 s5x101 :=
  certify 4 s5x101 [s4x36, s4x42]
    (moreKids b4x36 (moreKids b4x42 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x102 : loses 5 s5x102 :=
  certify 4 s5x102 [s4x7, s4x42]
    (moreKids b4x7 (moreKids b4x42 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x103 : loses 5 s5x103 :=
  certify 4 s5x103 [s4x8, s4x42]
    (moreKids b4x8 (moreKids b4x42 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x104 : loses 5 s5x104 :=
  certify 4 s5x104 [s4x43]
    (moreKids b4x43 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x105 : loses 5 s5x105 :=
  certify 4 s5x105 [s4x37, s4x44, s4x45]
    (moreKids b4x37 (moreKids b4x44 (moreKids b4x45 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x106 : loses 5 s5x106 :=
  certify 4 s5x106 [s4x42, s4x44, s4x46]
    (moreKids b4x42 (moreKids b4x44 (moreKids b4x46 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x107 : loses 5 s5x107 :=
  certify 4 s5x107 [s4x45, s4x46]
    (moreKids b4x45 (moreKids b4x46 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x108 : loses 5 s5x108 :=
  certify 4 s5x108 [s4x9, s4x44]
    (moreKids b4x9 (moreKids b4x44 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x109 : loses 5 s5x109 :=
  certify 4 s5x109 [s4x46]
    (moreKids b4x46 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x110 : loses 5 s5x110 :=
  certify 4 s5x110 [s4x10, s4x44]
    (moreKids b4x10 (moreKids b4x44 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x111 : loses 5 s5x111 :=
  certify 4 s5x111 [s4x11, s4x45]
    (moreKids b4x11 (moreKids b4x45 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x112 : loses 5 s5x112 :=
  certify 4 s5x112 [s4x12, s4x46]
    (moreKids b4x12 (moreKids b4x46 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x113 : loses 5 s5x113 :=
  certify 4 s5x113 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x114 : loses 5 s5x114 :=
  certify 4 s5x114 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x115 : loses 5 s5x115 :=
  certify 4 s5x115 [s4x13, s4x25, s4x47]
    (moreKids b4x13 (moreKids b4x25 (moreKids b4x47 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x116 : loses 5 s5x116 :=
  certify 4 s5x116 [s4x48]
    (moreKids b4x48 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x117 : loses 5 s5x117 :=
  certify 4 s5x117 [s4x14, s4x26, s4x49]
    (moreKids b4x14 (moreKids b4x26 (moreKids b4x49 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x118 : loses 5 s5x118 :=
  certify 4 s5x118 [s4x47, s4x48, s4x49]
    (moreKids b4x47 (moreKids b4x48 (moreKids b4x49 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x119 : loses 5 s5x119 :=
  certify 4 s5x119 [s4x27, s4x50]
    (moreKids b4x27 (moreKids b4x50 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x120 : loses 5 s5x120 :=
  certify 4 s5x120 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x121 : loses 5 s5x121 :=
  certify 4 s5x121 [s4x35]
    (moreKids b4x35 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x122 : loses 5 s5x122 :=
  certify 4 s5x122 [s4x38, s4x51]
    (moreKids b4x38 (moreKids b4x51 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x123 : loses 5 s5x123 :=
  certify 4 s5x123 [s4x16, s4x28, s4x51]
    (moreKids b4x16 (moreKids b4x28 (moreKids b4x51 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x124 : loses 5 s5x124 :=
  certify 4 s5x124 [s4x17, s4x29, s4x51]
    (moreKids b4x17 (moreKids b4x29 (moreKids b4x51 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x125 : loses 5 s5x125 :=
  certify 4 s5x125 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x126 : loses 5 s5x126 :=
  certify 4 s5x126 [s4x39, s4x52, s4x53]
    (moreKids b4x39 (moreKids b4x52 (moreKids b4x53 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x127 : loses 5 s5x127 :=
  certify 4 s5x127 [s4x51, s4x52, s4x54]
    (moreKids b4x51 (moreKids b4x52 (moreKids b4x54 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x128 : loses 5 s5x128 :=
  certify 4 s5x128 [s4x53, s4x54]
    (moreKids b4x53 (moreKids b4x54 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x129 : loses 5 s5x129 :=
  certify 4 s5x129 [s4x18, s4x30, s4x52]
    (moreKids b4x18 (moreKids b4x30 (moreKids b4x52 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x130 : loses 5 s5x130 :=
  certify 4 s5x130 [s4x54]
    (moreKids b4x54 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x131 : loses 5 s5x131 :=
  certify 4 s5x131 [s4x19, s4x31, s4x52]
    (moreKids b4x19 (moreKids b4x31 (moreKids b4x52 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x132 : loses 5 s5x132 :=
  certify 4 s5x132 [s4x20, s4x32, s4x53]
    (moreKids b4x20 (moreKids b4x32 (moreKids b4x53 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x133 : loses 5 s5x133 :=
  certify 4 s5x133 [s4x21, s4x33, s4x54]
    (moreKids b4x21 (moreKids b4x33 (moreKids b4x54 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x134 : loses 5 s5x134 :=
  certify 4 s5x134 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x135 : loses 5 s5x135 :=
  certify 4 s5x135 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x136 : loses 5 s5x136 :=
  certify 4 s5x136 [s4x40, s4x55]
    (moreKids b4x40 (moreKids b4x55 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x137 : loses 5 s5x137 :=
  certify 4 s5x137 [s4x55]
    (moreKids b4x55 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x138 : loses 5 s5x138 :=
  certify 4 s5x138 [s4x55]
    (moreKids b4x55 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x139 : loses 5 s5x139 :=
  certify 4 s5x139 [s4x42, s4x52, s4x55]
    (moreKids b4x42 (moreKids b4x52 (moreKids b4x55 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x140 : loses 5 s5x140 :=
  certify 4 s5x140 [s4x53]
    (moreKids b4x53 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x141 : loses 5 s5x141 :=
  certify 4 s5x141 [s4x47]
    (moreKids b4x47 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x142 : loses 5 s5x142 :=
  certify 4 s5x142 [s4x47]
    (moreKids b4x47 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x143 : loses 5 s5x143 :=
  certify 4 s5x143 [s4x48]
    (moreKids b4x48 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x144 : loses 5 s5x144 :=
  certify 4 s5x144 [s4x49]
    (moreKids b4x49 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x145 : loses 5 s5x145 :=
  certify 4 s5x145 [s4x34, s4x50]
    (moreKids b4x34 (moreKids b4x50 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x146 : loses 5 s5x146 :=
  certify 4 s5x146 [s4x24]
    (moreKids b4x24 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x147 : loses 5 s5x147 :=
  certify 4 s5x147 [s4x41, s4x56, s4x57]
    (moreKids b4x41 (moreKids b4x56 (moreKids b4x57 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x148 : loses 5 s5x148 :=
  certify 4 s5x148 [s4x55, s4x56, s4x58]
    (moreKids b4x55 (moreKids b4x56 (moreKids b4x58 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x149 : loses 5 s5x149 :=
  certify 4 s5x149 [s4x57, s4x58]
    (moreKids b4x57 (moreKids b4x58 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x150 : loses 5 s5x150 :=
  certify 4 s5x150 [s4x56]
    (moreKids b4x56 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x151 : loses 5 s5x151 :=
  certify 4 s5x151 [s4x58]
    (moreKids b4x58 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x152 : loses 5 s5x152 :=
  certify 4 s5x152 [s4x56]
    (moreKids b4x56 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x153 : loses 5 s5x153 :=
  certify 4 s5x153 [s4x57]
    (moreKids b4x57 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x154 : loses 5 s5x154 :=
  certify 4 s5x154 [s4x58]
    (moreKids b4x58 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x155 : loses 5 s5x155 :=
  certify 4 s5x155 [s4x57]
    (moreKids b4x57 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x156 : loses 5 s5x156 :=
  certify 4 s5x156 [s4x42, s4x51, s4x58]
    (moreKids b4x42 (moreKids b4x51 (moreKids b4x58 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x157 : loses 5 s5x157 :=
  certify 4 s5x157 [s4x44, s4x52, s4x56]
    (moreKids b4x44 (moreKids b4x52 (moreKids b4x56 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x158 : loses 5 s5x158 :=
  certify 4 s5x158 [s4x45, s4x53, s4x57]
    (moreKids b4x45 (moreKids b4x53 (moreKids b4x57 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x159 : loses 5 s5x159 :=
  certify 4 s5x159 [s4x46, s4x54, s4x58]
    (moreKids b4x46 (moreKids b4x54 (moreKids b4x58 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x160 : loses 5 s5x160 :=
  certify 4 s5x160 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x161 : loses 5 s5x161 :=
  certify 4 s5x161 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  certify 5 s6x0 [s5x0, s5x1, s5x2, s5x3]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x2 (moreKids b5x3 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  certify 5 s6x1 [s5x3, s5x4, s5x5, s5x6]
    (moreKids b5x3 (moreKids b5x4 (moreKids b5x5 (moreKids b5x6 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  certify 5 s6x2 [s5x7, s5x8]
    (moreKids b5x7 (moreKids b5x8 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  certify 5 s6x3 [s5x9, s5x10, s5x11, s5x12]
    (moreKids b5x9 (moreKids b5x10 (moreKids b5x11 (moreKids b5x12 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  certify 5 s6x4 [s5x0, s5x4, s5x9, s5x13]
    (moreKids b5x0 (moreKids b5x4 (moreKids b5x9 (moreKids b5x13 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  certify 5 s6x5 [s5x1, s5x5, s5x7, s5x10, s5x14]
    (moreKids b5x1 (moreKids b5x5 (moreKids b5x7 (moreKids b5x10 (moreKids b5x14 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  certify 5 s6x6 [s5x2, s5x6, s5x11, s5x15]
    (moreKids b5x2 (moreKids b5x6 (moreKids b5x11 (moreKids b5x15 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  certify 5 s6x7 [s5x3, s5x8, s5x12, s5x13, s5x14, s5x15]
    (moreKids b5x3 (moreKids b5x8 (moreKids b5x12 (moreKids b5x13 (moreKids b5x14 (moreKids b5x15 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  certify 5 s6x8 [s5x16, s5x17, s5x18, s5x19, s5x20, s5x21, s5x22]
    (moreKids b5x16 (moreKids b5x17 (moreKids b5x18 (moreKids b5x19 (moreKids b5x20 (moreKids b5x21 (moreKids b5x22 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  certify 5 s6x9 [s5x23]
    (moreKids b5x23 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  certify 5 s6x10 [s5x24]
    (moreKids b5x24 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  certify 5 s6x11 [s5x25, s5x26, s5x27, s5x28, s5x29, s5x30, s5x31, s5x32]
    (moreKids b5x25 (moreKids b5x26 (moreKids b5x27 (moreKids b5x28 (moreKids b5x29 (moreKids b5x30 (moreKids b5x31 (moreKids b5x32 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  certify 5 s6x12 [s5x23]
    (moreKids b5x23 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  certify 5 s6x13 [s5x16, s5x33]
    (moreKids b5x16 (moreKids b5x33 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  certify 5 s6x14 [s5x17, s5x30, s5x34, s5x35, s5x36]
    (moreKids b5x17 (moreKids b5x30 (moreKids b5x34 (moreKids b5x35 (moreKids b5x36 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  certify 5 s6x15 [s5x25, s5x37, s5x38, s5x39]
    (moreKids b5x25 (moreKids b5x37 (moreKids b5x38 (moreKids b5x39 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  certify 5 s6x16 [s5x16, s5x33]
    (moreKids b5x16 (moreKids b5x33 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  certify 5 s6x17 [s5x24]
    (moreKids b5x24 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  certify 5 s6x18 [s5x17, s5x27, s5x40, s5x41, s5x42]
    (moreKids b5x17 (moreKids b5x27 (moreKids b5x40 (moreKids b5x41 (moreKids b5x42 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  certify 5 s6x19 [s5x18, s5x28]
    (moreKids b5x18 (moreKids b5x28 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  certify 5 s6x20 [s5x19, s5x29, s5x34, s5x40, s5x43]
    (moreKids b5x19 (moreKids b5x29 (moreKids b5x34 (moreKids b5x40 (moreKids b5x43 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  certify 5 s6x21 [s5x20, s5x30, s5x41, s5x43, s5x44, s5x45]
    (moreKids b5x20 (moreKids b5x30 (moreKids b5x41 (moreKids b5x43 (moreKids b5x44 (moreKids b5x45 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  certify 5 s6x22 [s5x21, s5x31, s5x35, s5x42, s5x44, s5x46]
    (moreKids b5x21 (moreKids b5x31 (moreKids b5x35 (moreKids b5x42 (moreKids b5x44 (moreKids b5x46 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  certify 5 s6x23 [s5x22, s5x32, s5x36, s5x45, s5x46]
    (moreKids b5x22 (moreKids b5x32 (moreKids b5x36 (moreKids b5x45 (moreKids b5x46 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  certify 5 s6x24 [s5x47, s5x48]
    (moreKids b5x47 (moreKids b5x48 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  certify 5 s6x25 [s5x47]
    (moreKids b5x47 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  certify 5 s6x26 [s5x48]
    (moreKids b5x48 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  certify 5 s6x27 [s5x49]
    (moreKids b5x49 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  certify 5 s6x28 [s5x25, s5x50]
    (moreKids b5x25 (moreKids b5x50 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  certify 5 s6x29 [s5x51]
    (moreKids b5x51 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  certify 5 s6x30 [s5x49, s5x50, s5x51]
    (moreKids b5x49 (moreKids b5x50 (moreKids b5x51 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  certify 5 s6x31 [s5x18, s5x52]
    (moreKids b5x18 (moreKids b5x52 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  certify 5 s6x32 [s5x28, s5x53]
    (moreKids b5x28 (moreKids b5x53 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  certify 5 s6x33 [s5x54, s5x55, s5x56]
    (moreKids b5x54 (moreKids b5x55 (moreKids b5x56 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  certify 5 s6x34 [s5x55, s5x57]
    (moreKids b5x55 (moreKids b5x57 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  certify 5 s6x35 [s5x52, s5x53, s5x56, s5x57]
    (moreKids b5x52 (moreKids b5x53 (moreKids b5x56 (moreKids b5x57 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  certify 5 s6x36 [s5x58]
    (moreKids b5x58 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  certify 5 s6x37 [s5x59, s5x60, s5x61, s5x62, s5x63, s5x64, s5x65, s5x66]
    (moreKids b5x59 (moreKids b5x60 (moreKids b5x61 (moreKids b5x62 (moreKids b5x63 (moreKids b5x64 (moreKids b5x65 (moreKids b5x66 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  certify 5 s6x38 [s5x58]
    (moreKids b5x58 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  certify 5 s6x39 [s5x67]
    (moreKids b5x67 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x40 : loses 6 s6x40 :=
  certify 5 s6x40 [s5x64, s5x68, s5x69, s5x70]
    (moreKids b5x64 (moreKids b5x68 (moreKids b5x69 (moreKids b5x70 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  certify 5 s6x41 [s5x59, s5x71, s5x72, s5x73]
    (moreKids b5x59 (moreKids b5x71 (moreKids b5x72 (moreKids b5x73 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  certify 5 s6x42 [s5x67, s5x74]
    (moreKids b5x67 (moreKids b5x74 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  certify 5 s6x43 [s5x61, s5x75, s5x76, s5x77]
    (moreKids b5x61 (moreKids b5x75 (moreKids b5x76 (moreKids b5x77 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x44 : loses 6 s6x44 :=
  certify 5 s6x44 [s5x62]
    (moreKids b5x62 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x45 : loses 6 s6x45 :=
  certify 5 s6x45 [s5x63, s5x68, s5x75, s5x78]
    (moreKids b5x63 (moreKids b5x68 (moreKids b5x75 (moreKids b5x78 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x46 : loses 6 s6x46 :=
  certify 5 s6x46 [s5x64, s5x76, s5x78, s5x79, s5x80]
    (moreKids b5x64 (moreKids b5x76 (moreKids b5x78 (moreKids b5x79 (moreKids b5x80 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x47 : loses 6 s6x47 :=
  certify 5 s6x47 [s5x65, s5x69, s5x77, s5x79, s5x81]
    (moreKids b5x65 (moreKids b5x69 (moreKids b5x77 (moreKids b5x79 (moreKids b5x81 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x48 : loses 6 s6x48 :=
  certify 5 s6x48 [s5x66, s5x70, s5x80, s5x81]
    (moreKids b5x66 (moreKids b5x70 (moreKids b5x80 (moreKids b5x81 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x49 : loses 6 s6x49 :=
  certify 5 s6x49 [s5x47]
    (moreKids b5x47 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x50 : loses 6 s6x50 :=
  certify 5 s6x50 [s5x48]
    (moreKids b5x48 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x51 : loses 6 s6x51 :=
  certify 5 s6x51 [s5x82, s5x83]
    (moreKids b5x82 (moreKids b5x83 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x52 : loses 6 s6x52 :=
  certify 5 s6x52 [s5x82, s5x84]
    (moreKids b5x82 (moreKids b5x84 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x53 : loses 6 s6x53 :=
  certify 5 s6x53 [s5x83, s5x84]
    (moreKids b5x83 (moreKids b5x84 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x54 : loses 6 s6x54 :=
  certify 5 s6x54 [s5x19, s5x85, s5x86, s5x87, s5x88]
    (moreKids b5x19 (moreKids b5x85 (moreKids b5x86 (moreKids b5x87 (moreKids b5x88 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x55 : loses 6 s6x55 :=
  certify 5 s6x55 [s5x29, s5x66, s5x89, s5x90, s5x91, s5x92]
    (moreKids b5x29 (moreKids b5x66 (moreKids b5x89 (moreKids b5x90 (moreKids b5x91 (moreKids b5x92 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x56 : loses 6 s6x56 :=
  certify 5 s6x56 [s5x34, s5x70, s5x85, s5x91, s5x93, s5x94]
    (moreKids b5x34 (moreKids b5x70 (moreKids b5x85 (moreKids b5x91 (moreKids b5x93 (moreKids b5x94 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x57 : loses 6 s6x57 :=
  certify 5 s6x57 [s5x93, s5x95, s5x96, s5x97]
    (moreKids b5x93 (moreKids b5x95 (moreKids b5x96 (moreKids b5x97 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x58 : loses 6 s6x58 :=
  certify 5 s6x58 [s5x40, s5x85, s5x89, s5x98]
    (moreKids b5x40 (moreKids b5x85 (moreKids b5x89 (moreKids b5x98 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x59 : loses 6 s6x59 :=
  certify 5 s6x59 [s5x86, s5x90, s5x94, s5x95, s5x98, s5x99]
    (moreKids b5x86 (moreKids b5x90 (moreKids b5x94 (moreKids b5x95 (moreKids b5x98 (moreKids b5x99 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x60 : loses 6 s6x60 :=
  certify 5 s6x60 [s5x43, s5x80, s5x87, s5x91, s5x96, s5x99]
    (moreKids b5x43 (moreKids b5x80 (moreKids b5x87 (moreKids b5x91 (moreKids b5x96 (moreKids b5x99 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x61 : loses 6 s6x61 :=
  certify 5 s6x61 [s5x81, s5x88, s5x92, s5x97]
    (moreKids b5x81 (moreKids b5x88 (moreKids b5x92 (moreKids b5x97 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x62 : loses 6 s6x62 :=
  certify 5 s6x62 [s5x16, s5x100]
    (moreKids b5x16 (moreKids b5x100 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x63 : loses 6 s6x63 :=
  certify 5 s6x63 [s5x17, s5x85, s5x101, s5x102, s5x103]
    (moreKids b5x17 (moreKids b5x85 (moreKids b5x101 (moreKids b5x102 (moreKids b5x103 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x64 : loses 6 s6x64 :=
  certify 5 s6x64 [s5x13, s5x86, s5x100, s5x101, s5x104, s5x105, s5x106, s5x107]
    (moreKids b5x13 (moreKids b5x86 (moreKids b5x100 (moreKids b5x101 (moreKids b5x104 (moreKids b5x105 (moreKids b5x106 (moreKids b5x107 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x65 : loses 6 s6x65 :=
  certify 5 s6x65 [s5x49]
    (moreKids b5x49 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x66 : loses 6 s6x66 :=
  certify 5 s6x66 [s5x18, s5x52]
    (moreKids b5x18 (moreKids b5x52 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x67 : loses 6 s6x67 :=
  certify 5 s6x67 [s5x19, s5x102, s5x106, s5x108, s5x109]
    (moreKids b5x19 (moreKids b5x102 (moreKids b5x106 (moreKids b5x108 (moreKids b5x109 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x68 : loses 6 s6x68 :=
  certify 5 s6x68 [s5x20, s5x87, s5x105, s5x108, s5x110, s5x111]
    (moreKids b5x20 (moreKids b5x87 (moreKids b5x105 (moreKids b5x108 (moreKids b5x110 (moreKids b5x111 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x69 : loses 6 s6x69 :=
  certify 5 s6x69 [s5x21, s5x88, s5x103, s5x106, s5x110, s5x112]
    (moreKids b5x21 (moreKids b5x88 (moreKids b5x103 (moreKids b5x106 (moreKids b5x110 (moreKids b5x112 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x70 : loses 6 s6x70 :=
  certify 5 s6x70 [s5x22, s5x107, s5x109, s5x111, s5x112]
    (moreKids b5x22 (moreKids b5x107 (moreKids b5x109 (moreKids b5x111 (moreKids b5x112 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x71 : loses 6 s6x71 :=
  certify 5 s6x71 [s5x23, s5x58, s5x113]
    (moreKids b5x23 (moreKids b5x58 (moreKids b5x113 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x72 : loses 6 s6x72 :=
  certify 5 s6x72 [s5x13, s5x113]
    (moreKids b5x13 (moreKids b5x113 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x73 : loses 6 s6x73 :=
  certify 5 s6x73 [s5x24, s5x114]
    (moreKids b5x24 (moreKids b5x114 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x74 : loses 6 s6x74 :=
  certify 5 s6x74 [s5x114]
    (moreKids b5x114 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x75 : loses 6 s6x75 :=
  certify 5 s6x75 [s5x25, s5x59, s5x115, s5x116, s5x117, s5x118]
    (moreKids b5x25 (moreKids b5x59 (moreKids b5x115 (moreKids b5x116 (moreKids b5x117 (moreKids b5x118 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x76 : loses 6 s6x76 :=
  certify 5 s6x76 [s5x26, s5x60, s5x119, s5x120]
    (moreKids b5x26 (moreKids b5x60 (moreKids b5x119 (moreKids b5x120 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x77 : loses 6 s6x77 :=
  certify 5 s6x77 [s5x82, s5x121]
    (moreKids b5x82 (moreKids b5x121 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x78 : loses 6 s6x78 :=
  certify 5 s6x78 [s5x27, s5x61, s5x89, s5x122, s5x123, s5x124]
    (moreKids b5x27 (moreKids b5x61 (moreKids b5x89 (moreKids b5x122 (moreKids b5x123 (moreKids b5x124 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x79 : loses 6 s6x79 :=
  certify 5 s6x79 [s5x14, s5x83, s5x90, s5x118, s5x120, s5x121, s5x122, s5x125, s5x126, s5x127, s5x128]
    (moreKids b5x14 (moreKids b5x83 (moreKids b5x90 (moreKids b5x118 (moreKids b5x120 (moreKids b5x121 (moreKids b5x122 (moreKids b5x125 (moreKids b5x126 (moreKids b5x127 (moreKids b5x128 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x80 : loses 6 s6x80 :=
  certify 5 s6x80 [s5x50, s5x118]
    (moreKids b5x50 (moreKids b5x118 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x81 : loses 6 s6x81 :=
  certify 5 s6x81 [s5x28, s5x53, s5x62]
    (moreKids b5x28 (moreKids b5x53 (moreKids b5x62 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x82 : loses 6 s6x82 :=
  certify 5 s6x82 [s5x29, s5x63, s5x123, s5x127, s5x129, s5x130]
    (moreKids b5x29 (moreKids b5x63 (moreKids b5x123 (moreKids b5x127 (moreKids b5x129 (moreKids b5x130 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x83 : loses 6 s6x83 :=
  certify 5 s6x83 [s5x30, s5x64, s5x91, s5x126, s5x129, s5x131, s5x132]
    (moreKids b5x30 (moreKids b5x64 (moreKids b5x91 (moreKids b5x126 (moreKids b5x129 (moreKids b5x131 (moreKids b5x132 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x84 : loses 6 s6x84 :=
  certify 5 s6x84 [s5x31, s5x65, s5x92, s5x124, s5x127, s5x131, s5x133]
    (moreKids b5x31 (moreKids b5x65 (moreKids b5x92 (moreKids b5x124 (moreKids b5x127 (moreKids b5x131 (moreKids b5x133 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x85 : loses 6 s6x85 :=
  certify 5 s6x85 [s5x32, s5x66, s5x128, s5x130, s5x132, s5x133]
    (moreKids b5x32 (moreKids b5x66 (moreKids b5x128 (moreKids b5x130 (moreKids b5x132 (moreKids b5x133 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x86 : loses 6 s6x86 :=
  certify 5 s6x86 [s5x14, s5x113]
    (moreKids b5x14 (moreKids b5x113 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x87 : loses 6 s6x87 :=
  certify 5 s6x87 [s5x33, s5x67, s5x119, s5x134]
    (moreKids b5x33 (moreKids b5x67 (moreKids b5x119 (moreKids b5x134 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x88 : loses 6 s6x88 :=
  certify 5 s6x88 [s5x135]
    (moreKids b5x135 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x89 : loses 6 s6x89 :=
  certify 5 s6x89 [s5x100, s5x134, s5x135]
    (moreKids b5x100 (moreKids b5x134 (moreKids b5x135 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x90 : loses 6 s6x90 :=
  certify 5 s6x90 [s5x93, s5x136, s5x137, s5x138]
    (moreKids b5x93 (moreKids b5x136 (moreKids b5x137 (moreKids b5x138 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x91 : loses 6 s6x91 :=
  certify 5 s6x91 [s5x94, s5x101, s5x126, s5x136, s5x139, s5x140]
    (moreKids b5x94 (moreKids b5x101 (moreKids b5x126 (moreKids b5x136 (moreKids b5x139 (moreKids b5x140 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x92 : loses 6 s6x92 :=
  certify 5 s6x92 [s5x34, s5x68, s5x102, s5x129, s5x137, s5x139]
    (moreKids b5x34 (moreKids b5x68 (moreKids b5x102 (moreKids b5x129 (moreKids b5x137 (moreKids b5x139 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x93 : loses 6 s6x93 :=
  certify 5 s6x93 [s5x35, s5x69, s5x103, s5x131, s5x138, s5x139]
    (moreKids b5x35 (moreKids b5x69 (moreKids b5x103 (moreKids b5x131 (moreKids b5x138 (moreKids b5x139 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x94 : loses 6 s6x94 :=
  certify 5 s6x94 [s5x36, s5x70, s5x132, s5x140]
    (moreKids b5x36 (moreKids b5x70 (moreKids b5x132 (moreKids b5x140 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x95 : loses 6 s6x95 :=
  certify 5 s6x95 [s5x37, s5x71, s5x115, s5x141]
    (moreKids b5x37 (moreKids b5x71 (moreKids b5x115 (moreKids b5x141 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x96 : loses 6 s6x96 :=
  certify 5 s6x96 [s5x38, s5x72, s5x115, s5x142]
    (moreKids b5x38 (moreKids b5x72 (moreKids b5x115 (moreKids b5x142 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x97 : loses 6 s6x97 :=
  certify 5 s6x97 [s5x116, s5x143]
    (moreKids b5x116 (moreKids b5x143 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x98 : loses 6 s6x98 :=
  certify 5 s6x98 [s5x39, s5x73, s5x117, s5x144]
    (moreKids b5x39 (moreKids b5x73 (moreKids b5x117 (moreKids b5x144 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x99 : loses 6 s6x99 :=
  certify 5 s6x99 [s5x118, s5x141, s5x142, s5x143, s5x144]
    (moreKids b5x118 (moreKids b5x141 (moreKids b5x142 (moreKids b5x143 (moreKids b5x144 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x100 : loses 6 s6x100 :=
  certify 5 s6x100 [s5x74, s5x119, s5x145]
    (moreKids b5x74 (moreKids b5x119 (moreKids b5x145 (noKids 5))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x101 : loses 6 s6x101 :=
  certify 5 s6x101 [s5x100, s5x134]
    (moreKids b5x100 (moreKids b5x134 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x102 : loses 6 s6x102 :=
  certify 5 s6x102 [s5x15, s5x95, s5x135, s5x136, s5x146, s5x147, s5x148, s5x149]
    (moreKids b5x15 (moreKids b5x95 (moreKids b5x135 (moreKids b5x136 (moreKids b5x146 (moreKids b5x147 (moreKids b5x148 (moreKids b5x149 (noKids 5)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x103 : loses 6 s6x103 :=
  certify 5 s6x103 [s5x51]
    (moreKids b5x51 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x104 : loses 6 s6x104 :=
  certify 5 s6x104 [s5x57]
    (moreKids b5x57 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x105 : loses 6 s6x105 :=
  certify 5 s6x105 [s5x137, s5x148, s5x150, s5x151]
    (moreKids b5x137 (moreKids b5x148 (moreKids b5x150 (moreKids b5x151 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x106 : loses 6 s6x106 :=
  certify 5 s6x106 [s5x96, s5x147, s5x150, s5x152, s5x153]
    (moreKids b5x96 (moreKids b5x147 (moreKids b5x150 (moreKids b5x152 (moreKids b5x153 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x107 : loses 6 s6x107 :=
  certify 5 s6x107 [s5x97, s5x138, s5x148, s5x152, s5x154]
    (moreKids b5x97 (moreKids b5x138 (moreKids b5x148 (moreKids b5x152 (moreKids b5x154 (noKids 5))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x108 : loses 6 s6x108 :=
  certify 5 s6x108 [s5x149, s5x151, s5x153, s5x154]
    (moreKids b5x149 (moreKids b5x151 (moreKids b5x153 (moreKids b5x154 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x109 : loses 6 s6x109 :=
  certify 5 s6x109 [s5x114]
    (moreKids b5x114 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x110 : loses 6 s6x110 :=
  certify 5 s6x110 [s5x84, s5x121]
    (moreKids b5x84 (moreKids b5x121 (noKids 5)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x111 : loses 6 s6x111 :=
  certify 5 s6x111 [s5x98, s5x101, s5x122, s5x149, s5x155, s5x156]
    (moreKids b5x98 (moreKids b5x101 (moreKids b5x122 (moreKids b5x149 (moreKids b5x155 (moreKids b5x156 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x112 : loses 6 s6x112 :=
  certify 5 s6x112 [s5x40, s5x75, s5x102, s5x123, s5x151, s5x156]
    (moreKids b5x40 (moreKids b5x75 (moreKids b5x102 (moreKids b5x123 (moreKids b5x151 (moreKids b5x156 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x113 : loses 6 s6x113 :=
  certify 5 s6x113 [s5x41, s5x76, s5x153, s5x155]
    (moreKids b5x41 (moreKids b5x76 (moreKids b5x153 (moreKids b5x155 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x114 : loses 6 s6x114 :=
  certify 5 s6x114 [s5x42, s5x77, s5x103, s5x124, s5x154, s5x156]
    (moreKids b5x42 (moreKids b5x77 (moreKids b5x103 (moreKids b5x124 (moreKids b5x154 (moreKids b5x156 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x115 : loses 6 s6x115 :=
  certify 5 s6x115 [s5x56, s5x104, s5x125, s5x146]
    (moreKids b5x56 (moreKids b5x104 (moreKids b5x125 (moreKids b5x146 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x116 : loses 6 s6x116 :=
  certify 5 s6x116 [s5x99, s5x105, s5x126, s5x147, s5x155, s5x157, s5x158]
    (moreKids b5x99 (moreKids b5x105 (moreKids b5x126 (moreKids b5x147 (moreKids b5x155 (moreKids b5x157 (moreKids b5x158 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x117 : loses 6 s6x117 :=
  certify 5 s6x117 [s5x106, s5x127, s5x139, s5x148, s5x156, s5x157, s5x159]
    (moreKids b5x106 (moreKids b5x127 (moreKids b5x139 (moreKids b5x148 (moreKids b5x156 (moreKids b5x157 (moreKids b5x159 (noKids 5))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x118 : loses 6 s6x118 :=
  certify 5 s6x118 [s5x107, s5x128, s5x140, s5x149, s5x158, s5x159]
    (moreKids b5x107 (moreKids b5x128 (moreKids b5x140 (moreKids b5x149 (moreKids b5x158 (moreKids b5x159 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x119 : loses 6 s6x119 :=
  certify 5 s6x119 [s5x43, s5x78, s5x108, s5x129, s5x150, s5x157]
    (moreKids b5x43 (moreKids b5x78 (moreKids b5x108 (moreKids b5x129 (moreKids b5x150 (moreKids b5x157 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x120 : loses 6 s6x120 :=
  certify 5 s6x120 [s5x109, s5x130, s5x151, s5x159]
    (moreKids b5x109 (moreKids b5x130 (moreKids b5x151 (moreKids b5x159 (noKids 5)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x121 : loses 6 s6x121 :=
  certify 5 s6x121 [s5x44, s5x79, s5x110, s5x131, s5x152, s5x157]
    (moreKids b5x44 (moreKids b5x79 (moreKids b5x110 (moreKids b5x131 (moreKids b5x152 (moreKids b5x157 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x122 : loses 6 s6x122 :=
  certify 5 s6x122 [s5x45, s5x80, s5x111, s5x132, s5x153, s5x158]
    (moreKids b5x45 (moreKids b5x80 (moreKids b5x111 (moreKids b5x132 (moreKids b5x153 (moreKids b5x158 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x123 : loses 6 s6x123 :=
  certify 5 s6x123 [s5x46, s5x81, s5x112, s5x133, s5x154, s5x159]
    (moreKids b5x46 (moreKids b5x81 (moreKids b5x112 (moreKids b5x133 (moreKids b5x154 (moreKids b5x159 (noKids 5)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x124 : loses 6 s6x124 :=
  certify 5 s6x124 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x125 : loses 6 s6x125 :=
  certify 5 s6x125 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x126 : loses 6 s6x126 :=
  certify 5 s6x126 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x127 : loses 6 s6x127 :=
  certify 5 s6x127 [s5x160]
    (moreKids b5x160 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x128 : loses 6 s6x128 :=
  certify 5 s6x128 [s5x160]
    (moreKids b5x160 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x129 : loses 6 s6x129 :=
  certify 5 s6x129 [s5x161]
    (moreKids b5x161 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x130 : loses 6 s6x130 :=
  certify 5 s6x130 [s5x161]
    (moreKids b5x161 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x131 : loses 6 s6x131 :=
  certify 5 s6x131 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x132 : loses 6 s6x132 :=
  certify 5 s6x132 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x133 : loses 6 s6x133 :=
  certify 5 s6x133 [s5x160]
    (moreKids b5x160 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x134 : loses 6 s6x134 :=
  certify 5 s6x134 []
    (noKids 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x135 : loses 6 s6x135 :=
  certify 5 s6x135 [s5x161]
    (moreKids b5x161 (noKids 5))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5, s6x6, s6x7]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  certify 6 s7x1 [s6x8, s6x9, s6x10, s6x11, s6x12, s6x13, s6x14, s6x15, s6x16, s6x17, s6x18, s6x19, s6x20, s6x21, s6x22, s6x23]
    (moreKids b6x8 (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  certify 6 s7x2 [s6x24, s6x25, s6x26]
    (moreKids b6x24 (moreKids b6x25 (moreKids b6x26 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  certify 6 s7x3 [s6x15, s6x27, s6x28, s6x29, s6x30]
    (moreKids b6x15 (moreKids b6x27 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  certify 6 s7x4 [s6x19, s6x31, s6x32, s6x33, s6x34, s6x35]
    (moreKids b6x19 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (moreKids b6x34 (moreKids b6x35 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  certify 6 s7x5 [s6x36, s6x37, s6x38, s6x39, s6x40, s6x41, s6x42, s6x43, s6x44, s6x45, s6x46, s6x47, s6x48]
    (moreKids b6x36 (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (moreKids b6x40 (moreKids b6x41 (moreKids b6x42 (moreKids b6x43 (moreKids b6x44 (moreKids b6x45 (moreKids b6x46 (moreKids b6x47 (moreKids b6x48 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  certify 6 s7x6 [s6x24, s6x49, s6x50]
    (moreKids b6x24 (moreKids b6x49 (moreKids b6x50 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  certify 6 s7x7 [s6x51, s6x52, s6x53]
    (moreKids b6x51 (moreKids b6x52 (moreKids b6x53 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  certify 6 s7x8 [s6x20, s6x48, s6x54, s6x55, s6x56, s6x57, s6x58, s6x59, s6x60, s6x61]
    (moreKids b6x20 (moreKids b6x48 (moreKids b6x54 (moreKids b6x55 (moreKids b6x56 (moreKids b6x57 (moreKids b6x58 (moreKids b6x59 (moreKids b6x60 (moreKids b6x61 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  certify 6 s7x9 [s6x4, s6x8, s6x25, s6x27, s6x31, s6x49, s6x54, s6x62, s6x63, s6x64, s6x65, s6x66, s6x67, s6x68, s6x69, s6x70]
    (moreKids b6x4 (moreKids b6x8 (moreKids b6x25 (moreKids b6x27 (moreKids b6x31 (moreKids b6x49 (moreKids b6x54 (moreKids b6x62 (moreKids b6x63 (moreKids b6x64 (moreKids b6x65 (moreKids b6x66 (moreKids b6x67 (moreKids b6x68 (moreKids b6x69 (moreKids b6x70 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  certify 6 s7x10 [s6x4, s6x9, s6x36, s6x71, s6x72]
    (moreKids b6x4 (moreKids b6x9 (moreKids b6x36 (moreKids b6x71 (moreKids b6x72 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  certify 6 s7x11 [s6x10, s6x73, s6x74]
    (moreKids b6x10 (moreKids b6x73 (moreKids b6x74 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  certify 6 s7x12 [s6x5, s6x11, s6x26, s6x28, s6x32, s6x37, s6x50, s6x51, s6x55, s6x75, s6x76, s6x77, s6x78, s6x79, s6x80, s6x81, s6x82, s6x83, s6x84, s6x85]
    (moreKids b6x5 (moreKids b6x11 (moreKids b6x26 (moreKids b6x28 (moreKids b6x32 (moreKids b6x37 (moreKids b6x50 (moreKids b6x51 (moreKids b6x55 (moreKids b6x75 (moreKids b6x76 (moreKids b6x77 (moreKids b6x78 (moreKids b6x79 (moreKids b6x80 (moreKids b6x81 (moreKids b6x82 (moreKids b6x83 (moreKids b6x84 (moreKids b6x85 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  certify 6 s7x13 [s6x5, s6x12, s6x38, s6x71, s6x86]
    (moreKids b6x5 (moreKids b6x12 (moreKids b6x38 (moreKids b6x71 (moreKids b6x86 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  certify 6 s7x14 [s6x13, s6x39, s6x62, s6x87, s6x88, s6x89]
    (moreKids b6x13 (moreKids b6x39 (moreKids b6x62 (moreKids b6x87 (moreKids b6x88 (moreKids b6x89 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  certify 6 s7x15 [s6x14, s6x40, s6x56, s6x63, s6x83, s6x90, s6x91, s6x92, s6x93, s6x94]
    (moreKids b6x14 (moreKids b6x40 (moreKids b6x56 (moreKids b6x63 (moreKids b6x83 (moreKids b6x90 (moreKids b6x91 (moreKids b6x92 (moreKids b6x93 (moreKids b6x94 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  certify 6 s7x16 [s6x15, s6x41, s6x75, s6x95, s6x96, s6x97, s6x98, s6x99]
    (moreKids b6x15 (moreKids b6x41 (moreKids b6x75 (moreKids b6x95 (moreKids b6x96 (moreKids b6x97 (moreKids b6x98 (moreKids b6x99 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  certify 6 s7x17 [s6x16, s6x42, s6x62, s6x87, s6x100, s6x101]
    (moreKids b6x16 (moreKids b6x42 (moreKids b6x62 (moreKids b6x87 (moreKids b6x100 (moreKids b6x101 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  certify 6 s7x18 [s6x6, s6x29, s6x34, s6x57, s6x88, s6x90, s6x102, s6x103, s6x104, s6x105, s6x106, s6x107, s6x108]
    (moreKids b6x6 (moreKids b6x29 (moreKids b6x34 (moreKids b6x57 (moreKids b6x88 (moreKids b6x90 (moreKids b6x102 (moreKids b6x103 (moreKids b6x104 (moreKids b6x105 (moreKids b6x106 (moreKids b6x107 (moreKids b6x108 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  certify 6 s7x19 [s6x17, s6x73, s6x109]
    (moreKids b6x17 (moreKids b6x73 (moreKids b6x109 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  certify 6 s7x20 [s6x52, s6x77, s6x110]
    (moreKids b6x52 (moreKids b6x77 (moreKids b6x110 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  certify 6 s7x21 [s6x18, s6x43, s6x58, s6x63, s6x78, s6x108, s6x111, s6x112, s6x113, s6x114]
    (moreKids b6x18 (moreKids b6x43 (moreKids b6x58 (moreKids b6x63 (moreKids b6x78 (moreKids b6x108 (moreKids b6x111 (moreKids b6x112 (moreKids b6x113 (moreKids b6x114 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  certify 6 s7x22 [s6x7, s6x53, s6x59, s6x64, s6x72, s6x74, s6x79, s6x86, s6x89, s6x91, s6x99, s6x101, s6x102, s6x109, s6x110, s6x111, s6x115, s6x116, s6x117, s6x118]
    (moreKids b6x7 (moreKids b6x53 (moreKids b6x59 (moreKids b6x64 (moreKids b6x72 (moreKids b6x74 (moreKids b6x79 (moreKids b6x86 (moreKids b6x89 (moreKids b6x91 (moreKids b6x99 (moreKids b6x101 (moreKids b6x102 (moreKids b6x109 (moreKids b6x110 (moreKids b6x111 (moreKids b6x115 (moreKids b6x116 (moreKids b6x117 (moreKids b6x118 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  certify 6 s7x23 [s6x30, s6x65, s6x80, s6x99, s6x103]
    (moreKids b6x30 (moreKids b6x65 (moreKids b6x80 (moreKids b6x99 (moreKids b6x103 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  certify 6 s7x24 [s6x19, s6x35, s6x44, s6x66, s6x81, s6x104]
    (moreKids b6x19 (moreKids b6x35 (moreKids b6x44 (moreKids b6x66 (moreKids b6x81 (moreKids b6x104 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  certify 6 s7x25 [s6x20, s6x45, s6x67, s6x82, s6x92, s6x105, s6x112, s6x117, s6x119, s6x120]
    (moreKids b6x20 (moreKids b6x45 (moreKids b6x67 (moreKids b6x82 (moreKids b6x92 (moreKids b6x105 (moreKids b6x112 (moreKids b6x117 (moreKids b6x119 (moreKids b6x120 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  certify 6 s7x26 [s6x21, s6x46, s6x60, s6x68, s6x83, s6x106, s6x113, s6x116, s6x119, s6x121, s6x122]
    (moreKids b6x21 (moreKids b6x46 (moreKids b6x60 (moreKids b6x68 (moreKids b6x83 (moreKids b6x106 (moreKids b6x113 (moreKids b6x116 (moreKids b6x119 (moreKids b6x121 (moreKids b6x122 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  certify 6 s7x27 [s6x22, s6x47, s6x61, s6x69, s6x84, s6x93, s6x107, s6x114, s6x117, s6x121, s6x123]
    (moreKids b6x22 (moreKids b6x47 (moreKids b6x61 (moreKids b6x69 (moreKids b6x84 (moreKids b6x93 (moreKids b6x107 (moreKids b6x114 (moreKids b6x117 (moreKids b6x121 (moreKids b6x123 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  certify 6 s7x28 [s6x23, s6x48, s6x70, s6x85, s6x94, s6x108, s6x118, s6x120, s6x122, s6x123]
    (moreKids b6x23 (moreKids b6x48 (moreKids b6x70 (moreKids b6x85 (moreKids b6x94 (moreKids b6x108 (moreKids b6x118 (moreKids b6x120 (moreKids b6x122 (moreKids b6x123 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  certify 6 s7x29 [s6x124, s6x125, s6x126]
    (moreKids b6x124 (moreKids b6x125 (moreKids b6x126 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  certify 6 s7x30 [s6x127, s6x128]
    (moreKids b6x127 (moreKids b6x128 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  certify 6 s7x31 [s6x129, s6x130]
    (moreKids b6x129 (moreKids b6x130 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  certify 6 s7x32 [s6x124, s6x131, s6x132]
    (moreKids b6x124 (moreKids b6x131 (moreKids b6x132 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  certify 6 s7x33 [s6x125, s6x127, s6x133, s6x134]
    (moreKids b6x125 (moreKids b6x127 (moreKids b6x133 (moreKids b6x134 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  certify 6 s7x34 [s6x129, s6x135]
    (moreKids b6x129 (moreKids b6x135 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  certify 6 s7x35 [s6x128, s6x133]
    (moreKids b6x128 (moreKids b6x133 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  certify 6 s7x36 [s6x130, s6x131, s6x134, s6x135]
    (moreKids b6x130 (moreKids b6x131 (moreKids b6x134 (moreKids b6x135 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  certify 6 s7x37 [s6x132]
    (moreKids b6x132 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  certify 6 s7x38 [s6x126]
    (moreKids b6x126 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2, s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9, s7x10, s7x11, s7x12, s7x13, s7x14, s7x15, s7x16, s7x17, s7x18, s7x19, s7x20, s7x21, s7x22, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (moreKids b7x10 (moreKids b7x11 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (noKids 7))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x29, s7x30, s7x31, s7x32, s7x33, s7x34, s7x35, s7x36, s7x37, s7x38]
    (moreKids b7x29 (moreKids b7x30 (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (moreKids b7x37 (moreKids b7x38 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size40309

namespace Size40309
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 8 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 5) => (40309 : ℕ).testBit (5*u.val+v.val)) C) :=
  initialLoss [s8x0, s8x1]
    (moreKids b8x0 (moreKids b8x1 (noKids 8)))
    (by decide +kernel)


end Size40309

end PEqualNP.Outside.L_meta_100232

theorem PEqualNP.Outside.L_meta_100232 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40309 : ℕ).testBit (5 * u.val + v.val)) 8)) :=
  PEqualNP.Outside.L_meta_100232.Size40309.lower
