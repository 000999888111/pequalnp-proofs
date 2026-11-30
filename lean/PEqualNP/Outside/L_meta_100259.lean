import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100259

namespace Size13300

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

abbrev W := BitVec 162

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 81 := ((x >>> 81) &&& ~~~x).setWidth 81

def cuts (ws : List W) : BitVec 81 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 81) ++ (0 : BitVec 81)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffffe070381c0e070381c0e07, 0xfffffffff0000000180c06030180c0603018, 0x3ffff0000000000000001e0f0783c1e0f0783c1e0, 0x1ff0000001ff000000001008040201008040201, 0x3fe0000003fe00000000002010080402010080402, 0x7fc000000003fe20100804020100804020, 0xff8000000000000044221108844221108844, 0x7fc0088442211088442211088, 0xff8000110884422110884422110]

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

def differs (i : Fin 81) (w : W) : Prop :=
  w.getLsbD (81 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 81) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 81 + i.val < 162 := by omega
  have h₂ : i.val < 162 := by omega
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (81 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (81 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 81, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 81) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 162 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 81)[j]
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
  z == 0 || z == BitVec.allOnes 162 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 162) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 162) :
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
    · exact ⟨BitVec.allOnes 162, by simp [oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 162 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 162 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 162 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 162 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 162) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 162 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u : Fin 3) (v : Fin 6) : Bool := (13300 : ℕ).testBit (6*u.val + v.val)
def posL : List (Fin 3 × Fin 6) := [(0, 2), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
def negL : List (Fin 3 × Fin 6) := [(0, 0), (0, 1), (0, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5)]
def samp (k : Fin 162) : Fin 3 × Fin 6 :=
  if k.val < 81 then negL.getD (k.val % 9) (0,0) else posL.getD ((k.val-81)/9) (0,0)
theorem input_rows : ∀ k : Fin 162,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 162, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 162) :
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

end Size13300

namespace Size13300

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

end Size13300

namespace Size13300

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
      PEqualNP.Represents.Represents (fun (u : Fin 3) (v : Fin 6) => (13300 : ℕ).testBit (6 * u.val + v.val)) C) := by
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

end Size13300

namespace Size13300
def w16 : W := 0x7fc0000000000000000000000
def w32 : W := 0xff8000000000000000000000000
def w48 : W := 0xffffc0000000000000000000000
def w52 : W := 0xffffffe00000000000000000000
def w63 : W := 0xffffffe070381c0e070381c0e07
def w512 : W := 0xff8000000000000000000000000000000000
def w575 : W := 0xff8000000ffffffe070381c0e070381c0e07
def w4032 : W := 0xfffffffff0000000180c06030180c0603018
def w4048 : W := 0xfffffffff007fc00180c06030180c0603018
def w4064 : W := 0xfffffffffff80000180c06030180c0603018
def w4080 : W := 0xfffffffffffffc00180c06030180c0603018
def w4161 : W := 0x1ff0000001ff000000001008040201008040201
def w4223 : W := 0x1ff0000001ffffffffe070381c0e070381c0e07
def w4673 : W := 0x1ffff80001ff000000001008040201008040201
def w4735 : W := 0x1ffff80001ffffffffe070381c0e070381c0e07
def w8322 : W := 0x3fe0000003fe00000000002010080402010080402
def w8383 : W := 0x3fe0000003fe00ffffffe070381c0e070381c0e07
def w8834 : W := 0x3fe00ff803fe00000000002010080402010080402
def w8895 : W := 0x3fe00ff803fe00ffffffe070381c0e070381c0e07
def w12288 : W := 0x3ffff000000000000000000000000000000000000
def w12480 : W := 0x3ffff00003ffff000000000000000000000000000
def w12483 : W := 0x3ffff00003ffff0000000030180c06030180c0603
def w12543 : W := 0x3ffff00003ffffffffffe070381c0e070381c0e07
def w12995 : W := 0x3ffffff803ffff0000000030180c06030180c0603
def w16320 : W := 0x3fffffffffffff0000000180c06030180c0603018
def w16644 : W := 0x7fc000000003fe20100804020100804020
def w16660 : W := 0x7fc0000007fffe20100804020100804020
def w16676 : W := 0x7fc0000ff803fe20100804020100804020
def w16692 : W := 0x7fc0000ffffffe20100804020100804020
def w17156 : W := 0xffffc000000003fe20100804020100804020
def w28932 : W := 0x3ffff007fc000000003fe20100804020100804020
def w33288 : W := 0xff8000000000000044221108844221108844
def w33343 : W := 0xff8000000ffffffe472391c8e472391c8e47
def w37449 : W := 0x1ffff80001ff000000045229148a45229148a45
def w37503 : W := 0x1ffff80001ffffffffe472391c8e472391c8e47
def w41610 : W := 0x3fe00ff803fe00000000046231188c46231188c46
def w41663 : W := 0x3fe00ff803fe00ffffffe472391c8e472391c8e47
def w45576 : W := 0x3ffffff8000000000000044221108844221108844
def w45771 : W := 0x3ffffff803ffff0000000472391c8e472391c8e47
def w45823 : W := 0x3ffffff803ffffffffffe472391c8e472391c8e47
def w49932 : W := 0xffffc000000003fe6432190c86432190c864
def w66576 : W := 0x7fc0088442211088442211088
def w66608 : W := 0xffffc0088442211088442211088
def w69584 : W := 0xfffffffff007fc00984c26130984c2613098
def w69616 : W := 0xfffffffffffffc00984c26130984c2613098
def w78864 : W := 0x3ffff000000000007fc0088442211088442211088
def w83220 : W := 0x7fc0000007fffea8542a150a8542a150a8
def w133152 : W := 0xff8000110884422110884422110
def w133168 : W := 0xffffc0110884422110884422110
def w135136 : W := 0xfffffffffff80001188c46231188c4623118
def w135152 : W := 0xfffffffffffffc01188c46231188c4623118
def w145440 : W := 0x3ffff000000000ff8000110884422110884422110
def w149796 : W := 0x7fc0000ff803ff30984c26130984c26130
def w199728 : W := 0xffffc0198cc6633198cc6633198
def w200688 : W := 0xfffffffffffffc0198cc6633198cc6633198
def w216372 : W := 0x7fc0000fffffffb8dc6e371b8dc6e371b8
def w258048 : W := 0x3ffff0000000000000001e0f0783c1e0f0783c1e0
def w258064 : W := 0x3ffff000000000007fc01e0f0783c1e0f0783c1e0
def w258080 : W := 0x3ffff000000000ff80001e0f0783c1e0f0783c1e0
def w258096 : W := 0x3ffff000000000ffffc01e0f0783c1e0f0783c1e0
def w258308 : W := 0x3ffff007fc000000003ffe0f0783c1e0f0783c1e0
def w258324 : W := 0x3ffff007fc0000007ffffe0f0783c1e0f0783c1e0
def w258340 : W := 0x3ffff007fc0000ff803ffe0f0783c1e0f0783c1e0
def w258560 : W := 0x3ffffff80000000000001e0f0783c1e0f0783c1e0
def w258568 : W := 0x3ffffff80000000000001e4f2793c9e4f2793c9e4
def w258820 : W := 0x3ffffffffc000000003ffe0f0783c1e0f0783c1e0
def w258828 : W := 0x3ffffffffc000000003ffe4f2793c9e4f2793c9e4
def w259088 : W := 0x3ffff000000000007fc01e8f47a3d1e8f47a3d1e8
def w259120 : W := 0x3ffff000000000ffffc01e8f47a3d1e8f47a3d1e8
def w259348 : W := 0x3ffff007fc0000007ffffe8f47a3d1e8f47a3d1e8
def w260128 : W := 0x3ffff000000000ff80001f0f87c3e1f0f87c3e1f0
def w260144 : W := 0x3ffff000000000ffffc01f0f87c3e1f0f87c3e1f0
def w260388 : W := 0x3ffff007fc0000ff803fff0f87c3e1f0f87c3e1f0
def w261168 : W := 0x3ffff000000000ffffc01f8fc7e3f1f8fc7e3f1f8
def w261428 : W := 0x3ffff007fc0000ffffffff8fc7e3f1f8fc7e3f1f8
def w262080 : W := 0x3fffffffffffff0000001f8fc7e3f1f8fc7e3f1f8
def w262096 : W := 0x3fffffffffffff007fc01f8fc7e3f1f8fc7e3f1f8
def w262112 : W := 0x3fffffffffffffff80001f8fc7e3f1f8fc7e3f1f8
def w262128 : W := 0x3fffffffffffffffffc01f8fc7e3f1f8fc7e3f1f8
def s6x0 : List W := [w63, w16692, w33288, w4032, w4161, w8322, w258048]
def s6x1 : List W := [w63, w16644, w33288, w4080, w4161, w8322, w258048]
def s6x2 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w258096]
def s6x3 : List W := [w48, w16644, w33343, w4032, w4161, w8322, w258048]
def s6x4 : List W := [w48, w16644, w33288, w4032, w4223, w8322, w258048]
def s6x5 : List W := [w48, w16644, w33288, w4032, w4161, w8383, w258048]
def s6x6 : List W := [w48, w63, w33288, w4032, w4161, w8322, w258308]
def s6x7 : List W := [w48, w63, w16644, w4032, w4161, w8322, w258568]
def s6x8 : List W := [w48, w63, w16644, w33288, w4032, w258048, w12483]
def s6x9 : List W := [w52, w16644, w33288, w4032, w4161, w8322, w258048]
def s6x10 : List W := [w16644, w216372, w33343, w4032, w4161, w8322, w258048]
def s6x11 : List W := [w16644, w216372, w33288, w4032, w4223, w8322, w258048]
def s6x12 : List W := [w16644, w216372, w33288, w4032, w4161, w8383, w258048]
def s6x13 : List W := [w63, w216372, w49932, w4032, w4161, w8322, w258048]
def s6x14 : List W := [w63, w216372, w33288, w4032, w4161, w8322, w258308]
def s6x15 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w261428]
def s6x16 : List W := [w63, w16644, w216372, w4032, w4161, w8322, w258568]
def s6x17 : List W := [w63, w16644, w216372, w33288, w4032, w258048, w12483]
def s6x18 : List W := [w16644, w33343, w200688, w4161, w8322, w258048]
def s6x19 : List W := [w63, w16644, w33343, w200688, w4161, w8322, w258048]
def s6x20 : List W := [w16644, w33288, w33343, w200688, w4161, w8322, w258048]
def s6x21 : List W := [w16644, w33288, w200688, w4223, w8322, w258048]
def s6x22 : List W := [w63, w16644, w33288, w200688, w4223, w8322, w258048]
def s6x23 : List W := [w16644, w33288, w200688, w4161, w4223, w8322, w258048]
def s6x24 : List W := [w16644, w33288, w200688, w4161, w8383, w258048]
def s6x25 : List W := [w63, w16644, w33288, w200688, w4161, w8383, w258048]
def s6x26 : List W := [w16644, w33288, w200688, w4161, w8322, w8383, w258048]
def s6x27 : List W := [w63, w16644, w49932, w200688, w4161, w8322, w258048]
def s6x28 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w258308]
def s6x29 : List W := [w63, w16644, w512, w200688, w4161, w8322, w258048]
def s6x30 : List W := [w63, w16644, w200688, w4161, w37449, w8322, w258048]
def s6x31 : List W := [w63, w16644, w200688, w4161, w8322, w41610, w258048]
def s6x32 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w258568]
def s6x33 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w262128]
def s6x34 : List W := [w63, w16644, w33288, w200688, w258048, w12483]
def s6x35 : List W := [w63, w16644, w33288, w200688, w4161, w258048, w12483]
def s6x36 : List W := [w63, w16644, w33288, w200688, w8322, w258048, w12483]
def s6x37 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w261168]
def s6x38 : List W := [w199728, w16644, w33343, w200688, w4161, w8322, w258048]
def s6x39 : List W := [w199728, w16644, w33288, w200688, w4223, w8322, w258048]
def s6x40 : List W := [w199728, w16644, w33288, w200688, w4161, w8383, w258048]
def s6x41 : List W := [w199728, w63, w16644, w33288, w200688, w258048, w12483]
def s6x42 : List W := [w16644, w33343, w4032, w200688, w4161, w8322, w258048]
def s6x43 : List W := [w16644, w33288, w4032, w200688, w4223, w8322, w258048]
def s6x44 : List W := [w16644, w33288, w4032, w200688, w4161, w8383, w258048]
def s6x45 : List W := [w63, w33288, w4032, w200688, w4161, w8322, w258308]
def s6x46 : List W := [w63, w16644, w4032, w200688, w4161, w8322, w258568]
def s6x47 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w262080]
def s6x48 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w262128]
def s6x49 : List W := [w63, w16644, w33288, w4032, w200688, w258048, w12483]
def s6x50 : List W := [w63, w16644, w33343, w4032, w4161, w8322, w261168]
def s6x51 : List W := [w16644, w33288, w4032, w4223, w8322, w261168]
def s6x52 : List W := [w63, w16644, w33288, w4032, w4223, w8322, w261168]
def s6x53 : List W := [w16644, w33288, w4032, w4161, w4223, w8322, w261168]
def s6x54 : List W := [w16644, w33288, w4032, w4161, w8383, w261168]
def s6x55 : List W := [w63, w16644, w33288, w4032, w4161, w8383, w261168]
def s6x56 : List W := [w16644, w33288, w4032, w4161, w8322, w8383, w261168]
def s6x57 : List W := [w63, w16644, w49932, w4032, w4161, w8322, w261168]
def s6x58 : List W := [w63, w16644, w512, w4032, w4161, w8322, w261168]
def s6x59 : List W := [w63, w16644, w4032, w4161, w37449, w8322, w261168]
def s6x60 : List W := [w63, w16644, w4032, w4161, w8322, w41610, w261168]
def s6x61 : List W := [w63, w16644, w33288, w4032, w261168, w12483]
def s6x62 : List W := [w63, w16644, w33288, w4032, w4161, w261168, w12483]
def s6x63 : List W := [w63, w16644, w33288, w4032, w8322, w261168, w12483]
def s6x64 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w261168]
def s6x65 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w261168]
def s6x66 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w261168]
def s6x67 : List W := [w199728, w63, w16644, w33288, w4032, w261168, w12483]
def s6x68 : List W := [w16644, w33288, w4032, w4223, w8322, w258048, w261168]
def s6x69 : List W := [w16644, w33288, w4032, w4161, w8383, w258048, w261168]
def s6x70 : List W := [w63, w33288, w4032, w4161, w8322, w261168, w258308]
def s6x71 : List W := [w63, w16644, w4032, w4161, w8322, w261168, w258568]
def s6x72 : List W := [w63, w16644, w33288, w4032, w258048, w261168, w12483]
def s6x73 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w258308]
def s6x74 : List W := [w199728, w16644, w4032, w4161, w37503, w8322, w258048]
def s6x75 : List W := [w199728, w16644, w4032, w4161, w8322, w41663, w258048]
def s6x76 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w262080]
def s6x77 : List W := [w199728, w16644, w33343, w4032, w258048, w12483]
def s6x78 : List W := [w199728, w16644, w33343, w4032, w4161, w258048, w12483]
def s6x79 : List W := [w199728, w16644, w33343, w4032, w8322, w258048, w12483]
def s6x80 : List W := [w199728, w16644, w33343, w4032, w4223, w8322, w258048]
def s6x81 : List W := [w199728, w16644, w33343, w4032, w4161, w8383, w258048]
def s6x82 : List W := [w199728, w63, w33343, w4032, w4161, w8322, w258308]
def s6x83 : List W := [w199728, w63, w16644, w33343, w4032, w258048, w12483]
def s6x84 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w258568]
def s6x85 : List W := [w199728, w16644, w33288, w33343, w4032, w258048, w12483]
def s6x86 : List W := [w199728, w16644, w49932, w4032, w4223, w8322, w258048]
def s6x87 : List W := [w199728, w33288, w4032, w4223, w8322, w258308]
def s6x88 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w258308]
def s6x89 : List W := [w199728, w33288, w4032, w4223, w8322, w258048, w258308]
def s6x90 : List W := [w199728, w16644, w512, w4032, w4223, w8322, w258048]
def s6x91 : List W := [w199728, w16644, w4032, w4223, w37503, w8322, w258048]
def s6x92 : List W := [w199728, w16644, w4032, w4223, w8322, w41610, w258048]
def s6x93 : List W := [w199728, w16644, w4032, w4223, w8322, w258048, w258568]
def s6x94 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w262080]
def s6x95 : List W := [w199728, w16644, w33288, w4032, w258048, w12543]
def s6x96 : List W := [w199728, w16644, w33288, w4032, w4223, w258048, w12543]
def s6x97 : List W := [w199728, w16644, w33288, w4032, w8322, w258048, w12543]
def s6x98 : List W := [w199728, w16644, w33288, w4032, w4223, w8383, w258048]
def s6x99 : List W := [w199728, w63, w33288, w4032, w4223, w8322, w258308]
def s6x100 : List W := [w199728, w63, w16644, w33288, w4032, w258048, w12543]
def s6x101 : List W := [w199728, w33288, w4032, w4161, w4223, w8322, w258308]
def s6x102 : List W := [w199728, w16644, w4032, w4223, w37449, w8322, w258048]
def s6x103 : List W := [w199728, w16644, w4032, w4161, w4223, w8322, w258568]
def s6x104 : List W := [w199728, w16644, w33288, w4032, w4223, w258048, w12483]
def s6x105 : List W := [w199728, w16644, w33288, w4032, w4161, w258048, w12543]
def s6x106 : List W := [w199728, w16644, w49932, w4032, w4161, w8383, w258048]
def s6x107 : List W := [w199728, w33288, w4032, w4161, w8383, w258308]
def s6x108 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w258308]
def s6x109 : List W := [w199728, w33288, w4032, w4161, w8383, w258048, w258308]
def s6x110 : List W := [w199728, w16644, w512, w4032, w4161, w8383, w258048]
def s6x111 : List W := [w199728, w16644, w4032, w4161, w37449, w8383, w258048]
def s6x112 : List W := [w199728, w16644, w4032, w4161, w8383, w41663, w258048]
def s6x113 : List W := [w199728, w16644, w4032, w4161, w8383, w258048, w258568]
def s6x114 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w262080]
def s6x115 : List W := [w199728, w16644, w33288, w4032, w8383, w258048, w12543]
def s6x116 : List W := [w199728, w63, w33288, w4032, w4161, w8383, w258308]
def s6x117 : List W := [w199728, w33288, w4032, w4161, w8322, w8383, w258308]
def s6x118 : List W := [w199728, w16644, w4032, w4161, w8383, w41610, w258048]
def s6x119 : List W := [w199728, w16644, w4032, w4161, w8322, w8383, w258568]
def s6x120 : List W := [w199728, w16644, w33288, w4032, w8383, w258048, w12483]
def s6x121 : List W := [w199728, w63, w49932, w4032, w4161, w8322, w258308]
def s6x122 : List W := [w199728, w63, w16644, w4032, w4161, w8322, w258828]
def s6x123 : List W := [w199728, w63, w16644, w49932, w4032, w258048, w12483]
def s6x124 : List W := [w63, w33288, w4032, w4161, w8322, w258308, w261428]
def s6x125 : List W := [w199728, w63, w512, w4032, w4161, w8322, w258308]
def s6x126 : List W := [w199728, w63, w4032, w4161, w37449, w8322, w258308]
def s6x127 : List W := [w199728, w63, w4032, w4161, w8322, w41610, w258308]
def s6x128 : List W := [w199728, w63, w4032, w4161, w8322, w258308, w258828]
def s6x129 : List W := [w199728, w63, w33288, w4032, w12483, w258308]
def s6x130 : List W := [w199728, w63, w33288, w4032, w4161, w12483, w258308]
def s6x131 : List W := [w199728, w63, w33288, w4032, w8322, w12483, w258308]
def s6x132 : List W := [w199728, w63, w16644, w33288, w4032, w12483, w258308]
def s6x133 : List W := [w199728, w63, w4032, w4161, w8322, w258308, w258568]
def s6x134 : List W := [w199728, w63, w33288, w4032, w258048, w12483, w258308]
def s6x135 : List W := [w199728, w16644, w575, w4032, w4161, w8322, w258048]
def s6x136 : List W := [w199728, w63, w17156, w4032, w4161, w8322, w258048]
def s6x137 : List W := [w199728, w63, w16644, w4032, w4673, w8322, w258048]
def s6x138 : List W := [w199728, w63, w16644, w4032, w4161, w8834, w258048]
def s6x139 : List W := [w199728, w63, w16644, w4032, w4161, w8322, w258560]
def s6x140 : List W := [w199728, w63, w16644, w512, w4032, w258048, w12483]
def s6x141 : List W := [w199728, w63, w16644, w4032, w37449, w258048, w12483]
def s6x142 : List W := [w199728, w63, w16644, w4032, w41610, w258048, w12483]
def s6x143 : List W := [w199728, w63, w16644, w4032, w12483, w258568]
def s6x144 : List W := [w199728, w63, w16644, w4032, w4161, w12483, w258568]
def s6x145 : List W := [w199728, w63, w16644, w4032, w8322, w12483, w258568]
def s6x146 : List W := [w199728, w63, w16644, w33288, w4032, w12483, w258568]
def s6x147 : List W := [w199728, w63, w16644, w4032, w258048, w12483, w258568]
def s6x148 : List W := [w199728, w63, w16644, w33288, w4032, w12483, w262080]
def s6x149 : List W := [w199728, w16644, w33288, w4032, w258048, w12483, w12543]
def s6x150 : List W := [w199728, w63, w16644, w4032, w258048, w12483, w45771]
def s6x151 : List W := [w199728, w63, w16644, w33288, w4032, w12288, w12483]
def s6x152 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w258048]
def s6x153 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w261168]
def s6x154 : List W := [w199728, w16644, w33343, w69584, w4161, w8322, w258048]
def s6x155 : List W := [w199728, w16644, w33288, w69584, w4223, w8322, w258048]
def s6x156 : List W := [w199728, w16644, w33288, w69584, w4161, w8383, w258048]
def s6x157 : List W := [w199728, w63, w16644, w33288, w69584, w258048, w12483]
def s6x158 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w259088]
def s6x159 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w261168]
def s6x160 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w259088]
def s6x161 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w259088]
def s6x162 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w259088]
def s6x163 : List W := [w199728, w63, w16644, w33288, w4032, w259088, w12483]
def s6x164 : List W := [w66576, w16644, w33343, w200688, w4161, w8322, w258048]
def s6x165 : List W := [w66576, w16644, w33288, w200688, w4223, w8322, w258048]
def s6x166 : List W := [w66576, w16644, w33288, w200688, w4161, w8383, w258048]
def s6x167 : List W := [w66576, w63, w16644, w33288, w200688, w258048, w12483]
def s6x168 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w261168]
def s6x169 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w261168]
def s6x170 : List W := [w66576, w63, w16644, w33288, w4032, w261168, w12483]
def s6x171 : List W := [w66576, w199728, w16644, w33343, w4032, w258048, w12483]
def s6x172 : List W := [w66576, w199728, w33288, w4032, w4223, w8322, w258308]
def s6x173 : List W := [w66576, w199728, w16644, w33288, w4032, w258048, w12543]
def s6x174 : List W := [w66576, w199728, w33288, w4032, w4161, w8383, w258308]
def s6x175 : List W := [w66576, w199728, w63, w33288, w4032, w12483, w258308]
def s6x176 : List W := [w66576, w199728, w63, w16644, w4032, w12483, w258568]
def s6x177 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w261168]
def s6x178 : List W := [w199728, w16644, w33343, w135136, w4161, w8322, w258048]
def s6x179 : List W := [w199728, w16644, w33288, w135136, w4223, w8322, w258048]
def s6x180 : List W := [w199728, w16644, w33288, w135136, w4161, w8383, w258048]
def s6x181 : List W := [w199728, w63, w16644, w33288, w135136, w258048, w12483]
def s6x182 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w260128]
def s6x183 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w260128]
def s6x184 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w260128]
def s6x185 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w260128]
def s6x186 : List W := [w199728, w63, w16644, w33288, w4032, w260128, w12483]
def s6x187 : List W := [w133152, w16644, w33343, w200688, w4161, w8322, w258048]
def s6x188 : List W := [w133152, w16644, w33288, w200688, w4223, w8322, w258048]
def s6x189 : List W := [w133152, w16644, w33288, w200688, w4161, w8383, w258048]
def s6x190 : List W := [w133152, w63, w16644, w33288, w200688, w258048, w12483]
def s6x191 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w261168]
def s6x192 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w261168]
def s6x193 : List W := [w133152, w63, w16644, w33288, w4032, w261168, w12483]
def s6x194 : List W := [w133152, w199728, w16644, w33343, w4032, w258048, w12483]
def s6x195 : List W := [w133152, w199728, w33288, w4032, w4223, w8322, w258308]
def s6x196 : List W := [w133152, w199728, w16644, w33288, w4032, w258048, w12543]
def s6x197 : List W := [w133152, w199728, w33288, w4032, w4161, w8383, w258308]
def s6x198 : List W := [w133152, w199728, w63, w33288, w4032, w12483, w258308]
def s6x199 : List W := [w133152, w199728, w63, w16644, w4032, w12483, w258568]
def s6x200 : List W := [w63, w16644, w33288, w135152, w4161, w8322, w258048]
def s6x201 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w260144]
def s6x202 : List W := [w133168, w16644, w33343, w4032, w4161, w8322, w258048]
def s6x203 : List W := [w133168, w16644, w33288, w4032, w4223, w8322, w258048]
def s6x204 : List W := [w133168, w16644, w33288, w4032, w4161, w8383, w258048]
def s6x205 : List W := [w133168, w63, w33288, w4032, w4161, w8322, w258308]
def s6x206 : List W := [w133168, w63, w16644, w4032, w4161, w8322, w258568]
def s6x207 : List W := [w133168, w63, w16644, w33288, w4032, w258048, w12483]
def s6x208 : List W := [w63, w16660, w33288, w135136, w4161, w8322, w258048]
def s6x209 : List W := [w63, w16660, w33288, w4032, w4161, w8322, w260128]
def s6x210 : List W := [w133152, w16660, w33343, w4032, w4161, w8322, w258048]
def s6x211 : List W := [w133152, w16660, w33288, w4032, w4223, w8322, w258048]
def s6x212 : List W := [w133152, w16660, w33288, w4032, w4161, w8383, w258048]
def s6x213 : List W := [w133152, w63, w33288, w4032, w4161, w8322, w258324]
def s6x214 : List W := [w133152, w63, w16660, w4032, w4161, w8322, w258568]
def s6x215 : List W := [w133152, w63, w16660, w33288, w4032, w258048, w12483]
def s6x216 : List W := [w63, w16644, w33288, w4048, w4161, w8322, w260128]
def s6x217 : List W := [w133152, w16644, w33343, w4048, w4161, w8322, w258048]
def s6x218 : List W := [w133152, w16644, w33288, w4048, w4223, w8322, w258048]
def s6x219 : List W := [w133152, w16644, w33288, w4048, w4161, w8383, w258048]
def s6x220 : List W := [w133152, w63, w33288, w4048, w4161, w8322, w258308]
def s6x221 : List W := [w133152, w63, w16644, w4048, w4161, w8322, w258568]
def s6x222 : List W := [w133152, w63, w16644, w33288, w4048, w258048, w12483]
def s6x223 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w258064]
def s6x224 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w258064]
def s6x225 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w258064]
def s6x226 : List W := [w133152, w63, w16644, w33288, w4032, w258064, w12483]
def s6x227 : List W := [w16, w16644, w33343, w135136, w4161, w8322, w258048]
def s6x228 : List W := [w16, w16644, w33288, w135136, w4223, w8322, w258048]
def s6x229 : List W := [w16, w16644, w33288, w135136, w4161, w8383, w258048]
def s6x230 : List W := [w16, w63, w16644, w33288, w135136, w258048, w12483]
def s6x231 : List W := [w16, w16644, w33288, w4032, w4223, w8322, w260128]
def s6x232 : List W := [w16, w16644, w33288, w4032, w4161, w8383, w260128]
def s6x233 : List W := [w16, w63, w16644, w33288, w4032, w260128, w12483]
def s6x234 : List W := [w16, w133152, w16644, w33343, w4032, w258048, w12483]
def s6x235 : List W := [w16, w133152, w33288, w4032, w4223, w8322, w258308]
def s6x236 : List W := [w16, w133152, w16644, w33288, w4032, w258048, w12543]
def s6x237 : List W := [w16, w133152, w33288, w4032, w4161, w8383, w258308]
def s6x238 : List W := [w16, w133152, w63, w33288, w4032, w12483, w258308]
def s6x239 : List W := [w16, w133152, w63, w16644, w4032, w12483, w258568]
def s6x240 : List W := [w83220, w149796, w33343, w4032, w4161, w8322, w258048]
def s6x241 : List W := [w83220, w149796, w33288, w4032, w4223, w8322, w258048]
def s6x242 : List W := [w83220, w149796, w33288, w4032, w4161, w8383, w258048]
def s6x243 : List W := [w63, w149796, w33288, w4032, w4161, w8322, w259348]
def s6x244 : List W := [w63, w83220, w33288, w4032, w4161, w8322, w260388]
def s6x245 : List W := [w63, w83220, w149796, w4032, w4161, w8322, w258568]
def s6x246 : List W := [w63, w83220, w149796, w33288, w4032, w258048, w12483]
def s6x247 : List W := [w16644, w83220, w33343, w135136, w4161, w8322, w258048]
def s6x248 : List W := [w16644, w83220, w33288, w135136, w4223, w8322, w258048]
def s6x249 : List W := [w16644, w83220, w33288, w135136, w4161, w8383, w258048]
def s6x250 : List W := [w63, w83220, w49932, w135136, w4161, w8322, w258048]
def s6x251 : List W := [w63, w83220, w33288, w135136, w4161, w8322, w258308]
def s6x252 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w259348]
def s6x253 : List W := [w63, w16644, w83220, w33288, w135136, w258048, w12483]
def s6x254 : List W := [w16644, w83220, w33288, w4032, w4223, w8322, w260128]
def s6x255 : List W := [w16644, w83220, w33288, w4032, w4161, w8383, w260128]
def s6x256 : List W := [w63, w83220, w49932, w4032, w4161, w8322, w260128]
def s6x257 : List W := [w63, w16644, w83220, w33288, w4032, w260128, w12483]
def s6x258 : List W := [w133152, w83220, w33343, w4032, w4161, w8322, w258308]
def s6x259 : List W := [w133152, w16644, w83220, w33343, w4032, w258048, w12483]
def s6x260 : List W := [w133152, w83220, w49932, w4032, w4223, w8322, w258048]
def s6x261 : List W := [w133152, w83220, w33288, w4032, w4223, w8322, w258308]
def s6x262 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w259348]
def s6x263 : List W := [w133152, w16644, w83220, w33288, w4032, w258048, w12543]
def s6x264 : List W := [w133152, w83220, w49932, w4032, w4161, w8383, w258048]
def s6x265 : List W := [w133152, w83220, w33288, w4032, w4161, w8383, w258308]
def s6x266 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w259348]
def s6x267 : List W := [w133152, w63, w49932, w4032, w4161, w8322, w259348]
def s6x268 : List W := [w133152, w63, w83220, w4032, w4161, w8322, w258828]
def s6x269 : List W := [w133152, w63, w83220, w49932, w4032, w258048, w12483]
def s6x270 : List W := [w133152, w63, w83220, w33288, w4032, w12483, w258308]
def s6x271 : List W := [w133152, w63, w16644, w33288, w4032, w12483, w259348]
def s6x272 : List W := [w133152, w63, w16644, w83220, w4032, w12483, w258568]
def s6x273 : List W := [w63, w16676, w33288, w69584, w4161, w8322, w258048]
def s6x274 : List W := [w63, w16644, w33288, w69616, w4161, w8322, w258048]
def s6x275 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w258080]
def s6x276 : List W := [w32, w16644, w33343, w69584, w4161, w8322, w258048]
def s6x277 : List W := [w32, w16644, w33288, w69584, w4223, w8322, w258048]
def s6x278 : List W := [w32, w16644, w33288, w69584, w4161, w8383, w258048]
def s6x279 : List W := [w32, w63, w16644, w33288, w69584, w258048, w12483]
def s6x280 : List W := [w16644, w149796, w33343, w69584, w4161, w8322, w258048]
def s6x281 : List W := [w16644, w149796, w33288, w69584, w4223, w8322, w258048]
def s6x282 : List W := [w16644, w149796, w33288, w69584, w4161, w8383, w258048]
def s6x283 : List W := [w63, w149796, w49932, w69584, w4161, w8322, w258048]
def s6x284 : List W := [w63, w149796, w33288, w69584, w4161, w8322, w258308]
def s6x285 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w260388]
def s6x286 : List W := [w63, w16644, w149796, w33288, w69584, w258048, w12483]
def s6x287 : List W := [w16644, w33343, w69584, w200688, w4161, w8322, w258048]
def s6x288 : List W := [w16644, w33288, w69584, w200688, w4223, w8322, w258048]
def s6x289 : List W := [w16644, w33288, w69584, w200688, w4161, w8383, w258048]
def s6x290 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w262096]
def s6x291 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w262128]
def s6x292 : List W := [w63, w16644, w33288, w69584, w200688, w258048, w12483]
def s6x293 : List W := [w63, w16644, w33343, w69584, w4161, w8322, w260128]
def s6x294 : List W := [w16644, w33288, w69584, w4223, w8322, w260128]
def s6x295 : List W := [w63, w16644, w33288, w69584, w4223, w8322, w260128]
def s6x296 : List W := [w16644, w33288, w69584, w4161, w4223, w8322, w260128]
def s6x297 : List W := [w16644, w33288, w69584, w4161, w8383, w260128]
def s6x298 : List W := [w63, w16644, w33288, w69584, w4161, w8383, w260128]
def s6x299 : List W := [w16644, w33288, w69584, w4161, w8322, w8383, w260128]
def s6x300 : List W := [w63, w16644, w49932, w69584, w4161, w8322, w260128]
def s6x301 : List W := [w63, w16644, w512, w69584, w4161, w8322, w260128]
def s6x302 : List W := [w63, w16644, w69584, w4161, w37449, w8322, w260128]
def s6x303 : List W := [w63, w16644, w69584, w4161, w8322, w41610, w260128]
def s6x304 : List W := [w63, w16644, w33288, w69584, w260128, w12483]
def s6x305 : List W := [w63, w16644, w33288, w69584, w4161, w260128, w12483]
def s6x306 : List W := [w63, w16644, w33288, w69584, w8322, w260128, w12483]
def s6x307 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w260128]
def s6x308 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w260128]
def s6x309 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w260128]
def s6x310 : List W := [w133152, w63, w16644, w33288, w69584, w260128, w12483]
def s6x311 : List W := [w16644, w33288, w69584, w4223, w8322, w258048, w260128]
def s6x312 : List W := [w16644, w33288, w69584, w4161, w8383, w258048, w260128]
def s6x313 : List W := [w63, w16644, w33288, w69584, w258048, w260128, w12483]
def s6x314 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w258308]
def s6x315 : List W := [w133152, w16644, w69584, w4161, w37503, w8322, w258048]
def s6x316 : List W := [w133152, w16644, w69584, w4161, w8322, w41663, w258048]
def s6x317 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w262096]
def s6x318 : List W := [w133152, w16644, w33343, w69584, w258048, w12483]
def s6x319 : List W := [w133152, w16644, w33343, w69584, w4161, w258048, w12483]
def s6x320 : List W := [w133152, w16644, w33343, w69584, w8322, w258048, w12483]
def s6x321 : List W := [w133152, w16644, w33343, w69584, w4223, w8322, w258048]
def s6x322 : List W := [w133152, w16644, w33343, w69584, w4161, w8383, w258048]
def s6x323 : List W := [w133152, w63, w16644, w33343, w69584, w258048, w12483]
def s6x324 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w258568]
def s6x325 : List W := [w133152, w16644, w33288, w33343, w69584, w258048, w12483]
def s6x326 : List W := [w133152, w16644, w49932, w69584, w4223, w8322, w258048]
def s6x327 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w258308]
def s6x328 : List W := [w133152, w16644, w512, w69584, w4223, w8322, w258048]
def s6x329 : List W := [w133152, w16644, w69584, w4223, w37503, w8322, w258048]
def s6x330 : List W := [w133152, w16644, w69584, w4223, w8322, w41610, w258048]
def s6x331 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w262096]
def s6x332 : List W := [w133152, w16644, w33288, w69584, w258048, w12543]
def s6x333 : List W := [w133152, w16644, w33288, w69584, w4223, w258048, w12543]
def s6x334 : List W := [w133152, w16644, w33288, w69584, w8322, w258048, w12543]
def s6x335 : List W := [w133152, w16644, w33288, w69584, w4223, w8383, w258048]
def s6x336 : List W := [w133152, w63, w16644, w33288, w69584, w258048, w12543]
def s6x337 : List W := [w133152, w16644, w69584, w4223, w37449, w8322, w258048]
def s6x338 : List W := [w133152, w16644, w33288, w69584, w4223, w258048, w12483]
def s6x339 : List W := [w133152, w16644, w33288, w69584, w4161, w258048, w12543]
def s6x340 : List W := [w133152, w16644, w49932, w69584, w4161, w8383, w258048]
def s6x341 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w258308]
def s6x342 : List W := [w133152, w16644, w512, w69584, w4161, w8383, w258048]
def s6x343 : List W := [w133152, w16644, w69584, w4161, w37449, w8383, w258048]
def s6x344 : List W := [w133152, w16644, w69584, w4161, w8383, w41663, w258048]
def s6x345 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w262096]
def s6x346 : List W := [w133152, w16644, w33288, w69584, w8383, w258048, w12543]
def s6x347 : List W := [w133152, w16644, w69584, w4161, w8383, w41610, w258048]
def s6x348 : List W := [w133152, w16644, w33288, w69584, w8383, w258048, w12483]
def s6x349 : List W := [w133152, w63, w49932, w69584, w4161, w8322, w258308]
def s6x350 : List W := [w133152, w63, w16644, w49932, w69584, w258048, w12483]
def s6x351 : List W := [w133152, w63, w16644, w33288, w69584, w12483, w258308]
def s6x352 : List W := [w133152, w16644, w575, w69584, w4161, w8322, w258048]
def s6x353 : List W := [w133152, w63, w17156, w69584, w4161, w8322, w258048]
def s6x354 : List W := [w133152, w63, w16644, w69584, w4673, w8322, w258048]
def s6x355 : List W := [w133152, w63, w16644, w69584, w4161, w8834, w258048]
def s6x356 : List W := [w133152, w63, w16644, w512, w69584, w258048, w12483]
def s6x357 : List W := [w133152, w63, w16644, w69584, w37449, w258048, w12483]
def s6x358 : List W := [w133152, w63, w16644, w69584, w41610, w258048, w12483]
def s6x359 : List W := [w133152, w63, w16644, w33288, w69584, w12483, w258568]
def s6x360 : List W := [w133152, w63, w16644, w33288, w69584, w12483, w262096]
def s6x361 : List W := [w133152, w16644, w33288, w69584, w258048, w12483, w12543]
def s6x362 : List W := [w133152, w63, w16644, w69584, w258048, w12483, w45771]
def s6x363 : List W := [w133152, w63, w16644, w33288, w69584, w12288, w12483]
def s6x364 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w259088]
def s6x365 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w259088]
def s6x366 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w259088]
def s6x367 : List W := [w133152, w63, w16644, w33288, w69584, w259088, w12483]
def s6x368 : List W := [w66576, w16644, w33288, w69584, w4223, w8322, w260128]
def s6x369 : List W := [w66576, w16644, w33288, w69584, w4161, w8383, w260128]
def s6x370 : List W := [w66576, w63, w16644, w33288, w69584, w260128, w12483]
def s6x371 : List W := [w66576, w133152, w16644, w33343, w69584, w258048, w12483]
def s6x372 : List W := [w66576, w133152, w16644, w33288, w69584, w258048, w12543]
def s6x373 : List W := [w16644, w33343, w69584, w135136, w4161, w8322, w258048]
def s6x374 : List W := [w16644, w33288, w69584, w135136, w4223, w8322, w258048]
def s6x375 : List W := [w16644, w33288, w69584, w135136, w4161, w8383, w258048]
def s6x376 : List W := [w63, w33288, w69584, w135136, w4161, w8322, w258308]
def s6x377 : List W := [w63, w16644, w69584, w135136, w4161, w8322, w258568]
def s6x378 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w262096]
def s6x379 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w262112]
def s6x380 : List W := [w63, w16644, w33288, w69584, w135136, w258048, w12483]
def s6x381 : List W := [w16644, w33288, w4032, w69584, w4223, w8322, w260128]
def s6x382 : List W := [w16644, w33288, w4032, w69584, w4161, w8383, w260128]
def s6x383 : List W := [w63, w16644, w33288, w4032, w69584, w260128, w12483]
def s6x384 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w262080]
def s6x385 : List W := [w133152, w16644, w33343, w4032, w69584, w258048, w12483]
def s6x386 : List W := [w133152, w33288, w4032, w69584, w4223, w8322, w258308]
def s6x387 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w262080]
def s6x388 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w262096]
def s6x389 : List W := [w133152, w16644, w33288, w4032, w69584, w258048, w12543]
def s6x390 : List W := [w133152, w33288, w4032, w69584, w4161, w8383, w258308]
def s6x391 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w262080]
def s6x392 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w262096]
def s6x393 : List W := [w133152, w63, w33288, w4032, w69584, w12483, w258308]
def s6x394 : List W := [w133152, w63, w16644, w4032, w69584, w12483, w258568]
def s6x395 : List W := [w133152, w63, w16644, w33288, w69584, w12483, w262080]
def s6x396 : List W := [w133152, w63, w16644, w33288, w4032, w12483, w262096]
def s6x397 : List W := [w63, w16676, w33288, w4032, w4161, w8322, w259088]
def s6x398 : List W := [w63, w16644, w33288, w4064, w4161, w8322, w259088]
def s6x399 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w259120]
def s6x400 : List W := [w32, w16644, w33288, w4032, w4223, w8322, w259088]
def s6x401 : List W := [w32, w16644, w33288, w4032, w4161, w8383, w259088]
def s6x402 : List W := [w32, w63, w16644, w33288, w4032, w259088, w12483]
def s6x403 : List W := [w16644, w149796, w33288, w4032, w4223, w8322, w259088]
def s6x404 : List W := [w16644, w149796, w33288, w4032, w4161, w8383, w259088]
def s6x405 : List W := [w63, w149796, w49932, w4032, w4161, w8322, w259088]
def s6x406 : List W := [w63, w16644, w149796, w33288, w4032, w259088, w12483]
def s6x407 : List W := [w63, w16644, w33343, w135136, w4161, w8322, w259088]
def s6x408 : List W := [w16644, w33288, w135136, w4223, w8322, w259088]
def s6x409 : List W := [w63, w16644, w33288, w135136, w4223, w8322, w259088]
def s6x410 : List W := [w16644, w33288, w135136, w4161, w4223, w8322, w259088]
def s6x411 : List W := [w16644, w33288, w135136, w4161, w8383, w259088]
def s6x412 : List W := [w63, w16644, w33288, w135136, w4161, w8383, w259088]
def s6x413 : List W := [w16644, w33288, w135136, w4161, w8322, w8383, w259088]
def s6x414 : List W := [w63, w16644, w49932, w135136, w4161, w8322, w259088]
def s6x415 : List W := [w63, w16644, w512, w135136, w4161, w8322, w259088]
def s6x416 : List W := [w63, w16644, w135136, w4161, w37449, w8322, w259088]
def s6x417 : List W := [w63, w16644, w135136, w4161, w8322, w41610, w259088]
def s6x418 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w262128]
def s6x419 : List W := [w63, w16644, w33288, w135136, w259088, w12483]
def s6x420 : List W := [w63, w16644, w33288, w135136, w4161, w259088, w12483]
def s6x421 : List W := [w63, w16644, w33288, w135136, w8322, w259088, w12483]
def s6x422 : List W := [w133152, w16644, w33288, w135136, w4223, w8322, w259088]
def s6x423 : List W := [w133152, w16644, w33288, w135136, w4161, w8383, w259088]
def s6x424 : List W := [w133152, w63, w16644, w33288, w135136, w259088, w12483]
def s6x425 : List W := [w16644, w33288, w4032, w135136, w4223, w8322, w259088]
def s6x426 : List W := [w16644, w33288, w4032, w135136, w4161, w8383, w259088]
def s6x427 : List W := [w63, w16644, w33288, w4032, w135136, w259088, w12483]
def s6x428 : List W := [w16644, w33288, w4032, w4223, w8322, w259088, w261168]
def s6x429 : List W := [w16644, w33288, w4032, w4161, w8383, w259088, w261168]
def s6x430 : List W := [w63, w16644, w33288, w4032, w259088, w261168, w12483]
def s6x431 : List W := [w133152, w16644, w33343, w4032, w4223, w8322, w259088]
def s6x432 : List W := [w133152, w16644, w33343, w4032, w4161, w8383, w259088]
def s6x433 : List W := [w133152, w63, w16644, w33343, w4032, w259088, w12483]
def s6x434 : List W := [w133152, w16644, w49932, w4032, w4223, w8322, w259088]
def s6x435 : List W := [w133152, w16644, w512, w4032, w4223, w8322, w259088]
def s6x436 : List W := [w133152, w16644, w4032, w4223, w37503, w8322, w259088]
def s6x437 : List W := [w133152, w16644, w4032, w4223, w8322, w41610, w259088]
def s6x438 : List W := [w133152, w16644, w33288, w4032, w259088, w12543]
def s6x439 : List W := [w133152, w16644, w33288, w4032, w4223, w259088, w12543]
def s6x440 : List W := [w133152, w16644, w33288, w4032, w8322, w259088, w12543]
def s6x441 : List W := [w133152, w16644, w33288, w4032, w4223, w8383, w259088]
def s6x442 : List W := [w133152, w63, w16644, w33288, w4032, w259088, w12543]
def s6x443 : List W := [w133152, w16644, w4032, w4223, w37449, w8322, w259088]
def s6x444 : List W := [w133152, w16644, w33288, w4032, w4223, w259088, w12483]
def s6x445 : List W := [w133152, w16644, w33288, w4032, w4161, w259088, w12543]
def s6x446 : List W := [w133152, w16644, w49932, w4032, w4161, w8383, w259088]
def s6x447 : List W := [w133152, w16644, w512, w4032, w4161, w8383, w259088]
def s6x448 : List W := [w133152, w16644, w4032, w4161, w37449, w8383, w259088]
def s6x449 : List W := [w133152, w16644, w4032, w4161, w8383, w41663, w259088]
def s6x450 : List W := [w133152, w16644, w33288, w4032, w8383, w259088, w12543]
def s6x451 : List W := [w133152, w16644, w4032, w4161, w8383, w41610, w259088]
def s6x452 : List W := [w133152, w16644, w33288, w4032, w8383, w259088, w12483]
def s6x453 : List W := [w133152, w63, w16644, w49932, w4032, w259088, w12483]
def s6x454 : List W := [w133152, w16644, w575, w4032, w4161, w8322, w259088]
def s6x455 : List W := [w133152, w63, w17156, w4032, w4161, w8322, w259088]
def s6x456 : List W := [w133152, w63, w16644, w4032, w4673, w8322, w259088]
def s6x457 : List W := [w133152, w63, w16644, w4032, w4161, w8834, w259088]
def s6x458 : List W := [w133152, w63, w16644, w512, w4032, w259088, w12483]
def s6x459 : List W := [w133152, w63, w16644, w4032, w37449, w259088, w12483]
def s6x460 : List W := [w133152, w63, w16644, w4032, w41610, w259088, w12483]
def s6x461 : List W := [w133152, w16644, w33288, w4032, w259088, w12483, w12543]
def s6x462 : List W := [w133152, w63, w16644, w4032, w259088, w12483, w45771]
def s6x463 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w259088]
def s6x464 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w259088]
def s6x465 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w259088]
def s6x466 : List W := [w66576, w63, w16644, w33288, w135136, w259088, w12483]
def s6x467 : List W := [w66576, w133152, w16644, w33343, w4032, w259088, w12483]
def s6x468 : List W := [w66576, w133152, w16644, w33288, w4032, w259088, w12543]
def s6x469 : List W := [w16644, w33288, w135136, w4223, w8322, w258048, w259088]
def s6x470 : List W := [w16644, w33288, w135136, w4161, w8383, w258048, w259088]
def s6x471 : List W := [w63, w16644, w33288, w135136, w258048, w259088, w12483]
def s6x472 : List W := [w16644, w33288, w4032, w4223, w8322, w259088, w260128]
def s6x473 : List W := [w16644, w33288, w4032, w4161, w8383, w259088, w260128]
def s6x474 : List W := [w63, w16644, w33288, w4032, w259088, w260128, w12483]
def s6x475 : List W := [w133152, w33288, w4032, w4223, w8322, w259088, w258308]
def s6x476 : List W := [w133152, w16644, w4032, w4223, w8322, w259088, w258568]
def s6x477 : List W := [w133152, w16644, w33288, w4032, w258048, w259088, w12543]
def s6x478 : List W := [w133152, w33288, w4032, w4161, w8383, w259088, w258308]
def s6x479 : List W := [w133152, w16644, w4032, w4161, w8383, w259088, w258568]
def s6x480 : List W := [w133152, w63, w33288, w4032, w259088, w12483, w258308]
def s6x481 : List W := [w133152, w63, w16644, w4032, w259088, w12483, w258568]
def s6x482 : List W := [w66608, w16644, w33343, w4032, w4161, w8322, w258048]
def s6x483 : List W := [w66608, w16644, w33288, w4032, w4223, w8322, w258048]
def s6x484 : List W := [w66608, w16644, w33288, w4032, w4161, w8383, w258048]
def s6x485 : List W := [w66608, w63, w33288, w4032, w4161, w8322, w258308]
def s6x486 : List W := [w66608, w63, w16644, w4032, w4161, w8322, w258568]
def s6x487 : List W := [w66608, w63, w16644, w33288, w4032, w258048, w12483]
def s6x488 : List W := [w66576, w16676, w33343, w4032, w4161, w8322, w258048]
def s6x489 : List W := [w66576, w16676, w33288, w4032, w4223, w8322, w258048]
def s6x490 : List W := [w66576, w16676, w33288, w4032, w4161, w8383, w258048]
def s6x491 : List W := [w66576, w63, w33288, w4032, w4161, w8322, w258340]
def s6x492 : List W := [w66576, w63, w16676, w4032, w4161, w8322, w258568]
def s6x493 : List W := [w66576, w63, w16676, w33288, w4032, w258048, w12483]
def s6x494 : List W := [w66576, w16644, w33343, w4064, w4161, w8322, w258048]
def s6x495 : List W := [w66576, w16644, w33288, w4064, w4223, w8322, w258048]
def s6x496 : List W := [w66576, w16644, w33288, w4064, w4161, w8383, w258048]
def s6x497 : List W := [w66576, w63, w33288, w4064, w4161, w8322, w258308]
def s6x498 : List W := [w66576, w63, w16644, w4064, w4161, w8322, w258568]
def s6x499 : List W := [w66576, w63, w16644, w33288, w4064, w258048, w12483]
def s6x500 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w258080]
def s6x501 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w258080]
def s6x502 : List W := [w66576, w63, w16644, w33288, w4032, w258080, w12483]
def s6x503 : List W := [w66576, w32, w16644, w33343, w4032, w258048, w12483]
def s6x504 : List W := [w66576, w32, w33288, w4032, w4223, w8322, w258308]
def s6x505 : List W := [w66576, w32, w16644, w33288, w4032, w258048, w12543]
def s6x506 : List W := [w66576, w32, w33288, w4032, w4161, w8383, w258308]
def s6x507 : List W := [w66576, w32, w63, w33288, w4032, w12483, w258308]
def s6x508 : List W := [w66576, w32, w63, w16644, w4032, w12483, w258568]
def s6x509 : List W := [w66576, w149796, w33343, w4032, w4161, w8322, w258308]
def s6x510 : List W := [w66576, w16644, w149796, w33343, w4032, w258048, w12483]
def s6x511 : List W := [w66576, w149796, w49932, w4032, w4223, w8322, w258048]
def s6x512 : List W := [w66576, w149796, w33288, w4032, w4223, w8322, w258308]
def s6x513 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w260388]
def s6x514 : List W := [w66576, w16644, w149796, w33288, w4032, w258048, w12543]
def s6x515 : List W := [w66576, w149796, w49932, w4032, w4161, w8383, w258048]
def s6x516 : List W := [w66576, w149796, w33288, w4032, w4161, w8383, w258308]
def s6x517 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w260388]
def s6x518 : List W := [w66576, w63, w49932, w4032, w4161, w8322, w260388]
def s6x519 : List W := [w66576, w63, w149796, w4032, w4161, w8322, w258828]
def s6x520 : List W := [w66576, w63, w149796, w49932, w4032, w258048, w12483]
def s6x521 : List W := [w66576, w63, w149796, w33288, w4032, w12483, w258308]
def s6x522 : List W := [w66576, w63, w16644, w33288, w4032, w12483, w260388]
def s6x523 : List W := [w66576, w63, w16644, w149796, w4032, w12483, w258568]
def s6x524 : List W := [w16644, w33343, w135136, w200688, w4161, w8322, w258048]
def s6x525 : List W := [w16644, w33288, w135136, w200688, w4223, w8322, w258048]
def s6x526 : List W := [w16644, w33288, w135136, w200688, w4161, w8383, w258048]
def s6x527 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w262112]
def s6x528 : List W := [w63, w16644, w33288, w135136, w200688, w258048, w12483]
def s6x529 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w258308]
def s6x530 : List W := [w66576, w16644, w135136, w4161, w37503, w8322, w258048]
def s6x531 : List W := [w66576, w16644, w135136, w4161, w8322, w41663, w258048]
def s6x532 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w262112]
def s6x533 : List W := [w66576, w16644, w33343, w135136, w258048, w12483]
def s6x534 : List W := [w66576, w16644, w33343, w135136, w4161, w258048, w12483]
def s6x535 : List W := [w66576, w16644, w33343, w135136, w8322, w258048, w12483]
def s6x536 : List W := [w66576, w16644, w33343, w135136, w4223, w8322, w258048]
def s6x537 : List W := [w66576, w16644, w33343, w135136, w4161, w8383, w258048]
def s6x538 : List W := [w66576, w63, w16644, w33343, w135136, w258048, w12483]
def s6x539 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w258568]
def s6x540 : List W := [w66576, w16644, w33288, w33343, w135136, w258048, w12483]
def s6x541 : List W := [w66576, w16644, w49932, w135136, w4223, w8322, w258048]
def s6x542 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w258308]
def s6x543 : List W := [w66576, w16644, w512, w135136, w4223, w8322, w258048]
def s6x544 : List W := [w66576, w16644, w135136, w4223, w37503, w8322, w258048]
def s6x545 : List W := [w66576, w16644, w135136, w4223, w8322, w41610, w258048]
def s6x546 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w262112]
def s6x547 : List W := [w66576, w16644, w33288, w135136, w258048, w12543]
def s6x548 : List W := [w66576, w16644, w33288, w135136, w4223, w258048, w12543]
def s6x549 : List W := [w66576, w16644, w33288, w135136, w8322, w258048, w12543]
def s6x550 : List W := [w66576, w16644, w33288, w135136, w4223, w8383, w258048]
def s6x551 : List W := [w66576, w63, w16644, w33288, w135136, w258048, w12543]
def s6x552 : List W := [w66576, w16644, w135136, w4223, w37449, w8322, w258048]
def s6x553 : List W := [w66576, w16644, w33288, w135136, w4223, w258048, w12483]
def s6x554 : List W := [w66576, w16644, w33288, w135136, w4161, w258048, w12543]
def s6x555 : List W := [w66576, w16644, w49932, w135136, w4161, w8383, w258048]
def s6x556 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w258308]
def s6x557 : List W := [w66576, w16644, w512, w135136, w4161, w8383, w258048]
def s6x558 : List W := [w66576, w16644, w135136, w4161, w37449, w8383, w258048]
def s6x559 : List W := [w66576, w16644, w135136, w4161, w8383, w41663, w258048]
def s6x560 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w262112]
def s6x561 : List W := [w66576, w16644, w33288, w135136, w8383, w258048, w12543]
def s6x562 : List W := [w66576, w16644, w135136, w4161, w8383, w41610, w258048]
def s6x563 : List W := [w66576, w16644, w33288, w135136, w8383, w258048, w12483]
def s6x564 : List W := [w66576, w63, w49932, w135136, w4161, w8322, w258308]
def s6x565 : List W := [w66576, w63, w16644, w49932, w135136, w258048, w12483]
def s6x566 : List W := [w66576, w63, w16644, w33288, w135136, w12483, w258308]
def s6x567 : List W := [w66576, w16644, w575, w135136, w4161, w8322, w258048]
def s6x568 : List W := [w66576, w63, w17156, w135136, w4161, w8322, w258048]
def s6x569 : List W := [w66576, w63, w16644, w135136, w4673, w8322, w258048]
def s6x570 : List W := [w66576, w63, w16644, w135136, w4161, w8834, w258048]
def s6x571 : List W := [w66576, w63, w16644, w512, w135136, w258048, w12483]
def s6x572 : List W := [w66576, w63, w16644, w135136, w37449, w258048, w12483]
def s6x573 : List W := [w66576, w63, w16644, w135136, w41610, w258048, w12483]
def s6x574 : List W := [w66576, w63, w16644, w33288, w135136, w12483, w258568]
def s6x575 : List W := [w66576, w63, w16644, w33288, w135136, w12483, w262112]
def s6x576 : List W := [w66576, w16644, w33288, w135136, w258048, w12483, w12543]
def s6x577 : List W := [w66576, w63, w16644, w135136, w258048, w12483, w45771]
def s6x578 : List W := [w66576, w63, w16644, w33288, w135136, w12288, w12483]
def s6x579 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w260128]
def s6x580 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w260128]
def s6x581 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w260128]
def s6x582 : List W := [w66576, w63, w16644, w33288, w135136, w260128, w12483]
def s6x583 : List W := [w66576, w133152, w16644, w33343, w135136, w258048, w12483]
def s6x584 : List W := [w66576, w133152, w16644, w33288, w135136, w258048, w12543]
def s6x585 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w262080]
def s6x586 : List W := [w66576, w16644, w33343, w4032, w135136, w258048, w12483]
def s6x587 : List W := [w66576, w33288, w4032, w135136, w4223, w8322, w258308]
def s6x588 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w262080]
def s6x589 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w262112]
def s6x590 : List W := [w66576, w16644, w33288, w4032, w135136, w258048, w12543]
def s6x591 : List W := [w66576, w33288, w4032, w135136, w4161, w8383, w258308]
def s6x592 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w262080]
def s6x593 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w262112]
def s6x594 : List W := [w66576, w63, w33288, w4032, w135136, w12483, w258308]
def s6x595 : List W := [w66576, w63, w16644, w4032, w135136, w12483, w258568]
def s6x596 : List W := [w66576, w63, w16644, w33288, w135136, w12483, w262080]
def s6x597 : List W := [w66576, w63, w16644, w33288, w4032, w12483, w262112]
def s6x598 : List W := [w16644, w33288, w4032, w4223, w8322, w260128, w261168]
def s6x599 : List W := [w16644, w33288, w4032, w4161, w8383, w260128, w261168]
def s6x600 : List W := [w63, w16644, w33288, w4032, w260128, w261168, w12483]
def s6x601 : List W := [w66576, w16644, w33343, w4032, w4223, w8322, w260128]
def s6x602 : List W := [w66576, w16644, w33343, w4032, w4161, w8383, w260128]
def s6x603 : List W := [w66576, w63, w16644, w33343, w4032, w260128, w12483]
def s6x604 : List W := [w66576, w16644, w49932, w4032, w4223, w8322, w260128]
def s6x605 : List W := [w66576, w16644, w512, w4032, w4223, w8322, w260128]
def s6x606 : List W := [w66576, w16644, w4032, w4223, w37503, w8322, w260128]
def s6x607 : List W := [w66576, w16644, w4032, w4223, w8322, w41610, w260128]
def s6x608 : List W := [w66576, w16644, w33288, w4032, w260128, w12543]
def s6x609 : List W := [w66576, w16644, w33288, w4032, w4223, w260128, w12543]
def s6x610 : List W := [w66576, w16644, w33288, w4032, w8322, w260128, w12543]
def s6x611 : List W := [w66576, w16644, w33288, w4032, w4223, w8383, w260128]
def s6x612 : List W := [w66576, w63, w16644, w33288, w4032, w260128, w12543]
def s6x613 : List W := [w66576, w16644, w4032, w4223, w37449, w8322, w260128]
def s6x614 : List W := [w66576, w16644, w33288, w4032, w4223, w260128, w12483]
def s6x615 : List W := [w66576, w16644, w33288, w4032, w4161, w260128, w12543]
def s6x616 : List W := [w66576, w16644, w49932, w4032, w4161, w8383, w260128]
def s6x617 : List W := [w66576, w16644, w512, w4032, w4161, w8383, w260128]
def s6x618 : List W := [w66576, w16644, w4032, w4161, w37449, w8383, w260128]
def s6x619 : List W := [w66576, w16644, w4032, w4161, w8383, w41663, w260128]
def s6x620 : List W := [w66576, w16644, w33288, w4032, w8383, w260128, w12543]
def s6x621 : List W := [w66576, w16644, w4032, w4161, w8383, w41610, w260128]
def s6x622 : List W := [w66576, w16644, w33288, w4032, w8383, w260128, w12483]
def s6x623 : List W := [w66576, w63, w16644, w49932, w4032, w260128, w12483]
def s6x624 : List W := [w66576, w16644, w575, w4032, w4161, w8322, w260128]
def s6x625 : List W := [w66576, w63, w17156, w4032, w4161, w8322, w260128]
def s6x626 : List W := [w66576, w63, w16644, w4032, w4673, w8322, w260128]
def s6x627 : List W := [w66576, w63, w16644, w4032, w4161, w8834, w260128]
def s6x628 : List W := [w66576, w63, w16644, w512, w4032, w260128, w12483]
def s6x629 : List W := [w66576, w63, w16644, w4032, w37449, w260128, w12483]
def s6x630 : List W := [w66576, w63, w16644, w4032, w41610, w260128, w12483]
def s6x631 : List W := [w66576, w16644, w33288, w4032, w260128, w12483, w12543]
def s6x632 : List W := [w66576, w63, w16644, w4032, w260128, w12483, w45771]
def s6x633 : List W := [w66576, w133152, w16644, w33343, w4032, w260128, w12483]
def s6x634 : List W := [w66576, w133152, w16644, w33288, w4032, w260128, w12543]
def s6x635 : List W := [w66576, w33288, w4032, w4223, w8322, w260128, w258308]
def s6x636 : List W := [w66576, w16644, w4032, w4223, w8322, w260128, w258568]
def s6x637 : List W := [w66576, w16644, w33288, w4032, w258048, w260128, w12543]
def s6x638 : List W := [w66576, w33288, w4032, w4161, w8383, w260128, w258308]
def s6x639 : List W := [w66576, w16644, w4032, w4161, w8383, w260128, w258568]
def s6x640 : List W := [w66576, w63, w33288, w4032, w260128, w12483, w258308]
def s6x641 : List W := [w66576, w63, w16644, w4032, w260128, w12483, w258568]
def s6x642 : List W := [w66576, w133152, w16644, w33343, w4032, w12483, w258308]
def s6x643 : List W := [w66576, w133152, w16644, w4032, w37503, w258048, w12483]
def s6x644 : List W := [w66576, w133152, w16644, w4032, w41663, w258048, w12483]
def s6x645 : List W := [w66576, w133152, w16644, w33343, w4032, w12483, w262080]
def s6x646 : List W := [w66576, w133152, w16644, w4032, w258048, w12483, w45823]
def s6x647 : List W := [w66576, w133152, w16644, w33343, w4032, w12288, w12483]
def s6x648 : List W := [w66576, w133152, w33343, w4032, w4223, w8322, w258308]
def s6x649 : List W := [w66576, w133152, w16644, w33343, w4032, w258048, w12543]
def s6x650 : List W := [w66576, w133152, w33343, w4032, w4161, w8383, w258308]
def s6x651 : List W := [w66576, w133152, w63, w33343, w4032, w12483, w258308]
def s6x652 : List W := [w66576, w133152, w16644, w33343, w4032, w12483, w258568]
def s6x653 : List W := [w66576, w133152, w49932, w4032, w4223, w8322, w258308]
def s6x654 : List W := [w66576, w133152, w16644, w49932, w4032, w258048, w12543]
def s6x655 : List W := [w133152, w33288, w4032, w4223, w8322, w258308, w259348]
def s6x656 : List W := [w66576, w33288, w4032, w4223, w8322, w258308, w260388]
def s6x657 : List W := [w66576, w133152, w512, w4032, w4223, w8322, w258308]
def s6x658 : List W := [w66576, w133152, w4032, w4223, w37503, w8322, w258308]
def s6x659 : List W := [w66576, w133152, w4032, w4223, w8322, w41610, w258308]
def s6x660 : List W := [w66576, w133152, w4032, w4223, w8322, w258308, w258828]
def s6x661 : List W := [w66576, w133152, w33288, w4032, w12543, w258308]
def s6x662 : List W := [w66576, w133152, w33288, w4032, w4223, w12543, w258308]
def s6x663 : List W := [w66576, w133152, w33288, w4032, w8322, w12543, w258308]
def s6x664 : List W := [w66576, w133152, w16644, w33288, w4032, w12543, w258308]
def s6x665 : List W := [w66576, w133152, w4032, w4223, w8322, w258308, w258568]
def s6x666 : List W := [w66576, w133152, w33288, w4032, w258048, w12543, w258308]
def s6x667 : List W := [w66576, w133152, w17156, w4032, w4223, w8322, w258048]
def s6x668 : List W := [w66576, w133152, w16644, w4032, w4735, w8322, w258048]
def s6x669 : List W := [w66576, w133152, w16644, w4032, w4223, w8834, w258048]
def s6x670 : List W := [w66576, w133152, w16644, w4032, w4223, w8322, w258560]
def s6x671 : List W := [w66576, w133152, w16644, w512, w4032, w258048, w12543]
def s6x672 : List W := [w66576, w133152, w16644, w4032, w37503, w258048, w12543]
def s6x673 : List W := [w66576, w133152, w16644, w4032, w41610, w258048, w12543]
def s6x674 : List W := [w66576, w133152, w16644, w4032, w258048, w12543, w258568]
def s6x675 : List W := [w66576, w133152, w16644, w33288, w4032, w12543, w262080]
def s6x676 : List W := [w66576, w133152, w16644, w4032, w258048, w12543, w45823]
def s6x677 : List W := [w66576, w133152, w16644, w33288, w4032, w12288, w12543]
def s6x678 : List W := [w66576, w133152, w33288, w4032, w4223, w8383, w258308]
def s6x679 : List W := [w66576, w133152, w16644, w33288, w4032, w258048, w12543]
def s6x680 : List W := [w66576, w133152, w63, w33288, w4032, w12543, w258308]
def s6x681 : List W := [w66576, w133152, w4032, w4223, w37449, w8322, w258308]
def s6x682 : List W := [w66576, w133152, w33288, w4032, w4223, w12483, w258308]
def s6x683 : List W := [w66576, w133152, w33288, w4032, w4161, w12543, w258308]
def s6x684 : List W := [w66576, w133152, w16644, w4032, w37449, w258048, w12543]
def s6x685 : List W := [w66576, w133152, w16644, w4032, w4223, w12483, w258568]
def s6x686 : List W := [w66576, w133152, w49932, w4032, w4161, w8383, w258308]
def s6x687 : List W := [w133152, w33288, w4032, w4161, w8383, w258308, w259348]
def s6x688 : List W := [w66576, w33288, w4032, w4161, w8383, w258308, w260388]
def s6x689 : List W := [w66576, w133152, w512, w4032, w4161, w8383, w258308]
def s6x690 : List W := [w66576, w133152, w4032, w4161, w37449, w8383, w258308]
def s6x691 : List W := [w66576, w133152, w4032, w4161, w8383, w41663, w258308]
def s6x692 : List W := [w66576, w133152, w4032, w4161, w8383, w258308, w258828]
def s6x693 : List W := [w66576, w133152, w33288, w4032, w8383, w12543, w258308]
def s6x694 : List W := [w66576, w133152, w4032, w4161, w8383, w258308, w258568]
def s6x695 : List W := [w66576, w133152, w17156, w4032, w4161, w8383, w258048]
def s6x696 : List W := [w66576, w133152, w16644, w4032, w4673, w8383, w258048]
def s6x697 : List W := [w66576, w133152, w16644, w4032, w4161, w8895, w258048]
def s6x698 : List W := [w66576, w133152, w16644, w4032, w4161, w8383, w258560]
def s6x699 : List W := [w66576, w133152, w16644, w4032, w41663, w258048, w12543]
def s6x700 : List W := [w66576, w133152, w4032, w4161, w8383, w41610, w258308]
def s6x701 : List W := [w66576, w133152, w33288, w4032, w8383, w12483, w258308]
def s6x702 : List W := [w66576, w133152, w16644, w4032, w8383, w12483, w258568]
def s6x703 : List W := [w66576, w133152, w63, w49932, w4032, w12483, w258308]
def s6x704 : List W := [w66576, w133152, w63, w16644, w4032, w12483, w258828]
def s6x705 : List W := [w63, w33288, w4032, w4161, w8322, w259348, w260388]
def s6x706 : List W := [w133152, w63, w4032, w4161, w8322, w259348, w258828]
def s6x707 : List W := [w133152, w63, w33288, w4032, w12483, w258308, w259348]
def s6x708 : List W := [w66576, w63, w4032, w4161, w8322, w260388, w258828]
def s6x709 : List W := [w66576, w63, w33288, w4032, w12483, w258308, w260388]
def s6x710 : List W := [w66576, w133152, w575, w4032, w4161, w8322, w258308]
def s6x711 : List W := [w66576, w133152, w63, w4032, w4673, w8322, w258308]
def s6x712 : List W := [w66576, w133152, w63, w4032, w4161, w8834, w258308]
def s6x713 : List W := [w66576, w133152, w63, w4032, w4161, w8322, w258820]
def s6x714 : List W := [w66576, w133152, w63, w512, w4032, w12483, w258308]
def s6x715 : List W := [w66576, w133152, w63, w4032, w37449, w12483, w258308]
def s6x716 : List W := [w66576, w133152, w63, w4032, w41610, w12483, w258308]
def s6x717 : List W := [w66576, w133152, w63, w4032, w12483, w258308, w258828]
def s6x718 : List W := [w66576, w133152, w33288, w4032, w12483, w12543, w258308]
def s6x719 : List W := [w66576, w133152, w63, w4032, w12483, w258308, w45771]
def s6x720 : List W := [w66576, w133152, w63, w4032, w12483, w258308, w258568]
def s6x721 : List W := [w66576, w133152, w16644, w575, w4032, w258048, w12483]
def s6x722 : List W := [w66576, w133152, w63, w17156, w4032, w258048, w12483]
def s6x723 : List W := [w66576, w133152, w63, w16644, w4032, w258048, w12995]
def s6x724 : List W := [w66576, w133152, w63, w16644, w4032, w12483, w258560]
def s6x725 : List W := [w66576, w133152, w16644, w4032, w12483, w12543, w258568]
def s6x726 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w12480]
def s6x727 : List W := [w66576, w133152, w16644, w4032, w258048, w12543, w45771]
def s6x728 : List W := [w66576, w133152, w63, w16644, w4032, w12288, w45771]
def s6x729 : List W := [w133152, w63, w16644, w33288, w4032, w78864, w12483]
def s6x730 : List W := [w66576, w63, w16644, w33288, w4032, w145440, w12483]
def s6x731 : List W := [w66576, w133152, w63, w33288, w4032, w12483, w28932]
def s6x732 : List W := [w66576, w133152, w63, w16644, w4032, w12483, w45576]
def s6x733 : List W := [w66576, w133152, w63, w16644, w33288, w12483, w16320]
def s7x0 : List W := [w48, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s7x1 : List W := [w63, w16644, w216372, w33288, w4032, w4161, w8322, w258048]
def s7x2 : List W := [w63, w16644, w33288, w200688, w4161, w8322, w258048]
def s7x3 : List W := [w199728, w63, w16644, w33288, w200688, w4161, w8322, w258048]
def s7x4 : List W := [w63, w16644, w33288, w4032, w200688, w4161, w8322, w258048]
def s7x5 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w261168]
def s7x6 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w261168]
def s7x7 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w258048, w261168]
def s7x8 : List W := [w199728, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x9 : List W := [w199728, w63, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x10 : List W := [w199728, w16644, w33288, w33343, w4032, w4161, w8322, w258048]
def s7x11 : List W := [w199728, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x12 : List W := [w199728, w63, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x13 : List W := [w199728, w16644, w33288, w4032, w4161, w4223, w8322, w258048]
def s7x14 : List W := [w199728, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x15 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x16 : List W := [w199728, w16644, w33288, w4032, w4161, w8322, w8383, w258048]
def s7x17 : List W := [w199728, w63, w16644, w49932, w4032, w4161, w8322, w258048]
def s7x18 : List W := [w199728, w63, w33288, w4032, w4161, w8322, w258308]
def s7x19 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w258308]
def s7x20 : List W := [w199728, w63, w33288, w4032, w4161, w8322, w258048, w258308]
def s7x21 : List W := [w199728, w63, w16644, w512, w4032, w4161, w8322, w258048]
def s7x22 : List W := [w199728, w63, w16644, w4032, w4161, w37449, w8322, w258048]
def s7x23 : List W := [w199728, w63, w16644, w4032, w4161, w8322, w41610, w258048]
def s7x24 : List W := [w199728, w63, w16644, w4032, w4161, w8322, w258568]
def s7x25 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w258568]
def s7x26 : List W := [w199728, w63, w16644, w4032, w4161, w8322, w258048, w258568]
def s7x27 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w262080]
def s7x28 : List W := [w199728, w63, w16644, w33288, w4032, w258048, w12483]
def s7x29 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w258048, w12483]
def s7x30 : List W := [w199728, w63, w16644, w33288, w4032, w8322, w258048, w12483]
def s7x31 : List W := [w199728, w63, w16644, w33288, w69584, w4161, w8322, w258048]
def s7x32 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w259088]
def s7x33 : List W := [w66576, w63, w16644, w33288, w200688, w4161, w8322, w258048]
def s7x34 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w261168]
def s7x35 : List W := [w66576, w199728, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x36 : List W := [w66576, w199728, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x37 : List W := [w66576, w199728, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x38 : List W := [w66576, w199728, w63, w33288, w4032, w4161, w8322, w258308]
def s7x39 : List W := [w66576, w199728, w63, w16644, w4032, w4161, w8322, w258568]
def s7x40 : List W := [w66576, w199728, w63, w16644, w33288, w4032, w258048, w12483]
def s7x41 : List W := [w199728, w63, w16644, w33288, w135136, w4161, w8322, w258048]
def s7x42 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w260128]
def s7x43 : List W := [w133152, w63, w16644, w33288, w200688, w4161, w8322, w258048]
def s7x44 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w261168]
def s7x45 : List W := [w133152, w199728, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x46 : List W := [w133152, w199728, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x47 : List W := [w133152, w199728, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x48 : List W := [w133152, w199728, w63, w33288, w4032, w4161, w8322, w258308]
def s7x49 : List W := [w133152, w199728, w63, w16644, w4032, w4161, w8322, w258568]
def s7x50 : List W := [w133152, w199728, w63, w16644, w33288, w4032, w258048, w12483]
def s7x51 : List W := [w133168, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s7x52 : List W := [w133152, w63, w16660, w33288, w4032, w4161, w8322, w258048]
def s7x53 : List W := [w133152, w63, w16644, w33288, w4048, w4161, w8322, w258048]
def s7x54 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w258064]
def s7x55 : List W := [w16, w63, w16644, w33288, w135136, w4161, w8322, w258048]
def s7x56 : List W := [w16, w63, w16644, w33288, w4032, w4161, w8322, w260128]
def s7x57 : List W := [w16, w133152, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x58 : List W := [w16, w133152, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x59 : List W := [w16, w133152, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x60 : List W := [w16, w133152, w63, w33288, w4032, w4161, w8322, w258308]
def s7x61 : List W := [w16, w133152, w63, w16644, w4032, w4161, w8322, w258568]
def s7x62 : List W := [w16, w133152, w63, w16644, w33288, w4032, w258048, w12483]
def s7x63 : List W := [w63, w83220, w149796, w33288, w4032, w4161, w8322, w258048]
def s7x64 : List W := [w63, w16644, w83220, w33288, w135136, w4161, w8322, w258048]
def s7x65 : List W := [w63, w16644, w83220, w33288, w4032, w4161, w8322, w260128]
def s7x66 : List W := [w133152, w16644, w83220, w33343, w4032, w4161, w8322, w258048]
def s7x67 : List W := [w133152, w16644, w83220, w33288, w4032, w4223, w8322, w258048]
def s7x68 : List W := [w133152, w16644, w83220, w33288, w4032, w4161, w8383, w258048]
def s7x69 : List W := [w133152, w63, w83220, w49932, w4032, w4161, w8322, w258048]
def s7x70 : List W := [w133152, w63, w83220, w33288, w4032, w4161, w8322, w258308]
def s7x71 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w259348]
def s7x72 : List W := [w133152, w63, w16644, w83220, w4032, w4161, w8322, w258568]
def s7x73 : List W := [w133152, w63, w16644, w83220, w33288, w4032, w258048, w12483]
def s7x74 : List W := [w32, w63, w16644, w33288, w69584, w4161, w8322, w258048]
def s7x75 : List W := [w63, w16644, w149796, w33288, w69584, w4161, w8322, w258048]
def s7x76 : List W := [w63, w16644, w33288, w69584, w200688, w4161, w8322, w258048]
def s7x77 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w260128]
def s7x78 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w260128]
def s7x79 : List W := [w63, w16644, w33288, w69584, w4161, w8322, w258048, w260128]
def s7x80 : List W := [w133152, w16644, w33343, w69584, w4161, w8322, w258048]
def s7x81 : List W := [w133152, w63, w16644, w33343, w69584, w4161, w8322, w258048]
def s7x82 : List W := [w133152, w16644, w33288, w33343, w69584, w4161, w8322, w258048]
def s7x83 : List W := [w133152, w16644, w33288, w69584, w4223, w8322, w258048]
def s7x84 : List W := [w133152, w63, w16644, w33288, w69584, w4223, w8322, w258048]
def s7x85 : List W := [w133152, w16644, w33288, w69584, w4161, w4223, w8322, w258048]
def s7x86 : List W := [w133152, w16644, w33288, w69584, w4161, w8383, w258048]
def s7x87 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8383, w258048]
def s7x88 : List W := [w133152, w16644, w33288, w69584, w4161, w8322, w8383, w258048]
def s7x89 : List W := [w133152, w63, w16644, w49932, w69584, w4161, w8322, w258048]
def s7x90 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w258308]
def s7x91 : List W := [w133152, w63, w16644, w512, w69584, w4161, w8322, w258048]
def s7x92 : List W := [w133152, w63, w16644, w69584, w4161, w37449, w8322, w258048]
def s7x93 : List W := [w133152, w63, w16644, w69584, w4161, w8322, w41610, w258048]
def s7x94 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w258568]
def s7x95 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w262096]
def s7x96 : List W := [w133152, w63, w16644, w33288, w69584, w258048, w12483]
def s7x97 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w258048, w12483]
def s7x98 : List W := [w133152, w63, w16644, w33288, w69584, w8322, w258048, w12483]
def s7x99 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w259088]
def s7x100 : List W := [w66576, w63, w16644, w33288, w69584, w4161, w8322, w260128]
def s7x101 : List W := [w66576, w133152, w16644, w33343, w69584, w4161, w8322, w258048]
def s7x102 : List W := [w66576, w133152, w16644, w33288, w69584, w4223, w8322, w258048]
def s7x103 : List W := [w66576, w133152, w16644, w33288, w69584, w4161, w8383, w258048]
def s7x104 : List W := [w66576, w133152, w63, w16644, w33288, w69584, w258048, w12483]
def s7x105 : List W := [w63, w16644, w33288, w69584, w135136, w4161, w8322, w258048]
def s7x106 : List W := [w63, w16644, w33288, w4032, w69584, w4161, w8322, w260128]
def s7x107 : List W := [w133152, w16644, w33343, w4032, w69584, w4161, w8322, w258048]
def s7x108 : List W := [w133152, w16644, w33288, w4032, w69584, w4223, w8322, w258048]
def s7x109 : List W := [w133152, w16644, w33288, w4032, w69584, w4161, w8383, w258048]
def s7x110 : List W := [w133152, w63, w33288, w4032, w69584, w4161, w8322, w258308]
def s7x111 : List W := [w133152, w63, w16644, w4032, w69584, w4161, w8322, w258568]
def s7x112 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w262080]
def s7x113 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w262096]
def s7x114 : List W := [w133152, w63, w16644, w33288, w4032, w69584, w258048, w12483]
def s7x115 : List W := [w32, w63, w16644, w33288, w4032, w4161, w8322, w259088]
def s7x116 : List W := [w63, w16644, w149796, w33288, w4032, w4161, w8322, w259088]
def s7x117 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w259088]
def s7x118 : List W := [w133152, w63, w16644, w33288, w135136, w4161, w8322, w259088]
def s7x119 : List W := [w63, w16644, w33288, w4032, w135136, w4161, w8322, w259088]
def s7x120 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w259088, w261168]
def s7x121 : List W := [w133152, w63, w16644, w33343, w4032, w4161, w8322, w259088]
def s7x122 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w259088]
def s7x123 : List W := [w133152, w63, w16644, w33288, w4032, w4223, w8322, w259088]
def s7x124 : List W := [w133152, w16644, w33288, w4032, w4161, w4223, w8322, w259088]
def s7x125 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w259088]
def s7x126 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8383, w259088]
def s7x127 : List W := [w133152, w16644, w33288, w4032, w4161, w8322, w8383, w259088]
def s7x128 : List W := [w133152, w63, w16644, w49932, w4032, w4161, w8322, w259088]
def s7x129 : List W := [w133152, w63, w16644, w512, w4032, w4161, w8322, w259088]
def s7x130 : List W := [w133152, w63, w16644, w4032, w4161, w37449, w8322, w259088]
def s7x131 : List W := [w133152, w63, w16644, w4032, w4161, w8322, w41610, w259088]
def s7x132 : List W := [w133152, w63, w16644, w33288, w4032, w259088, w12483]
def s7x133 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w259088, w12483]
def s7x134 : List W := [w133152, w63, w16644, w33288, w4032, w8322, w259088, w12483]
def s7x135 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w259088]
def s7x136 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w259088]
def s7x137 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8322, w259088]
def s7x138 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8383, w259088]
def s7x139 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w259088, w12483]
def s7x140 : List W := [w63, w16644, w33288, w135136, w4161, w8322, w258048, w259088]
def s7x141 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w259088, w260128]
def s7x142 : List W := [w133152, w16644, w33288, w4032, w4223, w8322, w258048, w259088]
def s7x143 : List W := [w133152, w16644, w33288, w4032, w4161, w8383, w258048, w259088]
def s7x144 : List W := [w133152, w63, w33288, w4032, w4161, w8322, w259088, w258308]
def s7x145 : List W := [w133152, w63, w16644, w4032, w4161, w8322, w259088, w258568]
def s7x146 : List W := [w133152, w63, w16644, w33288, w4032, w258048, w259088, w12483]
def s7x147 : List W := [w66608, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s7x148 : List W := [w66576, w63, w16676, w33288, w4032, w4161, w8322, w258048]
def s7x149 : List W := [w66576, w63, w16644, w33288, w4064, w4161, w8322, w258048]
def s7x150 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w258080]
def s7x151 : List W := [w66576, w32, w16644, w33343, w4032, w4161, w8322, w258048]
def s7x152 : List W := [w66576, w32, w16644, w33288, w4032, w4223, w8322, w258048]
def s7x153 : List W := [w66576, w32, w16644, w33288, w4032, w4161, w8383, w258048]
def s7x154 : List W := [w66576, w32, w63, w33288, w4032, w4161, w8322, w258308]
def s7x155 : List W := [w66576, w32, w63, w16644, w4032, w4161, w8322, w258568]
def s7x156 : List W := [w66576, w32, w63, w16644, w33288, w4032, w258048, w12483]
def s7x157 : List W := [w66576, w16644, w149796, w33343, w4032, w4161, w8322, w258048]
def s7x158 : List W := [w66576, w16644, w149796, w33288, w4032, w4223, w8322, w258048]
def s7x159 : List W := [w66576, w16644, w149796, w33288, w4032, w4161, w8383, w258048]
def s7x160 : List W := [w66576, w63, w149796, w49932, w4032, w4161, w8322, w258048]
def s7x161 : List W := [w66576, w63, w149796, w33288, w4032, w4161, w8322, w258308]
def s7x162 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w260388]
def s7x163 : List W := [w66576, w63, w16644, w149796, w4032, w4161, w8322, w258568]
def s7x164 : List W := [w66576, w63, w16644, w149796, w33288, w4032, w258048, w12483]
def s7x165 : List W := [w63, w16644, w33288, w135136, w200688, w4161, w8322, w258048]
def s7x166 : List W := [w66576, w16644, w33343, w135136, w4161, w8322, w258048]
def s7x167 : List W := [w66576, w63, w16644, w33343, w135136, w4161, w8322, w258048]
def s7x168 : List W := [w66576, w16644, w33288, w33343, w135136, w4161, w8322, w258048]
def s7x169 : List W := [w66576, w16644, w33288, w135136, w4223, w8322, w258048]
def s7x170 : List W := [w66576, w63, w16644, w33288, w135136, w4223, w8322, w258048]
def s7x171 : List W := [w66576, w16644, w33288, w135136, w4161, w4223, w8322, w258048]
def s7x172 : List W := [w66576, w16644, w33288, w135136, w4161, w8383, w258048]
def s7x173 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8383, w258048]
def s7x174 : List W := [w66576, w16644, w33288, w135136, w4161, w8322, w8383, w258048]
def s7x175 : List W := [w66576, w63, w16644, w49932, w135136, w4161, w8322, w258048]
def s7x176 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w258308]
def s7x177 : List W := [w66576, w63, w16644, w512, w135136, w4161, w8322, w258048]
def s7x178 : List W := [w66576, w63, w16644, w135136, w4161, w37449, w8322, w258048]
def s7x179 : List W := [w66576, w63, w16644, w135136, w4161, w8322, w41610, w258048]
def s7x180 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w258568]
def s7x181 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w262112]
def s7x182 : List W := [w66576, w63, w16644, w33288, w135136, w258048, w12483]
def s7x183 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w258048, w12483]
def s7x184 : List W := [w66576, w63, w16644, w33288, w135136, w8322, w258048, w12483]
def s7x185 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w260128]
def s7x186 : List W := [w66576, w133152, w16644, w33343, w135136, w4161, w8322, w258048]
def s7x187 : List W := [w66576, w133152, w16644, w33288, w135136, w4223, w8322, w258048]
def s7x188 : List W := [w66576, w133152, w16644, w33288, w135136, w4161, w8383, w258048]
def s7x189 : List W := [w66576, w133152, w63, w16644, w33288, w135136, w258048, w12483]
def s7x190 : List W := [w66576, w16644, w33343, w4032, w135136, w4161, w8322, w258048]
def s7x191 : List W := [w66576, w16644, w33288, w4032, w135136, w4223, w8322, w258048]
def s7x192 : List W := [w66576, w16644, w33288, w4032, w135136, w4161, w8383, w258048]
def s7x193 : List W := [w66576, w63, w33288, w4032, w135136, w4161, w8322, w258308]
def s7x194 : List W := [w66576, w63, w16644, w4032, w135136, w4161, w8322, w258568]
def s7x195 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w262080]
def s7x196 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w262112]
def s7x197 : List W := [w66576, w63, w16644, w33288, w4032, w135136, w258048, w12483]
def s7x198 : List W := [w63, w16644, w33288, w4032, w4161, w8322, w260128, w261168]
def s7x199 : List W := [w66576, w63, w16644, w33343, w4032, w4161, w8322, w260128]
def s7x200 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w260128]
def s7x201 : List W := [w66576, w63, w16644, w33288, w4032, w4223, w8322, w260128]
def s7x202 : List W := [w66576, w16644, w33288, w4032, w4161, w4223, w8322, w260128]
def s7x203 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w260128]
def s7x204 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8383, w260128]
def s7x205 : List W := [w66576, w16644, w33288, w4032, w4161, w8322, w8383, w260128]
def s7x206 : List W := [w66576, w63, w16644, w49932, w4032, w4161, w8322, w260128]
def s7x207 : List W := [w66576, w63, w16644, w512, w4032, w4161, w8322, w260128]
def s7x208 : List W := [w66576, w63, w16644, w4032, w4161, w37449, w8322, w260128]
def s7x209 : List W := [w66576, w63, w16644, w4032, w4161, w8322, w41610, w260128]
def s7x210 : List W := [w66576, w63, w16644, w33288, w4032, w260128, w12483]
def s7x211 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w260128, w12483]
def s7x212 : List W := [w66576, w63, w16644, w33288, w4032, w8322, w260128, w12483]
def s7x213 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w260128]
def s7x214 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8322, w260128]
def s7x215 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8383, w260128]
def s7x216 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w260128, w12483]
def s7x217 : List W := [w66576, w16644, w33288, w4032, w4223, w8322, w258048, w260128]
def s7x218 : List W := [w66576, w16644, w33288, w4032, w4161, w8383, w258048, w260128]
def s7x219 : List W := [w66576, w63, w33288, w4032, w4161, w8322, w260128, w258308]
def s7x220 : List W := [w66576, w63, w16644, w4032, w4161, w8322, w260128, w258568]
def s7x221 : List W := [w66576, w63, w16644, w33288, w4032, w258048, w260128, w12483]
def s7x222 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w258308]
def s7x223 : List W := [w66576, w133152, w16644, w4032, w4161, w37503, w8322, w258048]
def s7x224 : List W := [w66576, w133152, w16644, w4032, w4161, w8322, w41663, w258048]
def s7x225 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w262080]
def s7x226 : List W := [w66576, w133152, w16644, w33343, w4032, w258048, w12483]
def s7x227 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w258048, w12483]
def s7x228 : List W := [w66576, w133152, w16644, w33343, w4032, w8322, w258048, w12483]
def s7x229 : List W := [w66576, w133152, w16644, w33343, w4032, w4223, w8322, w258048]
def s7x230 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8383, w258048]
def s7x231 : List W := [w66576, w133152, w63, w33343, w4032, w4161, w8322, w258308]
def s7x232 : List W := [w66576, w133152, w63, w16644, w33343, w4032, w258048, w12483]
def s7x233 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w258568]
def s7x234 : List W := [w66576, w133152, w16644, w33288, w33343, w4032, w258048, w12483]
def s7x235 : List W := [w66576, w133152, w16644, w49932, w4032, w4223, w8322, w258048]
def s7x236 : List W := [w66576, w133152, w33288, w4032, w4223, w8322, w258308]
def s7x237 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8322, w258308]
def s7x238 : List W := [w66576, w133152, w33288, w4032, w4223, w8322, w258048, w258308]
def s7x239 : List W := [w66576, w133152, w16644, w512, w4032, w4223, w8322, w258048]
def s7x240 : List W := [w66576, w133152, w16644, w4032, w4223, w37503, w8322, w258048]
def s7x241 : List W := [w66576, w133152, w16644, w4032, w4223, w8322, w41610, w258048]
def s7x242 : List W := [w66576, w133152, w16644, w4032, w4223, w8322, w258048, w258568]
def s7x243 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8322, w262080]
def s7x244 : List W := [w66576, w133152, w16644, w33288, w4032, w258048, w12543]
def s7x245 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w258048, w12543]
def s7x246 : List W := [w66576, w133152, w16644, w33288, w4032, w8322, w258048, w12543]
def s7x247 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8383, w258048]
def s7x248 : List W := [w66576, w133152, w63, w33288, w4032, w4223, w8322, w258308]
def s7x249 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w258048, w12543]
def s7x250 : List W := [w66576, w133152, w33288, w4032, w4161, w4223, w8322, w258308]
def s7x251 : List W := [w66576, w133152, w16644, w4032, w4223, w37449, w8322, w258048]
def s7x252 : List W := [w66576, w133152, w16644, w4032, w4161, w4223, w8322, w258568]
def s7x253 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w258048, w12483]
def s7x254 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w258048, w12543]
def s7x255 : List W := [w66576, w133152, w16644, w49932, w4032, w4161, w8383, w258048]
def s7x256 : List W := [w66576, w133152, w33288, w4032, w4161, w8383, w258308]
def s7x257 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8383, w258308]
def s7x258 : List W := [w66576, w133152, w33288, w4032, w4161, w8383, w258048, w258308]
def s7x259 : List W := [w66576, w133152, w16644, w512, w4032, w4161, w8383, w258048]
def s7x260 : List W := [w66576, w133152, w16644, w4032, w4161, w37449, w8383, w258048]
def s7x261 : List W := [w66576, w133152, w16644, w4032, w4161, w8383, w41663, w258048]
def s7x262 : List W := [w66576, w133152, w16644, w4032, w4161, w8383, w258048, w258568]
def s7x263 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8383, w262080]
def s7x264 : List W := [w66576, w133152, w16644, w33288, w4032, w8383, w258048, w12543]
def s7x265 : List W := [w66576, w133152, w63, w33288, w4032, w4161, w8383, w258308]
def s7x266 : List W := [w66576, w133152, w33288, w4032, w4161, w8322, w8383, w258308]
def s7x267 : List W := [w66576, w133152, w16644, w4032, w4161, w8383, w41610, w258048]
def s7x268 : List W := [w66576, w133152, w16644, w4032, w4161, w8322, w8383, w258568]
def s7x269 : List W := [w66576, w133152, w16644, w33288, w4032, w8383, w258048, w12483]
def s7x270 : List W := [w66576, w133152, w63, w49932, w4032, w4161, w8322, w258308]
def s7x271 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8322, w258828]
def s7x272 : List W := [w66576, w133152, w63, w16644, w49932, w4032, w258048, w12483]
def s7x273 : List W := [w133152, w63, w33288, w4032, w4161, w8322, w258308, w259348]
def s7x274 : List W := [w66576, w63, w33288, w4032, w4161, w8322, w258308, w260388]
def s7x275 : List W := [w66576, w133152, w63, w512, w4032, w4161, w8322, w258308]
def s7x276 : List W := [w66576, w133152, w63, w4032, w4161, w37449, w8322, w258308]
def s7x277 : List W := [w66576, w133152, w63, w4032, w4161, w8322, w41610, w258308]
def s7x278 : List W := [w66576, w133152, w63, w4032, w4161, w8322, w258308, w258828]
def s7x279 : List W := [w66576, w133152, w63, w33288, w4032, w12483, w258308]
def s7x280 : List W := [w66576, w133152, w63, w33288, w4032, w4161, w12483, w258308]
def s7x281 : List W := [w66576, w133152, w63, w33288, w4032, w8322, w12483, w258308]
def s7x282 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w12483, w258308]
def s7x283 : List W := [w66576, w133152, w63, w4032, w4161, w8322, w258308, w258568]
def s7x284 : List W := [w66576, w133152, w63, w33288, w4032, w258048, w12483, w258308]
def s7x285 : List W := [w66576, w133152, w16644, w575, w4032, w4161, w8322, w258048]
def s7x286 : List W := [w66576, w133152, w63, w17156, w4032, w4161, w8322, w258048]
def s7x287 : List W := [w66576, w133152, w63, w16644, w4032, w4673, w8322, w258048]
def s7x288 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8834, w258048]
def s7x289 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8322, w258560]
def s7x290 : List W := [w66576, w133152, w63, w16644, w512, w4032, w258048, w12483]
def s7x291 : List W := [w66576, w133152, w63, w16644, w4032, w37449, w258048, w12483]
def s7x292 : List W := [w66576, w133152, w63, w16644, w4032, w41610, w258048, w12483]
def s7x293 : List W := [w66576, w133152, w63, w16644, w4032, w12483, w258568]
def s7x294 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w12483, w258568]
def s7x295 : List W := [w66576, w133152, w63, w16644, w4032, w8322, w12483, w258568]
def s7x296 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w12483, w258568]
def s7x297 : List W := [w66576, w133152, w63, w16644, w4032, w258048, w12483, w258568]
def s7x298 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w12483, w262080]
def s7x299 : List W := [w66576, w133152, w16644, w33288, w4032, w258048, w12483, w12543]
def s7x300 : List W := [w66576, w133152, w63, w16644, w4032, w258048, w12483, w45771]
def s7x301 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w12288, w12483]
def s8x0 : List W := [w199728, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s8x1 : List W := [w66576, w199728, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s8x2 : List W := [w133152, w199728, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s8x3 : List W := [w16, w133152, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s8x4 : List W := [w133152, w63, w16644, w83220, w33288, w4032, w4161, w8322, w258048]
def s8x5 : List W := [w133152, w63, w16644, w33288, w69584, w4161, w8322, w258048]
def s8x6 : List W := [w66576, w133152, w63, w16644, w33288, w69584, w4161, w8322, w258048]
def s8x7 : List W := [w133152, w63, w16644, w33288, w4032, w69584, w4161, w8322, w258048]
def s8x8 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w259088]
def s8x9 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w259088]
def s8x10 : List W := [w133152, w63, w16644, w33288, w4032, w4161, w8322, w258048, w259088]
def s8x11 : List W := [w66576, w32, w63, w16644, w33288, w4032, w4161, w8322, w258048]
def s8x12 : List W := [w66576, w63, w16644, w149796, w33288, w4032, w4161, w8322, w258048]
def s8x13 : List W := [w66576, w63, w16644, w33288, w135136, w4161, w8322, w258048]
def s8x14 : List W := [w66576, w133152, w63, w16644, w33288, w135136, w4161, w8322, w258048]
def s8x15 : List W := [w66576, w63, w16644, w33288, w4032, w135136, w4161, w8322, w258048]
def s8x16 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w260128]
def s8x17 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w260128]
def s8x18 : List W := [w66576, w63, w16644, w33288, w4032, w4161, w8322, w258048, w260128]
def s8x19 : List W := [w66576, w133152, w16644, w33343, w4032, w4161, w8322, w258048]
def s8x20 : List W := [w66576, w133152, w63, w16644, w33343, w4032, w4161, w8322, w258048]
def s8x21 : List W := [w66576, w133152, w16644, w33288, w33343, w4032, w4161, w8322, w258048]
def s8x22 : List W := [w66576, w133152, w16644, w33288, w4032, w4223, w8322, w258048]
def s8x23 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4223, w8322, w258048]
def s8x24 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w4223, w8322, w258048]
def s8x25 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8383, w258048]
def s8x26 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8383, w258048]
def s8x27 : List W := [w66576, w133152, w16644, w33288, w4032, w4161, w8322, w8383, w258048]
def s8x28 : List W := [w66576, w133152, w63, w16644, w49932, w4032, w4161, w8322, w258048]
def s8x29 : List W := [w66576, w133152, w63, w33288, w4032, w4161, w8322, w258308]
def s8x30 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w258308]
def s8x31 : List W := [w66576, w133152, w63, w33288, w4032, w4161, w8322, w258048, w258308]
def s8x32 : List W := [w66576, w133152, w63, w16644, w512, w4032, w4161, w8322, w258048]
def s8x33 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w37449, w8322, w258048]
def s8x34 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8322, w41610, w258048]
def s8x35 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8322, w258568]
def s8x36 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w258568]
def s8x37 : List W := [w66576, w133152, w63, w16644, w4032, w4161, w8322, w258048, w258568]
def s8x38 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w262080]
def s8x39 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w258048, w12483]
def s8x40 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w258048, w12483]
def s8x41 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w8322, w258048, w12483]
def s9x0 : List W := [w66576, w133152, w63, w16644, w33288, w4032, w4161, w8322, w258048]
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
theorem b6x40 : loses 6 s6x40 :=
  leaf 6 s6x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  leaf 6 s6x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  leaf 6 s6x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  leaf 6 s6x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x44 : loses 6 s6x44 :=
  leaf 6 s6x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x45 : loses 6 s6x45 :=
  leaf 6 s6x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x46 : loses 6 s6x46 :=
  leaf 6 s6x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x47 : loses 6 s6x47 :=
  leaf 6 s6x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x48 : loses 6 s6x48 :=
  leaf 6 s6x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x49 : loses 6 s6x49 :=
  leaf 6 s6x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x50 : loses 6 s6x50 :=
  leaf 6 s6x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x51 : loses 6 s6x51 :=
  leaf 6 s6x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x52 : loses 6 s6x52 :=
  leaf 6 s6x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x53 : loses 6 s6x53 :=
  leaf 6 s6x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x54 : loses 6 s6x54 :=
  leaf 6 s6x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x55 : loses 6 s6x55 :=
  leaf 6 s6x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x56 : loses 6 s6x56 :=
  leaf 6 s6x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x57 : loses 6 s6x57 :=
  leaf 6 s6x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x58 : loses 6 s6x58 :=
  leaf 6 s6x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x59 : loses 6 s6x59 :=
  leaf 6 s6x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x60 : loses 6 s6x60 :=
  leaf 6 s6x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x61 : loses 6 s6x61 :=
  leaf 6 s6x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x62 : loses 6 s6x62 :=
  leaf 6 s6x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x63 : loses 6 s6x63 :=
  leaf 6 s6x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x64 : loses 6 s6x64 :=
  leaf 6 s6x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x65 : loses 6 s6x65 :=
  leaf 6 s6x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x66 : loses 6 s6x66 :=
  leaf 6 s6x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x67 : loses 6 s6x67 :=
  leaf 6 s6x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x68 : loses 6 s6x68 :=
  leaf 6 s6x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x69 : loses 6 s6x69 :=
  leaf 6 s6x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x70 : loses 6 s6x70 :=
  leaf 6 s6x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x71 : loses 6 s6x71 :=
  leaf 6 s6x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x72 : loses 6 s6x72 :=
  leaf 6 s6x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x73 : loses 6 s6x73 :=
  leaf 6 s6x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x74 : loses 6 s6x74 :=
  leaf 6 s6x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x75 : loses 6 s6x75 :=
  leaf 6 s6x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x76 : loses 6 s6x76 :=
  leaf 6 s6x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x77 : loses 6 s6x77 :=
  leaf 6 s6x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x78 : loses 6 s6x78 :=
  leaf 6 s6x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x79 : loses 6 s6x79 :=
  leaf 6 s6x79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x80 : loses 6 s6x80 :=
  leaf 6 s6x80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x81 : loses 6 s6x81 :=
  leaf 6 s6x81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x82 : loses 6 s6x82 :=
  leaf 6 s6x82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x83 : loses 6 s6x83 :=
  leaf 6 s6x83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x84 : loses 6 s6x84 :=
  leaf 6 s6x84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x85 : loses 6 s6x85 :=
  leaf 6 s6x85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x86 : loses 6 s6x86 :=
  leaf 6 s6x86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x87 : loses 6 s6x87 :=
  leaf 6 s6x87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x88 : loses 6 s6x88 :=
  leaf 6 s6x88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x89 : loses 6 s6x89 :=
  leaf 6 s6x89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x90 : loses 6 s6x90 :=
  leaf 6 s6x90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x91 : loses 6 s6x91 :=
  leaf 6 s6x91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x92 : loses 6 s6x92 :=
  leaf 6 s6x92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x93 : loses 6 s6x93 :=
  leaf 6 s6x93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x94 : loses 6 s6x94 :=
  leaf 6 s6x94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x95 : loses 6 s6x95 :=
  leaf 6 s6x95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x96 : loses 6 s6x96 :=
  leaf 6 s6x96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x97 : loses 6 s6x97 :=
  leaf 6 s6x97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x98 : loses 6 s6x98 :=
  leaf 6 s6x98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x99 : loses 6 s6x99 :=
  leaf 6 s6x99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x100 : loses 6 s6x100 :=
  leaf 6 s6x100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x101 : loses 6 s6x101 :=
  leaf 6 s6x101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x102 : loses 6 s6x102 :=
  leaf 6 s6x102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x103 : loses 6 s6x103 :=
  leaf 6 s6x103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x104 : loses 6 s6x104 :=
  leaf 6 s6x104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x105 : loses 6 s6x105 :=
  leaf 6 s6x105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x106 : loses 6 s6x106 :=
  leaf 6 s6x106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x107 : loses 6 s6x107 :=
  leaf 6 s6x107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x108 : loses 6 s6x108 :=
  leaf 6 s6x108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x109 : loses 6 s6x109 :=
  leaf 6 s6x109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x110 : loses 6 s6x110 :=
  leaf 6 s6x110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x111 : loses 6 s6x111 :=
  leaf 6 s6x111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x112 : loses 6 s6x112 :=
  leaf 6 s6x112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x113 : loses 6 s6x113 :=
  leaf 6 s6x113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x114 : loses 6 s6x114 :=
  leaf 6 s6x114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x115 : loses 6 s6x115 :=
  leaf 6 s6x115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x116 : loses 6 s6x116 :=
  leaf 6 s6x116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x117 : loses 6 s6x117 :=
  leaf 6 s6x117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x118 : loses 6 s6x118 :=
  leaf 6 s6x118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x119 : loses 6 s6x119 :=
  leaf 6 s6x119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x120 : loses 6 s6x120 :=
  leaf 6 s6x120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x121 : loses 6 s6x121 :=
  leaf 6 s6x121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x122 : loses 6 s6x122 :=
  leaf 6 s6x122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x123 : loses 6 s6x123 :=
  leaf 6 s6x123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x124 : loses 6 s6x124 :=
  leaf 6 s6x124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x125 : loses 6 s6x125 :=
  leaf 6 s6x125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x126 : loses 6 s6x126 :=
  leaf 6 s6x126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x127 : loses 6 s6x127 :=
  leaf 6 s6x127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x128 : loses 6 s6x128 :=
  leaf 6 s6x128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x129 : loses 6 s6x129 :=
  leaf 6 s6x129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x130 : loses 6 s6x130 :=
  leaf 6 s6x130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x131 : loses 6 s6x131 :=
  leaf 6 s6x131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x132 : loses 6 s6x132 :=
  leaf 6 s6x132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x133 : loses 6 s6x133 :=
  leaf 6 s6x133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x134 : loses 6 s6x134 :=
  leaf 6 s6x134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x135 : loses 6 s6x135 :=
  leaf 6 s6x135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x136 : loses 6 s6x136 :=
  leaf 6 s6x136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x137 : loses 6 s6x137 :=
  leaf 6 s6x137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x138 : loses 6 s6x138 :=
  leaf 6 s6x138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x139 : loses 6 s6x139 :=
  leaf 6 s6x139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x140 : loses 6 s6x140 :=
  leaf 6 s6x140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x141 : loses 6 s6x141 :=
  leaf 6 s6x141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x142 : loses 6 s6x142 :=
  leaf 6 s6x142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x143 : loses 6 s6x143 :=
  leaf 6 s6x143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x144 : loses 6 s6x144 :=
  leaf 6 s6x144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x145 : loses 6 s6x145 :=
  leaf 6 s6x145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x146 : loses 6 s6x146 :=
  leaf 6 s6x146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x147 : loses 6 s6x147 :=
  leaf 6 s6x147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x148 : loses 6 s6x148 :=
  leaf 6 s6x148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x149 : loses 6 s6x149 :=
  leaf 6 s6x149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x150 : loses 6 s6x150 :=
  leaf 6 s6x150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x151 : loses 6 s6x151 :=
  leaf 6 s6x151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x152 : loses 6 s6x152 :=
  leaf 6 s6x152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x153 : loses 6 s6x153 :=
  leaf 6 s6x153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x154 : loses 6 s6x154 :=
  leaf 6 s6x154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x155 : loses 6 s6x155 :=
  leaf 6 s6x155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x156 : loses 6 s6x156 :=
  leaf 6 s6x156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x157 : loses 6 s6x157 :=
  leaf 6 s6x157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x158 : loses 6 s6x158 :=
  leaf 6 s6x158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x159 : loses 6 s6x159 :=
  leaf 6 s6x159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x160 : loses 6 s6x160 :=
  leaf 6 s6x160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x161 : loses 6 s6x161 :=
  leaf 6 s6x161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x162 : loses 6 s6x162 :=
  leaf 6 s6x162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x163 : loses 6 s6x163 :=
  leaf 6 s6x163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x164 : loses 6 s6x164 :=
  leaf 6 s6x164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x165 : loses 6 s6x165 :=
  leaf 6 s6x165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x166 : loses 6 s6x166 :=
  leaf 6 s6x166 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x167 : loses 6 s6x167 :=
  leaf 6 s6x167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x168 : loses 6 s6x168 :=
  leaf 6 s6x168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x169 : loses 6 s6x169 :=
  leaf 6 s6x169 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x170 : loses 6 s6x170 :=
  leaf 6 s6x170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x171 : loses 6 s6x171 :=
  leaf 6 s6x171 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x172 : loses 6 s6x172 :=
  leaf 6 s6x172 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x173 : loses 6 s6x173 :=
  leaf 6 s6x173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x174 : loses 6 s6x174 :=
  leaf 6 s6x174 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x175 : loses 6 s6x175 :=
  leaf 6 s6x175 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x176 : loses 6 s6x176 :=
  leaf 6 s6x176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x177 : loses 6 s6x177 :=
  leaf 6 s6x177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x178 : loses 6 s6x178 :=
  leaf 6 s6x178 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x179 : loses 6 s6x179 :=
  leaf 6 s6x179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x180 : loses 6 s6x180 :=
  leaf 6 s6x180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x181 : loses 6 s6x181 :=
  leaf 6 s6x181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x182 : loses 6 s6x182 :=
  leaf 6 s6x182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x183 : loses 6 s6x183 :=
  leaf 6 s6x183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x184 : loses 6 s6x184 :=
  leaf 6 s6x184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x185 : loses 6 s6x185 :=
  leaf 6 s6x185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x186 : loses 6 s6x186 :=
  leaf 6 s6x186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x187 : loses 6 s6x187 :=
  leaf 6 s6x187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x188 : loses 6 s6x188 :=
  leaf 6 s6x188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x189 : loses 6 s6x189 :=
  leaf 6 s6x189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x190 : loses 6 s6x190 :=
  leaf 6 s6x190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x191 : loses 6 s6x191 :=
  leaf 6 s6x191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x192 : loses 6 s6x192 :=
  leaf 6 s6x192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x193 : loses 6 s6x193 :=
  leaf 6 s6x193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x194 : loses 6 s6x194 :=
  leaf 6 s6x194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x195 : loses 6 s6x195 :=
  leaf 6 s6x195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x196 : loses 6 s6x196 :=
  leaf 6 s6x196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x197 : loses 6 s6x197 :=
  leaf 6 s6x197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x198 : loses 6 s6x198 :=
  leaf 6 s6x198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x199 : loses 6 s6x199 :=
  leaf 6 s6x199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x200 : loses 6 s6x200 :=
  leaf 6 s6x200 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x201 : loses 6 s6x201 :=
  leaf 6 s6x201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x202 : loses 6 s6x202 :=
  leaf 6 s6x202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x203 : loses 6 s6x203 :=
  leaf 6 s6x203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x204 : loses 6 s6x204 :=
  leaf 6 s6x204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x205 : loses 6 s6x205 :=
  leaf 6 s6x205 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x206 : loses 6 s6x206 :=
  leaf 6 s6x206 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x207 : loses 6 s6x207 :=
  leaf 6 s6x207 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x208 : loses 6 s6x208 :=
  leaf 6 s6x208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x209 : loses 6 s6x209 :=
  leaf 6 s6x209 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x210 : loses 6 s6x210 :=
  leaf 6 s6x210 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x211 : loses 6 s6x211 :=
  leaf 6 s6x211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x212 : loses 6 s6x212 :=
  leaf 6 s6x212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x213 : loses 6 s6x213 :=
  leaf 6 s6x213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x214 : loses 6 s6x214 :=
  leaf 6 s6x214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x215 : loses 6 s6x215 :=
  leaf 6 s6x215 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x216 : loses 6 s6x216 :=
  leaf 6 s6x216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x217 : loses 6 s6x217 :=
  leaf 6 s6x217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x218 : loses 6 s6x218 :=
  leaf 6 s6x218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x219 : loses 6 s6x219 :=
  leaf 6 s6x219 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x220 : loses 6 s6x220 :=
  leaf 6 s6x220 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x221 : loses 6 s6x221 :=
  leaf 6 s6x221 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x222 : loses 6 s6x222 :=
  leaf 6 s6x222 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x223 : loses 6 s6x223 :=
  leaf 6 s6x223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x224 : loses 6 s6x224 :=
  leaf 6 s6x224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x225 : loses 6 s6x225 :=
  leaf 6 s6x225 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x226 : loses 6 s6x226 :=
  leaf 6 s6x226 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x227 : loses 6 s6x227 :=
  leaf 6 s6x227 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x228 : loses 6 s6x228 :=
  leaf 6 s6x228 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x229 : loses 6 s6x229 :=
  leaf 6 s6x229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x230 : loses 6 s6x230 :=
  leaf 6 s6x230 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x231 : loses 6 s6x231 :=
  leaf 6 s6x231 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x232 : loses 6 s6x232 :=
  leaf 6 s6x232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x233 : loses 6 s6x233 :=
  leaf 6 s6x233 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x234 : loses 6 s6x234 :=
  leaf 6 s6x234 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x235 : loses 6 s6x235 :=
  leaf 6 s6x235 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x236 : loses 6 s6x236 :=
  leaf 6 s6x236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x237 : loses 6 s6x237 :=
  leaf 6 s6x237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x238 : loses 6 s6x238 :=
  leaf 6 s6x238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x239 : loses 6 s6x239 :=
  leaf 6 s6x239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x240 : loses 6 s6x240 :=
  leaf 6 s6x240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x241 : loses 6 s6x241 :=
  leaf 6 s6x241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x242 : loses 6 s6x242 :=
  leaf 6 s6x242 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x243 : loses 6 s6x243 :=
  leaf 6 s6x243 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x244 : loses 6 s6x244 :=
  leaf 6 s6x244 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x245 : loses 6 s6x245 :=
  leaf 6 s6x245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x246 : loses 6 s6x246 :=
  leaf 6 s6x246 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x247 : loses 6 s6x247 :=
  leaf 6 s6x247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x248 : loses 6 s6x248 :=
  leaf 6 s6x248 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x249 : loses 6 s6x249 :=
  leaf 6 s6x249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x250 : loses 6 s6x250 :=
  leaf 6 s6x250 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x251 : loses 6 s6x251 :=
  leaf 6 s6x251 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x252 : loses 6 s6x252 :=
  leaf 6 s6x252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x253 : loses 6 s6x253 :=
  leaf 6 s6x253 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x254 : loses 6 s6x254 :=
  leaf 6 s6x254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x255 : loses 6 s6x255 :=
  leaf 6 s6x255 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x256 : loses 6 s6x256 :=
  leaf 6 s6x256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x257 : loses 6 s6x257 :=
  leaf 6 s6x257 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x258 : loses 6 s6x258 :=
  leaf 6 s6x258 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x259 : loses 6 s6x259 :=
  leaf 6 s6x259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x260 : loses 6 s6x260 :=
  leaf 6 s6x260 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x261 : loses 6 s6x261 :=
  leaf 6 s6x261 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x262 : loses 6 s6x262 :=
  leaf 6 s6x262 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x263 : loses 6 s6x263 :=
  leaf 6 s6x263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x264 : loses 6 s6x264 :=
  leaf 6 s6x264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x265 : loses 6 s6x265 :=
  leaf 6 s6x265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x266 : loses 6 s6x266 :=
  leaf 6 s6x266 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x267 : loses 6 s6x267 :=
  leaf 6 s6x267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x268 : loses 6 s6x268 :=
  leaf 6 s6x268 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x269 : loses 6 s6x269 :=
  leaf 6 s6x269 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x270 : loses 6 s6x270 :=
  leaf 6 s6x270 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x271 : loses 6 s6x271 :=
  leaf 6 s6x271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x272 : loses 6 s6x272 :=
  leaf 6 s6x272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x273 : loses 6 s6x273 :=
  leaf 6 s6x273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x274 : loses 6 s6x274 :=
  leaf 6 s6x274 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x275 : loses 6 s6x275 :=
  leaf 6 s6x275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x276 : loses 6 s6x276 :=
  leaf 6 s6x276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x277 : loses 6 s6x277 :=
  leaf 6 s6x277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x278 : loses 6 s6x278 :=
  leaf 6 s6x278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x279 : loses 6 s6x279 :=
  leaf 6 s6x279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x280 : loses 6 s6x280 :=
  leaf 6 s6x280 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x281 : loses 6 s6x281 :=
  leaf 6 s6x281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x282 : loses 6 s6x282 :=
  leaf 6 s6x282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x283 : loses 6 s6x283 :=
  leaf 6 s6x283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x284 : loses 6 s6x284 :=
  leaf 6 s6x284 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x285 : loses 6 s6x285 :=
  leaf 6 s6x285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x286 : loses 6 s6x286 :=
  leaf 6 s6x286 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x287 : loses 6 s6x287 :=
  leaf 6 s6x287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x288 : loses 6 s6x288 :=
  leaf 6 s6x288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x289 : loses 6 s6x289 :=
  leaf 6 s6x289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x290 : loses 6 s6x290 :=
  leaf 6 s6x290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x291 : loses 6 s6x291 :=
  leaf 6 s6x291 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x292 : loses 6 s6x292 :=
  leaf 6 s6x292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x293 : loses 6 s6x293 :=
  leaf 6 s6x293 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x294 : loses 6 s6x294 :=
  leaf 6 s6x294 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x295 : loses 6 s6x295 :=
  leaf 6 s6x295 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x296 : loses 6 s6x296 :=
  leaf 6 s6x296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x297 : loses 6 s6x297 :=
  leaf 6 s6x297 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x298 : loses 6 s6x298 :=
  leaf 6 s6x298 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x299 : loses 6 s6x299 :=
  leaf 6 s6x299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x300 : loses 6 s6x300 :=
  leaf 6 s6x300 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x301 : loses 6 s6x301 :=
  leaf 6 s6x301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x302 : loses 6 s6x302 :=
  leaf 6 s6x302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x303 : loses 6 s6x303 :=
  leaf 6 s6x303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x304 : loses 6 s6x304 :=
  leaf 6 s6x304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x305 : loses 6 s6x305 :=
  leaf 6 s6x305 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x306 : loses 6 s6x306 :=
  leaf 6 s6x306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x307 : loses 6 s6x307 :=
  leaf 6 s6x307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x308 : loses 6 s6x308 :=
  leaf 6 s6x308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x309 : loses 6 s6x309 :=
  leaf 6 s6x309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x310 : loses 6 s6x310 :=
  leaf 6 s6x310 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x311 : loses 6 s6x311 :=
  leaf 6 s6x311 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x312 : loses 6 s6x312 :=
  leaf 6 s6x312 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x313 : loses 6 s6x313 :=
  leaf 6 s6x313 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x314 : loses 6 s6x314 :=
  leaf 6 s6x314 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x315 : loses 6 s6x315 :=
  leaf 6 s6x315 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x316 : loses 6 s6x316 :=
  leaf 6 s6x316 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x317 : loses 6 s6x317 :=
  leaf 6 s6x317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x318 : loses 6 s6x318 :=
  leaf 6 s6x318 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x319 : loses 6 s6x319 :=
  leaf 6 s6x319 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x320 : loses 6 s6x320 :=
  leaf 6 s6x320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x321 : loses 6 s6x321 :=
  leaf 6 s6x321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x322 : loses 6 s6x322 :=
  leaf 6 s6x322 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x323 : loses 6 s6x323 :=
  leaf 6 s6x323 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x324 : loses 6 s6x324 :=
  leaf 6 s6x324 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x325 : loses 6 s6x325 :=
  leaf 6 s6x325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x326 : loses 6 s6x326 :=
  leaf 6 s6x326 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x327 : loses 6 s6x327 :=
  leaf 6 s6x327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x328 : loses 6 s6x328 :=
  leaf 6 s6x328 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x329 : loses 6 s6x329 :=
  leaf 6 s6x329 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x330 : loses 6 s6x330 :=
  leaf 6 s6x330 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x331 : loses 6 s6x331 :=
  leaf 6 s6x331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x332 : loses 6 s6x332 :=
  leaf 6 s6x332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x333 : loses 6 s6x333 :=
  leaf 6 s6x333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x334 : loses 6 s6x334 :=
  leaf 6 s6x334 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x335 : loses 6 s6x335 :=
  leaf 6 s6x335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x336 : loses 6 s6x336 :=
  leaf 6 s6x336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x337 : loses 6 s6x337 :=
  leaf 6 s6x337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x338 : loses 6 s6x338 :=
  leaf 6 s6x338 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x339 : loses 6 s6x339 :=
  leaf 6 s6x339 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x340 : loses 6 s6x340 :=
  leaf 6 s6x340 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x341 : loses 6 s6x341 :=
  leaf 6 s6x341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x342 : loses 6 s6x342 :=
  leaf 6 s6x342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x343 : loses 6 s6x343 :=
  leaf 6 s6x343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x344 : loses 6 s6x344 :=
  leaf 6 s6x344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x345 : loses 6 s6x345 :=
  leaf 6 s6x345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x346 : loses 6 s6x346 :=
  leaf 6 s6x346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x347 : loses 6 s6x347 :=
  leaf 6 s6x347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x348 : loses 6 s6x348 :=
  leaf 6 s6x348 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x349 : loses 6 s6x349 :=
  leaf 6 s6x349 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x350 : loses 6 s6x350 :=
  leaf 6 s6x350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x351 : loses 6 s6x351 :=
  leaf 6 s6x351 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x352 : loses 6 s6x352 :=
  leaf 6 s6x352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x353 : loses 6 s6x353 :=
  leaf 6 s6x353 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x354 : loses 6 s6x354 :=
  leaf 6 s6x354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x355 : loses 6 s6x355 :=
  leaf 6 s6x355 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x356 : loses 6 s6x356 :=
  leaf 6 s6x356 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x357 : loses 6 s6x357 :=
  leaf 6 s6x357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x358 : loses 6 s6x358 :=
  leaf 6 s6x358 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x359 : loses 6 s6x359 :=
  leaf 6 s6x359 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x360 : loses 6 s6x360 :=
  leaf 6 s6x360 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x361 : loses 6 s6x361 :=
  leaf 6 s6x361 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x362 : loses 6 s6x362 :=
  leaf 6 s6x362 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x363 : loses 6 s6x363 :=
  leaf 6 s6x363 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x364 : loses 6 s6x364 :=
  leaf 6 s6x364 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x365 : loses 6 s6x365 :=
  leaf 6 s6x365 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x366 : loses 6 s6x366 :=
  leaf 6 s6x366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x367 : loses 6 s6x367 :=
  leaf 6 s6x367 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x368 : loses 6 s6x368 :=
  leaf 6 s6x368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x369 : loses 6 s6x369 :=
  leaf 6 s6x369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x370 : loses 6 s6x370 :=
  leaf 6 s6x370 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x371 : loses 6 s6x371 :=
  leaf 6 s6x371 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x372 : loses 6 s6x372 :=
  leaf 6 s6x372 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x373 : loses 6 s6x373 :=
  leaf 6 s6x373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x374 : loses 6 s6x374 :=
  leaf 6 s6x374 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x375 : loses 6 s6x375 :=
  leaf 6 s6x375 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x376 : loses 6 s6x376 :=
  leaf 6 s6x376 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x377 : loses 6 s6x377 :=
  leaf 6 s6x377 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x378 : loses 6 s6x378 :=
  leaf 6 s6x378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x379 : loses 6 s6x379 :=
  leaf 6 s6x379 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x380 : loses 6 s6x380 :=
  leaf 6 s6x380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x381 : loses 6 s6x381 :=
  leaf 6 s6x381 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x382 : loses 6 s6x382 :=
  leaf 6 s6x382 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x383 : loses 6 s6x383 :=
  leaf 6 s6x383 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x384 : loses 6 s6x384 :=
  leaf 6 s6x384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x385 : loses 6 s6x385 :=
  leaf 6 s6x385 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x386 : loses 6 s6x386 :=
  leaf 6 s6x386 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x387 : loses 6 s6x387 :=
  leaf 6 s6x387 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x388 : loses 6 s6x388 :=
  leaf 6 s6x388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x389 : loses 6 s6x389 :=
  leaf 6 s6x389 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x390 : loses 6 s6x390 :=
  leaf 6 s6x390 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x391 : loses 6 s6x391 :=
  leaf 6 s6x391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x392 : loses 6 s6x392 :=
  leaf 6 s6x392 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x393 : loses 6 s6x393 :=
  leaf 6 s6x393 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x394 : loses 6 s6x394 :=
  leaf 6 s6x394 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x395 : loses 6 s6x395 :=
  leaf 6 s6x395 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x396 : loses 6 s6x396 :=
  leaf 6 s6x396 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x397 : loses 6 s6x397 :=
  leaf 6 s6x397 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x398 : loses 6 s6x398 :=
  leaf 6 s6x398 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x399 : loses 6 s6x399 :=
  leaf 6 s6x399 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x400 : loses 6 s6x400 :=
  leaf 6 s6x400 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x401 : loses 6 s6x401 :=
  leaf 6 s6x401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x402 : loses 6 s6x402 :=
  leaf 6 s6x402 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x403 : loses 6 s6x403 :=
  leaf 6 s6x403 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x404 : loses 6 s6x404 :=
  leaf 6 s6x404 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x405 : loses 6 s6x405 :=
  leaf 6 s6x405 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x406 : loses 6 s6x406 :=
  leaf 6 s6x406 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x407 : loses 6 s6x407 :=
  leaf 6 s6x407 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x408 : loses 6 s6x408 :=
  leaf 6 s6x408 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x409 : loses 6 s6x409 :=
  leaf 6 s6x409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x410 : loses 6 s6x410 :=
  leaf 6 s6x410 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x411 : loses 6 s6x411 :=
  leaf 6 s6x411 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x412 : loses 6 s6x412 :=
  leaf 6 s6x412 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x413 : loses 6 s6x413 :=
  leaf 6 s6x413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x414 : loses 6 s6x414 :=
  leaf 6 s6x414 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x415 : loses 6 s6x415 :=
  leaf 6 s6x415 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x416 : loses 6 s6x416 :=
  leaf 6 s6x416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x417 : loses 6 s6x417 :=
  leaf 6 s6x417 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x418 : loses 6 s6x418 :=
  leaf 6 s6x418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x419 : loses 6 s6x419 :=
  leaf 6 s6x419 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x420 : loses 6 s6x420 :=
  leaf 6 s6x420 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x421 : loses 6 s6x421 :=
  leaf 6 s6x421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x422 : loses 6 s6x422 :=
  leaf 6 s6x422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x423 : loses 6 s6x423 :=
  leaf 6 s6x423 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x424 : loses 6 s6x424 :=
  leaf 6 s6x424 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x425 : loses 6 s6x425 :=
  leaf 6 s6x425 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x426 : loses 6 s6x426 :=
  leaf 6 s6x426 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x427 : loses 6 s6x427 :=
  leaf 6 s6x427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x428 : loses 6 s6x428 :=
  leaf 6 s6x428 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x429 : loses 6 s6x429 :=
  leaf 6 s6x429 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x430 : loses 6 s6x430 :=
  leaf 6 s6x430 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x431 : loses 6 s6x431 :=
  leaf 6 s6x431 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x432 : loses 6 s6x432 :=
  leaf 6 s6x432 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x433 : loses 6 s6x433 :=
  leaf 6 s6x433 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x434 : loses 6 s6x434 :=
  leaf 6 s6x434 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x435 : loses 6 s6x435 :=
  leaf 6 s6x435 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x436 : loses 6 s6x436 :=
  leaf 6 s6x436 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x437 : loses 6 s6x437 :=
  leaf 6 s6x437 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x438 : loses 6 s6x438 :=
  leaf 6 s6x438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x439 : loses 6 s6x439 :=
  leaf 6 s6x439 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x440 : loses 6 s6x440 :=
  leaf 6 s6x440 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x441 : loses 6 s6x441 :=
  leaf 6 s6x441 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x442 : loses 6 s6x442 :=
  leaf 6 s6x442 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x443 : loses 6 s6x443 :=
  leaf 6 s6x443 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x444 : loses 6 s6x444 :=
  leaf 6 s6x444 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x445 : loses 6 s6x445 :=
  leaf 6 s6x445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x446 : loses 6 s6x446 :=
  leaf 6 s6x446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x447 : loses 6 s6x447 :=
  leaf 6 s6x447 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x448 : loses 6 s6x448 :=
  leaf 6 s6x448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x449 : loses 6 s6x449 :=
  leaf 6 s6x449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x450 : loses 6 s6x450 :=
  leaf 6 s6x450 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x451 : loses 6 s6x451 :=
  leaf 6 s6x451 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x452 : loses 6 s6x452 :=
  leaf 6 s6x452 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x453 : loses 6 s6x453 :=
  leaf 6 s6x453 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x454 : loses 6 s6x454 :=
  leaf 6 s6x454 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x455 : loses 6 s6x455 :=
  leaf 6 s6x455 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x456 : loses 6 s6x456 :=
  leaf 6 s6x456 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x457 : loses 6 s6x457 :=
  leaf 6 s6x457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x458 : loses 6 s6x458 :=
  leaf 6 s6x458 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x459 : loses 6 s6x459 :=
  leaf 6 s6x459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x460 : loses 6 s6x460 :=
  leaf 6 s6x460 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x461 : loses 6 s6x461 :=
  leaf 6 s6x461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x462 : loses 6 s6x462 :=
  leaf 6 s6x462 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x463 : loses 6 s6x463 :=
  leaf 6 s6x463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x464 : loses 6 s6x464 :=
  leaf 6 s6x464 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x465 : loses 6 s6x465 :=
  leaf 6 s6x465 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x466 : loses 6 s6x466 :=
  leaf 6 s6x466 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x467 : loses 6 s6x467 :=
  leaf 6 s6x467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x468 : loses 6 s6x468 :=
  leaf 6 s6x468 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x469 : loses 6 s6x469 :=
  leaf 6 s6x469 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x470 : loses 6 s6x470 :=
  leaf 6 s6x470 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x471 : loses 6 s6x471 :=
  leaf 6 s6x471 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x472 : loses 6 s6x472 :=
  leaf 6 s6x472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x473 : loses 6 s6x473 :=
  leaf 6 s6x473 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x474 : loses 6 s6x474 :=
  leaf 6 s6x474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x475 : loses 6 s6x475 :=
  leaf 6 s6x475 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x476 : loses 6 s6x476 :=
  leaf 6 s6x476 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x477 : loses 6 s6x477 :=
  leaf 6 s6x477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x478 : loses 6 s6x478 :=
  leaf 6 s6x478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x479 : loses 6 s6x479 :=
  leaf 6 s6x479 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x480 : loses 6 s6x480 :=
  leaf 6 s6x480 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x481 : loses 6 s6x481 :=
  leaf 6 s6x481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x482 : loses 6 s6x482 :=
  leaf 6 s6x482 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x483 : loses 6 s6x483 :=
  leaf 6 s6x483 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x484 : loses 6 s6x484 :=
  leaf 6 s6x484 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x485 : loses 6 s6x485 :=
  leaf 6 s6x485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x486 : loses 6 s6x486 :=
  leaf 6 s6x486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x487 : loses 6 s6x487 :=
  leaf 6 s6x487 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x488 : loses 6 s6x488 :=
  leaf 6 s6x488 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x489 : loses 6 s6x489 :=
  leaf 6 s6x489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x490 : loses 6 s6x490 :=
  leaf 6 s6x490 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x491 : loses 6 s6x491 :=
  leaf 6 s6x491 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x492 : loses 6 s6x492 :=
  leaf 6 s6x492 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x493 : loses 6 s6x493 :=
  leaf 6 s6x493 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x494 : loses 6 s6x494 :=
  leaf 6 s6x494 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x495 : loses 6 s6x495 :=
  leaf 6 s6x495 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x496 : loses 6 s6x496 :=
  leaf 6 s6x496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x497 : loses 6 s6x497 :=
  leaf 6 s6x497 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x498 : loses 6 s6x498 :=
  leaf 6 s6x498 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x499 : loses 6 s6x499 :=
  leaf 6 s6x499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x500 : loses 6 s6x500 :=
  leaf 6 s6x500 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x501 : loses 6 s6x501 :=
  leaf 6 s6x501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x502 : loses 6 s6x502 :=
  leaf 6 s6x502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x503 : loses 6 s6x503 :=
  leaf 6 s6x503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x504 : loses 6 s6x504 :=
  leaf 6 s6x504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x505 : loses 6 s6x505 :=
  leaf 6 s6x505 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x506 : loses 6 s6x506 :=
  leaf 6 s6x506 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x507 : loses 6 s6x507 :=
  leaf 6 s6x507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x508 : loses 6 s6x508 :=
  leaf 6 s6x508 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x509 : loses 6 s6x509 :=
  leaf 6 s6x509 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x510 : loses 6 s6x510 :=
  leaf 6 s6x510 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x511 : loses 6 s6x511 :=
  leaf 6 s6x511 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x512 : loses 6 s6x512 :=
  leaf 6 s6x512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x513 : loses 6 s6x513 :=
  leaf 6 s6x513 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x514 : loses 6 s6x514 :=
  leaf 6 s6x514 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x515 : loses 6 s6x515 :=
  leaf 6 s6x515 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x516 : loses 6 s6x516 :=
  leaf 6 s6x516 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x517 : loses 6 s6x517 :=
  leaf 6 s6x517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x518 : loses 6 s6x518 :=
  leaf 6 s6x518 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x519 : loses 6 s6x519 :=
  leaf 6 s6x519 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x520 : loses 6 s6x520 :=
  leaf 6 s6x520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x521 : loses 6 s6x521 :=
  leaf 6 s6x521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x522 : loses 6 s6x522 :=
  leaf 6 s6x522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x523 : loses 6 s6x523 :=
  leaf 6 s6x523 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x524 : loses 6 s6x524 :=
  leaf 6 s6x524 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x525 : loses 6 s6x525 :=
  leaf 6 s6x525 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x526 : loses 6 s6x526 :=
  leaf 6 s6x526 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x527 : loses 6 s6x527 :=
  leaf 6 s6x527 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x528 : loses 6 s6x528 :=
  leaf 6 s6x528 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x529 : loses 6 s6x529 :=
  leaf 6 s6x529 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x530 : loses 6 s6x530 :=
  leaf 6 s6x530 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x531 : loses 6 s6x531 :=
  leaf 6 s6x531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x532 : loses 6 s6x532 :=
  leaf 6 s6x532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x533 : loses 6 s6x533 :=
  leaf 6 s6x533 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x534 : loses 6 s6x534 :=
  leaf 6 s6x534 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x535 : loses 6 s6x535 :=
  leaf 6 s6x535 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x536 : loses 6 s6x536 :=
  leaf 6 s6x536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x537 : loses 6 s6x537 :=
  leaf 6 s6x537 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x538 : loses 6 s6x538 :=
  leaf 6 s6x538 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x539 : loses 6 s6x539 :=
  leaf 6 s6x539 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x540 : loses 6 s6x540 :=
  leaf 6 s6x540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x541 : loses 6 s6x541 :=
  leaf 6 s6x541 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x542 : loses 6 s6x542 :=
  leaf 6 s6x542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x543 : loses 6 s6x543 :=
  leaf 6 s6x543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x544 : loses 6 s6x544 :=
  leaf 6 s6x544 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x545 : loses 6 s6x545 :=
  leaf 6 s6x545 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x546 : loses 6 s6x546 :=
  leaf 6 s6x546 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x547 : loses 6 s6x547 :=
  leaf 6 s6x547 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x548 : loses 6 s6x548 :=
  leaf 6 s6x548 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x549 : loses 6 s6x549 :=
  leaf 6 s6x549 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x550 : loses 6 s6x550 :=
  leaf 6 s6x550 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x551 : loses 6 s6x551 :=
  leaf 6 s6x551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x552 : loses 6 s6x552 :=
  leaf 6 s6x552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x553 : loses 6 s6x553 :=
  leaf 6 s6x553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x554 : loses 6 s6x554 :=
  leaf 6 s6x554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x555 : loses 6 s6x555 :=
  leaf 6 s6x555 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x556 : loses 6 s6x556 :=
  leaf 6 s6x556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x557 : loses 6 s6x557 :=
  leaf 6 s6x557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x558 : loses 6 s6x558 :=
  leaf 6 s6x558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x559 : loses 6 s6x559 :=
  leaf 6 s6x559 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x560 : loses 6 s6x560 :=
  leaf 6 s6x560 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x561 : loses 6 s6x561 :=
  leaf 6 s6x561 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x562 : loses 6 s6x562 :=
  leaf 6 s6x562 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x563 : loses 6 s6x563 :=
  leaf 6 s6x563 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x564 : loses 6 s6x564 :=
  leaf 6 s6x564 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x565 : loses 6 s6x565 :=
  leaf 6 s6x565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x566 : loses 6 s6x566 :=
  leaf 6 s6x566 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x567 : loses 6 s6x567 :=
  leaf 6 s6x567 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x568 : loses 6 s6x568 :=
  leaf 6 s6x568 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x569 : loses 6 s6x569 :=
  leaf 6 s6x569 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x570 : loses 6 s6x570 :=
  leaf 6 s6x570 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x571 : loses 6 s6x571 :=
  leaf 6 s6x571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x572 : loses 6 s6x572 :=
  leaf 6 s6x572 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x573 : loses 6 s6x573 :=
  leaf 6 s6x573 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x574 : loses 6 s6x574 :=
  leaf 6 s6x574 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x575 : loses 6 s6x575 :=
  leaf 6 s6x575 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x576 : loses 6 s6x576 :=
  leaf 6 s6x576 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x577 : loses 6 s6x577 :=
  leaf 6 s6x577 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x578 : loses 6 s6x578 :=
  leaf 6 s6x578 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x579 : loses 6 s6x579 :=
  leaf 6 s6x579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x580 : loses 6 s6x580 :=
  leaf 6 s6x580 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x581 : loses 6 s6x581 :=
  leaf 6 s6x581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x582 : loses 6 s6x582 :=
  leaf 6 s6x582 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x583 : loses 6 s6x583 :=
  leaf 6 s6x583 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x584 : loses 6 s6x584 :=
  leaf 6 s6x584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x585 : loses 6 s6x585 :=
  leaf 6 s6x585 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x586 : loses 6 s6x586 :=
  leaf 6 s6x586 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x587 : loses 6 s6x587 :=
  leaf 6 s6x587 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x588 : loses 6 s6x588 :=
  leaf 6 s6x588 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x589 : loses 6 s6x589 :=
  leaf 6 s6x589 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x590 : loses 6 s6x590 :=
  leaf 6 s6x590 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x591 : loses 6 s6x591 :=
  leaf 6 s6x591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x592 : loses 6 s6x592 :=
  leaf 6 s6x592 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x593 : loses 6 s6x593 :=
  leaf 6 s6x593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x594 : loses 6 s6x594 :=
  leaf 6 s6x594 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x595 : loses 6 s6x595 :=
  leaf 6 s6x595 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x596 : loses 6 s6x596 :=
  leaf 6 s6x596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x597 : loses 6 s6x597 :=
  leaf 6 s6x597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x598 : loses 6 s6x598 :=
  leaf 6 s6x598 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x599 : loses 6 s6x599 :=
  leaf 6 s6x599 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x600 : loses 6 s6x600 :=
  leaf 6 s6x600 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x601 : loses 6 s6x601 :=
  leaf 6 s6x601 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x602 : loses 6 s6x602 :=
  leaf 6 s6x602 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x603 : loses 6 s6x603 :=
  leaf 6 s6x603 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x604 : loses 6 s6x604 :=
  leaf 6 s6x604 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x605 : loses 6 s6x605 :=
  leaf 6 s6x605 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x606 : loses 6 s6x606 :=
  leaf 6 s6x606 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x607 : loses 6 s6x607 :=
  leaf 6 s6x607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x608 : loses 6 s6x608 :=
  leaf 6 s6x608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x609 : loses 6 s6x609 :=
  leaf 6 s6x609 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x610 : loses 6 s6x610 :=
  leaf 6 s6x610 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x611 : loses 6 s6x611 :=
  leaf 6 s6x611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x612 : loses 6 s6x612 :=
  leaf 6 s6x612 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x613 : loses 6 s6x613 :=
  leaf 6 s6x613 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x614 : loses 6 s6x614 :=
  leaf 6 s6x614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x615 : loses 6 s6x615 :=
  leaf 6 s6x615 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x616 : loses 6 s6x616 :=
  leaf 6 s6x616 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x617 : loses 6 s6x617 :=
  leaf 6 s6x617 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x618 : loses 6 s6x618 :=
  leaf 6 s6x618 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x619 : loses 6 s6x619 :=
  leaf 6 s6x619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x620 : loses 6 s6x620 :=
  leaf 6 s6x620 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x621 : loses 6 s6x621 :=
  leaf 6 s6x621 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x622 : loses 6 s6x622 :=
  leaf 6 s6x622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x623 : loses 6 s6x623 :=
  leaf 6 s6x623 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x624 : loses 6 s6x624 :=
  leaf 6 s6x624 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x625 : loses 6 s6x625 :=
  leaf 6 s6x625 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x626 : loses 6 s6x626 :=
  leaf 6 s6x626 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x627 : loses 6 s6x627 :=
  leaf 6 s6x627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x628 : loses 6 s6x628 :=
  leaf 6 s6x628 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x629 : loses 6 s6x629 :=
  leaf 6 s6x629 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x630 : loses 6 s6x630 :=
  leaf 6 s6x630 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x631 : loses 6 s6x631 :=
  leaf 6 s6x631 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x632 : loses 6 s6x632 :=
  leaf 6 s6x632 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x633 : loses 6 s6x633 :=
  leaf 6 s6x633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x634 : loses 6 s6x634 :=
  leaf 6 s6x634 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x635 : loses 6 s6x635 :=
  leaf 6 s6x635 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x636 : loses 6 s6x636 :=
  leaf 6 s6x636 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x637 : loses 6 s6x637 :=
  leaf 6 s6x637 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x638 : loses 6 s6x638 :=
  leaf 6 s6x638 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x639 : loses 6 s6x639 :=
  leaf 6 s6x639 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x640 : loses 6 s6x640 :=
  leaf 6 s6x640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x641 : loses 6 s6x641 :=
  leaf 6 s6x641 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x642 : loses 6 s6x642 :=
  leaf 6 s6x642 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x643 : loses 6 s6x643 :=
  leaf 6 s6x643 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x644 : loses 6 s6x644 :=
  leaf 6 s6x644 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x645 : loses 6 s6x645 :=
  leaf 6 s6x645 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x646 : loses 6 s6x646 :=
  leaf 6 s6x646 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x647 : loses 6 s6x647 :=
  leaf 6 s6x647 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x648 : loses 6 s6x648 :=
  leaf 6 s6x648 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x649 : loses 6 s6x649 :=
  leaf 6 s6x649 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x650 : loses 6 s6x650 :=
  leaf 6 s6x650 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x651 : loses 6 s6x651 :=
  leaf 6 s6x651 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x652 : loses 6 s6x652 :=
  leaf 6 s6x652 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x653 : loses 6 s6x653 :=
  leaf 6 s6x653 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x654 : loses 6 s6x654 :=
  leaf 6 s6x654 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x655 : loses 6 s6x655 :=
  leaf 6 s6x655 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x656 : loses 6 s6x656 :=
  leaf 6 s6x656 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x657 : loses 6 s6x657 :=
  leaf 6 s6x657 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x658 : loses 6 s6x658 :=
  leaf 6 s6x658 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x659 : loses 6 s6x659 :=
  leaf 6 s6x659 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x660 : loses 6 s6x660 :=
  leaf 6 s6x660 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x661 : loses 6 s6x661 :=
  leaf 6 s6x661 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x662 : loses 6 s6x662 :=
  leaf 6 s6x662 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x663 : loses 6 s6x663 :=
  leaf 6 s6x663 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x664 : loses 6 s6x664 :=
  leaf 6 s6x664 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x665 : loses 6 s6x665 :=
  leaf 6 s6x665 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x666 : loses 6 s6x666 :=
  leaf 6 s6x666 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x667 : loses 6 s6x667 :=
  leaf 6 s6x667 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x668 : loses 6 s6x668 :=
  leaf 6 s6x668 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x669 : loses 6 s6x669 :=
  leaf 6 s6x669 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x670 : loses 6 s6x670 :=
  leaf 6 s6x670 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x671 : loses 6 s6x671 :=
  leaf 6 s6x671 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x672 : loses 6 s6x672 :=
  leaf 6 s6x672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x673 : loses 6 s6x673 :=
  leaf 6 s6x673 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x674 : loses 6 s6x674 :=
  leaf 6 s6x674 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x675 : loses 6 s6x675 :=
  leaf 6 s6x675 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x676 : loses 6 s6x676 :=
  leaf 6 s6x676 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x677 : loses 6 s6x677 :=
  leaf 6 s6x677 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x678 : loses 6 s6x678 :=
  leaf 6 s6x678 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x679 : loses 6 s6x679 :=
  leaf 6 s6x679 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x680 : loses 6 s6x680 :=
  leaf 6 s6x680 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x681 : loses 6 s6x681 :=
  leaf 6 s6x681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x682 : loses 6 s6x682 :=
  leaf 6 s6x682 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x683 : loses 6 s6x683 :=
  leaf 6 s6x683 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x684 : loses 6 s6x684 :=
  leaf 6 s6x684 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x685 : loses 6 s6x685 :=
  leaf 6 s6x685 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x686 : loses 6 s6x686 :=
  leaf 6 s6x686 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x687 : loses 6 s6x687 :=
  leaf 6 s6x687 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x688 : loses 6 s6x688 :=
  leaf 6 s6x688 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x689 : loses 6 s6x689 :=
  leaf 6 s6x689 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x690 : loses 6 s6x690 :=
  leaf 6 s6x690 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x691 : loses 6 s6x691 :=
  leaf 6 s6x691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x692 : loses 6 s6x692 :=
  leaf 6 s6x692 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x693 : loses 6 s6x693 :=
  leaf 6 s6x693 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x694 : loses 6 s6x694 :=
  leaf 6 s6x694 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x695 : loses 6 s6x695 :=
  leaf 6 s6x695 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x696 : loses 6 s6x696 :=
  leaf 6 s6x696 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x697 : loses 6 s6x697 :=
  leaf 6 s6x697 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x698 : loses 6 s6x698 :=
  leaf 6 s6x698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x699 : loses 6 s6x699 :=
  leaf 6 s6x699 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x700 : loses 6 s6x700 :=
  leaf 6 s6x700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x701 : loses 6 s6x701 :=
  leaf 6 s6x701 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x702 : loses 6 s6x702 :=
  leaf 6 s6x702 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x703 : loses 6 s6x703 :=
  leaf 6 s6x703 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x704 : loses 6 s6x704 :=
  leaf 6 s6x704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x705 : loses 6 s6x705 :=
  leaf 6 s6x705 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x706 : loses 6 s6x706 :=
  leaf 6 s6x706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x707 : loses 6 s6x707 :=
  leaf 6 s6x707 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x708 : loses 6 s6x708 :=
  leaf 6 s6x708 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x709 : loses 6 s6x709 :=
  leaf 6 s6x709 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x710 : loses 6 s6x710 :=
  leaf 6 s6x710 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x711 : loses 6 s6x711 :=
  leaf 6 s6x711 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x712 : loses 6 s6x712 :=
  leaf 6 s6x712 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x713 : loses 6 s6x713 :=
  leaf 6 s6x713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x714 : loses 6 s6x714 :=
  leaf 6 s6x714 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x715 : loses 6 s6x715 :=
  leaf 6 s6x715 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x716 : loses 6 s6x716 :=
  leaf 6 s6x716 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x717 : loses 6 s6x717 :=
  leaf 6 s6x717 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x718 : loses 6 s6x718 :=
  leaf 6 s6x718 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x719 : loses 6 s6x719 :=
  leaf 6 s6x719 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x720 : loses 6 s6x720 :=
  leaf 6 s6x720 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x721 : loses 6 s6x721 :=
  leaf 6 s6x721 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x722 : loses 6 s6x722 :=
  leaf 6 s6x722 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x723 : loses 6 s6x723 :=
  leaf 6 s6x723 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x724 : loses 6 s6x724 :=
  leaf 6 s6x724 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x725 : loses 6 s6x725 :=
  leaf 6 s6x725 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x726 : loses 6 s6x726 :=
  leaf 6 s6x726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x727 : loses 6 s6x727 :=
  leaf 6 s6x727 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x728 : loses 6 s6x728 :=
  leaf 6 s6x728 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x729 : loses 6 s6x729 :=
  leaf 6 s6x729 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x730 : loses 6 s6x730 :=
  leaf 6 s6x730 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x731 : loses 6 s6x731 :=
  leaf 6 s6x731 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x732 : loses 6 s6x732 :=
  leaf 6 s6x732 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x733 : loses 6 s6x733 :=
  leaf 6 s6x733 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5, s6x6, s6x7, s6x8]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (moreKids b6x8 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x1 : loses 7 s7x1 :=
  certify 6 s7x1 [s6x9, s6x10, s6x11, s6x12, s6x13, s6x14, s6x15, s6x16, s6x17]
    (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x2 : loses 7 s7x2 :=
  certify 6 s7x2 [s6x18, s6x19, s6x20, s6x21, s6x22, s6x23, s6x24, s6x25, s6x26, s6x27, s6x28, s6x29, s6x30, s6x31, s6x32, s6x33, s6x34, s6x35, s6x36]
    (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (moreKids b6x25 (moreKids b6x26 (moreKids b6x27 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (moreKids b6x34 (moreKids b6x35 (moreKids b6x36 (noKids 6))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x3 : loses 7 s7x3 :=
  certify 6 s7x3 [s6x37, s6x38, s6x39, s6x40, s6x41]
    (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (moreKids b6x40 (moreKids b6x41 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x4 : loses 7 s7x4 :=
  certify 6 s7x4 [s6x29, s6x42, s6x43, s6x44, s6x45, s6x46, s6x47, s6x48, s6x49]
    (moreKids b6x29 (moreKids b6x42 (moreKids b6x43 (moreKids b6x44 (moreKids b6x45 (moreKids b6x46 (moreKids b6x47 (moreKids b6x48 (moreKids b6x49 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x5 : loses 7 s7x5 :=
  certify 6 s7x5 [s6x15, s6x48, s6x50, s6x51, s6x52, s6x53, s6x54, s6x55, s6x56, s6x57, s6x58, s6x59, s6x60, s6x61, s6x62, s6x63]
    (moreKids b6x15 (moreKids b6x48 (moreKids b6x50 (moreKids b6x51 (moreKids b6x52 (moreKids b6x53 (moreKids b6x54 (moreKids b6x55 (moreKids b6x56 (moreKids b6x57 (moreKids b6x58 (moreKids b6x59 (moreKids b6x60 (moreKids b6x61 (moreKids b6x62 (moreKids b6x63 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x6 : loses 7 s7x6 :=
  certify 6 s7x6 [s6x37, s6x64, s6x65, s6x66, s6x67]
    (moreKids b6x37 (moreKids b6x64 (moreKids b6x65 (moreKids b6x66 (moreKids b6x67 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x7 : loses 7 s7x7 :=
  certify 6 s7x7 [s6x68, s6x69, s6x70, s6x71, s6x72]
    (moreKids b6x68 (moreKids b6x69 (moreKids b6x70 (moreKids b6x71 (moreKids b6x72 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x8 : loses 7 s7x8 :=
  certify 6 s7x8 [s6x3, s6x10, s6x18, s6x38, s6x42, s6x64, s6x73, s6x74, s6x75, s6x76, s6x77, s6x78, s6x79]
    (moreKids b6x3 (moreKids b6x10 (moreKids b6x18 (moreKids b6x38 (moreKids b6x42 (moreKids b6x64 (moreKids b6x73 (moreKids b6x74 (moreKids b6x75 (moreKids b6x76 (moreKids b6x77 (moreKids b6x78 (moreKids b6x79 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x9 : loses 7 s7x9 :=
  certify 6 s7x9 [s6x3, s6x19, s6x50, s6x80, s6x81, s6x82, s6x83]
    (moreKids b6x3 (moreKids b6x19 (moreKids b6x50 (moreKids b6x80 (moreKids b6x81 (moreKids b6x82 (moreKids b6x83 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x10 : loses 7 s7x10 :=
  certify 6 s7x10 [s6x20, s6x84, s6x85]
    (moreKids b6x20 (moreKids b6x84 (moreKids b6x85 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x11 : loses 7 s7x11 :=
  certify 6 s7x11 [s6x4, s6x11, s6x21, s6x39, s6x43, s6x51, s6x65, s6x68, s6x86, s6x87, s6x88, s6x89, s6x90, s6x91, s6x92, s6x93, s6x94, s6x95, s6x96, s6x97]
    (moreKids b6x4 (moreKids b6x11 (moreKids b6x21 (moreKids b6x39 (moreKids b6x43 (moreKids b6x51 (moreKids b6x65 (moreKids b6x68 (moreKids b6x86 (moreKids b6x87 (moreKids b6x88 (moreKids b6x89 (moreKids b6x90 (moreKids b6x91 (moreKids b6x92 (moreKids b6x93 (moreKids b6x94 (moreKids b6x95 (moreKids b6x96 (moreKids b6x97 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x12 : loses 7 s7x12 :=
  certify 6 s7x12 [s6x4, s6x22, s6x52, s6x80, s6x98, s6x99, s6x100]
    (moreKids b6x4 (moreKids b6x22 (moreKids b6x52 (moreKids b6x80 (moreKids b6x98 (moreKids b6x99 (moreKids b6x100 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x13 : loses 7 s7x13 :=
  certify 6 s7x13 [s6x23, s6x53, s6x74, s6x101, s6x102, s6x103, s6x104, s6x105]
    (moreKids b6x23 (moreKids b6x53 (moreKids b6x74 (moreKids b6x101 (moreKids b6x102 (moreKids b6x103 (moreKids b6x104 (moreKids b6x105 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x14 : loses 7 s7x14 :=
  certify 6 s7x14 [s6x5, s6x12, s6x24, s6x40, s6x44, s6x54, s6x66, s6x69, s6x95, s6x105, s6x106, s6x107, s6x108, s6x109, s6x110, s6x111, s6x112, s6x113, s6x114, s6x115]
    (moreKids b6x5 (moreKids b6x12 (moreKids b6x24 (moreKids b6x40 (moreKids b6x44 (moreKids b6x54 (moreKids b6x66 (moreKids b6x69 (moreKids b6x95 (moreKids b6x105 (moreKids b6x106 (moreKids b6x107 (moreKids b6x108 (moreKids b6x109 (moreKids b6x110 (moreKids b6x111 (moreKids b6x112 (moreKids b6x113 (moreKids b6x114 (moreKids b6x115 (noKids 6)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x15 : loses 7 s7x15 :=
  certify 6 s7x15 [s6x5, s6x25, s6x55, s6x81, s6x98, s6x100, s6x116]
    (moreKids b6x5 (moreKids b6x25 (moreKids b6x55 (moreKids b6x81 (moreKids b6x98 (moreKids b6x100 (moreKids b6x116 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x16 : loses 7 s7x16 :=
  certify 6 s7x16 [s6x26, s6x56, s6x75, s6x97, s6x117, s6x118, s6x119, s6x120]
    (moreKids b6x26 (moreKids b6x56 (moreKids b6x75 (moreKids b6x97 (moreKids b6x117 (moreKids b6x118 (moreKids b6x119 (moreKids b6x120 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x17 : loses 7 s7x17 :=
  certify 6 s7x17 [s6x13, s6x27, s6x57, s6x86, s6x106, s6x121, s6x122, s6x123]
    (moreKids b6x13 (moreKids b6x27 (moreKids b6x57 (moreKids b6x86 (moreKids b6x106 (moreKids b6x121 (moreKids b6x122 (moreKids b6x123 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x18 : loses 7 s7x18 :=
  certify 6 s7x18 [s6x6, s6x45, s6x82, s6x87, s6x99, s6x101, s6x107, s6x116, s6x117, s6x124, s6x125, s6x126, s6x127, s6x128, s6x129, s6x130, s6x131]
    (moreKids b6x6 (moreKids b6x45 (moreKids b6x82 (moreKids b6x87 (moreKids b6x99 (moreKids b6x101 (moreKids b6x107 (moreKids b6x116 (moreKids b6x117 (moreKids b6x124 (moreKids b6x125 (moreKids b6x126 (moreKids b6x127 (moreKids b6x128 (moreKids b6x129 (moreKids b6x130 (moreKids b6x131 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x19 : loses 7 s7x19 :=
  certify 6 s7x19 [s6x14, s6x15, s6x28, s6x73, s6x88, s6x108, s6x121, s6x122, s6x132]
    (moreKids b6x14 (moreKids b6x15 (moreKids b6x28 (moreKids b6x73 (moreKids b6x88 (moreKids b6x108 (moreKids b6x121 (moreKids b6x122 (moreKids b6x132 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x20 : loses 7 s7x20 :=
  certify 6 s7x20 [s6x70, s6x89, s6x109, s6x133, s6x134]
    (moreKids b6x70 (moreKids b6x89 (moreKids b6x109 (moreKids b6x133 (moreKids b6x134 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x21 : loses 7 s7x21 :=
  certify 6 s7x21 [s6x29, s6x58, s6x90, s6x110, s6x125, s6x135, s6x136, s6x137, s6x138, s6x139, s6x140]
    (moreKids b6x29 (moreKids b6x58 (moreKids b6x90 (moreKids b6x110 (moreKids b6x125 (moreKids b6x135 (moreKids b6x136 (moreKids b6x137 (moreKids b6x138 (moreKids b6x139 (moreKids b6x140 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x22 : loses 7 s7x22 :=
  certify 6 s7x22 [s6x30, s6x59, s6x74, s6x102, s6x111, s6x126, s6x141]
    (moreKids b6x30 (moreKids b6x59 (moreKids b6x74 (moreKids b6x102 (moreKids b6x111 (moreKids b6x126 (moreKids b6x141 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x23 : loses 7 s7x23 :=
  certify 6 s7x23 [s6x31, s6x60, s6x75, s6x92, s6x118, s6x127, s6x142]
    (moreKids b6x31 (moreKids b6x60 (moreKids b6x75 (moreKids b6x92 (moreKids b6x118 (moreKids b6x127 (moreKids b6x142 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x24 : loses 7 s7x24 :=
  certify 6 s7x24 [s6x7, s6x16, s6x46, s6x103, s6x119, s6x122, s6x143, s6x144, s6x145]
    (moreKids b6x7 (moreKids b6x16 (moreKids b6x46 (moreKids b6x103 (moreKids b6x119 (moreKids b6x122 (moreKids b6x143 (moreKids b6x144 (moreKids b6x145 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x25 : loses 7 s7x25 :=
  certify 6 s7x25 [s6x32, s6x84, s6x146]
    (moreKids b6x32 (moreKids b6x84 (moreKids b6x146 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x26 : loses 7 s7x26 :=
  certify 6 s7x26 [s6x71, s6x93, s6x113, s6x133, s6x147]
    (moreKids b6x71 (moreKids b6x93 (moreKids b6x113 (moreKids b6x133 (moreKids b6x147 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x27 : loses 7 s7x27 :=
  certify 6 s7x27 [s6x47, s6x48, s6x76, s6x94, s6x114, s6x148]
    (moreKids b6x47 (moreKids b6x48 (moreKids b6x76 (moreKids b6x94 (moreKids b6x114 (moreKids b6x148 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x28 : loses 7 s7x28 :=
  certify 6 s7x28 [s6x8, s6x17, s6x34, s6x41, s6x49, s6x61, s6x67, s6x72, s6x77, s6x83, s6x85, s6x95, s6x100, s6x123, s6x129, s6x132, s6x134, s6x140, s6x143, s6x146, s6x147, s6x148, s6x149, s6x150, s6x151]
    (moreKids b6x8 (moreKids b6x17 (moreKids b6x34 (moreKids b6x41 (moreKids b6x49 (moreKids b6x61 (moreKids b6x67 (moreKids b6x72 (moreKids b6x77 (moreKids b6x83 (moreKids b6x85 (moreKids b6x95 (moreKids b6x100 (moreKids b6x123 (moreKids b6x129 (moreKids b6x132 (moreKids b6x134 (moreKids b6x140 (moreKids b6x143 (moreKids b6x146 (moreKids b6x147 (moreKids b6x148 (moreKids b6x149 (moreKids b6x150 (moreKids b6x151 (noKids 6))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x29 : loses 7 s7x29 :=
  certify 6 s7x29 [s6x35, s6x62, s6x78, s6x104, s6x105, s6x130, s6x141, s6x144]
    (moreKids b6x35 (moreKids b6x62 (moreKids b6x78 (moreKids b6x104 (moreKids b6x105 (moreKids b6x130 (moreKids b6x141 (moreKids b6x144 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x30 : loses 7 s7x30 :=
  certify 6 s7x30 [s6x36, s6x63, s6x79, s6x97, s6x120, s6x131, s6x142, s6x145]
    (moreKids b6x36 (moreKids b6x63 (moreKids b6x79 (moreKids b6x97 (moreKids b6x120 (moreKids b6x131 (moreKids b6x142 (moreKids b6x145 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x31 : loses 7 s7x31 :=
  certify 6 s7x31 [s6x152, s6x153, s6x154, s6x155, s6x156, s6x157]
    (moreKids b6x152 (moreKids b6x153 (moreKids b6x154 (moreKids b6x155 (moreKids b6x156 (moreKids b6x157 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x32 : loses 7 s7x32 :=
  certify 6 s7x32 [s6x158, s6x159, s6x160, s6x161, s6x162, s6x163]
    (moreKids b6x158 (moreKids b6x159 (moreKids b6x160 (moreKids b6x161 (moreKids b6x162 (moreKids b6x163 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x33 : loses 7 s7x33 :=
  certify 6 s7x33 [s6x158, s6x164, s6x165, s6x166, s6x167]
    (moreKids b6x158 (moreKids b6x164 (moreKids b6x165 (moreKids b6x166 (moreKids b6x167 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x34 : loses 7 s7x34 :=
  certify 6 s7x34 [s6x153, s6x168, s6x169, s6x170]
    (moreKids b6x153 (moreKids b6x168 (moreKids b6x169 (moreKids b6x170 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x35 : loses 7 s7x35 :=
  certify 6 s7x35 [s6x154, s6x160, s6x164, s6x171]
    (moreKids b6x154 (moreKids b6x160 (moreKids b6x164 (moreKids b6x171 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x36 : loses 7 s7x36 :=
  certify 6 s7x36 [s6x155, s6x161, s6x165, s6x168, s6x172, s6x173]
    (moreKids b6x155 (moreKids b6x161 (moreKids b6x165 (moreKids b6x168 (moreKids b6x172 (moreKids b6x173 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x37 : loses 7 s7x37 :=
  certify 6 s7x37 [s6x156, s6x162, s6x166, s6x169, s6x173, s6x174]
    (moreKids b6x156 (moreKids b6x162 (moreKids b6x166 (moreKids b6x169 (moreKids b6x173 (moreKids b6x174 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x38 : loses 7 s7x38 :=
  certify 6 s7x38 [s6x172, s6x174, s6x175]
    (moreKids b6x172 (moreKids b6x174 (moreKids b6x175 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x39 : loses 7 s7x39 :=
  certify 6 s7x39 [s6x176]
    (moreKids b6x176 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x40 : loses 7 s7x40 :=
  certify 6 s7x40 [s6x157, s6x163, s6x167, s6x170, s6x171, s6x173, s6x175, s6x176]
    (moreKids b6x157 (moreKids b6x163 (moreKids b6x167 (moreKids b6x170 (moreKids b6x171 (moreKids b6x173 (moreKids b6x175 (moreKids b6x176 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x41 : loses 7 s7x41 :=
  certify 6 s7x41 [s6x152, s6x177, s6x178, s6x179, s6x180, s6x181]
    (moreKids b6x152 (moreKids b6x177 (moreKids b6x178 (moreKids b6x179 (moreKids b6x180 (moreKids b6x181 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x42 : loses 7 s7x42 :=
  certify 6 s7x42 [s6x159, s6x182, s6x183, s6x184, s6x185, s6x186]
    (moreKids b6x159 (moreKids b6x182 (moreKids b6x183 (moreKids b6x184 (moreKids b6x185 (moreKids b6x186 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x43 : loses 7 s7x43 :=
  certify 6 s7x43 [s6x182, s6x187, s6x188, s6x189, s6x190]
    (moreKids b6x182 (moreKids b6x187 (moreKids b6x188 (moreKids b6x189 (moreKids b6x190 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x44 : loses 7 s7x44 :=
  certify 6 s7x44 [s6x177, s6x191, s6x192, s6x193]
    (moreKids b6x177 (moreKids b6x191 (moreKids b6x192 (moreKids b6x193 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x45 : loses 7 s7x45 :=
  certify 6 s7x45 [s6x178, s6x183, s6x187, s6x194]
    (moreKids b6x178 (moreKids b6x183 (moreKids b6x187 (moreKids b6x194 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x46 : loses 7 s7x46 :=
  certify 6 s7x46 [s6x179, s6x184, s6x188, s6x191, s6x195, s6x196]
    (moreKids b6x179 (moreKids b6x184 (moreKids b6x188 (moreKids b6x191 (moreKids b6x195 (moreKids b6x196 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x47 : loses 7 s7x47 :=
  certify 6 s7x47 [s6x180, s6x185, s6x189, s6x192, s6x196, s6x197]
    (moreKids b6x180 (moreKids b6x185 (moreKids b6x189 (moreKids b6x192 (moreKids b6x196 (moreKids b6x197 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x48 : loses 7 s7x48 :=
  certify 6 s7x48 [s6x195, s6x197, s6x198]
    (moreKids b6x195 (moreKids b6x197 (moreKids b6x198 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x49 : loses 7 s7x49 :=
  certify 6 s7x49 [s6x199]
    (moreKids b6x199 (noKids 6))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x50 : loses 7 s7x50 :=
  certify 6 s7x50 [s6x181, s6x186, s6x190, s6x193, s6x194, s6x196, s6x198, s6x199]
    (moreKids b6x181 (moreKids b6x186 (moreKids b6x190 (moreKids b6x193 (moreKids b6x194 (moreKids b6x196 (moreKids b6x198 (moreKids b6x199 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x51 : loses 7 s7x51 :=
  certify 6 s7x51 [s6x200, s6x201, s6x202, s6x203, s6x204, s6x205, s6x206, s6x207]
    (moreKids b6x200 (moreKids b6x201 (moreKids b6x202 (moreKids b6x203 (moreKids b6x204 (moreKids b6x205 (moreKids b6x206 (moreKids b6x207 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x52 : loses 7 s7x52 :=
  certify 6 s7x52 [s6x208, s6x209, s6x210, s6x211, s6x212, s6x213, s6x214, s6x215]
    (moreKids b6x208 (moreKids b6x209 (moreKids b6x210 (moreKids b6x211 (moreKids b6x212 (moreKids b6x213 (moreKids b6x214 (moreKids b6x215 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x53 : loses 7 s7x53 :=
  certify 6 s7x53 [s6x200, s6x216, s6x217, s6x218, s6x219, s6x220, s6x221, s6x222]
    (moreKids b6x200 (moreKids b6x216 (moreKids b6x217 (moreKids b6x218 (moreKids b6x219 (moreKids b6x220 (moreKids b6x221 (moreKids b6x222 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x54 : loses 7 s7x54 :=
  certify 6 s7x54 [s6x201, s6x213, s6x223, s6x224, s6x225, s6x226]
    (moreKids b6x201 (moreKids b6x213 (moreKids b6x223 (moreKids b6x224 (moreKids b6x225 (moreKids b6x226 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x55 : loses 7 s7x55 :=
  certify 6 s7x55 [s6x200, s6x208, s6x223, s6x227, s6x228, s6x229, s6x230]
    (moreKids b6x200 (moreKids b6x208 (moreKids b6x223 (moreKids b6x227 (moreKids b6x228 (moreKids b6x229 (moreKids b6x230 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x56 : loses 7 s7x56 :=
  certify 6 s7x56 [s6x201, s6x209, s6x216, s6x231, s6x232, s6x233]
    (moreKids b6x201 (moreKids b6x209 (moreKids b6x216 (moreKids b6x231 (moreKids b6x232 (moreKids b6x233 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x57 : loses 7 s7x57 :=
  certify 6 s7x57 [s6x202, s6x210, s6x217, s6x227, s6x234]
    (moreKids b6x202 (moreKids b6x210 (moreKids b6x217 (moreKids b6x227 (moreKids b6x234 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x58 : loses 7 s7x58 :=
  certify 6 s7x58 [s6x203, s6x211, s6x218, s6x224, s6x228, s6x231, s6x235, s6x236]
    (moreKids b6x203 (moreKids b6x211 (moreKids b6x218 (moreKids b6x224 (moreKids b6x228 (moreKids b6x231 (moreKids b6x235 (moreKids b6x236 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x59 : loses 7 s7x59 :=
  certify 6 s7x59 [s6x204, s6x212, s6x219, s6x225, s6x229, s6x232, s6x236, s6x237]
    (moreKids b6x204 (moreKids b6x212 (moreKids b6x219 (moreKids b6x225 (moreKids b6x229 (moreKids b6x232 (moreKids b6x236 (moreKids b6x237 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x60 : loses 7 s7x60 :=
  certify 6 s7x60 [s6x205, s6x213, s6x220, s6x235, s6x237, s6x238]
    (moreKids b6x205 (moreKids b6x213 (moreKids b6x220 (moreKids b6x235 (moreKids b6x237 (moreKids b6x238 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x61 : loses 7 s7x61 :=
  certify 6 s7x61 [s6x206, s6x214, s6x221, s6x239]
    (moreKids b6x206 (moreKids b6x214 (moreKids b6x221 (moreKids b6x239 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x62 : loses 7 s7x62 :=
  certify 6 s7x62 [s6x207, s6x215, s6x222, s6x226, s6x230, s6x233, s6x234, s6x236, s6x238, s6x239]
    (moreKids b6x207 (moreKids b6x215 (moreKids b6x222 (moreKids b6x226 (moreKids b6x230 (moreKids b6x233 (moreKids b6x234 (moreKids b6x236 (moreKids b6x238 (moreKids b6x239 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x63 : loses 7 s7x63 :=
  certify 6 s7x63 [s6x240, s6x241, s6x242, s6x243, s6x244, s6x245, s6x246]
    (moreKids b6x240 (moreKids b6x241 (moreKids b6x242 (moreKids b6x243 (moreKids b6x244 (moreKids b6x245 (moreKids b6x246 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x64 : loses 7 s7x64 :=
  certify 6 s7x64 [s6x247, s6x248, s6x249, s6x250, s6x251, s6x252, s6x253]
    (moreKids b6x247 (moreKids b6x248 (moreKids b6x249 (moreKids b6x250 (moreKids b6x251 (moreKids b6x252 (moreKids b6x253 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x65 : loses 7 s7x65 :=
  certify 6 s7x65 [s6x15, s6x244, s6x254, s6x255, s6x256, s6x257]
    (moreKids b6x15 (moreKids b6x244 (moreKids b6x254 (moreKids b6x255 (moreKids b6x256 (moreKids b6x257 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x66 : loses 7 s7x66 :=
  certify 6 s7x66 [s6x10, s6x240, s6x247, s6x258, s6x259]
    (moreKids b6x10 (moreKids b6x240 (moreKids b6x247 (moreKids b6x258 (moreKids b6x259 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x67 : loses 7 s7x67 :=
  certify 6 s7x67 [s6x11, s6x241, s6x248, s6x254, s6x260, s6x261, s6x262, s6x263]
    (moreKids b6x11 (moreKids b6x241 (moreKids b6x248 (moreKids b6x254 (moreKids b6x260 (moreKids b6x261 (moreKids b6x262 (moreKids b6x263 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x68 : loses 7 s7x68 :=
  certify 6 s7x68 [s6x12, s6x242, s6x249, s6x255, s6x263, s6x264, s6x265, s6x266]
    (moreKids b6x12 (moreKids b6x242 (moreKids b6x249 (moreKids b6x255 (moreKids b6x263 (moreKids b6x264 (moreKids b6x265 (moreKids b6x266 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x69 : loses 7 s7x69 :=
  certify 6 s7x69 [s6x13, s6x250, s6x256, s6x260, s6x264, s6x267, s6x268, s6x269]
    (moreKids b6x13 (moreKids b6x250 (moreKids b6x256 (moreKids b6x260 (moreKids b6x264 (moreKids b6x267 (moreKids b6x268 (moreKids b6x269 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x70 : loses 7 s7x70 :=
  certify 6 s7x70 [s6x14, s6x244, s6x251, s6x258, s6x261, s6x265, s6x268, s6x270]
    (moreKids b6x14 (moreKids b6x244 (moreKids b6x251 (moreKids b6x258 (moreKids b6x261 (moreKids b6x265 (moreKids b6x268 (moreKids b6x270 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x71 : loses 7 s7x71 :=
  certify 6 s7x71 [s6x15, s6x243, s6x252, s6x262, s6x266, s6x267, s6x271]
    (moreKids b6x15 (moreKids b6x243 (moreKids b6x252 (moreKids b6x262 (moreKids b6x266 (moreKids b6x267 (moreKids b6x271 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x72 : loses 7 s7x72 :=
  certify 6 s7x72 [s6x16, s6x245, s6x268, s6x272]
    (moreKids b6x16 (moreKids b6x245 (moreKids b6x268 (moreKids b6x272 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x73 : loses 7 s7x73 :=
  certify 6 s7x73 [s6x17, s6x246, s6x253, s6x257, s6x259, s6x263, s6x269, s6x270, s6x271, s6x272]
    (moreKids b6x17 (moreKids b6x246 (moreKids b6x253 (moreKids b6x257 (moreKids b6x259 (moreKids b6x263 (moreKids b6x269 (moreKids b6x270 (moreKids b6x271 (moreKids b6x272 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x74 : loses 7 s7x74 :=
  certify 6 s7x74 [s6x273, s6x274, s6x275, s6x276, s6x277, s6x278, s6x279]
    (moreKids b6x273 (moreKids b6x274 (moreKids b6x275 (moreKids b6x276 (moreKids b6x277 (moreKids b6x278 (moreKids b6x279 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x75 : loses 7 s7x75 :=
  certify 6 s7x75 [s6x280, s6x281, s6x282, s6x283, s6x284, s6x285, s6x286]
    (moreKids b6x280 (moreKids b6x281 (moreKids b6x282 (moreKids b6x283 (moreKids b6x284 (moreKids b6x285 (moreKids b6x286 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x76 : loses 7 s7x76 :=
  certify 6 s7x76 [s6x29, s6x287, s6x288, s6x289, s6x290, s6x291, s6x292]
    (moreKids b6x29 (moreKids b6x287 (moreKids b6x288 (moreKids b6x289 (moreKids b6x290 (moreKids b6x291 (moreKids b6x292 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x77 : loses 7 s7x77 :=
  certify 6 s7x77 [s6x285, s6x291, s6x293, s6x294, s6x295, s6x296, s6x297, s6x298, s6x299, s6x300, s6x301, s6x302, s6x303, s6x304, s6x305, s6x306]
    (moreKids b6x285 (moreKids b6x291 (moreKids b6x293 (moreKids b6x294 (moreKids b6x295 (moreKids b6x296 (moreKids b6x297 (moreKids b6x298 (moreKids b6x299 (moreKids b6x300 (moreKids b6x301 (moreKids b6x302 (moreKids b6x303 (moreKids b6x304 (moreKids b6x305 (moreKids b6x306 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x78 : loses 7 s7x78 :=
  certify 6 s7x78 [s6x182, s6x307, s6x308, s6x309, s6x310]
    (moreKids b6x182 (moreKids b6x307 (moreKids b6x308 (moreKids b6x309 (moreKids b6x310 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x79 : loses 7 s7x79 :=
  certify 6 s7x79 [s6x311, s6x312, s6x313]
    (moreKids b6x311 (moreKids b6x312 (moreKids b6x313 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x80 : loses 7 s7x80 :=
  certify 6 s7x80 [s6x18, s6x187, s6x276, s6x280, s6x287, s6x307, s6x314, s6x315, s6x316, s6x317, s6x318, s6x319, s6x320]
    (moreKids b6x18 (moreKids b6x187 (moreKids b6x276 (moreKids b6x280 (moreKids b6x287 (moreKids b6x307 (moreKids b6x314 (moreKids b6x315 (moreKids b6x316 (moreKids b6x317 (moreKids b6x318 (moreKids b6x319 (moreKids b6x320 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x81 : loses 7 s7x81 :=
  certify 6 s7x81 [s6x19, s6x276, s6x293, s6x321, s6x322, s6x323]
    (moreKids b6x19 (moreKids b6x276 (moreKids b6x293 (moreKids b6x321 (moreKids b6x322 (moreKids b6x323 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x82 : loses 7 s7x82 :=
  certify 6 s7x82 [s6x20, s6x324, s6x325]
    (moreKids b6x20 (moreKids b6x324 (moreKids b6x325 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x83 : loses 7 s7x83 :=
  certify 6 s7x83 [s6x21, s6x188, s6x277, s6x281, s6x288, s6x294, s6x308, s6x311, s6x326, s6x327, s6x328, s6x329, s6x330, s6x331, s6x332, s6x333, s6x334]
    (moreKids b6x21 (moreKids b6x188 (moreKids b6x277 (moreKids b6x281 (moreKids b6x288 (moreKids b6x294 (moreKids b6x308 (moreKids b6x311 (moreKids b6x326 (moreKids b6x327 (moreKids b6x328 (moreKids b6x329 (moreKids b6x330 (moreKids b6x331 (moreKids b6x332 (moreKids b6x333 (moreKids b6x334 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x84 : loses 7 s7x84 :=
  certify 6 s7x84 [s6x22, s6x277, s6x295, s6x321, s6x335, s6x336]
    (moreKids b6x22 (moreKids b6x277 (moreKids b6x295 (moreKids b6x321 (moreKids b6x335 (moreKids b6x336 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x85 : loses 7 s7x85 :=
  certify 6 s7x85 [s6x23, s6x296, s6x315, s6x337, s6x338, s6x339]
    (moreKids b6x23 (moreKids b6x296 (moreKids b6x315 (moreKids b6x337 (moreKids b6x338 (moreKids b6x339 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x86 : loses 7 s7x86 :=
  certify 6 s7x86 [s6x24, s6x189, s6x278, s6x282, s6x289, s6x297, s6x309, s6x312, s6x332, s6x339, s6x340, s6x341, s6x342, s6x343, s6x344, s6x345, s6x346]
    (moreKids b6x24 (moreKids b6x189 (moreKids b6x278 (moreKids b6x282 (moreKids b6x289 (moreKids b6x297 (moreKids b6x309 (moreKids b6x312 (moreKids b6x332 (moreKids b6x339 (moreKids b6x340 (moreKids b6x341 (moreKids b6x342 (moreKids b6x343 (moreKids b6x344 (moreKids b6x345 (moreKids b6x346 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x87 : loses 7 s7x87 :=
  certify 6 s7x87 [s6x25, s6x278, s6x298, s6x322, s6x335, s6x336]
    (moreKids b6x25 (moreKids b6x278 (moreKids b6x298 (moreKids b6x322 (moreKids b6x335 (moreKids b6x336 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x88 : loses 7 s7x88 :=
  certify 6 s7x88 [s6x26, s6x299, s6x316, s6x334, s6x347, s6x348]
    (moreKids b6x26 (moreKids b6x299 (moreKids b6x316 (moreKids b6x334 (moreKids b6x347 (moreKids b6x348 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x89 : loses 7 s7x89 :=
  certify 6 s7x89 [s6x27, s6x283, s6x300, s6x326, s6x340, s6x349, s6x350]
    (moreKids b6x27 (moreKids b6x283 (moreKids b6x300 (moreKids b6x326 (moreKids b6x340 (moreKids b6x349 (moreKids b6x350 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x90 : loses 7 s7x90 :=
  certify 6 s7x90 [s6x28, s6x284, s6x285, s6x314, s6x327, s6x341, s6x349, s6x351]
    (moreKids b6x28 (moreKids b6x284 (moreKids b6x285 (moreKids b6x314 (moreKids b6x327 (moreKids b6x341 (moreKids b6x349 (moreKids b6x351 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x91 : loses 7 s7x91 :=
  certify 6 s7x91 [s6x29, s6x301, s6x328, s6x342, s6x352, s6x353, s6x354, s6x355, s6x356]
    (moreKids b6x29 (moreKids b6x301 (moreKids b6x328 (moreKids b6x342 (moreKids b6x352 (moreKids b6x353 (moreKids b6x354 (moreKids b6x355 (moreKids b6x356 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x92 : loses 7 s7x92 :=
  certify 6 s7x92 [s6x30, s6x302, s6x315, s6x337, s6x343, s6x357]
    (moreKids b6x30 (moreKids b6x302 (moreKids b6x315 (moreKids b6x337 (moreKids b6x343 (moreKids b6x357 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x93 : loses 7 s7x93 :=
  certify 6 s7x93 [s6x31, s6x303, s6x316, s6x330, s6x347, s6x358]
    (moreKids b6x31 (moreKids b6x303 (moreKids b6x316 (moreKids b6x330 (moreKids b6x347 (moreKids b6x358 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x94 : loses 7 s7x94 :=
  certify 6 s7x94 [s6x32, s6x324, s6x359]
    (moreKids b6x32 (moreKids b6x324 (moreKids b6x359 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x95 : loses 7 s7x95 :=
  certify 6 s7x95 [s6x290, s6x291, s6x317, s6x331, s6x345, s6x360]
    (moreKids b6x290 (moreKids b6x291 (moreKids b6x317 (moreKids b6x331 (moreKids b6x345 (moreKids b6x360 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x96 : loses 7 s7x96 :=
  certify 6 s7x96 [s6x34, s6x190, s6x279, s6x286, s6x292, s6x304, s6x310, s6x313, s6x318, s6x323, s6x325, s6x332, s6x336, s6x350, s6x351, s6x356, s6x359, s6x360, s6x361, s6x362, s6x363]
    (moreKids b6x34 (moreKids b6x190 (moreKids b6x279 (moreKids b6x286 (moreKids b6x292 (moreKids b6x304 (moreKids b6x310 (moreKids b6x313 (moreKids b6x318 (moreKids b6x323 (moreKids b6x325 (moreKids b6x332 (moreKids b6x336 (moreKids b6x350 (moreKids b6x351 (moreKids b6x356 (moreKids b6x359 (moreKids b6x360 (moreKids b6x361 (moreKids b6x362 (moreKids b6x363 (noKids 6))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x97 : loses 7 s7x97 :=
  certify 6 s7x97 [s6x35, s6x305, s6x319, s6x338, s6x339, s6x357]
    (moreKids b6x35 (moreKids b6x305 (moreKids b6x319 (moreKids b6x338 (moreKids b6x339 (moreKids b6x357 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x98 : loses 7 s7x98 :=
  certify 6 s7x98 [s6x36, s6x306, s6x320, s6x334, s6x348, s6x358]
    (moreKids b6x36 (moreKids b6x306 (moreKids b6x320 (moreKids b6x334 (moreKids b6x348 (moreKids b6x358 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x99 : loses 7 s7x99 :=
  certify 6 s7x99 [s6x153, s6x158, s6x364, s6x365, s6x366, s6x367]
    (moreKids b6x153 (moreKids b6x158 (moreKids b6x364 (moreKids b6x365 (moreKids b6x366 (moreKids b6x367 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x100 : loses 7 s7x100 :=
  certify 6 s7x100 [s6x153, s6x368, s6x369, s6x370]
    (moreKids b6x153 (moreKids b6x368 (moreKids b6x369 (moreKids b6x370 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x101 : loses 7 s7x101 :=
  certify 6 s7x101 [s6x154, s6x164, s6x364, s6x371]
    (moreKids b6x154 (moreKids b6x164 (moreKids b6x364 (moreKids b6x371 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x102 : loses 7 s7x102 :=
  certify 6 s7x102 [s6x155, s6x165, s6x365, s6x368, s6x372]
    (moreKids b6x155 (moreKids b6x165 (moreKids b6x365 (moreKids b6x368 (moreKids b6x372 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x103 : loses 7 s7x103 :=
  certify 6 s7x103 [s6x156, s6x166, s6x366, s6x369, s6x372]
    (moreKids b6x156 (moreKids b6x166 (moreKids b6x366 (moreKids b6x369 (moreKids b6x372 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x104 : loses 7 s7x104 :=
  certify 6 s7x104 [s6x157, s6x167, s6x367, s6x370, s6x371, s6x372]
    (moreKids b6x157 (moreKids b6x167 (moreKids b6x367 (moreKids b6x370 (moreKids b6x371 (moreKids b6x372 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x105 : loses 7 s7x105 :=
  certify 6 s7x105 [s6x152, s6x373, s6x374, s6x375, s6x376, s6x377, s6x378, s6x379, s6x380]
    (moreKids b6x152 (moreKids b6x373 (moreKids b6x374 (moreKids b6x375 (moreKids b6x376 (moreKids b6x377 (moreKids b6x378 (moreKids b6x379 (moreKids b6x380 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x106 : loses 7 s7x106 :=
  certify 6 s7x106 [s6x48, s6x301, s6x379, s6x381, s6x382, s6x383]
    (moreKids b6x48 (moreKids b6x301 (moreKids b6x379 (moreKids b6x381 (moreKids b6x382 (moreKids b6x383 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x107 : loses 7 s7x107 :=
  certify 6 s7x107 [s6x42, s6x373, s6x384, s6x385]
    (moreKids b6x42 (moreKids b6x373 (moreKids b6x384 (moreKids b6x385 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x108 : loses 7 s7x108 :=
  certify 6 s7x108 [s6x43, s6x328, s6x374, s6x381, s6x386, s6x387, s6x388, s6x389]
    (moreKids b6x43 (moreKids b6x328 (moreKids b6x374 (moreKids b6x381 (moreKids b6x386 (moreKids b6x387 (moreKids b6x388 (moreKids b6x389 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x109 : loses 7 s7x109 :=
  certify 6 s7x109 [s6x44, s6x342, s6x375, s6x382, s6x389, s6x390, s6x391, s6x392]
    (moreKids b6x44 (moreKids b6x342 (moreKids b6x375 (moreKids b6x382 (moreKids b6x389 (moreKids b6x390 (moreKids b6x391 (moreKids b6x392 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x110 : loses 7 s7x110 :=
  certify 6 s7x110 [s6x45, s6x376, s6x386, s6x390, s6x393]
    (moreKids b6x45 (moreKids b6x376 (moreKids b6x386 (moreKids b6x390 (moreKids b6x393 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x111 : loses 7 s7x111 :=
  certify 6 s7x111 [s6x46, s6x377, s6x394]
    (moreKids b6x46 (moreKids b6x377 (moreKids b6x394 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x112 : loses 7 s7x112 :=
  certify 6 s7x112 [s6x47, s6x379, s6x384, s6x387, s6x391, s6x395]
    (moreKids b6x47 (moreKids b6x379 (moreKids b6x384 (moreKids b6x387 (moreKids b6x391 (moreKids b6x395 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x113 : loses 7 s7x113 :=
  certify 6 s7x113 [s6x48, s6x378, s6x388, s6x392, s6x396]
    (moreKids b6x48 (moreKids b6x378 (moreKids b6x388 (moreKids b6x392 (moreKids b6x396 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x114 : loses 7 s7x114 :=
  certify 6 s7x114 [s6x49, s6x356, s6x380, s6x383, s6x385, s6x389, s6x393, s6x394, s6x395, s6x396]
    (moreKids b6x49 (moreKids b6x356 (moreKids b6x380 (moreKids b6x383 (moreKids b6x385 (moreKids b6x389 (moreKids b6x393 (moreKids b6x394 (moreKids b6x395 (moreKids b6x396 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x115 : loses 7 s7x115 :=
  certify 6 s7x115 [s6x397, s6x398, s6x399, s6x400, s6x401, s6x402]
    (moreKids b6x397 (moreKids b6x398 (moreKids b6x399 (moreKids b6x400 (moreKids b6x401 (moreKids b6x402 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x116 : loses 7 s7x116 :=
  certify 6 s7x116 [s6x15, s6x243, s6x403, s6x404, s6x405, s6x406]
    (moreKids b6x15 (moreKids b6x243 (moreKids b6x403 (moreKids b6x404 (moreKids b6x405 (moreKids b6x406 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x117 : loses 7 s7x117 :=
  certify 6 s7x117 [s6x252, s6x407, s6x408, s6x409, s6x410, s6x411, s6x412, s6x413, s6x414, s6x415, s6x416, s6x417, s6x418, s6x419, s6x420, s6x421]
    (moreKids b6x252 (moreKids b6x407 (moreKids b6x408 (moreKids b6x409 (moreKids b6x410 (moreKids b6x411 (moreKids b6x412 (moreKids b6x413 (moreKids b6x414 (moreKids b6x415 (moreKids b6x416 (moreKids b6x417 (moreKids b6x418 (moreKids b6x419 (moreKids b6x420 (moreKids b6x421 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x118 : loses 7 s7x118 :=
  certify 6 s7x118 [s6x177, s6x422, s6x423, s6x424]
    (moreKids b6x177 (moreKids b6x422 (moreKids b6x423 (moreKids b6x424 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x119 : loses 7 s7x119 :=
  certify 6 s7x119 [s6x48, s6x378, s6x415, s6x425, s6x426, s6x427]
    (moreKids b6x48 (moreKids b6x378 (moreKids b6x415 (moreKids b6x425 (moreKids b6x426 (moreKids b6x427 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x120 : loses 7 s7x120 :=
  certify 6 s7x120 [s6x428, s6x429, s6x430]
    (moreKids b6x428 (moreKids b6x429 (moreKids b6x430 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x121 : loses 7 s7x121 :=
  certify 6 s7x121 [s6x50, s6x407, s6x431, s6x432, s6x433]
    (moreKids b6x50 (moreKids b6x407 (moreKids b6x431 (moreKids b6x432 (moreKids b6x433 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x122 : loses 7 s7x122 :=
  certify 6 s7x122 [s6x51, s6x191, s6x262, s6x388, s6x400, s6x403, s6x408, s6x422, s6x425, s6x428, s6x434, s6x435, s6x436, s6x437, s6x438, s6x439, s6x440]
    (moreKids b6x51 (moreKids b6x191 (moreKids b6x262 (moreKids b6x388 (moreKids b6x400 (moreKids b6x403 (moreKids b6x408 (moreKids b6x422 (moreKids b6x425 (moreKids b6x428 (moreKids b6x434 (moreKids b6x435 (moreKids b6x436 (moreKids b6x437 (moreKids b6x438 (moreKids b6x439 (moreKids b6x440 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x123 : loses 7 s7x123 :=
  certify 6 s7x123 [s6x52, s6x400, s6x409, s6x431, s6x441, s6x442]
    (moreKids b6x52 (moreKids b6x400 (moreKids b6x409 (moreKids b6x431 (moreKids b6x441 (moreKids b6x442 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x124 : loses 7 s7x124 :=
  certify 6 s7x124 [s6x53, s6x410, s6x443, s6x444, s6x445]
    (moreKids b6x53 (moreKids b6x410 (moreKids b6x443 (moreKids b6x444 (moreKids b6x445 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x125 : loses 7 s7x125 :=
  certify 6 s7x125 [s6x54, s6x192, s6x266, s6x392, s6x401, s6x404, s6x411, s6x423, s6x426, s6x429, s6x438, s6x445, s6x446, s6x447, s6x448, s6x449, s6x450]
    (moreKids b6x54 (moreKids b6x192 (moreKids b6x266 (moreKids b6x392 (moreKids b6x401 (moreKids b6x404 (moreKids b6x411 (moreKids b6x423 (moreKids b6x426 (moreKids b6x429 (moreKids b6x438 (moreKids b6x445 (moreKids b6x446 (moreKids b6x447 (moreKids b6x448 (moreKids b6x449 (moreKids b6x450 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x126 : loses 7 s7x126 :=
  certify 6 s7x126 [s6x55, s6x401, s6x412, s6x432, s6x441, s6x442]
    (moreKids b6x55 (moreKids b6x401 (moreKids b6x412 (moreKids b6x432 (moreKids b6x441 (moreKids b6x442 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x127 : loses 7 s7x127 :=
  certify 6 s7x127 [s6x56, s6x413, s6x440, s6x451, s6x452]
    (moreKids b6x56 (moreKids b6x413 (moreKids b6x440 (moreKids b6x451 (moreKids b6x452 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x128 : loses 7 s7x128 :=
  certify 6 s7x128 [s6x57, s6x267, s6x405, s6x414, s6x434, s6x446, s6x453]
    (moreKids b6x57 (moreKids b6x267 (moreKids b6x405 (moreKids b6x414 (moreKids b6x434 (moreKids b6x446 (moreKids b6x453 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x129 : loses 7 s7x129 :=
  certify 6 s7x129 [s6x58, s6x415, s6x435, s6x447, s6x454, s6x455, s6x456, s6x457, s6x458]
    (moreKids b6x58 (moreKids b6x415 (moreKids b6x435 (moreKids b6x447 (moreKids b6x454 (moreKids b6x455 (moreKids b6x456 (moreKids b6x457 (moreKids b6x458 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x130 : loses 7 s7x130 :=
  certify 6 s7x130 [s6x59, s6x416, s6x443, s6x448, s6x459]
    (moreKids b6x59 (moreKids b6x416 (moreKids b6x443 (moreKids b6x448 (moreKids b6x459 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x131 : loses 7 s7x131 :=
  certify 6 s7x131 [s6x60, s6x417, s6x437, s6x451, s6x460]
    (moreKids b6x60 (moreKids b6x417 (moreKids b6x437 (moreKids b6x451 (moreKids b6x460 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x132 : loses 7 s7x132 :=
  certify 6 s7x132 [s6x61, s6x193, s6x271, s6x396, s6x402, s6x406, s6x419, s6x424, s6x427, s6x430, s6x433, s6x438, s6x442, s6x453, s6x458, s6x461, s6x462]
    (moreKids b6x61 (moreKids b6x193 (moreKids b6x271 (moreKids b6x396 (moreKids b6x402 (moreKids b6x406 (moreKids b6x419 (moreKids b6x424 (moreKids b6x427 (moreKids b6x430 (moreKids b6x433 (moreKids b6x438 (moreKids b6x442 (moreKids b6x453 (moreKids b6x458 (moreKids b6x461 (moreKids b6x462 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x133 : loses 7 s7x133 :=
  certify 6 s7x133 [s6x62, s6x420, s6x444, s6x445, s6x459]
    (moreKids b6x62 (moreKids b6x420 (moreKids b6x444 (moreKids b6x445 (moreKids b6x459 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x134 : loses 7 s7x134 :=
  certify 6 s7x134 [s6x63, s6x421, s6x440, s6x452, s6x460]
    (moreKids b6x63 (moreKids b6x421 (moreKids b6x440 (moreKids b6x452 (moreKids b6x460 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x135 : loses 7 s7x135 :=
  certify 6 s7x135 [s6x158, s6x463, s6x464, s6x465, s6x466]
    (moreKids b6x158 (moreKids b6x463 (moreKids b6x464 (moreKids b6x465 (moreKids b6x466 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x136 : loses 7 s7x136 :=
  certify 6 s7x136 [s6x160, s6x364, s6x463, s6x467]
    (moreKids b6x160 (moreKids b6x364 (moreKids b6x463 (moreKids b6x467 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x137 : loses 7 s7x137 :=
  certify 6 s7x137 [s6x161, s6x168, s6x365, s6x464, s6x468]
    (moreKids b6x161 (moreKids b6x168 (moreKids b6x365 (moreKids b6x464 (moreKids b6x468 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x138 : loses 7 s7x138 :=
  certify 6 s7x138 [s6x162, s6x169, s6x366, s6x465, s6x468]
    (moreKids b6x162 (moreKids b6x169 (moreKids b6x366 (moreKids b6x465 (moreKids b6x468 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x139 : loses 7 s7x139 :=
  certify 6 s7x139 [s6x163, s6x170, s6x367, s6x466, s6x467, s6x468]
    (moreKids b6x163 (moreKids b6x170 (moreKids b6x367 (moreKids b6x466 (moreKids b6x467 (moreKids b6x468 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x140 : loses 7 s7x140 :=
  certify 6 s7x140 [s6x469, s6x470, s6x471]
    (moreKids b6x469 (moreKids b6x470 (moreKids b6x471 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x141 : loses 7 s7x141 :=
  certify 6 s7x141 [s6x159, s6x472, s6x473, s6x474]
    (moreKids b6x159 (moreKids b6x472 (moreKids b6x473 (moreKids b6x474 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x142 : loses 7 s7x142 :=
  certify 6 s7x142 [s6x68, s6x469, s6x472, s6x475, s6x476, s6x477]
    (moreKids b6x68 (moreKids b6x469 (moreKids b6x472 (moreKids b6x475 (moreKids b6x476 (moreKids b6x477 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x143 : loses 7 s7x143 :=
  certify 6 s7x143 [s6x69, s6x470, s6x473, s6x477, s6x478, s6x479]
    (moreKids b6x69 (moreKids b6x470 (moreKids b6x473 (moreKids b6x477 (moreKids b6x478 (moreKids b6x479 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x144 : loses 7 s7x144 :=
  certify 6 s7x144 [s6x70, s6x475, s6x478, s6x480]
    (moreKids b6x70 (moreKids b6x475 (moreKids b6x478 (moreKids b6x480 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x145 : loses 7 s7x145 :=
  certify 6 s7x145 [s6x71, s6x476, s6x479, s6x481]
    (moreKids b6x71 (moreKids b6x476 (moreKids b6x479 (moreKids b6x481 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x146 : loses 7 s7x146 :=
  certify 6 s7x146 [s6x72, s6x471, s6x474, s6x477, s6x480, s6x481]
    (moreKids b6x72 (moreKids b6x471 (moreKids b6x474 (moreKids b6x477 (moreKids b6x480 (moreKids b6x481 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x147 : loses 7 s7x147 :=
  certify 6 s7x147 [s6x274, s6x399, s6x482, s6x483, s6x484, s6x485, s6x486, s6x487]
    (moreKids b6x274 (moreKids b6x399 (moreKids b6x482 (moreKids b6x483 (moreKids b6x484 (moreKids b6x485 (moreKids b6x486 (moreKids b6x487 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x148 : loses 7 s7x148 :=
  certify 6 s7x148 [s6x273, s6x397, s6x488, s6x489, s6x490, s6x491, s6x492, s6x493]
    (moreKids b6x273 (moreKids b6x397 (moreKids b6x488 (moreKids b6x489 (moreKids b6x490 (moreKids b6x491 (moreKids b6x492 (moreKids b6x493 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x149 : loses 7 s7x149 :=
  certify 6 s7x149 [s6x274, s6x398, s6x494, s6x495, s6x496, s6x497, s6x498, s6x499]
    (moreKids b6x274 (moreKids b6x398 (moreKids b6x494 (moreKids b6x495 (moreKids b6x496 (moreKids b6x497 (moreKids b6x498 (moreKids b6x499 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x150 : loses 7 s7x150 :=
  certify 6 s7x150 [s6x275, s6x399, s6x491, s6x500, s6x501, s6x502]
    (moreKids b6x275 (moreKids b6x399 (moreKids b6x491 (moreKids b6x500 (moreKids b6x501 (moreKids b6x502 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x151 : loses 7 s7x151 :=
  certify 6 s7x151 [s6x276, s6x482, s6x488, s6x494, s6x503]
    (moreKids b6x276 (moreKids b6x482 (moreKids b6x488 (moreKids b6x494 (moreKids b6x503 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x152 : loses 7 s7x152 :=
  certify 6 s7x152 [s6x277, s6x400, s6x483, s6x489, s6x495, s6x500, s6x504, s6x505]
    (moreKids b6x277 (moreKids b6x400 (moreKids b6x483 (moreKids b6x489 (moreKids b6x495 (moreKids b6x500 (moreKids b6x504 (moreKids b6x505 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x153 : loses 7 s7x153 :=
  certify 6 s7x153 [s6x278, s6x401, s6x484, s6x490, s6x496, s6x501, s6x505, s6x506]
    (moreKids b6x278 (moreKids b6x401 (moreKids b6x484 (moreKids b6x490 (moreKids b6x496 (moreKids b6x501 (moreKids b6x505 (moreKids b6x506 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x154 : loses 7 s7x154 :=
  certify 6 s7x154 [s6x485, s6x491, s6x497, s6x504, s6x506, s6x507]
    (moreKids b6x485 (moreKids b6x491 (moreKids b6x497 (moreKids b6x504 (moreKids b6x506 (moreKids b6x507 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x155 : loses 7 s7x155 :=
  certify 6 s7x155 [s6x486, s6x492, s6x498, s6x508]
    (moreKids b6x486 (moreKids b6x492 (moreKids b6x498 (moreKids b6x508 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x156 : loses 7 s7x156 :=
  certify 6 s7x156 [s6x279, s6x402, s6x487, s6x493, s6x499, s6x502, s6x503, s6x505, s6x507, s6x508]
    (moreKids b6x279 (moreKids b6x402 (moreKids b6x487 (moreKids b6x493 (moreKids b6x499 (moreKids b6x502 (moreKids b6x503 (moreKids b6x505 (moreKids b6x507 (moreKids b6x508 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x157 : loses 7 s7x157 :=
  certify 6 s7x157 [s6x10, s6x240, s6x280, s6x509, s6x510]
    (moreKids b6x10 (moreKids b6x240 (moreKids b6x280 (moreKids b6x509 (moreKids b6x510 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x158 : loses 7 s7x158 :=
  certify 6 s7x158 [s6x11, s6x241, s6x281, s6x403, s6x511, s6x512, s6x513, s6x514]
    (moreKids b6x11 (moreKids b6x241 (moreKids b6x281 (moreKids b6x403 (moreKids b6x511 (moreKids b6x512 (moreKids b6x513 (moreKids b6x514 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x159 : loses 7 s7x159 :=
  certify 6 s7x159 [s6x12, s6x242, s6x282, s6x404, s6x514, s6x515, s6x516, s6x517]
    (moreKids b6x12 (moreKids b6x242 (moreKids b6x282 (moreKids b6x404 (moreKids b6x514 (moreKids b6x515 (moreKids b6x516 (moreKids b6x517 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x160 : loses 7 s7x160 :=
  certify 6 s7x160 [s6x13, s6x283, s6x405, s6x511, s6x515, s6x518, s6x519, s6x520]
    (moreKids b6x13 (moreKids b6x283 (moreKids b6x405 (moreKids b6x511 (moreKids b6x515 (moreKids b6x518 (moreKids b6x519 (moreKids b6x520 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x161 : loses 7 s7x161 :=
  certify 6 s7x161 [s6x14, s6x243, s6x284, s6x509, s6x512, s6x516, s6x519, s6x521]
    (moreKids b6x14 (moreKids b6x243 (moreKids b6x284 (moreKids b6x509 (moreKids b6x512 (moreKids b6x516 (moreKids b6x519 (moreKids b6x521 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x162 : loses 7 s7x162 :=
  certify 6 s7x162 [s6x15, s6x244, s6x285, s6x513, s6x517, s6x518, s6x522]
    (moreKids b6x15 (moreKids b6x244 (moreKids b6x285 (moreKids b6x513 (moreKids b6x517 (moreKids b6x518 (moreKids b6x522 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x163 : loses 7 s7x163 :=
  certify 6 s7x163 [s6x16, s6x245, s6x519, s6x523]
    (moreKids b6x16 (moreKids b6x245 (moreKids b6x519 (moreKids b6x523 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x164 : loses 7 s7x164 :=
  certify 6 s7x164 [s6x17, s6x246, s6x286, s6x406, s6x510, s6x514, s6x520, s6x521, s6x522, s6x523]
    (moreKids b6x17 (moreKids b6x246 (moreKids b6x286 (moreKids b6x406 (moreKids b6x510 (moreKids b6x514 (moreKids b6x520 (moreKids b6x521 (moreKids b6x522 (moreKids b6x523 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x165 : loses 7 s7x165 :=
  certify 6 s7x165 [s6x29, s6x418, s6x524, s6x525, s6x526, s6x527, s6x528]
    (moreKids b6x29 (moreKids b6x418 (moreKids b6x524 (moreKids b6x525 (moreKids b6x526 (moreKids b6x527 (moreKids b6x528 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x166 : loses 7 s7x166 :=
  certify 6 s7x166 [s6x18, s6x164, s6x227, s6x247, s6x463, s6x524, s6x529, s6x530, s6x531, s6x532, s6x533, s6x534, s6x535]
    (moreKids b6x18 (moreKids b6x164 (moreKids b6x227 (moreKids b6x247 (moreKids b6x463 (moreKids b6x524 (moreKids b6x529 (moreKids b6x530 (moreKids b6x531 (moreKids b6x532 (moreKids b6x533 (moreKids b6x534 (moreKids b6x535 (noKids 6))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x167 : loses 7 s7x167 :=
  certify 6 s7x167 [s6x19, s6x227, s6x407, s6x536, s6x537, s6x538]
    (moreKids b6x19 (moreKids b6x227 (moreKids b6x407 (moreKids b6x536 (moreKids b6x537 (moreKids b6x538 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x168 : loses 7 s7x168 :=
  certify 6 s7x168 [s6x20, s6x539, s6x540]
    (moreKids b6x20 (moreKids b6x539 (moreKids b6x540 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x169 : loses 7 s7x169 :=
  certify 6 s7x169 [s6x21, s6x165, s6x228, s6x248, s6x408, s6x464, s6x469, s6x525, s6x541, s6x542, s6x543, s6x544, s6x545, s6x546, s6x547, s6x548, s6x549]
    (moreKids b6x21 (moreKids b6x165 (moreKids b6x228 (moreKids b6x248 (moreKids b6x408 (moreKids b6x464 (moreKids b6x469 (moreKids b6x525 (moreKids b6x541 (moreKids b6x542 (moreKids b6x543 (moreKids b6x544 (moreKids b6x545 (moreKids b6x546 (moreKids b6x547 (moreKids b6x548 (moreKids b6x549 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x170 : loses 7 s7x170 :=
  certify 6 s7x170 [s6x22, s6x228, s6x409, s6x536, s6x550, s6x551]
    (moreKids b6x22 (moreKids b6x228 (moreKids b6x409 (moreKids b6x536 (moreKids b6x550 (moreKids b6x551 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x171 : loses 7 s7x171 :=
  certify 6 s7x171 [s6x23, s6x410, s6x530, s6x552, s6x553, s6x554]
    (moreKids b6x23 (moreKids b6x410 (moreKids b6x530 (moreKids b6x552 (moreKids b6x553 (moreKids b6x554 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x172 : loses 7 s7x172 :=
  certify 6 s7x172 [s6x24, s6x166, s6x229, s6x249, s6x411, s6x465, s6x470, s6x526, s6x547, s6x554, s6x555, s6x556, s6x557, s6x558, s6x559, s6x560, s6x561]
    (moreKids b6x24 (moreKids b6x166 (moreKids b6x229 (moreKids b6x249 (moreKids b6x411 (moreKids b6x465 (moreKids b6x470 (moreKids b6x526 (moreKids b6x547 (moreKids b6x554 (moreKids b6x555 (moreKids b6x556 (moreKids b6x557 (moreKids b6x558 (moreKids b6x559 (moreKids b6x560 (moreKids b6x561 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x173 : loses 7 s7x173 :=
  certify 6 s7x173 [s6x25, s6x229, s6x412, s6x537, s6x550, s6x551]
    (moreKids b6x25 (moreKids b6x229 (moreKids b6x412 (moreKids b6x537 (moreKids b6x550 (moreKids b6x551 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x174 : loses 7 s7x174 :=
  certify 6 s7x174 [s6x26, s6x413, s6x531, s6x549, s6x562, s6x563]
    (moreKids b6x26 (moreKids b6x413 (moreKids b6x531 (moreKids b6x549 (moreKids b6x562 (moreKids b6x563 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x175 : loses 7 s7x175 :=
  certify 6 s7x175 [s6x27, s6x250, s6x414, s6x541, s6x555, s6x564, s6x565]
    (moreKids b6x27 (moreKids b6x250 (moreKids b6x414 (moreKids b6x541 (moreKids b6x555 (moreKids b6x564 (moreKids b6x565 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x176 : loses 7 s7x176 :=
  certify 6 s7x176 [s6x28, s6x251, s6x252, s6x529, s6x542, s6x556, s6x564, s6x566]
    (moreKids b6x28 (moreKids b6x251 (moreKids b6x252 (moreKids b6x529 (moreKids b6x542 (moreKids b6x556 (moreKids b6x564 (moreKids b6x566 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x177 : loses 7 s7x177 :=
  certify 6 s7x177 [s6x29, s6x415, s6x543, s6x557, s6x567, s6x568, s6x569, s6x570, s6x571]
    (moreKids b6x29 (moreKids b6x415 (moreKids b6x543 (moreKids b6x557 (moreKids b6x567 (moreKids b6x568 (moreKids b6x569 (moreKids b6x570 (moreKids b6x571 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x178 : loses 7 s7x178 :=
  certify 6 s7x178 [s6x30, s6x416, s6x530, s6x552, s6x558, s6x572]
    (moreKids b6x30 (moreKids b6x416 (moreKids b6x530 (moreKids b6x552 (moreKids b6x558 (moreKids b6x572 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x179 : loses 7 s7x179 :=
  certify 6 s7x179 [s6x31, s6x417, s6x531, s6x545, s6x562, s6x573]
    (moreKids b6x31 (moreKids b6x417 (moreKids b6x531 (moreKids b6x545 (moreKids b6x562 (moreKids b6x573 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x180 : loses 7 s7x180 :=
  certify 6 s7x180 [s6x32, s6x539, s6x574]
    (moreKids b6x32 (moreKids b6x539 (moreKids b6x574 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x181 : loses 7 s7x181 :=
  certify 6 s7x181 [s6x418, s6x527, s6x532, s6x546, s6x560, s6x575]
    (moreKids b6x418 (moreKids b6x527 (moreKids b6x532 (moreKids b6x546 (moreKids b6x560 (moreKids b6x575 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x182 : loses 7 s7x182 :=
  certify 6 s7x182 [s6x34, s6x167, s6x230, s6x253, s6x419, s6x466, s6x471, s6x528, s6x533, s6x538, s6x540, s6x547, s6x551, s6x565, s6x566, s6x571, s6x574, s6x575, s6x576, s6x577, s6x578]
    (moreKids b6x34 (moreKids b6x167 (moreKids b6x230 (moreKids b6x253 (moreKids b6x419 (moreKids b6x466 (moreKids b6x471 (moreKids b6x528 (moreKids b6x533 (moreKids b6x538 (moreKids b6x540 (moreKids b6x547 (moreKids b6x551 (moreKids b6x565 (moreKids b6x566 (moreKids b6x571 (moreKids b6x574 (moreKids b6x575 (moreKids b6x576 (moreKids b6x577 (moreKids b6x578 (noKids 6))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x183 : loses 7 s7x183 :=
  certify 6 s7x183 [s6x35, s6x420, s6x534, s6x553, s6x554, s6x572]
    (moreKids b6x35 (moreKids b6x420 (moreKids b6x534 (moreKids b6x553 (moreKids b6x554 (moreKids b6x572 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x184 : loses 7 s7x184 :=
  certify 6 s7x184 [s6x36, s6x421, s6x535, s6x549, s6x563, s6x573]
    (moreKids b6x36 (moreKids b6x421 (moreKids b6x535 (moreKids b6x549 (moreKids b6x563 (moreKids b6x573 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x185 : loses 7 s7x185 :=
  certify 6 s7x185 [s6x177, s6x182, s6x579, s6x580, s6x581, s6x582]
    (moreKids b6x177 (moreKids b6x182 (moreKids b6x579 (moreKids b6x580 (moreKids b6x581 (moreKids b6x582 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x186 : loses 7 s7x186 :=
  certify 6 s7x186 [s6x178, s6x187, s6x579, s6x583]
    (moreKids b6x178 (moreKids b6x187 (moreKids b6x579 (moreKids b6x583 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x187 : loses 7 s7x187 :=
  certify 6 s7x187 [s6x179, s6x188, s6x422, s6x580, s6x584]
    (moreKids b6x179 (moreKids b6x188 (moreKids b6x422 (moreKids b6x580 (moreKids b6x584 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x188 : loses 7 s7x188 :=
  certify 6 s7x188 [s6x180, s6x189, s6x423, s6x581, s6x584]
    (moreKids b6x180 (moreKids b6x189 (moreKids b6x423 (moreKids b6x581 (moreKids b6x584 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x189 : loses 7 s7x189 :=
  certify 6 s7x189 [s6x181, s6x190, s6x424, s6x582, s6x583, s6x584]
    (moreKids b6x181 (moreKids b6x190 (moreKids b6x424 (moreKids b6x582 (moreKids b6x583 (moreKids b6x584 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x190 : loses 7 s7x190 :=
  certify 6 s7x190 [s6x42, s6x373, s6x585, s6x586]
    (moreKids b6x42 (moreKids b6x373 (moreKids b6x585 (moreKids b6x586 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x191 : loses 7 s7x191 :=
  certify 6 s7x191 [s6x43, s6x374, s6x425, s6x543, s6x587, s6x588, s6x589, s6x590]
    (moreKids b6x43 (moreKids b6x374 (moreKids b6x425 (moreKids b6x543 (moreKids b6x587 (moreKids b6x588 (moreKids b6x589 (moreKids b6x590 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x192 : loses 7 s7x192 :=
  certify 6 s7x192 [s6x44, s6x375, s6x426, s6x557, s6x590, s6x591, s6x592, s6x593]
    (moreKids b6x44 (moreKids b6x375 (moreKids b6x426 (moreKids b6x557 (moreKids b6x590 (moreKids b6x591 (moreKids b6x592 (moreKids b6x593 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x193 : loses 7 s7x193 :=
  certify 6 s7x193 [s6x45, s6x376, s6x587, s6x591, s6x594]
    (moreKids b6x45 (moreKids b6x376 (moreKids b6x587 (moreKids b6x591 (moreKids b6x594 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x194 : loses 7 s7x194 :=
  certify 6 s7x194 [s6x46, s6x377, s6x595]
    (moreKids b6x46 (moreKids b6x377 (moreKids b6x595 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x195 : loses 7 s7x195 :=
  certify 6 s7x195 [s6x47, s6x378, s6x585, s6x588, s6x592, s6x596]
    (moreKids b6x47 (moreKids b6x378 (moreKids b6x585 (moreKids b6x588 (moreKids b6x592 (moreKids b6x596 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x196 : loses 7 s7x196 :=
  certify 6 s7x196 [s6x48, s6x379, s6x589, s6x593, s6x597]
    (moreKids b6x48 (moreKids b6x379 (moreKids b6x589 (moreKids b6x593 (moreKids b6x597 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x197 : loses 7 s7x197 :=
  certify 6 s7x197 [s6x49, s6x380, s6x427, s6x571, s6x586, s6x590, s6x594, s6x595, s6x596, s6x597]
    (moreKids b6x49 (moreKids b6x380 (moreKids b6x427 (moreKids b6x571 (moreKids b6x586 (moreKids b6x590 (moreKids b6x594 (moreKids b6x595 (moreKids b6x596 (moreKids b6x597 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x198 : loses 7 s7x198 :=
  certify 6 s7x198 [s6x598, s6x599, s6x600]
    (moreKids b6x598 (moreKids b6x599 (moreKids b6x600 (noKids 6))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x199 : loses 7 s7x199 :=
  certify 6 s7x199 [s6x50, s6x293, s6x601, s6x602, s6x603]
    (moreKids b6x50 (moreKids b6x293 (moreKids b6x601 (moreKids b6x602 (moreKids b6x603 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x200 : loses 7 s7x200 :=
  certify 6 s7x200 [s6x51, s6x168, s6x231, s6x254, s6x294, s6x368, s6x381, s6x513, s6x589, s6x598, s6x604, s6x605, s6x606, s6x607, s6x608, s6x609, s6x610]
    (moreKids b6x51 (moreKids b6x168 (moreKids b6x231 (moreKids b6x254 (moreKids b6x294 (moreKids b6x368 (moreKids b6x381 (moreKids b6x513 (moreKids b6x589 (moreKids b6x598 (moreKids b6x604 (moreKids b6x605 (moreKids b6x606 (moreKids b6x607 (moreKids b6x608 (moreKids b6x609 (moreKids b6x610 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x201 : loses 7 s7x201 :=
  certify 6 s7x201 [s6x52, s6x231, s6x295, s6x601, s6x611, s6x612]
    (moreKids b6x52 (moreKids b6x231 (moreKids b6x295 (moreKids b6x601 (moreKids b6x611 (moreKids b6x612 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x202 : loses 7 s7x202 :=
  certify 6 s7x202 [s6x53, s6x296, s6x613, s6x614, s6x615]
    (moreKids b6x53 (moreKids b6x296 (moreKids b6x613 (moreKids b6x614 (moreKids b6x615 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x203 : loses 7 s7x203 :=
  certify 6 s7x203 [s6x54, s6x169, s6x232, s6x255, s6x297, s6x369, s6x382, s6x517, s6x593, s6x599, s6x608, s6x615, s6x616, s6x617, s6x618, s6x619, s6x620]
    (moreKids b6x54 (moreKids b6x169 (moreKids b6x232 (moreKids b6x255 (moreKids b6x297 (moreKids b6x369 (moreKids b6x382 (moreKids b6x517 (moreKids b6x593 (moreKids b6x599 (moreKids b6x608 (moreKids b6x615 (moreKids b6x616 (moreKids b6x617 (moreKids b6x618 (moreKids b6x619 (moreKids b6x620 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x204 : loses 7 s7x204 :=
  certify 6 s7x204 [s6x55, s6x232, s6x298, s6x602, s6x611, s6x612]
    (moreKids b6x55 (moreKids b6x232 (moreKids b6x298 (moreKids b6x602 (moreKids b6x611 (moreKids b6x612 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x205 : loses 7 s7x205 :=
  certify 6 s7x205 [s6x56, s6x299, s6x610, s6x621, s6x622]
    (moreKids b6x56 (moreKids b6x299 (moreKids b6x610 (moreKids b6x621 (moreKids b6x622 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x206 : loses 7 s7x206 :=
  certify 6 s7x206 [s6x57, s6x256, s6x300, s6x518, s6x604, s6x616, s6x623]
    (moreKids b6x57 (moreKids b6x256 (moreKids b6x300 (moreKids b6x518 (moreKids b6x604 (moreKids b6x616 (moreKids b6x623 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x207 : loses 7 s7x207 :=
  certify 6 s7x207 [s6x58, s6x301, s6x605, s6x617, s6x624, s6x625, s6x626, s6x627, s6x628]
    (moreKids b6x58 (moreKids b6x301 (moreKids b6x605 (moreKids b6x617 (moreKids b6x624 (moreKids b6x625 (moreKids b6x626 (moreKids b6x627 (moreKids b6x628 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x208 : loses 7 s7x208 :=
  certify 6 s7x208 [s6x59, s6x302, s6x613, s6x618, s6x629]
    (moreKids b6x59 (moreKids b6x302 (moreKids b6x613 (moreKids b6x618 (moreKids b6x629 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x209 : loses 7 s7x209 :=
  certify 6 s7x209 [s6x60, s6x303, s6x607, s6x621, s6x630]
    (moreKids b6x60 (moreKids b6x303 (moreKids b6x607 (moreKids b6x621 (moreKids b6x630 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x210 : loses 7 s7x210 :=
  certify 6 s7x210 [s6x61, s6x170, s6x233, s6x257, s6x304, s6x370, s6x383, s6x522, s6x597, s6x600, s6x603, s6x608, s6x612, s6x623, s6x628, s6x631, s6x632]
    (moreKids b6x61 (moreKids b6x170 (moreKids b6x233 (moreKids b6x257 (moreKids b6x304 (moreKids b6x370 (moreKids b6x383 (moreKids b6x522 (moreKids b6x597 (moreKids b6x600 (moreKids b6x603 (moreKids b6x608 (moreKids b6x612 (moreKids b6x623 (moreKids b6x628 (moreKids b6x631 (moreKids b6x632 (noKids 6))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x211 : loses 7 s7x211 :=
  certify 6 s7x211 [s6x62, s6x305, s6x614, s6x615, s6x629]
    (moreKids b6x62 (moreKids b6x305 (moreKids b6x614 (moreKids b6x615 (moreKids b6x629 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x212 : loses 7 s7x212 :=
  certify 6 s7x212 [s6x63, s6x306, s6x610, s6x622, s6x630]
    (moreKids b6x63 (moreKids b6x306 (moreKids b6x610 (moreKids b6x622 (moreKids b6x630 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x213 : loses 7 s7x213 :=
  certify 6 s7x213 [s6x183, s6x307, s6x579, s6x633]
    (moreKids b6x183 (moreKids b6x307 (moreKids b6x579 (moreKids b6x633 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x214 : loses 7 s7x214 :=
  certify 6 s7x214 [s6x184, s6x191, s6x308, s6x580, s6x634]
    (moreKids b6x184 (moreKids b6x191 (moreKids b6x308 (moreKids b6x580 (moreKids b6x634 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x215 : loses 7 s7x215 :=
  certify 6 s7x215 [s6x185, s6x192, s6x309, s6x581, s6x634]
    (moreKids b6x185 (moreKids b6x192 (moreKids b6x309 (moreKids b6x581 (moreKids b6x634 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x216 : loses 7 s7x216 :=
  certify 6 s7x216 [s6x186, s6x193, s6x310, s6x582, s6x633, s6x634]
    (moreKids b6x186 (moreKids b6x193 (moreKids b6x310 (moreKids b6x582 (moreKids b6x633 (moreKids b6x634 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x217 : loses 7 s7x217 :=
  certify 6 s7x217 [s6x68, s6x311, s6x472, s6x635, s6x636, s6x637]
    (moreKids b6x68 (moreKids b6x311 (moreKids b6x472 (moreKids b6x635 (moreKids b6x636 (moreKids b6x637 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x218 : loses 7 s7x218 :=
  certify 6 s7x218 [s6x69, s6x312, s6x473, s6x637, s6x638, s6x639]
    (moreKids b6x69 (moreKids b6x312 (moreKids b6x473 (moreKids b6x637 (moreKids b6x638 (moreKids b6x639 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x219 : loses 7 s7x219 :=
  certify 6 s7x219 [s6x70, s6x635, s6x638, s6x640]
    (moreKids b6x70 (moreKids b6x635 (moreKids b6x638 (moreKids b6x640 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x220 : loses 7 s7x220 :=
  certify 6 s7x220 [s6x71, s6x636, s6x639, s6x641]
    (moreKids b6x71 (moreKids b6x636 (moreKids b6x639 (moreKids b6x641 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x221 : loses 7 s7x221 :=
  certify 6 s7x221 [s6x72, s6x313, s6x474, s6x637, s6x640, s6x641]
    (moreKids b6x72 (moreKids b6x313 (moreKids b6x474 (moreKids b6x637 (moreKids b6x640 (moreKids b6x641 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x222 : loses 7 s7x222 :=
  certify 6 s7x222 [s6x73, s6x258, s6x314, s6x509, s6x529, s6x642]
    (moreKids b6x73 (moreKids b6x258 (moreKids b6x314 (moreKids b6x509 (moreKids b6x529 (moreKids b6x642 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x223 : loses 7 s7x223 :=
  certify 6 s7x223 [s6x74, s6x315, s6x530, s6x643]
    (moreKids b6x74 (moreKids b6x315 (moreKids b6x530 (moreKids b6x643 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x224 : loses 7 s7x224 :=
  certify 6 s7x224 [s6x75, s6x316, s6x531, s6x644]
    (moreKids b6x75 (moreKids b6x316 (moreKids b6x531 (moreKids b6x644 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x225 : loses 7 s7x225 :=
  certify 6 s7x225 [s6x76, s6x384, s6x585, s6x645]
    (moreKids b6x76 (moreKids b6x384 (moreKids b6x585 (moreKids b6x645 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x226 : loses 7 s7x226 :=
  certify 6 s7x226 [s6x77, s6x171, s6x194, s6x234, s6x259, s6x318, s6x371, s6x385, s6x467, s6x503, s6x510, s6x533, s6x583, s6x586, s6x633, s6x642, s6x645, s6x646, s6x647]
    (moreKids b6x77 (moreKids b6x171 (moreKids b6x194 (moreKids b6x234 (moreKids b6x259 (moreKids b6x318 (moreKids b6x371 (moreKids b6x385 (moreKids b6x467 (moreKids b6x503 (moreKids b6x510 (moreKids b6x533 (moreKids b6x583 (moreKids b6x586 (moreKids b6x633 (moreKids b6x642 (moreKids b6x645 (moreKids b6x646 (moreKids b6x647 (noKids 6))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x227 : loses 7 s7x227 :=
  certify 6 s7x227 [s6x78, s6x319, s6x534, s6x643]
    (moreKids b6x78 (moreKids b6x319 (moreKids b6x534 (moreKids b6x643 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x228 : loses 7 s7x228 :=
  certify 6 s7x228 [s6x79, s6x320, s6x535, s6x644]
    (moreKids b6x79 (moreKids b6x320 (moreKids b6x535 (moreKids b6x644 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x229 : loses 7 s7x229 :=
  certify 6 s7x229 [s6x80, s6x321, s6x431, s6x536, s6x601, s6x648, s6x649]
    (moreKids b6x80 (moreKids b6x321 (moreKids b6x431 (moreKids b6x536 (moreKids b6x601 (moreKids b6x648 (moreKids b6x649 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x230 : loses 7 s7x230 :=
  certify 6 s7x230 [s6x81, s6x322, s6x432, s6x537, s6x602, s6x649, s6x650]
    (moreKids b6x81 (moreKids b6x322 (moreKids b6x432 (moreKids b6x537 (moreKids b6x602 (moreKids b6x649 (moreKids b6x650 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x231 : loses 7 s7x231 :=
  certify 6 s7x231 [s6x82, s6x648, s6x650, s6x651]
    (moreKids b6x82 (moreKids b6x648 (moreKids b6x650 (moreKids b6x651 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x232 : loses 7 s7x232 :=
  certify 6 s7x232 [s6x83, s6x234, s6x323, s6x433, s6x503, s6x538, s6x603, s6x649, s6x651]
    (moreKids b6x83 (moreKids b6x234 (moreKids b6x323 (moreKids b6x433 (moreKids b6x503 (moreKids b6x538 (moreKids b6x603 (moreKids b6x649 (moreKids b6x651 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x233 : loses 7 s7x233 :=
  certify 6 s7x233 [s6x84, s6x324, s6x539, s6x652]
    (moreKids b6x84 (moreKids b6x324 (moreKids b6x539 (moreKids b6x652 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x234 : loses 7 s7x234 :=
  certify 6 s7x234 [s6x85, s6x325, s6x540, s6x652]
    (moreKids b6x85 (moreKids b6x325 (moreKids b6x540 (moreKids b6x652 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x235 : loses 7 s7x235 :=
  certify 6 s7x235 [s6x86, s6x260, s6x326, s6x434, s6x511, s6x541, s6x604, s6x653, s6x654]
    (moreKids b6x86 (moreKids b6x260 (moreKids b6x326 (moreKids b6x434 (moreKids b6x511 (moreKids b6x541 (moreKids b6x604 (moreKids b6x653 (moreKids b6x654 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x236 : loses 7 s7x236 :=
  certify 6 s7x236 [s6x87, s6x172, s6x195, s6x235, s6x386, s6x504, s6x587, s6x655, s6x656, s6x657, s6x658, s6x659, s6x660, s6x661, s6x662, s6x663]
    (moreKids b6x87 (moreKids b6x172 (moreKids b6x195 (moreKids b6x235 (moreKids b6x386 (moreKids b6x504 (moreKids b6x587 (moreKids b6x655 (moreKids b6x656 (moreKids b6x657 (moreKids b6x658 (moreKids b6x659 (moreKids b6x660 (moreKids b6x661 (moreKids b6x662 (moreKids b6x663 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x237 : loses 7 s7x237 :=
  certify 6 s7x237 [s6x88, s6x261, s6x262, s6x327, s6x512, s6x513, s6x542, s6x653, s6x664]
    (moreKids b6x88 (moreKids b6x261 (moreKids b6x262 (moreKids b6x327 (moreKids b6x512 (moreKids b6x513 (moreKids b6x542 (moreKids b6x653 (moreKids b6x664 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x238 : loses 7 s7x238 :=
  certify 6 s7x238 [s6x89, s6x475, s6x635, s6x665, s6x666]
    (moreKids b6x89 (moreKids b6x475 (moreKids b6x635 (moreKids b6x665 (moreKids b6x666 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x239 : loses 7 s7x239 :=
  certify 6 s7x239 [s6x90, s6x328, s6x435, s6x543, s6x605, s6x657, s6x667, s6x668, s6x669, s6x670, s6x671]
    (moreKids b6x90 (moreKids b6x328 (moreKids b6x435 (moreKids b6x543 (moreKids b6x605 (moreKids b6x657 (moreKids b6x667 (moreKids b6x668 (moreKids b6x669 (moreKids b6x670 (moreKids b6x671 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x240 : loses 7 s7x240 :=
  certify 6 s7x240 [s6x91, s6x329, s6x436, s6x544, s6x606, s6x658, s6x672]
    (moreKids b6x91 (moreKids b6x329 (moreKids b6x436 (moreKids b6x544 (moreKids b6x606 (moreKids b6x658 (moreKids b6x672 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x241 : loses 7 s7x241 :=
  certify 6 s7x241 [s6x92, s6x330, s6x437, s6x545, s6x607, s6x659, s6x673]
    (moreKids b6x92 (moreKids b6x330 (moreKids b6x437 (moreKids b6x545 (moreKids b6x607 (moreKids b6x659 (moreKids b6x673 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x242 : loses 7 s7x242 :=
  certify 6 s7x242 [s6x93, s6x476, s6x636, s6x665, s6x674]
    (moreKids b6x93 (moreKids b6x476 (moreKids b6x636 (moreKids b6x665 (moreKids b6x674 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x243 : loses 7 s7x243 :=
  certify 6 s7x243 [s6x94, s6x387, s6x388, s6x588, s6x589, s6x675]
    (moreKids b6x94 (moreKids b6x387 (moreKids b6x388 (moreKids b6x588 (moreKids b6x589 (moreKids b6x675 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x244 : loses 7 s7x244 :=
  certify 6 s7x244 [s6x95, s6x173, s6x196, s6x236, s6x263, s6x332, s6x372, s6x389, s6x438, s6x468, s6x477, s6x505, s6x514, s6x547, s6x584, s6x590, s6x608, s6x634, s6x637, s6x654, s6x661, s6x664, s6x666, s6x671, s6x674, s6x675, s6x676, s6x677]
    (moreKids b6x95 (moreKids b6x173 (moreKids b6x196 (moreKids b6x236 (moreKids b6x263 (moreKids b6x332 (moreKids b6x372 (moreKids b6x389 (moreKids b6x438 (moreKids b6x468 (moreKids b6x477 (moreKids b6x505 (moreKids b6x514 (moreKids b6x547 (moreKids b6x584 (moreKids b6x590 (moreKids b6x608 (moreKids b6x634 (moreKids b6x637 (moreKids b6x654 (moreKids b6x661 (moreKids b6x664 (moreKids b6x666 (moreKids b6x671 (moreKids b6x674 (moreKids b6x675 (moreKids b6x676 (moreKids b6x677 (noKids 6)))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x245 : loses 7 s7x245 :=
  certify 6 s7x245 [s6x96, s6x236, s6x333, s6x439, s6x505, s6x548, s6x609, s6x662, s6x672]
    (moreKids b6x96 (moreKids b6x236 (moreKids b6x333 (moreKids b6x439 (moreKids b6x505 (moreKids b6x548 (moreKids b6x609 (moreKids b6x662 (moreKids b6x672 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x246 : loses 7 s7x246 :=
  certify 6 s7x246 [s6x97, s6x334, s6x440, s6x549, s6x610, s6x663, s6x673]
    (moreKids b6x97 (moreKids b6x334 (moreKids b6x440 (moreKids b6x549 (moreKids b6x610 (moreKids b6x663 (moreKids b6x673 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x247 : loses 7 s7x247 :=
  certify 6 s7x247 [s6x98, s6x335, s6x441, s6x550, s6x611, s6x678, s6x679]
    (moreKids b6x98 (moreKids b6x335 (moreKids b6x441 (moreKids b6x550 (moreKids b6x611 (moreKids b6x678 (moreKids b6x679 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x248 : loses 7 s7x248 :=
  certify 6 s7x248 [s6x99, s6x235, s6x504, s6x648, s6x678, s6x680]
    (moreKids b6x99 (moreKids b6x235 (moreKids b6x504 (moreKids b6x648 (moreKids b6x678 (moreKids b6x680 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x249 : loses 7 s7x249 :=
  certify 6 s7x249 [s6x100, s6x236, s6x336, s6x442, s6x505, s6x551, s6x612, s6x649, s6x680]
    (moreKids b6x100 (moreKids b6x236 (moreKids b6x336 (moreKids b6x442 (moreKids b6x505 (moreKids b6x551 (moreKids b6x612 (moreKids b6x649 (moreKids b6x680 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x250 : loses 7 s7x250 :=
  certify 6 s7x250 [s6x101, s6x681, s6x682, s6x683]
    (moreKids b6x101 (moreKids b6x681 (moreKids b6x682 (moreKids b6x683 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x251 : loses 7 s7x251 :=
  certify 6 s7x251 [s6x102, s6x337, s6x443, s6x552, s6x613, s6x681, s6x684]
    (moreKids b6x102 (moreKids b6x337 (moreKids b6x443 (moreKids b6x552 (moreKids b6x613 (moreKids b6x681 (moreKids b6x684 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x252 : loses 7 s7x252 :=
  certify 6 s7x252 [s6x103, s6x685]
    (moreKids b6x103 (moreKids b6x685 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x253 : loses 7 s7x253 :=
  certify 6 s7x253 [s6x104, s6x338, s6x444, s6x553, s6x614, s6x643, s6x679, s6x682, s6x685]
    (moreKids b6x104 (moreKids b6x338 (moreKids b6x444 (moreKids b6x553 (moreKids b6x614 (moreKids b6x643 (moreKids b6x679 (moreKids b6x682 (moreKids b6x685 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x254 : loses 7 s7x254 :=
  certify 6 s7x254 [s6x105, s6x339, s6x445, s6x554, s6x615, s6x683, s6x684]
    (moreKids b6x105 (moreKids b6x339 (moreKids b6x445 (moreKids b6x554 (moreKids b6x615 (moreKids b6x683 (moreKids b6x684 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x255 : loses 7 s7x255 :=
  certify 6 s7x255 [s6x106, s6x264, s6x340, s6x446, s6x515, s6x555, s6x616, s6x654, s6x686]
    (moreKids b6x106 (moreKids b6x264 (moreKids b6x340 (moreKids b6x446 (moreKids b6x515 (moreKids b6x555 (moreKids b6x616 (moreKids b6x654 (moreKids b6x686 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x256 : loses 7 s7x256 :=
  certify 6 s7x256 [s6x107, s6x174, s6x197, s6x237, s6x390, s6x506, s6x591, s6x661, s6x683, s6x687, s6x688, s6x689, s6x690, s6x691, s6x692, s6x693]
    (moreKids b6x107 (moreKids b6x174 (moreKids b6x197 (moreKids b6x237 (moreKids b6x390 (moreKids b6x506 (moreKids b6x591 (moreKids b6x661 (moreKids b6x683 (moreKids b6x687 (moreKids b6x688 (moreKids b6x689 (moreKids b6x690 (moreKids b6x691 (moreKids b6x692 (moreKids b6x693 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x257 : loses 7 s7x257 :=
  certify 6 s7x257 [s6x108, s6x265, s6x266, s6x341, s6x516, s6x517, s6x556, s6x664, s6x686]
    (moreKids b6x108 (moreKids b6x265 (moreKids b6x266 (moreKids b6x341 (moreKids b6x516 (moreKids b6x517 (moreKids b6x556 (moreKids b6x664 (moreKids b6x686 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x258 : loses 7 s7x258 :=
  certify 6 s7x258 [s6x109, s6x478, s6x638, s6x666, s6x694]
    (moreKids b6x109 (moreKids b6x478 (moreKids b6x638 (moreKids b6x666 (moreKids b6x694 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x259 : loses 7 s7x259 :=
  certify 6 s7x259 [s6x110, s6x342, s6x447, s6x557, s6x617, s6x671, s6x689, s6x695, s6x696, s6x697, s6x698]
    (moreKids b6x110 (moreKids b6x342 (moreKids b6x447 (moreKids b6x557 (moreKids b6x617 (moreKids b6x671 (moreKids b6x689 (moreKids b6x695 (moreKids b6x696 (moreKids b6x697 (moreKids b6x698 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x260 : loses 7 s7x260 :=
  certify 6 s7x260 [s6x111, s6x343, s6x448, s6x558, s6x618, s6x684, s6x690]
    (moreKids b6x111 (moreKids b6x343 (moreKids b6x448 (moreKids b6x558 (moreKids b6x618 (moreKids b6x684 (moreKids b6x690 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x261 : loses 7 s7x261 :=
  certify 6 s7x261 [s6x112, s6x344, s6x449, s6x559, s6x619, s6x691, s6x699]
    (moreKids b6x112 (moreKids b6x344 (moreKids b6x449 (moreKids b6x559 (moreKids b6x619 (moreKids b6x691 (moreKids b6x699 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x262 : loses 7 s7x262 :=
  certify 6 s7x262 [s6x113, s6x479, s6x639, s6x674, s6x694]
    (moreKids b6x113 (moreKids b6x479 (moreKids b6x639 (moreKids b6x674 (moreKids b6x694 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x263 : loses 7 s7x263 :=
  certify 6 s7x263 [s6x114, s6x391, s6x392, s6x592, s6x593, s6x675]
    (moreKids b6x114 (moreKids b6x391 (moreKids b6x392 (moreKids b6x592 (moreKids b6x593 (moreKids b6x675 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x264 : loses 7 s7x264 :=
  certify 6 s7x264 [s6x115, s6x236, s6x346, s6x450, s6x505, s6x561, s6x620, s6x693, s6x699]
    (moreKids b6x115 (moreKids b6x236 (moreKids b6x346 (moreKids b6x450 (moreKids b6x505 (moreKids b6x561 (moreKids b6x620 (moreKids b6x693 (moreKids b6x699 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x265 : loses 7 s7x265 :=
  certify 6 s7x265 [s6x116, s6x237, s6x506, s6x650, s6x678, s6x680]
    (moreKids b6x116 (moreKids b6x237 (moreKids b6x506 (moreKids b6x650 (moreKids b6x678 (moreKids b6x680 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x266 : loses 7 s7x266 :=
  certify 6 s7x266 [s6x117, s6x663, s6x700, s6x701]
    (moreKids b6x117 (moreKids b6x663 (moreKids b6x700 (moreKids b6x701 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x267 : loses 7 s7x267 :=
  certify 6 s7x267 [s6x118, s6x347, s6x451, s6x562, s6x621, s6x673, s6x700]
    (moreKids b6x118 (moreKids b6x347 (moreKids b6x451 (moreKids b6x562 (moreKids b6x621 (moreKids b6x673 (moreKids b6x700 (noKids 6))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x268 : loses 7 s7x268 :=
  certify 6 s7x268 [s6x119, s6x702]
    (moreKids b6x119 (moreKids b6x702 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x269 : loses 7 s7x269 :=
  certify 6 s7x269 [s6x120, s6x348, s6x452, s6x563, s6x622, s6x644, s6x679, s6x701, s6x702]
    (moreKids b6x120 (moreKids b6x348 (moreKids b6x452 (moreKids b6x563 (moreKids b6x622 (moreKids b6x644 (moreKids b6x679 (moreKids b6x701 (moreKids b6x702 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x270 : loses 7 s7x270 :=
  certify 6 s7x270 [s6x121, s6x267, s6x349, s6x518, s6x564, s6x653, s6x686, s6x703]
    (moreKids b6x121 (moreKids b6x267 (moreKids b6x349 (moreKids b6x518 (moreKids b6x564 (moreKids b6x653 (moreKids b6x686 (moreKids b6x703 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x271 : loses 7 s7x271 :=
  certify 6 s7x271 [s6x122, s6x268, s6x519, s6x704]
    (moreKids b6x122 (moreKids b6x268 (moreKids b6x519 (moreKids b6x704 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x272 : loses 7 s7x272 :=
  certify 6 s7x272 [s6x123, s6x269, s6x350, s6x453, s6x520, s6x565, s6x623, s6x654, s6x703, s6x704]
    (moreKids b6x123 (moreKids b6x269 (moreKids b6x350 (moreKids b6x453 (moreKids b6x520 (moreKids b6x565 (moreKids b6x623 (moreKids b6x654 (moreKids b6x703 (moreKids b6x704 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x273 : loses 7 s7x273 :=
  certify 6 s7x273 [s6x124, s6x655, s6x687, s6x705, s6x706, s6x707]
    (moreKids b6x124 (moreKids b6x655 (moreKids b6x687 (moreKids b6x705 (moreKids b6x706 (moreKids b6x707 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x274 : loses 7 s7x274 :=
  certify 6 s7x274 [s6x124, s6x656, s6x688, s6x705, s6x708, s6x709]
    (moreKids b6x124 (moreKids b6x656 (moreKids b6x688 (moreKids b6x705 (moreKids b6x708 (moreKids b6x709 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x275 : loses 7 s7x275 :=
  certify 6 s7x275 [s6x125, s6x657, s6x689, s6x710, s6x711, s6x712, s6x713, s6x714]
    (moreKids b6x125 (moreKids b6x657 (moreKids b6x689 (moreKids b6x710 (moreKids b6x711 (moreKids b6x712 (moreKids b6x713 (moreKids b6x714 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x276 : loses 7 s7x276 :=
  certify 6 s7x276 [s6x126, s6x681, s6x690, s6x715]
    (moreKids b6x126 (moreKids b6x681 (moreKids b6x690 (moreKids b6x715 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x277 : loses 7 s7x277 :=
  certify 6 s7x277 [s6x127, s6x659, s6x700, s6x716]
    (moreKids b6x127 (moreKids b6x659 (moreKids b6x700 (moreKids b6x716 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x278 : loses 7 s7x278 :=
  certify 6 s7x278 [s6x128, s6x660, s6x692, s6x706, s6x708, s6x717]
    (moreKids b6x128 (moreKids b6x660 (moreKids b6x692 (moreKids b6x706 (moreKids b6x708 (moreKids b6x717 (noKids 6)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x279 : loses 7 s7x279 :=
  certify 6 s7x279 [s6x129, s6x175, s6x198, s6x238, s6x393, s6x507, s6x594, s6x651, s6x661, s6x680, s6x707, s6x709, s6x714, s6x717, s6x718, s6x719]
    (moreKids b6x129 (moreKids b6x175 (moreKids b6x198 (moreKids b6x238 (moreKids b6x393 (moreKids b6x507 (moreKids b6x594 (moreKids b6x651 (moreKids b6x661 (moreKids b6x680 (moreKids b6x707 (moreKids b6x709 (moreKids b6x714 (moreKids b6x717 (moreKids b6x718 (moreKids b6x719 (noKids 6)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x280 : loses 7 s7x280 :=
  certify 6 s7x280 [s6x130, s6x682, s6x683, s6x715]
    (moreKids b6x130 (moreKids b6x682 (moreKids b6x683 (moreKids b6x715 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x281 : loses 7 s7x281 :=
  certify 6 s7x281 [s6x131, s6x663, s6x701, s6x716]
    (moreKids b6x131 (moreKids b6x663 (moreKids b6x701 (moreKids b6x716 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x282 : loses 7 s7x282 :=
  certify 6 s7x282 [s6x132, s6x270, s6x271, s6x351, s6x521, s6x522, s6x566, s6x642, s6x664, s6x703, s6x704]
    (moreKids b6x132 (moreKids b6x270 (moreKids b6x271 (moreKids b6x351 (moreKids b6x521 (moreKids b6x522 (moreKids b6x566 (moreKids b6x642 (moreKids b6x664 (moreKids b6x703 (moreKids b6x704 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x283 : loses 7 s7x283 :=
  certify 6 s7x283 [s6x133, s6x665, s6x694, s6x720]
    (moreKids b6x133 (moreKids b6x665 (moreKids b6x694 (moreKids b6x720 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x284 : loses 7 s7x284 :=
  certify 6 s7x284 [s6x134, s6x480, s6x640, s6x666, s6x720]
    (moreKids b6x134 (moreKids b6x480 (moreKids b6x640 (moreKids b6x666 (moreKids b6x720 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x285 : loses 7 s7x285 :=
  certify 6 s7x285 [s6x135, s6x352, s6x454, s6x567, s6x624, s6x668, s6x697, s6x710, s6x721]
    (moreKids b6x135 (moreKids b6x352 (moreKids b6x454 (moreKids b6x567 (moreKids b6x624 (moreKids b6x668 (moreKids b6x697 (moreKids b6x710 (moreKids b6x721 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x286 : loses 7 s7x286 :=
  certify 6 s7x286 [s6x136, s6x353, s6x455, s6x568, s6x625, s6x667, s6x695, s6x713, s6x722]
    (moreKids b6x136 (moreKids b6x353 (moreKids b6x455 (moreKids b6x568 (moreKids b6x625 (moreKids b6x667 (moreKids b6x695 (moreKids b6x713 (moreKids b6x722 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x287 : loses 7 s7x287 :=
  certify 6 s7x287 [s6x137, s6x354, s6x456, s6x569, s6x626, s6x668, s6x696, s6x711, s6x723]
    (moreKids b6x137 (moreKids b6x354 (moreKids b6x456 (moreKids b6x569 (moreKids b6x626 (moreKids b6x668 (moreKids b6x696 (moreKids b6x711 (moreKids b6x723 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x288 : loses 7 s7x288 :=
  certify 6 s7x288 [s6x138, s6x355, s6x457, s6x570, s6x627, s6x669, s6x697, s6x712, s6x723]
    (moreKids b6x138 (moreKids b6x355 (moreKids b6x457 (moreKids b6x570 (moreKids b6x627 (moreKids b6x669 (moreKids b6x697 (moreKids b6x712 (moreKids b6x723 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x289 : loses 7 s7x289 :=
  certify 6 s7x289 [s6x139, s6x670, s6x698, s6x713, s6x724]
    (moreKids b6x139 (moreKids b6x670 (moreKids b6x698 (moreKids b6x713 (moreKids b6x724 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x290 : loses 7 s7x290 :=
  certify 6 s7x290 [s6x140, s6x356, s6x458, s6x571, s6x628, s6x671, s6x714, s6x721, s6x722, s6x723, s6x724]
    (moreKids b6x140 (moreKids b6x356 (moreKids b6x458 (moreKids b6x571 (moreKids b6x628 (moreKids b6x671 (moreKids b6x714 (moreKids b6x721 (moreKids b6x722 (moreKids b6x723 (moreKids b6x724 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x291 : loses 7 s7x291 :=
  certify 6 s7x291 [s6x141, s6x357, s6x459, s6x572, s6x629, s6x643, s6x684, s6x715]
    (moreKids b6x141 (moreKids b6x357 (moreKids b6x459 (moreKids b6x572 (moreKids b6x629 (moreKids b6x643 (moreKids b6x684 (moreKids b6x715 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x292 : loses 7 s7x292 :=
  certify 6 s7x292 [s6x142, s6x358, s6x460, s6x573, s6x630, s6x644, s6x673, s6x716]
    (moreKids b6x142 (moreKids b6x358 (moreKids b6x460 (moreKids b6x573 (moreKids b6x630 (moreKids b6x644 (moreKids b6x673 (moreKids b6x716 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x293 : loses 7 s7x293 :=
  certify 6 s7x293 [s6x143, s6x176, s6x199, s6x239, s6x272, s6x394, s6x508, s6x523, s6x595, s6x704, s6x725]
    (moreKids b6x143 (moreKids b6x176 (moreKids b6x199 (moreKids b6x239 (moreKids b6x272 (moreKids b6x394 (moreKids b6x508 (moreKids b6x523 (moreKids b6x595 (moreKids b6x704 (moreKids b6x725 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x294 : loses 7 s7x294 :=
  certify 6 s7x294 [s6x144, s6x685]
    (moreKids b6x144 (moreKids b6x685 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x295 : loses 7 s7x295 :=
  certify 6 s7x295 [s6x145, s6x702]
    (moreKids b6x145 (moreKids b6x702 (noKids 6)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x296 : loses 7 s7x296 :=
  certify 6 s7x296 [s6x146, s6x359, s6x574, s6x652]
    (moreKids b6x146 (moreKids b6x359 (moreKids b6x574 (moreKids b6x652 (noKids 6)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x297 : loses 7 s7x297 :=
  certify 6 s7x297 [s6x147, s6x481, s6x641, s6x674, s6x720]
    (moreKids b6x147 (moreKids b6x481 (moreKids b6x641 (moreKids b6x674 (moreKids b6x720 (noKids 6))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x298 : loses 7 s7x298 :=
  certify 6 s7x298 [s6x148, s6x395, s6x396, s6x596, s6x597, s6x645, s6x675, s6x726]
    (moreKids b6x148 (moreKids b6x395 (moreKids b6x396 (moreKids b6x596 (moreKids b6x597 (moreKids b6x645 (moreKids b6x675 (moreKids b6x726 (noKids 6)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x299 : loses 7 s7x299 :=
  certify 6 s7x299 [s6x149, s6x361, s6x461, s6x576, s6x631, s6x646, s6x677, s6x718, s6x725, s6x727]
    (moreKids b6x149 (moreKids b6x361 (moreKids b6x461 (moreKids b6x576 (moreKids b6x631 (moreKids b6x646 (moreKids b6x677 (moreKids b6x718 (moreKids b6x725 (moreKids b6x727 (noKids 6)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x300 : loses 7 s7x300 :=
  certify 6 s7x300 [s6x150, s6x362, s6x462, s6x577, s6x632, s6x646, s6x719, s6x727, s6x728]
    (moreKids b6x150 (moreKids b6x362 (moreKids b6x462 (moreKids b6x577 (moreKids b6x632 (moreKids b6x646 (moreKids b6x719 (moreKids b6x727 (moreKids b6x728 (noKids 6))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x301 : loses 7 s7x301 :=
  certify 6 s7x301 [s6x151, s6x363, s6x578, s6x647, s6x677, s6x728, s6x729, s6x730, s6x731, s6x732, s6x733]
    (moreKids b6x151 (moreKids b6x363 (moreKids b6x578 (moreKids b6x647 (moreKids b6x677 (moreKids b6x728 (moreKids b6x729 (moreKids b6x730 (moreKids b6x731 (moreKids b6x732 (moreKids b6x733 (noKids 6))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x0 : loses 8 s8x0 :=
  certify 7 s8x0 [s7x0, s7x1, s7x2, s7x3, s7x4, s7x5, s7x6, s7x7, s7x8, s7x9, s7x10, s7x11, s7x12, s7x13, s7x14, s7x15, s7x16, s7x17, s7x18, s7x19, s7x20, s7x21, s7x22, s7x23, s7x24, s7x25, s7x26, s7x27, s7x28, s7x29, s7x30]
    (moreKids b7x0 (moreKids b7x1 (moreKids b7x2 (moreKids b7x3 (moreKids b7x4 (moreKids b7x5 (moreKids b7x6 (moreKids b7x7 (moreKids b7x8 (moreKids b7x9 (moreKids b7x10 (moreKids b7x11 (moreKids b7x12 (moreKids b7x13 (moreKids b7x14 (moreKids b7x15 (moreKids b7x16 (moreKids b7x17 (moreKids b7x18 (moreKids b7x19 (moreKids b7x20 (moreKids b7x21 (moreKids b7x22 (moreKids b7x23 (moreKids b7x24 (moreKids b7x25 (moreKids b7x26 (moreKids b7x27 (moreKids b7x28 (moreKids b7x29 (moreKids b7x30 (noKids 7))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x1 : loses 8 s8x1 :=
  certify 7 s8x1 [s7x31, s7x32, s7x33, s7x34, s7x35, s7x36, s7x37, s7x38, s7x39, s7x40]
    (moreKids b7x31 (moreKids b7x32 (moreKids b7x33 (moreKids b7x34 (moreKids b7x35 (moreKids b7x36 (moreKids b7x37 (moreKids b7x38 (moreKids b7x39 (moreKids b7x40 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x2 : loses 8 s8x2 :=
  certify 7 s8x2 [s7x41, s7x42, s7x43, s7x44, s7x45, s7x46, s7x47, s7x48, s7x49, s7x50]
    (moreKids b7x41 (moreKids b7x42 (moreKids b7x43 (moreKids b7x44 (moreKids b7x45 (moreKids b7x46 (moreKids b7x47 (moreKids b7x48 (moreKids b7x49 (moreKids b7x50 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x3 : loses 8 s8x3 :=
  certify 7 s8x3 [s7x51, s7x52, s7x53, s7x54, s7x55, s7x56, s7x57, s7x58, s7x59, s7x60, s7x61, s7x62]
    (moreKids b7x51 (moreKids b7x52 (moreKids b7x53 (moreKids b7x54 (moreKids b7x55 (moreKids b7x56 (moreKids b7x57 (moreKids b7x58 (moreKids b7x59 (moreKids b7x60 (moreKids b7x61 (moreKids b7x62 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x4 : loses 8 s8x4 :=
  certify 7 s8x4 [s7x1, s7x63, s7x64, s7x65, s7x66, s7x67, s7x68, s7x69, s7x70, s7x71, s7x72, s7x73]
    (moreKids b7x1 (moreKids b7x63 (moreKids b7x64 (moreKids b7x65 (moreKids b7x66 (moreKids b7x67 (moreKids b7x68 (moreKids b7x69 (moreKids b7x70 (moreKids b7x71 (moreKids b7x72 (moreKids b7x73 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x5 : loses 8 s8x5 :=
  certify 7 s8x5 [s7x2, s7x43, s7x74, s7x75, s7x76, s7x77, s7x78, s7x79, s7x80, s7x81, s7x82, s7x83, s7x84, s7x85, s7x86, s7x87, s7x88, s7x89, s7x90, s7x91, s7x92, s7x93, s7x94, s7x95, s7x96, s7x97, s7x98]
    (moreKids b7x2 (moreKids b7x43 (moreKids b7x74 (moreKids b7x75 (moreKids b7x76 (moreKids b7x77 (moreKids b7x78 (moreKids b7x79 (moreKids b7x80 (moreKids b7x81 (moreKids b7x82 (moreKids b7x83 (moreKids b7x84 (moreKids b7x85 (moreKids b7x86 (moreKids b7x87 (moreKids b7x88 (moreKids b7x89 (moreKids b7x90 (moreKids b7x91 (moreKids b7x92 (moreKids b7x93 (moreKids b7x94 (moreKids b7x95 (moreKids b7x96 (moreKids b7x97 (moreKids b7x98 (noKids 7))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x6 : loses 8 s8x6 :=
  certify 7 s8x6 [s7x31, s7x33, s7x99, s7x100, s7x101, s7x102, s7x103, s7x104]
    (moreKids b7x31 (moreKids b7x33 (moreKids b7x99 (moreKids b7x100 (moreKids b7x101 (moreKids b7x102 (moreKids b7x103 (moreKids b7x104 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x7 : loses 8 s8x7 :=
  certify 7 s8x7 [s7x4, s7x91, s7x105, s7x106, s7x107, s7x108, s7x109, s7x110, s7x111, s7x112, s7x113, s7x114]
    (moreKids b7x4 (moreKids b7x91 (moreKids b7x105 (moreKids b7x106 (moreKids b7x107 (moreKids b7x108 (moreKids b7x109 (moreKids b7x110 (moreKids b7x111 (moreKids b7x112 (moreKids b7x113 (moreKids b7x114 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x8 : loses 8 s8x8 :=
  certify 7 s8x8 [s7x5, s7x44, s7x71, s7x113, s7x115, s7x116, s7x117, s7x118, s7x119, s7x120, s7x121, s7x122, s7x123, s7x124, s7x125, s7x126, s7x127, s7x128, s7x129, s7x130, s7x131, s7x132, s7x133, s7x134]
    (moreKids b7x5 (moreKids b7x44 (moreKids b7x71 (moreKids b7x113 (moreKids b7x115 (moreKids b7x116 (moreKids b7x117 (moreKids b7x118 (moreKids b7x119 (moreKids b7x120 (moreKids b7x121 (moreKids b7x122 (moreKids b7x123 (moreKids b7x124 (moreKids b7x125 (moreKids b7x126 (moreKids b7x127 (moreKids b7x128 (moreKids b7x129 (moreKids b7x130 (moreKids b7x131 (moreKids b7x132 (moreKids b7x133 (moreKids b7x134 (noKids 7)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x9 : loses 8 s8x9 :=
  certify 7 s8x9 [s7x32, s7x34, s7x99, s7x135, s7x136, s7x137, s7x138, s7x139]
    (moreKids b7x32 (moreKids b7x34 (moreKids b7x99 (moreKids b7x135 (moreKids b7x136 (moreKids b7x137 (moreKids b7x138 (moreKids b7x139 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x10 : loses 8 s8x10 :=
  certify 7 s8x10 [s7x7, s7x140, s7x141, s7x142, s7x143, s7x144, s7x145, s7x146]
    (moreKids b7x7 (moreKids b7x140 (moreKids b7x141 (moreKids b7x142 (moreKids b7x143 (moreKids b7x144 (moreKids b7x145 (moreKids b7x146 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x11 : loses 8 s8x11 :=
  certify 7 s8x11 [s7x74, s7x115, s7x147, s7x148, s7x149, s7x150, s7x151, s7x152, s7x153, s7x154, s7x155, s7x156]
    (moreKids b7x74 (moreKids b7x115 (moreKids b7x147 (moreKids b7x148 (moreKids b7x149 (moreKids b7x150 (moreKids b7x151 (moreKids b7x152 (moreKids b7x153 (moreKids b7x154 (moreKids b7x155 (moreKids b7x156 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x12 : loses 8 s8x12 :=
  certify 7 s8x12 [s7x1, s7x63, s7x75, s7x116, s7x157, s7x158, s7x159, s7x160, s7x161, s7x162, s7x163, s7x164]
    (moreKids b7x1 (moreKids b7x63 (moreKids b7x75 (moreKids b7x116 (moreKids b7x157 (moreKids b7x158 (moreKids b7x159 (moreKids b7x160 (moreKids b7x161 (moreKids b7x162 (moreKids b7x163 (moreKids b7x164 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x13 : loses 8 s8x13 :=
  certify 7 s8x13 [s7x2, s7x33, s7x55, s7x64, s7x117, s7x135, s7x140, s7x165, s7x166, s7x167, s7x168, s7x169, s7x170, s7x171, s7x172, s7x173, s7x174, s7x175, s7x176, s7x177, s7x178, s7x179, s7x180, s7x181, s7x182, s7x183, s7x184]
    (moreKids b7x2 (moreKids b7x33 (moreKids b7x55 (moreKids b7x64 (moreKids b7x117 (moreKids b7x135 (moreKids b7x140 (moreKids b7x165 (moreKids b7x166 (moreKids b7x167 (moreKids b7x168 (moreKids b7x169 (moreKids b7x170 (moreKids b7x171 (moreKids b7x172 (moreKids b7x173 (moreKids b7x174 (moreKids b7x175 (moreKids b7x176 (moreKids b7x177 (moreKids b7x178 (moreKids b7x179 (moreKids b7x180 (moreKids b7x181 (moreKids b7x182 (moreKids b7x183 (moreKids b7x184 (noKids 7))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x14 : loses 8 s8x14 :=
  certify 7 s8x14 [s7x41, s7x43, s7x118, s7x185, s7x186, s7x187, s7x188, s7x189]
    (moreKids b7x41 (moreKids b7x43 (moreKids b7x118 (moreKids b7x185 (moreKids b7x186 (moreKids b7x187 (moreKids b7x188 (moreKids b7x189 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x15 : loses 8 s8x15 :=
  certify 7 s8x15 [s7x4, s7x105, s7x119, s7x177, s7x190, s7x191, s7x192, s7x193, s7x194, s7x195, s7x196, s7x197]
    (moreKids b7x4 (moreKids b7x105 (moreKids b7x119 (moreKids b7x177 (moreKids b7x190 (moreKids b7x191 (moreKids b7x192 (moreKids b7x193 (moreKids b7x194 (moreKids b7x195 (moreKids b7x196 (moreKids b7x197 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x16 : loses 8 s8x16 :=
  certify 7 s8x16 [s7x5, s7x34, s7x56, s7x65, s7x77, s7x100, s7x106, s7x162, s7x196, s7x198, s7x199, s7x200, s7x201, s7x202, s7x203, s7x204, s7x205, s7x206, s7x207, s7x208, s7x209, s7x210, s7x211, s7x212]
    (moreKids b7x5 (moreKids b7x34 (moreKids b7x56 (moreKids b7x65 (moreKids b7x77 (moreKids b7x100 (moreKids b7x106 (moreKids b7x162 (moreKids b7x196 (moreKids b7x198 (moreKids b7x199 (moreKids b7x200 (moreKids b7x201 (moreKids b7x202 (moreKids b7x203 (moreKids b7x204 (moreKids b7x205 (moreKids b7x206 (moreKids b7x207 (moreKids b7x208 (moreKids b7x209 (moreKids b7x210 (moreKids b7x211 (moreKids b7x212 (noKids 7)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x17 : loses 8 s8x17 :=
  certify 7 s8x17 [s7x42, s7x44, s7x78, s7x185, s7x213, s7x214, s7x215, s7x216]
    (moreKids b7x42 (moreKids b7x44 (moreKids b7x78 (moreKids b7x185 (moreKids b7x213 (moreKids b7x214 (moreKids b7x215 (moreKids b7x216 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x18 : loses 8 s8x18 :=
  certify 7 s8x18 [s7x7, s7x79, s7x141, s7x217, s7x218, s7x219, s7x220, s7x221]
    (moreKids b7x7 (moreKids b7x79 (moreKids b7x141 (moreKids b7x217 (moreKids b7x218 (moreKids b7x219 (moreKids b7x220 (moreKids b7x221 (noKids 7)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x19 : loses 8 s8x19 :=
  certify 7 s8x19 [s7x8, s7x35, s7x45, s7x57, s7x66, s7x80, s7x101, s7x107, s7x136, s7x151, s7x157, s7x166, s7x186, s7x190, s7x213, s7x222, s7x223, s7x224, s7x225, s7x226, s7x227, s7x228]
    (moreKids b7x8 (moreKids b7x35 (moreKids b7x45 (moreKids b7x57 (moreKids b7x66 (moreKids b7x80 (moreKids b7x101 (moreKids b7x107 (moreKids b7x136 (moreKids b7x151 (moreKids b7x157 (moreKids b7x166 (moreKids b7x186 (moreKids b7x190 (moreKids b7x213 (moreKids b7x222 (moreKids b7x223 (moreKids b7x224 (moreKids b7x225 (moreKids b7x226 (moreKids b7x227 (moreKids b7x228 (noKids 7)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x20 : loses 8 s8x20 :=
  certify 7 s8x20 [s7x9, s7x57, s7x81, s7x121, s7x151, s7x167, s7x199, s7x229, s7x230, s7x231, s7x232]
    (moreKids b7x9 (moreKids b7x57 (moreKids b7x81 (moreKids b7x121 (moreKids b7x151 (moreKids b7x167 (moreKids b7x199 (moreKids b7x229 (moreKids b7x230 (moreKids b7x231 (moreKids b7x232 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x21 : loses 8 s8x21 :=
  certify 7 s8x21 [s7x10, s7x82, s7x168, s7x233, s7x234]
    (moreKids b7x10 (moreKids b7x82 (moreKids b7x168 (moreKids b7x233 (moreKids b7x234 (noKids 7))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x22 : loses 8 s8x22 :=
  certify 7 s8x22 [s7x11, s7x36, s7x46, s7x58, s7x67, s7x83, s7x102, s7x108, s7x122, s7x137, s7x142, s7x152, s7x158, s7x169, s7x187, s7x191, s7x200, s7x214, s7x217, s7x235, s7x236, s7x237, s7x238, s7x239, s7x240, s7x241, s7x242, s7x243, s7x244, s7x245, s7x246]
    (moreKids b7x11 (moreKids b7x36 (moreKids b7x46 (moreKids b7x58 (moreKids b7x67 (moreKids b7x83 (moreKids b7x102 (moreKids b7x108 (moreKids b7x122 (moreKids b7x137 (moreKids b7x142 (moreKids b7x152 (moreKids b7x158 (moreKids b7x169 (moreKids b7x187 (moreKids b7x191 (moreKids b7x200 (moreKids b7x214 (moreKids b7x217 (moreKids b7x235 (moreKids b7x236 (moreKids b7x237 (moreKids b7x238 (moreKids b7x239 (moreKids b7x240 (moreKids b7x241 (moreKids b7x242 (moreKids b7x243 (moreKids b7x244 (moreKids b7x245 (moreKids b7x246 (noKids 7))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x23 : loses 8 s8x23 :=
  certify 7 s8x23 [s7x12, s7x58, s7x84, s7x123, s7x152, s7x170, s7x201, s7x229, s7x247, s7x248, s7x249]
    (moreKids b7x12 (moreKids b7x58 (moreKids b7x84 (moreKids b7x123 (moreKids b7x152 (moreKids b7x170 (moreKids b7x201 (moreKids b7x229 (moreKids b7x247 (moreKids b7x248 (moreKids b7x249 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x24 : loses 8 s8x24 :=
  certify 7 s8x24 [s7x13, s7x85, s7x124, s7x171, s7x202, s7x223, s7x250, s7x251, s7x252, s7x253, s7x254]
    (moreKids b7x13 (moreKids b7x85 (moreKids b7x124 (moreKids b7x171 (moreKids b7x202 (moreKids b7x223 (moreKids b7x250 (moreKids b7x251 (moreKids b7x252 (moreKids b7x253 (moreKids b7x254 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x25 : loses 8 s8x25 :=
  certify 7 s8x25 [s7x14, s7x37, s7x47, s7x59, s7x68, s7x86, s7x103, s7x109, s7x125, s7x138, s7x143, s7x153, s7x159, s7x172, s7x188, s7x192, s7x203, s7x215, s7x218, s7x244, s7x254, s7x255, s7x256, s7x257, s7x258, s7x259, s7x260, s7x261, s7x262, s7x263, s7x264]
    (moreKids b7x14 (moreKids b7x37 (moreKids b7x47 (moreKids b7x59 (moreKids b7x68 (moreKids b7x86 (moreKids b7x103 (moreKids b7x109 (moreKids b7x125 (moreKids b7x138 (moreKids b7x143 (moreKids b7x153 (moreKids b7x159 (moreKids b7x172 (moreKids b7x188 (moreKids b7x192 (moreKids b7x203 (moreKids b7x215 (moreKids b7x218 (moreKids b7x244 (moreKids b7x254 (moreKids b7x255 (moreKids b7x256 (moreKids b7x257 (moreKids b7x258 (moreKids b7x259 (moreKids b7x260 (moreKids b7x261 (moreKids b7x262 (moreKids b7x263 (moreKids b7x264 (noKids 7))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x26 : loses 8 s8x26 :=
  certify 7 s8x26 [s7x15, s7x59, s7x87, s7x126, s7x153, s7x173, s7x204, s7x230, s7x247, s7x249, s7x265]
    (moreKids b7x15 (moreKids b7x59 (moreKids b7x87 (moreKids b7x126 (moreKids b7x153 (moreKids b7x173 (moreKids b7x204 (moreKids b7x230 (moreKids b7x247 (moreKids b7x249 (moreKids b7x265 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x27 : loses 8 s8x27 :=
  certify 7 s8x27 [s7x16, s7x88, s7x127, s7x174, s7x205, s7x224, s7x246, s7x266, s7x267, s7x268, s7x269]
    (moreKids b7x16 (moreKids b7x88 (moreKids b7x127 (moreKids b7x174 (moreKids b7x205 (moreKids b7x224 (moreKids b7x246 (moreKids b7x266 (moreKids b7x267 (moreKids b7x268 (moreKids b7x269 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x28 : loses 8 s8x28 :=
  certify 7 s8x28 [s7x17, s7x69, s7x89, s7x128, s7x160, s7x175, s7x206, s7x235, s7x255, s7x270, s7x271, s7x272]
    (moreKids b7x17 (moreKids b7x69 (moreKids b7x89 (moreKids b7x128 (moreKids b7x160 (moreKids b7x175 (moreKids b7x206 (moreKids b7x235 (moreKids b7x255 (moreKids b7x270 (moreKids b7x271 (moreKids b7x272 (noKids 7)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x29 : loses 8 s8x29 :=
  certify 7 s8x29 [s7x18, s7x38, s7x48, s7x60, s7x110, s7x154, s7x193, s7x231, s7x236, s7x248, s7x250, s7x256, s7x265, s7x266, s7x273, s7x274, s7x275, s7x276, s7x277, s7x278, s7x279, s7x280, s7x281]
    (moreKids b7x18 (moreKids b7x38 (moreKids b7x48 (moreKids b7x60 (moreKids b7x110 (moreKids b7x154 (moreKids b7x193 (moreKids b7x231 (moreKids b7x236 (moreKids b7x248 (moreKids b7x250 (moreKids b7x256 (moreKids b7x265 (moreKids b7x266 (moreKids b7x273 (moreKids b7x274 (moreKids b7x275 (moreKids b7x276 (moreKids b7x277 (moreKids b7x278 (moreKids b7x279 (moreKids b7x280 (moreKids b7x281 (noKids 7))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x30 : loses 8 s8x30 :=
  certify 7 s8x30 [s7x19, s7x70, s7x71, s7x90, s7x161, s7x162, s7x176, s7x222, s7x237, s7x257, s7x270, s7x271, s7x282]
    (moreKids b7x19 (moreKids b7x70 (moreKids b7x71 (moreKids b7x90 (moreKids b7x161 (moreKids b7x162 (moreKids b7x176 (moreKids b7x222 (moreKids b7x237 (moreKids b7x257 (moreKids b7x270 (moreKids b7x271 (moreKids b7x282 (noKids 7))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x31 : loses 8 s8x31 :=
  certify 7 s8x31 [s7x20, s7x144, s7x219, s7x238, s7x258, s7x283, s7x284]
    (moreKids b7x20 (moreKids b7x144 (moreKids b7x219 (moreKids b7x238 (moreKids b7x258 (moreKids b7x283 (moreKids b7x284 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x32 : loses 8 s8x32 :=
  certify 7 s8x32 [s7x21, s7x91, s7x129, s7x177, s7x207, s7x239, s7x259, s7x275, s7x285, s7x286, s7x287, s7x288, s7x289, s7x290]
    (moreKids b7x21 (moreKids b7x91 (moreKids b7x129 (moreKids b7x177 (moreKids b7x207 (moreKids b7x239 (moreKids b7x259 (moreKids b7x275 (moreKids b7x285 (moreKids b7x286 (moreKids b7x287 (moreKids b7x288 (moreKids b7x289 (moreKids b7x290 (noKids 7)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x33 : loses 8 s8x33 :=
  certify 7 s8x33 [s7x22, s7x92, s7x130, s7x178, s7x208, s7x223, s7x251, s7x260, s7x276, s7x291]
    (moreKids b7x22 (moreKids b7x92 (moreKids b7x130 (moreKids b7x178 (moreKids b7x208 (moreKids b7x223 (moreKids b7x251 (moreKids b7x260 (moreKids b7x276 (moreKids b7x291 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x34 : loses 8 s8x34 :=
  certify 7 s8x34 [s7x23, s7x93, s7x131, s7x179, s7x209, s7x224, s7x241, s7x267, s7x277, s7x292]
    (moreKids b7x23 (moreKids b7x93 (moreKids b7x131 (moreKids b7x179 (moreKids b7x209 (moreKids b7x224 (moreKids b7x241 (moreKids b7x267 (moreKids b7x277 (moreKids b7x292 (noKids 7)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x35 : loses 8 s8x35 :=
  certify 7 s8x35 [s7x24, s7x39, s7x49, s7x61, s7x72, s7x111, s7x155, s7x163, s7x194, s7x252, s7x268, s7x271, s7x293, s7x294, s7x295]
    (moreKids b7x24 (moreKids b7x39 (moreKids b7x49 (moreKids b7x61 (moreKids b7x72 (moreKids b7x111 (moreKids b7x155 (moreKids b7x163 (moreKids b7x194 (moreKids b7x252 (moreKids b7x268 (moreKids b7x271 (moreKids b7x293 (moreKids b7x294 (moreKids b7x295 (noKids 7))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x36 : loses 8 s8x36 :=
  certify 7 s8x36 [s7x25, s7x94, s7x180, s7x233, s7x296]
    (moreKids b7x25 (moreKids b7x94 (moreKids b7x180 (moreKids b7x233 (moreKids b7x296 (noKids 7))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x37 : loses 8 s8x37 :=
  certify 7 s8x37 [s7x26, s7x145, s7x220, s7x242, s7x262, s7x283, s7x297]
    (moreKids b7x26 (moreKids b7x145 (moreKids b7x220 (moreKids b7x242 (moreKids b7x262 (moreKids b7x283 (moreKids b7x297 (noKids 7))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x38 : loses 8 s8x38 :=
  certify 7 s8x38 [s7x27, s7x112, s7x113, s7x195, s7x196, s7x225, s7x243, s7x263, s7x298]
    (moreKids b7x27 (moreKids b7x112 (moreKids b7x113 (moreKids b7x195 (moreKids b7x196 (moreKids b7x225 (moreKids b7x243 (moreKids b7x263 (moreKids b7x298 (noKids 7))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x39 : loses 8 s8x39 :=
  certify 7 s8x39 [s7x28, s7x40, s7x50, s7x62, s7x73, s7x96, s7x104, s7x114, s7x132, s7x139, s7x146, s7x156, s7x164, s7x182, s7x189, s7x197, s7x210, s7x216, s7x221, s7x226, s7x232, s7x234, s7x244, s7x249, s7x272, s7x279, s7x282, s7x284, s7x290, s7x293, s7x296, s7x297, s7x298, s7x299, s7x300, s7x301]
    (moreKids b7x28 (moreKids b7x40 (moreKids b7x50 (moreKids b7x62 (moreKids b7x73 (moreKids b7x96 (moreKids b7x104 (moreKids b7x114 (moreKids b7x132 (moreKids b7x139 (moreKids b7x146 (moreKids b7x156 (moreKids b7x164 (moreKids b7x182 (moreKids b7x189 (moreKids b7x197 (moreKids b7x210 (moreKids b7x216 (moreKids b7x221 (moreKids b7x226 (moreKids b7x232 (moreKids b7x234 (moreKids b7x244 (moreKids b7x249 (moreKids b7x272 (moreKids b7x279 (moreKids b7x282 (moreKids b7x284 (moreKids b7x290 (moreKids b7x293 (moreKids b7x296 (moreKids b7x297 (moreKids b7x298 (moreKids b7x299 (moreKids b7x300 (moreKids b7x301 (noKids 7)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x40 : loses 8 s8x40 :=
  certify 7 s8x40 [s7x29, s7x97, s7x133, s7x183, s7x211, s7x227, s7x253, s7x254, s7x280, s7x291, s7x294]
    (moreKids b7x29 (moreKids b7x97 (moreKids b7x133 (moreKids b7x183 (moreKids b7x211 (moreKids b7x227 (moreKids b7x253 (moreKids b7x254 (moreKids b7x280 (moreKids b7x291 (moreKids b7x294 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8x41 : loses 8 s8x41 :=
  certify 7 s8x41 [s7x30, s7x98, s7x134, s7x184, s7x212, s7x228, s7x246, s7x269, s7x281, s7x292, s7x295]
    (moreKids b7x30 (moreKids b7x98 (moreKids b7x134 (moreKids b7x184 (moreKids b7x212 (moreKids b7x228 (moreKids b7x246 (moreKids b7x269 (moreKids b7x281 (moreKids b7x292 (moreKids b7x295 (noKids 7))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9x0 : loses 9 s9x0 :=
  certify 8 s9x0 [s8x0, s8x1, s8x2, s8x3, s8x4, s8x5, s8x6, s8x7, s8x8, s8x9, s8x10, s8x11, s8x12, s8x13, s8x14, s8x15, s8x16, s8x17, s8x18, s8x19, s8x20, s8x21, s8x22, s8x23, s8x24, s8x25, s8x26, s8x27, s8x28, s8x29, s8x30, s8x31, s8x32, s8x33, s8x34, s8x35, s8x36, s8x37, s8x38, s8x39, s8x40, s8x41]
    (moreKids b8x0 (moreKids b8x1 (moreKids b8x2 (moreKids b8x3 (moreKids b8x4 (moreKids b8x5 (moreKids b8x6 (moreKids b8x7 (moreKids b8x8 (moreKids b8x9 (moreKids b8x10 (moreKids b8x11 (moreKids b8x12 (moreKids b8x13 (moreKids b8x14 (moreKids b8x15 (moreKids b8x16 (moreKids b8x17 (moreKids b8x18 (moreKids b8x19 (moreKids b8x20 (moreKids b8x21 (moreKids b8x22 (moreKids b8x23 (moreKids b8x24 (moreKids b8x25 (moreKids b8x26 (moreKids b8x27 (moreKids b8x28 (moreKids b8x29 (moreKids b8x30 (moreKids b8x31 (moreKids b8x32 (moreKids b8x33 (moreKids b8x34 (moreKids b8x35 (moreKids b8x36 (moreKids b8x37 (moreKids b8x38 (moreKids b8x39 (moreKids b8x40 (moreKids b8x41 (noKids 8)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Size13300

namespace Size13300
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun (u : Fin 3) (v : Fin 6) => (13300 : ℕ).testBit (6*u.val+v.val)) C) :=
  initialLoss [s9x0]
    (moreKids b9x0 (noKids 9))
    (by decide +kernel)


end Size13300

end PEqualNP.Outside.L_meta_100259

theorem PEqualNP.Outside.L_meta_100259 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 6) => (13300 : ℕ).testBit (6 * u.val + v.val)) 9)) :=
  PEqualNP.Outside.L_meta_100259.Size13300.lower
